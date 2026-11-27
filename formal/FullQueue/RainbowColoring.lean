import FullQueue.Layout
import Mathlib.Data.Nat.Find

namespace FullQueue

variable {V : Type} (G : SimpleGraph V) (pos : V → Nat) (q : Nat)

def Nest (e f : V × V) : Prop := pos e.1 < pos f.1 ∧ pos f.2 < pos e.2

def DepthPred (e : V × V) (r : Nat) : Prop :=
  ∃ outerEdges : List (V × V), IsRainbow G pos (outerEdges ++ [e]) ∧ (outerEdges ++ [e]).length = r

noncomputable def edgeDepth (e : V × V) : Nat := by
  classical
  exact Nat.findGreatest (DepthPred G pos e) q

theorem depth_bounds (hbound : ∀ es, IsRainbow G pos es → es.length ≤ q)
    (e : V × V) (he : G.Adj e.1 e.2 ∧ pos e.1 < pos e.2) :
    1 ≤ edgeDepth G pos q e ∧ edgeDepth G pos q e ≤ q := by
  classical
  have hr : IsRainbow G pos [e] := by simp [IsRainbow,he.1,he.2]
  have hq : 1 ≤ q := by simpa using hbound [e] hr
  constructor
  · exact Nat.le_findGreatest hq ⟨[],by simpa using hr,by simp⟩
  · exact Nat.findGreatest_le q

theorem depth_attained (hbound : ∀ es, IsRainbow G pos es → es.length ≤ q)
    (e : V × V) (he : G.Adj e.1 e.2 ∧ pos e.1 < pos e.2) :
    DepthPred G pos e (edgeDepth G pos q e) := by
  classical
  have hr : IsRainbow G pos [e] := by simp [IsRainbow,he.1,he.2]
  have hq : 1 ≤ q := by simpa using hbound [e] hr
  exact Nat.findGreatest_spec (P := DepthPred G pos e) hq ⟨[],by simpa using hr,by simp⟩

theorem append_nested_edge (outerEdges : List (V × V)) (e f : V × V)
    (hr : IsRainbow G pos (outerEdges ++ [e]))
    (hf : G.Adj f.1 f.2 ∧ pos f.1 < pos f.2) (hnest : Nest pos e f) :
    IsRainbow G pos ((outerEdges ++ [e]) ++ [f]) := by
  have hpair := List.pairwise_append.mp hr.2
  have hinside : ∀ g ∈ outerEdges ++ [e], Nest pos g f := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · have hge := hpair.2.2 g hg e (by simp)
      dsimp [Nest] at hnest ⊢
      exact ⟨lt_trans hge.1 hnest.1,lt_trans hnest.2 hge.2⟩
    · have hge : g = e := by simpa using hg
      subst g
      exact hnest
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hr.1 g hg
    · have hgf : g = f := by simpa using hg
      simpa [hgf] using hf
  · apply List.pairwise_append.mpr
    refine ⟨hr.2,by simp,?_⟩
    intro g hg t ht
    have htf : t = f := by simpa using ht
    subst t
    exact hinside g hg

theorem depth_step (hbound : ∀ es, IsRainbow G pos es → es.length ≤ q)
    (e f : V × V) (he : G.Adj e.1 e.2 ∧ pos e.1 < pos e.2)
    (hf : G.Adj f.1 f.2 ∧ pos f.1 < pos f.2) (hnest : Nest pos e f) :
    edgeDepth G pos q e + 1 ≤ edgeDepth G pos q f := by
  classical
  obtain ⟨outerEdges,hr,hlen⟩ := depth_attained G pos q hbound e he
  have hnew := append_nested_edge G pos outerEdges e f hr hf hnest
  have hlenNew : ((outerEdges ++ [e]) ++ [f]).length = edgeDepth G pos q e + 1 := by
    simp only [List.length_append,List.length_singleton] at hlen ⊢
    omega
  have hq : edgeDepth G pos q e + 1 ≤ q := by
    have h := hbound _ hnew
    omega
  exact Nat.le_findGreatest hq ⟨outerEdges ++ [e],hnew,hlenNew⟩

def orderedEdge (u v : V) : V × V := if pos u < pos v then (u,v) else (v,u)

theorem orderedEdge_proper (hinj : Function.Injective pos) {u v : V} (h : G.Adj u v) :
    G.Adj (orderedEdge pos u v).1 (orderedEdge pos u v).2 ∧
      pos (orderedEdge pos u v).1 < pos (orderedEdge pos u v).2 := by
  by_cases huv : pos u < pos v
  · simpa [orderedEdge,huv] using And.intro h huv
  · have hne : pos u ≠ pos v := fun heq => h.ne (hinj heq)
    have hvu : pos v < pos u := by omega
    simpa [orderedEdge,huv] using And.intro h.symm hvu

theorem orderedEdge_symm (hinj : Function.Injective pos) {u v : V} (h : G.Adj u v) :
    orderedEdge pos u v = orderedEdge pos v u := by
  have hne : pos u ≠ pos v := fun heq => h.ne (hinj heq)
  by_cases huv : pos u < pos v
  · have hvu : ¬ pos v < pos u := by omega
    simp [orderedEdge,huv,hvu]
  · have hvu : pos v < pos u := by omega
    simp [orderedEdge,huv,hvu]

/-- The ordinary queue/rainbow equivalence in the needed direction: colour an
edge by the maximum nesting-chain length ending at it. This is fully proved. -/
theorem has_layout_of_rainbow_bound (hinj : Function.Injective pos)
    (hbound : ∀ es, IsRainbow G pos es → es.length ≤ q) : HasQueueLayout G q := by
  classical
  let color : ∀ u v, G.Adj u v → Fin q := fun u v h =>
    ⟨edgeDepth G pos q (orderedEdge pos u v) - 1,by
      have hb := depth_bounds G pos q hbound _ (orderedEdge_proper G pos hinj h)
      omega⟩
  have hsym : ∀ u v (h : G.Adj u v), color u v h = color v u h.symm := by
    intro u v h
    apply Fin.ext
    change edgeDepth G pos q (orderedEdge pos u v) - 1 =
      edgeDepth G pos q (orderedEdge pos v u) - 1
    rw [orderedEdge_symm G pos hinj h]
  have hnon : ∀ a b c d (had : G.Adj a d) (hbc : G.Adj b c),
      pos a < pos b → pos b < pos c → pos c < pos d →
      color a d had ≠ color b c hbc := by
    intro a b c d had hbc hab hbcpos hcd heq
    have hadpos : pos a < pos d := by omega
    have hd := depth_step G pos q hbound (a,d) (b,c) ⟨had,hadpos⟩ ⟨hbc,hbcpos⟩ ⟨hab,hcd⟩
    have haDepth := depth_bounds G pos q hbound (a,d) ⟨had,hadpos⟩
    have hbDepth := depth_bounds G pos q hbound (b,c) ⟨hbc,hbcpos⟩
    have he := congrArg Fin.val heq
    change edgeDepth G pos q (orderedEdge pos a d) - 1 =
      edgeDepth G pos q (orderedEdge pos b c) - 1 at he
    simp only [orderedEdge,if_pos hadpos,if_pos hbcpos] at he
    omega
  exact ⟨{pos := pos,pos_injective := hinj,color := color,color_symm := hsym,no_nest := hnon}⟩

theorem forced_rainbow_of_no_layout (hno : ¬ HasQueueLayout G q)
    (hinj : Function.Injective pos) :
    ∃ es, IsRainbow G pos es ∧ es.length = q+1 := by
  classical
  have hex : ∃ es, IsRainbow G pos es ∧ q < es.length := by
    by_contra hn
    have hbound : ∀ es, IsRainbow G pos es → es.length ≤ q := by
      intro es hr
      by_contra hlen
      exact hn ⟨es,hr,by omega⟩
    exact hno (has_layout_of_rainbow_bound G pos q hinj hbound)
  obtain ⟨es,hr,hlen⟩ := hex
  refine ⟨es.take (q+1),?_,?_⟩
  · constructor
    · intro e he
      exact hr.1 e ((List.take_sublist (q+1) es).subset he)
    · exact hr.2.take
  · simp only [List.length_take]
    omega

end FullQueue
