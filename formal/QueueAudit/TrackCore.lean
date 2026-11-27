import Std

namespace QueueAudit

/-- A graph together with a genuine track layout. Positions need only be injective
within each track. The no-crossing condition uses four strict endpoint positions. -/
structure TrackLayout (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {u v}, Adj u v → Adj v u
  track : V → Nat
  pos : V → Nat
  independent : ∀ {u v}, Adj u v → track u ≠ track v
  pos_injective : ∀ {u v}, track u = track v → pos u = pos v → u = v
  no_cross : ∀ {u v x y}, Adj u v → Adj x y →
    track u = track x → track v = track y →
    pos u < pos x → pos y < pos v → False

/-- T21's three-clone exclusion, with all endpoint-distinctness hypotheses explicit. -/
theorem three_clone_exclusion {V : Type} (T : TrackLayout V)
    (p l a r v : V)
    (hla : T.track l = T.track a) (hra : T.track r = T.track a)
    (hleft : T.pos l < T.pos a) (hright : T.pos a < T.pos r)
    (hpl : T.Adj p l) (hpr : T.Adj p r) (hva : T.Adj v a)
    (hvp : v ≠ p) : T.track v ≠ T.track p := by
  intro htrack
  have hpos : T.pos v ≠ T.pos p := by
    intro h
    exact hvp (T.pos_injective htrack h)
  by_cases hv : T.pos v < T.pos p
  · exact T.no_cross hva hpl htrack hla.symm hv hleft
  · have hp : T.pos p < T.pos v := by omega
    exact T.no_cross hpr hva htrack.symm hra hp hright

/-- A subdivided three-arm star cannot have a crossing-free separated two-track
layout. The three arm middles and the centre/leaf are actual distinct endpoints. -/
theorem subdivided_three_star {V : Type} (T : TrackLayout V)
    (b u₁ u₂ u₃ v₂ : V)
    (hu12 : T.track u₁ = T.track u₂)
    (hu23 : T.track u₂ = T.track u₃)
    (hbv : T.track b = T.track v₂)
    (h12 : T.pos u₁ < T.pos u₂) (h23 : T.pos u₂ < T.pos u₃)
    (hbu1 : T.Adj b u₁) (hbu3 : T.Adj b u₃)
    (hvu2 : T.Adj v₂ u₂) (hbne : b ≠ v₂) : False := by
  have hneq : T.pos b ≠ T.pos v₂ := by
    intro h; exact hbne (T.pos_injective hbv h)
  by_cases h : T.pos b < T.pos v₂
  · exact T.no_cross hbu3 hvu2 hbv hu23.symm h h23
  · have h' : T.pos v₂ < T.pos b := by omega
    exact T.no_cross hvu2 hbu1 hbv.symm hu12.symm h' h12

/-- A concrete list of neighbouring track labels; the degree bound is represented
by a bound on this list's length. No finiteness or injectivity is hidden here. -/
def NeighborCover {V : Type} (T : TrackLayout V) (t : Nat) (labels : List Nat) : Prop :=
  ∀ u v, T.Adj u v → T.track u = t → T.track v ∈ labels

/-- Elementary finite counting, using a per-colour capacity rather than search. -/
theorem covered_length_le_capacity {V : Type} (xs : List V) (col : V → Nat)
    (labels : List Nat) (cap : Nat)
    (hcovers : ∀ x ∈ xs, col x ∈ labels)
    (hcap : ∀ c ∈ labels, (xs.filter (fun x => col x == c)).length ≤ cap) :
    xs.length ≤ cap * labels.length := by
  induction labels generalizing xs with
  | nil =>
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x rest => have := hcovers x (by simp); simp at this
    simp [hnil]
  | cons c cs ih =>
    let ys := xs.filter (fun x => !(col x == c))
    have hcoverY : ∀ x ∈ ys, col x ∈ cs := by
      intro x hx
      have hh := List.mem_filter.mp hx
      have hxmem := hcovers x hh.1
      simp only [List.mem_cons] at hxmem
      have hne : col x ≠ c := by simpa using hh.2
      rcases hxmem with heq | hmem
      · exact False.elim (hne heq)
      · exact hmem
    have hcapY : ∀ d ∈ cs, (ys.filter (fun x => col x == d)).length ≤ cap := by
      intro d hd
      have hsub : List.Sublist (ys.filter (fun x => col x == d))
          (xs.filter (fun x => col x == d)) :=
        (List.filter_sublist (p := fun x => !(col x == c))).filter _
      exact Nat.le_trans hsub.length_le (hcap d (by simp [hd]))
    have hy := ih ys hcoverY hcapY
    have hc := hcap c (by simp)
    have hsplit : xs.length = (xs.filter (fun x => col x == c)).length + ys.length := by
      simpa [List.countP_eq_length_filter, ys] using
        (List.length_eq_countP_add_countP (fun x => col x == c) (l := xs))
    simp only [List.length_cons, Nat.mul_succ]
    omega

theorem seventeen_force_three {V : Type} (xs : List V) (col : V → Nat)
    (labels : List Nat) (hlen : xs.length = 17) (hlabels : labels.length ≤ 8)
    (hcovers : ∀ x ∈ xs, col x ∈ labels) :
    ∃ c ∈ labels, 3 ≤ (xs.filter (fun x => col x == c)).length := by
  by_cases h : ∃ c ∈ labels, 3 ≤ (xs.filter (fun x => col x == c)).length
  · exact h
  · have hcap : ∀ c ∈ labels, (xs.filter (fun x => col x == c)).length ≤ 2 := by
      intro c hc
      have hn : ¬ 3 ≤ (xs.filter (fun x => col x == c)).length := by
        intro h3; exact h ⟨c, hc, h3⟩
      omega
    have hb := covered_length_le_capacity xs col labels 2 hcovers hcap
    omega

/-- Extract actual distinct vertices, not just a colour with multiplicity three. -/
theorem three_vertices_in_fiber {V : Type} (xs : List V) (col : V → Nat) (c : Nat)
    (hnodup : xs.Nodup) (h : 3 ≤ (xs.filter (fun x => col x == c)).length) :
    ∃ a b d, a ∈ xs ∧ b ∈ xs ∧ d ∈ xs ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ col a = c ∧ col b = c ∧ col d = c := by
  have hnd := hnodup.sublist (List.filter_sublist (p := fun x => col x == c))
  generalize hy : xs.filter (fun x => col x == c) = ys at *
  cases ys with
  | nil => simp at h
  | cons a ys =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      cases ys with
      | nil => simp at h
      | cons d ys =>
        have ha : a ∈ xs.filter (fun x => col x == c) := by rw [hy]; simp
        have hb : b ∈ xs.filter (fun x => col x == c) := by rw [hy]; simp
        have hd : d ∈ xs.filter (fun x => col x == c) := by rw [hy]; simp
        have ha' := List.mem_filter.mp ha
        have hb' := List.mem_filter.mp hb
        have hd' := List.mem_filter.mp hd
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        refine ⟨a, b, d, ha'.1, hb'.1, hd'.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hnd.1.1
        · exact hnd.1.2.1
        · exact hnd.2.1.1
        · simpa using ha'.2
        · simpa using hb'.2
        · simpa using hd'.2

end QueueAudit
