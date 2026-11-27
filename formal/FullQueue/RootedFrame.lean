import FullQueue.ParentTree
import FullQueue.TreeDecomposition
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace FullQueue

def frameGraph {V : Type} (roots : Finset V) (rank : V → Nat)
    (parents : V → Finset V) (hearlier : ∀ v u, u ∈ parents v → rank u < rank v) :
    SimpleGraph V where
  Adj u v := (u ∈ roots ∧ v ∈ roots ∧ u ≠ v) ∨ u ∈ parents v ∨ v ∈ parents u
  symm u v h := by
    rcases h with ⟨hu,hv,hne⟩ | huv | hvu
    · exact Or.inl ⟨hv,hu,hne.symm⟩
    · exact Or.inr (Or.inr huv)
    · exact Or.inr (Or.inl hvu)
  loopless v h := by
    rcases h with ⟨_,_,hne⟩ | hp | hp
    · exact hne rfl
    · exact (Nat.lt_irrefl _) (hearlier v v hp)
    · exact (Nat.lt_irrefl _) (hearlier v v hp)

/-- A finite k-tree construction certificate, starting from a root k-clique.
Every remaining vertex has exactly k earlier neighbours forming a clique.
The standard tree decomposition is derived below, not assumed in this structure. -/
structure RootedFrame (k : Nat) (V : Type) where
  roots : Finset V
  rank : V → Nat
  rank_injective : Function.Injective rank
  parents : V → Finset V
  earlier : ∀ v u, u ∈ parents v → rank u < rank v
  root_card : roots.card = k
  root_parents : ∀ v ∈ roots, parents v = ∅
  root_before : ∀ u ∈ roots, ∀ v, v ∉ roots → rank u < rank v
  parent_card : ∀ v, v ∉ roots → (parents v).card = k
  parent_clique : ∀ v, v ∉ roots →
    (frameGraph roots rank parents earlier).IsClique (parents v)

namespace RootedFrame

variable {V : Type} {k : Nat} (F : RootedFrame k V)

def graph : SimpleGraph V := frameGraph F.roots F.rank F.parents F.earlier

theorem roots_clique : F.graph.IsClique F.roots :=
  fun _ hu _ hv hne => Or.inl ⟨hu,hv,hne⟩

theorem parent_adj {v u : V} (h : u ∈ F.parents v) : F.graph.Adj u v := Or.inr (Or.inl h)

theorem adjacent_older_parent {u v : V} (h : F.graph.Adj u v)
    (hv : v ∉ F.roots) (hrank : F.rank u < F.rank v) : u ∈ F.parents v := by
  rcases h with ⟨_,hv',_⟩ | hp | hp
  · exact False.elim (hv hv')
  · exact hp
  · have hrev := F.earlier u v hp
    omega

noncomputable def bag (t : Option V) : Finset V := by
  classical
  exact match t with
    | none => F.roots
    | some v => if v ∈ F.roots then {v} else insert v (F.parents v)

theorem bag_contains_vertex (v : V) : v ∈ F.bag (some v) := by
  classical
  by_cases hv : v ∈ F.roots <;> simp [bag,hv]

/-- Every clique is covered by the root bag or by its latest non-root vertex's bag. -/
theorem clique_bag (S : Finset V) (hS : F.graph.IsClique S) :
    ∃ t : Option V, S ⊆ F.bag t ∧ ∀ v, t = some v → v ∈ S ∧ v ∉ F.roots := by
  classical
  by_cases hsub : S ⊆ F.roots
  · refine ⟨none,hsub,?_⟩
    intro v hv
    cases hv
  · have hex : ∃ a ∈ S, a ∉ F.roots := by
      by_contra hn
      apply hsub
      intro a ha
      by_contra har
      exact hn ⟨a,ha,har⟩
    obtain ⟨a,ha,haRoot⟩ := hex
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image S F.rank ⟨a,ha⟩
    have hvRoot : v ∉ F.roots := by
      intro hvr
      have hlt := F.root_before v hvr a haRoot
      have hle := hmax a ha
      omega
    refine ⟨some v,?_,?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst u; exact F.bag_contains_vertex v
      · have hle := hmax u hu
        have hne : F.rank u ≠ F.rank v := fun heq => huv (F.rank_injective heq)
        have hlt : F.rank u < F.rank v := by omega
        have hp := F.adjacent_older_parent (hS hu hv huv) hvRoot hlt
        simp [bag,hvRoot,hp]
    · intro w hw
      have hwv : w = v := (Option.some.inj hw).symm
      simpa [hwv] using And.intro hv hvRoot

noncomputable def parent (v : V) : Option V := by
  classical
  exact if hv : v ∈ F.roots then none
    else Classical.choose (F.clique_bag (F.parents v) (F.parent_clique v hv))

theorem parent_covers (v : V) (hv : v ∉ F.roots) : F.parents v ⊆ F.bag (F.parent v) := by
  classical
  simpa only [parent,dif_neg hv] using
    (Classical.choose_spec (F.clique_bag (F.parents v) (F.parent_clique v hv))).1

theorem parent_decreases (v u : V) (h : F.parent v = some u) : F.rank u < F.rank v := by
  classical
  by_cases hv : v ∈ F.roots
  · simp [parent,hv] at h
  · have hs := (Classical.choose_spec (F.clique_bag (F.parents v) (F.parent_clique v hv))).2
    have hp : u ∈ F.parents v := (hs u (by simpa only [parent,dif_neg hv] using h)).1
    exact F.earlier v u hp

noncomputable def parentSystem : RootedParent V where
  rank := F.rank
  parent := F.parent
  decrease := F.parent_decreases

theorem bag_size (t : Option V) : (F.bag t).card ≤ k+1 := by
  classical
  cases t with
  | none => simp [bag,F.root_card]
  | some v =>
    by_cases hv : v ∈ F.roots
    · simp [bag,hv]
    · have hp : v ∉ F.parents v := by
        intro h
        exact (Nat.lt_irrefl _) (F.earlier v v h)
      simp [bag,hv,hp,F.parent_card v hv]

theorem reaches_root {r : V} (hr : r ∈ F.roots) (hk : 0 < k) (v : V) :
    F.graph.Reachable v r := by
  classical
  have hAll : ∀ m, ∀ v : V, F.rank v = m → F.graph.Reachable v r := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v hvm
      by_cases hv : v ∈ F.roots
      · by_cases heq : v = r
        · subst v; exact SimpleGraph.Reachable.refl _
        · exact (F.roots_clique hv hr heq).reachable
      · have hne : (F.parents v).Nonempty := by
          apply Finset.card_pos.mp
          rw [F.parent_card v hv]
          exact hk
        obtain ⟨u,hu⟩ := hne
        have hlt := F.earlier v u hu
        have hreach := ih (F.rank u) (by omega) u rfl
        exact (F.parent_adj hu).symm.reachable.trans hreach
  exact hAll (F.rank v) v rfl

end RootedFrame
end FullQueue
