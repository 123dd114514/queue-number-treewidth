import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic

namespace FullQueue

theorem cons_clique_family {V : Type} {m : Nat} (G : SimpleGraph V)
    (u : Fin m → V) (x : V) (hu : ∀ i j, i ≠ j → G.Adj (u i) (u j))
    (hx : ∀ i, G.Adj x (u i)) :
    ∀ i j : Fin (m+1), i ≠ j →
      G.Adj ((Fin.cons x u : Fin (m+1) → V) i) ((Fin.cons x u : Fin (m+1) → V) j) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact False.elim (h rfl)
    · intro _; exact hx j
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _; exact (hx i).symm
    · intro h
      exact hu i j (fun heq => h (congrArg Fin.succ heq))

theorem family_clique_finset {V : Type} {m : Nat} (G : SimpleGraph V)
    (u : Fin m ↪ V) (hu : ∀ i j, i ≠ j → G.Adj (u i) (u j)) :
    G.IsClique (Finset.univ.map u) := by
  intro x hx y hy hne
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  exact hu i j (fun h => hne (congrArg u h))

end FullQueue
