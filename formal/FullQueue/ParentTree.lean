import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace FullQueue

/-- A finite rooted parent system; the artificial root is None. -/
structure RootedParent (V : Type) where
  rank : V → Nat
  parent : V → Option V
  decrease : ∀ v u, parent v = some u → rank u < rank v

namespace RootedParent

variable {V : Type} (T : RootedParent V)

def graph : SimpleGraph (Option V) where
  Adj x y := (∃ v, x = some v ∧ y = T.parent v) ∨ (∃ v, y = some v ∧ x = T.parent v)
  symm _ _ := Or.symm
  loopless x h := by
    rcases h with ⟨v,hx,hp⟩ | ⟨v,hx,hp⟩
    all_goals
      have hd := T.decrease v v (hp.symm.trans hx)
      omega

theorem child_adj_parent (v : V) : T.graph.Adj (some v) (T.parent v) :=
  Or.inl ⟨v,rfl,rfl⟩

theorem reaches_root (x : Option V) : T.graph.Reachable x none := by
  have hsome : ∀ m, ∀ v : V, T.rank v = m → T.graph.Reachable (some v) none := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v hvm
      cases hp : T.parent v with
      | none =>
        have he : T.graph.Adj (some v) none := by simpa [hp] using T.child_adj_parent v
        exact he.reachable
      | some u =>
        have hd := T.decrease v u hp
        have hu := ih (T.rank u) (by omega) u rfl
        have he : T.graph.Adj (some v) (some u) := by simpa [hp] using T.child_adj_parent v
        exact he.reachable.trans hu
  cases x with
  | none => exact SimpleGraph.Reachable.refl _
  | some v => exact hsome _ v rfl

theorem connected : T.graph.Connected := by
  refine ⟨fun x y => (T.reaches_root x).trans (T.reaches_root y).symm⟩

theorem edge_injective : Function.Injective (fun v : V => s(some v,T.parent v)) := by
  intro v w h
  rcases Sym2.eq_iff.mp h with ⟨hvw,_⟩ | ⟨hvw,hwv⟩
  · exact Option.some.inj hvw
  · have hd1 := T.decrease v w hwv
    have hd2 := T.decrease w v hvw.symm
    omega

theorem edgeFinset_eq [Fintype V] [DecidableEq V] [DecidableRel T.graph.Adj] :
    T.graph.edgeFinset = Finset.univ.image (fun v : V => s(some v,T.parent v)) := by
  classical
  ext e
  refine Sym2.inductionOn e ?_
  intro x y
  simp only [SimpleGraph.mem_edgeFinset,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro h
    rcases h with ⟨v,rfl,rfl⟩ | ⟨v,rfl,rfl⟩
    · exact ⟨v,rfl⟩
    · exact ⟨v,Sym2.eq_swap⟩
  · rintro ⟨v,hv⟩
    rcases Sym2.eq_iff.mp hv with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨v,hx.symm,hy.symm⟩
    · exact Or.inr ⟨v,hx.symm,hy.symm⟩

theorem isTree [Fintype V] : T.graph.IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨T.connected,?_⟩
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,T.edgeFinset_eq]
  rw [Finset.card_image_of_injective _ T.edge_injective,Finset.card_univ]
  rw [Nat.card_eq_fintype_card]
  simp

end RootedParent
end FullQueue
