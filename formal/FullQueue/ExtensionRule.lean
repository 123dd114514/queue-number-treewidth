import FullQueue.Reserve

namespace FullQueue

variable {T : Type}

/-- A proved extension rule can be iterated along a finite k-tree construction.
The tail is a reserve kept for later normalization arguments. -/
def ExtensionRule (k : Nat) (G : SimpleGraph T) (roots : Finset T)
    (Allowed : T → Prop) (tail : Nat) : Prop :=
  ∀ fuel A S, HasReserve k G roots (fuel+tail+1) A → roots ⊆ A → S ⊆ A →
    S.card=k → G.IsClique S → S≠roots → (∀ v ∈ S, Allowed v) →
    ∃ x B, x ∉ A ∧ Allowed x ∧ (∀ v ∈ S, G.Adj x v) ∧ A ⊆ B ∧ x ∈ B ∧
      HasReserve k G roots (fuel+tail) B

theorem private_extension_rule (k tail : Nat) (G : SimpleGraph T) (roots : Finset T) :
    ExtensionRule k G roots (fun v => v ∉ roots) tail := by
  classical
  intro fuel A S hreserve hroots hSA hcard hclique hne hallowed
  obtain ⟨children,_,hfresh,hadj,hnext⟩ := hreserve S hSA hcard hclique hne
  let x := children 0
  let B := A ∪ Finset.univ.image children
  refine ⟨x,B,hfresh 0,?_,hadj 0,Finset.subset_union_left,?_,hnext⟩
  · intro hx
    exact hfresh 0 (hroots hx)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)

end FullQueue
