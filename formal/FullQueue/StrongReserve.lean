import FullQueue.Reserve

namespace FullQueue

variable {V : Type}

/-- A strengthened reserve also records exact neighbours in the current core
and the independence of sibling face children. This preserves induced k-tree cores. -/
noncomputable def HasStrongReserve (k : Nat) (G : SimpleGraph V) (roots : Finset V) :
    Nat → Finset V → Prop := by
  classical
  exact fun depth => Nat.rec (motive := fun _ => Finset V → Prop)
    (fun _ => True)
    (fun _ next A => ∀ S : Finset V, S ⊆ A → S.card=k → G.IsClique S → S≠roots →
      ∃ children : Fin 49 → V, Function.Injective children ∧ (∀ i, children i ∉ A) ∧
        (∀ i, ∀ v ∈ A, G.Adj (children i) v ↔ v ∈ S) ∧
        (∀ i j, ¬ G.Adj (children i) (children j)) ∧
        next (A ∪ Finset.univ.image children)) depth

theorem strong_reserve_mono {k depth : Nat} {G : SimpleGraph V} {roots A B : Finset V}
    (hAB : A ⊆ B) (hB : HasStrongReserve k G roots depth B) : HasStrongReserve k G roots depth A := by
  classical
  induction depth generalizing A B with
  | zero => trivial
  | succ depth ih =>
    intro S hSA hcard hclique hne
    obtain ⟨children,hinj,hfresh,hexact,hsiblings,hnext⟩ := hB S (hSA.trans hAB) hcard hclique hne
    refine ⟨children,hinj,?_,?_,hsiblings,?_⟩
    · intro i hi; exact hfresh i (hAB hi)
    · intro i v hv; exact hexact i v (hAB hv)
    · exact ih (Finset.union_subset_union hAB (Finset.Subset.refl _)) hnext

theorem strong_reserve_weak {k depth : Nat} {G : SimpleGraph V} {roots A : Finset V}
    (h : HasStrongReserve k G roots depth A) : HasReserve k G roots depth A := by
  classical
  induction depth generalizing A with
  | zero => trivial
  | succ depth ih =>
    intro S hSA hcard hclique hne
    obtain ⟨children,hinj,hfresh,hexact,_,hnext⟩ := h S hSA hcard hclique hne
    exact ⟨children,hinj,hfresh,fun i v hv => (hexact i v (hSA hv)).mpr hv,ih hnext⟩

theorem strong_reserve_shorten {k depth smaller : Nat} {G : SimpleGraph V} {roots A : Finset V}
    (hs : smaller ≤ depth) (h : HasStrongReserve k G roots depth A) :
    HasStrongReserve k G roots smaller A := by
  classical
  induction smaller generalizing depth A with
  | zero => trivial
  | succ smaller ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      intro S hSA hc hcl hr
      obtain ⟨children,hinj,hfresh,hexact,hsiblings,hnext⟩ := h S hSA hc hcl hr
      exact ⟨children,hinj,hfresh,hexact,hsiblings,ih (by omega) hnext⟩

end FullQueue
