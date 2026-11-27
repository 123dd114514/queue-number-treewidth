import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

namespace FullQueue

variable {V : Type}

/-- A finite reserve of fresh 49-fold face extensions. It is a property of one
fixed graph: selecting children does not change that graph after seeing an order. -/
noncomputable def HasReserve (k : Nat) (G : SimpleGraph V) (roots : Finset V) :
    Nat → Finset V → Prop := by
  classical
  exact fun depth => Nat.rec (motive := fun _ => Finset V → Prop)
    (fun _ => True)
    (fun _ next A => ∀ S : Finset V, S ⊆ A → S.card = k → G.IsClique S → S ≠ roots →
      ∃ children : Fin 49 → V, Function.Injective children ∧
        (∀ i, children i ∉ A) ∧ (∀ i, ∀ v ∈ S, G.Adj (children i) v) ∧
        next (A ∪ Finset.univ.image children)) depth

theorem reserve_mono {k depth : Nat} {G : SimpleGraph V} {roots A B : Finset V}
    (hAB : A ⊆ B) (hB : HasReserve k G roots depth B) : HasReserve k G roots depth A := by
  classical
  induction depth generalizing A B with
  | zero => trivial
  | succ depth ih =>
    intro S hSA hcard hclique hroot
    obtain ⟨children,hinj,hfresh,hadj,hnext⟩ := hB S (hSA.trans hAB) hcard hclique hroot
    refine ⟨children,hinj,?_,hadj,?_⟩
    · intro i hi
      exact hfresh i (hAB hi)
    · exact ih (Finset.union_subset_union hAB (Finset.Subset.refl _)) hnext

theorem reserve_shorten {k depth smaller : Nat} {G : SimpleGraph V} {roots A : Finset V}
    (hs : smaller ≤ depth) (h : HasReserve k G roots depth A) :
    HasReserve k G roots smaller A := by
  classical
  induction smaller generalizing depth A with
  | zero => trivial
  | succ smaller ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      intro S hSA hc hcl hr
      obtain ⟨children,hinj,hfresh,hadj,hnext⟩ := h S hSA hc hcl hr
      exact ⟨children,hinj,hfresh,hadj,ih (by omega) hnext⟩

theorem reserve_step {k depth : Nat} {G : SimpleGraph V} {roots A : Finset V}
    (h : HasReserve k G roots (depth+1) A) (S : Finset V) (hSA : S ⊆ A)
    (hcard : S.card=k) (hclique : G.IsClique S) (hne : S≠roots) :
    ∃ children : Fin 49 → V, ∃ B : Finset V, Function.Injective children ∧
      (∀ i, children i ∉ A) ∧ (∀ i, ∀ v ∈ S, G.Adj (children i) v) ∧
      A ⊆ B ∧ (∀ i, children i ∈ B) ∧ HasReserve k G roots depth B := by
  classical
  obtain ⟨children,hinj,hfresh,hadj,hnext⟩ := h S hSA hcard hclique hne
  refine ⟨children,A ∪ Finset.univ.image children,hinj,hfresh,hadj,Finset.subset_union_left,?_,hnext⟩
  intro i
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem fresh_children_private {P C : Type} (A : Finset (P ⊕ C))
    (hroots : ∀ c : C, Sum.inr c ∈ A) (children : Fin 49 → P ⊕ C)
    (hinj : Function.Injective children) (hfresh : ∀ i, children i ∉ A) :
    ∃ priv : Fin 49 → P, Function.Injective priv ∧ ∀ i, children i = Sum.inl (priv i) := by
  classical
  have hex : ∀ i, ∃ p : P, children i = Sum.inl p := by
    intro i
    cases he : children i with
    | inl p => exact ⟨p,rfl⟩
    | inr c => exact False.elim (hfresh i (by rw [he]; exact hroots c))
  let priv : Fin 49 → P := fun i => Classical.choose (hex i)
  have heq : ∀ i, children i = Sum.inl (priv i) := fun i => Classical.choose_spec (hex i)
  refine ⟨priv,?_,heq⟩
  intro i j h
  apply hinj
  rw [heq i,heq j,h]

end FullQueue
