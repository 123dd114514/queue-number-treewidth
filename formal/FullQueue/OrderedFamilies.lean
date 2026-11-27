import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace FullQueue

/-- A fresh wrapper avoids inheriting the unrelated order on an index type. -/
structure OrderWrapper (α : Type) where
  val : α

def OrderWrapper.equiv (α : Type) : OrderWrapper α ≃ α where
  toFun := OrderWrapper.val
  invFun := OrderWrapper.mk
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

instance {α : Type} [Fintype α] : Fintype (OrderWrapper α) :=
  Fintype.ofEquiv α (OrderWrapper.equiv α).symm

theorem OrderWrapper.val_injective {α : Type} : Function.Injective (OrderWrapper.val (α := α)) :=
  (OrderWrapper.equiv α).injective

theorem sorted_family {P : Type} {m : Nat} (f : Fin m → P) (pos : P → Nat)
    (hinj : Function.Injective (pos ∘ f)) :
    ∃ σ : Equiv.Perm (Fin m), StrictMono (fun i => pos (f (σ i))) := by
  letI : LinearOrder (OrderWrapper (Fin m)) :=
    LinearOrder.lift' (fun i => pos (f i.val)) (by
      intro i j h
      apply OrderWrapper.val_injective
      exact hinj h)
  have hc : Fintype.card (OrderWrapper (Fin m)) = m := by
    rw [Fintype.card_congr (OrderWrapper.equiv (Fin m))]
    simp
  let e := Fintype.orderIsoFinOfCardEq (OrderWrapper (Fin m)) hc
  let σ : Equiv.Perm (Fin m) := e.toEquiv.trans (OrderWrapper.equiv (Fin m))
  refine ⟨σ,?_⟩
  intro i j hij
  change pos (f ((e i).val)) < pos (f ((e j).val))
  have hle : e i ≤ e j := e.map_rel_iff'.mpr hij.le
  have hne : e i ≠ e j := fun h => (ne_of_lt hij) (e.injective h)
  have hh : e i < e j := lt_of_le_of_ne hle hne
  exact hh

theorem sorted_finset {P : Type} (S : Finset P) (pos : P → Nat)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, pos u = pos v → u = v) :
    ∃ f : Fin S.card → P, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ (∀ u ∈ S, ∃ i, f i = u) ∧ StrictMono (pos ∘ f) := by
  classical
  letI : LinearOrder (OrderWrapper {u // u ∈ S}) :=
    LinearOrder.lift' (fun i => pos i.val.val) (by
      intro i j h
      apply OrderWrapper.val_injective
      apply Subtype.ext
      exact hinj _ i.val.property _ j.val.property h)
  have hc : Fintype.card (OrderWrapper {u // u ∈ S}) = S.card := by
    rw [Fintype.card_congr (OrderWrapper.equiv {u // u ∈ S})]
    simp
  let e := Fintype.orderIsoFinOfCardEq (OrderWrapper {u // u ∈ S}) hc
  let f : Fin S.card → P := fun i => (e i).val.val
  have hmono : StrictMono (pos ∘ f) := fun _ _ h => e.strictMono h
  refine ⟨f, ?_, fun i => (e i).val.property, ?_, hmono⟩
  · intro i j h
    exact hmono.injective (congrArg pos h)
  · intro u hu
    let a : OrderWrapper {u // u ∈ S} := ⟨⟨u,hu⟩⟩
    refine ⟨e.symm a,?_⟩
    change (e (e.symm a)).val.val = u
    rw [e.apply_symm_apply]

end FullQueue
