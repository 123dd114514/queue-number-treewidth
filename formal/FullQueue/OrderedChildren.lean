import FullQueue.CellWidth
import FullQueue.OrderedFamilies

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem ordered_children {m : Nat} (children : Fin 49 → P)
    (hinj : Function.Injective children) (I : Finset (Fin 49)) (hcard : m ≤ I.card) :
    ∃ ys : Fin m → P, StrictMono (fun i => D.rolePos (Sum.inl (ys i))) ∧
      ∀ i, ∃ j ∈ I, ys i = children j := by
  classical
  have hpos : ∀ u ∈ I, ∀ v ∈ I,
      D.rolePos (Sum.inl (children u)) = D.rolePos (Sum.inl (children v)) → u=v := by
    intro u hu v hv h
    exact hinj (Sum.inl.inj (D.rolePos_injective h))
  obtain ⟨order,horder,hmem,_,hmono⟩ :=
    sorted_finset I (fun j => D.rolePos (Sum.inl (children j))) hpos
  let cast : Fin m → Fin I.card := Fin.castLE hcard
  let ys : Fin m → P := fun i => children (order (cast i))
  refine ⟨ys,?_,?_⟩
  · intro i j hij
    have hh : cast i < cast j := hij
    exact hmono hh
  · intro i
    exact ⟨order (cast i),hmem _,rfl⟩

end FullQueue.NormalizedSample
