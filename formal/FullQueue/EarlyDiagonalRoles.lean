import FullQueue.EarlyDiagonal
import FullQueue.PrivateRoleFamilies

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem early_diagonal_roles_le_one (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8+3) X)
    (a b z : P ⊕ C) (haX : a∈X) (hbX : b∈X) (hzX : z∈X)
    (hab : H.Adj a b) (haz : H.Adj a z) (hbz : H.Adj b z)
    (A : Nat) (hA : D.NoPublicProject A) (haA : D.project a=A) (hbA : D.project b=A) :
    D.width ⟨A,A⟩≤1 := by
  obtain ⟨p,rfl⟩ := D.role_private_of_project A hA a haA
  obtain ⟨q,rfl⟩ := D.role_private_of_project A hA b hbA
  exact D.early_diagonal_le_one J c₀ hconn X hroots hreserve p q z haX hbX hzX hab haz hbz A haA hbA

end FullQueue.NormalizedSample
