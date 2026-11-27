import FullQueue.MonochromaticTriangle

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem role_private_of_project (A : Nat) (hA : D.NoPublicProject A)
    (v : P ⊕ C) (hv : D.project v=A) : ∃ p : P, v=Sum.inl p := by
  cases v with
  | inl p => exact ⟨p,rfl⟩
  | inr c => exact False.elim (hA c hv)

theorem private_family_of_projects {m : Nat} (u : Fin m → P ⊕ C)
    (hpriv : ∀ i, D.NoPublicProject (D.project (u i))) :
    ∃ v : Fin m → P, ∀ i, u i=Sum.inl (v i) := by
  classical
  have hex : ∀ i, ∃ p : P, u i=Sum.inl p := fun i => D.role_private_of_project _ (hpriv i) (u i) rfl
  exact ⟨fun i => Classical.choose (hex i),fun i => Classical.choose_spec (hex i)⟩

end FullQueue.NormalizedSample

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem no_monochromatic_triangle_roles (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8) X)
    (u : Fin 3 ↪ P ⊕ C) (hX : ∀ i, u i ∈ X)
    (hclique : ∀ i j, i≠j → H.Adj (u i) (u j))
    (A : Nat) (hA : D.NoPublicProject A) (hproj : ∀ i, D.project (u i)=A) : False := by
  obtain ⟨v,hv⟩ := D.private_family_of_projects u (fun i => hproj i ▸ hA)
  have hvinj : Function.Injective v := by
    intro i j he
    apply u.injective
    rw [hv i,hv j,he]
  exact D.no_monochromatic_triangle J c₀ hconn X hroots hreserve v hvinj
    (fun i => hv i ▸ hX i) (by intro i j hij; simpa only [hv i,hv j] using hclique i j hij)
    A (by intro i; simpa only [hv i] using hproj i)

end FullQueue.NormalizedSample
