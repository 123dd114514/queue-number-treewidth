import FullQueue.ProjectRule
import FullQueue.FourSeed
import FullQueue.ProjectBoundary
import FullQueue.CliqueWidth
import FullQueue.RainbowColoring

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- The monochromatic-K4 step of T15, with the finite seed explicitly exposed.
It embeds the seed using the proved finite extension rule and uses an actual
four-edge rainbow; no normalization result is assumed. -/
theorem no_monochromatic_K4 (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots J.size X)
    (u : Fin 4 → P) (hinj : Function.Injective u)
    (hX : ∀ i, Sum.inl (u i) ∈ X)
    (hclique : ∀ i j, i ≠ j → H.Adj (Sum.inl (u i)) (Sum.inl (u j)))
    (A : Nat) (hproj : ∀ i, D.project (Sum.inl (u i)) = A) : False := by
  classical
  letI : Fintype J.S := J.fintype
  have hprivate : D.NoPublicProject A := by simpa only [hproj 0] using D.private_project (u 0)
  have hroleinj : Function.Injective (fun i : Fin 4 => (Sum.inl (u i) : P ⊕ C)) :=
    fun _ _ h => hinj (Sum.inl.inj h)
  have hdiag : 2 ≤ D.width ⟨A,A⟩ := D.monochromatic_clique_width (fun i => Sum.inl (u i))
    hproj hroleinj hclique
  let cast : Fin 3 ↪ Fin 4 := ⟨Fin.castLE (by decide),Fin.castLE_injective (by decide)⟩
  let target : Fin 3 ↪ P ⊕ C := {
    toFun := fun i => Sum.inl (u (cast i))
    inj' := fun _ _ h => cast.injective (hinj (Sum.inl.inj h)) }
  have hTargetClique : ∀ i j, i ≠ j → H.Adj (target i) (target j) :=
    fun _ _ h => hclique _ _ (cast.injective.ne h)
  have hTargetX : ∀ i, target i ∈ X := fun i => hX (cast i)
  have hTargetProject : ∀ i, D.project (target i) = A := fun i => hproj (cast i)
  have hRes : HasReserve 3 H D.publicRoots (Fintype.card J.S+0) X := by simpa [FourSeed.size] using hreserve
  obtain ⟨B,f,_,_,hedges,hf⟩ := D.frame_in_project J.frame (diag := 2) (tail := 0)
    (by decide) hprivate hdiag (by decide) (by decide) (by decide)
    X hroots hRes target hTargetClique hTargetX hTargetProject
  obtain ⟨es,hr,hlen⟩ := forced_rainbow_of_no_layout J.frame.graph (D.rolePos ∘ f) 3 J.no_layout
    (D.rolePos_injective.comp f.injective)
  have hmapped := rainbow_map f D.rolePos es (fun {u v} h => hedges u v h) hr
  have hcell : D.CellRainbow ⟨A,A⟩ (es.map (fun e => (f e.1,f e.2))) := by
    refine ⟨hmapped,?_⟩
    intro e he
    obtain ⟨e',_,rfl⟩ := List.mem_map.mp he
    exact ⟨(hf e'.1).1,(hf e'.2).1⟩
  have hWidth := D.length_le_width hcell
  simp only [List.length_map,hlen] at hWidth
  have hProtected := D.diagonal_protected (u 0) c₀ (hconn _ _)
  simp only [hproj 0] at hProtected
  omega

end FullQueue.NormalizedSample
