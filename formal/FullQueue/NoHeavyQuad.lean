import FullQueue.LeftPairHeavy

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- All heavy pairs are excluded from an early private K4. Whole sibling
batches reduce the reserve use to seven rounds; the independence tail is
kept at every intermediate core. No global outer-light normalization or
heavy-pair antichain is assumed. -/
theorem no_heavy_ordered_core_quad (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+7))
    (hdepth : independenceBaseBudget J+3≤depth) (Q : OrderedCoreQuad D K)
    (a b : Fin 4) (hab : a≠b)
    (hHeavy : 2≤D.width ⟨min (Q.layer a) (Q.layer b),max (Q.layer a) (Q.layer b)⟩) : False := by
  classical
  obtain ⟨K₁,hOld₁,hBC⟩ := D.middle_heavy_promotion J c₀ hconn K (by omega) Q a b hab hHeavy
  let Q₁ := Q.lift K₁ hOld₁
  obtain ⟨K₂,f,hOld₂,hfX,hf,hfA,hfB,hfC⟩ := D.heavy_quad_left_exit J c₀ hconn K₁ (by omega) Q₁ hBC
  let Q₂ := Q.lift K₂ (hOld₁.trans hOld₂)
  obtain ⟨K₃,hOld₃,hFB⟩ := D.left_pair_heavy J c₀ hconn K₂ (by omega) Q₂ hBC f hfX hf hfA hfB hfC
  let Q₃ := Q.lift K₃ ((hOld₁.trans hOld₂).trans hOld₃)
  let QF := Q₃.prepend K₃ (Finset.Subset.refl _) f (hOld₃ hfX) hf hfA hfB hfC
  have hFA : D.project (Sum.inl f)<Q.layer 0 := hf
  have hAB : Q.layer 0<Q.layer 1 := Q.ordered (by decide)
  have hBCord : Q.layer 1<Q.layer 2 := Q.ordered (by decide)
  have hFBord : D.project (Sum.inl f)<Q.layer 1 := lt_trans hFA hAB
  have hFCord : D.project (Sum.inl f)<Q.layer 2 := lt_trans hFBord hBCord
  have hHeavyF : 2≤D.width ⟨min (QF.layer 0) (QF.layer 2),max (QF.layer 0) (QF.layer 2)⟩ := by
    change 2≤D.width ⟨min (D.project (Sum.inl f)) (Q.layer 1),max (D.project (Sum.inl f)) (Q.layer 1)⟩
    simpa only [Nat.min_eq_left hFBord.le,Nat.max_eq_right hFBord.le] using hFB
  obtain ⟨_,_,hABheavy⟩ := D.middle_heavy_promotion J c₀ hconn K₃ hdepth QF 0 2 (by decide) hHeavyF
  change 2≤D.width ⟨Q.layer 0,Q.layer 1⟩ at hABheavy
  have hFC : 1≤D.width ⟨D.project (Sum.inl f),Q.layer 2⟩ := by
    have hp := D.edge_positive_width hfC
    change 1≤D.width ⟨min (D.project (Sum.inl f)) (Q.layer 2),max (D.project (Sum.inl f)) (Q.layer 2)⟩ at hp
    simpa only [Nat.min_eq_left hFCord.le,Nat.max_eq_right hFCord.le] using hp
  have hCost := D.three_private_cell_cost
    ⟨D.project (Sum.inl f),Q.layer 2⟩ ⟨D.project (Sum.inl f),Q.layer 1⟩ ⟨Q.layer 0,Q.layer 1⟩ (by decide)
    ⟨D.private_project f,D.private_project (Q.vertex 2)⟩
    ⟨D.private_project f,D.private_project (Q.vertex 1)⟩
    ⟨D.private_project (Q.vertex 0),D.private_project (Q.vertex 1)⟩
    ⟨le_refl _,hBCord.le⟩ ⟨hFA.le,le_refl _⟩
    (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
    (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
    (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
  change 2≤D.width ⟨D.project (Sum.inl f),Q.layer 1⟩ at hFB
  omega

end FullQueue.NormalizedSample
