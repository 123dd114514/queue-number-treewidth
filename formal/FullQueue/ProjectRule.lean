import FullQueue.StayInProject
import FullQueue.ExtensionRule
import FullQueue.InitialRealization
import FullQueue.Realization

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

def publicRoots (_D : NormalizedSample H L) : Finset (P ⊕ C) := Finset.univ.map Function.Embedding.inr

theorem project_avoids_roots (A : Nat) (hA : D.NoPublicProject A) :
    ∀ v, D.project v = A → v ∉ D.publicRoots := by
  intro v hv
  cases v with
  | inl p => simp [publicRoots]
  | inr c => exact fun _ => hA c hv

theorem project_extension_rule {r A diag tail : Nat} (hr : 0 < r)
    (hA : D.NoPublicProject A) (hdiag : diag ≤ D.width ⟨A,A⟩) (hq : q ≤ 4)
    (hcost : q < r+diag) (hcap : 2*q*(r-1) < 49) :
    ExtensionRule r H D.publicRoots (fun v => D.project v = A) tail := by
  classical
  intro fuel X S hreserve hroots hSX hcard hclique hne hallowed
  obtain ⟨children,B,hinj,hfresh,hadj,hXB,hChildB,hnext⟩ :=
    reserve_step (depth := fuel+tail) hreserve S hSX hcard hclique hne
  have hpublic : ∀ c : C, Sum.inr c ∈ X := fun c => hroots (by simp [publicRoots])
  obtain ⟨priv,hpriv,heq⟩ := fresh_children_private X hpublic children hinj hfresh
  have hAdjPriv : ∀ i, ∀ v ∈ S, H.Adj (Sum.inl (priv i)) v := by
    intro i v hv
    rw [← heq i]
    exact hadj i v hv
  obtain ⟨i,hi⟩ := D.inside_child_of_diagonal S hcard hr hA hallowed priv hpriv hAdjPriv hdiag hq hcost hcap
  refine ⟨children i,B,hfresh i,?_,hadj i,hXB,hChildB i,hnext⟩
  · simpa only [heq i] using hi

theorem frame_in_project {S : Type} [Fintype S] [DecidableEq S] {r A diag tail : Nat}
    (F : RootedFrame r S) (hr : 0 < r) (hA : D.NoPublicProject A)
    (hdiag : diag ≤ D.width ⟨A,A⟩) (hq : q ≤ 4)
    (hcost : q < r+diag) (hcap : 2*q*(r-1) < 49)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve r H D.publicRoots (Fintype.card S+tail) X)
    (target : Fin r ↪ P ⊕ C)
    (hclique : ∀ i j, i ≠ j → H.Adj (target i) (target j))
    (hX : ∀ i, target i ∈ X) (hproj : ∀ i, D.project (target i) = A) :
    ∃ B : Finset (P ⊕ C), ∃ f : S ↪ P ⊕ C,
      X ⊆ B ∧ HasReserve r H D.publicRoots tail B ∧
      (∀ u v, F.graph.Adj u v → H.Adj (f u) (f v)) ∧
      (∀ v, D.project (f v) = A ∧ f v ∈ B) := by
  classical
  let R := PartialRealization.startFromRoots F (G := H) (Allowed := fun v => D.project v = A)
    hr target hclique hX hproj
  have hCount : (Finset.univ \ R.assigned).card ≤ Fintype.card S := by
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
  have hRule := D.project_extension_rule (tail := tail) hr hA hdiag hq hcost hcap
  obtain ⟨B,f,hXB,hreserveB,hinj,hedges,hallowed,_,_⟩ :=
    R.realize (Fintype.card S) tail hr hRule (D.project_avoids_roots A hA) hroots hreserve hCount
  exact ⟨B,⟨f,hinj⟩,hXB,hreserveB,hedges,hallowed⟩

end FullQueue.NormalizedSample
