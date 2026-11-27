import FullQueue.ProjectRule
import Mathlib.Data.List.Chain

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

/-- Build a finite path of locked fan children in the fixed saturated graph.
All selected vertices are fresh; the reserved tail survives the construction. -/
theorem locked_path (steps tail : Nat) (base X : Finset (P ⊕ C))
    (hbase : base ⊆ X) (hroots : D.publicRoots ⊆ X)
    (a y tip : P) (haX : Sum.inl a ∈ X) (hyX : Sum.inl y ∈ X) (htipX : Sum.inl tip ∈ X)
    (hay : H.Adj (Sum.inl a) (Sum.inl y))
    (hatip : H.Adj (Sum.inl a) (Sum.inl tip)) (hytip : H.Adj (Sum.inl y) (Sum.inl tip))
    (E : Nat) (hlock : ∀ x : P, Sum.inl x ∉ base →
      H.Adj (Sum.inl x) (Sum.inl a) → H.Adj (Sum.inl x) (Sum.inl y) → D.project (Sum.inl x)=E)
    (hreserve : HasReserve 3 H D.publicRoots (steps+tail) X) :
    ∃ B : Finset (P ⊕ C), ∃ zs : List P, X ⊆ B ∧ HasReserve 3 H D.publicRoots tail B ∧
      zs.length=steps ∧ zs.Nodup ∧
      (∀ z ∈ zs, Sum.inl z ∈ B ∧ Sum.inl z ∉ X ∧ D.project (Sum.inl z)=E ∧
        H.Adj (Sum.inl y) (Sum.inl z) ∧ H.Adj (Sum.inl a) (Sum.inl z)) ∧
      List.Chain' (fun u v : P => H.Adj (Sum.inl u) (Sum.inl v)) (tip :: zs) := by
  classical
  induction steps generalizing X tip with
  | zero =>
    exact ⟨X,[],Finset.Subset.refl _,by simpa using hreserve,rfl,by simp,by simp,by simp⟩
  | succ steps ih =>
    let face : Finset (P ⊕ C) := {Sum.inl a,Sum.inl y,Sum.inl tip}
    have hf : H.IsNClique 3 face := SimpleGraph.is3Clique_triple_iff.mpr ⟨hay,hatip,hytip⟩
    have hfX : face ⊆ X := by
      intro v hv
      simp only [face,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hfne : face ≠ D.publicRoots := by
      intro h
      have hm : Sum.inl a ∈ D.publicRoots := h ▸ (by simp [face])
      simp [publicRoots] at hm
    have hRes : HasReserve 3 H D.publicRoots (steps+tail+1) X := by
      convert hreserve using 1 <;> omega
    obtain ⟨children,B₁,hinj,hfresh,hadj,hXB₁,hChildrenB₁,hnext⟩ :=
      reserve_step hRes face hfX hf.card_eq hf.isClique hfne
    have hpublic : ∀ c : C, Sum.inr c ∈ X := fun c => hroots (by simp [publicRoots])
    obtain ⟨priv,_,heq⟩ := fresh_children_private X hpublic children hinj hfresh
    let x := priv 0
    have hxFresh : Sum.inl x ∉ X := by simpa only [heq 0] using hfresh 0
    have hxB₁ : Sum.inl x ∈ B₁ := by simpa only [heq 0] using hChildrenB₁ 0
    have hxa : H.Adj (Sum.inl x) (Sum.inl a) := by
      rw [← heq 0]
      exact hadj 0 _ (by simp [face])
    have hxy : H.Adj (Sum.inl x) (Sum.inl y) := by
      rw [← heq 0]
      exact hadj 0 _ (by simp [face])
    have hxtip : H.Adj (Sum.inl x) (Sum.inl tip) := by
      rw [← heq 0]
      exact hadj 0 _ (by simp [face])
    have hxColor : D.project (Sum.inl x)=E :=
      hlock x (fun h => hxFresh (hbase h)) hxa hxy
    obtain ⟨B,zs,hB₁B,hTail,hLen,hNd,hPoints,hChain⟩ :=
      ih B₁ (hbase.trans hXB₁) (hroots.trans hXB₁) x (hXB₁ haX) (hXB₁ hyX) hxB₁
        hxa.symm hxy.symm hnext
    refine ⟨B,x::zs,hXB₁.trans hB₁B,hTail,by simp [hLen],?_,?_,?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_,hNd⟩
      intro h
      exact (hPoints x h).2.1 hxB₁
    · intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z
        exact ⟨hB₁B hxB₁,hxFresh,hxColor,hxy.symm,hxa.symm⟩
      · have hh := hPoints z hz
        exact ⟨hh.1,fun h => hh.2.1 (hXB₁ h),hh.2.2⟩
    · exact List.chain'_cons.mpr ⟨hxtip.symm,hChain⟩

end FullQueue.NormalizedSample
