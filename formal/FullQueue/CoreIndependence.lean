import FullQueue.CoreTriangleSeparation

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem core_private_edge_triangle_support {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (p q : P) (hp : Sum.inl p∈K.vertices) (hq : Sum.inl q∈K.vertices)
    (hpq : H.Adj (Sum.inl p) (Sum.inl q)) :
    ∃ z : P ⊕ C, z∈K.vertices ∧ H.Adj (Sum.inl p) z ∧ H.Adj (Sum.inl q) z := by
  classical
  letI := K.fintype
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hp
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hq
  change K.emb u=Sum.inl p at hu
  change K.emb v=Sum.inl q at hv
  have huRoot : u∉K.frame.roots := by
    intro huRoot
    have hh := K.root_image_mem u huRoot
    rw [hu] at hh
    simp [publicRoots] at hh
  have huv : K.frame.graph.Adj u v := K.emb.map_rel_iff'.mp (by
    change H.Adj (K.emb u) (K.emb v)
    simpa only [hu,hv] using hpq)
  obtain ⟨S,hS,huS,hvS⟩ := K.frame.edge_full_clique ⟨u,huRoot⟩ huv
  have hex : ∃ w∈S, w≠u ∧ w≠v := by
    by_contra hn
    have hsub : S⊆{u,v} := by
      intro w hw
      by_cases hwu : w=u
      · simp [hwu]
      · have hwv : w=v := by
          by_contra hnot
          exact hn ⟨w,hw,hwu,hnot⟩
        simp [hwv]
    have hc := Finset.card_le_card hsub
    have hcard := hS.card_eq
    have hp : ({u,v} : Finset K.V).card≤2 := by by_cases he : u=v <;> simp [he]
    omega
  obtain ⟨w,hw,hwu,hwv⟩ := hex
  refine ⟨K.emb w,K.image_mem w,?_,?_⟩
  · have hh := K.emb.map_rel_iff'.mpr (hS.isClique huS hw hwu.symm)
    change H.Adj (K.emb u) (K.emb w) at hh
    simpa only [hu] using hh
  · have hh := K.emb.map_rel_iff'.mpr (hS.isClique hvS hw hwv.symm)
    change H.Adj (K.emb v) (K.emb w) at hh
    simpa only [hv] using hh

/-- T17 independence, derived for an actual induced finite core. Every later
child used in the proof belongs to an explicitly extended core with enough
remaining reserve. -/
theorem core_private_edge_separates (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget J+3≤depth)
    (p q : P) (hp : Sum.inl p∈K.vertices) (hq : Sum.inl q∈K.vertices)
    (hpq : H.Adj (Sum.inl p) (Sum.inl q)) :
    D.project (Sum.inl p)≠D.project (Sum.inl q) := by
  classical
  intro heq
  let M := D.project (Sum.inl p)
  have hpM : D.project (Sum.inl p)=M := rfl
  have hqM : D.project (Sum.inl q)=M := heq.symm
  have hM : D.NoPublicProject M := D.private_project p
  have hBase : independenceBaseBudget J=J.size+max (J.size+1) 8+3 := rfl
  obtain ⟨z,hz,hpz,hqz⟩ := D.core_private_edge_triangle_support K p q hp hq hpq
  let K₀ := K.shorten hdepth
  let face := triangleEmbedding H (Sum.inl p) (Sum.inl q) z hpq hpz hqz
  have hFaceX : ∀ i, face i∈K₀.vertices := by intro i; fin_cases i <;> assumption
  have hFaceClique := triple_clique_family H (Sum.inl p) (Sum.inl q) z hpq hpz hqz
  obtain ⟨K₁,children,_,_,hOld,hChildX,hAdj⟩ := D.private_core_face_step K₀ face hFaceX hFaceClique
    (by simp [face,triangleEmbedding,publicRoots])
  let x := children 0
  have hpx : H.Adj (Sum.inl p) (Sum.inl x) := (hAdj 0 0).symm
  have hqx : H.Adj (Sum.inl q) (Sum.inl x) := (hAdj 0 1).symm
  by_cases hx : D.project (Sum.inl x)=M
  · let tri := triangleEmbedding H (Sum.inl p) (Sum.inl q) (Sum.inl x) hpq hpx hqx
    have hTriX : ∀ i, tri i∈K₁.vertices := by
      intro i
      fin_cases i
      · exact hOld hp
      · exact hOld hq
      · exact hChildX 0
    have hTriM : ∀ i, D.project (tri i)=M := by intro i; fin_cases i <;> assumption
    exact D.no_monochromatic_triangle_roles J c₀ hconn K₁.vertices K₁.roots_subset
      (reserve_shorten (by omega) K₁.reserve) tri hTriX
      (triple_clique_family H _ _ _ hpq hpx hqx) M hM hTriM
  · exact D.no_private_two_plus_one_triangle J c₀ hconn K₁ (le_refl _) p q x
      (hOld hp) (hOld hq) (hChildX 0) hpq hpx hqx M (D.project (Sum.inl x)) (Ne.symm hx) hpM hqM rfl

end FullQueue.NormalizedSample
