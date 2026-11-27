import FullQueue.NoTwoProjectBag

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem no_two_project_core_clique (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget J≤depth)
    (A B : Nat) (hA : D.NoPublicProject A) (hB : D.NoPublicProject B)
    (u : Fin 4 ↪ P ⊕ C) (hX : ∀ i, u i∈K.vertices)
    (hClique : ∀ i j, i≠j → H.Adj (u i) (u j))
    (hProj : ∀ i, D.project (u i)=A ∨ D.project (u i)=B) : False := by
  classical
  letI := K.fintype
  have hex : ∀ i, ∃ v : K.V, K.emb v=u i := by
    intro i
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp (hX i)
    exact ⟨v,hv⟩
  let f : Fin 4 ↪ K.V := {
    toFun := fun i => Classical.choose (hex i)
    inj' := by
      intro i j he
      apply u.injective
      rw [← Classical.choose_spec (hex i),← Classical.choose_spec (hex j)]
      exact congrArg K.emb he }
  have hf : ∀ i, K.emb (f i)=u i := fun i => Classical.choose_spec (hex i)
  let S := Finset.univ.map f
  have hS : K.frame.graph.IsClique S := by
    intro v hv w hw hvw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hw
    apply K.emb.map_rel_iff'.mp
    change H.Adj (K.emb (f i)) (K.emb (f j))
    rw [hf i,hf j]
    exact hClique i j (fun he => hvw (congrArg f he))
  obtain ⟨t,hCover,hTip⟩ := K.frame.clique_bag S hS
  cases t with
  | none =>
    have hsub : S⊆K.frame.roots := hCover
    have hCard := Finset.card_le_card hsub
    have hc : S.card=4 := by simp [S]
    rw [K.frame.root_card,hc] at hCard
    omega
  | some v =>
    have hv := (hTip v rfl).2
    have hEq : S=K.frame.bag (some v) := Finset.eq_of_subset_of_card_le hCover (by
      rw [(K.frame.nonroot_bag_clique v hv).card_eq]
      simp [S])
    apply D.no_two_project_core_bag J c₀ hconn K hdepth A B hA hB v
    intro w hw
    rw [← hEq] at hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
    simpa only [hf i] using hProj i

/-- Extend an actual face while keeping the induced source core and exposing
its actual private child family. -/
theorem private_core_face_step {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+1))
    (u : Fin 3 ↪ P ⊕ C) (hX : ∀ i, u i∈K.vertices)
    (hClique : ∀ i j, i≠j → H.Adj (u i) (u j)) (hNoRoot : u 0∉D.publicRoots) :
    ∃ K' : CoreState 3 H D.publicRoots depth, ∃ children : Fin 49 → P,
      Function.Injective children ∧ (∀ i, Sum.inl (children i)∉K.vertices) ∧
      K.vertices⊆K'.vertices ∧ (∀ i, Sum.inl (children i)∈K'.vertices) ∧
      ∀ i j, H.Adj (Sum.inl (children i)) (u j) := by
  classical
  letI : DecidableEq (P ⊕ C) := Classical.decEq _
  let S := Finset.univ.map u
  have hSX : S⊆K.vertices := by intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv; exact hX i
  have hCard : S.card=3 := by simp [S]
  have hS := family_clique_finset H u hClique
  have hNe : S≠D.publicRoots := by
    intro he
    exact hNoRoot (he ▸ Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩)
  obtain ⟨K',raw,hinj,hfresh,hexact,_,hVertices⟩ := K.step S hSX hCard hS hNe
  have hpublic : ∀ c : C, Sum.inr c∈K.vertices := fun c => K.roots_subset (by simp [publicRoots])
  obtain ⟨children,hchildren,heq⟩ := fresh_children_private K.vertices hpublic raw hinj hfresh
  refine ⟨K',children,hchildren,?_,?_,?_,?_⟩
  · intro i; simpa only [heq i] using hfresh i
  · rw [hVertices]
    exact Finset.subset_union_left
  · intro i
    rw [hVertices,← heq i]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · intro i j
    rw [← heq i]
    exact (hexact i (u j) (hX j)).mpr (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem no_two_project_core_face_child (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget J≤depth)
    (A B : Nat) (hA : D.NoPublicProject A) (hB : D.NoPublicProject B)
    (u : Fin 3 ↪ P ⊕ C) (hX : ∀ i, u i∈K.vertices)
    (hClique : ∀ i j, i≠j → H.Adj (u i) (u j))
    (hProj : ∀ i, D.project (u i)=A ∨ D.project (u i)=B)
    (x : P ⊕ C) (hxX : x∈K.vertices) (hadj : ∀ i, H.Adj x (u i))
    (hxProj : D.project x=A ∨ D.project x=B) : False := by
  let four : Fin 4 → P ⊕ C := Fin.cons x u
  have hfour := cons_clique_family H u x hClique hadj
  let u₄ := cliqueFamilyEmbedding H four hfour
  have hFourX : ∀ i, u₄ i∈K.vertices := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hxX
    · exact hX j
  have hFourProj : ∀ i, D.project (u₄ i)=A ∨ D.project (u₄ i)=B := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hxProj
    · exact hProj j
  exact D.no_two_project_core_clique J c₀ hconn K hdepth A B hA hB u₄ hFourX hfour hFourProj

end FullQueue.NormalizedSample
