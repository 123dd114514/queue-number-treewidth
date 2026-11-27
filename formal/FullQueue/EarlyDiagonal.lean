import FullQueue.MonochromaticTriangle

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem early_diagonal_le_one (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8+3) X)
    (a b : P) (z : P ⊕ C) (haX : Sum.inl a ∈ X) (hbX : Sum.inl b ∈ X) (hzX : z ∈ X)
    (hab : H.Adj (Sum.inl a) (Sum.inl b)) (haz : H.Adj (Sum.inl a) z) (hbz : H.Adj (Sum.inl b) z)
    (A : Nat) (haA : D.project (Sum.inl a)=A) (hbA : D.project (Sum.inl b)=A) :
    D.width ⟨A,A⟩ ≤ 1 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hdiag : 2 ≤ D.width ⟨A,A⟩ := by omega
  let d := max (J.size+1) 8
  let parents : Fin 2 → P := ![a,b]
  have hinj : Function.Injective parents := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hab.ne (congrArg Sum.inl h))
    · exact False.elim (hab.ne (congrArg Sum.inl h.symm))
    · rfl
  have hParentClique : ∀ i j, i ≠ j → H.Adj (Sum.inl (parents i)) (Sum.inl (parents j)) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact False.elim (h rfl)
    · exact hab
    · exact hab.symm
    · exact False.elim (h rfl)
  have hParentsX : ∀ i, Sum.inl (parents i) ∈ X := by intro i; fin_cases i <;> assumption
  have hParentsA : ∀ i, D.project (Sum.inl (parents i))=A := by intro i; fin_cases i <;> assumption
  let face : Finset (P ⊕ C) := {Sum.inl a,Sum.inl b,z}
  have hf : H.IsNClique 3 face := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,haz,hbz⟩
  have hfX : face ⊆ X := by
    intro v hv
    simp only [face,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hfne : face ≠ D.publicRoots := by
    intro h
    have hm : Sum.inl a ∈ D.publicRoots := h ▸ (by simp [face])
    simp [publicRoots] at hm
  have hRes : HasReserve 3 H D.publicRoots ((d+2)+1) X := hreserve
  obtain ⟨children,B,hinjChildren,hfresh,hadj,hXB,hChildrenB,hNext⟩ :=
    reserve_step hRes face hfX hf.card_eq hf.isClique hfne
  have hRootsB := hroots.trans hXB
  have hpublic : ∀ c : C, Sum.inr c ∈ X := fun c => hroots (by simp [publicRoots])
  obtain ⟨priv,hpriv,heq⟩ := fresh_children_private X hpublic children hinjChildren hfresh
  have hPrivB : ∀ i, Sum.inl (priv i) ∈ B := by intro i; simpa only [heq i] using hChildrenB i
  have hParentsB : ∀ i, Sum.inl (parents i) ∈ B := fun i => hXB (hParentsX i)
  have hAdjParents : ∀ i j, H.Adj (Sum.inl (priv i)) (Sum.inl (parents j)) := by
    intro i j
    rw [← heq i]
    apply hadj i
    fin_cases j <;> simp [parents,face]
  have hNoInside : ∀ i, D.project (Sum.inl (priv i)) ≠ A := by
    intro i hi
    have hnot : priv i ∉ Set.range parents := by
      rintro ⟨j,hj⟩
      apply hfresh i
      rw [heq i,← hj]
      exact hParentsX j
    let tri : Fin 3 → P := Fin.cons (priv i) parents
    have hTriInj : Function.Injective tri := Fin.cons_injective_of_injective hnot hinj
    have hTriClique : ∀ u v, u ≠ v → H.Adj (Sum.inl (tri u)) (Sum.inl (tri v)) :=
      cons_clique_family (H.comap Sum.inl) parents (priv i) hParentClique (hAdjParents i)
    have hTriX : ∀ j, Sum.inl (tri j) ∈ B := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hPrivB i
      · exact hParentsB j
    have hTriA : ∀ j, D.project (Sum.inl (tri j))=A := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hi
      · exact hParentsA j
    exact D.no_monochromatic_triangle J c₀ hconn B hRootsB
      (reserve_shorten (by omega) hNext) tri hTriInj hTriX hTriClique A hTriA
  have hOutside : ∀ i, D.project (Sum.inl (priv i)) ≠ D.project (Sum.inl a) := by
    intro i h
    exact hNoInside i (h.trans haA)
  obtain ⟨E,hE,hEA,I,hI,hFiber⟩ := D.many_children_same_project a priv (by decide)
    (fun i => (hAdjParents i 0).symm) hOutside 4 (by decide)
  have hENA : E ≠ A := by simpa only [haA] using hEA
  have hAE : A ≠ E := hENA.symm
  obtain ⟨ys,hys,hChoose⟩ := D.ordered_children (m := 5) priv hpriv I (by omega)
  have hYProject : ∀ j, D.project (Sum.inl (ys j))=E := by
    intro j
    obtain ⟨i,hi,he⟩ := hChoose j
    rw [he]
    exact hFiber i hi
  have hYB : ∀ j, Sum.inl (ys j) ∈ B := by
    intro j
    obtain ⟨i,hi,he⟩ := hChoose j
    rw [he]
    exact hPrivB i
  have hYAdj : ∀ i j, H.Adj (Sum.inl (parents i)) (Sum.inl (ys j)) := by
    intro i j
    obtain ⟨r,hr,he⟩ := hChoose j
    rw [he]
    exact (hAdjParents r i).symm
  let cast : Fin 2 → Fin 5 := Fin.castLE (by decide)
  have hYTwoInj : Function.Injective (fun i : Fin 2 => (Sum.inl (ys (cast i)) : P ⊕ C)) := by
    intro i j h
    exact Fin.castLE_injective (by decide) (hys.injective (congrArg D.rolePos h))
  have hpInj : Function.Injective (fun i => (Sum.inl (parents i) : P ⊕ C)) := fun _ _ h => hinj (Sum.inl.inj h)
  have hCross : 2 ≤ D.width ⟨min A E,max A E⟩ :=
    D.complete_bipartite_width (fun i => Sum.inl (parents i)) (fun i => Sum.inl (ys (cast i)))
      hParentsA (fun i => hYProject (cast i)) hAE hpInj hYTwoInj (fun i j => hYAdj i (cast j))
  have hLock : ∀ x : P, Sum.inl x ∉ B → H.Adj (Sum.inl x) (Sum.inl a) →
      H.Adj (Sum.inl x) (Sum.inl (ys 2)) → D.project (Sum.inl x)=E := by
    intro x hx hxa hxy
    have hnot : x ∉ Set.range parents := by
      rintro ⟨i,hi⟩
      apply hx
      rw [← hi]
      exact hParentsB i
    exact D.fan_lock (r := 2) (diag := 2) (by decide) parents ys hinj hParentsA hYProject hAE hYAdj hys
      hCross hdiag (by decide) (by decide) x hnot (by simpa [parents] using hxa) hxy
  have hResPath : HasReserve 3 H D.publicRoots (2+d) B := by convert hNext using 1 <;> omega
  obtain ⟨Bfinal,zs,hBBfinal,hTail,hLen,hNd,hPoints,hChain⟩ := D.locked_path 2 d B B (Finset.Subset.refl _)
    hRootsB a (ys 2) b (hXB haX) (hYB 2) (hXB hbX)
    (hYAdj 0 2) hab (hYAdj 1 2).symm E hLock hResPath
  cases zs with
  | nil => simp at hLen
  | cons z₁ zs =>
    cases zs with
    | nil => simp at hLen
    | cons z₂ rest =>
      have hRest : rest=[] := by
        apply List.length_eq_zero.mp
        simpa using hLen
      subst rest
      have hP₁ := hPoints z₁ (by simp)
      have hP₂ := hPoints z₂ (by simp)
      have hzz : H.Adj (Sum.inl z₁) (Sum.inl z₂) := (List.chain'_cons.mp hChain.tail).1
      let pair : Fin 2 → P := ![z₁,z₂]
      have hPairInj : Function.Injective pair := by
        have hne : z₁ ≠ z₂ := by simpa using hNd
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [pair]
      have hPairClique : ∀ i j, i ≠ j → H.Adj (Sum.inl (pair i)) (Sum.inl (pair j)) := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact hzz
        · exact hzz.symm
        · exact False.elim (hij rfl)
      have hNewAdj : ∀ i, H.Adj (Sum.inl (ys 2)) (Sum.inl (pair i)) := by
        intro i
        fin_cases i
        · exact hP₁.2.2.2.1
        · exact hP₂.2.2.2.1
      have hNot : ys 2 ∉ Set.range pair := by
        rintro ⟨i,hi⟩
        have h := hNewAdj i
        rw [hi] at h
        exact H.loopless _ h
      let tri : Fin 3 → P := Fin.cons (ys 2) pair
      have hTriInj : Function.Injective tri := Fin.cons_injective_of_injective hNot hPairInj
      have hTriClique := cons_clique_family (H.comap Sum.inl) pair (ys 2) hPairClique hNewAdj
      have hTriX : ∀ i, Sum.inl (tri i) ∈ Bfinal := by
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hBBfinal (hYB 2)
        · fin_cases i
          · exact hP₁.1
          · exact hP₂.1
      have hTriProj : ∀ i, D.project (Sum.inl (tri i))=E := by
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hYProject 2
        · fin_cases i
          · exact hP₁.2.2.1
          · exact hP₂.2.2.1
      exact D.no_monochromatic_triangle J c₀ hconn Bfinal (hRootsB.trans hBBfinal)
        hTail tri hTriInj hTriX hTriClique E hTriProj

end FullQueue.NormalizedSample
