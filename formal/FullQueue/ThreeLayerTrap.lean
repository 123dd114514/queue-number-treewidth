import FullQueue.ThreeLayerThird
import FullQueue.MonochromaticTriangle

namespace FullQueue.NormalizedSample

variable {P C : Type} {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem three_layer_side_cost (E M R : Nat)
    (hbetween : (E<M ∧ M<R) ∨ (R<M ∧ M<E))
    (hE : D.NoPublicProject E) (hM : D.NoPublicProject M) (hR : D.NoPublicProject R) :
    D.width ⟨min E R,max E R⟩ + D.width ⟨min E M,max E M⟩ + D.width ⟨M,M⟩ ≤ 4 ∧
    D.width ⟨min E R,max E R⟩ + D.width ⟨min M R,max M R⟩ + D.width ⟨M,M⟩ ≤ 4 := by
  rcases hbetween with ⟨hem,hmr⟩ | ⟨hrm,hme⟩
  · have her := lt_trans hem hmr
    simp only [Nat.min_eq_left hem.le,Nat.max_eq_right hem.le,
      Nat.min_eq_left hmr.le,Nat.max_eq_right hmr.le,
      Nat.min_eq_left her.le,Nat.max_eq_right her.le]
    constructor
    · exact D.three_private_cell_cost ⟨E,R⟩ ⟨E,M⟩ ⟨M,M⟩ (by decide)
        ⟨hE,hR⟩ ⟨hE,hM⟩ ⟨hM,hM⟩ ⟨le_refl _,hmr.le⟩ ⟨hem.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
    · exact D.three_private_cell_cost ⟨E,R⟩ ⟨M,R⟩ ⟨M,M⟩ (by decide)
        ⟨hE,hR⟩ ⟨hM,hR⟩ ⟨hM,hM⟩ ⟨hem.le,le_refl _⟩ ⟨le_refl _,hmr.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
  · have hre := lt_trans hrm hme
    simp only [Nat.min_eq_right hme.le,Nat.max_eq_left hme.le,
      Nat.min_eq_right hrm.le,Nat.max_eq_left hrm.le,
      Nat.min_eq_right hre.le,Nat.max_eq_left hre.le]
    constructor
    · exact D.three_private_cell_cost ⟨R,E⟩ ⟨M,E⟩ ⟨M,M⟩ (by decide)
        ⟨hR,hE⟩ ⟨hM,hE⟩ ⟨hM,hM⟩ ⟨hrm.le,le_refl _⟩ ⟨le_refl _,hme.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
    · exact D.three_private_cell_cost ⟨R,E⟩ ⟨R,M⟩ ⟨M,M⟩ (by decide)
        ⟨hR,hE⟩ ⟨hR,hM⟩ ⟨hM,hM⟩ ⟨le_refl _,hme.le⟩ ⟨hrm.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)

/-- In the three-layer trap, a neighbour of the singleton and the central
fan point is forced into the fan project. No independence of later vertices
is assumed. -/
theorem three_layer_fan_lock (E M R : Nat)
    (hbetween : (E<M ∧ M<R) ∨ (R<M ∧ M<E))
    (parents : Fin 2 → P) (r : P) (ys : Fin 5 → P)
    (hparents : Function.Injective parents)
    (hM : ∀ i, D.project (Sum.inl (parents i))=M)
    (hR : D.project (Sum.inl r)=R) (hE : ∀ j, D.project (Sum.inl (ys j))=E)
    (hys : StrictMono (fun j => D.rolePos (Sum.inl (ys j))))
    (hfan : ∀ i j, H.Adj (Sum.inl (parents i)) (Sum.inl (ys j)))
    (hrfan : ∀ j, H.Adj (Sum.inl r) (Sum.inl (ys j)))
    (hMR : 2 ≤ D.width ⟨min M R,max M R⟩)
    (hdiag : 1 ≤ D.width ⟨M,M⟩)
    (x : P) (hfresh : x ∉ Set.range parents) (hxr : x ≠ r)
    (hxa : H.Adj (Sum.inl x) (Sum.inl r))
    (hxy : H.Adj (Sum.inl x) (Sum.inl (ys 2))) :
    D.project (Sum.inl x)=E := by
  classical
  have hEM : E ≠ M := by rcases hbetween with h | h <;> omega
  have hRM : R ≠ M := by rcases hbetween with h | h <;> omega
  have hER : E ≠ R := by rcases hbetween with h | h <;> omega
  have hpE : D.NoPublicProject E := by simpa only [hE 0] using D.private_project (ys 0)
  have hpM : D.NoPublicProject M := by simpa only [hM 0] using D.private_project (parents 0)
  have hpR : D.NoPublicProject R := by simpa only [hR] using D.private_project r
  have hEMwide : 2 ≤ D.width ⟨min E M,max E M⟩ := by
    let cast : Fin 2 → Fin 5 := Fin.castLE (by decide)
    have hi : Function.Injective (fun i : Fin 2 => (Sum.inl (ys (cast i)) : P ⊕ C)) := by
      intro i j h
      exact Fin.castLE_injective (by decide) (hys.injective (congrArg D.rolePos h))
    have hw := D.complete_bipartite_width (fun i => Sum.inl (parents i))
      (fun i => Sum.inl (ys (cast i))) hM (fun i => hE _) hEM.symm
      (fun _ _ h => hparents (Sum.inl.inj h)) hi (fun i j => hfan i (cast j))
    simpa only [Nat.min_comm M E,Nat.max_comm M E] using hw
  have hERpos : 1 ≤ D.width ⟨min E R,max E R⟩ := by
    have hw := D.edge_positive_width (hrfan 0).symm
    simpa only [hE 0,hR] using hw
  have hcost := D.three_layer_side_cost E M R hbetween hpE hpM hpR
  by_cases hxM : D.project (Sum.inl x)=M
  · let u : Fin 3 → P ⊕ C := Fin.cons (Sum.inl x) (fun i => Sum.inl (parents i))
    have hnot : (Sum.inl x : P ⊕ C) ∉ Set.range (fun i => Sum.inl (parents i)) := by
      rintro ⟨i,hi⟩
      exact hfresh ⟨i,Sum.inl.inj hi⟩
    have hu : Function.Injective u := Fin.cons_injective_of_injective hnot
      (fun _ _ h => hparents (Sum.inl.inj h))
    have hup : ∀ i, D.project (u i)=M := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hxM
      · exact hM j
    have hOldFan : ∀ i : Fin 3, i ≠ 0 → ∀ j, H.Adj (u i) (Sum.inl (ys j)) := by
      intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro h; exact False.elim (h rfl)
      · intro _ j; exact hfan a j
    have hw := D.central_fan_width u (fun j => Sum.inl (ys j)) hup hE hEM.symm hu hys hOldFan hxy
    simp only [Nat.min_comm M E,Nat.max_comm M E] at hw
    omega
  by_cases hxR : D.project (Sum.inl x)=R
  · let u : Fin 2 → P ⊕ C := ![Sum.inl x,Sum.inl r]
    let ys' : Fin 3 → P ⊕ C := fun j => Sum.inl (ys ⟨j.val+1,by omega⟩)
    have hu : Function.Injective u := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hxr (Sum.inl.inj hij))
      · exact False.elim (hxr (Sum.inl.inj hij.symm))
      · rfl
    have hup : ∀ i, D.project (u i)=R := by intro i; fin_cases i <;> assumption
    have hyp : ∀ j, D.project (ys' j)=E := fun j => hE _
    have hymono : StrictMono (D.rolePos ∘ ys') := by
      intro i j hij
      apply hys
      change i.val+1 < j.val+1
      exact Nat.add_lt_add_right hij 1
    have hOldFan : ∀ i : Fin 2, i ≠ 0 → ∀ j, H.Adj (u i) (ys' j) := by
      intro i hi j
      fin_cases i
      · exact False.elim (hi rfl)
      · exact hrfan _
    have hw := D.central_fan_width u ys' hup hyp hER.symm hu hymono hOldFan hxy
    simp only [Nat.min_comm R E,Nat.max_comm R E] at hw
    omega
  by_cases hxE : D.project (Sum.inl x)=E
  · exact hxE
  · have hEX : 1 ≤ D.width ⟨min E (D.project (Sum.inl x)),max E (D.project (Sum.inl x))⟩ := by
      simpa only [hE 2] using D.edge_positive_width hxy.symm
    have hRX : 1 ≤ D.width ⟨min R (D.project (Sum.inl x)),max R (D.project (Sum.inl x))⟩ := by
      simpa only [hR] using D.edge_positive_width hxa.symm
    exact False.elim (D.three_layer_third_barrier E M R (D.project (Sum.inl x)) hbetween
      hxE hxM hxR hpE hpM hpR (D.private_project x) hEMwide hMR hERpos hdiag hEX hRX)

/-- Two further face extensions complete a forbidden monochromatic triangle
in the forced fan project. The seed dependency remains explicit. -/
theorem no_three_layer_fan [Fintype C] (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8+2) X)
    (E M R : Nat) (hbetween : (E<M ∧ M<R) ∨ (R<M ∧ M<E))
    (parents : Fin 2 → P) (r : P) (ys : Fin 5 → P)
    (hparents : Function.Injective parents)
    (hParentsX : ∀ i, Sum.inl (parents i) ∈ X) (hrX : Sum.inl r ∈ X)
    (hYsX : ∀ j, Sum.inl (ys j) ∈ X)
    (hM : ∀ i, D.project (Sum.inl (parents i))=M)
    (hR : D.project (Sum.inl r)=R) (hE : ∀ j, D.project (Sum.inl (ys j))=E)
    (hys : StrictMono (fun j => D.rolePos (Sum.inl (ys j))))
    (hpq : H.Adj (Sum.inl (parents 0)) (Sum.inl (parents 1)))
    (hpr : ∀ i, H.Adj (Sum.inl (parents i)) (Sum.inl r))
    (hfan : ∀ i j, H.Adj (Sum.inl (parents i)) (Sum.inl (ys j)))
    (hrfan : ∀ j, H.Adj (Sum.inl r) (Sum.inl (ys j)))
    (hMR : 2 ≤ D.width ⟨min M R,max M R⟩) : False := by
  classical
  have hdiag : 1 ≤ D.width ⟨M,M⟩ := by
    simpa only [hM 0,hM 1,Nat.min_self,Nat.max_self] using D.edge_positive_width hpq
  have hlock : ∀ x : P, Sum.inl x ∉ X → H.Adj (Sum.inl x) (Sum.inl r) →
      H.Adj (Sum.inl x) (Sum.inl (ys 2)) → D.project (Sum.inl x)=E := by
    intro x hx hxr hxy
    have hFresh : x ∉ Set.range parents := by
      rintro ⟨i,hi⟩
      exact hx (hi ▸ hParentsX i)
    have hne : x ≠ r := by intro he; exact hx (he.symm ▸ hrX)
    exact D.three_layer_fan_lock E M R hbetween parents r ys hparents hM hR hE hys
      hfan hrfan hMR hdiag x hFresh hne hxr hxy
  obtain ⟨B,zs,hXB,hTail,hLen,hNd,hPoints,hChain⟩ :=
    D.locked_path 2 (max (J.size+1) 8) X X (Finset.Subset.refl _) hroots
      r (ys 2) (parents 0) hrX (hYsX 2) (hParentsX 0)
      (hrfan 2) (hpr 0).symm (hfan 0 2).symm E hlock
      (by convert hreserve using 1 <;> omega)
  obtain ⟨z₁,z₂,hzs⟩ := List.length_eq_two.mp hLen
  have hz₁ := hPoints z₁ (by simp [hzs])
  have hz₂ := hPoints z₂ (by simp [hzs])
  have h12 : H.Adj (Sum.inl z₁) (Sum.inl z₂) := by
    have hh := hChain.tail
    simpa [hzs] using hh
  let triangle : Fin 3 → P := ![ys 2,z₁,z₂]
  have hTriClique : ∀ i j, i ≠ j → H.Adj (Sum.inl (triangle i)) (Sum.inl (triangle j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hz₁.2.2.2.1
    · exact hz₂.2.2.2.1
    · exact hz₁.2.2.2.1.symm
    · exact False.elim (hij rfl)
    · exact h12
    · exact hz₂.2.2.2.1.symm
    · exact h12.symm
    · exact False.elim (hij rfl)
  have hTriInj : Function.Injective triangle := by
    intro i j heq
    by_contra hne
    exact (hTriClique i j hne).ne (congrArg Sum.inl heq)
  have hTriX : ∀ i, Sum.inl (triangle i) ∈ B := by
    intro i
    fin_cases i
    · exact hXB (hYsX 2)
    · exact hz₁.1
    · exact hz₂.1
  have hTriE : ∀ i, D.project (Sum.inl (triangle i))=E := by
    intro i
    fin_cases i
    · exact hE 2
    · exact hz₁.2.2.1
    · exact hz₂.2.2.1
  exact D.no_monochromatic_triangle J c₀ hconn B (hroots.trans hXB) hTail
    triangle hTriInj hTriX hTriClique E hTriE

end FullQueue.NormalizedSample
