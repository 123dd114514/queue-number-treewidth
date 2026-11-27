import FullQueue.TwoQueueIndependence

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 2} (D : NormalizedSample H L)

theorem ordered_triangle_unit (A B E : Nat) (hAB : A < B) (hAE : A ≠ E) (hBE : B ≠ E)
    (hA : D.NoPublicProject A) (hB : D.NoPublicProject B) (hE : D.NoPublicProject E)
    (hWAE : 1 ≤ D.width ⟨min A E,max A E⟩) (hWBE : 1 ≤ D.width ⟨min B E,max B E⟩) :
    D.width ⟨A,B⟩ ≤ 1 := by
  by_cases hEA : E < A
  · have hi : QueueAudit.Inside ⟨E,B⟩ ⟨A,B⟩ := ⟨hEA.le,Nat.le_refl _⟩
    have hn : (⟨E,B⟩ : QueueAudit.Cell) ≠ ⟨A,B⟩ := by intro h; have hh := congrArg QueueAudit.Cell.left h; change E=A at hh; omega
    have hc := D.two_cell_cost ⟨E,B⟩ ⟨A,B⟩ hi hn (D.private_compatible ⟨hE,hB⟩)
    have hEB : E < B := lt_trans hEA hAB
    simp only [Nat.min_eq_right hEB.le,Nat.max_eq_left hEB.le] at hWBE
    omega
  by_cases hBE' : B < E
  · have hi : QueueAudit.Inside ⟨A,E⟩ ⟨A,B⟩ := ⟨Nat.le_refl _,hBE'.le⟩
    have hn : (⟨A,E⟩ : QueueAudit.Cell) ≠ ⟨A,B⟩ := by intro h; have hh := congrArg QueueAudit.Cell.right h; change E=B at hh; omega
    have hc := D.two_cell_cost ⟨A,E⟩ ⟨A,B⟩ hi hn (D.private_compatible ⟨hA,hE⟩)
    have hAE' : A < E := lt_trans hAB hBE'
    simp only [Nat.min_eq_left hAE'.le,Nat.max_eq_right hAE'.le] at hWAE
    omega
  · have hMid1 : A < E := by omega
    have hMid2 : E < B := by omega
    have hi : QueueAudit.Inside ⟨A,B⟩ ⟨A,E⟩ := ⟨Nat.le_refl _,hMid2.le⟩
    have hn : (⟨A,B⟩ : QueueAudit.Cell) ≠ ⟨A,E⟩ := by intro h; have hh := congrArg QueueAudit.Cell.right h; change B=E at hh; omega
    have hc := D.two_cell_cost ⟨A,B⟩ ⟨A,E⟩ hi hn (D.private_compatible ⟨hA,hB⟩)
    simp only [Nat.min_eq_left hMid1.le,Nat.max_eq_right hMid1.le] at hWAE
    omega

theorem private_triangle_unit (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 2 H D.publicRoots 8 X)
    (u v w : P) (hu : Sum.inl u ∈ X) (hv : Sum.inl v ∈ X) (hw : Sum.inl w ∈ X)
    (huv : H.Adj (Sum.inl u) (Sum.inl v)) (huw : H.Adj (Sum.inl u) (Sum.inl w))
    (hvw : H.Adj (Sum.inl v) (Sum.inl w)) :
    D.width ⟨min (D.project (Sum.inl u)) (D.project (Sum.inl v)),
      max (D.project (Sum.inl u)) (D.project (Sum.inl v))⟩ ≤ 1 := by
  have hAB := D.two_queue_private_edge_separates c₀ hconn X hroots hreserve u v hu hv huv
  have hAE := D.two_queue_private_edge_separates c₀ hconn X hroots hreserve u w hu hw huw
  have hBE := D.two_queue_private_edge_separates c₀ hconn X hroots hreserve v w hv hw hvw
  have hWAE := D.edge_positive_width huw
  have hWBE := D.edge_positive_width hvw
  by_cases hlt : D.project (Sum.inl u) < D.project (Sum.inl v)
  · have hh := D.ordered_triangle_unit _ _ _ hlt hAE hBE
      (D.private_project u) (D.private_project v) (D.private_project w) hWAE hWBE
    simpa only [Nat.min_eq_left hlt.le,Nat.max_eq_right hlt.le] using hh
  · have hlt' : D.project (Sum.inl v) < D.project (Sum.inl u) := by omega
    have hh := D.ordered_triangle_unit _ _ _ hlt' hBE hAE
      (D.private_project v) (D.private_project u) (D.private_project w) hWBE hWAE
    simpa only [Nat.min_eq_right hlt'.le,Nat.max_eq_left hlt'.le] using hh

end FullQueue.NormalizedSample
