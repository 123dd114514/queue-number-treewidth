import FullQueue.TwoQueueUnit
import FullQueue.FrameCliqueSupport
import FullQueue.TrackFromWeights

namespace FullQueue

theorem RootedFrame.edge_triangle_support {S : Type} [Fintype S] (F : RootedFrame 2 S)
    (hex : ∃ a, a ∉ F.roots) {u v : S} (huv : F.graph.Adj u v) :
    ∃ w, F.graph.Adj u w ∧ F.graph.Adj v w := by
  classical
  obtain ⟨K,hK,huK,hvK⟩ := F.edge_full_clique hex huv
  have hthird : ∃ w ∈ K, w≠u ∧ w≠v := by
    by_contra hn
    have hsub : K ⊆ {u,v} := by
      intro w hw
      by_cases hwu : w=u
      · simp [hwu]
      · have hwv : w=v := by
          by_contra hwv
          exact hn ⟨w,hw,hwu,hwv⟩
        simp [hwv]
    have hc := Finset.card_le_card hsub
    have hp : ({u,v} : Finset S).card ≤ 2 := by
      by_cases he : u=v <;> simp [he]
    have hk := hK.card_eq
    omega
  obtain ⟨w,hw,hwu,hwv⟩ := hthird
  exact ⟨w,hK.isClique huK hw hwu.symm,hK.isClique hvK hw hwv.symm⟩

namespace NormalizedSample

variable {P C S : Type} [Fintype C] [Fintype S] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 2} (D : NormalizedSample H L)

/-- A private finite 2-tree carrying the neighbour-track obstruction rules out
the assumed two-queue sample, using the internally proved normalization. -/
theorem no_two_queue_private_frame (F : RootedFrame 2 S)
    (hex : ∃ a, a ∉ F.roots)
    (hbad : ∀ T : TrackLayout F.graph, ¬ NeighborBound T 4)
    (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 2 H D.publicRoots 8 X)
    (f : S ↪ P) (hfX : ∀ v, Sum.inl (f v) ∈ X)
    (hEdges : ∀ {u v}, F.graph.Adj u v → H.Adj (Sum.inl (f u)) (Sum.inl (f v))) : False := by
  classical
  let ff : S ↪ P ⊕ C := f.trans Function.Embedding.inl
  have hIndependent : ∀ {u v}, F.graph.Adj u v → D.project (ff u) ≠ D.project (ff v) := by
    intro u v huv
    exact D.two_queue_private_edge_separates c₀ hconn X hroots hreserve
      (f u) (f v) (hfX u) (hfX v) (hEdges huv)
  have hUnit : ∀ {u v}, F.graph.Adj u v →
      D.width ⟨min (D.project (ff u)) (D.project (ff v)),max (D.project (ff u)) (D.project (ff v))⟩ ≤ 1 := by
    intro u v huv
    obtain ⟨w,huw,hvw⟩ := F.edge_triangle_support hex huv
    exact D.private_triangle_unit c₀ hconn X hroots hreserve (f u) (f v) (f w)
      (hfX u) (hfX v) (hfX w) (hEdges huv) (hEdges huw) (hEdges hvw)
  let T := D.trackLayoutOfUnit F.graph ff hEdges hIndependent hUnit
  have hb : NeighborBound T 4 := D.trackLayoutOfUnit_neighbor_bound F.graph ff hEdges hIndependent hUnit
    (fun v => D.private_project (f v)) (by decide)
  exact hbad T hb

end NormalizedSample
end FullQueue
