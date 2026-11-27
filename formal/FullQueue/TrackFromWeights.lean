import FullQueue.DegreeBounds
import FullQueue.TrackLayout
import FullQueue.CloneObstruction

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem crossing_edges_width (u v x y : P ⊕ C)
    (huv : H.Adj u v) (hxy : H.Adj x y)
    (hux : D.project u=D.project x) (hvy : D.project v=D.project y)
    (hne : D.project u ≠ D.project v)
    (hleft : D.rolePos u < D.rolePos x) (hright : D.rolePos y < D.rolePos v) :
    2 ≤ D.width ⟨min (D.project u) (D.project v),max (D.project u) (D.project v)⟩ := by
  by_cases hlt : D.project u < D.project v
  · have hproper1 := D.rolePos_lt_of_project_lt hlt
    have hlt2 : D.project x < D.project y := by omega
    have hproper2 := D.rolePos_lt_of_project_lt hlt2
    have hr : D.CellRainbow ⟨D.project u,D.project v⟩ [(u,v),(x,y)] := by
      simp [CellRainbow,IsRainbow,huv,hxy,hproper1,hproper2,hleft,hright,hux,hvy]
    have hh := D.length_le_width hr
    simpa only [List.length_cons,List.length_nil,Nat.min_eq_left hlt.le,Nat.max_eq_right hlt.le] using hh
  · have hlt' : D.project v < D.project u := by omega
    have hproper1 := D.rolePos_lt_of_project_lt hlt'
    have hlt2 : D.project y < D.project x := by omega
    have hproper2 := D.rolePos_lt_of_project_lt hlt2
    have hr : D.CellRainbow ⟨D.project v,D.project u⟩ [(y,x),(v,u)] := by
      simp [CellRainbow,IsRainbow,huv.symm,hxy.symm,hproper1,hproper2,hleft,hright,hux,hvy]
    have hh := D.length_le_width hr
    simpa only [List.length_cons,List.length_nil,Nat.min_eq_right hlt'.le,Nat.max_eq_left hlt'.le] using hh

noncomputable def trackLayoutOfUnit {V : Type} (G : SimpleGraph V) (f : V ↪ P ⊕ C)
    (hEdges : ∀ {u v}, G.Adj u v → H.Adj (f u) (f v))
    (hIndependent : ∀ {u v}, G.Adj u v → D.project (f u) ≠ D.project (f v))
    (hUnit : ∀ {u v}, G.Adj u v →
      D.width ⟨min (D.project (f u)) (D.project (f v)),max (D.project (f u)) (D.project (f v))⟩ ≤ 1) :
    TrackLayout G where
  track := fun v => D.project (f v)
  pos := fun v => D.rolePos (f v)
  independent := hIndependent
  pos_injective := fun _ h => f.injective (D.rolePos_injective h)
  no_cross := by
    intro u v x y huv hxy hux hvy hleft hright
    have h2 := D.crossing_edges_width (f u) (f v) (f x) (f y) (hEdges huv) (hEdges hxy)
      hux hvy (hIndependent huv) hleft hright
    have h1 := hUnit huv
    omega

theorem trackLayoutOfUnit_neighbor_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (f : V ↪ P ⊕ C) (hEdges : ∀ {u v}, G.Adj u v → H.Adj (f u) (f v))
    (hIndependent : ∀ {u v}, G.Adj u v → D.project (f u) ≠ D.project (f v))
    (hUnit : ∀ {u v}, G.Adj u v →
      D.width ⟨min (D.project (f u)) (D.project (f v)),max (D.project (f u)) (D.project (f v))⟩ ≤ 1)
    (hPrivate : ∀ v, D.NoPublicProject (D.project (f v))) (hq : q ≤ 4) :
    NeighborBound (D.trackLayoutOfUnit G f hEdges hIndependent hUnit) (2*q) := by
  classical
  intro u
  let labels := ((Finset.univ : Finset V).filter (fun v => G.Adj u v)).image (fun v => D.project (f v))
  have hP : ∀ E ∈ labels, D.NoPublicProject E := by
    intro E hE
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hE
    exact hPrivate v
  have hne : ∀ E ∈ labels, E ≠ D.project (f u) := by
    intro E hE
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hE
    exact (hIndependent (Finset.mem_filter.mp hv).2).symm
  have hPositive : ∀ E ∈ labels,
      0 < D.width ⟨min (D.project (f u)) E,max (D.project (f u)) E⟩ := by
    intro E hE
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hE
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (D.edge_positive_width (hEdges (Finset.mem_filter.mp hv).2))
  have hcard := D.neighbor_projects_card_le _ labels hq (hPrivate u) hP hne hPositive
  refine ⟨labels,hcard,?_⟩
  intro v huv
  exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩,rfl⟩

end FullQueue.NormalizedSample
