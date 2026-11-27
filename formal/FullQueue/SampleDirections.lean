import FullQueue.Layout
import FullQueue.ParallelGraph
import FullQueue.HomogeneousBlocks
import Mathlib.Combinatorics.SimpleGraph.Path

namespace FullQueue

structure HomogeneousSample (P : Type) where
  pos : Fin 6 → P → Nat
  injective : ∀ {i j u v}, pos i u = pos j v → i = j ∧ u = v
  internal : ∀ i u v, pos i u < pos i v ↔ pos 0 u < pos 0 v
  cross : ∀ i j, i < j → ∀ u v, pos i u < pos j v ↔ pos 0 u < pos 1 v

namespace HomogeneousSample

variable {P : Type} (S : HomogeneousSample P)

def Forward (u : P) : Prop := S.pos 0 u < S.pos 1 u

theorem forward_lt {u : P} (hu : S.Forward u) (i j : Fin 6) (hij : i < j) :
    S.pos i u < S.pos j u := (S.cross i j hij u u).mpr hu

theorem backward_lt {u : P} (hu : ¬ S.Forward u) (i j : Fin 6) (hij : i < j) :
    S.pos j u < S.pos i u := by
  have hn : ¬ S.pos i u < S.pos j u := fun h => hu ((S.cross i j hij u u).mp h)
  have hne : S.pos i u ≠ S.pos j u := by
    intro h
    exact (ne_of_lt hij) (S.injective h).1
  omega

def toIncreasing (h : ∀ u, S.Forward u) : IncreasingSample P where
  pos := S.pos
  injective := S.injective
  internal := S.internal
  cross := S.cross
  increasing := fun u i j hij => S.forward_lt (h u) i j hij

theorem opposite_directions_impossible (G : SimpleGraph P)
    (L : QueueLayout (Copies G 6) 4) (hpos : ∀ i u, S.pos i u = L.pos (i,u))
    {u v : P} (hadj : G.Adj u v) (hu : S.Forward u) (hv : ¬ S.Forward v) : False := by
  let castCopy : Fin 5 → Fin 6 := Fin.castLE (by decide)
  have hneq : S.pos 0 u ≠ S.pos 0 v := by
    intro h
    exact hadj.ne (S.injective h).2
  by_cases huv : S.pos 0 u < S.pos 0 v
  · let f : Fin 5 → (Fin 6 × P) × (Fin 6 × P) := fun i =>
      ((castCopy i,u),(castCopy i,v))
    let es := (List.finRange 5).map f
    have hr : IsRainbow (Copies G 6) L.pos es := by
      constructor
      · intro e he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
        refine ⟨⟨rfl,hadj⟩, ?_⟩
        change L.pos (castCopy i,u) < L.pos (castCopy i,v)
        rw [← hpos, ← hpos]
        exact (S.internal (castCopy i) u v).mpr huv
      · apply List.pairwise_map.mpr
        apply (List.pairwise_lt_finRange 5).imp
        intro i j hij
        have hij6 : castCopy i < castCopy j := hij
        have hul := S.forward_lt hu (castCopy i) (castCopy j) hij6
        have hvr := S.backward_lt hv (castCopy i) (castCopy j) hij6
        change L.pos (castCopy i,u) < L.pos (castCopy j,u) ∧
          L.pos (castCopy j,v) < L.pos (castCopy i,v)
        simpa only [hpos] using And.intro hul hvr
    have hb := L.rainbow_length_le es hr
    have hl : es.length = 5 := by simp [es]
    omega
  · have hvu : S.pos 0 v < S.pos 0 u := by omega
    let f : Fin 5 → (Fin 6 × P) × (Fin 6 × P) := fun i =>
      ((castCopy i,v),(castCopy i,u))
    let es := ((List.finRange 5).map f).reverse
    have hr : IsRainbow (Copies G 6) L.pos es := by
      constructor
      · intro e he
        have hem : e ∈ (List.finRange 5).map f := List.mem_reverse.mp he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hem
        refine ⟨⟨rfl,hadj.symm⟩, ?_⟩
        change L.pos (castCopy i,v) < L.pos (castCopy i,u)
        rw [← hpos, ← hpos]
        exact (S.internal (castCopy i) v u).mpr hvu
      · apply List.pairwise_reverse.mpr
        apply List.pairwise_map.mpr
        apply (List.pairwise_lt_finRange 5).imp
        intro i j hij
        have hij6 : castCopy i < castCopy j := hij
        have hul := S.forward_lt hu (castCopy i) (castCopy j) hij6
        have hvr := S.backward_lt hv (castCopy i) (castCopy j) hij6
        change L.pos (castCopy j,v) < L.pos (castCopy i,v) ∧
          L.pos (castCopy i,u) < L.pos (castCopy j,u)
        simpa only [hpos] using And.intro hvr hul
    have hb := L.rainbow_length_le es hr
    have hl : es.length = 5 := by simp [es]
    omega

theorem adjacent_direction_iff (G : SimpleGraph P)
    (L : QueueLayout (Copies G 6) 4) (hpos : ∀ i u, S.pos i u = L.pos (i,u))
    {u v : P} (hadj : G.Adj u v) : S.Forward u ↔ S.Forward v := by
  constructor
  · intro hu
    by_contra hv
    exact S.opposite_directions_impossible G L hpos hadj hu hv
  · intro hv
    by_contra hu
    exact S.opposite_directions_impossible G L hpos hadj.symm hv hu

theorem connected_direction_iff (G : SimpleGraph P) (hG : G.Preconnected)
    (L : QueueLayout (Copies G 6) 4) (hpos : ∀ i u, S.pos i u = L.pos (i,u))
    (u v : P) : S.Forward u ↔ S.Forward v := by
  obtain ⟨path⟩ := hG u v
  induction path with
  | nil => rfl
  | cons h _ ih => exact (S.adjacent_direction_iff G L hpos h).trans ih

def reverse : HomogeneousSample P where
  pos i u := S.pos i.rev u
  injective := by
    intro i j u v h
    have hh := S.injective h
    exact ⟨Fin.rev_injective hh.1, hh.2⟩
  internal := by
    intro i u v
    exact (S.internal i.rev u v).trans (S.internal (0 : Fin 6).rev u v).symm
  cross := by
    intro i j hij u v
    have hrev : j.rev < i.rev := by simpa using hij
    have hA := S.cross j.rev i.rev hrev v u
    have hB := S.cross 4 5 (by decide) v u
    have hneA : S.pos i.rev u ≠ S.pos j.rev v := by
      intro h
      have h' := Fin.rev_injective (S.injective h).1
      exact (ne_of_lt hij) h'
    have hneB : S.pos 5 u ≠ S.pos 4 v := by
      intro h
      exact (by decide : (5 : Fin 6) ≠ 4) (S.injective h).1
    change S.pos i.rev u < S.pos j.rev v ↔ S.pos 5 u < S.pos 4 v
    omega

theorem reverse_forward {u : P} (h : ¬ S.Forward u) : S.reverse.Forward u := by
  exact S.backward_lt h 4 5 (by decide)

theorem all_one_direction (G : SimpleGraph P) (hG : G.Preconnected) [Nonempty P]
    (L : QueueLayout (Copies G 6) 4) (hpos : ∀ i u, S.pos i u = L.pos (i,u)) :
    (∀ u, S.Forward u) ∨ (∀ u, S.reverse.Forward u) := by
  classical
  let u₀ : P := Classical.choice inferInstance
  by_cases h : S.Forward u₀
  · left
    intro u
    exact (S.connected_direction_iff G hG L hpos u₀ u).mp h
  · right
    intro u
    apply S.reverse_forward
    intro hu
    exact h ((S.connected_direction_iff G hG L hpos u₀ u).mpr hu)

end HomogeneousSample
end FullQueue
