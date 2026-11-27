import FullQueue.TrackLayout
import FullQueue.OrderedFamilies

namespace FullQueue

abbrev StarVertex := Option (Fin 3 × Bool)

def starGraph : SimpleGraph StarVertex where
  Adj x y := match x,y with
    | none,none => False
    | none,some (_,b) => b = false
    | some (_,b),none => b = false
    | some (i,b),some (j,c) => i=j ∧ b≠c
  symm x y h := by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless x := by cases x <;> simp

def starMiddle (i : Fin 3) : StarVertex := some (i,false)
def starLeaf (i : Fin 3) : StarVertex := some (i,true)

theorem star_center_middle (i : Fin 3) : starGraph.Adj none (starMiddle i) := rfl
theorem star_middle_leaf (i : Fin 3) : starGraph.Adj (starMiddle i) (starLeaf i) := by simp [starGraph,starMiddle,starLeaf]

theorem star_three_distinct (T : TrackLayout starGraph) :
    ∃ a b c : StarVertex, T.track a ≠ T.track b ∧ T.track a ≠ T.track c ∧ T.track b ≠ T.track c := by
  classical
  apply Classical.byContradiction
  intro hn
  have hmids : ∀ i j, T.track (starMiddle i) = T.track (starMiddle j) := by
    intro i j
    apply Classical.byContradiction
    intro h
    exact hn ⟨none,starMiddle i,starMiddle j,
      T.independent (star_center_middle i),T.independent (star_center_middle j),h⟩
  have hleaves : ∀ i, T.track (starLeaf i) = T.track none := by
    intro i
    apply Classical.byContradiction
    intro h
    exact hn ⟨none,starMiddle i,starLeaf i,T.independent (star_center_middle i),
      Ne.symm h,T.independent (star_middle_leaf i)⟩
  have hpos : Function.Injective (T.pos ∘ starMiddle) := by
    intro i j h
    have hv := T.pos_injective (hmids i j) h
    exact congrArg Prod.fst (Option.some.inj hv)
  obtain ⟨σ,hσ⟩ := sorted_family starMiddle T.pos hpos
  exact QueueAudit.subdivided_three_star T.toAudit none
    (starMiddle (σ 0)) (starMiddle (σ 1)) (starMiddle (σ 2)) (starLeaf (σ 1))
    (hmids (σ 0) (σ 1)) (hmids (σ 1) (σ 2)) (hleaves (σ 1)).symm
    (hσ (by decide : (0 : Fin 3) < 1)) (hσ (by decide : (1 : Fin 3) < 2))
    (star_center_middle (σ 0)) (star_center_middle (σ 2)) (star_middle_leaf (σ 1)).symm
    (by simp [starLeaf])

theorem star_needs_three_tracks : NeedsTracks starGraph 3 := by
  intro T labels hcover
  obtain ⟨a,b,c,hab,hac,hbc⟩ := star_three_distinct T
  have hcard : ({T.track a,T.track b,T.track c} : Finset Nat).card = 3 := by
    simp [hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  have hsub : ({T.track a,T.track b,T.track c} : Finset Nat) ⊆ labels := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact hcover _
  have h := Finset.card_le_card hsub
  omega

end FullQueue
