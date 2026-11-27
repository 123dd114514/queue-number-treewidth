import FullQueue.RootedFrame
import FullQueue.FanObstruction

namespace FullQueue

def fanRank : Option (Fin 7) → Nat
  | none => 0
  | some i => i.val+1

def fanPrevious (i : Fin 7) : Fin 7 := ⟨i.val-1,by have hi := i.isLt; omega⟩

theorem fanPrevious_eq_iff (i j : Fin 7) (hi : i ≠ 0) :
    fanPrevious i = j ↔ j.val+1=i.val := by
  rw [Fin.ext_iff]
  have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
  change i.val-1=j.val ↔ j.val+1=i.val
  omega

def fanParents : Option (Fin 7) → Finset (Option (Fin 7))
  | none => ∅
  | some i => if i=0 then ∅ else {none,some (fanPrevious i)}

def fanRoots : Finset (Option (Fin 7)) := {none,some 0}

theorem fanRank_injective : Function.Injective fanRank := by
  intro x y h
  cases x with
  | none => cases y <;> simp [fanRank] at h ⊢
  | some i =>
    cases y with
    | none => simp [fanRank] at h
    | some j =>
      change i.val+1=j.val+1 at h
      exact congrArg some (Fin.ext (Nat.add_right_cancel h))

theorem fanEarlier (v u : Option (Fin 7)) (h : u ∈ fanParents v) : fanRank u < fanRank v := by
  cases v with
  | none => simp [fanParents] at h
  | some i =>
    by_cases hi : i=0
    · simp [fanParents,hi] at h
    · have hm : u=none ∨ u=some (fanPrevious i) := by simpa [fanParents,hi] using h
      rcases hm with rfl | rfl
      · simp [fanRank]
      · have hp : 0 < i.val := by
          have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega
        change i.val-1+1 < i.val+1
        omega

def fanFrameGraph : SimpleGraph (Option (Fin 7)) := frameGraph fanRoots fanRank fanParents fanEarlier

theorem fanFrameGraph_eq : fanFrameGraph = fanGraph := by
  ext x y
  cases x with
  | none =>
    cases y with
    | none => simp [fanFrameGraph,frameGraph,fanRoots,fanParents,fanGraph]
    | some j =>
      by_cases hj : j=0 <;> simp [fanFrameGraph,frameGraph,fanRoots,fanParents,fanGraph,hj]
  | some i =>
    cases y with
    | none =>
      by_cases hi : i=0 <;> simp [fanFrameGraph,frameGraph,fanRoots,fanParents,fanGraph,hi]
    | some j =>
      by_cases hi : i=0 <;> by_cases hj : j=0
      · subst i; subst j
        simp [fanFrameGraph,frameGraph,fanRoots,fanParents,fanGraph]
      · subst i
        have hprev : (0 : Fin 7)=fanPrevious j ↔ (0 : Fin 7).val+1=j.val :=
          eq_comm.trans (fanPrevious_eq_iff j 0 hj)
        simp [fanFrameGraph,frameGraph,fanRoots,fanParents,fanGraph,hj,hprev]
      · subst j
        have hprev : (0 : Fin 7)=fanPrevious i ↔ (0 : Fin 7).val+1=i.val :=
          eq_comm.trans (fanPrevious_eq_iff i 0 hi)
        simp [fanFrameGraph,frameGraph,fanRoots,fanParents,fanGraph,hi,hprev]
      · have hprev1 : i=fanPrevious j ↔ i.val+1=j.val :=
          eq_comm.trans (fanPrevious_eq_iff j i hj)
        have hprev2 : j=fanPrevious i ↔ j.val+1=i.val :=
          eq_comm.trans (fanPrevious_eq_iff i j hi)
        simp [fanFrameGraph,frameGraph,fanRoots,fanParents,fanGraph,hi,hj,hprev1,hprev2]

def fanFrame : RootedFrame 2 (Option (Fin 7)) where
  roots := fanRoots
  rank := fanRank
  rank_injective := fanRank_injective
  parents := fanParents
  earlier := fanEarlier
  root_card := by simp [fanRoots]
  root_parents := by
    intro v hv
    have hh : v=none ∨ v=some 0 := by simpa [fanRoots] using hv
    rcases hh with rfl | rfl <;> simp [fanParents]
  root_before := by
    intro u hu v hv
    have hRoot : fanRank u ≤ 1 := by
      have hh : u=none ∨ u=some 0 := by simpa [fanRoots] using hu
      rcases hh with rfl | rfl <;> simp [fanRank]
    have hNonroot : 1 < fanRank v := by
      cases v with
      | none => simp [fanRoots] at hv
      | some i =>
        have hi : i ≠ 0 := by intro h; subst i; simp [fanRoots] at hv
        have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
        change 1 < i.val+1
        omega
    omega
  parent_card := by
    intro v hv
    cases v with
    | none => simp [fanRoots] at hv
    | some i =>
      have hi : i ≠ 0 := by intro h; subst i; simp [fanRoots] at hv
      simp [fanParents,hi]
  parent_clique := by
    intro v hv
    change fanFrameGraph.IsClique (fanParents v)
    rw [fanFrameGraph_eq]
    cases v with
    | none => simp [fanParents]
    | some i =>
      by_cases hi : i=0
      · simp [fanParents,hi]
      · simp only [fanParents,if_neg hi,Finset.coe_pair]
        exact SimpleGraph.isClique_pair.mpr (fun _ => trivial)

theorem fanFrame_no_one_queue : ¬ HasQueueLayout fanFrame.graph 1 := by
  have heq : fanFrame.graph = fanGraph := fanFrameGraph_eq
  rw [heq]
  exact fan_no_one_queue

end FullQueue
