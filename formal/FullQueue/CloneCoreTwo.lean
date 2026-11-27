import FullQueue.RootedFrame
import FullQueue.FrameDecomposition
import FullQueue.CloneObstruction
import FullQueue.StarTracks

namespace FullQueue

abbrev CoreTwoVertex := Fin 2 ⊕ (Fin 9 × Fin 8)

namespace CoreTwo

def root (i : Fin 2) : CoreTwoVertex := Sum.inl i
def node (a : Fin 9) (j : Fin 8) : CoreTwoVertex := Sum.inr (a,j)
def apex (a : Fin 9) : CoreTwoVertex := node a 0

def roots : Finset CoreTwoVertex := {root 0,root 1}

def rank : CoreTwoVertex → Nat
  | Sum.inl i => i.val
  | Sum.inr (a,j) => 2+8*a.val+j.val

def parents : CoreTwoVertex → Finset CoreTwoVertex
  | Sum.inl _ => ∅
  | Sum.inr (a,j) =>
      ![{root 0,root 1},{node a 0,root 1},
        {node a 0,node a 1},{node a 0,node a 2},
        {node a 0,node a 1},{node a 0,node a 4},
        {node a 0,node a 1},{node a 0,node a 6}] j

theorem rank_injective : Function.Injective rank := by
  intro x y he
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (Fin.ext he)
    | inr z =>
      have hi := i.isLt
      change i.val=2+8*z.1.val+z.2.val at he
      omega
  | inr x =>
    cases y with
    | inl i =>
      have hi := i.isLt
      change 2+8*x.1.val+x.2.val=i.val at he
      omega
    | inr y =>
      have hx := x.2.isLt
      have hy := y.2.isLt
      change 2+8*x.1.val+x.2.val=2+8*y.1.val+y.2.val at he
      have ha : x.1=y.1 := Fin.ext (by omega)
      have hj : x.2=y.2 := Fin.ext (by omega)
      exact congrArg Sum.inr (Prod.ext ha hj)

theorem earlier (v u : CoreTwoVertex) (h : u ∈ parents v) : rank u < rank v := by
  cases v with
  | inl i => simp [parents] at h
  | inr z =>
    obtain ⟨a,j⟩ := z
    fin_cases j <;>
      simp only [parents,Matrix.cons_val_zero',Matrix.cons_val_succ',Finset.mem_insert,Finset.mem_singleton] at h <;>
      rcases h with rfl | rfl <;> simp only [rank,root,node] <;> omega

def graphData : SimpleGraph CoreTwoVertex := frameGraph roots rank parents earlier

theorem parent_clique (v : CoreTwoVertex) (hv : v ∉ roots) : graphData.IsClique (parents v) := by
  cases v with
  | inl i => simp [parents]
  | inr z =>
    obtain ⟨a,j⟩ := z
    fin_cases j <;>
      simp only [parents,Matrix.cons_val_zero',Matrix.cons_val_succ',Finset.coe_insert,Finset.coe_singleton] <;>
      apply SimpleGraph.isClique_pair.mpr <;>
      intro _ <;> simp [graphData,frameGraph,parents,roots,root,node]

def frame : RootedFrame 2 CoreTwoVertex where
  roots := roots
  rank := rank
  rank_injective := rank_injective
  parents := parents
  earlier := earlier
  root_card := by simp [roots,root]
  root_parents := by
    intro v hv
    simp only [roots,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> rfl
  root_before := by
    intro u hu v hv
    simp only [roots,Finset.mem_insert,Finset.mem_singleton] at hu
    cases v with
    | inl i => fin_cases i <;> simp [roots,root] at hv
    | inr z => rcases hu with rfl | rfl <;> simp only [rank,root] <;> omega
  parent_card := by
    intro v hv
    cases v with
    | inl i => fin_cases i <;> simp [roots,root] at hv
    | inr z => obtain ⟨a,j⟩ := z; fin_cases j <;> simp [parents,node,root]
  parent_clique := parent_clique

abbrev graph : SimpleGraph CoreTwoVertex := frame.graph

theorem root_adj (i j : Fin 2) (hij : i≠j) : graph.Adj (root i) (root j) := by
  have hi : root i ∈ roots := by fin_cases i <;> simp [roots]
  have hj : root j ∈ roots := by fin_cases j <;> simp [roots]
  exact Or.inl ⟨hi,hj,fun h => hij (Sum.inl.inj h)⟩

theorem root_apex (i : Fin 2) (a : Fin 9) : graph.Adj (root i) (apex a) := by
  apply frame.parent_adj
  fin_cases i <;> simp [frame,parents,apex,root,node]

def starIndex : StarVertex → Fin 8
  | none => 1
  | some (i,false) => ⟨2+2*i.val,by omega⟩
  | some (i,true) => ⟨3+2*i.val,by omega⟩

theorem starIndex_ne_zero (s : StarVertex) : starIndex s ≠ 0 := by
  cases s with
  | none => decide
  | some z => obtain ⟨i,b⟩ := z; cases b <;> simp only [starIndex,ne_eq,Fin.ext_iff] <;> omega

theorem starIndex_injective : Function.Injective starIndex := by
  intro s t he
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some z =>
      obtain ⟨i,b⟩ := z
      cases b <;> have hh := congrArg Fin.val he <;> simp only [starIndex] at hh <;> omega
  | some z =>
    obtain ⟨i,b⟩ := z
    cases t with
    | none => cases b <;> have hh := congrArg Fin.val he <;> simp only [starIndex] at hh <;> omega
    | some z =>
      obtain ⟨j,c⟩ := z
      cases b <;> cases c <;> have hh := congrArg Fin.val he <;> simp only [starIndex] at hh
      · exact congrArg (fun k => some (k,false)) (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg (fun k => some (k,true)) (Fin.ext (by omega))

def starEmb (a : Fin 9) : StarVertex ↪ CoreTwoVertex where
  toFun := fun s => node a (starIndex s)
  inj' := by
    intro s t h
    exact starIndex_injective (congrArg Prod.snd (Sum.inr.inj h))

theorem star_apex (a : Fin 9) (s : StarVertex) : graph.Adj (starEmb a s) (apex a) := by
  have hm : apex a ∈ parents (starEmb a s) := by
    cases s with
    | none => simp [starEmb,starIndex,parents,apex,node]
    | some z =>
      obtain ⟨i,b⟩ := z
      fin_cases i <;> cases b <;> simp [starEmb,starIndex,parents,apex,node]
  exact (frame.parent_adj hm).symm

theorem star_edges (a : Fin 9) {s t : StarVertex} (h : starGraph.Adj s t) :
    graph.Adj (starEmb a s) (starEmb a t) := by
  cases s with
  | none =>
    cases t with
    | none => exact False.elim h
    | some z =>
      obtain ⟨i,b⟩ := z
      have hb : b=false := h
      subst b
      apply frame.parent_adj
      fin_cases i <;> simp [frame,starEmb,starIndex,parents,node]
  | some z =>
    obtain ⟨i,b⟩ := z
    cases t with
    | none =>
      have hb : b=false := h
      subst b
      apply SimpleGraph.Adj.symm
      apply frame.parent_adj
      fin_cases i <;> simp [frame,starEmb,starIndex,parents,node]
    | some z =>
      obtain ⟨j,c⟩ := z
      have hh : i=j ∧ b≠c := h
      obtain ⟨rfl,hbc⟩ := hh
      cases b <;> cases c
      · exact False.elim (hbc rfl)
      · apply frame.parent_adj
        fin_cases i <;> simp [frame,starEmb,starIndex,parents,node]
      · apply SimpleGraph.Adj.symm
        apply frame.parent_adj
        fin_cases i <;> simp [frame,starEmb,starIndex,parents,node]
      · exact False.elim (hbc rfl)

/-- This actual finite 2-tree has no track layout with at most four neighbour
track labels at every vertex. All attached obstructions are proved internally. -/
theorem no_neighbor_bound_four (T : TrackLayout graph) : ¬ NeighborBound T 4 := by
  classical
  let rs := [root 0,root 1]
  let aa := (List.finRange 9).map apex
  have haInj : Function.Injective apex := by intro a b h; exact congrArg Prod.fst (Sum.inr.inj h)
  have haMem : ∀ a, a ∈ aa → ∃ i, a=apex i := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨i,rfl⟩
  let part : CoreTwoVertex → CoreTwoVertex → Prop :=
    fun a v => ∃ i : Fin 9, a=apex i ∧ ∃ s : StarVertex, v=starEmb i s
  refine clone_neighbor_obstruction T 4 3 rs aa (root 0) (by simp [rs])
    (by simp [rs,root]) ((List.nodup_finRange 9).map haInj) (by simp [aa]) (by simp [rs])
    ?_ ?_ part ?_ ?_
  · intro p hp q hq hpq
    simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact False.elim (hpq rfl)
    · exact root_adj 0 1 (by decide)
    · exact root_adj 1 0 (by decide)
    · exact False.elim (hpq rfl)
  · intro a ha p hp
    obtain ⟨i,rfl⟩ := haMem a ha
    simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> exact root_apex _ i
  · intro a ha v hv
    obtain ⟨i,rfl,s,rfl⟩ := hv
    refine ⟨star_apex i s,?_⟩
    intro p hp
    simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> simp [starEmb,root,node]
  · intro a ha
    obtain ⟨i,rfl⟩ := haMem a ha
    let Ts := T.restrict (starEmb i) (fun h => star_edges i h)
    obtain ⟨vs,hlen,hnd⟩ := star_needs_three_tracks.witness Ts
    refine ⟨vs.map (starEmb i),by simp [hlen],?_,?_⟩
    · simpa only [List.map_map] using hnd
    · intro v hv
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
      exact ⟨i,rfl,s,rfl⟩

theorem needs_six_tracks : NeedsTracks graph 6 :=
  needs_tracks_of_no_neighbor_bound 4 no_neighbor_bound_four

theorem treewidth_at_most_two : HasTreewidthAtMost graph 2 := frame.hasTreewidthAtMost

end CoreTwo
end FullQueue
