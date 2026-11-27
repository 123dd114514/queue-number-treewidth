import FullQueue.FrameDecomposition
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace FullQueue

def coneGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | none,none => False
    | none,some _ => True
    | some _,none => True
    | some u,some v => G.Adj u v
  symm x y h := by cases x <;> cases y <;> first | exact h | exact h.symm
  loopless x := by cases x with
    | none => exact id
    | some v => exact G.loopless v

namespace RootedFrame

variable {V : Type} {k : Nat} (F : FullQueue.RootedFrame k V)

noncomputable def coneRoots : Finset (Option V) := by
  classical
  exact insert none (F.roots.map Function.Embedding.some)

def coneRank : Option V → Nat
  | none => 0
  | some v => F.rank v+1

noncomputable def coneParents : Option V → Finset (Option V) := by
  classical
  exact fun x => match x with
    | none => ∅
    | some v => if v ∈ F.roots then ∅ else insert none ((F.parents v).map Function.Embedding.some)

theorem coneRank_injective : Function.Injective F.coneRank := by
  intro x y h
  cases x with
  | none => cases y <;> simp [coneRank] at h ⊢
  | some u =>
    cases y with
    | none => simp [coneRank] at h
    | some v =>
      change F.rank u+1=F.rank v+1 at h
      exact congrArg some (F.rank_injective (Nat.add_right_cancel h))

theorem coneEarlier (x y : Option V) (h : y ∈ F.coneParents x) : F.coneRank y < F.coneRank x := by
  classical
  cases x with
  | none => simp [coneParents] at h
  | some v =>
    by_cases hv : v ∈ F.roots
    · simp [coneParents,hv] at h
    · have hm : y=none ∨ y ∈ (F.parents v).map Function.Embedding.some := by simpa [coneParents,hv] using h
      rcases hm with rfl | hm
      · simp [coneRank]
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hm
        have hr := F.earlier v u hu
        change F.rank u+1 < F.rank v+1
        omega

noncomputable def coneGraphData : SimpleGraph (Option V) :=
  frameGraph F.coneRoots F.coneRank F.coneParents F.coneEarlier

theorem coneGraphData_eq : F.coneGraphData = coneGraph F.graph := by
  classical
  ext x y
  cases x with
  | none =>
    cases y with
    | none => simp [coneGraphData,frameGraph,coneRoots,coneParents,coneGraph]
    | some v =>
      by_cases hv : v ∈ F.roots <;>
        simp [coneGraphData,frameGraph,coneRoots,coneParents,coneGraph,hv]
  | some u =>
    cases y with
    | none =>
      by_cases hu : u ∈ F.roots <;>
        simp [coneGraphData,frameGraph,coneRoots,coneParents,coneGraph,hu]
    | some v =>
      by_cases hu : u ∈ F.roots <;> by_cases hv : v ∈ F.roots
      all_goals simp [coneGraphData,frameGraph,coneRoots,coneParents,coneGraph,graph,hu,hv,F.root_parents]

noncomputable def cone : FullQueue.RootedFrame (k+1) (Option V) where
  roots := F.coneRoots
  rank := F.coneRank
  rank_injective := F.coneRank_injective
  parents := F.coneParents
  earlier := F.coneEarlier
  root_card := by
    classical
    simp [coneRoots,F.root_card]
  root_parents := by
    classical
    intro x hx
    cases x with
    | none => simp [coneParents]
    | some v =>
      have hv : v ∈ F.roots := by simpa [coneRoots] using hx
      simp [coneParents,hv]
  root_before := by
    classical
    intro x hx y hy
    cases y with
    | none => simp [coneRoots] at hy
    | some v =>
      have hv : v ∉ F.roots := by simpa [coneRoots] using hy
      cases x with
      | none => simp [coneRank]
      | some u =>
        have hu : u ∈ F.roots := by simpa [coneRoots] using hx
        have hr := F.root_before u hu v hv
        change F.rank u+1 < F.rank v+1
        omega
  parent_card := by
    classical
    intro x hx
    cases x with
    | none => simp [coneRoots] at hx
    | some v =>
      have hv : v ∉ F.roots := by simpa [coneRoots] using hx
      simp [coneParents,hv,F.parent_card v hv]
  parent_clique := by
    classical
    intro x hx
    change F.coneGraphData.IsClique (F.coneParents x)
    rw [F.coneGraphData_eq]
    cases x with
    | none => simp [coneParents]
    | some v =>
      have hv : v ∉ F.roots := by simpa [coneRoots] using hx
      intro a ha b hb hne
      have ha' : a=none ∨ a ∈ (F.parents v).map Function.Embedding.some := by simpa [coneParents,hv] using ha
      have hb' : b=none ∨ b ∈ (F.parents v).map Function.Embedding.some := by simpa [coneParents,hv] using hb
      rcases ha' with rfl | ha'
      · rcases hb' with rfl | hb'
        · exact False.elim (hne rfl)
        · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hb'
          trivial
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha'
        rcases hb' with rfl | hb'
        · trivial
        · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hb'
          exact F.parent_clique v hv hu hw (fun h => hne (congrArg some h))

theorem cone_graph : F.cone.graph = coneGraph F.graph := F.coneGraphData_eq

end RootedFrame
end FullQueue
