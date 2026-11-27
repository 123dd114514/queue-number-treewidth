import FullQueue.RootedFrame
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace FullQueue.RootedFrame

variable {V W : Type} {k : Nat} (F : FullQueue.RootedFrame k V) (e : V ≃ W)

def relabelRoots : Finset W := F.roots.map e.toEmbedding
def relabelRank (w : W) : Nat := F.rank (e.symm w)
def relabelParents (w : W) : Finset W := (F.parents (e.symm w)).map e.toEmbedding

theorem relabelEarlier (w u : W) (h : u ∈ F.relabelParents e w) :
    F.relabelRank e u < F.relabelRank e w := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
  simpa [relabelRank] using F.earlier (e.symm w) v hv

def relabelGraphData : SimpleGraph W :=
  frameGraph (F.relabelRoots e) (F.relabelRank e) (F.relabelParents e) (F.relabelEarlier e)

theorem relabelGraphData_adj (u v : V) :
    (F.relabelGraphData e).Adj (e u) (e v) ↔ F.graph.Adj u v := by
  classical
  simp [relabelGraphData,frameGraph,relabelRoots,relabelParents,graph]

def relabel : FullQueue.RootedFrame k W where
  roots := F.relabelRoots e
  rank := F.relabelRank e
  rank_injective := F.rank_injective.comp e.symm.injective
  parents := F.relabelParents e
  earlier := F.relabelEarlier e
  root_card := by simpa [relabelRoots] using F.root_card
  root_parents := by
    intro w hw
    have hv : e.symm w ∈ F.roots := by simpa [relabelRoots] using hw
    simp [relabelParents,F.root_parents (e.symm w) hv]
  root_before := by
    intro u hu v hv
    have hu' : e.symm u ∈ F.roots := by simpa [relabelRoots] using hu
    have hv' : e.symm v ∉ F.roots := by simpa [relabelRoots] using hv
    exact F.root_before _ hu' _ hv'
  parent_card := by
    intro v hv
    have hv' : e.symm v ∉ F.roots := by simpa [relabelRoots] using hv
    simpa [relabelParents] using F.parent_card _ hv'
  parent_clique := by
    intro v hv
    have hv' : e.symm v ∉ F.roots := by simpa [relabelRoots] using hv
    have hc := F.parent_clique _ hv'
    intro a ha b hb hne
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
    exact (F.relabelGraphData_adj e a' b').mpr (hc ha' hb' (fun h => hne (congrArg e h)))

def relabelEmbedding : F.graph ↪g (F.relabel e).graph where
  toEmbedding := e.toEmbedding
  map_rel_iff' := fun {u v} => F.relabelGraphData_adj e u v

def relabelIso : F.graph ≃g (F.relabel e).graph where
  toEquiv := e
  map_rel_iff' := fun {u v} => F.relabelGraphData_adj e u v

noncomputable def rootSplitEquiv : V ≃ {v // v ∉ F.roots} ⊕ {v // v ∈ F.roots} := by
  classical
  exact {
    toFun := fun v => if hv : v ∈ F.roots then Sum.inr ⟨v,hv⟩ else Sum.inl ⟨v,hv⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := by intro v; by_cases hv : v ∈ F.roots <;> simp [hv]
    right_inv := by
      intro x
      cases x with
      | inl v => simp [v.property]
      | inr v => simp [v.property] }

noncomputable def splitRoots : FullQueue.RootedFrame k
    ({v // v ∉ F.roots} ⊕ {v // v ∈ F.roots}) := F.relabel F.rootSplitEquiv

theorem splitRoots_root_eq [Fintype V] [DecidableEq V] : F.splitRoots.roots =
    (Finset.univ : Finset {v // v ∈ F.roots}).map Function.Embedding.inr := by
  classical
  ext x
  cases x with
  | inl v =>
    constructor
    · intro h
      obtain ⟨u,hu,heq⟩ := Finset.mem_map.mp h
      simp [rootSplitEquiv,hu] at heq
    · simp
  | inr v =>
    have hmem : Sum.inr v ∈ F.splitRoots.roots :=
      Finset.mem_map.mpr ⟨v.val,v.property,by simp [rootSplitEquiv,v.property]⟩
    simp [hmem]

end FullQueue.RootedFrame
