import FullQueue.CloneCoreTwo
import FullQueue.ConeFrame
import FullQueue.PrivateThreeStarter

namespace FullQueue

namespace CoreTwo

noncomputable def sourceCone : RootedFrame 3 (Option CoreTwoVertex) := frame.cone

def coneRootSlot : Option CoreTwoVertex → Fin 3
  | none => 0
  | some (Sum.inl i) => i.succ
  | some (Sum.inr _) => 0

def recoverConeRoot : Fin 3 → Option CoreTwoVertex := ![none,some (root 0),some (root 1)]

theorem recover_cone_root (v : Option CoreTwoVertex) (hv : v∈sourceCone.roots) :
    recoverConeRoot (coneRootSlot v)=v := by
  cases v with
  | none => rfl
  | some v =>
    cases v with
    | inl i => fin_cases i <;> rfl
    | inr z => simp [sourceCone,RootedFrame.cone,RootedFrame.coneRoots,frame,roots,root] at hv

def coneRootSlots : {v // v∈sourceCone.roots} ↪ Fin 3 where
  toFun := fun v => coneRootSlot v.val
  inj' := by
    intro u v he
    apply Subtype.ext
    exact (recover_cone_root u.val u.property).symm.trans
      ((congrArg recoverConeRoot he).trans (recover_cone_root v.val v.property))

theorem cone_apex_root : (none : Option CoreTwoVertex)∈sourceCone.roots := by
  simp [sourceCone,RootedFrame.cone,RootedFrame.coneRoots]

end CoreTwo

/-- Realize the cone of the six-track core with its universal apex assigned to
the specified private target vertex. No arbitrary root enumeration is used. -/
theorem embed_core_two_cone_at_apex {V : Type} {G : SimpleGraph V}
    (roots X : Finset V) (hroots : roots⊆X)
    (hreserve : HasReserve 3 G roots (Fintype.card (Option CoreTwoVertex)+2) X)
    (a b c : V) (haX : a∈X) (hbX : b∈X) (hcX : c∈X) (haRoot : a∉roots)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ∃ f : Option CoreTwoVertex ↪ V, f none=a ∧ (∀ v, f v∉roots) ∧
      ∀ {u v}, CoreTwo.sourceCone.graph.Adj u v → G.Adj (f u) (f v) := by
  classical
  obtain ⟨Y,x,y,hXY,hTail,hxY,hyY,hxRoot,hyRoot,hax,hay,hxy⟩ :=
    private_triangle_reserve roots X (Fintype.card (Option CoreTwoVertex)) hroots hreserve
      a b c haX hbX hcX haRoot hab hac hbc
  let target := triangleEmbedding G a x y hax hay hxy
  let rootMap : {v // v∈CoreTwo.sourceCone.roots} ↪ V := CoreTwo.coneRootSlots.trans target
  have hTargetClique : ∀ i j, i≠j → G.Adj (target i) (target j) := triple_clique_family G a x y hax hay hxy
  have hTargetY : ∀ i, target i∈Y := by intro i; fin_cases i; exact hXY haX; exact hxY; exact hyY
  have hTargetAllowed : ∀ i, target i∉roots := by intro i; fin_cases i <;> assumption
  have hRootClique : ∀ i j, i≠j → G.Adj (rootMap i) (rootMap j) :=
    fun i j hij => hTargetClique _ _ (CoreTwo.coneRootSlots.injective.ne hij)
  let R := PartialRealization.startFromRootMap CoreTwo.sourceCone (G := G) (Allowed := fun v => v∉roots)
    rootMap a hRootClique (fun i => hTargetY _) (fun i => hTargetAllowed _)
  have hCount : (Finset.univ \ R.assigned).card≤Fintype.card (Option CoreTwoVertex) :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
  obtain ⟨_,f,_,_,hf,hEdges,hAllowed,hAgree,_⟩ :=
    R.realize (Fintype.card (Option CoreTwoVertex)) 0 (by decide)
      (private_extension_rule 3 0 G roots) (fun _ h => h) (hroots.trans hXY)
      (by simpa using hTail) hCount
  have hNoneAssigned : (none : Option CoreTwoVertex)∈R.assigned := CoreTwo.cone_apex_root
  have hNone : f none=a := by
    have hh := hAgree none hNoneAssigned
    have hMap : R.map none=a := by
      simp [R,PartialRealization.startFromRootMap,CoreTwo.cone_apex_root,rootMap,
        CoreTwo.coneRootSlots,CoreTwo.coneRootSlot,target,triangleEmbedding]
    exact hh.trans hMap
  exact ⟨⟨f,hf⟩,hNone,fun v => (hAllowed v).1,fun h => hEdges _ _ h⟩

end FullQueue
