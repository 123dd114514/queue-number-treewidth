import FullQueue.ForcedMiddleFace

namespace FullQueue

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

structure OrderedCoreQuad {depth : Nat} (K : CoreState 3 H D.publicRoots depth) where
  vertex : Fin 4 → P
  ordered : StrictMono (fun i => D.project (Sum.inl (vertex i)))
  image : ∀ i, Sum.inl (vertex i)∈K.vertices
  clique : ∀ i j, i≠j → H.Adj (Sum.inl (vertex i)) (Sum.inl (vertex j))

namespace OrderedCoreQuad

variable {D} {depth : Nat} {K : CoreState 3 H D.publicRoots depth} (Q : OrderedCoreQuad D K)

noncomputable def layer (i : Fin 4) : Nat := D.project (Sum.inl (Q.vertex i))

theorem vertex_injective : Function.Injective Q.vertex := by
  intro i j he
  exact Q.ordered.injective (congrArg (fun p => D.project (Sum.inl p)) he)

def lift {depth' : Nat} (K' : CoreState 3 H D.publicRoots depth') (h : K.vertices⊆K'.vertices) :
    OrderedCoreQuad D K' where
  vertex := Q.vertex
  ordered := Q.ordered
  image := fun i => h (Q.image i)
  clique := Q.clique

noncomputable def faceParents (m : Fin 4) : Fin 3 ↪ P where
  toFun := fun i => Q.vertex ((Equiv.swap 0 m) i.succ)
  inj' := fun _ _ he => Fin.succ_inj.mp ((Equiv.swap 0 m).injective (Q.vertex_injective he))

theorem face_cons_eq (m i : Fin 4) :
    (Fin.cons (Q.vertex m) (Q.faceParents m) : Fin 4 → P) i = Q.vertex ((Equiv.swap 0 m) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rfl

def replace {depth' : Nat} (K' : CoreState 3 H D.publicRoots depth') (hOld : K.vertices⊆K'.vertices)
    (m : Fin 4) (x : P) (hx : Sum.inl x∈K'.vertices) (hProj : D.project (Sum.inl x)=Q.layer m)
    (hAdj : ∀ i, i≠m → H.Adj (Sum.inl x) (Sum.inl (Q.vertex i))) : OrderedCoreQuad D K' := by
  classical
  let f := Function.update Q.vertex m x
  have hLayer : ∀ i, D.project (Sum.inl (f i))=Q.layer i := by
    intro i
    by_cases hi : i=m
    · subst i; simpa [f] using hProj
    · simp [f,hi,layer]
  exact {
    vertex := f
    ordered := by
      intro i j hij
      change D.project (Sum.inl (f i))<D.project (Sum.inl (f j))
      rw [hLayer i,hLayer j]
      exact Q.ordered hij
    image := by
      intro i
      by_cases hi : i=m
      · simpa [f,hi] using hx
      · simpa [f,hi] using hOld (Q.image i)
    clique := by
      intro i j hij
      by_cases hi : i=m <;> by_cases hj : j=m
      · exact False.elim (hij (hi.trans hj.symm))
      · subst i; simpa [f,hj] using hAdj j hj
      · subst j; simpa [f,hi] using (hAdj i hi).symm
      · simpa [f,hi,hj] using Q.clique i j hij }

end OrderedCoreQuad

namespace NormalizedSample

variable {D}

theorem ordered_quad_middle_batch (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+1))
    (hdepth : independenceBaseBudget J+3≤depth) (Q : OrderedCoreQuad D K)
    (m : Fin 4) (hm : 0<m.val ∧ m.val<3)
    (a b : Fin 4) (hab : a≠b)
    (hHeavy : 2≤D.width ⟨min (Q.layer a) (Q.layer b),max (Q.layer a) (Q.layer b)⟩) :
    ∃ K' : CoreState 3 H D.publicRoots depth, ∃ children : Fin 49 → P,
      Function.Injective children ∧ (∀ i, Sum.inl (children i)∉K.vertices) ∧
      K.vertices⊆K'.vertices ∧ (∀ i, Sum.inl (children i)∈K'.vertices) ∧
      (∀ i j, H.Adj (Sum.inl (children i)) (Sum.inl (Q.faceParents m j))) ∧
      ∀ i, D.project (Sum.inl (children i))=Q.layer m := by
  classical
  let s := Equiv.swap (0 : Fin 4) m
  have hClique : ∀ i j, i≠j → H.Adj
      (Sum.inl ((Fin.cons (Q.vertex m) (Q.faceParents m) : Fin 4 → P) i))
      (Sum.inl ((Fin.cons (Q.vertex m) (Q.faceParents m) : Fin 4 → P) j)) := by
    intro i j hij
    rw [Q.face_cons_eq m i,Q.face_cons_eq m j]
    exact Q.clique _ _ (s.injective.ne hij)
  have hInterior : (∃ i, D.project (Sum.inl (Q.faceParents m i))<D.project (Sum.inl (Q.vertex m))) ∧
      (∃ j, D.project (Sum.inl (Q.vertex m))<D.project (Sum.inl (Q.faceParents m j))) := by
    let i : Fin 3 := ⟨m.val-1,by omega⟩
    have hi : i.succ=m := Fin.ext (by dsimp [i]; omega)
    have hlo : Q.faceParents m i=Q.vertex 0 := by
      change Q.vertex ((Equiv.swap 0 m) i.succ)=Q.vertex 0
      rw [hi,Equiv.swap_apply_right]
    have hhi : Q.faceParents m 2=Q.vertex 3 := by
      have h30 : (3 : Fin 4)≠0 := by decide
      have h3m : (3 : Fin 4)≠m := by intro he; have hv := congrArg Fin.val he; omega
      simp [OrderedCoreQuad.faceParents,Equiv.swap_apply_def,h30,h3m]
    refine ⟨⟨i,?_⟩,⟨2,?_⟩⟩
    · rw [hlo]; exact Q.ordered (show (0 : Fin 4)<m from hm.1)
    · rw [hhi]; exact Q.ordered (show m<(3 : Fin 4) from hm.2)
  have hTransfer : 2≤D.width
      ⟨min (D.project (Sum.inl ((Fin.cons (Q.vertex m) (Q.faceParents m) : Fin 4 → P) (s a))))
          (D.project (Sum.inl ((Fin.cons (Q.vertex m) (Q.faceParents m) : Fin 4 → P) (s b)))),
       max (D.project (Sum.inl ((Fin.cons (Q.vertex m) (Q.faceParents m) : Fin 4 → P) (s a))))
          (D.project (Sum.inl ((Fin.cons (Q.vertex m) (Q.faceParents m) : Fin 4 → P) (s b))))⟩ := by
    simpa only [Q.face_cons_eq,s,Equiv.swap_apply_self] using hHeavy
  exact D.forced_middle_core_face J c₀ hconn K hdepth (Q.vertex m) (Q.faceParents m)
    (Q.image m) (fun i => Q.image _) hClique hInterior (s a) (s b) (s.injective.ne hab) hTransfer

end NormalizedSample
end FullQueue
