import FullQueue.FrameDecomposition
import FullQueue.ConeFrame
import FullQueue.ParallelGraph

namespace FullQueue

/-- A standard tree decomposition with a finite rank-directed presentation of
its host tree. The usual tree-decomposition axioms remain explicit. -/
structure ParentDecomposition {V : Type} (G : SimpleGraph V) (k : Nat) where
  Index : Type
  fintype : Fintype Index
  system : RootedParent Index
  bag : Option Index → Finset V
  vertex_covered : ∀ v, ∃ t, v∈bag t
  edge_covered : ∀ {u v}, G.Adj u v → ∃ t, u∈bag t ∧ v∈bag t
  running_intersection : ∀ v s t, v∈bag s → v∈bag t →
    ∃ path : system.graph.Walk s t, ∀ x∈path.support, v∈bag x
  width : ∀ t, (bag t).card≤k+1

def ParentDecomposition.toTreeDecomposition {V : Type} {G : SimpleGraph V} {k : Nat}
    (D : ParentDecomposition G k) : TreeDecomposition G where
  Node := Option D.Index
  nodeFintype := by letI := D.fintype; infer_instance
  tree := D.system.graph
  isTree := by letI := D.fintype; exact D.system.isTree
  bag := D.bag
  vertex_covered := D.vertex_covered
  edge_covered := D.edge_covered
  running_intersection := D.running_intersection

theorem ParentDecomposition.hasTreewidthAtMost {V : Type} {G : SimpleGraph V} {k : Nat}
    (D : ParentDecomposition G k) : HasTreewidthAtMost G k := ⟨D.toTreeDecomposition,D.width⟩

noncomputable def RootedFrame.parentDecomposition {V : Type} [Fintype V] {k : Nat}
    (F : RootedFrame k V) : ParentDecomposition F.graph k where
  Index := V
  fintype := inferInstance
  system := F.parentSystem
  bag := F.bag
  vertex_covered := F.decomposition.vertex_covered
  edge_covered := F.decomposition.edge_covered
  running_intersection := F.decomposition.running_intersection
  width := F.bag_size

namespace RootedParent

variable {I : Type} (T : FullQueue.RootedParent I) (m : Nat)

def copyConeRank : Fin m × Option I → Nat
  | (_,none) => 0
  | (_,some v) => T.rank v+1

def copyConeParent : Fin m × Option I → Option (Fin m × Option I)
  | (_,none) => none
  | (i,some v) => some (i,T.parent v)

def copyCone : FullQueue.RootedParent (Fin m × Option I) where
  rank := T.copyConeRank m
  parent := T.copyConeParent m
  decrease := by
    intro x y h
    obtain ⟨i,s⟩ := x
    obtain ⟨j,t⟩ := y
    cases s with
    | none => simp [copyConeParent] at h
    | some v =>
      have he : (i,T.parent v)=(j,t) := Option.some.inj h
      have ht : T.parent v=t := congrArg Prod.snd he
      cases t with
      | none => change 0<T.rank v+1; omega
      | some u =>
        have hd := T.decrease v u ht
        change T.rank u+1<T.rank v+1
        omega

def copyConeHom (i : Fin m) : T.graph →g (T.copyCone m).graph where
  toFun := fun t => some (i,t)
  map_rel' := by
    intro s t h
    rcases h with ⟨v,rfl,rfl⟩ | ⟨v,rfl,rfl⟩
    · exact Or.inl ⟨(i,some v),rfl,rfl⟩
    · exact Or.inr ⟨(i,some v),rfl,rfl⟩

end RootedParent

namespace ParentDecomposition

variable {V : Type} {G : SimpleGraph V} {k : Nat} (D : ParentDecomposition G k) (m : Nat)

def copyVertex (_D : ParentDecomposition G k) (i : Fin m) : V ↪ Option (Fin m × V) where
  toFun := fun v => some (i,v)
  inj' := fun _ _ he => congrArg Prod.snd (Option.some.inj he)

noncomputable def coneCopiesBag : Option (Fin m × Option D.Index) → Finset (Option (Fin m × V)) := by
  classical
  exact fun t => match t with
    | none => {none}
    | some (i,s) => insert none ((D.bag s).map (D.copyVertex m i))

theorem coneCopiesBag_apex (t : Option (Fin m × Option D.Index)) :
    (none : Option (Fin m × V))∈D.coneCopiesBag m t := by
  classical
  cases t with
  | none => simp [coneCopiesBag]
  | some z => simp [coneCopiesBag]

theorem coneCopiesBag_copy (i j : Fin m) (v : V) (t : Option D.Index) :
    some (i,v)∈D.coneCopiesBag m (some (j,t)) ↔ i=j ∧ v∈D.bag t := by
  classical
  constructor
  · intro hv
    have hm : some (i,v)∈(D.bag t).map (D.copyVertex m j) := by
      simpa only [coneCopiesBag,Finset.mem_insert,Option.some_ne_none,false_or] using hv
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hm
    have hp : (j,w)=(i,v) := Option.some.inj he
    have hwv : w=v := congrArg Prod.snd hp
    exact ⟨(congrArg Prod.fst hp).symm,hwv ▸ hw⟩
  · rintro ⟨rfl,hv⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v,hv,rfl⟩)

/-- Taking finitely many disjoint copies and adding one universal apex raises
the standard tree-decomposition width by at most one. -/
noncomputable def coneCopies : ParentDecomposition (coneGraph (Copies G m)) (k+1) := by
  classical
  letI := D.fintype
  refine {
    Index := Fin m × Option D.Index
    fintype := inferInstance
    system := D.system.copyCone m
    bag := D.coneCopiesBag m
    vertex_covered := ?_
    edge_covered := ?_
    running_intersection := ?_
    width := ?_ }
  · intro v
    cases v with
    | none => exact ⟨none,D.coneCopiesBag_apex m none⟩
    | some z =>
      obtain ⟨i,v⟩ := z
      obtain ⟨t,ht⟩ := D.vertex_covered v
      exact ⟨some (i,t),(D.coneCopiesBag_copy m i i v t).mpr ⟨rfl,ht⟩⟩
  · intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact False.elim huv
      | some z =>
        obtain ⟨i,v⟩ := z
        obtain ⟨t,ht⟩ := D.vertex_covered v
        exact ⟨some (i,t),D.coneCopiesBag_apex m _,(D.coneCopiesBag_copy m i i v t).mpr ⟨rfl,ht⟩⟩
    | some z =>
      obtain ⟨i,u⟩ := z
      cases v with
      | none =>
        obtain ⟨t,ht⟩ := D.vertex_covered u
        exact ⟨some (i,t),(D.coneCopiesBag_copy m i i u t).mpr ⟨rfl,ht⟩,D.coneCopiesBag_apex m _⟩
      | some z =>
        obtain ⟨j,v⟩ := z
        have hh : i=j ∧ G.Adj u v := huv
        obtain ⟨rfl,hadj⟩ := hh
        obtain ⟨t,hu,hv⟩ := D.edge_covered hadj
        exact ⟨some (i,t),(D.coneCopiesBag_copy m i i u t).mpr ⟨rfl,hu⟩,
          (D.coneCopiesBag_copy m i i v t).mpr ⟨rfl,hv⟩⟩
  · intro v s t hs ht
    cases v with
    | none =>
      obtain ⟨path⟩ := (D.system.copyCone m).connected s t
      exact ⟨path,fun x _ => D.coneCopiesBag_apex m x⟩
    | some z =>
      obtain ⟨i,v⟩ := z
      cases s with
      | none => simp [coneCopiesBag] at hs
      | some s =>
        obtain ⟨j,s⟩ := s
        obtain ⟨hij,hvs⟩ := (D.coneCopiesBag_copy m i j v s).mp hs
        subst j
        cases t with
        | none => simp [coneCopiesBag] at ht
        | some t =>
          obtain ⟨j,t⟩ := t
          obtain ⟨hij,hvt⟩ := (D.coneCopiesBag_copy m i j v t).mp ht
          subst j
          obtain ⟨path,hpath⟩ := D.running_intersection v s t hvs hvt
          refine ⟨path.map (D.system.copyConeHom m i),?_⟩
          intro x hx
          rw [SimpleGraph.Walk.support_map] at hx
          obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
          exact (D.coneCopiesBag_copy m i i v w).mpr ⟨rfl,hpath w hw⟩
  · intro t
    cases t with
    | none => simp [coneCopiesBag]
    | some z =>
      obtain ⟨i,t⟩ := z
      have hOld := D.width t
      have hc : (D.coneCopiesBag m (some (i,t))).card≤(D.bag t).card+1 := by
        simpa only [coneCopiesBag,Finset.card_map] using
          (Finset.card_insert_le (none : Option (Fin m × V)) ((D.bag t).map (D.copyVertex m i)))
      omega

end ParentDecomposition
end FullQueue
