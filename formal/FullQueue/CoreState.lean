import FullQueue.SaturatedExpansion
import FullQueue.StrongReserveRelabel

namespace FullQueue

open scoped Classical

/-- A finite induced k-tree core in one fixed target graph, together with a
reserve for subsequent adaptive face extensions. -/
structure CoreState {T : Type} (k : Nat) (H : SimpleGraph T)
    (roots : Finset T) (depth : Nat) where
  V : Type
  fintype : Fintype V
  frame : RootedFrame k V
  emb : frame.graph ↪g H
  root_eq : frame.roots.map emb.toEmbedding = roots
  strong_reserve : letI := fintype
    HasStrongReserve k H roots depth (Finset.univ.map emb.toEmbedding)

namespace CoreState

variable {T : Type} {k depth : Nat} {H : SimpleGraph T} {roots : Finset T}

noncomputable def vertices (C : CoreState k H roots depth) : Finset T :=
  letI := C.fintype
  Finset.univ.map C.emb.toEmbedding

theorem image_mem (C : CoreState k H roots depth) (v : C.V) : C.emb v ∈ C.vertices := by
  classical
  letI := C.fintype
  exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩

theorem root_image_mem (C : CoreState k H roots depth) (v : C.V) (hv : v∈C.frame.roots) :
    C.emb v∈roots := by
  have hm : C.emb v∈C.frame.roots.map C.emb.toEmbedding := Finset.mem_map.mpr ⟨v,hv,rfl⟩
  exact Eq.mp (congrArg (fun S : Finset T => C.emb v∈S) C.root_eq) hm

theorem roots_subset (C : CoreState k H roots depth) : roots ⊆ C.vertices := by
  classical
  intro v hv
  rw [← C.root_eq] at hv
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
  exact C.image_mem u

theorem reserve (C : CoreState k H roots depth) :
    HasReserve k H roots depth C.vertices := strong_reserve_weak C.strong_reserve

def shorten (C : CoreState k H roots depth) {smaller : Nat} (h : smaller ≤ depth) :
    CoreState k H roots smaller where
  V := C.V
  fintype := C.fintype
  frame := C.frame
  emb := C.emb
  root_eq := C.root_eq
  strong_reserve := strong_reserve_shorten h C.strong_reserve

@[simp] theorem shorten_vertices (C : CoreState k H roots depth) {smaller : Nat}
    (h : smaller ≤ depth) : (C.shorten h).vertices = C.vertices := rfl

/-- Realize a whole sibling batch while retaining a genuine induced k-tree
certificate. Every clique of the enlarged core is therefore a source clique. -/
theorem step (C : CoreState k H roots (depth+1)) (S : Finset T)
    (hS : S ⊆ C.vertices) (hcard : S.card=k) (hclique : H.IsClique S) (hne : S≠roots) :
    ∃ C' : CoreState k H roots depth, ∃ children : Fin 49 → T,
      Function.Injective children ∧ (∀ i, children i ∉ C.vertices) ∧
      (∀ i, ∀ v ∈ C.vertices, H.Adj (children i) v ↔ v ∈ S) ∧
      (∀ i j, ¬ H.Adj (children i) (children j)) ∧
      C'.vertices = C.vertices ∪ Finset.univ.image children := by
  classical
  letI := C.fintype
  obtain ⟨R,hRmap⟩ := finset_pullback_on_image C.emb.toEmbedding S hS
  have hRcard : R.card=k := by
    have he := congrArg Finset.card hRmap
    simpa using he.trans hcard
  have hRclique : C.frame.graph.IsClique R := by
    intro u hu v hv huv
    have huS : C.emb u ∈ S := hRmap ▸ Finset.mem_map.mpr ⟨u,hu,rfl⟩
    have hvS : C.emb v ∈ S := hRmap ▸ Finset.mem_map.mpr ⟨v,hv,rfl⟩
    exact C.emb.map_rel_iff'.mp (hclique huS hvS (C.emb.injective.ne huv))
  obtain ⟨children,hinj,hfresh,hexact,hsiblings,hNext⟩ :=
    C.strong_reserve S hS hcard hclique hne
  let face : Fin 49 → Finset C.V := fun _ => R
  let F := C.frame.extend face (fun _ => hRcard) (fun _ => hRclique)
  let f : C.V ⊕ Fin 49 → T := Sum.elim C.emb children
  have hfinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (C.emb.injective hxy)
      | inr j =>
        change C.emb u = children j at hxy
        exact False.elim (hfresh j (hxy ▸ C.image_mem u))
    | inr i =>
      cases y with
      | inl v =>
        change children i = C.emb v at hxy
        exact False.elim (hfresh i (hxy.symm ▸ C.image_mem v))
      | inr j => exact congrArg Sum.inr (hinj hxy)
  have hnewold (i : Fin 49) (u : C.V) :
      H.Adj (children i) (C.emb u) ↔ F.graph.Adj (Sum.inr i) (Sum.inl u) := by
    have hmem : C.emb u ∈ S ↔ u ∈ R := by
      rw [← hRmap]
      exact Finset.mem_map' C.emb.toEmbedding
    exact (hexact i _ (C.image_mem u)).trans
      (hmem.trans (C.frame.extensionGraph_new_old face i u).symm)
  have hEdge : ∀ x y, H.Adj (f x) (f y) ↔ F.graph.Adj x y := by
    intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        exact C.emb.map_rel_iff'.trans (C.frame.extensionGraph_old face).symm
      | inr j =>
        change H.Adj (C.emb u) (children j) ↔ F.graph.Adj (Sum.inl u) (Sum.inr j)
        exact (H.adj_comm _ _).trans ((hnewold j u).trans (F.graph.adj_comm _ _))
    | inr i =>
      cases y with
      | inl v => exact hnewold i v
      | inr j =>
        exact iff_of_false (hsiblings i j) (C.frame.extensionGraph_new_new face i j)
  let e : F.graph ↪g H := {
    toEmbedding := ⟨f,hfinj⟩
    map_rel_iff' := hEdge _ _ }
  have hRoots : F.roots.map e.toEmbedding = roots := by
    change (C.frame.roots.map Function.Embedding.inl).map e.toEmbedding = roots
    rw [Finset.map_map]
    exact C.root_eq
  have hVertices : Finset.univ.map e.toEmbedding = C.vertices ∪ Finset.univ.image children := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
      cases x with
      | inl u => exact Finset.mem_union_left _ (C.image_mem u)
      | inr i => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_map.mpr ⟨Sum.inl u,Finset.mem_univ _,rfl⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_map.mpr ⟨Sum.inr i,Finset.mem_univ _,rfl⟩
  have hReserve : HasStrongReserve k H roots depth (Finset.univ.map e.toEmbedding) := by
    rw [hVertices]
    exact hNext
  let C' : CoreState k H roots depth := {
    V := C.V ⊕ Fin 49
    fintype := inferInstance
    frame := F
    emb := e
    root_eq := hRoots
    strong_reserve := hReserve }
  refine ⟨C',children,hinj,hfresh,hexact,hsiblings,?_⟩
  change Finset.univ.map e.toEmbedding = C.vertices ∪ Finset.univ.image children
  exact hVertices

end CoreState

end FullQueue
