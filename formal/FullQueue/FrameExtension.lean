import FullQueue.RootedFrame

namespace FullQueue.RootedFrame

variable {V W : Type} {k : Nat} [Fintype V] [Fintype W]
variable (F : FullQueue.RootedFrame k V) (face : W → Finset V)

noncomputable def rankBase : Nat := (Finset.univ : Finset V).sup F.rank + 1

theorem rank_lt_base (v : V) : F.rank v < F.rankBase := by
  have h : F.rank v ≤ (Finset.univ : Finset V).sup F.rank := Finset.le_sup (Finset.mem_univ v)
  dsimp [rankBase]
  omega

def extensionRoots : Finset (V ⊕ W) := F.roots.map Function.Embedding.inl

noncomputable def extensionRank : V ⊕ W → Nat :=
  Sum.elim F.rank (fun w => F.rankBase + ((Fintype.equivFin W) w).val)

def extensionParents : V ⊕ W → Finset (V ⊕ W) :=
  Sum.elim (fun v => (F.parents v).map Function.Embedding.inl)
    (fun w => (face w).map Function.Embedding.inl)

@[simp] theorem extensionRoots_old (v : V) :
    Sum.inl v ∈ F.extensionRoots (W := W) ↔ v ∈ F.roots := by
  simp [extensionRoots]

@[simp] theorem extensionRoots_new (w : W) :
    Sum.inr w ∉ F.extensionRoots (W := W) := by
  simp [extensionRoots]

theorem extensionRank_injective : Function.Injective (F.extensionRank (W := W)) := by
  intro x y h
  cases x with
  | inl u =>
    cases y with
    | inl v => exact congrArg Sum.inl (F.rank_injective h)
    | inr w =>
      have hb := F.rank_lt_base u
      change F.rank u = F.rankBase + ((Fintype.equivFin W) w).val at h
      omega
  | inr w =>
    cases y with
    | inl u =>
      have hb := F.rank_lt_base u
      change F.rankBase + ((Fintype.equivFin W) w).val = F.rank u at h
      omega
    | inr z =>
      have heq : (Fintype.equivFin W) w = (Fintype.equivFin W) z := by
        apply Fin.ext
        change F.rankBase + ((Fintype.equivFin W) w).val =
          F.rankBase + ((Fintype.equivFin W) z).val at h
        omega
      exact congrArg Sum.inr ((Fintype.equivFin W).injective heq)

theorem extensionEarlier (v u : V ⊕ W) (h : u ∈ F.extensionParents face v) :
    F.extensionRank u < F.extensionRank v := by
  cases v with
  | inl v =>
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    exact F.earlier v a ha
  | inr w =>
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    have hb := F.rank_lt_base a
    change F.rank a < F.rankBase + ((Fintype.equivFin W) w).val
    omega

noncomputable def extensionGraph : SimpleGraph (V ⊕ W) :=
  frameGraph F.extensionRoots F.extensionRank (F.extensionParents face) (F.extensionEarlier face)

theorem extensionGraph_old {u v : V} :
    (F.extensionGraph face).Adj (Sum.inl u) (Sum.inl v) ↔ F.graph.Adj u v := by
  simp [extensionGraph,frameGraph,extensionRoots,extensionParents,graph]

theorem extensionGraph_new_old (w : W) (v : V) :
    (F.extensionGraph face).Adj (Sum.inr w) (Sum.inl v) ↔ v ∈ face w := by
  simp [extensionGraph,frameGraph,extensionRoots,extensionParents]

theorem extensionGraph_new_new (w z : W) :
    ¬ (F.extensionGraph face).Adj (Sum.inr w) (Sum.inr z) := by
  simp [extensionGraph,frameGraph,extensionRoots,extensionParents]

theorem extensionGraph_clique_image (S : Finset V) (hS : F.graph.IsClique S) :
    (F.extensionGraph face).IsClique (S.map (Function.Embedding.inl (β := W))) := by
  intro u hu v hv hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
  exact (F.extensionGraph_old face).mpr (hS ha hb (fun h => hne (congrArg Sum.inl h)))

/-- Simultaneously attach any finite family of fresh vertices to existing k-cliques.
The result is a genuine finite k-tree certificate with the old graph preserved. -/
noncomputable def extend (hcard : ∀ w, (face w).card = k)
    (hclique : ∀ w, F.graph.IsClique (face w)) : FullQueue.RootedFrame k (V ⊕ W) where
  roots := F.extensionRoots
  rank := F.extensionRank
  rank_injective := F.extensionRank_injective
  parents := F.extensionParents face
  earlier := F.extensionEarlier face
  root_card := by simpa [extensionRoots] using F.root_card
  root_parents := by
    intro x hx
    cases x with
    | inl v =>
      have hv := (F.extensionRoots_old v).mp hx
      simp [extensionParents,F.root_parents v hv]
    | inr w => exact False.elim (F.extensionRoots_new w hx)
  root_before := by
    intro x hx y hy
    cases x with
    | inr w => exact False.elim (F.extensionRoots_new w hx)
    | inl u =>
      have hu := (F.extensionRoots_old u).mp hx
      cases y with
      | inl v =>
        have hv : v ∉ F.roots := fun h => hy ((F.extensionRoots_old v).mpr h)
        exact F.root_before u hu v hv
      | inr w =>
        have hb := F.rank_lt_base u
        change F.rank u < F.rankBase + ((Fintype.equivFin W) w).val
        omega
  parent_card := by
    intro x hx
    cases x with
    | inl v =>
      have hv : v ∉ F.roots := fun h => hx ((F.extensionRoots_old v).mpr h)
      simpa [extensionParents] using F.parent_card v hv
    | inr w => simpa [extensionParents] using hcard w
  parent_clique := by
    intro x hx
    cases x with
    | inl v =>
      have hv : v ∉ F.roots := fun h => hx ((F.extensionRoots_old v).mpr h)
      exact F.extensionGraph_clique_image face _ (F.parent_clique v hv)
    | inr w => exact F.extensionGraph_clique_image face _ (hclique w)

end FullQueue.RootedFrame
