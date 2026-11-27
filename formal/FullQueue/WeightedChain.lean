import FullQueue.CellWidth
import FullQueue.RankedCopies

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

def placedVertex (i : Fin 6) (x : P ⊕ C) : (Fin n × P) ⊕ C :=
  copyEmbedding n (D.copies i) x

theorem placedPos_lt_iff (i : Fin 6) (x y : P ⊕ C) :
    L.pos (D.placedVertex i x) < L.pos (D.placedVertex i y) ↔ D.rolePos x < D.rolePos y := by
  have hpos : ∀ x, L.pos (D.placedVertex i x) =
      mixedPosition (D.sample.pos i) D.rootPos x := by
    intro x
    cases x with
    | inl u => exact (D.pos_eq i u).symm
    | inr c => rfl
  rw [hpos x,hpos y]
  exact D.with_roots i x y

theorem placed_lt_of_project_lt (i j : Fin 6) {x y : P ⊕ C}
    (h : D.project x < D.project y) :
    L.pos (D.placedVertex i x) < L.pos (D.placedVertex j y) := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      change L.pos (Sum.inl (D.copies i,u)) < L.pos (Sum.inl (D.copies j,v))
      rw [← D.pos_eq, ← D.pos_eq]
      exact (D.sample.canonical_order i j u v).mpr (Or.inl h)
    | inr c =>
      change L.pos (Sum.inl (D.copies i,u)) < D.rootPos c
      rw [← D.pos_eq]
      exact (D.blockKey_lt_root_iff c i u).mp h
  | inr c =>
    cases y with
    | inl u =>
      change D.rootPos c < L.pos (Sum.inl (D.copies j,u))
      rw [← D.pos_eq]
      exact (D.root_lt_blockKey_iff c j u).mp h
    | inr d => exact h

theorem placed_lt_same_private_project (i j : Fin 6) {x y : P ⊕ C}
    (hij : i < j) (hproj : D.project x = D.project y)
    (hnopublic : ∀ c : C, D.project (Sum.inr c) ≠ D.project x) :
    L.pos (D.placedVertex i x) < L.pos (D.placedVertex j y) := by
  cases x with
  | inr c => exact False.elim (hnopublic c rfl)
  | inl u =>
    cases y with
    | inr c => exact False.elim (hnopublic c hproj.symm)
    | inl v =>
      change L.pos (Sum.inl (D.copies i,u)) < L.pos (Sum.inl (D.copies j,v))
      rw [← D.pos_eq, ← D.pos_eq]
      exact (D.sample.canonical_order i j u v).mpr (Or.inr ⟨hproj,Or.inl hij⟩)

def PublicCompatible (a b : QueueAudit.Cell) : Prop :=
  ∀ c : C, ¬ ((a.left = D.project (Sum.inr c) ∨ a.right = D.project (Sum.inr c)) ∧
    (b.left = D.project (Sum.inr c) ∨ b.right = D.project (Sum.inr c)))

def NestedCells (a b : QueueAudit.Cell) : Prop :=
  QueueAudit.Inside a b ∧ a ≠ b ∧ D.PublicCompatible a b

theorem nestedCells_nodup (cs : List QueueAudit.Cell) (h : cs.Pairwise D.NestedCells) : cs.Nodup :=
  h.imp (fun h => h.2.1)

theorem shared_endpoint_not_public {a b : QueueAudit.Cell} (h : D.PublicCompatible a b)
    (x : Nat) (ha : a.left = x ∨ a.right = x) (hb : b.left = x ∨ b.right = x) :
    ∀ c : C, D.project (Sum.inr c) ≠ x := by
  intro c hc
  apply h c
  constructor
  · rcases ha with ha | ha
    · exact Or.inl (ha.trans hc.symm)
    · exact Or.inr (ha.trans hc.symm)
  · rcases hb with hb | hb
    · exact Or.inl (hb.trans hc.symm)
    · exact Or.inr (hb.trans hc.symm)

noncomputable def cellEdges (c : QueueAudit.Cell) : List ((P ⊕ C) × (P ⊕ C)) :=
  Classical.choose (D.width_attained c)

theorem cellEdges_spec (c : QueueAudit.Cell) : D.CellRainbow c (D.cellEdges c) :=
  (Classical.choose_spec (D.width_attained c)).1

@[simp] theorem cellEdges_length (c : QueueAudit.Cell) : (D.cellEdges c).length = D.width c :=
  (Classical.choose_spec (D.width_attained c)).2

def placeEdges (i : Fin 6) (es : List ((P ⊕ C) × (P ⊕ C))) :
    List (((Fin n × P) ⊕ C) × ((Fin n × P) ⊕ C)) :=
  es.map (fun e => (D.placedVertex i e.1,D.placedVertex i e.2))

theorem placed_rainbow (i : Fin 6) {es : List ((P ⊕ C) × (P ⊕ C))}
    (h : IsRainbow H D.rolePos es) : IsRainbow (ParallelGraph H n) L.pos (D.placeEdges i es) := by
  constructor
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact ⟨copyEmbedding_adj (D.copies i) (h.1 f hf).1,
      (D.placedPos_lt_iff i f.1 f.2).mpr (h.1 f hf).2⟩
  · apply List.pairwise_map.mpr
    apply h.2.imp
    intro e f hef
    exact ⟨(D.placedPos_lt_iff i e.1 f.1).mpr hef.1,
      (D.placedPos_lt_iff i f.2 e.2).mpr hef.2⟩

theorem different_cells_nest (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (hs : cs.length ≤ 6) {a b : QueueAudit.Cell} (ha : a ∈ cs) (hb : b ∈ cs)
    (h : D.NestedCells a b) (e f : (P ⊕ C) × (P ⊕ C))
    (he : D.project e.1 = a.left ∧ D.project e.2 = a.right)
    (hf : D.project f.1 = b.left ∧ D.project f.2 = b.right) :
    L.pos (D.placedVertex (allocatedCopy cs hnd hs a) e.1) <
      L.pos (D.placedVertex (allocatedCopy cs hnd hs b) f.1) ∧
    L.pos (D.placedVertex (allocatedCopy cs hnd hs b) f.2) <
      L.pos (D.placedVertex (allocatedCopy cs hnd hs a) e.2) := by
  have hinside := h.1
  have hne := h.2.1
  have hpub := h.2.2
  constructor
  · by_cases hl : a.left < b.left
    · apply D.placed_lt_of_project_lt
      omega
    · have heq : a.left = b.left := by dsimp [QueueAudit.Inside] at hinside; omega
      have hcopy := cellCopy_shared_left cs hnd hs a b ha hb hinside hne heq
      rw [← allocatedCopy_eq cs hnd hs a ha, ← allocatedCopy_eq cs hnd hs b hb] at hcopy
      apply D.placed_lt_same_private_project _ _ hcopy
      · omega
      · have hn := D.shared_endpoint_not_public hpub a.left (Or.inl rfl) (Or.inl heq.symm)
        simpa only [he.1] using hn
  · by_cases hr : b.right < a.right
    · apply D.placed_lt_of_project_lt
      omega
    · have heq : a.right = b.right := by dsimp [QueueAudit.Inside] at hinside; omega
      have hcopy := cellCopy_shared_right cs hnd hs a b ha hb hinside hne heq
      rw [← allocatedCopy_eq cs hnd hs a ha, ← allocatedCopy_eq cs hnd hs b hb] at hcopy
      apply D.placed_lt_same_private_project _ _ hcopy
      · omega
      · have hn := D.shared_endpoint_not_public hpub b.right (Or.inr heq) (Or.inr rfl)
        simpa only [hf.2] using hn

/-- Every short admissible weighted cell chain is realized using actual distinct
copies already present in the sampled finite graph. Public vertices remain shared. -/
theorem short_chain_weight_le (cs : List QueueAudit.Cell)
    (hchain : cs.Pairwise D.NestedCells) (hs : cs.length ≤ 6) :
    (cs.map D.width).sum ≤ q := by
  classical
  have hnd := D.nestedCells_nodup cs hchain
  let placed := fun c => D.placeEdges (allocatedCopy cs hnd hs c) (D.cellEdges c)
  have hlocal : ∀ c ∈ cs, IsRainbow (ParallelGraph H n) L.pos (placed c) := by
    intro c _
    exact D.placed_rainbow _ (D.cellEdges_spec c).1
  have hcross : cs.Pairwise (fun c d => ∀ e ∈ placed c, ∀ f ∈ placed d,
      L.pos e.1 < L.pos f.1 ∧ L.pos f.2 < L.pos e.2) := by
    apply hchain.imp_of_mem
    intro c d hc hd hcd e he f hf
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    obtain ⟨f',hf',rfl⟩ := List.mem_map.mp hf
    exact D.different_cells_nest cs hnd hs hc hd hcd e' f'
      ((D.cellEdges_spec c).2 e' he') ((D.cellEdges_spec d).2 f' hf')
  have hr : IsRainbow (ParallelGraph H n) L.pos (cs.flatMap placed) := by
    constructor
    · intro e he
      obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp he
      exact (hlocal c hc).1 e he
    · apply List.pairwise_flatMap.mpr
      exact ⟨fun c hc => (hlocal c hc).2,hcross⟩
  have hbound := L.rainbow_length_le _ hr
  have hlength : (cs.flatMap placed).length = (cs.map D.width).sum := by
    simp only [List.length_flatMap, placed, placeEdges, List.length_map, cellEdges_length]
  omega

theorem positive_length_le_weight (cs : List QueueAudit.Cell)
    (hpos : ∀ c ∈ cs, 0 < D.width c) : cs.length ≤ (cs.map D.width).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := hpos c (by simp)
    have ht := ih (fun d hd => hpos d (by simp [hd]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem positive_chain_length_le (cs : List QueueAudit.Cell) (hq : q ≤ 4)
    (hchain : cs.Pairwise D.NestedCells) (hpos : ∀ c ∈ cs, 0 < D.width c) :
    cs.length ≤ q := by
  by_contra h
  have hlen : (cs.take (q+1)).length = q+1 := by simp [List.length_take]; omega
  have hs : (cs.take (q+1)).length ≤ 6 := by omega
  have hb := D.short_chain_weight_le (cs.take (q+1)) (hchain.take) hs
  have hp : ∀ c ∈ cs.take (q+1), 0 < D.width c := by
    intro c hc
    exact hpos c ((List.take_sublist (q+1) cs).subset hc)
  have hl := D.positive_length_le_weight (cs.take (q+1)) hp
  omega

theorem positive_chain_weight_le (cs : List QueueAudit.Cell) (hq : q ≤ 4)
    (hchain : cs.Pairwise D.NestedCells) (hpos : ∀ c ∈ cs, 0 < D.width c) :
    (cs.map D.width).sum ≤ q := by
  have hlen := D.positive_chain_length_le cs hq hchain hpos
  exact D.short_chain_weight_le cs hchain (by omega)

end FullQueue.NormalizedSample
