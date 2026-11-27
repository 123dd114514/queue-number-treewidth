import FullQueue.NormalizedSample
import QueueAudit.IntervalChain
import Mathlib.Data.Nat.Find

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

def baseLayout : QueueLayout H q :=
  L.restrict (copyEmbedding n (D.copies 0)) (copyEmbedding_adj (D.copies 0))

theorem baseLayout_pos (x : P ⊕ C) : D.baseLayout.pos x = D.rolePos x := by
  cases x with
  | inl u => exact (D.pos_eq 0 u).symm
  | inr c => rfl

theorem project_le_of_rolePos_lt {x y : P ⊕ C} (h : D.rolePos x < D.rolePos y) :
    D.project x ≤ D.project y := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have hp := (D.sample.canonical_order 0 0 u v).mp h
      change D.sample.blockKey u ≤ D.sample.blockKey v
      rcases hp with hp | ⟨hp,_⟩ <;> omega
    | inr c => exact ((D.blockKey_lt_root_iff c 0 u).mpr h).le
  | inr c =>
    cases y with
    | inl u => exact ((D.root_lt_blockKey_iff c 0 u).mpr h).le
    | inr d => exact h.le

theorem rolePos_lt_of_project_lt {x y : P ⊕ C} (h : D.project x < D.project y) :
    D.rolePos x < D.rolePos y := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact (D.sample.canonical_order 0 0 u v).mpr (Or.inl h)
    | inr c => exact (D.blockKey_lt_root_iff c 0 u).mp h
  | inr c =>
    cases y with
    | inl u => exact (D.root_lt_blockKey_iff c 0 u).mp h
    | inr d => exact h

def CellRainbow (cell : QueueAudit.Cell) (es : List ((P ⊕ C) × (P ⊕ C))) : Prop :=
  IsRainbow H D.rolePos es ∧
    ∀ e ∈ es, D.project e.1 = cell.left ∧ D.project e.2 = cell.right

theorem cellRainbow_length_le {cell : QueueAudit.Cell}
    {es : List ((P ⊕ C) × (P ⊕ C))} (h : D.CellRainbow cell es) : es.length ≤ q := by
  have heq : D.baseLayout.pos = D.rolePos := funext D.baseLayout_pos
  have hr : IsRainbow H D.baseLayout.pos es := by rw [heq]; exact h.1
  exact D.baseLayout.rainbow_length_le es hr

theorem empty_cellRainbow (cell : QueueAudit.Cell) : D.CellRainbow cell [] := by
  simp [CellRainbow, IsRainbow]

noncomputable def width (cell : QueueAudit.Cell) : Nat := by
  classical
  exact Nat.findGreatest (fun r => ∃ es, D.CellRainbow cell es ∧ es.length = r) q

theorem width_le (cell : QueueAudit.Cell) : D.width cell ≤ q := by
  classical
  exact Nat.findGreatest_le q

theorem width_attained (cell : QueueAudit.Cell) :
    ∃ es, D.CellRainbow cell es ∧ es.length = D.width cell := by
  classical
  exact Nat.findGreatest_spec
    (P := fun r => ∃ es, D.CellRainbow cell es ∧ es.length = r)
    (Nat.zero_le q) ⟨[], D.empty_cellRainbow cell, rfl⟩

theorem length_le_width {cell : QueueAudit.Cell}
    {es : List ((P ⊕ C) × (P ⊕ C))} (h : D.CellRainbow cell es) : es.length ≤ D.width cell := by
  classical
  exact Nat.le_findGreatest (D.cellRainbow_length_le h) ⟨es,h,rfl⟩

theorem positive_width_has_edge (cell : QueueAudit.Cell) (h : 0 < D.width cell) :
    ∃ x y, H.Adj x y ∧ D.project x = cell.left ∧ D.project y = cell.right := by
  obtain ⟨es, hr, hlen⟩ := D.width_attained cell
  have hnon : es ≠ [] := by intro he; simp [he] at hlen; omega
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil es hnon
  exact ⟨e.1,e.2,(hr.1.1 e he).1,hr.2 e he⟩

theorem positive_width_ordered (cell : QueueAudit.Cell) (h : 0 < D.width cell) :
    cell.left ≤ cell.right := by
  obtain ⟨es,hr,hlen⟩ := D.width_attained cell
  have hnon : es ≠ [] := by intro he; simp [he] at hlen; omega
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil es hnon
  have hp := D.project_le_of_rolePos_lt (hr.1.1 e he).2
  have hh := hr.2 e he
  omega

theorem edge_positive_width {x y : P ⊕ C} (hadj : H.Adj x y) :
    1 ≤ D.width ⟨min (D.project x) (D.project y), max (D.project x) (D.project y)⟩ := by
  have hne : D.rolePos x ≠ D.rolePos y := fun h => hadj.ne (D.rolePos_injective h)
  by_cases hxy : D.rolePos x < D.rolePos y
  · have hproj := D.project_le_of_rolePos_lt hxy
    have hr : D.CellRainbow ⟨D.project x,D.project y⟩ [(x,y)] := by
      simp [CellRainbow, IsRainbow, hadj, hxy]
    have hh := D.length_le_width hr
    simpa [Nat.min_eq_left hproj, Nat.max_eq_right hproj] using hh
  · have hyx : D.rolePos y < D.rolePos x := by omega
    have hproj := D.project_le_of_rolePos_lt hyx
    have hr : D.CellRainbow ⟨D.project y,D.project x⟩ [(y,x)] := by
      simp [CellRainbow, IsRainbow, hadj.symm, hyx]
    have hh := D.length_le_width hr
    simpa [Nat.min_eq_right hproj, Nat.max_eq_left hproj] using hh

theorem public_left_width_le_one (cell : QueueAudit.Cell) (c : C)
    (hleft : cell.left = D.project (Sum.inr c)) : D.width cell ≤ 1 := by
  obtain ⟨es,hr,hlen⟩ := D.width_attained cell
  cases es with
  | nil => simp at hlen; omega
  | cons a es =>
    cases es with
    | nil => simp at hlen; omega
    | cons b es =>
      have ha := D.public_project_unique c a.1 ((hr.2 a (by simp)).1.trans hleft)
      have hb := D.public_project_unique c b.1 ((hr.2 b (by simp)).1.trans hleft)
      have hnest := (List.pairwise_cons.mp hr.1.2).1 b (by simp)
      rw [ha,hb] at hnest
      omega

theorem public_right_width_le_one (cell : QueueAudit.Cell) (c : C)
    (hright : cell.right = D.project (Sum.inr c)) : D.width cell ≤ 1 := by
  obtain ⟨es,hr,hlen⟩ := D.width_attained cell
  cases es with
  | nil => simp at hlen; omega
  | cons a es =>
    cases es with
    | nil => simp at hlen; omega
    | cons b es =>
      have ha := D.public_project_unique c a.2 ((hr.2 a (by simp)).2.trans hright)
      have hb := D.public_project_unique c b.2 ((hr.2 b (by simp)).2.trans hright)
      have hnest := (List.pairwise_cons.mp hr.1.2).1 b (by simp)
      rw [ha,hb] at hnest
      omega

theorem public_diagonal_zero (c : C) :
    D.width ⟨D.project (Sum.inr c),D.project (Sum.inr c)⟩ = 0 := by
  by_contra h
  have hpos : 0 < D.width ⟨D.project (Sum.inr c),D.project (Sum.inr c)⟩ := by omega
  obtain ⟨x,y,hxy,hx,hy⟩ := D.positive_width_has_edge _ hpos
  have hx' := D.public_project_unique c x hx
  have hy' := D.public_project_unique c y hy
  subst x; subst y
  exact H.loopless _ hxy

end FullQueue.NormalizedSample
