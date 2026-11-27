import Std

namespace QueueAudit

/-- Strict up/down constraints along a path, with no edge constrained both ways. -/
def Pattern : List Bool → List Nat → Prop
  | [], [_] => True
  | b :: bs, x :: y :: ys =>
      (if b then x < y else y < x) ∧ Pattern bs (y :: ys)
  | _, _ => False

def zigzagRanks : List Bool → List Nat
  | [] => [0]
  | b :: bs =>
      let old := zigzagRanks bs
      if b then 0 :: old.map Nat.succ else old.length :: old

theorem ranks_length (bs : List Bool) : (zigzagRanks bs).length = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [zigzagRanks, ih]

theorem ranks_bound (bs : List Bool) : ∀ x ∈ zigzagRanks bs,
    x < (zigzagRanks bs).length := by
  induction bs with
  | nil => simp [zigzagRanks]
  | cons b bs ih =>
    cases b
    · intro x hx
      simp only [zigzagRanks, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
      simp only [zigzagRanks, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases hx with h | h
      · omega
      · have := ih x h; omega
    · intro x hx
      simp only [zigzagRanks, ↓reduceIte, List.mem_cons] at hx
      simp only [zigzagRanks, ↓reduceIte, List.length_cons, List.length_map]
      rcases hx with h | h
      · omega
      · obtain ⟨y, hy, heq⟩ := List.mem_map.mp h
        have := ih y hy
        omega

theorem ranks_nodup (bs : List Bool) : (zigzagRanks bs).Nodup := by
  induction bs with
  | nil => simp [zigzagRanks]
  | cons b bs ih =>
    cases b
    · simp only [zigzagRanks, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro h
      have := ranks_bound bs (zigzagRanks bs).length h
      omega
    · simp only [zigzagRanks, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro h
        obtain ⟨x, _, heq⟩ := List.mem_map.mp h
        omega
      · change List.Pairwise (fun x y => x ≠ y) ((zigzagRanks bs).map Nat.succ)
        apply List.pairwise_map.mpr
        exact ih.imp (fun h heq => h (Nat.succ.inj heq))

theorem pattern_shift (bs : List Bool) (xs : List Nat) (h : Pattern bs xs) :
    Pattern bs (xs.map Nat.succ) := by
  induction bs generalizing xs with
  | nil =>
    cases xs with
    | nil => cases h
    | cons x xs => cases xs <;> simp [Pattern] at *
  | cons b bs ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases xs with
      | nil => cases h
      | cons y ys =>
        have hh : (if b then x < y else y < x) ∧ Pattern bs (y :: ys) := h
        have ht := ih (y :: ys) hh.2
        change (if b then x.succ < y.succ else y.succ < x.succ) ∧
          Pattern bs ((y :: ys).map Nat.succ)
        refine ⟨?_, ht⟩
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem ranks_pattern (bs : List Bool) : Pattern bs (zigzagRanks bs) := by
  induction bs with
  | nil => simp [Pattern, zigzagRanks]
  | cons b bs ih =>
    have hl := ranks_length bs
    have hb := ranks_bound bs
    generalize heq : zigzagRanks bs = old at *
    cases old with
    | nil => simp at hl
    | cons x xs =>
      cases b
      · have hx := hb x (by simp)
        simpa [zigzagRanks, heq, Pattern] using And.intro hx ih
      · have ht := pattern_shift bs (x :: xs) ih
        simpa [zigzagRanks, heq, Pattern] using And.intro (Nat.zero_lt_succ x) ht

/-- T14's path-constraint sublemma: mutually distinct bounded copy indices exist.
The construction is recursive and linear in the number of cells. -/
theorem distinct_path_assignment (bs : List Bool) :
    ∃ xs : List Nat, xs.length = bs.length + 1 ∧ xs.Nodup ∧
      (∀ x ∈ xs, x < xs.length) ∧ Pattern bs xs := by
  exact ⟨zigzagRanks bs, ranks_length bs, ranks_nodup bs,
    ranks_bound bs, ranks_pattern bs⟩

structure ExpandedPosition where
  project : Nat
  copyIndex : Nat
  role : Nat
  deriving DecidableEq

def Before (x y : ExpandedPosition) : Prop :=
  x.project < y.project ∨ (x.project = y.project ∧
    (x.copyIndex < y.copyIndex ∨
      (x.copyIndex = y.copyIndex ∧ x.role < y.role)))

theorem before_irrefl (x : ExpandedPosition) : ¬ Before x x := by
  simp [Before]

theorem before_trans (x y z : ExpandedPosition) (hxy : Before x y)
    (hyz : Before y z) : Before x z := by
  simp only [Before] at *
  omega

/-- Distinct cells sharing a private project use different copies in the required
direction. This produces four strictly ordered, hence distinct, endpoints. -/
theorem nested_cells_realized (ol or il ir : ExpandedPosition)
    (houtCopy : ol.copyIndex = or.copyIndex)
    (hinCopy : il.copyIndex = ir.copyIndex)
    (hleft : ol.project ≤ il.project) (hright : ir.project ≤ or.project)
    (hleftCopy : ol.project = il.project → ol.copyIndex < il.copyIndex)
    (hrightCopy : or.project = ir.project → ir.copyIndex < or.copyIndex)
    (hin : Before il ir) :
    Before ol il ∧ Before il ir ∧ Before ir or := by
  have hl : Before ol il := by
    simp only [Before]
    have := hleftCopy
    omega
  have hr : Before ir or := by
    simp only [Before]
    have := hrightCopy
    omega
  exact ⟨hl, hin, hr⟩

end QueueAudit
