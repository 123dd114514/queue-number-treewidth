import Std

/-!
Five-project interval-chain arguments used in T18 and T20.
This module proves symbolic arithmetic statements, not a search over layouts.
No graph-normalization statement is assumed or proved here.
-/
namespace QueueAudit

structure Cell where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def Inside (outer inner : Cell) : Prop :=
  outer.left ≤ inner.left ∧ inner.right ≤ outer.right

def Chain4 (a b c d : Cell) : Prop :=
  a.left < a.right ∧ b.left < b.right ∧
  c.left < c.right ∧ d.left < d.right ∧
  Inside a b ∧ Inside b c ∧ Inside c d ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Includes (e a b c d : Cell) : Prop :=
  e = a ∨ e = b ∨ e = c ∨ e = d

def Avoids (f a b c d : Cell) : Prop :=
  f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d

def Good4 (e f a b c d : Cell) : Prop :=
  Chain4 a b c d ∧ Includes e a b c d ∧ Avoids f a b c d

def HasGood4 (e f : Cell) : Prop :=
  ∃ a b c d, Good4 e f a b c d

theorem cell_ext_iff (a b : Cell) :
    a = b ↔ a.left = b.left ∧ a.right = b.right := by
  cases a; cases b; simp

/-- Two boundary routes and two routes for each interior target suffice. -/
theorem five_interval_chain (e f : Cell)
    (he : e.left < e.right) (her : e.right ≤ 4)
    (_hf : f.left < f.right) (_hfr : f.right ≤ 4)
    (hne : e ≠ f) (houter : f ≠ ⟨0, 4⟩)
    (hl : e.left = 0 → f.left ≠ 0)
    (hr : e.right = 4 → f.right ≠ 4) : HasGood4 e f := by
  by_cases el : e.left = 0
  · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨0,2⟩, ⟨0,1⟩, ?_⟩
    have fl := hl el
    simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff]
    simp only [ne_eq, cell_ext_iff] at hne houter
    try dsimp at *
    omega
  by_cases er : e.right = 4
  · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨3,4⟩, ?_⟩
    have fr := hr er
    simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff]
    try dsimp at *
    omega
  have casesE : (e.left = 1 ∧ e.right = 2) ∨
      (e.left = 1 ∧ e.right = 3) ∨ (e.left = 2 ∧ e.right = 3) := by omega
  simp only [ne_eq, cell_ext_iff] at hne houter
  rcases casesE with h12 | h13 | h23
  · by_cases avoidFirst : Avoids f ⟨0,4⟩ ⟨0,3⟩ ⟨0,2⟩ ⟨1,2⟩
    · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨0,2⟩, ⟨1,2⟩, ?_⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
    · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨1,3⟩, ⟨1,2⟩, ?_⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
  · by_cases avoidFirst : Avoids f ⟨0,4⟩ ⟨0,3⟩ ⟨1,3⟩ ⟨1,2⟩
    · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨1,2⟩, ?_⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
    · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨1,3⟩, ⟨2,3⟩, ?_⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
  · by_cases avoidFirst : Avoids f ⟨0,4⟩ ⟨0,3⟩ ⟨1,3⟩ ⟨2,3⟩
    · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨2,3⟩, ?_⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
    · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,3⟩, ?_⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega

/-- T18: the missing cell and the designated heavy cell have disjoint endpoints. -/
theorem disjoint_missing_chain (e f : Cell)
    (he : e.left < e.right) (her : e.right ≤ 4)
    (hf : f.left < f.right) (hfr : f.right ≤ 4)
    (houter : f ≠ ⟨0, 4⟩)
    (hll : e.left ≠ f.left) (hlr : e.left ≠ f.right)
    (hrl : e.right ≠ f.left) (hrr : e.right ≠ f.right) :
    HasGood4 e f := by
  apply five_interval_chain e f he her hf hfr
  · intro h; exact hll (congrArg Cell.left h)
  · exact houter
  · omega
  · omega

/-- T20: the omitted old vertex is interior; the new vertex is not a heavy endpoint.
The missing cell is allowed to share the omitted endpoint with the heavy cell. -/
theorem middle_missing_chain (e : Cell) (m x : Nat)
    (he : e.left < e.right) (her : e.right ≤ 4)
    (hm0 : 0 < m) (hm4 : m < 4) (hx4 : x ≤ 4)
    (hxm : x ≠ m) (hxl : x ≠ e.left) (hxr : x ≠ e.right) :
    HasGood4 e ⟨min m x, max m x⟩ := by
  have hf : min m x < max m x := by omega
  have hfr : max m x ≤ 4 := by omega
  apply five_interval_chain e ⟨min m x, max m x⟩ he her hf hfr
  · simp only [ne_eq, cell_ext_iff]; omega
  · simp only [ne_eq, cell_ext_iff]; omega
  · dsimp; omega
  · dsimp; omega

/-- A four-cell chain containing one cell of weight at least two costs at least five. -/
theorem heavy_chain_cost (w : Cell → Nat) (e a b c d : Cell)
    (h : Includes e a b c d) (he : 2 ≤ w e)
    (ha : 1 ≤ w a) (hb : 1 ≤ w b) (hc : 1 ≤ w c) (hd : 1 ≤ w d) :
    5 ≤ w a + w b + w c + w d := by
  rcases h with h | h | h | h <;> subst e <;> omega

end QueueAudit
