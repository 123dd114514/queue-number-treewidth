import QueueAudit.IntervalChain

namespace QueueAudit

/-- The explicit routes stay within ranks zero through four. -/
theorem five_interval_chain_bounded (e f : Cell)
    (he : e.left < e.right) (her : e.right ≤ 4)
    (_hf : f.left < f.right) (_hfr : f.right ≤ 4)
    (hne : e ≠ f) (houter : f ≠ ⟨0, 4⟩)
    (hl : e.left = 0 → f.left ≠ 0)
    (hr : e.right = 4 → f.right ≠ 4) : ∃ a b c d, Good4 e f a b c d ∧ a=⟨0,4⟩ := by
  by_cases el : e.left = 0
  · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨0,2⟩, ⟨0,1⟩, ?_, rfl⟩
    have fl := hl el
    simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff]
    simp only [ne_eq, cell_ext_iff] at hne houter
    try dsimp at *
    omega
  by_cases er : e.right = 4
  · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨3,4⟩, ?_, rfl⟩
    have fr := hr er
    simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff]
    try dsimp at *
    omega
  have casesE : (e.left = 1 ∧ e.right = 2) ∨
      (e.left = 1 ∧ e.right = 3) ∨ (e.left = 2 ∧ e.right = 3) := by omega
  simp only [ne_eq, cell_ext_iff] at hne houter
  rcases casesE with h12 | h13 | h23
  · by_cases avoidFirst : Avoids f ⟨0,4⟩ ⟨0,3⟩ ⟨0,2⟩ ⟨1,2⟩
    · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨0,2⟩, ⟨1,2⟩, ?_, rfl⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
    · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨1,3⟩, ⟨1,2⟩, ?_, rfl⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
  · by_cases avoidFirst : Avoids f ⟨0,4⟩ ⟨0,3⟩ ⟨1,3⟩ ⟨1,2⟩
    · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨1,2⟩, ?_, rfl⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
    · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨1,3⟩, ⟨2,3⟩, ?_, rfl⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
  · by_cases avoidFirst : Avoids f ⟨0,4⟩ ⟨0,3⟩ ⟨1,3⟩ ⟨2,3⟩
    · refine ⟨⟨0,4⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨2,3⟩, ?_, rfl⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega
    · refine ⟨⟨0,4⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,3⟩, ?_, rfl⟩
      simp only [Good4, Chain4, Inside, Includes, Avoids, ne_eq, cell_ext_iff] at *
      try dsimp at *
      omega

end QueueAudit
