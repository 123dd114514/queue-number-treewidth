import QueueAudit.IntervalChain

namespace QueueAudit

theorem inside_trans {a b c : Cell} (hab : Inside a b) (hbc : Inside b c) :
    Inside a c := by
  simp only [Inside] at *
  omega

theorem inside_antisymm {a b : Cell} (hab : Inside a b) (hba : Inside b a) :
    a = b := by
  apply (cell_ext_iff a b).mpr
  simp only [Inside] at *
  omega

/-- Full weighted height definition on finite, non-repeating nested cell lists. -/
def WeightedHeight4 (w : Cell → Nat) : Prop :=
  ∀ cs : List Cell, (∀ c ∈ cs, c.left < c.right) →
    cs.Pairwise Inside → cs.Nodup → (cs.map w).sum ≤ 4

theorem height_three (w : Cell → Nat) (hheight : WeightedHeight4 w)
    (a b c : Cell) (ha : a.left < a.right) (hb : b.left < b.right)
    (hc : c.left < c.right) (hab : Inside a b) (hbc : Inside b c)
    (hneab : a ≠ b) (hneac : a ≠ c) (hnebc : b ≠ c) :
    w a + w b + w c ≤ 4 := by
  have hvalid : ∀ x ∈ [a,b,c], x.left < x.right := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h <;> subst x <;> assumption
  have hpair : [a,b,c].Pairwise Inside := by
    have hac := inside_trans hab hbc
    simp [List.pairwise_cons, hab, hac, hbc]
  have hnodup : [a,b,c].Nodup := by simp [hneab, hneac, hnebc]
  have h := hheight [a,b,c] hvalid hpair hnodup
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- T19's heavy-cell antichain. The support assumption is explicit: a heavy cell
has a strictly larger positive support cell (obtained on paper from a light K4 outer pair). -/
theorem heavy_antichain (w : Cell → Nat) (hheight : WeightedHeight4 w)
    (hsupport : ∀ e, e.left < e.right → 2 ≤ w e →
      ∃ s, s.left < s.right ∧ Inside s e ∧ s ≠ e ∧ 1 ≤ w s)
    (e f : Cell) (he : e.left < e.right) (hf : f.left < f.right)
    (hew : 2 ≤ w e) (hfw : 2 ≤ w f) (hne : e ≠ f) : ¬ Inside e f := by
  intro hef
  obtain ⟨s, hsvalid, hse, hsne, hsw⟩ := hsupport e he hew
  have hsnf : s ≠ f := by
    intro h
    have hes : Inside e s := by simpa [h] using hef
    exact hsne (inside_antisymm hse hes)
  have hcost := height_three w hheight s e f hsvalid he hf hse hef hsne hsnf hne
  omega

theorem heavy_right_unique (w : Cell → Nat) (hheight : WeightedHeight4 w)
    (hsupport : ∀ e, e.left < e.right → 2 ≤ w e →
      ∃ s, s.left < s.right ∧ Inside s e ∧ s ≠ e ∧ 1 ≤ w s)
    (a b c : Nat) (hab : a < b) (hac : a < c)
    (hb : 2 ≤ w ⟨a,b⟩) (hc : 2 ≤ w ⟨a,c⟩) : b = c := by
  by_cases heq : b = c
  · exact heq
  · have hbc : (⟨a,b⟩ : Cell) ≠ ⟨a,c⟩ := by
      intro h; exact heq (congrArg Cell.right h)
    by_cases hle : c ≤ b
    · have h := heavy_antichain w hheight hsupport ⟨a,b⟩ ⟨a,c⟩ hab hac hb hc hbc
      exact False.elim (h ⟨Nat.le_refl _, hle⟩)
    · have h := heavy_antichain w hheight hsupport ⟨a,c⟩ ⟨a,b⟩ hac hab hc hb hbc.symm
      exact False.elim (h ⟨Nat.le_refl _, by change b ≤ c; omega⟩)

theorem heavy_left_unique (w : Cell → Nat) (hheight : WeightedHeight4 w)
    (hsupport : ∀ e, e.left < e.right → 2 ≤ w e →
      ∃ s, s.left < s.right ∧ Inside s e ∧ s ≠ e ∧ 1 ≤ w s)
    (a b c : Nat) (hab : a < b) (hcb : c < b)
    (ha : 2 ≤ w ⟨a,b⟩) (hc : 2 ≤ w ⟨c,b⟩) : a = c := by
  by_cases heq : a = c
  · exact heq
  · have hac : (⟨a,b⟩ : Cell) ≠ ⟨c,b⟩ := by
      intro h; exact heq (congrArg Cell.left h)
    by_cases hle : a ≤ c
    · have h := heavy_antichain w hheight hsupport ⟨a,b⟩ ⟨c,b⟩ hab hcb ha hc hac
      exact False.elim (h ⟨hle, Nat.le_refl _⟩)
    · have h := heavy_antichain w hheight hsupport ⟨c,b⟩ ⟨a,b⟩ hcb hab hc ha hac.symm
      exact False.elim (h ⟨by change c ≤ a; omega, Nat.le_refl _⟩)

end QueueAudit
