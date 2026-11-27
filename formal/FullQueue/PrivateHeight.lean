import FullQueue.WeightedChain
import QueueAudit.HeavyCells

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

def NoPublicProject (i : Nat) : Prop := ∀ c : C, D.project (Sum.inr c) ≠ i
def PrivateCell (c : QueueAudit.Cell) : Prop := D.NoPublicProject c.left ∧ D.NoPublicProject c.right

theorem private_project (u : P) : D.NoPublicProject (D.project (Sum.inl u)) :=
  fun c => D.root_ne_blockKey c u

theorem private_compatible {a b : QueueAudit.Cell} (ha : D.PrivateCell a) :
    D.PublicCompatible a b := by
  intro c h
  rcases h.1 with hl | hr
  · exact ha.1 c hl.symm
  · exact ha.2 c hr.symm

theorem publicCompatible_symm {a b : QueueAudit.Cell} (h : D.PublicCompatible a b) :
    D.PublicCompatible b a := fun c hc => h c hc.symm

theorem private_interval (A B : Nat) (hA : D.NoPublicProject A) (hB : D.NoPublicProject B) :
    D.PrivateCell ⟨min A B,max A B⟩ := by
  by_cases h : A ≤ B
  · simpa only [Nat.min_eq_left h,Nat.max_eq_right h] using And.intro hA hB
  · have h' : B ≤ A := by omega
    simpa only [Nat.min_eq_right h',Nat.max_eq_left h'] using And.intro hB hA

theorem filter_positive_sum (cs : List QueueAudit.Cell) :
    ((cs.filter (fun c => decide (0 < D.width c))).map D.width).sum = (cs.map D.width).sum := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : 0 < D.width c
    · simp [hc,ih]
    · have hz : D.width c = 0 := by omega
      simp [hc,hz,ih]

/-- The actual sampled layout bounds every admissible weighted chain, including
chains with zero-weight cells. -/
theorem admissible_chain_weight_le (cs : List QueueAudit.Cell) (hq : q ≤ 4)
    (hchain : cs.Pairwise D.NestedCells) : (cs.map D.width).sum ≤ q := by
  classical
  let positive := cs.filter (fun c => decide (0 < D.width c))
  have hp : ∀ c ∈ positive, 0 < D.width c := by
    intro c hc
    exact of_decide_eq_true (List.mem_filter.mp hc).2
  have hh := D.positive_chain_weight_le positive hq
    (hchain.sublist List.filter_sublist) hp
  simpa only [positive, D.filter_positive_sum] using hh

theorem private_chain_weight_le (cs : List QueueAudit.Cell) (hq : q ≤ 4)
    (hinside : cs.Pairwise QueueAudit.Inside) (hnd : cs.Nodup)
    (hprivate : ∀ c ∈ cs, D.PrivateCell c) : (cs.map D.width).sum ≤ q := by
  have hchain : cs.Pairwise D.NestedCells := by
    apply (hinside.and hnd).imp_of_mem
    intro a b ha hb h
    exact ⟨h.1,h.2,D.private_compatible (hprivate a ha)⟩
  exact D.admissible_chain_weight_le cs hq hchain

theorem two_cell_cost (a b : QueueAudit.Cell)
    (hinside : QueueAudit.Inside a b) (hne : a ≠ b) (hpub : D.PublicCompatible a b) :
    D.width a + D.width b ≤ q := by
  have hstep : D.NestedCells a b := ⟨hinside,hne,hpub⟩
  have hh := D.short_chain_weight_le [a,b] (by simp [List.pairwise_cons,hstep]) (by simp)
  simpa using hh

theorem three_private_cell_cost (a b c : QueueAudit.Cell) (hq : q ≤ 4)
    (ha : D.PrivateCell a) (hb : D.PrivateCell b) (hc : D.PrivateCell c)
    (hab : QueueAudit.Inside a b) (hbc : QueueAudit.Inside b c)
    (hneab : a ≠ b) (hneac : a ≠ c) (hnebc : b ≠ c) :
    D.width a + D.width b + D.width c ≤ q := by
  have hac := QueueAudit.inside_trans hab hbc
  have hlist : [a,b,c].Pairwise QueueAudit.Inside := by simp [List.pairwise_cons,hab,hac,hbc]
  have hnd : [a,b,c].Nodup := by simp [hneab,hneac,hnebc]
  have hp : ∀ x ∈ [a,b,c], D.PrivateCell x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hh := D.private_chain_weight_le [a,b,c] hq hlist hnd hp
  simpa [Nat.add_assoc] using hh

theorem three_cell_cost (a b c : QueueAudit.Cell)
    (hab : QueueAudit.Inside a b) (hbc : QueueAudit.Inside b c)
    (hneab : a ≠ b) (hneac : a ≠ c) (hnebc : b ≠ c)
    (hpubAB : D.PublicCompatible a b) (hpubAC : D.PublicCompatible a c) (hpubBC : D.PublicCompatible b c) :
    D.width a + D.width b + D.width c ≤ q := by
  have hAB : D.NestedCells a b := ⟨hab,hneab,hpubAB⟩
  have hAC : D.NestedCells a c := ⟨QueueAudit.inside_trans hab hbc,hneac,hpubAC⟩
  have hBC : D.NestedCells b c := ⟨hbc,hnebc,hpubBC⟩
  have hh := D.short_chain_weight_le [a,b,c]
    (by simp [List.pairwise_cons,hAB,hAC,hBC]) (by simp)
  simpa [Nat.add_assoc] using hh

theorem four_private_cell_cost (a b c d : QueueAudit.Cell) (hq : q ≤ 4)
    (ha : D.PrivateCell a) (hb : D.PrivateCell b) (hc : D.PrivateCell c) (hd : D.PrivateCell d)
    (hab : QueueAudit.Inside a b) (hbc : QueueAudit.Inside b c) (hcd : QueueAudit.Inside c d)
    (hnd : [a,b,c,d].Nodup) : D.width a + D.width b + D.width c + D.width d ≤ q := by
  have hac := QueueAudit.inside_trans hab hbc
  have had := QueueAudit.inside_trans hac hcd
  have hbd := QueueAudit.inside_trans hbc hcd
  have hi : [a,b,c,d].Pairwise QueueAudit.Inside := by
    simp [List.pairwise_cons,hab,hbc,hcd,hac,had,hbd]
  have hp : ∀ x ∈ [a,b,c,d], D.PrivateCell x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hh := D.private_chain_weight_le [a,b,c,d] hq hi hnd hp
  simpa [Nat.add_assoc] using hh

noncomputable def privateWidth (c : QueueAudit.Cell) : Nat := by
  classical
  exact if D.PrivateCell c then D.width c else 0

theorem privateWidth_sum (cs : List QueueAudit.Cell) :
    (cs.map D.privateWidth).sum =
      ((cs.filter (fun c => @decide (D.PrivateCell c) (Classical.propDecidable _))).map D.width).sum := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : D.PrivateCell c <;> simp [privateWidth,hc,ih]

/-- The full private weighted-height property used in T19 is now a theorem
derived from a real finite queue layout, not a normalization premise. -/
theorem private_weighted_height (hq : q ≤ 4) : QueueAudit.WeightedHeight4 D.privateWidth := by
  classical
  intro cs _ hinside hnd
  let ps := cs.filter (fun c => decide (D.PrivateCell c))
  have hp : ∀ c ∈ ps, D.PrivateCell c := by
    intro c hc
    exact of_decide_eq_true (List.mem_filter.mp hc).2
  have hh := D.private_chain_weight_le ps hq
    (hinside.sublist List.filter_sublist) (hnd.sublist List.filter_sublist) hp
  have hsum : (cs.map D.privateWidth).sum = (ps.map D.width).sum := by
    exact D.privateWidth_sum cs
  omega

end FullQueue.NormalizedSample
