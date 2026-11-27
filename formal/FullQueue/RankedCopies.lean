import QueueAudit.IntervalChain
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace FullQueue

def cellKey (c : QueueAudit.Cell) : Nat ×ₗ Nat := toLex (c.left + c.right,c.left)

theorem cellKey_injective : Function.Injective cellKey := by
  intro a b h
  have hh := congrArg ofLex h
  have hsum := congrArg (fun z : Nat × Nat => z.1) hh
  have hleft := congrArg (fun z : Nat × Nat => z.2) hh
  apply (QueueAudit.cell_ext_iff a b).mpr
  dsimp [cellKey] at hsum hleft
  omega

noncomputable instance cellLinearOrder : LinearOrder QueueAudit.Cell :=
  LinearOrder.lift' cellKey cellKey_injective

theorem cell_lt_iff (a b : QueueAudit.Cell) : a < b ↔
    a.left + a.right < b.left + b.right ∨
    (a.left + a.right = b.left + b.right ∧ a.left < b.left) := by
  exact Prod.Lex.toLex_lt_toLex

noncomputable def cellRank (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (c : QueueAudit.Cell) (hc : c ∈ cs) : Fin cs.length :=
  (cs.toFinset.orderIsoOfFin (List.toFinset_card_of_nodup hnd)).symm
    ⟨c,List.mem_toFinset.mpr hc⟩

noncomputable def cellCopy (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (hs : cs.length ≤ 6) (c : QueueAudit.Cell) (hc : c ∈ cs) : Fin 6 :=
  Fin.castLE hs (cellRank cs hnd c hc).rev

theorem cellCopy_lt_of_key_gt (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (hs : cs.length ≤ 6) (c d : QueueAudit.Cell) (hc : c ∈ cs) (hd : d ∈ cs)
    (hdc : d < c) : cellCopy cs hnd hs c hc < cellCopy cs hnd hs d hd := by
  let iso := cs.toFinset.orderIsoOfFin (List.toFinset_card_of_nodup hnd)
  have hRank : cellRank cs hnd d hd < cellRank cs hnd c hc :=
    iso.symm.strictMono hdc
  exact Fin.rev_lt_rev.mpr hRank

/-- Shared-left cells need increasing copy indices. The rank of -(left+right),
with a deterministic tie-break, gives all required inequalities at once. -/
theorem cellCopy_shared_left (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (hs : cs.length ≤ 6) (c d : QueueAudit.Cell) (hc : c ∈ cs) (hd : d ∈ cs)
    (hinside : QueueAudit.Inside c d) (hne : c ≠ d) (hl : c.left = d.left) :
    cellCopy cs hnd hs c hc < cellCopy cs hnd hs d hd := by
  apply cellCopy_lt_of_key_gt cs hnd hs c d hc hd
  apply (cell_lt_iff d c).mpr
  have hneq : c.right ≠ d.right := by
    intro h
    exact hne ((QueueAudit.cell_ext_iff c d).mpr ⟨hl,h⟩)
  dsimp [QueueAudit.Inside] at hinside
  left
  omega

theorem cellCopy_shared_right (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (hs : cs.length ≤ 6) (c d : QueueAudit.Cell) (hc : c ∈ cs) (hd : d ∈ cs)
    (hinside : QueueAudit.Inside c d) (hne : c ≠ d) (hr : c.right = d.right) :
    cellCopy cs hnd hs d hd < cellCopy cs hnd hs c hc := by
  apply cellCopy_lt_of_key_gt cs hnd hs d c hd hc
  apply (cell_lt_iff c d).mpr
  have hneq : c.left ≠ d.left := by
    intro h
    exact hne ((QueueAudit.cell_ext_iff c d).mpr ⟨h,hr⟩)
  dsimp [QueueAudit.Inside] at hinside
  left
  omega

noncomputable def allocatedCopy (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (hs : cs.length ≤ 6) (c : QueueAudit.Cell) : Fin 6 := by
  classical
  exact if hc : c ∈ cs then cellCopy cs hnd hs c hc else 0

theorem allocatedCopy_eq (cs : List QueueAudit.Cell) (hnd : cs.Nodup)
    (hs : cs.length ≤ 6) (c : QueueAudit.Cell) (hc : c ∈ cs) :
    allocatedCopy cs hnd hs c = cellCopy cs hnd hs c hc := by
  classical
  simp [allocatedCopy, hc]

end FullQueue
