import FullQueue.PrivateHeight

namespace FullQueue

theorem strict_inside_ne {a b c : QueueAudit.Cell} (hab : QueueAudit.Inside a b)
    (hbc : QueueAudit.Inside b c) (hne : a ≠ b) : a ≠ c := by
  intro h
  have hba : QueueAudit.Inside b a := by simpa only [h] using hbc
  exact hne (QueueAudit.inside_antisymm hab hba)

namespace NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem strict_four_private_cost (a b c d : QueueAudit.Cell) (hq : q ≤ 4)
    (ha : D.PrivateCell a) (hb : D.PrivateCell b) (hc : D.PrivateCell c) (hd : D.PrivateCell d)
    (hab : QueueAudit.Inside a b) (hbc : QueueAudit.Inside b c) (hcd : QueueAudit.Inside c d)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hnecd : c ≠ d) :
    D.width a + D.width b + D.width c + D.width d ≤ q := by
  have hneac := strict_inside_ne hab hbc hneab
  have hnebd := strict_inside_ne hbc hcd hnebc
  have hnead := strict_inside_ne hab (QueueAudit.inside_trans hbc hcd) hneab
  have hnd : [a,b,c,d].Nodup := by simp [hneab,hnebc,hnecd,hneac,hnebd,hnead]
  exact D.four_private_cell_cost a b c d hq ha hb hc hd hab hbc hcd hnd

end NormalizedSample
end FullQueue
