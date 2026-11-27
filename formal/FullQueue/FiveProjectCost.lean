import FullQueue.BoundedFiveChain
import FullQueue.PrivateHeight

namespace QueueAudit

def mapCell (f : Nat → Nat) (c : Cell) : Cell := ⟨f c.left,f c.right⟩

theorem mapCell_injective {f : Nat → Nat} (hf : Function.Injective f) : Function.Injective (mapCell f) := by
  intro a b he
  apply (cell_ext_iff a b).mpr
  exact ⟨hf (congrArg Cell.left he),hf (congrArg Cell.right he)⟩

theorem mapCell_inside {f : Nat → Nat} (hf : Monotone f) {a b : Cell} (h : Inside a b) :
    Inside (mapCell f a) (mapCell f b) := ⟨hf h.1,hf h.2⟩

def extendFive (f : Fin 5 → Nat) (i : Nat) : Nat := if hi : i<5 then f ⟨i,hi⟩ else f 4+(i-4)

@[simp] theorem extendFive_apply (f : Fin 5 → Nat) (i : Fin 5) : extendFive f i.val=f i := by
  simp only [extendFive,dif_pos i.isLt]

theorem extendFive_strictMono (f : Fin 5 → Nat) (hf : StrictMono f) : StrictMono (extendFive f) := by
  intro i j hij
  by_cases hi : i<5 <;> by_cases hj : j<5
  · simp only [extendFive,dif_pos hi,dif_pos hj]
    exact hf hij
  · simp only [extendFive,dif_pos hi,dif_neg hj]
    have hb : f ⟨i,hi⟩≤f 4 := hf.monotone (by change i≤4; omega)
    omega
  · omega
  · simp only [extendFive,dif_neg hi,dif_neg hj]
    omega

end QueueAudit

namespace FullQueue.NormalizedSample

variable {P C : Type} {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- A bounded four-cell route in five private projects translates to an actual
weighted chain. Each required cell is justified by an actual positive width. -/
theorem five_project_missing_heavy_contradiction (f : Fin 5 → Nat) (hf : StrictMono f)
    (hpriv : ∀ i, D.NoPublicProject (f i))
    (e missing : QueueAudit.Cell)
    (he : e.left<e.right) (her : e.right≤4)
    (hm : missing.left<missing.right) (hmr : missing.right≤4)
    (hne : e≠missing) (houter : missing≠⟨0,4⟩)
    (hl : e.left=0 → missing.left≠0) (hr : e.right=4 → missing.right≠4)
    (hheavy : 2≤D.width (QueueAudit.mapCell (QueueAudit.extendFive f) e))
    (hpositive : ∀ c : QueueAudit.Cell, c.left<c.right → c.right≤4 → c≠missing →
      1≤D.width (QueueAudit.mapCell (QueueAudit.extendFive f) c)) : False := by
  obtain ⟨a,b,c,d,hGood,hA⟩ := QueueAudit.five_interval_chain_bounded e missing he her hm hmr hne houter hl hr
  rcases hGood with ⟨hChain,hInclude,hAvoid⟩
  rcases hChain with ⟨ha,hb,hc,hd,hab,hbc,hcd,hneab,hneac,hnead,hnebc,hnebd,hnecd⟩
  have hAr : a.right=4 := congrArg QueueAudit.Cell.right hA
  change a.right=4 at hAr
  have hBr : b.right≤4 := le_trans hab.2 hAr.le
  have hCr : c.right≤4 := le_trans hbc.2 hBr
  have hDr : d.right≤4 := le_trans hcd.2 hCr
  let g := QueueAudit.extendFive f
  have hg : StrictMono g := QueueAudit.extendFive_strictMono f hf
  have hp (x : QueueAudit.Cell) (hx : x.left<x.right) (hxr : x.right≤4) :
      D.PrivateCell (QueueAudit.mapCell g x) := by
    have hxl : x.left<5 := by omega
    have hxr' : x.right<5 := by omega
    change D.NoPublicProject (g x.left) ∧ D.NoPublicProject (g x.right)
    simpa only [g,QueueAudit.extendFive,dif_pos hxl,dif_pos hxr'] using
      And.intro (hpriv ⟨x.left,hxl⟩) (hpriv ⟨x.right,hxr'⟩)
  have hnd : [QueueAudit.mapCell g a,QueueAudit.mapCell g b,QueueAudit.mapCell g c,QueueAudit.mapCell g d].Nodup := by
    exact (show [a,b,c,d].Nodup by simp [hneab,hneac,hnead,hnebc,hnebd,hnecd]).map
      (QueueAudit.mapCell_injective hg.injective)
  have hcost := D.four_private_cell_cost (QueueAudit.mapCell g a) (QueueAudit.mapCell g b)
    (QueueAudit.mapCell g c) (QueueAudit.mapCell g d) (by decide)
    (hp a ha hAr.le) (hp b hb hBr) (hp c hc hCr) (hp d hd hDr)
    (QueueAudit.mapCell_inside hg.monotone hab) (QueueAudit.mapCell_inside hg.monotone hbc)
    (QueueAudit.mapCell_inside hg.monotone hcd) hnd
  have hlow := QueueAudit.heavy_chain_cost (fun x => D.width (QueueAudit.mapCell g x)) e a b c d hInclude hheavy
    (hpositive a ha hAr.le hAvoid.1.symm) (hpositive b hb hBr hAvoid.2.1.symm)
    (hpositive c hc hCr hAvoid.2.2.1.symm) (hpositive d hd hDr hAvoid.2.2.2.symm)
  dsimp only at hlow
  omega

end FullQueue.NormalizedSample
