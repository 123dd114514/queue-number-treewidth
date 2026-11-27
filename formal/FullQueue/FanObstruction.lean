import FullQueue.RainbowColoring
import Mathlib.Combinatorics.Pigeonhole

namespace FullQueue

def fanGraph : SimpleGraph (Option (Fin 7)) where
  Adj x y := match x,y with
    | none,none => False
    | none,some _ => True
    | some _,none => True
    | some i,some j => i.val+1=j.val ∨ j.val+1=i.val
  symm x y h := by cases x <;> cases y <;> simpa [or_comm] using h
  loopless x := by cases x <;> simp

theorem fan_path_adj (i : Fin 6) : fanGraph.Adj (some i.castSucc) (some i.succ) := Or.inl rfl

theorem path_incident_card (j : Fin 7) :
    ((Finset.univ : Finset (Fin 6)).filter (fun i => i.castSucc=j ∨ i.succ=j)).card ≤ 2 := by
  classical
  let a := (Finset.univ : Finset (Fin 6)).filter (fun i => i.castSucc=j)
  let b := (Finset.univ : Finset (Fin 6)).filter (fun i => i.succ=j)
  have ha : a.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    apply Fin.ext
    have hh := congrArg Fin.val (hx'.trans hy'.symm)
    exact hh
  have hb : b.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    apply Fin.ext
    have hh := congrArg Fin.val (hx'.trans hy'.symm)
    simp only [Fin.val_succ] at hh
    omega
  have hu : ((Finset.univ : Finset (Fin 6)).filter (fun i => i.castSucc=j ∨ i.succ=j)) = a ∪ b := by
    ext i
    simp [a,b]
  rw [hu]
  have h := Finset.card_union_le a b
  omega

/-- The seven-vertex path plus its universal vertex needs at least two queues.
The proof counts path edges on the two sides of the universal vertex; no layout
or permutation enumeration is used. -/
theorem fan_no_one_queue : ¬ HasQueueLayout fanGraph 1 := by
  classical
  rintro ⟨L⟩
  let w := L.pos none
  let p := fun i : Fin 7 => L.pos (some i)
  have pinj : Function.Injective p := by
    intro i j h
    exact Option.some.inj (L.pos_injective h)
  have pne : ∀ i, p i ≠ w := by
    intro i h
    exact Option.noConfusion (L.pos_injective h)
  have noNest : ∀ a b c d (had : fanGraph.Adj a d) (hbc : fanGraph.Adj b c),
      L.pos a < L.pos b → L.pos b < L.pos c → L.pos c < L.pos d → False := by
    intro a b c d had hbc hab hbcpos hcd
    exact L.no_nest a b c d had hbc hab hbcpos hcd (Subsingleton.elim _ _)
  have noLeft : ∀ a b c : Fin 7, fanGraph.Adj (some b) (some c) →
      p a < p b → p b < p c → p c < w → False := by
    intro a b c hbc hab hbcpos hcw
    exact noNest (some a) (some b) (some c) none trivial hbc hab hbcpos hcw
  have noRight : ∀ a b c : Fin 7, fanGraph.Adj (some b) (some c) →
      w < p b → p b < p c → p c < p a → False := by
    intro a b c hbc hwb hbcpos hca
    exact noNest none (some b) (some c) (some a) trivial hbc hwb hbcpos hca
  have noCrossLeft : ∀ a b d : Fin 7, fanGraph.Adj (some a) (some d) →
      p a < p b → p b < w → w < p d → False := by
    intro a b d had hab hbw hwd
    exact noNest (some a) (some b) none (some d) had trivial hab hbw hwd
  have noCrossRight : ∀ a c d : Fin 7, fanGraph.Adj (some a) (some d) →
      p a < w → w < p c → p c < p d → False := by
    intro a c d had haw hwc hcd
    exact noNest (some a) none (some c) (some d) had trivial haw hwc hcd
  let left := (Finset.univ : Finset (Fin 6)).filter (fun i => p i.castSucc < w ∧ p i.succ < w)
  let right := (Finset.univ : Finset (Fin 6)).filter (fun i => w < p i.castSucc ∧ w < p i.succ)
  let cross := (Finset.univ : Finset (Fin 6)).filter (fun i =>
    (p i.castSucc < w ∧ w < p i.succ) ∨ (p i.succ < w ∧ w < p i.castSucc))
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 7)) p Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) p Finset.univ_nonempty
  have hleftTouch : ∀ i ∈ left, i.castSucc=lo ∨ i.succ=lo := by
    intro i hiL
    have hb := (Finset.mem_filter.mp hiL).2
    apply Classical.byContradiction
    intro hn
    have hn1 : i.castSucc ≠ lo := fun h => hn (Or.inl h)
    have hn2 : i.succ ≠ lo := fun h => hn (Or.inr h)
    have hmin1 := hlo i.castSucc (Finset.mem_univ _)
    have hmin2 := hlo i.succ (Finset.mem_univ _)
    have hneq1 : p i.castSucc ≠ p lo := fun h => hn1 (pinj h)
    have hneq2 : p i.succ ≠ p lo := fun h => hn2 (pinj h)
    have hneq : p i.castSucc ≠ p i.succ := fun h =>
      (fan_path_adj i).ne (congrArg some (pinj h))
    have hminStrict1 : p lo < p i.castSucc := by omega
    have hminStrict2 : p lo < p i.succ := by omega
    by_cases h : p i.castSucc < p i.succ
    · exact noLeft lo i.castSucc i.succ (fan_path_adj i) hminStrict1 h hb.2
    · exact noLeft lo i.succ i.castSucc (fan_path_adj i).symm hminStrict2 (by omega) hb.1
  have hrightTouch : ∀ i ∈ right, i.castSucc=hi ∨ i.succ=hi := by
    intro i hiR
    have hb := (Finset.mem_filter.mp hiR).2
    apply Classical.byContradiction
    intro hn
    have hn1 : i.castSucc ≠ hi := fun h => hn (Or.inl h)
    have hn2 : i.succ ≠ hi := fun h => hn (Or.inr h)
    have hmax1 := hhi i.castSucc (Finset.mem_univ _)
    have hmax2 := hhi i.succ (Finset.mem_univ _)
    have hneq1 : p i.castSucc ≠ p hi := fun h => hn1 (pinj h)
    have hneq2 : p i.succ ≠ p hi := fun h => hn2 (pinj h)
    have hneq : p i.castSucc ≠ p i.succ := fun h =>
      (fan_path_adj i).ne (congrArg some (pinj h))
    have hmaxStrict1 : p i.castSucc < p hi := by omega
    have hmaxStrict2 : p i.succ < p hi := by omega
    by_cases h : p i.castSucc < p i.succ
    · exact noRight hi i.castSucc i.succ (fan_path_adj i) hb.1 h hmaxStrict2
    · exact noRight hi i.succ i.castSucc (fan_path_adj i).symm hb.2 (by omega) hmaxStrict1
  have hleft : left.card ≤ 2 := by
    apply Nat.le_trans (Finset.card_le_card ?_) (path_incident_card lo)
    intro i hiL
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hleftTouch i hiL⟩
  have hright : right.card ≤ 2 := by
    apply Nat.le_trans (Finset.card_le_card ?_) (path_incident_card hi)
    intro i hiR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hrightTouch i hiR⟩
  let lEnd := fun i : Fin 6 => if p i.castSucc < w then i.castSucc else i.succ
  let rEnd := fun i : Fin 6 => if p i.castSucc < w then i.succ else i.castSucc
  have hcrossEnds : ∀ i ∈ cross, p (lEnd i) < w ∧ w < p (rEnd i) ∧
      fanGraph.Adj (some (lEnd i)) (some (rEnd i)) := by
    intro i hiX
    have hh := (Finset.mem_filter.mp hiX).2
    by_cases hc : p i.castSucc < w
    · have hr : w < p i.succ := by omega
      exact ⟨by simpa [lEnd,hc] using hc,by simpa [rEnd,hc] using hr,
        by simpa [lEnd,rEnd,hc] using fan_path_adj i⟩
    · have hl : p i.succ < w := by omega
      have hr : w < p i.castSucc := by omega
      exact ⟨by simpa [lEnd,hc] using hl,by simpa [rEnd,hc] using hr,
        by simpa [lEnd,rEnd,hc] using (fan_path_adj i).symm⟩
  have hIndex : ∀ i, min (lEnd i).val (rEnd i).val = i.val := by
    intro i
    dsimp [lEnd,rEnd]
    split_ifs
    · change min i.val (i.val+1) = i.val
      omega
    · change min (i.val+1) i.val = i.val
      omega
  have hcross : cross.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hiX j hjX
    have hiE := hcrossEnds i hiX
    have hjE := hcrossEnds j hjX
    have hl : p (lEnd i) = p (lEnd j) := by
      apply Classical.byContradiction
      intro hn
      by_cases hc : p (lEnd i) < p (lEnd j)
      · exact noCrossLeft (lEnd i) (lEnd j) (rEnd i) hiE.2.2 hc hjE.1 hiE.2.1
      · exact noCrossLeft (lEnd j) (lEnd i) (rEnd j) hjE.2.2 (by omega) hiE.1 hjE.2.1
    have hr : p (rEnd i) = p (rEnd j) := by
      apply Classical.byContradiction
      intro hn
      by_cases hc : p (rEnd i) < p (rEnd j)
      · exact noCrossRight (lEnd j) (rEnd i) (rEnd j) hjE.2.2 hjE.1 hiE.2.1 hc
      · exact noCrossRight (lEnd i) (rEnd j) (rEnd i) hiE.2.2 hiE.1 hjE.2.1 (by omega)
    have hl' := congrArg Fin.val (pinj hl)
    have hr' := congrArg Fin.val (pinj hr)
    have hiI := hIndex i
    have hjI := hIndex j
    apply Fin.ext
    omega
  have hcover : left ∪ right ∪ cross = (Finset.univ : Finset (Fin 6)) := by
    ext i
    have h1 := pne i.castSucc
    have h2 := pne i.succ
    simp only [left,right,cross,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro _; trivial
    · intro _
      by_cases hu : p i.castSucc < w
      · by_cases hv : p i.succ < w
        · exact Or.inl (Or.inl ⟨hu,hv⟩)
        · exact Or.inr (Or.inl ⟨hu,by omega⟩)
      · by_cases hv : p i.succ < w
        · exact Or.inr (Or.inr ⟨hv,by omega⟩)
        · exact Or.inl (Or.inr ⟨by omega,by omega⟩)
  have hcard : (Finset.univ : Finset (Fin 6)).card ≤ left.card + right.card + cross.card := by
    rw [← hcover]
    have h1 := Finset.card_union_le left right
    have h2 := Finset.card_union_le (left ∪ right) cross
    omega
  have hSix : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
  omega

end FullQueue
