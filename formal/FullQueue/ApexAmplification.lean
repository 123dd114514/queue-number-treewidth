import FullQueue.ReflectedRainbow
import FullQueue.ConeFrame

namespace FullQueue

def apexCopyCount (r : Nat) : Nat := 4*(r+1)+1

/-- A modestly looser copy count replaces the sharp special-gap capacity
bookkeeping: every one of the 2(r+1) oriented cut types has capacity at most two. -/
theorem apex_layout_obstruction {V : Type} [Fintype V] {H : SimpleGraph V}
    (r : Nat) (hr : 0<r) (L : QueueLayout H r) (apex : V)
    (F : Fin (apexCopyCount r) → IndexedRainbow H L.pos r)
    (label : V → Option (Fin (apexCopyCount r))) (hLabelApex : label apex=none)
    (hLabels : ∀ j i, label ((F j).edge i).1=some j ∧ label ((F j).edge i).2=some j)
    (hApex : ∀ v, label v≠none → H.Adj apex v) : False := by
  classical
  let B := (Finset.univ : Finset V).sup L.pos
  have hbound : ∀ v, L.pos v≤B := fun v => Finset.le_sup (Finset.mem_univ v)
  have hRightNe : ∀ j i, L.pos ((F j).edge i).2≠L.pos apex := by
    intro j i he
    have hv := L.pos_injective he
    have hh := (hLabels j i).2
    rw [hv,hLabelApex] at hh
    cases hh
  have horient : ∀ j, ∃ side : Bool, ∀ i, orientedPos L.pos B side apex <
      orientedPos L.pos B side (((F j).orient B hbound side).edge i).2 := by
    intro j
    exact (F j).choose_orientation apex B hbound (hRightNe j)
  choose side hSide using horient
  let adapted := fun j => (F j).orient B hbound (side j)
  have hcuts : ∀ j, ∃ t : Nat, t≤r ∧ ∀ i : Fin r, i.val<t ↔
      orientedPos L.pos B (side j) ((adapted j).edge i).1 < orientedPos L.pos B (side j) apex := by
    intro j
    exact (adapted j).exists_left_cut _
  choose t ht hCut using hcuts
  let colour : Fin (apexCopyCount r) → Bool × Fin (r+1) := fun j =>
    (side j,⟨t j,Nat.lt_succ_of_le (ht j)⟩)
  have hmul : (Finset.univ : Finset (Bool × Fin (r+1))).card*2 <
      (Finset.univ : Finset (Fin (apexCopyCount r))).card := by
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,apexCopyCount]
    omega
  obtain ⟨c,_,hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin (apexCopyCount r))))
    (t := (Finset.univ : Finset (Bool × Fin (r+1)))) (f := colour)
    (fun _ _ => Finset.mem_univ _) hmul
  let I := (Finset.univ : Finset (Fin (apexCopyCount r))).filter (fun j => colour j=c)
  have hI : 3≤I.card := Nat.succ_le_of_lt hc
  let pick : Fin 3 ↪o Fin (apexCopyCount r) := I.orderEmbOfCardLe hI
  have hcolour : ∀ j, colour (pick j)=c := by
    intro j
    exact (Finset.mem_filter.mp (I.orderEmbOfCardLe_mem hI j)).2
  have hSideEq : ∀ j, side (pick j)=c.1 := fun j => congrArg Prod.fst (hcolour j)
  have hTEq : ∀ j, t (pick j)=c.2.val := fun j => congrArg (fun z => z.2.val) (hcolour j)
  let F' : Fin 3 → IndexedRainbow H (orientedPos L.pos B c.1) r :=
    fun j => (F (pick j)).orient B hbound c.1
  have ht' : c.2.val≤r := Nat.le_of_lt_succ c.2.isLt
  have hCut' : ∀ j i, i.val<c.2.val ↔
      orientedPos L.pos B c.1 ((F' j).edge i).1<orientedPos L.pos B c.1 apex := by
    intro j i
    simpa only [adapted,F',IndexedRainbow.orient_edge,hSideEq j,hTEq j] using hCut (pick j) i
  have hRight' : ∀ j i, orientedPos L.pos B c.1 apex <
      orientedPos L.pos B c.1 ((F' j).edge i).2 := by
    intro j i
    simpa only [F',IndexedRainbow.orient_edge,hSideEq j] using hSide (pick j) i
  have hLabels' : ∀ j i, label ((F' j).edge i).1=some (pick j) ∧
      label ((F' j).edge i).2=some (pick j) := by
    intro j i
    dsimp only [F']
    rw [(F (pick j)).orient_edge B hbound c.1 i]
    cases hs : c.1 <;> simp only [hs,Bool.false_eq_true,if_false,if_true]
    · exact hLabels (pick j) i
    · exact (hLabels (pick j) i).symm
  have hPosInj : Function.Injective (orientedPos L.pos B c.1) := by
    cases hs : c.1
    · exact L.pos_injective
    · exact reflectedPos_injective L.pos B hbound L.pos_injective
  have hLeftNe : ∀ j i, orientedPos L.pos B c.1 ((F' j).edge i).1≠orientedPos L.pos B c.1 apex := by
    intro j i he
    have hv := hPosInj he
    have hh := (hLabels' j i).1
    rw [hv,hLabelApex] at hh
    cases hh
  have hApex' : ∀ j i, H.Adj apex ((F' j).edge i).2 := by
    intro j i
    apply hApex
    rw [(hLabels' j i).2]
    simp
  have hBoundary : Function.Injective (fun j =>
      orientedPos L.pos B c.1 ((F' j).edge ⟨c.2.val-1,by omega⟩).2) := by
    intro i j he
    apply pick.injective
    have hv := congrArg label (hPosInj he)
    rw [(hLabels' i _).2,(hLabels' j _).2] at hv
    exact Option.some.inj hv
  obtain ⟨es,hRainbow,hLen⟩ := three_cut_rainbows apex r c.2.val hr ht' F' hCut' hRight' hLeftNe hApex' hBoundary
  have hcap : es.length≤r := by
    cases hs : c.1
    · exact L.rainbow_length_le es (by simpa [orientedPos,hs] using hRainbow)
    · exact (L.reflect B hbound).rainbow_length_le es (by simpa [QueueLayout.reflect,orientedPos,hs] using hRainbow)
  omega

/-- The ordinary-queue amplification, on actual finite copies and an actual
universal apex. This works for every positive r, with no queue-normalization input. -/
theorem cone_copies_no_layout {S : Type} [Fintype S] (G : SimpleGraph S)
    (r : Nat) (hr : 0<r) (hG : ¬ HasQueueLayout G (r-1)) :
    ¬ HasQueueLayout (coneGraph (Copies G (apexCopyCount r))) r := by
  classical
  rintro ⟨L⟩
  let emb (j : Fin (apexCopyCount r)) : S ↪ Option (Fin (apexCopyCount r) × S) := {
    toFun := fun s => some (j,s)
    inj' := fun _ _ h => congrArg Prod.snd (Option.some.inj h) }
  have hEdges (j : Fin (apexCopyCount r)) {u v : S} (huv : G.Adj u v) :
      (coneGraph (Copies G (apexCopyCount r))).Adj (emb j u) (emb j v) := ⟨rfl,huv⟩
  have hex : ∀ j : Fin (apexCopyCount r),
      ∃ es, IsRainbow G (L.pos ∘ emb j) es ∧ es.length=r := by
    intro j
    obtain ⟨es,hRainbow,hLen⟩ := forced_rainbow_of_no_layout G (L.pos ∘ emb j) (r-1) hG
      (L.pos_injective.comp (emb j).injective)
    exact ⟨es,hRainbow,by omega⟩
  choose es hRainbow hLen using hex
  let source := fun j => IndexedRainbow.fromList (es j) (hRainbow j) (hLen j)
  let F (j : Fin (apexCopyCount r)) : IndexedRainbow
      (coneGraph (Copies G (apexCopyCount r))) L.pos r := {
    edge := fun i => (emb j ((source j).edge i).1,emb j ((source j).edge i).2)
    adjacent := fun i => hEdges j ((source j).adjacent i)
    proper := fun i => (source j).proper i
    nested := fun i k h => (source j).nested i k h }
  let label : Option (Fin (apexCopyCount r) × S) → Option (Fin (apexCopyCount r)) := Option.map Prod.fst
  exact apex_layout_obstruction r hr L none F label rfl (fun _ _ => ⟨rfl,rfl⟩) (by
    intro v hv
    cases v
    · exact False.elim (hv rfl)
    · trivial)

end FullQueue
