import FullQueue.TwoProjectRainbow
import FullQueue.OrderedFamilies

namespace FullQueue

open scoped Classical

structure IndexedRainbow {V : Type} (G : SimpleGraph V) (pos : V → Nat) (r : Nat) where
  edge : Fin r → V × V
  adjacent : ∀ i, G.Adj (edge i).1 (edge i).2
  proper : ∀ i, pos (edge i).1 < pos (edge i).2
  nested : ∀ i j, i<j → pos (edge i).1 < pos (edge j).1 ∧ pos (edge j).2 < pos (edge i).2

namespace IndexedRainbow

variable {V : Type} {G : SimpleGraph V} {pos : V → Nat} {r : Nat}

def fromList (es : List (V × V)) (hr : IsRainbow G pos es) (hlen : es.length=r) :
    IndexedRainbow G pos r where
  edge i := es.get ⟨i.val,by have hi := i.isLt; omega⟩
  adjacent i := (hr.1 _ (List.get_mem _ _)).1
  proper i := (hr.1 _ (List.get_mem _ _)).2
  nested i j hij := (List.pairwise_iff_get.mp hr.2) _ _ hij

def toList (F : IndexedRainbow G pos r) : List (V × V) := (List.finRange r).map F.edge

theorem toList_rainbow (F : IndexedRainbow G pos r) : IsRainbow G pos F.toList := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact ⟨F.adjacent i,F.proper i⟩
  · exact List.pairwise_map.mpr ((List.pairwise_lt_finRange r).imp (fun h => F.nested _ _ h))

@[simp] theorem toList_length (F : IndexedRainbow G pos r) : F.toList.length=r := by simp [toList]

def outerPart (F : IndexedRainbow G pos r) (t : Nat) (ht : t≤r) : IndexedRainbow G pos t where
  edge i := F.edge (Fin.castLE ht i)
  adjacent i := F.adjacent _
  proper i := F.proper _
  nested i j hij := F.nested _ _ hij

def innerPart (F : IndexedRainbow G pos r) (t : Nat) (ht : t≤r) : IndexedRainbow G pos (r-t) where
  edge i := F.edge ⟨t+i.val,by have hi := i.isLt; omega⟩
  adjacent i := F.adjacent _
  proper i := F.proper _
  nested i j hij := F.nested _ _ (by change t+i.val<t+j.val; omega)

def initialIndices (r t : Nat) (ht : t≤r) : Finset (Fin r) :=
  Finset.univ.map ⟨Fin.castLE ht,Fin.castLE_injective ht⟩

@[simp] theorem mem_initialIndices (r t : Nat) (ht : t≤r) (i : Fin r) :
    i ∈ initialIndices r t ht ↔ i.val<t := by
  simp only [initialIndices,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    have he := congrArg Fin.val hj
    have hb := j.isLt
    change j.val=i.val at he
    omega
  · intro hi
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩

@[simp] theorem card_initialIndices (r t : Nat) (ht : t≤r) : (initialIndices r t ht).card=t := by
  simp [initialIndices]

/-- The left endpoints of a strict rainbow have a single cut at any fixed
position. This is proved by initial-segment cardinalities. -/
theorem exists_left_cut (F : IndexedRainbow G pos r) (a : Nat) :
    ∃ t : Nat, t≤r ∧ ∀ i : Fin r, i.val<t ↔ pos (F.edge i).1<a := by
  classical
  let A := (Finset.univ : Finset (Fin r)).filter (fun i => pos (F.edge i).1<a)
  have hcard : A.card≤r := by exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  refine ⟨A.card,hcard,?_⟩
  intro i
  constructor
  · intro hi
    by_contra hn
    have hsub : A ⊆ initialIndices r i.val i.isLt.le := by
      intro j hj
      apply (mem_initialIndices _ _ _ _).mpr
      have hja : pos (F.edge j).1<a := (Finset.mem_filter.mp hj).2
      by_contra hnot
      by_cases he : j=i
      · subst j; exact hn hja
      · have hij : i<j := by have hne := Fin.val_ne_of_ne he; omega
        have hh := (F.nested i j hij).1
        omega
    have hc := Finset.card_le_card hsub
    simp only [card_initialIndices] at hc
    omega
  · intro ha
    have hsub : initialIndices r (i.val+1) i.isLt ⊆ A := by
      intro j hj
      have hj' := (mem_initialIndices _ _ _ _).mp hj
      have hja : pos (F.edge j).1<a := by
        by_cases he : j=i
        · simpa only [he] using ha
        · have hji : j < i := by have hne := Fin.val_ne_of_ne he; omega
          have hh := (F.nested j i hji).1
          omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hja⟩
    have hc := Finset.card_le_card hsub
    simp only [card_initialIndices] at hc
    omega

end IndexedRainbow

theorem rainbow_bridge {V : Type} {G : SimpleGraph V} {pos : V → Nat}
    (outerEdges innerEdges : List (V × V)) (bridge : V × V)
    (ho : IsRainbow G pos outerEdges) (hi : IsRainbow G pos innerEdges)
    (hb : G.Adj bridge.1 bridge.2 ∧ pos bridge.1<pos bridge.2)
    (hout : ∀ e ∈ outerEdges, pos e.1<pos bridge.1 ∧ pos bridge.2<pos e.2)
    (hin : ∀ e ∈ innerEdges, pos bridge.1<pos e.1 ∧ pos e.2<pos bridge.2) :
    IsRainbow G pos (outerEdges ++ bridge :: innerEdges) := by
  constructor
  · intro e he
    simp only [List.mem_append,List.mem_cons] at he
    rcases he with he | he | he
    · exact ho.1 e he
    · exact he.symm ▸ hb
    · exact hi.1 e he
  · apply List.pairwise_append.mpr
    refine ⟨ho.2,List.pairwise_cons.mpr ⟨hin,hi.2⟩,?_⟩
    intro e he f hf
    rcases List.mem_cons.mp hf with hf | hf
    · exact hf.symm ▸ hout e he
    · have h₁ := hout e he
      have h₂ := hin f hf
      constructor <;> omega

/-- Three disjoint copies with the same apex cut force one extra rainbow edge.
A single boundary comparison also covers the two extreme cuts t=0 and t=r. -/
theorem three_cut_rainbows {V : Type} {G : SimpleGraph V} {pos : V → Nat}
    (apex : V) (r t : Nat) (hr : 0<r) (ht : t≤r)
    (F : Fin 3 → IndexedRainbow G pos r)
    (hCut : ∀ j i, i.val<t ↔ pos ((F j).edge i).1<pos apex)
    (hRight : ∀ j i, pos apex<pos ((F j).edge i).2)
    (hLeftNe : ∀ j i, pos ((F j).edge i).1≠pos apex)
    (hApex : ∀ j i, G.Adj apex ((F j).edge i).2)
    (hBoundary : Function.Injective (fun j => pos ((F j).edge ⟨t-1,by omega⟩).2)) :
    ∃ es, IsRainbow G pos es ∧ es.length=r+1 := by
  let idx : Fin r := ⟨t-1,by omega⟩
  let boundary := fun j => pos ((F j).edge idx).2
  obtain ⟨σ,hσ⟩ := sorted_family (fun j : Fin 3 => j) boundary hBoundary
  let outerEdges := ((F (σ 2)).outerPart t ht).toList
  let innerEdges := ((F (σ 0)).innerPart t ht).toList
  let bridge : V × V := (apex,((F (σ 1)).edge idx).2)
  have h₀₁ : boundary (σ 0)<boundary (σ 1) := hσ (by decide : (0 : Fin 3)<1)
  have h₁₂ : boundary (σ 1)<boundary (σ 2) := hσ (by decide : (1 : Fin 3)<2)
  have hout : ∀ e ∈ outerEdges, pos e.1<pos bridge.1 ∧ pos bridge.2<pos e.2 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    have hi := i.isLt
    let j : Fin r := Fin.castLE ht i
    have hj : j.val<t := hi
    have hleft := (hCut (σ 2) j).mp hj
    have hbound : boundary (σ 2) ≤ pos ((F (σ 2)).edge j).2 := by
      by_cases he : j=idx
      · exact le_of_eq (congrArg (fun z => pos ((F (σ 2)).edge z).2) he.symm)
      · have hjidx : j < idx := by
          change i.val < t-1
          have hne : i.val≠t-1 := fun hh => he (Fin.ext hh)
          omega
        exact (F (σ 2)).nested j idx hjidx |>.2.le
    exact ⟨hleft,lt_of_lt_of_le h₁₂ hbound⟩
  have hin : ∀ e ∈ innerEdges, pos bridge.1<pos e.1 ∧ pos e.2<pos bridge.2 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    let j : Fin r := ⟨t+i.val,by have hi := i.isLt; omega⟩
    have hj : ¬ j.val<t := by dsimp [j]; omega
    have hnot : ¬ pos ((F (σ 0)).edge j).1<pos apex := fun h => hj ((hCut (σ 0) j).mpr h)
    have hleft : pos apex<pos ((F (σ 0)).edge j).1 := by have hn := hLeftNe (σ 0) j; omega
    have hbound : pos ((F (σ 0)).edge j).2 ≤ boundary (σ 0) := by
      by_cases he : j=idx
      · exact le_of_eq (congrArg (fun z => pos ((F (σ 0)).edge z).2) he)
      · have hidxj : idx < j := by
          change t-1 < t+i.val
          have hne : t+i.val≠t-1 := fun hh => he (Fin.ext hh)
          omega
        exact (F (σ 0)).nested idx j hidxj |>.2.le
    exact ⟨hleft,lt_of_le_of_lt hbound h₀₁⟩
  refine ⟨outerEdges ++ bridge :: innerEdges,
    rainbow_bridge _ _ _ ((F (σ 2)).outerPart t ht).toList_rainbow
      ((F (σ 0)).innerPart t ht).toList_rainbow ⟨hApex _ _,hRight _ _⟩ hout hin,?_⟩
  have ho : outerEdges.length=t := IndexedRainbow.toList_length _
  have hi : innerEdges.length=r-t := IndexedRainbow.toList_length _
  simp only [List.length_append,List.length_cons]
  omega

end FullQueue
