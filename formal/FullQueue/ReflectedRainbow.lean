import FullQueue.IndexedRainbow

namespace FullQueue

def reflectedPos {V : Type} (pos : V → Nat) (B : Nat) (v : V) : Nat := B-pos v

theorem reflectedPos_injective {V : Type} (pos : V → Nat) (B : Nat)
    (hbound : ∀ v, pos v≤B) (hinj : Function.Injective pos) :
    Function.Injective (reflectedPos pos B) := by
  intro u v he
  apply hinj
  have hu := hbound u
  have hv := hbound v
  change B-pos u=B-pos v at he
  omega

def QueueLayout.reflect {V : Type} {G : SimpleGraph V} {q : Nat}
    (L : QueueLayout G q) (B : Nat) (hbound : ∀ v, L.pos v≤B) : QueueLayout G q where
  pos := reflectedPos L.pos B
  pos_injective := reflectedPos_injective L.pos B hbound L.pos_injective
  color := L.color
  color_symm := L.color_symm
  no_nest := by
    intro a b c d had hbc hab hbc' hcd
    have ha := hbound a
    have hb := hbound b
    have hc := hbound c
    have hd := hbound d
    change B-L.pos a<B-L.pos b at hab
    change B-L.pos b<B-L.pos c at hbc'
    change B-L.pos c<B-L.pos d at hcd
    have hh := L.no_nest d c b a had.symm hbc.symm (by omega) (by omega) (by omega)
    rw [L.color_symm d a had.symm,L.color_symm c b hbc.symm] at hh
    exact hh

def IndexedRainbow.reflect {V : Type} {G : SimpleGraph V} {pos : V → Nat} {r : Nat}
    (F : IndexedRainbow G pos r) (B : Nat) (hbound : ∀ v, pos v≤B) :
    IndexedRainbow G (reflectedPos pos B) r where
  edge i := ((F.edge i).2,(F.edge i).1)
  adjacent i := (F.adjacent i).symm
  proper i := by
    have hp := F.proper i
    have h₁ := hbound (F.edge i).1
    have h₂ := hbound (F.edge i).2
    dsimp [reflectedPos]
    omega
  nested i j hij := by
    have hh := F.nested i j hij
    have h₁ := hbound (F.edge i).1
    have h₂ := hbound (F.edge i).2
    have h₃ := hbound (F.edge j).1
    have h₄ := hbound (F.edge j).2
    dsimp [reflectedPos]
    constructor <;> omega

/-- An apex is either left of every right endpoint, or right of every left
endpoint. The second case can then be reflected into the first. -/
theorem IndexedRainbow.apex_sides {V : Type} {G : SimpleGraph V} {pos : V → Nat} {r : Nat}
    (F : IndexedRainbow G pos r) (a : Nat) (hne : ∀ i, pos (F.edge i).2≠a) :
    (∀ i, a<pos (F.edge i).2) ∨ (∀ i, pos (F.edge i).1<a) := by
  classical
  by_cases hall : ∀ i, a<pos (F.edge i).2
  · exact Or.inl hall
  · right
    obtain ⟨i,hi⟩ := not_forall.mp hall
    have hr : pos (F.edge i).2<a := by have hn := hne i; omega
    intro j
    by_cases he : j=i
    · subst j
      exact lt_trans (F.proper i) hr
    by_cases hji : j < i
    · have hh := F.nested j i hji
      have hp := F.proper i
      omega
    · have hij : i < j := by have hne := Fin.val_ne_of_ne he; omega
      have hh := F.nested i j hij
      have hp := F.proper j
      omega

def orientedPos {V : Type} (pos : V → Nat) (B : Nat) (side : Bool) : V → Nat :=
  if side then reflectedPos pos B else pos

def IndexedRainbow.orient {V : Type} {G : SimpleGraph V} {pos : V → Nat} {r : Nat}
    (F : IndexedRainbow G pos r) (B : Nat) (hbound : ∀ v, pos v≤B) (side : Bool) :
    IndexedRainbow G (orientedPos pos B side) r := by
  cases side
  · exact F
  · exact F.reflect B hbound

theorem IndexedRainbow.orient_edge {V : Type} {G : SimpleGraph V} {pos : V → Nat} {r : Nat}
    (F : IndexedRainbow G pos r) (B : Nat) (hbound : ∀ v, pos v≤B) (side : Bool) (i : Fin r) :
    (F.orient B hbound side).edge i = if side then ((F.edge i).2,(F.edge i).1) else F.edge i := by
  cases side <;> rfl

theorem IndexedRainbow.choose_orientation {V : Type} {G : SimpleGraph V} {pos : V → Nat} {r : Nat}
    (F : IndexedRainbow G pos r) (apex : V) (B : Nat) (hbound : ∀ v, pos v≤B)
    (hne : ∀ i, pos (F.edge i).2≠pos apex) :
    ∃ side : Bool, ∀ i, orientedPos pos B side apex <
      orientedPos pos B side ((F.orient B hbound side).edge i).2 := by
  rcases F.apex_sides (pos apex) hne with h | h
  · exact ⟨false,h⟩
  · refine ⟨true,?_⟩
    intro i
    have hh := h i
    have h₁ := hbound apex
    have h₂ := hbound (F.edge i).1
    change B-pos apex<B-pos (F.edge i).1
    omega

end FullQueue
