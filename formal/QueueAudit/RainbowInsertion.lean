import Std

namespace QueueAudit

structure Arc where
  left : Nat
  right : Nat
  deriving DecidableEq

def StrictNest (outer inner : Arc) : Prop :=
  outer.left < inner.left ∧ inner.right < outer.right

def IsRainbow (es : List Arc) : Prop :=
  (∀ e ∈ es, e.left < e.right) ∧ es.Pairwise StrictNest

theorem strict_nest_trans {a b c : Arc} (hab : StrictNest a b)
    (hbc : StrictNest b c) : StrictNest a c := by
  simp only [StrictNest] at *
  omega

/-- The four endpoints of two nested proper arcs are genuinely distinct. -/
theorem nested_four_distinct (e f : Arc) (hf : f.left < f.right)
    (h : StrictNest e f) :
    e.left ≠ f.left ∧ e.left ≠ f.right ∧ e.left ≠ e.right ∧
    f.left ≠ f.right ∧ f.left ≠ e.right ∧ f.right ≠ e.right := by
  simp only [StrictNest] at h
  omega

def endpoints (es : List Arc) : List Nat := es.flatMap (fun e => [e.left, e.right])

/-- An entire rainbow, of arbitrary length, has no repeated actual endpoint. -/
theorem rainbow_endpoints_nodup (es : List Arc) (h : IsRainbow es) :
    (endpoints es).Nodup := by
  induction es with
  | nil => simp [endpoints]
  | cons e es ih =>
    have he := h.1 e (by simp)
    have htail : IsRainbow es := by
      refine ⟨?_, (List.pairwise_cons.mp h.2).2⟩
      intro f hf
      exact h.1 f (by simp [hf])
    have hnest := (List.pairwise_cons.mp h.2).1
    have hleft : e.left ∉ endpoints es := by
      intro hm
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hm
      have hproper := htail.1 f hf
      have hnf := hnest f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [StrictNest] at hnf
      rcases hx with hx | hx <;> omega
    have hright : e.right ∉ endpoints es := by
      intro hm
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hm
      have hproper := htail.1 f hf
      have hnf := hnest f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [StrictNest] at hnf
      rcases hx with hx | hx <;> omega
    have hne : e.left ≠ e.right := by omega
    change (e.left :: e.right :: endpoints es).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨by simp [hne, hleft], hright, ih htail⟩

/-- The bridge insertion used in T11. Disjointness follows from strict nesting;
it is not obtained by permitting shared endpoints. -/
theorem rainbow_bridge (outer inner : List Arc) (bridge : Arc)
    (ho : IsRainbow outer) (hi : IsRainbow inner)
    (hb : bridge.left < bridge.right)
    (houter : ∀ e ∈ outer, StrictNest e bridge)
    (hinner : ∀ e ∈ inner, StrictNest bridge e) :
    IsRainbow (outer ++ bridge :: inner) := by
  constructor
  · intro e he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | he | he
    · exact ho.1 e he
    · simpa [he] using hb
    · exact hi.1 e he
  · apply List.pairwise_append.mpr
    refine ⟨ho.2, List.pairwise_cons.mpr ⟨hinner, hi.2⟩, ?_⟩
    intro e he f hf
    simp only [List.mem_cons] at hf
    rcases hf with hf | hf
    · subst f; exact houter e he
    · exact strict_nest_trans (houter e he) (hinner f hf)

/-- T11's three-copy, right-of-apex insertion inequalities, before the global
classification/counting argument. Graph edge-existence is not encoded here. -/
theorem cone_bridge_right (outer inner : List Arc) (w z : Nat)
    (ho : IsRainbow outer) (hi : IsRainbow inner) (hwz : w < z)
    (houter : ∀ e ∈ outer, e.left < w ∧ z < e.right)
    (hinner : ∀ e ∈ inner, w < e.left ∧ e.right < z) :
    IsRainbow (outer ++ ⟨w,z⟩ :: inner) := by
  apply rainbow_bridge outer inner ⟨w,z⟩ ho hi hwz
  · exact houter
  · exact hinner

theorem bridge_length (outer inner : List Arc) (bridge : Arc) (r t : Nat)
    (hot : outer.length = t) (hir : inner.length = r - t) (htr : t ≤ r) :
    (outer ++ bridge :: inner).length = r + 1 := by
  simp only [List.length_append, List.length_cons]
  omega

end QueueAudit
