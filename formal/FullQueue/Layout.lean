import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import QueueAudit.RainbowInsertion

namespace FullQueue

variable {V : Type}

/-- An ordinary queue layout. The colour is attached to actual graph edges,
so an edgeless nonempty graph admits a zero-queue layout as it should. -/
structure QueueLayout (G : SimpleGraph V) (q : Nat) where
  pos : V → Nat
  pos_injective : Function.Injective pos
  color : ∀ u v, G.Adj u v → Fin q
  color_symm : ∀ u v (h : G.Adj u v), color u v h = color v u h.symm
  no_nest : ∀ a b c d (had : G.Adj a d) (hbc : G.Adj b c),
    pos a < pos b → pos b < pos c → pos c < pos d →
    color a d had ≠ color b c hbc

def HasQueueLayout (G : SimpleGraph V) (q : Nat) : Prop := Nonempty (QueueLayout G q)

def IsRainbow (G : SimpleGraph V) (pos : V → Nat) (es : List (V × V)) : Prop :=
  (∀ e ∈ es, G.Adj e.1 e.2 ∧ pos e.1 < pos e.2) ∧
  es.Pairwise (fun e f => pos e.1 < pos f.1 ∧ pos f.2 < pos e.2)

theorem QueueLayout.rainbow_length_le {G : SimpleGraph V} {q : Nat}
    (L : QueueLayout G q) (es : List (V × V)) (h : IsRainbow G L.pos es) :
    es.length ≤ q := by
  classical
  cases es with
  | nil => simp
  | cons e es =>
    let d : Fin q := L.color e.1 e.2 (h.1 e (by simp)).1
    let col : V × V → Fin q := fun f =>
      if hf : G.Adj f.1 f.2 then L.color f.1 f.2 hf else d
    have hcol : ∀ f (hf : f ∈ e :: es), col f = L.color f.1 f.2 (h.1 f hf).1 := by
      intro f hf
      simp only [col, dif_pos (h.1 f hf).1]
    have hpair : ((e :: es).map col).Nodup := by
      apply List.pairwise_map.mpr
      apply h.2.imp_of_mem
      intro f g hf hg hfg
      rw [hcol f hf, hcol g hg]
      exact L.no_nest f.1 g.1 g.2 f.2 (h.1 f hf).1 (h.1 g hg).1
        hfg.1 (h.1 g hg).2 hfg.2
    have hh := hpair.length_le_card
    simpa using hh

/-- Rainbow lower bounds immediately rule out too few ordinary queues. -/
theorem no_layout_of_forced_rainbow {G : SimpleGraph V} {q : Nat}
    (hforce : ∀ pos : V → Nat, Function.Injective pos →
      ∃ es, IsRainbow G pos es ∧ q < es.length) : ¬ HasQueueLayout G q := by
  rintro ⟨L⟩
  obtain ⟨es, hr, hlen⟩ := hforce L.pos L.pos_injective
  have hh := L.rainbow_length_le es hr
  omega

def QueueLayout.restrict {G : SimpleGraph V} {W : Type} {H : SimpleGraph W}
    {q : Nat} (L : QueueLayout G q) (f : W ↪ V)
    (hf : ∀ {u v}, H.Adj u v → G.Adj (f u) (f v)) : QueueLayout H q where
  pos := fun v => L.pos (f v)
  pos_injective := L.pos_injective.comp f.injective
  color := fun u v h => L.color (f u) (f v) (hf h)
  color_symm := fun u v h => L.color_symm (f u) (f v) (hf h)
  no_nest := fun a b c d had hbc hab hbcpos hcd =>
    L.no_nest (f a) (f b) (f c) (f d) (hf had) (hf hbc) hab hbcpos hcd

def QueueLayout.raise {G : SimpleGraph V} {q r : Nat}
    (L : QueueLayout G q) (hqr : q ≤ r) : QueueLayout G r where
  pos := L.pos
  pos_injective := L.pos_injective
  color := fun u v h => Fin.castLE hqr (L.color u v h)
  color_symm := fun u v h => congrArg (Fin.castLE hqr) (L.color_symm u v h)
  no_nest := by
    intro a b c d had hbc hab hbcpos hcd heq
    have h := congrArg Fin.val heq
    exact L.no_nest a b c d had hbc hab hbcpos hcd (Fin.ext h)

theorem rainbow_map {G : SimpleGraph V} {W : Type} {H : SimpleGraph W}
    (f : W → V) (pos : V → Nat) (es : List (W × W))
    (hf : ∀ {u v}, H.Adj u v → G.Adj (f u) (f v))
    (h : IsRainbow H (pos ∘ f) es) :
    IsRainbow G pos (es.map (fun e => (f e.1, f e.2))) := by
  constructor
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨hf (h.1 e' he').1, (h.1 e' he').2⟩
  · exact List.pairwise_map.mpr h.2

end FullQueue
