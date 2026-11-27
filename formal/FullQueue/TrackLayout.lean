import FullQueue.Layout
import QueueAudit.TrackCore

namespace FullQueue

variable {V : Type}

structure TrackLayout (G : SimpleGraph V) where
  track : V → Nat
  pos : V → Nat
  independent : ∀ {u v}, G.Adj u v → track u ≠ track v
  pos_injective : ∀ {u v}, track u = track v → pos u = pos v → u = v
  no_cross : ∀ {u v x y}, G.Adj u v → G.Adj x y →
    track u = track x → track v = track y → pos u < pos x → pos y < pos v → False

def TrackLayout.toAudit {G : SimpleGraph V} (T : TrackLayout G) : QueueAudit.TrackLayout V where
  Adj := G.Adj
  symm := fun h => h.symm
  track := T.track
  pos := T.pos
  independent := T.independent
  pos_injective := T.pos_injective
  no_cross := T.no_cross

def TrackLayout.restrict {G : SimpleGraph V} {W : Type} {H : SimpleGraph W}
    (T : TrackLayout G) (f : W ↪ V) (hf : ∀ {u v}, H.Adj u v → G.Adj (f u) (f v)) :
    TrackLayout H where
  track := fun u => T.track (f u)
  pos := fun u => T.pos (f u)
  independent := fun h => T.independent (hf h)
  pos_injective := fun ht hp => f.injective (T.pos_injective ht hp)
  no_cross := fun h1 h2 ht1 ht2 hp1 hp2 => T.no_cross (hf h1) (hf h2) ht1 ht2 hp1 hp2

def NeedsTracks (G : SimpleGraph V) (t : Nat) : Prop :=
  ∀ T : TrackLayout G, ∀ labels : Finset Nat,
    (∀ v, T.track v ∈ labels) → t ≤ labels.card

theorem NeedsTracks.witness {G : SimpleGraph V} [Fintype V] {t : Nat}
    (h : NeedsTracks G t) (T : TrackLayout G) :
    ∃ vs : List V, vs.length = t ∧ (vs.map T.track).Nodup := by
  classical
  let labels := (Finset.univ : Finset V).image T.track
  have ht : t ≤ labels.card := h T labels (fun v => Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  let order : Fin t ↪o Nat := labels.orderEmbOfCardLe ht
  have hex : ∀ i, ∃ v : V, T.track v = order i := by
    intro i
    have hmem := labels.orderEmbOfCardLe_mem ht i
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hmem
    exact ⟨v,hv⟩
  let pick : Fin t → V := fun i => Classical.choose (hex i)
  have hpick : ∀ i, T.track (pick i) = order i := fun i => Classical.choose_spec (hex i)
  refine ⟨(List.finRange t).map pick,by simp,?_⟩
  have heq : (((List.finRange t).map pick).map T.track) = (List.finRange t).map order := by
    simp only [List.map_map]
    congr 1
    funext i
    exact hpick i
  rw [heq]
  exact (List.nodup_finRange t).map order.injective

end FullQueue
