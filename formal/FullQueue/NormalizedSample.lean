import FullQueue.HomogeneousExtraction
import FullQueue.SampleDirections

namespace FullQueue

variable {P C : Type} {n q : Nat}

/-- A normalized sample is tied to six actual copies in an actual queue layout.
Its public-vertex comparisons are inherited from that layout, not postulated. -/
structure NormalizedSample (H : SimpleGraph (P ⊕ C))
    (L : QueueLayout (ParallelGraph H n) q) where
  copies : Fin 6 ↪ Fin n
  sample : IncreasingSample P
  pos_eq : ∀ i u, sample.pos i u = L.pos (Sum.inl (copies i,u))
  with_roots : ∀ i x y,
    mixedPosition (sample.pos i) (fun c => L.pos (Sum.inr c)) x <
      mixedPosition (sample.pos i) (fun c => L.pos (Sum.inr c)) y ↔
    mixedPosition (sample.pos 0) (fun c => L.pos (Sum.inr c)) x <
      mixedPosition (sample.pos 0) (fun c => L.pos (Sum.inr c)) y

theorem extract_normalized_sample [Fintype P] [Fintype C] [Nonempty P]
    (H : SimpleGraph (P ⊕ C)) (hconn : (H.comap Sum.inl).Preconnected)
    (L : QueueLayout (ParallelGraph H n) q) (hq : q ≤ 4)
    (hn : homogeneousBound P C ≤ n) : Nonempty (NormalizedSample H L) := by
  classical
  obtain ⟨e,heInternal,heCross⟩ := extract_homogeneous_six
    (fun i u => L.pos (Sum.inl (i,u))) (fun c => L.pos (Sum.inr c)) hn
  let S : HomogeneousSample P := {
    pos := fun i u => L.pos (Sum.inl (e i,u))
    injective := by
      intro i j u v h
      have hh := Sum.inl.inj (L.pos_injective h)
      exact ⟨e.injective (congrArg Prod.fst hh), congrArg (fun z : Fin n × P => z.2) hh⟩
    internal := fun i u v => heInternal i (Sum.inl u) (Sum.inl v)
    cross := heCross }
  let Lprivate : QueueLayout (Copies (H.comap Sum.inl) 6) 4 :=
    (L.raise hq).restrict (privateCopiesEmbedding (C := C) e.toEmbedding)
      (privateCopiesEmbedding_adj e.toEmbedding)
  have hpos : ∀ i u, S.pos i u = Lprivate.pos (i,u) := fun _ _ => rfl
  rcases S.all_one_direction (H.comap Sum.inl) hconn Lprivate hpos with hs | hs
  · exact ⟨{
      copies := e.toEmbedding
      sample := S.toIncreasing hs
      pos_eq := fun _ _ => rfl
      with_roots := heInternal }⟩
  · refine ⟨{
      copies := (⟨Fin.rev, Fin.rev_injective⟩ : Fin 6 ↪ Fin 6).trans e.toEmbedding
      sample := S.reverse.toIncreasing hs
      pos_eq := fun _ _ => rfl
      with_roots := ?_ }⟩
    intro i x y
    exact (heInternal i.rev x y).trans (heInternal (0 : Fin 6).rev x y).symm

namespace NormalizedSample

variable {H : SimpleGraph (P ⊕ C)} {L : QueueLayout (ParallelGraph H n) q}
variable (D : NormalizedSample H L)

def rootPos (_D : NormalizedSample H L) (c : C) : Nat := L.pos (Sum.inr c)

theorem root_ne_private (c : C) (i : Fin 6) (u : P) : D.rootPos c ≠ D.sample.pos i u := by
  intro h
  rw [D.pos_eq] at h
  exact Sum.noConfusion (L.pos_injective h)

theorem root_lt_private_iff (c : C) (i : Fin 6) (u : P) :
    D.rootPos c < D.sample.pos i u ↔ D.rootPos c < D.sample.pos 0 u :=
  D.with_roots i (Sum.inr c) (Sum.inl u)

theorem private_lt_root_iff (c : C) (i : Fin 6) (u : P) :
    D.sample.pos i u < D.rootPos c ↔ D.sample.pos 0 u < D.rootPos c :=
  D.with_roots i (Sum.inl u) (Sum.inr c)

theorem related_same_root_side {u v : P} (hrel : D.sample.Related u v) (c : C) :
    D.sample.pos 0 u < D.rootPos c ↔ D.sample.pos 0 v < D.rootPos c := by
  have h0u := D.root_ne_private c 0 u
  have h0v := D.root_ne_private c 0 v
  have hu := D.private_lt_root_iff c 1 u
  have hv := D.private_lt_root_iff c 1 v
  dsimp [IncreasingSample.Related] at hrel
  constructor <;> intro h <;> by_contra hn <;> omega

theorem root_ne_blockKey (c : C) (u : P) : D.rootPos c ≠ D.sample.blockKey u := by
  obtain ⟨v,_,hv⟩ := D.sample.blockKey_spec u
  intro h
  exact D.root_ne_private c 0 v (h.trans hv.symm)

theorem blockKey_lt_root_iff (c : C) (i : Fin 6) (u : P) :
    D.sample.blockKey u < D.rootPos c ↔ D.sample.pos i u < D.rootPos c := by
  obtain ⟨v,hrel,hv⟩ := D.sample.blockKey_spec u
  rw [← hv]
  exact (D.related_same_root_side hrel c).symm.trans (D.private_lt_root_iff c i u).symm

theorem root_lt_blockKey_iff (c : C) (i : Fin 6) (u : P) :
    D.rootPos c < D.sample.blockKey u ↔ D.rootPos c < D.sample.pos i u := by
  have hne1 := D.root_ne_blockKey c u
  have hne2 := D.root_ne_private c i u
  have hlt := D.blockKey_lt_root_iff c i u
  omega

noncomputable def project : P ⊕ C → Nat := Sum.elim D.sample.blockKey D.rootPos
def rolePos : P ⊕ C → Nat := mixedPosition (D.sample.pos 0) D.rootPos

theorem rolePos_injective : Function.Injective D.rolePos := by
  intro x y h
  have hx : D.rolePos x = L.pos (copyEmbedding n (D.copies 0) x) := by
    cases x <;> simp [rolePos, mixedPosition, rootPos, copyEmbedding, D.pos_eq]
  have hy : D.rolePos y = L.pos (copyEmbedding n (D.copies 0) y) := by
    cases y <;> simp [rolePos, mixedPosition, rootPos, copyEmbedding, D.pos_eq]
  exact (copyEmbedding n (D.copies 0)).injective (L.pos_injective (hx.symm.trans (h.trans hy)))

theorem public_project_unique (c : C) (x : P ⊕ C)
    (h : D.project x = D.project (Sum.inr c)) : x = Sum.inr c := by
  cases x with
  | inl u => exact False.elim (D.root_ne_blockKey c u h.symm)
  | inr d =>
    have heq : L.pos (Sum.inr d) = L.pos (Sum.inr c) := h
    exact congrArg Sum.inr (Sum.inr.inj (L.pos_injective heq))

end NormalizedSample
end FullQueue
