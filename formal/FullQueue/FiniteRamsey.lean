import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace FullQueue

/-- A symbolic finite Ramsey bound, not an evaluated graph/order search. -/
def branchBound (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => d * branchBound d n + 1

theorem list_pairwise_mem_of_symmetric {α : Type} {R : α → α → Prop}
    (xs : List α) (hp : xs.Pairwise R) (hs : Symmetric R) :
    ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → R a b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hp
    intro a ha b hb hne
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact False.elim (hne rfl)
      · exact hh.1 b hb
    · rcases hb with rfl | hb
      · exact hs (hh.1 a ha)
      · exact ih hh.2 a ha b hb hne

/-- Extract a sequence in which the colour of each edge depends only on its
earlier endpoint in the sequence. This is the standard constructive Ramsey argument. -/
theorem end_homogeneous_sequence {α β : Type} [Fintype β] [Nonempty β]
    (color : α → α → β) (n : Nat) (S : Finset α)
    (hcard : branchBound (Fintype.card β) n ≤ S.card) :
    ∃ xs : List α, xs.length = n ∧ xs.Nodup ∧
      (∀ x ∈ xs, x ∈ S) ∧ ∃ f : α → β,
        xs.Pairwise (fun x y => color x y = f x) := by
  classical
  induction n generalizing S with
  | zero =>
    exact ⟨[], rfl, by simp, by simp, fun _ => Classical.choice inferInstance, by simp⟩
  | succ n ih =>
    have hS : S.Nonempty := by
      apply Finset.card_pos.mp
      simp only [branchBound] at hcard
      omega
    obtain ⟨a, ha⟩ := hS
    let T := S.erase a
    have hT : Fintype.card β * branchBound (Fintype.card β) n ≤ T.card := by
      have he := Finset.card_erase_of_mem ha
      simp only [branchBound] at hcard
      dsimp [T]
      omega
    obtain ⟨b, _, hbfiber⟩ :=
      Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
        (s := T) (t := Finset.univ) (f := color a)
        (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hT
    obtain ⟨xs, hxlen, hxnd, hxmem, f, hxf⟩ := ih _ hbfiber
    have hxT : ∀ x ∈ xs, x ∈ S ∧ x ≠ a ∧ color a x = b := by
      intro x hx
      have h := Finset.mem_filter.mp (hxmem x hx)
      have he := Finset.mem_erase.mp h.1
      exact ⟨he.2, he.1, h.2⟩
    refine ⟨a :: xs, by simp [hxlen], ?_, ?_,
      Function.update f a b, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun h => (hxT a h).2.1 rfl, hxnd⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact (hxT x hx).1
    · apply List.pairwise_cons.mpr
      constructor
      · intro x hx
        simpa using (hxT x hx).2.2
      · apply hxf.imp_of_mem
        intro x y hx hy hxy
        simpa [Function.update_of_ne (hxT x hx).2.1] using hxy

/-- Finite multicolour Ramsey for pairs, with the complete proof rather than an axiom. -/
theorem finite_pair_ramsey {α β : Type} [Fintype β] [Nonempty β]
    (color : α → α → β) (hsymm : ∀ a b, color a b = color b a)
    (m : Nat) (S : Finset α)
    (hcard : branchBound (Fintype.card β) (Fintype.card β * (m - 1) + 1) ≤ S.card) :
    ∃ b : β, ∃ U : Finset α, U ⊆ S ∧ m ≤ U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → color x y = b := by
  classical
  obtain ⟨xs, hxlen, hxnd, hxmem, f, hpair⟩ := end_homogeneous_sequence color _ S hcard
  have hlength : Fintype.card β * (m - 1) < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup hxnd, hxlen]
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := xs.toFinset) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _) hlength
  refine ⟨b, xs.toFinset.filter (fun x => f x = b), ?_, by omega, ?_⟩
  · intro x hx
    exact hxmem x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  · intro x hx y hy hne
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hp : xs.Pairwise (fun u v => f u = b → f v = b → color u v = b) := by
      apply hpair.imp
      intro u v huv hu _
      exact huv.trans hu
    have hs : Symmetric (fun u v => f u = b → f v = b → color u v = b) := by
      intro u v huv hv hu
      rw [hsymm]
      exact huv hu hv
    exact list_pairwise_mem_of_symmetric xs hp hs x (List.mem_toFinset.mp hx'.1)
      y (List.mem_toFinset.mp hy'.1) hne hx'.2 hy'.2

end FullQueue
