import FullQueue.PrivateHeight
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem right_neighbors_card_le (A : Nat) (B : Finset Nat) (hq : q ≤ 4)
    (hA : D.NoPublicProject A) (hB : ∀ j ∈ B, D.NoPublicProject j)
    (horder : ∀ j ∈ B, A < j) (hw : ∀ j ∈ B, 0 < D.width ⟨A,j⟩) : B.card ≤ q := by
  let f : Nat → QueueAudit.Cell := fun j => ⟨A,j⟩
  let cs := (B.sort (· ≥ ·)).map f
  have hnd : cs.Nodup := (B.sort_nodup (· ≥ ·)).map
    (by intro a b h; exact congrArg QueueAudit.Cell.right h)
  have hi : cs.Pairwise QueueAudit.Inside := by
    apply List.pairwise_map.mpr
    exact (B.sort_sorted (· ≥ ·)).imp (fun h => ⟨Nat.le_refl _,h⟩)
  have hp : ∀ c ∈ cs, D.PrivateCell c := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hjB : j ∈ B := by simpa using hj
    exact ⟨hA,hB j hjB⟩
  have hpos : ∀ c ∈ cs, 0 < D.width c := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact hw j (by simpa using hj)
  have hh := D.private_chain_weight_le cs hq hi hnd hp
  have hl := D.positive_length_le_weight cs hpos
  have hlen : cs.length = B.card := by simp [cs]
  omega

theorem left_neighbors_card_le (A : Nat) (B : Finset Nat) (hq : q ≤ 4)
    (hA : D.NoPublicProject A) (hB : ∀ j ∈ B, D.NoPublicProject j)
    (horder : ∀ j ∈ B, j < A) (hw : ∀ j ∈ B, 0 < D.width ⟨j,A⟩) : B.card ≤ q := by
  let f : Nat → QueueAudit.Cell := fun j => ⟨j,A⟩
  let cs := (B.sort (· ≤ ·)).map f
  have hnd : cs.Nodup := (B.sort_nodup (· ≤ ·)).map
    (by intro a b h; exact congrArg QueueAudit.Cell.left h)
  have hi : cs.Pairwise QueueAudit.Inside := by
    apply List.pairwise_map.mpr
    exact (B.sort_sorted (· ≤ ·)).imp (fun h => ⟨h,Nat.le_refl _⟩)
  have hp : ∀ c ∈ cs, D.PrivateCell c := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hjB : j ∈ B := by simpa using hj
    exact ⟨hB j hjB,hA⟩
  have hpos : ∀ c ∈ cs, 0 < D.width c := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact hw j (by simpa using hj)
  have hh := D.private_chain_weight_le cs hq hi hnd hp
  have hl := D.positive_length_le_weight cs hpos
  have hlen : cs.length = B.card := by simp [cs]
  omega

theorem neighbor_projects_card_le (A : Nat) (B : Finset Nat) (hq : q ≤ 4)
    (hA : D.NoPublicProject A) (hB : ∀ j ∈ B, D.NoPublicProject j)
    (hne : ∀ j ∈ B, j ≠ A)
    (hw : ∀ j ∈ B, 0 < D.width ⟨min A j,max A j⟩) : B.card ≤ 2*q := by
  let left := B.filter (fun j => j < A)
  let right := B.filter (fun j => A < j)
  have hl : left.card ≤ q := by
    apply D.left_neighbors_card_le A left hq hA
    · intro j hj; exact hB j (Finset.mem_filter.mp hj).1
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      simpa [Nat.min_eq_right hj'.2.le,Nat.max_eq_left hj'.2.le] using hw j hj'.1
  have hr : right.card ≤ q := by
    apply D.right_neighbors_card_le A right hq hA
    · intro j hj; exact hB j (Finset.mem_filter.mp hj).1
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      simpa [Nat.min_eq_left hj'.2.le,Nat.max_eq_right hj'.2.le] using hw j hj'.1
  have hu : left ∪ right = B := by
    ext j
    simp only [left,right,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hj
      have hn := hne j hj
      by_cases h : j < A
      · exact Or.inl ⟨hj,h⟩
      · exact Or.inr ⟨hj,by omega⟩
  have hd : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro j hj hlr
    have h1 := (Finset.mem_filter.mp hj).2
    have h2 := (Finset.mem_filter.mp hlr).2
    omega
  have hcard := Finset.card_union_of_disjoint hd
  rw [hu] at hcard
  omega

theorem many_children_same_project (a : P) (children : Fin 49 → P) (hq : q ≤ 4)
    (hadj : ∀ i, H.Adj (Sum.inl a) (Sum.inl (children i)))
    (houtside : ∀ i, D.project (Sum.inl (children i)) ≠ D.project (Sum.inl a))
    (cap : Nat) (hcap : 2*q*cap < 49) :
    ∃ E : Nat, D.NoPublicProject E ∧ E ≠ D.project (Sum.inl a) ∧
      ∃ I : Finset (Fin 49), cap < I.card ∧
        ∀ i ∈ I, D.project (Sum.inl (children i)) = E := by
  let col := fun i => D.project (Sum.inl (children i))
  let B := (Finset.univ : Finset (Fin 49)).image col
  have hB : ∀ E ∈ B, D.NoPublicProject E := by
    intro E hE
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hE
    exact D.private_project _
  have hne : ∀ E ∈ B, E ≠ D.project (Sum.inl a) := by
    intro E hE
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hE
    exact houtside i
  have hw : ∀ E ∈ B, 0 < D.width ⟨min (D.project (Sum.inl a)) E,max (D.project (Sum.inl a)) E⟩ := by
    intro E hE
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hE
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (D.edge_positive_width (hadj i))
  have hbcard := D.neighbor_projects_card_le _ B hq (D.private_project a) hB hne hw
  have hmul : B.card * cap < (Finset.univ : Finset (Fin 49)).card := by
    have hh := Nat.mul_le_mul_right cap hbcard
    simpa using lt_of_le_of_lt hh hcap
  obtain ⟨E,hE,hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin 49))) (t := B) (f := col)
    (fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩) hmul
  refine ⟨E,hB E hE,hne E hE,Finset.univ.filter (fun i => col i = E),hfiber,?_⟩
  intro i hi
  exact (Finset.mem_filter.mp hi).2

end FullQueue.NormalizedSample
