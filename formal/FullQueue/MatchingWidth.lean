import FullQueue.CellWidth
import FullQueue.OrderedFamilies

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem matching_width {r A B : Nat} (u v : Fin r → P ⊕ C)
    (hA : ∀ i, D.project (u i) = A) (hB : ∀ i, D.project (v i) = B)
    (hne : A ≠ B) (hadj : ∀ i, H.Adj (u i) (v i))
    (hinc : StrictMono (D.rolePos ∘ u))
    (hdec : ∀ i j, i < j → D.rolePos (v j) < D.rolePos (v i)) :
    r ≤ D.width ⟨min A B,max A B⟩ := by
  by_cases hAB : A < B
  · let f : Fin r → (P ⊕ C) × (P ⊕ C) := fun i => (u i,v i)
    let es := (List.finRange r).map f
    have hr : D.CellRainbow ⟨A,B⟩ es := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro e he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
        refine ⟨hadj i,D.rolePos_lt_of_project_lt ?_⟩
        rw [hA,hB]
        exact hAB
      · apply List.pairwise_map.mpr
        exact (List.pairwise_lt_finRange r).imp (fun h => ⟨hinc h,hdec _ _ h⟩)
      · intro e he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
        exact ⟨hA i,hB i⟩
    have hb := D.length_le_width hr
    simpa [es,Nat.min_eq_left hAB.le,Nat.max_eq_right hAB.le] using hb
  · have hBA : B < A := by omega
    let f : Fin r → (P ⊕ C) × (P ⊕ C) := fun i => (v i,u i)
    let es := ((List.finRange r).map f).reverse
    have hr : D.CellRainbow ⟨B,A⟩ es := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro e he
        have he' := List.mem_reverse.mp he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp he'
        refine ⟨(hadj i).symm,D.rolePos_lt_of_project_lt ?_⟩
        rw [hB,hA]
        exact hBA
      · apply List.pairwise_reverse.mpr
        apply List.pairwise_map.mpr
        exact (List.pairwise_lt_finRange r).imp (fun h => ⟨hdec _ _ h,hinc h⟩)
      · intro e he
        have he' := List.mem_reverse.mp he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp he'
        exact ⟨hB i,hA i⟩
    have hb := D.length_le_width hr
    simpa [es,Nat.min_eq_right hBA.le,Nat.max_eq_left hBA.le] using hb

theorem complete_bipartite_width {r A B : Nat} (u v : Fin r → P ⊕ C)
    (hA : ∀ i, D.project (u i) = A) (hB : ∀ i, D.project (v i) = B)
    (hne : A ≠ B) (hu : Function.Injective u) (hv : Function.Injective v)
    (hadj : ∀ i j, H.Adj (u i) (v j)) : r ≤ D.width ⟨min A B,max A B⟩ := by
  obtain ⟨σ,hσ⟩ := sorted_family u D.rolePos (D.rolePos_injective.comp hu)
  obtain ⟨τ,hτ⟩ := sorted_family v D.rolePos (D.rolePos_injective.comp hv)
  apply D.matching_width (fun i => u (σ i)) (fun i => v (τ i.rev))
    (fun i => hA _) (fun i => hB _) hne (fun i => hadj _ _) hσ
  intro i j hij
  exact hτ (Fin.rev_lt_rev.mpr hij)

/-- A complete r-by-(2r+1) fan plus one exceptional vertex adjacent to the
middle fan vertex forces an (r+1)-matching. This is the shared-endpoint-sensitive
matching step in T15/T17, proved without enumerating local orders. -/
theorem central_fan_width {r A B : Nat} (u : Fin (r+1) → P ⊕ C)
    (y : Fin (2*r+1) → P ⊕ C)
    (hA : ∀ i, D.project (u i) = A) (hB : ∀ i, D.project (y i) = B)
    (hne : A ≠ B) (hu : Function.Injective u)
    (hy : StrictMono (D.rolePos ∘ y))
    (hfan : ∀ i, i ≠ 0 → ∀ j, H.Adj (u i) (y j))
    (hcentral : H.Adj (u 0) (y ⟨r,by omega⟩)) :
    r+1 ≤ D.width ⟨min A B,max A B⟩ := by
  obtain ⟨σ,hσ⟩ := sorted_family u D.rolePos (D.rolePos_injective.comp hu)
  let k : Fin (r+1) := σ.symm 0
  let jIndex : Fin (r+1) → Fin (2*r+1) := fun j =>
    ⟨r + k.val - j.val,by have hk := k.isLt; have hj := j.isLt; omega⟩
  apply D.matching_width (fun j => u (σ j)) (fun j => y (jIndex j))
    (fun j => hA _) (fun j => hB _) hne ?_ hσ ?_
  · intro j
    by_cases hj : σ j = 0
    · have hjk : j = k := by
        apply σ.injective
        simpa [k] using hj
      have hi : jIndex j = (⟨r,by omega⟩ : Fin (2*r+1)) := by
        apply Fin.ext
        dsimp [jIndex]
        have heq := congrArg Fin.val hjk
        omega
      simpa [hj,hi] using hcentral
    · exact hfan (σ j) hj (jIndex j)
  · intro i j hij
    apply hy
    change r + k.val - j.val < r + k.val - i.val
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hij' : i.val < j.val := hij
    omega

end FullQueue.NormalizedSample
