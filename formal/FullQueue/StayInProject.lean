import FullQueue.DegreeBounds
import FullQueue.MatchingWidth

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem cross_diagonal_cost (A B : Nat) (hA : D.NoPublicProject A) (hne : A ≠ B) :
    D.width ⟨min A B,max A B⟩ + D.width ⟨A,A⟩ ≤ q := by
  have hi : QueueAudit.Inside ⟨min A B,max A B⟩ ⟨A,A⟩ :=
    ⟨Nat.min_le_left _ _,Nat.le_max_left _ _⟩
  have hnc : (⟨min A B,max A B⟩ : QueueAudit.Cell) ≠ ⟨A,A⟩ := by
    intro h
    have hh := (QueueAudit.cell_ext_iff _ _).mp h
    dsimp at hh
    omega
  have hp : D.PublicCompatible ⟨min A B,max A B⟩ ⟨A,A⟩ := by
    intro c h
    rcases h.2 with h | h <;> exact hA c h.symm
  exact D.two_cell_cost _ _ hi hnc hp

/-- The finite closure step used for monochromatic K4s (r=3, diagonal≥2)
and for the two-queue base case (r=2, diagonal≥1). -/
theorem inside_child_of_diagonal {r A diag : Nat} (S : Finset (P ⊕ C))
    (hcard : S.card = r) (hr : 0 < r) (hA : D.NoPublicProject A)
    (hS : ∀ v ∈ S, D.project v = A)
    (children : Fin 49 → P) (hinj : Function.Injective children)
    (hadj : ∀ i, ∀ v ∈ S, H.Adj (Sum.inl (children i)) v)
    (hdiag : diag ≤ D.width ⟨A,A⟩) (hq : q ≤ 4)
    (hcost : q < r + diag) (hcap : 2*q*(r-1) < 49) :
    ∃ i, D.project (Sum.inl (children i)) = A := by
  classical
  obtain ⟨parents,hparents,hmem,_,_⟩ := sorted_finset S D.rolePos
    (fun u _ v _ h => D.rolePos_injective h)
  let zero : Fin S.card := ⟨0,by omega⟩
  have hParentPrivate : ∃ a : P, parents zero = Sum.inl a := by
    cases he : parents zero with
    | inl a => exact ⟨a,rfl⟩
    | inr c =>
      have hh := hS _ (hmem zero)
      rw [he] at hh
      exact False.elim (hA c hh)
  obtain ⟨a,ha⟩ := hParentPrivate
  have haA : D.project (Sum.inl a) = A := by rw [← ha]; exact hS _ (hmem zero)
  by_contra hn
  have hout : ∀ i, D.project (Sum.inl (children i)) ≠ D.project (Sum.inl a) := by
    intro i hi
    apply hn
    exact ⟨i,hi.trans haA⟩
  have hAdjA : ∀ i, H.Adj (Sum.inl a) (Sum.inl (children i)) := by
    intro i
    have h := hadj i _ (hmem zero)
    rw [ha] at h
    exact h.symm
  obtain ⟨E,_,hEA,I,hI,hfiber⟩ := D.many_children_same_project a children hq hAdjA hout (r-1) hcap
  have hrI : S.card ≤ I.card := by omega
  let pick : Fin S.card ↪o Fin 49 := I.orderEmbOfCardLe hrI
  have hPickMem : ∀ j, pick j ∈ I := fun j => I.orderEmbOfCardLe_mem hrI j
  let childFamily : Fin S.card → P ⊕ C := fun j => Sum.inl (children (pick j))
  have hChildInj : Function.Injective childFamily := by
    intro i j h
    exact pick.injective (hinj (Sum.inl.inj h))
  have hE : ∀ j, D.project (childFamily j) = E := fun j => hfiber _ (hPickMem j)
  have hP : ∀ j, D.project (parents j) = A := fun j => hS _ (hmem j)
  have hAE : A ≠ E := by intro h; exact hEA (h.symm.trans haA.symm)
  have hComplete : ∀ i j, H.Adj (parents i) (childFamily j) :=
    fun i j => (hadj (pick j) _ (hmem i)).symm
  have hWidth := D.complete_bipartite_width parents childFamily hP hE hAE hparents hChildInj hComplete
  have hSum := D.cross_diagonal_cost A E hA hAE
  omega

end FullQueue.NormalizedSample
