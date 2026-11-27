import FullQueue.FiveProjectCost
import FullQueue.CoreIndependence

namespace FullQueue.NormalizedSample

variable {P C : Type} {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- The disjoint-endpoint version, with a witness that the missing pair
is not the outer pair of the five projects. -/
theorem five_project_disjoint_missing (u : Fin 5 → P)
    (hProjInj : Function.Injective (fun i => D.project (Sum.inl (u i))))
    (m x a b : Fin 5) (hab : a≠b) (hxm : x≠m) (hxa : x≠a) (hxb : x≠b) (hma : m≠a) (hmb : m≠b)
    (hBoundary : (∃ i, D.project (Sum.inl (u i))<D.project (Sum.inl (u m)) ∧
      D.project (Sum.inl (u i))<D.project (Sum.inl (u x))) ∨
      (∃ j, D.project (Sum.inl (u m))<D.project (Sum.inl (u j)) ∧
        D.project (Sum.inl (u x))<D.project (Sum.inl (u j))))
    (hEdges : ∀ i j, i≠j → ¬ ((i=m ∧ j=x) ∨ (i=x ∧ j=m)) →
      H.Adj (Sum.inl (u i)) (Sum.inl (u j)))
    (hHeavy : 2≤D.width ⟨min (D.project (Sum.inl (u a))) (D.project (Sum.inl (u b))),
      max (D.project (Sum.inl (u a))) (D.project (Sum.inl (u b)))⟩) : False := by
  classical
  let col := fun i => D.project (Sum.inl (u i))
  obtain ⟨σ,hσ⟩ := sorted_family u (fun p => D.project (Sum.inl p)) hProjInj
  let f : Fin 5 → Nat := fun i => col (σ i)
  let rank : Fin 5 → Nat := fun i => (σ.symm i).val
  let g := QueueAudit.extendFive f
  have hg : StrictMono g := QueueAudit.extendFive_strictMono f hσ
  have hRankNe {i j : Fin 5} (hne : i≠j) : rank i≠rank j := by
    intro he
    exact hne (σ.symm.injective (Fin.ext he))
  have hRankLt (i j : Fin 5) : rank i<rank j ↔ col i<col j := by
    constructor
    · intro h
      have hh := hσ (show σ.symm i<σ.symm j from h)
      simpa only [Equiv.apply_symm_apply] using hh
    · intro h
      by_contra hn
      have hh := hσ.monotone (show σ.symm j≤σ.symm i by change rank j≤rank i; omega)
      simp only [Equiv.apply_symm_apply] at hh
      change col j≤col i at hh
      omega
  have hRankBound : ∀ i, rank i≤4 := fun i => Nat.le_of_lt_succ (σ.symm i).isLt
  have hmranks : 0<min (rank m) (rank x) ∨ max (rank m) (rank x)<4 := by
    rcases hBoundary with ⟨i,him,hix⟩ | ⟨j,hmj,hxj⟩
    · have h₁ := (hRankLt i m).mpr him
      have h₂ := (hRankLt i x).mpr hix
      exact Or.inl (by omega)
    · have h₁ := (hRankLt m j).mpr hmj
      have h₂ := (hRankLt x j).mpr hxj
      have hb := hRankBound j
      exact Or.inr (by omega)
  have hgRank (i : Fin 5) : g (rank i)=col i := by
    change QueueAudit.extendFive f (σ.symm i).val=col i
    rw [QueueAudit.extendFive_apply]
    exact congrArg col (σ.apply_symm_apply i)
  have hPair (i j : Fin 5) :
      QueueAudit.mapCell g ⟨min (rank i) (rank j),max (rank i) (rank j)⟩ =
        ⟨min (col i) (col j),max (col i) (col j)⟩ := by
    by_cases hij : rank i≤rank j
    · have hc : col i≤col j := by
        rw [← hgRank i,← hgRank j]
        exact hg.monotone hij
      simp only [QueueAudit.mapCell,Nat.min_eq_left hij,Nat.max_eq_right hij,
        hgRank,Nat.min_eq_left hc,Nat.max_eq_right hc]
    · have hji : rank j≤rank i := by omega
      have hc : col j≤col i := by
        rw [← hgRank i,← hgRank j]
        exact hg.monotone hji
      simp only [QueueAudit.mapCell,Nat.min_eq_right hji,Nat.max_eq_left hji,
        hgRank,Nat.min_eq_right hc,Nat.max_eq_left hc]
  let e : QueueAudit.Cell := ⟨min (rank a) (rank b),max (rank a) (rank b)⟩
  let missing : QueueAudit.Cell := ⟨min (rank m) (rank x),max (rank m) (rank x)⟩
  have hra := hRankNe hxa
  have hrb := hRankNe hxb
  have hrm := hRankNe hxm
  have hrab := hRankNe hab
  have hrma := hRankNe hma
  have hrmb := hRankNe hmb
  have he : e.left<e.right := by dsimp [e]; omega
  have her : e.right≤4 := by have ha := hRankBound a; have hb := hRankBound b; dsimp [e]; omega
  have hm : missing.left<missing.right := by dsimp [missing]; omega
  have hmr : missing.right≤4 := by have hx := hRankBound x; have hmbound := hRankBound m; dsimp [missing]; omega
  have hne : e≠missing := by
    simp only [ne_eq,QueueAudit.cell_ext_iff]
    dsimp [e,missing]
    omega
  have houter : missing≠⟨0,4⟩ := by
    simp only [ne_eq,QueueAudit.cell_ext_iff]
    dsimp [missing]
    omega
  have hl : e.left=0 → missing.left≠0 := by dsimp [e,missing]; omega
  have hr : e.right=4 → missing.right≠4 := by dsimp [e,missing]; omega
  have hpositive : ∀ c : QueueAudit.Cell, c.left<c.right → c.right≤4 → c≠missing →
      1≤D.width (QueueAudit.mapCell g c) := by
    intro c hc hcr hcm
    let i : Fin 5 := ⟨c.left,by omega⟩
    let j : Fin 5 := ⟨c.right,by omega⟩
    have hij : σ i≠σ j := by intro he; have hv := congrArg Fin.val (σ.injective he); change c.left=c.right at hv; omega
    have hMissing : ¬ ((σ i=m ∧ σ j=x) ∨ (σ i=x ∧ σ j=m)) := by
      intro hh
      have getRank (z : Fin 5) : rank (σ z)=z.val := congrArg Fin.val (σ.symm_apply_apply z)
      rcases hh with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · have h₁ : rank m=c.left := by rw [← hi,getRank]
        have h₂ : rank x=c.right := by rw [← hj,getRank]
        apply hcm
        simp only [QueueAudit.cell_ext_iff]
        dsimp [missing]
        constructor <;> omega
      · have h₁ : rank x=c.left := by rw [← hi,getRank]
        have h₂ : rank m=c.right := by rw [← hj,getRank]
        apply hcm
        simp only [QueueAudit.cell_ext_iff]
        dsimp [missing]
        constructor <;> omega
    have hw := D.edge_positive_width (hEdges (σ i) (σ j) hij hMissing)
    have hp := hPair (σ i) (σ j)
    have hir : rank (σ i)=c.left := congrArg Fin.val (σ.symm_apply_apply i)
    have hjr : rank (σ j)=c.right := congrArg Fin.val (σ.symm_apply_apply j)
    simp only [hir,hjr,Nat.min_eq_left hc.le,Nat.max_eq_right hc.le] at hp
    rw [hp]
    exact hw
  exact D.five_project_missing_heavy_contradiction f hσ (fun i => D.private_project (u (σ i)))
    e missing he her hm hmr hne houter hl hr (by rw [hPair]; exact hHeavy) hpositive

end FullQueue.NormalizedSample
