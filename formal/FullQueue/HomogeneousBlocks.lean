import Mathlib.Tactic

namespace FullQueue

/-- The order data of six homogeneous copies, after choosing a common increasing
copy direction. The graph-theoretic extraction must construct this structure. -/
structure IncreasingSample (P : Type) where
  pos : Fin 6 → P → Nat
  injective : ∀ {i j u v}, pos i u = pos j v → i = j ∧ u = v
  internal : ∀ i u v, pos i u < pos i v ↔ pos 0 u < pos 0 v
  cross : ∀ i j, i < j → ∀ u v, pos i u < pos j v ↔ pos 0 u < pos 1 v
  increasing : ∀ u i j, i < j → pos i u < pos j u

namespace IncreasingSample

variable {P : Type} (S : IncreasingSample P)

def Related (u v : P) : Prop := S.pos 0 u < S.pos 1 v ∧ S.pos 0 v < S.pos 1 u

theorem related_refl (u : P) : S.Related u u := by
  have h := S.increasing u 0 1 (by decide)
  exact ⟨h,h⟩

theorem related_symm {u v : P} (h : S.Related u v) : S.Related v u := h.symm

theorem related_trans {u v w : P} (huv : S.Related u v) (hvw : S.Related v w) :
    S.Related u w := by
  have h12vw := (S.cross 1 2 (by decide) v w).mpr hvw.1
  have h12vu := (S.cross 1 2 (by decide) v u).mpr huv.2
  constructor
  · apply (S.cross 0 2 (by decide) u w).mp
    exact lt_trans huv.1 h12vw
  · apply (S.cross 0 2 (by decide) w u).mp
    exact lt_trans hvw.2 h12vu

def Separated (u v : P) : Prop := S.pos 5 u < S.pos 0 v

theorem not_related_iff (u v : P) :
    ¬ S.Related u v ↔ S.Separated u v ∨ S.Separated v u := by
  have h01u := S.increasing u 0 1 (by decide)
  have h15u := S.increasing u 1 5 (by decide)
  have h01v := S.increasing v 0 1 (by decide)
  have h15v := S.increasing v 1 5 (by decide)
  have huvne : S.pos 5 u ≠ S.pos 0 v := by
    intro h
    have hh := (S.injective h).1
    exact (by decide : (5 : Fin 6) ≠ 0) hh
  have hvune : S.pos 5 v ≠ S.pos 0 u := by
    intro h
    have hh := (S.injective h).1
    exact (by decide : (5 : Fin 6) ≠ 0) hh
  have hcrossUV := S.cross 0 5 (by decide) u v
  have hcrossVU := S.cross 0 5 (by decide) v u
  dsimp [Related, Separated]
  omega

theorem separated_all {u v : P} (h : S.Separated u v) (i j : Fin 6) :
    S.pos i u < S.pos j v := by
  have hu : S.pos i u ≤ S.pos 5 u := by
    by_cases hi : i = 5
    · simp [hi]
    · have hi5 : i < 5 := by omega
      exact (S.increasing u i 5 hi5).le
  have hv : S.pos 0 v ≤ S.pos j v := by
    by_cases hj : j = 0
    · simp [hj]
    · have h0j : (0 : Fin 6) < j := by omega
      exact (S.increasing v 0 j h0j).le
  dsimp [Separated] at h
  omega

theorem separated_not_related {u v : P} (h : S.Separated u v) : ¬ S.Related u v :=
  (S.not_related_iff u v).mpr (Or.inl h)

theorem separated_of_related_representatives {u u' v v' : P}
    (h : S.Separated u v) (hu : S.Related u u') (hv : S.Related v v') :
    S.Separated u' v' := by
  have hn : ¬ S.Related u' v' := by
    intro hr
    exact S.separated_not_related h
      (S.related_trans (S.related_trans hu hr) (S.related_symm hv))
  rcases (S.not_related_iff u' v').mp hn with hgood | hbad
  · exact hgood
  · have h15u := S.increasing u 1 5 (by decide)
    have h15v' := S.increasing v' 1 5 (by decide)
    dsimp [Related] at hu hv
    dsimp [Separated] at h hbad
    omega

theorem exists_related_position (u : P) : ∃ n : Nat, ∃ v, S.Related u v ∧ S.pos 0 v = n :=
  ⟨S.pos 0 u, u, S.related_refl u, rfl⟩

noncomputable def blockKey (u : P) : Nat := by
  classical
  exact Nat.find (S.exists_related_position u)

theorem blockKey_spec (u : P) : ∃ v, S.Related u v ∧ S.pos 0 v = S.blockKey u := by
  classical
  exact Nat.find_spec (S.exists_related_position u)

theorem blockKey_le {u v : P} (h : S.Related u v) : S.blockKey u ≤ S.pos 0 v := by
  classical
  exact Nat.find_min' (S.exists_related_position u) ⟨v,h,rfl⟩

theorem blockKey_eq_of_related {u v : P} (h : S.Related u v) :
    S.blockKey u = S.blockKey v := by
  obtain ⟨u', huu', hequ⟩ := S.blockKey_spec u
  obtain ⟨v', hvv', heqv⟩ := S.blockKey_spec v
  have huv' := S.blockKey_le (S.related_trans h hvv')
  have hvu' := S.blockKey_le (S.related_trans (S.related_symm h) huu')
  omega

theorem blockKey_lt_of_separated {u v : P} (h : S.Separated u v) :
    S.blockKey u < S.blockKey v := by
  obtain ⟨u', huu', hequ⟩ := S.blockKey_spec u
  obtain ⟨v', hvv', heqv⟩ := S.blockKey_spec v
  have hsep := S.separated_of_related_representatives h huu' hvv'
  have hp := S.separated_all hsep 0 0
  omega

theorem blockKey_eq_iff (u v : P) : S.blockKey u = S.blockKey v ↔ S.Related u v := by
  classical
  constructor
  · intro heq
    by_contra hn
    rcases (S.not_related_iff u v).mp hn with h | h
    · have := S.blockKey_lt_of_separated h; omega
    · have := S.blockKey_lt_of_separated h; omega
  · exact S.blockKey_eq_of_related

theorem blockKey_lt_iff (u v : P) : S.blockKey u < S.blockKey v ↔ S.Separated u v := by
  constructor
  · intro hlt
    have hn : ¬ S.Related u v := by
      intro h
      have := S.blockKey_eq_of_related h
      omega
    rcases (S.not_related_iff u v).mp hn with h | h
    · exact h
    · have := S.blockKey_lt_of_separated h; omega
  · exact S.blockKey_lt_of_separated

/-- The exact private-vertex order formula: ordered blocks, then copy index,
then the common internal role order. No pre-existing block partition is assumed. -/
theorem canonical_order (i j : Fin 6) (u v : P) :
    S.pos i u < S.pos j v ↔
      S.blockKey u < S.blockKey v ∨
      (S.blockKey u = S.blockKey v ∧
        (i < j ∨ (i = j ∧ S.pos 0 u < S.pos 0 v))) := by
  by_cases huv : S.blockKey u < S.blockKey v
  · have hp := S.separated_all ((S.blockKey_lt_iff u v).mp huv) i j
    exact ⟨fun _ => Or.inl huv, fun _ => hp⟩
  by_cases hvu : S.blockKey v < S.blockKey u
  · have hp := S.separated_all ((S.blockKey_lt_iff v u).mp hvu) j i
    constructor
    · omega
    · intro h
      rcases h with h | ⟨h,_⟩ <;> omega
  have heq : S.blockKey u = S.blockKey v := by omega
  have hr := (S.blockKey_eq_iff u v).mp heq
  by_cases hij : i < j
  · have hp := (S.cross i j hij u v).mpr hr.1
    exact ⟨fun _ => Or.inr ⟨heq, Or.inl hij⟩, fun _ => hp⟩
  by_cases hji : j < i
  · have hp := (S.cross j i hji v u).mpr hr.2
    constructor
    · omega
    · intro h
      rcases h with h | ⟨_,h | ⟨h,_⟩⟩ <;> omega
  have hijEq : i = j := by omega
  subst j
  simpa [huv, heq] using S.internal i u v

end IncreasingSample
end FullQueue
