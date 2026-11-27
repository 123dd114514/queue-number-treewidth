import FullQueue.PrivateHeight
import Mathlib.Combinatorics.SimpleGraph.Path

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem walk_boundary {x y : P ⊕ C} (path : H.Walk x y) (A : Nat)
    (hx : D.project x = A) (hy : D.project y ≠ A) :
    ∃ u v, H.Adj u v ∧ D.project u = A ∧ D.project v ≠ A := by
  induction path with
  | nil => exact False.elim (hy hx)
  | @cons x z y h p ih =>
    by_cases hz : D.project z = A
    · exact ih hz hy
    · exact ⟨x,z,h,hx,hz⟩

/-- Every actual path from a private project to a public root supplies a genuine
outer positive cell. Thus the private diagonal has one less available unit. -/
theorem diagonal_protected (a : P) (c : C)
    (hreach : H.Reachable (Sum.inl a) (Sum.inr c)) :
    D.width ⟨D.project (Sum.inl a),D.project (Sum.inl a)⟩ + 1 ≤ q := by
  obtain ⟨path⟩ := hreach
  obtain ⟨u,v,huv,hu,hv⟩ := D.walk_boundary path (D.project (Sum.inl a)) rfl
    (D.private_project a c)
  let A := D.project (Sum.inl a)
  let B := D.project v
  let outer : QueueAudit.Cell := ⟨min A B,max A B⟩
  let diagonal : QueueAudit.Cell := ⟨A,A⟩
  have hw : 1 ≤ D.width outer := by
    have h := D.edge_positive_width huv
    simpa [outer,A,B,hu] using h
  have hinside : QueueAudit.Inside outer diagonal := by
    exact ⟨Nat.min_le_left _ _,Nat.le_max_left _ _⟩
  have hne : outer ≠ diagonal := by
    intro h
    have hh := (QueueAudit.cell_ext_iff outer diagonal).mp h
    dsimp [outer,diagonal] at hh
    dsimp [A,B] at hh
    omega
  have hpub : D.PublicCompatible outer diagonal := by
    intro d h
    rcases h.2 with h | h
    · exact D.private_project a d h.symm
    · exact D.private_project a d h.symm
  have hc := D.two_cell_cost outer diagonal hinside hne hpub
  dsimp [diagonal,A] at hc
  omega

end FullQueue.NormalizedSample
