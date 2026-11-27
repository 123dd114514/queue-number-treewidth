import FullQueue.FiniteRamsey
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

namespace FullQueue

variable {P C : Type} [Fintype P] [Fintype C]

def mixedPosition (privPos : P → Nat) (rootPos : C → Nat) : P ⊕ C → Nat :=
  Sum.elim privPos rootPos

abbrev OneOrderType (P C : Type) := (P ⊕ C) → (P ⊕ C) → Bool
abbrev PairOrderType (P C : Type) :=
  OneOrderType P C × OneOrderType P C × (P → P → Bool)

def oneOrderType (privPos : P → Nat) (rootPos : C → Nat) : OneOrderType P C :=
  fun x y => decide (mixedPosition privPos rootPos x < mixedPosition privPos rootPos y)

def rawPairOrderType {n : Nat} (privPos : Fin n → P → Nat) (rootPos : C → Nat)
    (i j : Fin n) : PairOrderType P C :=
  (oneOrderType (privPos i) rootPos, oneOrderType (privPos j) rootPos,
    fun u v => decide (privPos i u < privPos j v))

def pairOrderType {n : Nat} (privPos : Fin n → P → Nat) (rootPos : C → Nat)
    (i j : Fin n) : PairOrderType P C :=
  if i ≤ j then rawPairOrderType privPos rootPos i j else rawPairOrderType privPos rootPos j i

theorem pairOrderType_symm {n : Nat} (privPos : Fin n → P → Nat) (rootPos : C → Nat)
    (i j : Fin n) : pairOrderType privPos rootPos i j = pairOrderType privPos rootPos j i := by
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · have heq : i = j := le_antisymm hij hji
      subst j
      rfl
    · simp [pairOrderType, hij, hji]
  · have hji : j ≤ i := le_of_not_ge hij
    simp [pairOrderType, hij, hji]

noncomputable def homogeneousBound (P C : Type) [Fintype P] [Fintype C] : Nat := by
  classical
  let d := Fintype.card (PairOrderType P C)
  exact branchBound d (d * (6 - 1) + 1)

/-- Extract all order-comparison data needed by T12 from sufficiently many
copies. Vertex and edge directions are not assumed in this theorem. -/
theorem extract_homogeneous_six {n : Nat}
    (privPos : Fin n → P → Nat) (rootPos : C → Nat)
    (hn : homogeneousBound P C ≤ n) :
    ∃ e : Fin 6 ↪o Fin n,
      (∀ i x y,
        mixedPosition (privPos (e i)) rootPos x < mixedPosition (privPos (e i)) rootPos y ↔
        mixedPosition (privPos (e 0)) rootPos x < mixedPosition (privPos (e 0)) rootPos y) ∧
      (∀ i j, i < j → ∀ u v,
        privPos (e i) u < privPos (e j) v ↔ privPos (e 0) u < privPos (e 1) v) := by
  classical
  have hcard : branchBound (Fintype.card (PairOrderType P C))
      (Fintype.card (PairOrderType P C) * (6 - 1) + 1) ≤
      (Finset.univ : Finset (Fin n)).card := by simpa [homogeneousBound] using hn
  obtain ⟨b,U,_,hU,hm⟩ := finite_pair_ramsey (pairOrderType privPos rootPos)
    (pairOrderType_symm privPos rootPos) 6 Finset.univ hcard
  let e : Fin 6 ↪o Fin n := U.orderEmbOfCardLe hU
  have heU : ∀ i, e i ∈ U := fun i => U.orderEmbOfCardLe_mem hU i
  have heq : ∀ i j : Fin 6, i < j → rawPairOrderType privPos rootPos (e i) (e j) = b := by
    intro i j hij
    have hlt := e.strictMono hij
    have h := hm (e i) (heU i) (e j) (heU j) (ne_of_lt hlt)
    simpa only [pairOrderType, if_pos hlt.le] using h
  have h01 := heq 0 1 (by decide)
  have h12 := heq 1 2 (by decide)
  have hA0 : oneOrderType (privPos (e 0)) rootPos = b.1 := congrArg Prod.fst h01
  have hA1 : oneOrderType (privPos (e 1)) rootPos = b.1 := congrArg Prod.fst h12
  have hB1 : oneOrderType (privPos (e 1)) rootPos = b.2.1 :=
    congrArg (fun t : PairOrderType P C => t.2.1) h01
  have hAB : b.1 = b.2.1 := hA1.symm.trans hB1
  have hOne : ∀ i : Fin 6, oneOrderType (privPos (e i)) rootPos =
      oneOrderType (privPos (e 0)) rootPos := by
    intro i
    by_cases hi : i < 5
    · exact (congrArg Prod.fst (heq i 5 hi)).trans hA0.symm
    · have hi5 : i = 5 := by omega
      subst i
      have h05 := heq 0 5 (by decide)
      have hB5 : oneOrderType (privPos (e 5)) rootPos = b.2.1 :=
        congrArg (fun t : PairOrderType P C => t.2.1) h05
      exact hB5.trans (hAB.symm.trans hA0.symm)
  refine ⟨e, ?_, ?_⟩
  · intro i x y
    have hh := congrFun (congrFun (hOne i) x) y
    simpa only [oneOrderType, decide_eq_decide] using hh
  · intro i j hij u v
    have hcross := congrArg (fun t : PairOrderType P C => t.2.2) (heq i j hij)
    have hcross01 := congrArg (fun t : PairOrderType P C => t.2.2) h01
    have hh := congrFun (congrFun (hcross.trans hcross01.symm) u) v
    simpa only [rawPairOrderType, decide_eq_decide] using hh

end FullQueue
