import FullQueue.InitialRealization
import FullQueue.CliqueHelpers

namespace FullQueue.RootedFrame

variable {V : Type} [Fintype V] {k : Nat} (F : FullQueue.RootedFrame k V)

noncomputable def parentIndex (v : V) (hv : v∉F.roots) : {u // u∈F.parents v} ≃ Fin k :=
  Fintype.equivFinOfCardEq (by simpa using F.parent_card v hv)

noncomputable def parentFamily (v : V) (hv : v∉F.roots) : Fin k ↪ V where
  toFun := fun i => (F.parentIndex v hv).symm i |>.val
  inj' := fun _ _ he => (F.parentIndex v hv).symm.injective (Subtype.ext he)

theorem parentFamily_mem (v : V) (hv : v∉F.roots) (i : Fin k) :
    F.parentFamily v hv i∈F.parents v := ((F.parentIndex v hv).symm i).property

theorem parentFamily_clique (v : V) (hv : v∉F.roots) (i j : Fin k) (hij : i≠j) :
    F.graph.Adj (F.parentFamily v hv i) (F.parentFamily v hv j) :=
  F.parent_clique v hv (F.parentFamily_mem v hv i) (F.parentFamily_mem v hv j)
    ((F.parentFamily v hv).injective.ne hij)

end FullQueue.RootedFrame

namespace FullQueue

def cliqueFamilyEmbedding {V : Type} {m : Nat} (G : SimpleGraph V) (u : Fin m → V)
    (hclique : ∀ i j, i≠j → G.Adj (u i) (u j)) : Fin m ↪ V where
  toFun := u
  inj' := by
    intro i j he
    by_contra hn
    exact (hclique i j hn).ne he

theorem triple_clique_family {V : Type} (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ∀ i j : Fin 3, i≠j → G.Adj (![a,b,c] i) (![a,b,c] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hab
  · exact hac
  · exact hab.symm
  · exact False.elim (hij rfl)
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact False.elim (hij rfl)

def triangleEmbedding {V : Type} (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : Fin 3 ↪ V where
  toFun := ![a,b,c]
  inj' := by
    intro i j he
    by_contra hn
    exact (triple_clique_family G a b c hab hac hbc i j hn).ne he

end FullQueue
