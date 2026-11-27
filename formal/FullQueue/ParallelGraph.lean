import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace FullQueue

variable {P C : Type}

def Copies (G : SimpleGraph P) (n : Nat) : SimpleGraph (Fin n × P) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless x h := G.loopless x.2 h.2

def ParallelGraph (H : SimpleGraph (P ⊕ C)) (n : Nat) :
    SimpleGraph ((Fin n × P) ⊕ C) where
  Adj x y := match x,y with
    | Sum.inl u, Sum.inl v => u.1 = v.1 ∧ H.Adj (Sum.inl u.2) (Sum.inl v.2)
    | Sum.inl u, Sum.inr c => H.Adj (Sum.inl u.2) (Sum.inr c)
    | Sum.inr c, Sum.inl u => H.Adj (Sum.inr c) (Sum.inl u.2)
    | Sum.inr c, Sum.inr d => H.Adj (Sum.inr c) (Sum.inr d)
  symm x y h := by
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact h.symm
  loopless x := by
    cases x with
    | inl u => exact fun h => H.loopless (Sum.inl u.2) h.2
    | inr c => exact H.loopless (Sum.inr c)

def copyEmbedding (n : Nat) (i : Fin n) : P ⊕ C ↪ (Fin n × P) ⊕ C where
  toFun := Sum.elim (fun p => Sum.inl (i,p)) Sum.inr
  inj' := by intro x y h; cases x <;> cases y <;> simpa using h

theorem copyEmbedding_adj {H : SimpleGraph (P ⊕ C)} {n : Nat} (i : Fin n)
    {u v : P ⊕ C} (h : H.Adj u v) :
    (ParallelGraph H n).Adj (copyEmbedding n i u) (copyEmbedding n i v) := by
  cases u <;> cases v
  · exact ⟨rfl,h⟩
  · exact h
  · exact h
  · exact h

def privateCopiesEmbedding {n : Nat} (e : Fin 6 ↪ Fin n) :
    Fin 6 × P ↪ (Fin n × P) ⊕ C where
  toFun := fun x => Sum.inl (e x.1,x.2)
  inj' := by
    intro x y h
    have hh := Sum.inl.inj h
    apply Prod.ext
    · exact e.injective (congrArg Prod.fst hh)
    · exact congrArg (fun z : Fin n × P => z.2) hh

theorem privateCopiesEmbedding_adj {H : SimpleGraph (P ⊕ C)} {n : Nat}
    (e : Fin 6 ↪ Fin n) {u v : Fin 6 × P}
    (h : (Copies (H.comap Sum.inl) 6).Adj u v) :
    (ParallelGraph H n).Adj (privateCopiesEmbedding (C := C) e u)
      (privateCopiesEmbedding (C := C) e v) :=
  ⟨congrArg e h.1, h.2⟩

end FullQueue
