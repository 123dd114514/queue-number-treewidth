import FullQueue.CellWidth
import FullQueue.RainbowColoring

namespace FullQueue

theorem IsRainbow.sublist {V : Type} {G : SimpleGraph V} {pos : V → Nat}
    {es fs : List (V × V)} (h : IsRainbow G pos es) (hsub : fs.Sublist es) :
    IsRainbow G pos fs := ⟨fun e he => h.1 e (hsub.subset he),h.2.sublist hsub⟩

/-- Any two edges of a strict rainbow overlap in their position intervals. -/
theorem IsRainbow.overlap {V : Type} {G : SimpleGraph V} {pos : V → Nat}
    {es : List (V × V)} (h : IsRainbow G pos es)
    (e f : V × V) (he : e ∈ es) (hf : f ∈ es) :
    pos e.1 < pos f.2 ∧ pos f.1 < pos e.2 := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    have ht : IsRainbow G pos es := h.sublist (List.sublist_cons_self _ _)
    rcases List.mem_cons.mp he with hea | he
    · subst e
      rcases List.mem_cons.mp hf with hfa | hf
      · subst f
        exact ⟨(h.1 a (by simp)).2,(h.1 a (by simp)).2⟩
      · have hh := List.rel_of_pairwise_cons h.2 hf
        have hp := (ht.1 f hf).2
        omega
    · rcases List.mem_cons.mp hf with hfa | hf
      · subst f
        have hh := List.rel_of_pairwise_cons h.2 he
        have hp := (ht.1 e he).2
        omega
      · exact ih ht he hf

namespace NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

noncomputable def cellPart (cell : QueueAudit.Cell)
    (es : List ((P ⊕ C) × (P ⊕ C))) : List ((P ⊕ C) × (P ⊕ C)) := by
  classical
  exact es.filter (fun e => decide (D.project e.1=cell.left ∧ D.project e.2=cell.right))

@[simp] theorem mem_cellPart (cell : QueueAudit.Cell)
    (es : List ((P ⊕ C) × (P ⊕ C))) (e : (P ⊕ C) × (P ⊕ C)) :
    e ∈ D.cellPart cell es ↔ e ∈ es ∧ D.project e.1=cell.left ∧ D.project e.2=cell.right := by
  classical
  simp [cellPart]

theorem cellPart_rainbow (cell : QueueAudit.Cell)
    (es : List ((P ⊕ C) × (P ⊕ C))) (hr : IsRainbow H D.rolePos es) :
    D.CellRainbow cell (D.cellPart cell es) := by
  classical
  refine ⟨hr.sublist List.filter_sublist,?_⟩
  intro e he
  exact ((D.mem_cellPart cell es e).mp he).2

theorem cellPart_length_le (cell : QueueAudit.Cell)
    (es : List ((P ⊕ C) × (P ⊕ C))) (hr : IsRainbow H D.rolePos es) :
    (D.cellPart cell es).length ≤ D.width cell :=
  D.length_le_width (D.cellPart_rainbow cell es hr)

theorem two_project_partition (A B : Nat) (hAB : A<B)
    (es : List ((P ⊕ C) × (P ⊕ C))) (hr : IsRainbow H D.rolePos es)
    (hproj : ∀ e ∈ es, (D.project e.1=A ∨ D.project e.1=B) ∧
      (D.project e.2=A ∨ D.project e.2=B)) :
    es.length = (D.cellPart ⟨A,A⟩ es).length + (D.cellPart ⟨A,B⟩ es).length +
      (D.cellPart ⟨B,B⟩ es).length := by
  classical
  induction es with
  | nil => simp [cellPart]
  | cons e es ih =>
    have ht : IsRainbow H D.rolePos es := hr.sublist (List.sublist_cons_self _ _)
    have hpt : ∀ f ∈ es, (D.project f.1=A ∨ D.project f.1=B) ∧
        (D.project f.2=A ∨ D.project f.2=B) := fun f hf => hproj f (by simp [hf])
    have he := hproj e (by simp)
    have horder := D.project_le_of_rolePos_lt (hr.1 e (by simp)).2
    have hi := ih ht hpt
    rcases he with ⟨h₁ | h₁,h₂ | h₂⟩
    · simp [cellPart,h₁,h₂,Nat.ne_of_lt hAB,Nat.ne_of_gt hAB] at hi ⊢
      omega
    · simp [cellPart,h₁,h₂,Nat.ne_of_lt hAB,Nat.ne_of_gt hAB] at hi ⊢
      omega
    · omega
    · simp [cellPart,h₁,h₂,Nat.ne_of_lt hAB,Nat.ne_of_gt hAB] at hi ⊢
      omega

theorem two_project_diagonal_exclusion (A B : Nat) (hAB : A<B)
    (es : List ((P ⊕ C) × (P ⊕ C))) (hr : IsRainbow H D.rolePos es) :
    D.cellPart ⟨A,A⟩ es = [] ∨ D.cellPart ⟨B,B⟩ es = [] := by
  classical
  by_cases ha : D.cellPart ⟨A,A⟩ es = []
  · exact Or.inl ha
  · right
    by_contra hb
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ha
    obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ hb
    have he' := (D.mem_cellPart ⟨A,A⟩ es e).mp he
    have hf' := (D.mem_cellPart ⟨B,B⟩ es f).mp hf
    have hover := hr.overlap e f he'.1 hf'.1
    have hsep : D.rolePos e.2 < D.rolePos f.1 := by
      apply D.rolePos_lt_of_project_lt
      simpa only [he'.2.2,hf'.2.1] using hAB
    omega

/-- The precise two-layer obstruction used when realizing the four-rainbow
seed: at most two crossing edges and at most one internal edge. -/
theorem two_project_rainbow_length_le (A B : Nat) (hAB : A≠B)
    (hAA : D.width ⟨A,A⟩ ≤ 1) (hBB : D.width ⟨B,B⟩ ≤ 1)
    (hCross : D.width ⟨min A B,max A B⟩ ≤ 2)
    (es : List ((P ⊕ C) × (P ⊕ C))) (hr : IsRainbow H D.rolePos es)
    (hproj : ∀ e ∈ es, (D.project e.1=A ∨ D.project e.1=B) ∧
      (D.project e.2=A ∨ D.project e.2=B)) : es.length ≤ 3 := by
  have ordered : ∀ A B : Nat, A<B → D.width ⟨A,A⟩ ≤ 1 → D.width ⟨B,B⟩ ≤ 1 →
      D.width ⟨A,B⟩ ≤ 2 →
      (∀ e ∈ es, (D.project e.1=A ∨ D.project e.1=B) ∧
        (D.project e.2=A ∨ D.project e.2=B)) → es.length ≤ 3 := by
    intro A B hab haa hbb hcross hp
    have hcount := D.two_project_partition A B hab es hr hp
    have hdiag := D.two_project_diagonal_exclusion A B hab es hr
    have h₁ := D.cellPart_length_le ⟨A,A⟩ es hr
    have h₂ := D.cellPart_length_le ⟨A,B⟩ es hr
    have h₃ := D.cellPart_length_le ⟨B,B⟩ es hr
    rcases hdiag with h | h <;> simp only [h,List.length_nil] at hcount <;> omega
  by_cases hab : A<B
  · exact ordered A B hab hAA hBB
      (by simpa only [Nat.min_eq_left hab.le,Nat.max_eq_right hab.le] using hCross) hproj
  · have hba : B<A := by omega
    exact ordered B A hba hBB hAA
      (by simpa only [Nat.min_eq_right hba.le,Nat.max_eq_left hba.le] using hCross)
      (fun e he => ⟨(hproj e he).1.symm,(hproj e he).2.symm⟩)

end NormalizedSample
end FullQueue
