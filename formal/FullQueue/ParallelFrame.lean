import FullQueue.FrameExtension
import FullQueue.FrameDecomposition
import FullQueue.ParallelGraph

namespace FullQueue.RootedFrame

variable {P C : Type} [Fintype P] [Fintype C] {k n : Nat}
variable (F : FullQueue.RootedFrame k (P ⊕ C))

def parallelRoots : Finset ((Fin n × P) ⊕ C) := Finset.univ.map Function.Embedding.inr

noncomputable def parallelRank : (Fin n × P) ⊕ C → Nat :=
  Sum.elim (fun x => F.rankBase * (x.1.val+1) + F.rank (Sum.inl x.2))
    (fun c => F.rank (Sum.inr c))

def parallelParents : (Fin n × P) ⊕ C → Finset ((Fin n × P) ⊕ C) :=
  Sum.elim (fun x => (F.parents (Sum.inl x.2)).map (copyEmbedding n x.1)) (fun _ => ∅)

theorem parallelRank_injective : Function.Injective (F.parallelRank (n := n)) := by
  classical
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have ha := F.rank_lt_base (Sum.inl a.2)
      have hb := F.rank_lt_base (Sum.inl b.2)
      have hcopy : a.1 = b.1 := by
        by_contra hn
        have hcases : a.1.val < b.1.val ∨ b.1.val < a.1.val := by
          have hne : a.1.val ≠ b.1.val := fun hv => hn (Fin.ext hv)
          omega
        rcases hcases with hab | hba
        · have hg : F.rankBase * (a.1.val+1) + F.rankBase ≤ F.rankBase * (b.1.val+1) := by
            simpa only [Nat.mul_add,Nat.mul_one] using
              Nat.mul_le_mul_left F.rankBase (show a.1.val+1+1 ≤ b.1.val+1 by omega)
          change F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2) =
            F.rankBase * (b.1.val+1) + F.rank (Sum.inl b.2) at h
          omega
        · have hg : F.rankBase * (b.1.val+1) + F.rankBase ≤ F.rankBase * (a.1.val+1) := by
            simpa only [Nat.mul_add,Nat.mul_one] using
              Nat.mul_le_mul_left F.rankBase (show b.1.val+1+1 ≤ a.1.val+1 by omega)
          change F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2) =
            F.rankBase * (b.1.val+1) + F.rank (Sum.inl b.2) at h
          omega
      have hp : a.2 = b.2 := by
        have hr : F.rank (Sum.inl a.2) = F.rank (Sum.inl b.2) := by
          change F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2) =
            F.rankBase * (b.1.val+1) + F.rank (Sum.inl b.2) at h
          rw [hcopy] at h
          omega
        exact Sum.inl.inj (F.rank_injective hr)
      exact congrArg Sum.inl (Prod.ext hcopy hp)
    | inr c =>
      have hc := F.rank_lt_base (Sum.inr c)
      have hb : F.rankBase ≤ F.rankBase * (a.1.val+1) := by
        simpa using Nat.mul_le_mul_left F.rankBase (show 1 ≤ a.1.val+1 by omega)
      change F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2) = F.rank (Sum.inr c) at h
      omega
  | inr c =>
    cases y with
    | inl a =>
      have hc := F.rank_lt_base (Sum.inr c)
      have hb : F.rankBase ≤ F.rankBase * (a.1.val+1) := by
        simpa using Nat.mul_le_mul_left F.rankBase (show 1 ≤ a.1.val+1 by omega)
      change F.rank (Sum.inr c) = F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2) at h
      omega
    | inr d => exact congrArg Sum.inr (Sum.inr.inj (F.rank_injective h))

theorem parallelEarlier (x y : (Fin n × P) ⊕ C) (h : y ∈ F.parallelParents x) :
    F.parallelRank y < F.parallelRank x := by
  cases x with
  | inr c => simp [parallelParents] at h
  | inl a =>
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
    have he := F.earlier (Sum.inl a.2) v hv
    cases v with
    | inl u =>
      change F.rankBase * (a.1.val+1) + F.rank (Sum.inl u) <
        F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2)
      omega
    | inr c =>
      change F.rank (Sum.inr c) < F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2)
      omega

noncomputable def parallelGraphData : SimpleGraph ((Fin n × P) ⊕ C) :=
  frameGraph (parallelRoots (C := C)) F.parallelRank F.parallelParents F.parallelEarlier

theorem root_parent_empty (hroots : F.roots = (Finset.univ : Finset C).map Function.Embedding.inr)
    (c : C) : F.parents (Sum.inr c) = ∅ :=
  F.root_parents _ (by rw [hroots]; simp)

theorem parallelGraphData_eq (hroots : F.roots = (Finset.univ : Finset C).map Function.Embedding.inr) :
    F.parallelGraphData (n := n) = ParallelGraph F.graph n := by
  classical
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [parallelGraphData,frameGraph,parallelRoots,parallelParents,ParallelGraph,
        graph,hroots,F.root_parent_empty hroots,copyEmbedding,Finset.mem_map,
        Finset.mem_univ,true_and]
      aesop
    | inr c =>
      simp only [parallelGraphData,frameGraph,parallelRoots,parallelParents,ParallelGraph,
        graph,hroots,F.root_parent_empty hroots,copyEmbedding,Finset.mem_map,
        Finset.mem_univ,true_and,Finset.not_mem_empty]
      aesop
  | inr c =>
    cases y with
    | inl a =>
      simp only [parallelGraphData,frameGraph,parallelRoots,parallelParents,ParallelGraph,
        graph,hroots,F.root_parent_empty hroots,copyEmbedding,Finset.mem_map,
        Finset.mem_univ,true_and,Finset.not_mem_empty]
      aesop
    | inr d =>
      simp [parallelGraphData,frameGraph,parallelRoots,parallelParents,ParallelGraph,
        graph,hroots,F.root_parent_empty hroots]

noncomputable def parallel (hroots : F.roots = (Finset.univ : Finset C).map Function.Embedding.inr) :
    FullQueue.RootedFrame k ((Fin n × P) ⊕ C) where
  roots := parallelRoots
  rank := F.parallelRank
  rank_injective := F.parallelRank_injective
  parents := F.parallelParents
  earlier := F.parallelEarlier
  root_card := by simpa [parallelRoots,hroots] using F.root_card
  root_parents := by
    intro x hx
    cases x with
    | inl a => simp [parallelRoots] at hx
    | inr c => rfl
  root_before := by
    intro x hx y hy
    cases x with
    | inl a => simp [parallelRoots] at hx
    | inr c =>
      cases y with
      | inr d => simp [parallelRoots] at hy
      | inl a =>
        have hlt := F.root_before (Sum.inr c) (by rw [hroots]; simp) (Sum.inl a.2)
          (by rw [hroots]; simp)
        change F.rank (Sum.inr c) < F.rankBase * (a.1.val+1) + F.rank (Sum.inl a.2)
        omega
  parent_card := by
    intro x hx
    cases x with
    | inr c => simp [parallelRoots] at hx
    | inl a =>
      simpa [parallelParents] using F.parent_card (Sum.inl a.2) (by rw [hroots]; simp)
  parent_clique := by
    intro x hx
    cases x with
    | inr c => simp [parallelRoots] at hx
    | inl a =>
      have hc := F.parent_clique (Sum.inl a.2) (by rw [hroots]; simp)
      change (F.parallelGraphData (n := n)).IsClique (↑((F.parents (Sum.inl a.2)).map (copyEmbedding n a.1)))
      rw [F.parallelGraphData_eq hroots]
      intro u hu v hv hne
      obtain ⟨u',hu',rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v',hv',rfl⟩ := Finset.mem_map.mp hv
      exact copyEmbedding_adj a.1 (hc hu' hv' (fun h => hne (congrArg (copyEmbedding n a.1) h)))

theorem parallel_hasTreewidthAtMost
    (hroots : F.roots = (Finset.univ : Finset C).map Function.Embedding.inr) :
    HasTreewidthAtMost (ParallelGraph F.graph n) k := by
  have h := (F.parallel hroots (n := n)).hasTreewidthAtMost
  change HasTreewidthAtMost F.parallelGraphData k at h
  simpa only [F.parallelGraphData_eq hroots] using h

end FullQueue.RootedFrame
