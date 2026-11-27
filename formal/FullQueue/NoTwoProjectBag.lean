import FullQueue.TwoProjectBag
import FullQueue.TwoProjectSeed
import FullQueue.ParentFamily
import FullQueue.EarlyDiagonalRoles

namespace FullQueue

def independenceBaseBudget (J : FourSeed) : Nat := J.size+max (J.size+1) 8+3

namespace NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- No early induced 3-tree core bag is confined to two private projects.
The proof includes the predecessor descent, the global diagonal bounds and
an actual realization of the internally constructible four-rainbow seed. -/
theorem no_two_project_core_bag (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget J≤depth)
    (A B : Nat) (hA : D.NoPublicProject A) (hB : D.NoPublicProject B)
    (v : K.V) (hGood : ∀ w∈K.frame.bag (some v), D.project (K.emb w)=A ∨ D.project (K.emb w)=B) : False := by
  classical
  letI := K.fintype
  let d := max (J.size+1) 8
  have hBudget : J.size+d+3≤depth := hdepth
  have hv : v∉K.frame.roots := by
    intro hv
    have hm : K.emb v∈D.publicRoots := K.root_image_mem v hv
    obtain ⟨c,_,he⟩ := Finset.mem_map.mp hm
    change Sum.inr c=K.emb v at he
    have hh := hGood v (K.frame.bag_contains_vertex v)
    rw [← he] at hh
    exact hh.elim (hA c) (hB c)
  let parents := K.frame.parentFamily v hv
  let target : Fin 3 ↪ P ⊕ C := parents.trans K.emb.toEmbedding
  have hParentMem : ∀ i, parents i∈K.frame.parents v := K.frame.parentFamily_mem v hv
  have hParentBag : ∀ i, parents i∈K.frame.bag (some v) := by
    intro i
    simp [RootedFrame.bag,hv,hParentMem i]
  have hTargetX : ∀ i, target i∈K.vertices := fun i => K.image_mem _
  have hTargetClique : ∀ i j, i≠j → H.Adj (target i) (target j) := by
    intro i j hij
    exact K.emb.map_rel_iff'.mpr (K.frame.parentFamily_clique v hv i j hij)
  have hTargetProj : ∀ i, D.project (target i)=A ∨ D.project (target i)=B :=
    fun i => hGood _ (hParentBag i)
  have hPV : ∀ i, H.Adj (target i) (K.emb v) := fun i =>
    K.emb.map_rel_iff'.mpr (K.frame.parent_adj (hParentMem i))
  have get (M R : Nat) (hMR : M≠R) (hM : D.NoPublicProject M) (hR : D.NoPublicProject R)
      (hGoodMR : ∀ w∈K.frame.bag (some v), D.project (K.emb w)=M ∨ D.project (K.emb w)=R)
      (i j r : Fin 3) (hij : i≠j) (hir : i≠r) (hjr : j≠r)
      (hi : D.project (target i)=M) (hj : D.project (target j)=M)
      (hr : D.project (target r)=R) : False := by
    have hVR : D.project (K.emb v)=R := by
      rcases hGoodMR v (K.frame.bag_contains_vertex v) with hVM | hVR
      · let tri := triangleEmbedding H (target i) (target j) (K.emb v)
          (hTargetClique i j hij) (hPV i) (hPV j)
        have hTriX : ∀ k, tri k∈K.vertices := by
          intro k
          fin_cases k
          · exact hTargetX i
          · exact hTargetX j
          · exact K.image_mem v
        have hTriM : ∀ k, D.project (tri k)=M := by intro k; fin_cases k <;> assumption
        exact False.elim (D.no_monochromatic_triangle_roles J c₀ hconn K.vertices K.roots_subset
          (reserve_shorten (by omega) K.reserve) tri hTriX
          (triple_clique_family H _ _ _ (hTargetClique i j hij) (hPV i) (hPV j)) M hM hTriM)
      · exact hVR
    let major : Fin 2 → P ⊕ C := ![target i,target j]
    let minor : Fin 2 → P ⊕ C := ![target r,K.emb v]
    have hMajorInj : Function.Injective major := by
      intro a b he
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim ((hTargetClique i j hij).ne he)
      · exact False.elim ((hTargetClique i j hij).ne he.symm)
      · rfl
    have hMinorInj : Function.Injective minor := by
      intro a b he
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim ((hPV r).ne he)
      · exact False.elim ((hPV r).ne he.symm)
      · rfl
    have hMajorM : ∀ a, D.project (major a)=M := by intro a; fin_cases a <;> assumption
    have hMinorR : ∀ a, D.project (minor a)=R := by intro a; fin_cases a <;> assumption
    have hCrossEdges : ∀ a b, H.Adj (major a) (minor b) := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact hTargetClique i r hir
      · exact hPV i
      · exact hTargetClique j r hjr
      · exact hPV j
    have hCrossLo : 2≤D.width ⟨min M R,max M R⟩ := D.complete_bipartite_width
      major minor hMajorM hMinorR hMR hMajorInj hMinorInj hCrossEdges
    have hCrossHi := D.core_bag_cross_le_two J c₀ hconn K (by omega) M R hM hR v hGoodMR
    have hMM := D.early_diagonal_roles_le_one J c₀ hconn K.vertices K.roots_subset
      (reserve_shorten (by omega) K.reserve) (target i) (target j) (target r)
      (hTargetX i) (hTargetX j) (hTargetX r)
      (hTargetClique i j hij) (hTargetClique i r hir) (hTargetClique j r hjr) M hM hi hj
    have hRR := D.early_diagonal_roles_le_one J c₀ hconn K.vertices K.roots_subset
      (reserve_shorten (by omega) K.reserve) (target r) (K.emb v) (target i)
      (hTargetX r) (K.image_mem v) (hTargetX i)
      (hPV r) (hTargetClique i r hir).symm (hPV i).symm R hR hr hVR
    exact D.no_two_project_triangle J c₀ hconn M R hMR hM hR hMM hRR hCrossLo hCrossHi
      K.vertices K.roots_subset (reserve_shorten (by omega) K.reserve) target hTargetClique hTargetX
      (fun k => hGoodMR _ (hParentBag k))
  by_cases hAB : A=B
  · subst B
    exact D.no_monochromatic_triangle_roles J c₀ hconn K.vertices K.roots_subset
      (reserve_shorten (by omega) K.reserve) target hTargetX hTargetClique A hA
      (fun i => (hTargetProj i).elim id id)
  rcases three_two_colours (fun i => D.project (target i)) A B hTargetProj with
    hMonoA | hMonoB | ⟨i,j,r,hij,hir,hjr,hshape⟩
  · exact D.no_monochromatic_triangle_roles J c₀ hconn K.vertices K.roots_subset
      (reserve_shorten (by omega) K.reserve) target hTargetX hTargetClique A hA hMonoA
  · exact D.no_monochromatic_triangle_roles J c₀ hconn K.vertices K.roots_subset
      (reserve_shorten (by omega) K.reserve) target hTargetX hTargetClique B hB hMonoB
  · rcases hshape with ⟨hi,hj,hr⟩ | ⟨hi,hj,hr⟩
    · exact get A B hAB hA hB hGood i j r hij hir hjr hi hj hr
    · exact get B A (Ne.symm hAB) hB hA (fun w hw => (hGood w hw).symm) i j r hij hir hjr hi hj hr

end NormalizedSample
end FullQueue
