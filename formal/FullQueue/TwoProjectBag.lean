import FullQueue.CoreState
import FullQueue.AnyThirdProject
import FullQueue.PrivateRoleFamilies
import FullQueue.ThreeTwoColours
import FullQueue.FrameCliqueSupport

namespace FullQueue.RootedFrame

/-- If a two-colour triangle forces all its common neighbours into the same
two colours, a rooted 3-tree whose roots avoid those colours has no such bag.
The descent follows actual earlier parents, including the artificial root bag. -/
theorem no_two_project_bag {V : Type} (F : FullQueue.RootedFrame 3 V)
    (col : V → Nat) (A B : Nat)
    (hRoots : ∀ v∈F.roots, col v≠A ∧ col v≠B)
    (hExt : ∀ S : Finset V, S.card=3 → F.graph.IsClique S →
      (∀ u∈S, col u=A ∨ col u=B) → ∀ w, (∀ u∈S, F.graph.Adj w u) → col w=A ∨ col w=B)
    (v : V) (hGood : ∀ w∈F.bag (some v), col w=A ∨ col w=B) : False := by
  classical
  have descent : ∀ n, ∀ v, F.rank v=n →
      (∀ w∈F.bag (some v), col w=A ∨ col w=B) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hvn hGood
      have hv : v∉F.roots := by
        intro hv
        exact (hGood v (F.bag_contains_vertex v)).elim (hRoots v hv).1 (hRoots v hv).2
      have hFaceGood : ∀ u∈F.parents v, col u=A ∨ col u=B := by
        intro u hu
        apply hGood u
        simp [bag,hv,hu]
      obtain ⟨t,hcover,hTip⟩ := F.clique_bag (F.parents v) (F.parent_clique v hv)
      cases t with
      | none =>
        obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(F.parents v).card by rw [F.parent_card v hv]; decide)
        have huRoot : u∈F.roots := hcover hu
        exact (hFaceGood u hu).elim (hRoots u huRoot).1 (hRoots u huRoot).2
      | some p =>
        have hp := hTip p rfl
        have hlt := F.earlier v p hp.1
        have hParentGood : ∀ w∈F.bag (some p), col w=A ∨ col w=B := by
          intro w hw
          by_cases hwFace : w∈F.parents v
          · exact hFaceGood w hwFace
          · apply hExt (F.parents v) (F.parent_card v hv) (F.parent_clique v hv) hFaceGood w
            intro u hu
            exact (F.nonroot_bag_clique p hp.2).isClique hw (hcover hu)
              (fun he => hwFace (he.symm ▸ hu))
        exact ih (F.rank p) (by omega) p rfl hParentGood
  exact descent (F.rank v) v rfl hGood

end FullQueue.RootedFrame

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem two_project_common_neighbor (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8) X)
    (A B : Nat) (hA : D.NoPublicProject A) (hB : D.NoPublicProject B)
    (hCross : 3≤D.width ⟨min A B,max A B⟩)
    (u : Fin 3 ↪ P ⊕ C) (hX : ∀ i, u i∈X)
    (hClique : ∀ i j, i≠j → H.Adj (u i) (u j))
    (hAllowed : ∀ i, D.project (u i)=A ∨ D.project (u i)=B)
    (w : P ⊕ C) (hw : ∀ i, H.Adj w (u i)) : D.project w=A ∨ D.project w=B := by
  classical
  by_contra hn
  have hwA : D.project w≠A := fun he => hn (Or.inl he)
  have hwB : D.project w≠B := fun he => hn (Or.inr he)
  by_cases hAB : A=B
  · subst B
    exact D.no_monochromatic_triangle_roles J c₀ hconn X hroots hreserve u hX hClique A hA
      (fun i => (hAllowed i).elim id id)
  have get (M R : Nat) (hM : D.NoPublicProject M) (hR : D.NoPublicProject R)
      (hMR : M≠R)
      (hwm : D.project w≠M) (hwr : D.project w≠R)
      (hwCross : 3≤D.width ⟨min M R,max M R⟩)
      (i j r : Fin 3) (hij : i≠j)
      (hi : D.project (u i)=M) (hj : D.project (u j)=M) (hr : D.project (u r)=R) : False := by
    have hDiag : 1≤D.width ⟨M,M⟩ := by
      simpa only [hi,hj,Nat.min_self,Nat.max_self] using D.edge_positive_width (hClique i j hij)
    have hMW : 1≤D.width ⟨min M (D.project w),max M (D.project w)⟩ := by
      simpa only [hi] using D.edge_positive_width (hw i).symm
    have hRW : 1≤D.width ⟨min R (D.project w),max R (D.project w)⟩ := by
      simpa only [hr] using D.edge_positive_width (hw r).symm
    exact D.third_project_barrier_any_project M R (D.project w) 3 1 hMR hwm hwr hM hR
      hwCross hDiag hMW hRW (by decide) (by decide)
  rcases three_two_colours (fun i => D.project (u i)) A B hAllowed with
    hMonoA | hMonoB | ⟨i,j,r,hij,hir,hjr,hshape⟩
  · exact D.no_monochromatic_triangle_roles J c₀ hconn X hroots hreserve u hX hClique A hA hMonoA
  · exact D.no_monochromatic_triangle_roles J c₀ hconn X hroots hreserve u hX hClique B hB hMonoB
  · rcases hshape with ⟨hi,hj,hr⟩ | ⟨hi,hj,hr⟩
    · exact get A B hA hB hAB hwA hwB hCross i j r hij hi hj hr
    · exact get B A hB hA (Ne.symm hAB) hwB hwA (by simpa only [Nat.min_comm B A,Nat.max_comm B A] using hCross)
        i j r hij hi hj hr

/-- Every early induced core bag supported in two private projects has global
cross width at most two. The predecessor's fourth project may be public. -/
theorem core_bag_cross_le_two (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : max (J.size+1) 8≤depth)
    (A B : Nat) (hA : D.NoPublicProject A) (hB : D.NoPublicProject B)
    (v : K.V) (hGood : ∀ w∈K.frame.bag (some v), D.project (K.emb w)=A ∨ D.project (K.emb w)=B) :
    D.width ⟨min A B,max A B⟩≤2 := by
  classical
  letI := K.fintype
  by_contra hn
  have hHeavy : 3≤D.width ⟨min A B,max A B⟩ := by omega
  apply K.frame.no_two_project_bag (D.project ∘ K.emb) A B ?_ ?_ v hGood
  · intro w hw
    have hm : K.emb w∈D.publicRoots := K.root_image_mem w hw
    obtain ⟨c,_,he⟩ := Finset.mem_map.mp hm
    change Sum.inr c=K.emb w at he
    change D.project (K.emb w)≠A ∧ D.project (K.emb w)≠B
    rw [← he]
    exact ⟨hA c,hB c⟩
  · intro S hcard hClique hAllowed w hw
    obtain ⟨raw,hraw,hrawS,_,_⟩ := sorted_finset S K.frame.rank
      (fun u _ v _ he => K.frame.rank_injective he)
    let cast : Fin 3 ↪ Fin S.card := ⟨Fin.castLE (by omega),Fin.castLE_injective (by omega)⟩
    let u : Fin 3 ↪ P ⊕ C := {
      toFun := fun i => K.emb (raw (cast i))
      inj' := fun _ _ he => cast.injective (hraw (K.emb.injective he)) }
    have hAdj : ∀ i j, i≠j → H.Adj (u i) (u j) := by
      intro i j hij
      apply K.emb.map_rel_iff'.mpr
      exact hClique (hrawS _) (hrawS _) (fun he => hij (cast.injective (hraw he)))
    exact D.two_project_common_neighbor J c₀ hconn K.vertices K.roots_subset
      (reserve_shorten hdepth K.reserve) A B hA hB hHeavy u
      (fun i => K.image_mem _) hAdj (fun i => hAllowed _ (hrawS _)) (K.emb w)
      (fun i => K.emb.map_rel_iff'.mpr (hw _ (hrawS _)))

end FullQueue.NormalizedSample
