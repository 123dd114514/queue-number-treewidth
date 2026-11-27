import FullQueue.DoubleLayerClosure
import FullQueue.ThreeTwoColours
import FullQueue.TwoProjectRainbow

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem two_project_batch (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X B : Finset (P ⊕ C)) (hXB : X ⊆ B) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8+2) B)
    (A E : Nat) (hAE : A≠E) (hCross : 2 ≤ D.width ⟨min A E,max A E⟩)
    (verts : Fin 3 → P) (hverts : Function.Injective verts)
    (hVertsX : ∀ i, Sum.inl (verts i) ∈ X)
    (hVertsClique : ∀ i j, i≠j → H.Adj (Sum.inl (verts i)) (Sum.inl (verts j)))
    (hVertsProj : ∀ i, D.project (Sum.inl (verts i))=A ∨ D.project (Sum.inl (verts i))=E)
    (children : Fin 49 → P) (hchildren : Function.Injective children)
    (hChildB : ∀ i, Sum.inl (children i) ∈ B) (hfresh : ∀ i, Sum.inl (children i) ∉ X)
    (hadj : ∀ i j, H.Adj (Sum.inl (children i)) (Sum.inl (verts j))) :
    ∃ i, D.project (Sum.inl (children i))=A ∨ D.project (Sum.inl (children i))=E := by
  classical
  have get (M R : Nat) (hne : M≠R) (hw : 2 ≤ D.width ⟨min M R,max M R⟩)
      (i j r : Fin 3) (hij : i≠j) (hir : i≠r) (hjr : j≠r)
      (hi : D.project (Sum.inl (verts i))=M)
      (hj : D.project (Sum.inl (verts j))=M)
      (hr : D.project (Sum.inl (verts r))=R) :
      ∃ a, D.project (Sum.inl (children a))=R := by
    let pair : Fin 2 → P := ![verts i,verts j]
    have hpair : Function.Injective pair := by
      intro a b he
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hij (hverts he))
      · exact False.elim (hij (hverts he.symm))
      · rfl
    have hPairX : ∀ a, Sum.inl (pair a) ∈ X := by intro a; fin_cases a <;> exact hVertsX _
    have hPairM : ∀ a, D.project (Sum.inl (pair a))=M := by intro a; fin_cases a <;> assumption
    have hpr : ∀ a, H.Adj (Sum.inl (pair a)) (Sum.inl (verts r)) := by
      intro a
      fin_cases a
      · exact hVertsClique i r hir
      · exact hVertsClique j r hjr
    have hfan : ∀ a b, H.Adj (Sum.inl (pair a)) (Sum.inl (children b)) := by
      intro a b
      fin_cases a <;> exact (hadj b _).symm
    exact D.double_layer_batch_hits_minor J c₀ hconn X B hXB hroots hreserve M R hne
      pair (verts r) children hpair hchildren hPairX (hVertsX r) hChildB hfresh hPairM hr
      (hVertsClique i j hij) hpr hfan (fun b => (hadj b r).symm) hw
  rcases three_two_colours (fun i => D.project (Sum.inl (verts i))) A E hVertsProj with
    hMonoA | hMonoE | ⟨i,j,r,hij,hir,hjr,hshape⟩
  · exact False.elim (D.no_monochromatic_triangle J c₀ hconn B (hroots.trans hXB)
      (reserve_shorten (by omega) hreserve) verts hverts (fun i => hXB (hVertsX i))
      hVertsClique A hMonoA)
  · exact False.elim (D.no_monochromatic_triangle J c₀ hconn B (hroots.trans hXB)
      (reserve_shorten (by omega) hreserve) verts hverts (fun i => hXB (hVertsX i))
      hVertsClique E hMonoE)
  · rcases hshape with ⟨hi,hj,hr⟩ | ⟨hi,hj,hr⟩
    · obtain ⟨a,ha⟩ := get A E hAE hCross i j r hij hir hjr hi hj hr
      exact ⟨a,Or.inr ha⟩
    · have hw : 2 ≤ D.width ⟨min E A,max E A⟩ := by
        simpa only [Nat.min_comm E A,Nat.max_comm E A] using hCross
      obtain ⟨a,ha⟩ := get E A hAE.symm hw i j r hij hir hjr hi hj hr
      exact ⟨a,Or.inl ha⟩

theorem two_project_extension_rule (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (A E : Nat) (hAE : A≠E) (hA : D.NoPublicProject A) (hE : D.NoPublicProject E)
    (hCross : 2 ≤ D.width ⟨min A E,max A E⟩) :
    ExtensionRule 3 H D.publicRoots (fun v => D.project v=A ∨ D.project v=E)
      (max (J.size+1) 8+2) := by
  classical
  intro fuel X S hreserve hroots hSX hcard hclique hne hAllowed
  obtain ⟨children,B,hinj,hfresh,hadj,hXB,hChildB,hNext⟩ :=
    reserve_step (depth := fuel+(max (J.size+1) 8+2)) hreserve S hSX hcard hclique hne
  have hpublic : ∀ c : C, Sum.inr c ∈ X := fun c => hroots (by simp [publicRoots])
  obtain ⟨priv,hpriv,heq⟩ := fresh_children_private X hpublic children hinj hfresh
  obtain ⟨raw,hraw,hrawS,_,_⟩ := sorted_finset S D.rolePos
    (fun u _ v _ he => D.rolePos_injective he)
  let cast : Fin 3 → Fin S.card := Fin.castLE (by omega)
  have hCast : Function.Injective cast := Fin.castLE_injective (by omega)
  have hRawPrivate : ∀ i : Fin 3, ∃ p : P, raw (cast i)=Sum.inl p := by
    intro i
    cases he : raw (cast i) with
    | inl p => exact ⟨p,rfl⟩
    | inr c =>
      have hh := hAllowed _ (hrawS (cast i))
      rw [he] at hh
      exact False.elim (hh.elim (hA c) (hE c))
  let verts : Fin 3 → P := fun i => Classical.choose (hRawPrivate i)
  have hVertsEq : ∀ i, raw (cast i)=Sum.inl (verts i) := fun i => Classical.choose_spec (hRawPrivate i)
  have hVerts : Function.Injective verts := by
    intro i j he
    apply hCast
    apply hraw
    rw [hVertsEq i,hVertsEq j,he]
  have hVertsS : ∀ i, Sum.inl (verts i) ∈ S := by intro i; rw [← hVertsEq i]; exact hrawS _
  have hVertsX : ∀ i, Sum.inl (verts i) ∈ X := fun i => hSX (hVertsS i)
  have hVertsClique : ∀ i j, i≠j → H.Adj (Sum.inl (verts i)) (Sum.inl (verts j)) := by
    intro i j hij
    exact hclique (hVertsS i) (hVertsS j) (fun he => hij (hVerts (Sum.inl.inj he)))
  have hPrivB : ∀ i, Sum.inl (priv i) ∈ B := by intro i; simpa only [heq i] using hChildB i
  have hPrivFresh : ∀ i, Sum.inl (priv i) ∉ X := by intro i; simpa only [heq i] using hfresh i
  have hAdj : ∀ i j, H.Adj (Sum.inl (priv i)) (Sum.inl (verts j)) := by
    intro i j
    rw [← heq i]
    exact hadj i _ (hVertsS j)
  obtain ⟨i,hi⟩ := D.two_project_batch J c₀ hconn X B hXB hroots
    (reserve_shorten (by omega) hNext) A E hAE hCross verts hVerts hVertsX hVertsClique
    (fun i => hAllowed _ (hVertsS i)) priv hpriv hPrivB hPrivFresh hAdj
  exact ⟨children i,B,hfresh i,by simpa only [heq i] using hi,hadj i,hXB,hChildB i,hNext⟩

end FullQueue.NormalizedSample
