import FullQueue.PartialRealization
import FullQueue.ExtensionRule

namespace FullQueue.PartialRealization

variable {S T : Type} [Fintype S] [DecidableEq S] {k : Nat}
variable {F : RootedFrame k S} {G : SimpleGraph T} {Allowed : T → Prop}
variable {A roots : Finset T} (R : PartialRealization F G Allowed A)

def Realizes (tail : Nat) : Prop :=
  ∃ B : Finset T, ∃ f : S → T, A ⊆ B ∧ HasReserve k G roots tail B ∧
    Function.Injective f ∧ (∀ u v, F.graph.Adj u v → G.Adj (f u) (f v)) ∧
    (∀ v, Allowed (f v) ∧ f v ∈ B) ∧
    (∀ v ∈ R.assigned, f v = R.map v) ∧ (∀ v, v ∉ R.assigned → f v ∉ A)

theorem realizes_of_all_assigned (tail : Nat) (hall : ∀ v, v ∈ R.assigned)
    (hreserve : HasReserve k G roots tail A) : R.Realizes (roots := roots) tail := by
  refine ⟨A,R.map,Finset.Subset.refl _,hreserve,?_,?_,?_,?_,?_⟩
  · exact fun u v h => R.inj_on (hall u) (hall v) h
  · exact fun u v h => R.edges u (hall u) v (hall v) h
  · exact fun v => ⟨R.allowed v (hall v),R.image_in v (hall v)⟩
  · exact fun _ _ => rfl
  · exact fun v hv => False.elim (hv (hall v))

/-- Realize an arbitrary finite k-tree by following its actual earlier-parent
construction. Every choice consumes one pre-existing reserve step, while tail
steps are kept for later arguments. No universality premise is assumed. -/
theorem realize (fuel tail : Nat) (hk : 0 < k)
    (hRule : ExtensionRule k G roots Allowed tail)
    (hAvoid : ∀ x, Allowed x → x ∉ roots)
    (hRootsA : roots ⊆ A) (hReserve : HasReserve k G roots (fuel+tail) A)
    (hCount : (Finset.univ \ R.assigned).card ≤ fuel) :
    R.Realizes (roots := roots) tail := by
  classical
  induction fuel generalizing A with
  | zero =>
    have hall : ∀ v, v ∈ R.assigned := by
      intro v
      by_contra hv
      have hm : v ∈ (Finset.univ : Finset S) \ R.assigned := by simp [hv]
      have hp := Finset.card_pos.mpr ⟨v,hm⟩
      omega
    exact R.realizes_of_all_assigned tail hall (by simpa using hReserve)
  | succ fuel ih =>
    let remaining := (Finset.univ : Finset S) \ R.assigned
    by_cases hempty : remaining = ∅
    · have hall : ∀ v, v ∈ R.assigned := by
        intro v
        by_contra hv
        have hm : v ∈ remaining := by simp [remaining,hv]
        rw [hempty] at hm
        simp at hm
      apply R.realizes_of_all_assigned tail hall
      exact reserve_shorten (by omega) hReserve
    · have hnon : remaining.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨v,hvRem,hminRem⟩ := Finset.exists_min_image remaining F.rank hnon
      have hv : v ∉ R.assigned := (Finset.mem_sdiff.mp hvRem).2
      have hmin : ∀ u, u ∉ R.assigned → F.rank v ≤ F.rank u := by
        intro u hu
        exact hminRem u (by simp [remaining,hu])
      have hvRoot : v ∉ F.roots := fun h => hv (R.root_assigned h)
      have hparents := R.parents_assigned hv hmin
      let face := (F.parents v).image R.map
      have hFaceA : face ⊆ A := by
        intro x hx
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        exact R.image_in u (hparents hu)
      have hInjParents : Set.InjOn R.map (F.parents v) :=
        fun u hu w hw h => R.inj_on (hparents hu) (hparents hw) h
      have hFaceCard : face.card = k := by
        calc
          face.card = (F.parents v).card := Finset.card_image_iff.mpr hInjParents
          _ = k := F.parent_card v hvRoot
      have hFaceClique : G.IsClique face := by
        intro x hx y hy hne
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
        have hcl := F.parent_clique v hvRoot hu hw (fun h => hne (congrArg R.map h))
        exact R.edges u (hparents hu) w (hparents hw) hcl
      have hFaceAllowed : ∀ x ∈ face, Allowed x := by
        intro x hx
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        exact R.allowed u (hparents hu)
      have hFaceNe : face ≠ roots := by
        intro heq
        have hNonempty : face.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x,hx⟩ := hNonempty
        exact hAvoid x (hFaceAllowed x hx) (heq ▸ hx)
      have hRes : HasReserve k G roots (fuel+tail+1) A := by
        convert hReserve using 1 <;> omega
      obtain ⟨x,B,hfresh,hAllowed,hAdj,hAB,hxB,hNext⟩ :=
        hRule fuel A face hRes hRootsA hFaceA hFaceCard hFaceClique hFaceNe hFaceAllowed
      have hAdjParents : ∀ u ∈ F.parents v, G.Adj x (R.map u) := by
        intro u hu
        exact hAdj _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
      let R' := R.extend hv hmin x hfresh hAllowed hAdjParents B hAB hxB
      have hAssigned : R'.assigned = insert v R.assigned := by
        ext u
        simp [R',PartialRealization.extend]
      have hRemain : (Finset.univ \ R'.assigned) = remaining.erase v := by
        ext u
        simp [hAssigned,remaining,and_comm]
      have hCountNew : (Finset.univ \ R'.assigned).card ≤ fuel := by
        rw [hRemain,Finset.card_erase_of_mem hvRem]
        dsimp [remaining] at *
        omega
      obtain ⟨Bfinal,f,hBF,hFinalReserve,hInj,hEdges,hAllowedFinal,hAgree,hOutside⟩ :=
        ih (R := R') (hRootsA.trans hAB) hNext hCountNew
      refine ⟨Bfinal,f,hAB.trans hBF,hFinalReserve,hInj,hEdges,hAllowedFinal,?_,?_⟩
      · intro u hu
        have huNew : u ∈ R'.assigned := by rw [hAssigned]; exact Finset.mem_insert_of_mem hu
        have h1 := hAgree u huNew
        have h2 := R.extend_agrees hv hmin x hfresh hAllowed hAdjParents B hAB hxB u hu
        exact h1.trans h2
      · intro u hu
        by_cases huv : u = v
        · subst u
          have hvNew : v ∈ R'.assigned := by rw [hAssigned]; simp
          have hfx : f v = x := by
            have h := hAgree v hvNew
            simpa [R',PartialRealization.extend] using h
          intro hfA
          exact hfresh (hfx ▸ hfA)
        · have huNew : u ∉ R'.assigned := by simpa [hAssigned,huv] using hu
          intro hfA
          exact hOutside u huNew (hAB hfA)

end FullQueue.PartialRealization
