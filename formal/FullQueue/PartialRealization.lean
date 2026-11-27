import FullQueue.RootedFrame
import FullQueue.Reserve

namespace FullQueue

variable {S T : Type} {k : Nat}

structure PartialRealization (F : RootedFrame k S) (G : SimpleGraph T)
    (Allowed : T → Prop) (A : Finset T) where
  assigned : Finset S
  root_assigned : F.roots ⊆ assigned
  down_closed : ∀ u ∈ assigned, ∀ v, v ∉ assigned → F.rank u < F.rank v
  map : S → T
  inj_on : Set.InjOn map assigned
  edges : ∀ u ∈ assigned, ∀ v ∈ assigned, F.graph.Adj u v → G.Adj (map u) (map v)
  image_in : ∀ u ∈ assigned, map u ∈ A
  allowed : ∀ u ∈ assigned, Allowed (map u)

namespace PartialRealization

variable {F : RootedFrame k S} {G : SimpleGraph T} {Allowed : T → Prop} {A : Finset T}
variable (R : PartialRealization F G Allowed A)

theorem parents_assigned {v : S} (hv : v ∉ R.assigned)
    (hmin : ∀ u, u ∉ R.assigned → F.rank v ≤ F.rank u) : F.parents v ⊆ R.assigned := by
  intro u hu
  by_contra hun
  have h1 := hmin u hun
  have h2 := F.earlier v u hu
  omega

noncomputable def extend {v : S} (hv : v ∉ R.assigned)
    (hmin : ∀ u, u ∉ R.assigned → F.rank v ≤ F.rank u)
    (x : T) (hfresh : x ∉ A) (hxAllowed : Allowed x)
    (hadj : ∀ u ∈ F.parents v, G.Adj x (R.map u))
    (B : Finset T) (hAB : A ⊆ B) (hxB : x ∈ B) : PartialRealization F G Allowed B := by
  classical
  let f := Function.update R.map v x
  have hvRoot : v ∉ F.roots := fun h => hv (R.root_assigned h)
  refine {
    assigned := insert v R.assigned
    root_assigned := fun u hu => Finset.mem_insert_of_mem (R.root_assigned hu)
    down_closed := ?_
    map := f
    inj_on := ?_
    edges := ?_
    image_in := ?_
    allowed := ?_ }
  · intro u hu w hw
    have hwo : w ∉ R.assigned := fun h => hw (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hu with huv | hu
    · subst u
      have hle := hmin w hwo
      have hne : F.rank v ≠ F.rank w := by
        intro h
        have heq := F.rank_injective h
        exact hw (by simp [heq])
      omega
    · exact R.down_closed u hu w hwo
  · intro u hu w hw heq
    by_cases huv : u = v
    · subst u
      by_cases hwv : w = v
      · exact hwv.symm
      · have hwo : w ∈ R.assigned := (Finset.mem_insert.mp hw).resolve_left hwv
        have hmapw := R.image_in w hwo
        have hval : x = R.map w := by simpa [f,hwv] using heq
        exact False.elim (hfresh (hval.symm ▸ hmapw))
    · by_cases hwv : w = v
      · subst w
        have huo : u ∈ R.assigned := (Finset.mem_insert.mp hu).resolve_left huv
        have hmapu := R.image_in u huo
        have hval : R.map u = x := by simpa [f,huv] using heq
        exact False.elim (hfresh (hval ▸ hmapu))
      · have huo := (Finset.mem_insert.mp hu).resolve_left huv
        have hwo := (Finset.mem_insert.mp hw).resolve_left hwv
        apply R.inj_on huo hwo
        simpa [f,huv,hwv] using heq
  · intro u hu w hw huw
    by_cases huv : u = v
    · subst u
      have hwv : w ≠ v := huw.ne.symm
      have hwo := (Finset.mem_insert.mp hw).resolve_left hwv
      have hrank := R.down_closed w hwo v hv
      have hp := F.adjacent_older_parent huw.symm hvRoot hrank
      simpa [f,hwv] using hadj w hp
    · by_cases hwv : w = v
      · subst w
        have huo := (Finset.mem_insert.mp hu).resolve_left huv
        have hrank := R.down_closed u huo v hv
        have hp := F.adjacent_older_parent huw hvRoot hrank
        simpa [f,huv] using (hadj u hp).symm
      · have huo := (Finset.mem_insert.mp hu).resolve_left huv
        have hwo := (Finset.mem_insert.mp hw).resolve_left hwv
        simpa [f,huv,hwv] using R.edges u huo w hwo huw
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simpa [f] using hxB
    · have huv : u ≠ v := by intro h; exact hv (h ▸ hu)
      simpa [f,huv] using hAB (R.image_in u hu)
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simpa [f] using hxAllowed
    · have huv : u ≠ v := by intro h; exact hv (h ▸ hu)
      simpa [f,huv] using R.allowed u hu

theorem extend_agrees {v : S} (hv : v ∉ R.assigned)
    (hmin : ∀ u, u ∉ R.assigned → F.rank v ≤ F.rank u)
    (x : T) (hfresh : x ∉ A) (hxAllowed : Allowed x)
    (hadj : ∀ u ∈ F.parents v, G.Adj x (R.map u))
    (B : Finset T) (hAB : A ⊆ B) (hxB : x ∈ B) (u : S) (hu : u ∈ R.assigned) :
    (R.extend hv hmin x hfresh hxAllowed hadj B hAB hxB).map u = R.map u := by
  classical
  have huv : u ≠ v := by intro h; exact hv (h ▸ hu)
  simp [extend,huv]

end PartialRealization
end FullQueue
