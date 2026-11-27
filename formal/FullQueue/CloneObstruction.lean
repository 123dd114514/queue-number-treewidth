import FullQueue.TrackLayout
import QueueAudit.NineNeighbors

namespace FullQueue

variable {V : Type} {G : SimpleGraph V}

def NeighborBound (T : TrackLayout G) (d : Nat) : Prop :=
  ∀ u : V, ∃ labels : Finset Nat, labels.card ≤ d ∧ ∀ v, G.Adj u v → T.track v ∈ labels

theorem force_three_in_fiber {V : Type} (xs : List V) (col : V → Nat)
    (labels : List Nat) (hcover : ∀ v ∈ xs, col v ∈ labels)
    (hlen : 2*labels.length < xs.length) :
    ∃ c ∈ labels, 3 ≤ (xs.filter (fun v => col v == c)).length := by
  classical
  apply Classical.byContradiction
  intro hn
  have hcap : ∀ c ∈ labels, (xs.filter (fun v => col v == c)).length ≤ 2 := by
    intro c hc
    have hnot : ¬ 3 ≤ (xs.filter (fun v => col v == c)).length := fun h => hn ⟨c,hc,h⟩
    omega
  have h := QueueAudit.covered_length_le_capacity xs col labels 2 hcover hcap
  omega

theorem clone_neighbor_obstruction (T : TrackLayout G) (d t : Nat)
    (roots apices : List V) (p₀ : V) (hp₀ : p₀ ∈ roots)
    (hrnd : roots.Nodup) (hand : apices.Nodup) (halen : apices.length=2*d+1)
    (hgain : d < roots.length+t)
    (hrootclique : ∀ p ∈ roots, ∀ q ∈ roots, p ≠ q → G.Adj p q)
    (hattach : ∀ a ∈ apices, ∀ p ∈ roots, G.Adj p a)
    (part : V → V → Prop)
    (hpart : ∀ a ∈ apices, ∀ v, part a v → G.Adj v a ∧ ∀ p ∈ roots, v ≠ p)
    (hneed : ∀ a ∈ apices, ∃ vs : List V, vs.length=t ∧
      (vs.map T.track).Nodup ∧ ∀ v ∈ vs, part a v) : ¬ NeighborBound T d := by
  classical
  intro hbound
  obtain ⟨labels₀,hlen₀,hcover₀⟩ := hbound p₀
  have hcover : ∀ a ∈ apices, T.track a ∈ labels₀.toList := by
    intro a ha
    exact Finset.mem_toList.mpr (hcover₀ a (hattach a ha p₀ hp₀))
  have hlen : 2*labels₀.toList.length < apices.length := by simp only [Finset.length_toList]; omega
  obtain ⟨c,_,hfiber⟩ := force_three_in_fiber apices T.track labels₀.toList hcover hlen
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,hxc,hyc,hzc⟩ :=
    QueueAudit.three_vertices_in_fiber apices T.track c hand hfiber
  have hposxy : T.pos x ≠ T.pos y := by intro h; exact hxy (T.pos_injective (hxc.trans hyc.symm) h)
  have hposxz : T.pos x ≠ T.pos z := by intro h; exact hxz (T.pos_injective (hxc.trans hzc.symm) h)
  have hposyz : T.pos y ≠ T.pos z := by intro h; exact hyz (T.pos_injective (hyc.trans hzc.symm) h)
  obtain ⟨l,a,r,hl,ha,hr,hla,har⟩ := QueueAudit.ordered_three T.pos x y z hposxy hposxz hposyz
  have hmem : ∀ b ∈ [x,y,z], b ∈ apices := by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h | h <;> subst b <;> assumption
  have hcolor : ∀ b ∈ [x,y,z], T.track b=c := by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h | h <;> subst b <;> assumption
  have hlA := hmem l hl
  have haA := hmem a ha
  have hrA := hmem r hr
  have hlcolor := (hcolor l hl).trans (hcolor a ha).symm
  have hrcolor := (hcolor r hr).trans (hcolor a ha).symm
  obtain ⟨vs,hvslen,hvsnd,hvs⟩ := hneed a haA
  have havoid : ∀ v ∈ vs, ∀ p ∈ roots, T.track v ≠ T.track p := by
    intro v hv p hp
    have hvpart := hpart a haA v (hvs v hv)
    exact QueueAudit.three_clone_exclusion T.toAudit p l a r v hlcolor hrcolor hla har
      (hattach l hlA p hp) (hattach r hrA p hp) hvpart.1 (hvpart.2 p hp)
  have hrootnd : (roots.map T.track).Nodup := by
    apply List.pairwise_map.mpr
    apply hrnd.imp_of_mem
    intro p q hp hq hne
    exact T.independent (hrootclique p hp q hq hne)
  let neighbors := roots.map T.track ++ vs.map T.track
  have hnd : neighbors.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨hrootnd,hvsnd,?_⟩
    intro u hu v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact Ne.symm (havoid w hw p hp)
  obtain ⟨labels,hlenLabels,hcoverLabels⟩ := hbound a
  have hsub : ∀ c ∈ neighbors, c ∈ labels.toList := by
    intro c hc
    apply Finset.mem_toList.mpr
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
      exact hcoverLabels p (hattach a haA p hp).symm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      exact hcoverLabels v (hpart a haA v (hvs v hv)).1.symm
  have hcount := QueueAudit.nodup_subset_length neighbors labels.toList hnd hsub
  have hlength : neighbors.length=roots.length+t := by simp [neighbors,hvslen]
  have hlabelsLength : labels.toList.length=labels.card := by simp
  omega

theorem needs_tracks_of_no_neighbor_bound (d : Nat)
    (h : ∀ T : TrackLayout G, ¬ NeighborBound T d) : NeedsTracks G (d+2) := by
  intro T labels hcover
  classical
  by_contra hn
  have hcard : labels.card ≤ d+1 := by omega
  apply h T
  intro u
  refine ⟨labels.erase (T.track u),?_,?_⟩
  · have he := Finset.card_erase_of_mem (hcover u)
    omega
  · intro v huv
    exact Finset.mem_erase.mpr ⟨(T.independent huv).symm,hcover v⟩

end FullQueue
