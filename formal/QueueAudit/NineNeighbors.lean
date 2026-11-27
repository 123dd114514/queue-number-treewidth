import QueueAudit.TrackCore

namespace QueueAudit

theorem nodup_subset_length (xs ys : List Nat) (hx : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hn := List.nodup_cons.mp hx
    have ha : a ∈ ys := hsub a (by simp)
    have hrest : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have hba : b ≠ a := by intro h; subst b; exact hn.1 hb
      exact (List.mem_erase_of_ne hba).mpr (hsub b (by simp [hb]))
    have hh := ih (ys.erase a) hn.2 hrest
    have he := List.length_erase_of_mem ha
    simp only [List.length_cons]
    have hy : 0 < ys.length := by
      cases ys with
      | nil => simp at ha
      | cons _ _ => simp
    omega

theorem ordered_three {V : Type} (pos : V → Nat) (x y z : V)
    (hxy : pos x ≠ pos y) (hxz : pos x ≠ pos z) (hyz : pos y ≠ pos z) :
    ∃ l a r, l ∈ [x,y,z] ∧ a ∈ [x,y,z] ∧ r ∈ [x,y,z] ∧
      pos l < pos a ∧ pos a < pos r := by
  have hs : (pos x < pos y ∧ pos y < pos z) ∨
      (pos x < pos z ∧ pos z < pos y) ∨
      (pos y < pos x ∧ pos x < pos z) ∨
      (pos y < pos z ∧ pos z < pos x) ∨
      (pos z < pos x ∧ pos x < pos y) ∨
      (pos z < pos y ∧ pos y < pos x) := by omega
  rcases hs with h | h | h | h | h | h
  · exact ⟨x,y,z, by simp, by simp, by simp, h⟩
  · exact ⟨x,z,y, by simp, by simp, by simp, h⟩
  · exact ⟨y,x,z, by simp, by simp, by simp, h⟩
  · exact ⟨y,z,x, by simp, by simp, by simp, h⟩
  · exact ⟨z,x,y, by simp, by simp, by simp, h⟩
  · exact ⟨z,y,x, by simp, by simp, by simp, h⟩

/-!
This is the complete nine-neighbour obstruction in T21 in an abstract graph.
The six-track input for each attached graph is an EXPLICIT PREMISE (hsix).
It is not an axiom and the published six-track theorem is not formalized here.
The construction of the concrete 1006-vertex 3-tree is also not encoded here.
-/
theorem nine_neighbor_obstruction {V : Type} (T : TrackLayout V)
    (p₀ p₁ p₂ : V) (apices : List V) (part : V → V → Prop)
    (hapices : apices.length = 17) (hnd : apices.Nodup)
    (hroot : T.Adj p₀ p₁ ∧ T.Adj p₀ p₂ ∧ T.Adj p₁ p₂)
    (hattach : ∀ a ∈ apices, T.Adj p₀ a ∧ T.Adj p₁ a ∧ T.Adj p₂ a)
    (hpart : ∀ a ∈ apices, ∀ v, part a v →
      T.Adj v a ∧ v ≠ p₀ ∧ v ≠ p₁ ∧ v ≠ p₂)
    (hsix : ∀ a ∈ apices, ∃ vs : List V, vs.length = 6 ∧
      (vs.map T.track).Nodup ∧ ∀ v ∈ vs, part a v)
    (hdegree : ∀ u : V, ∃ labels : List Nat,
      labels.length ≤ 8 ∧ NeighborCover T (T.track u) labels) : False := by
  obtain ⟨labels₀, hl₀, hc₀⟩ := hdegree p₀
  have hcover : ∀ a ∈ apices, T.track a ∈ labels₀ := by
    intro a ha
    exact hc₀ p₀ a (hattach a ha).1 rfl
  obtain ⟨c, _, hfiber⟩ := seventeen_force_three apices T.track labels₀ hapices hl₀ hcover
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,hxc,hyc,hzc⟩ :=
    three_vertices_in_fiber apices T.track c hnd hfiber
  have hpXY : T.pos x ≠ T.pos y := by
    intro h; exact hxy (T.pos_injective (hxc.trans hyc.symm) h)
  have hpXZ : T.pos x ≠ T.pos z := by
    intro h; exact hxz (T.pos_injective (hxc.trans hzc.symm) h)
  have hpYZ : T.pos y ≠ T.pos z := by
    intro h; exact hyz (T.pos_injective (hyc.trans hzc.symm) h)
  obtain ⟨l,a,r,hl,ha,hr,hla,har⟩ := ordered_three T.pos x y z hpXY hpXZ hpYZ
  have hmem : ∀ b ∈ [x,y,z], b ∈ apices := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h <;> subst b <;> assumption
  have hcolor : ∀ b ∈ [x,y,z], T.track b = c := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h <;> subst b <;> assumption
  have hlA := hmem l hl
  have haA := hmem a ha
  have hrA := hmem r hr
  have htrackLA := (hcolor l hl).trans (hcolor a ha).symm
  have htrackRA := (hcolor r hr).trans (hcolor a ha).symm
  obtain ⟨vs, hvlen, hvnd, hvpart⟩ := hsix a haA
  have hvroot : ∀ v ∈ vs,
      T.track v ≠ T.track p₀ ∧ T.track v ≠ T.track p₁ ∧ T.track v ≠ T.track p₂ := by
    intro v hv
    have hp := hpart a haA v (hvpart v hv)
    have hlattach := hattach l hlA
    have hrattach := hattach r hrA
    exact ⟨
      three_clone_exclusion T p₀ l a r v htrackLA htrackRA hla har
        hlattach.1 hrattach.1 hp.1 hp.2.1,
      three_clone_exclusion T p₁ l a r v htrackLA htrackRA hla har
        hlattach.2.1 hrattach.2.1 hp.1 hp.2.2.1,
      three_clone_exclusion T p₂ l a r v htrackLA htrackRA hla har
        hlattach.2.2 hrattach.2.2 hp.1 hp.2.2.2⟩
  let nine := [T.track p₀, T.track p₁, T.track p₂] ++ vs.map T.track
  have hnine : nine.Nodup := by
    change List.Pairwise (fun x y : Nat => x ≠ y)
      ([T.track p₀, T.track p₁, T.track p₂] ++ vs.map T.track)
    apply List.pairwise_append.mpr
    refine ⟨?_, hvnd, ?_⟩
    · have h01 := T.independent hroot.1
      have h02 := T.independent hroot.2.1
      have h12 := T.independent hroot.2.2
      simp [List.pairwise_cons, h01, h02, h12]
    · intro t ht s hs
      obtain ⟨v, hv, heq⟩ := List.mem_map.mp hs
      subst s
      have hvr := hvroot v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ht | ht | ht <;> subst t
      · exact Ne.symm hvr.1
      · exact Ne.symm hvr.2.1
      · exact Ne.symm hvr.2.2
  obtain ⟨labelsA, hlenA, hcoverA⟩ := hdegree a
  have hsub : ∀ t ∈ nine, t ∈ labelsA := by
    intro t ht
    simp only [nine, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (ht | ht | ht) | ht
    · subst t; exact hcoverA a p₀ (T.symm (hattach a haA).1) rfl
    · subst t; exact hcoverA a p₁ (T.symm (hattach a haA).2.1) rfl
    · subst t; exact hcoverA a p₂ (T.symm (hattach a haA).2.2) rfl
    · obtain ⟨v, hv, heq⟩ := List.mem_map.mp ht
      subst t
      exact hcoverA a v (T.symm (hpart a haA v (hvpart v hv)).1) rfl
  have hlength := nodup_subset_length nine labelsA hnine hsub
  have hnineLen : nine.length = 9 := by simp [nine, hvlen]
  omega

end QueueAudit
