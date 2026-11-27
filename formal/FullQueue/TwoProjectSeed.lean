import FullQueue.TwoProjectRule

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- Realize any finite 3-tree inside a heavy pair of private projects. -/
theorem frame_in_two_projects {S : Type} [Fintype S] [DecidableEq S]
    (F : RootedFrame 3 S) (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (A E : Nat) (hAE : A≠E) (hA : D.NoPublicProject A) (hE : D.NoPublicProject E)
    (hCross : 2 ≤ D.width ⟨min A E,max A E⟩)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (Fintype.card S+(max (J.size+1) 8+2)) X)
    (target : Fin 3 ↪ P ⊕ C)
    (hclique : ∀ i j, i≠j → H.Adj (target i) (target j))
    (hX : ∀ i, target i ∈ X) (hproj : ∀ i, D.project (target i)=A ∨ D.project (target i)=E) :
    ∃ f : S ↪ P ⊕ C, (∀ u v, F.graph.Adj u v → H.Adj (f u) (f v)) ∧
      ∀ v, D.project (f v)=A ∨ D.project (f v)=E := by
  classical
  let R := PartialRealization.startFromRoots F (G := H)
    (Allowed := fun v => D.project v=A ∨ D.project v=E) (by decide) target hclique hX hproj
  have hCount : (Finset.univ \ R.assigned).card ≤ Fintype.card S :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
  have hAvoid : ∀ v, (D.project v=A ∨ D.project v=E) → v ∉ D.publicRoots := by
    intro v hv
    exact hv.elim (D.project_avoids_roots A hA v) (D.project_avoids_roots E hE v)
  obtain ⟨_,f,_,_,hinj,hedges,hallowed,_,_⟩ :=
    R.realize (Fintype.card S) (max (J.size+1) 8+2) (by decide)
      (D.two_project_extension_rule J c₀ hconn A E hAE hA hE hCross)
      hAvoid hroots hreserve hCount
  exact ⟨⟨f,hinj⟩,hedges,fun v => (hallowed v).1⟩

/-- A two-project triangle with unit diagonals and crossing width exactly two
would realize the seed with all rainbows of length at most three. -/
theorem no_two_project_triangle (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (A E : Nat) (hAE : A≠E) (hA : D.NoPublicProject A) (hE : D.NoPublicProject E)
    (hAA : D.width ⟨A,A⟩ ≤ 1) (hEE : D.width ⟨E,E⟩ ≤ 1)
    (hCrossLo : 2 ≤ D.width ⟨min A E,max A E⟩)
    (hCrossHi : D.width ⟨min A E,max A E⟩ ≤ 2)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (J.size+(max (J.size+1) 8+2)) X)
    (target : Fin 3 ↪ P ⊕ C)
    (hclique : ∀ i j, i≠j → H.Adj (target i) (target j))
    (hX : ∀ i, target i ∈ X) (hproj : ∀ i, D.project (target i)=A ∨ D.project (target i)=E) : False := by
  classical
  letI : Fintype J.S := J.fintype
  obtain ⟨f,hedges,hf⟩ := D.frame_in_two_projects J.frame J c₀ hconn A E hAE hA hE hCrossLo
    X hroots (by simpa [FourSeed.size] using hreserve) target hclique hX hproj
  obtain ⟨es,hr,hlen⟩ := forced_rainbow_of_no_layout J.frame.graph (D.rolePos ∘ f) 3
    J.no_layout (D.rolePos_injective.comp f.injective)
  have hmapped := rainbow_map f D.rolePos es (fun {u v} h => hedges u v h) hr
  have hbound := D.two_project_rainbow_length_le A E hAE hAA hEE hCrossHi
    (es.map (fun e => (f e.1,f e.2))) hmapped (by
      intro e he
      obtain ⟨e',_,rfl⟩ := List.mem_map.mp he
      exact ⟨hf e'.1,hf e'.2⟩)
  simp only [List.length_map,hlen] at hbound
  omega

end FullQueue.NormalizedSample
