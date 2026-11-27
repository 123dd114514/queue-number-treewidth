import FullQueue.NoHeavyQuad
import FullQueue.TrackFromWeights

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem private_core_clique_pair_unit (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget J+10≤depth)
    (u : Fin 4 ↪ P) (hX : ∀ i, Sum.inl (u i)∈K.vertices)
    (hClique : ∀ i j, i≠j → H.Adj (Sum.inl (u i)) (Sum.inl (u j)))
    (a b : Fin 4) (hab : a≠b) :
    D.width ⟨min (D.project (Sum.inl (u a))) (D.project (Sum.inl (u b))),
      max (D.project (Sum.inl (u a))) (D.project (Sum.inl (u b)))⟩≤1 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hHeavy : 2≤D.width ⟨min (D.project (Sum.inl (u a))) (D.project (Sum.inl (u b))),
      max (D.project (Sum.inl (u a))) (D.project (Sum.inl (u b)))⟩ := by omega
  have hProjInj : Function.Injective (fun i => D.project (Sum.inl (u i))) := by
    intro i j he
    apply Classical.byContradiction
    intro hij
    exact D.core_private_edge_separates J c₀ hconn K (by omega) (u i) (u j) (hX i) (hX j) (hClique i j hij) he
  obtain ⟨σ,hσ⟩ := sorted_family u (fun p => D.project (Sum.inl p)) hProjInj
  let K₀ := K.shorten hdepth
  let Q : OrderedCoreQuad D K₀ := {
    vertex := fun i => u (σ i)
    ordered := hσ
    image := fun i => hX (σ i)
    clique := fun i j hij => hClique _ _ (σ.injective.ne hij) }
  have hHeavyQ : 2≤D.width ⟨min (Q.layer (σ.symm a)) (Q.layer (σ.symm b)),
      max (Q.layer (σ.symm a)) (Q.layer (σ.symm b))⟩ := by
    simpa only [OrderedCoreQuad.layer,Q,Equiv.apply_symm_apply] using hHeavy
  exact D.no_heavy_ordered_core_quad (depth := independenceBaseBudget J+3) J c₀ hconn K₀
    (le_refl _) Q (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab) hHeavyQ

/-- Every private finite 3-tree with the nine-neighbour obstruction contradicts
the assumed four-queue layout. All normalization inputs are now proved. -/
theorem no_four_queue_private_frame {S : Type} [Fintype S] (F : RootedFrame 3 S)
    (hex : ∃ a, a∉F.roots) (hbad : ∀ T : TrackLayout F.graph, ¬ NeighborBound T 8)
    (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget J+10≤depth)
    (f : S ↪ P) (hfX : ∀ v, Sum.inl (f v)∈K.vertices)
    (hEdges : ∀ {u v}, F.graph.Adj u v → H.Adj (Sum.inl (f u)) (Sum.inl (f v))) : False := by
  classical
  let ff : S ↪ P ⊕ C := f.trans Function.Embedding.inl
  have hIndependent : ∀ {u v}, F.graph.Adj u v → D.project (ff u)≠D.project (ff v) := by
    intro u v huv
    exact D.core_private_edge_separates J c₀ hconn K (by omega) (f u) (f v) (hfX u) (hfX v) (hEdges huv)
  have hUnit : ∀ {u v}, F.graph.Adj u v →
      D.width ⟨min (D.project (ff u)) (D.project (ff v)),max (D.project (ff u)) (D.project (ff v))⟩≤1 := by
    intro u v huv
    obtain ⟨S₄,hS,huS,hvS⟩ := F.edge_full_clique hex huv
    let e : {w // w∈S₄} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hS.card_eq)
    let p : Fin 4 ↪ S := {
      toFun := fun i => (e.symm i).val
      inj' := fun _ _ he => e.symm.injective (Subtype.ext he) }
    have hpMem : ∀ i, p i∈S₄ := fun i => (e.symm i).property
    let a : Fin 4 := e ⟨u,huS⟩
    let b : Fin 4 := e ⟨v,hvS⟩
    have hpa : p a=u := congrArg Subtype.val (e.symm_apply_apply ⟨u,huS⟩)
    have hpb : p b=v := congrArg Subtype.val (e.symm_apply_apply ⟨v,hvS⟩)
    have hab : a≠b := by intro he; apply huv.ne; rw [← hpa,← hpb,he]
    let actual := p.trans f
    have hActualClique : ∀ i j, i≠j → H.Adj (Sum.inl (actual i)) (Sum.inl (actual j)) := by
      intro i j hij
      exact hEdges (hS.isClique (hpMem i) (hpMem j) (p.injective.ne hij))
    have hh := D.private_core_clique_pair_unit J c₀ hconn K hdepth actual
      (fun i => hfX _) hActualClique a b hab
    simpa only [actual,Function.Embedding.trans_apply,hpa,hpb] using hh
  let T := D.trackLayoutOfUnit F.graph ff hEdges hIndependent hUnit
  have hb : NeighborBound T 8 := D.trackLayoutOfUnit_neighbor_bound F.graph ff hEdges hIndependent hUnit
    (fun v => D.private_project (f v)) (by decide)
  exact hbad T hb

end FullQueue.NormalizedSample
