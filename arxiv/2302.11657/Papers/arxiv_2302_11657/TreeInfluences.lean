module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.Defs
public import Papers.arxiv_2302_11657.TreeGibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Broadcasting with Random Matrices: Tree Recursions and Pairwise Influences

Formalization of Section 3 (`sec:TreeRecurInf`) of Efthymiou and Zampetakis,
*"Broadcasting with Random Matrices"* (`arXiv:2302.11657v1`): pinned Gibbs marginals, root
marginal ratios $R_r^{K, \tau}$, tree recursions $F_\Delta$ and $H_\Delta$, edge influences
$\Gamma_e$ and signed edge influences $\widehat{\Gamma}_e$, the gradient supremum identity
(`cl:WhatIsGamma`, `\eqref{eq:whatisgamma}`), and the pairwise conditional total-variation
influence bound (`thrm:PairwiseInfluenceBound`).

## Main declarations

- `Papers.arxiv_2302_11657.condPinnedSpinGlassMeasure`: conditional Gibbs distribution
  $\mu(\cdot \mid K, \tau)$ given a pinned spin configuration $\tau$ on $K \subseteq V$.
- `Papers.arxiv_2302_11657.rootMarginalRatio`: ratio $R_r^{K, \tau} = \mu_r(+1 \mid K, \tau) /
  \mu_r(-1 \mid K, \tau)$ in $\mathbb{R}_{\ge 0}^\infty$ (`\eqref{eq:DefOfR}`).
- `Papers.arxiv_2302_11657.treeRatioRecursionF`,
  `Papers.arxiv_2302_11657.treeLogRatioRecursionH`: belief-propagation ratio and log-ratio
  recursion operators $F_\Delta$ and $H_\Delta$.
- `Papers.arxiv_2302_11657.rootMarginalRatio_eq_treeRatioRecursionF`,
  `Papers.arxiv_2302_11657.log_rootMarginalRatio_eq_treeLogRatioRecursionH`: exact tree
  marginal ratio and log-ratio recursions at any unpinned vertex $r \notin K$.
- `Papers.arxiv_2302_11657.edgeInfluence`, `Papers.arxiv_2302_11657.signedEdgeInfluence`,
  `Papers.arxiv_2302_11657.abs_signedEdgeInfluence`: unsigned influence $\Gamma_e$ and signed
  influence $\widehat{\Gamma}_e$.
- `Papers.arxiv_2302_11657.sup_abs_deriv_logMobiusStep_eq_edgeInfluence`,
  `Papers.arxiv_2302_11657.sup_abs_partialDeriv_treeLogRatioRecursionH`: gradient supremum
  identity (`cl:WhatIsGamma`, `\eqref{eq:whatisgamma}`).

## Source correspondence

In Efthymiou & Zampetakis (`arXiv:2302.11657v1`), Section 3 (`sec:TreeRecurInf`):
- `\eqref{eq:DefOfR}` and tree recursions $F_\Delta$, $H_\Delta$: `condPinnedSpinGlassMeasure`,
  `rootMarginalRatio`, `treeRatioRecursionF`, `treeLogRatioRecursionH`,
  `rootMarginalRatio_eq_treeRatioRecursionF`, `log_rootMarginalRatio_eq_treeLogRatioRecursionH`.
- `\eqref{def:OfGammae}` and `cl:WhatIsGamma` (`\eqref{eq:whatisgamma}`): `edgeInfluence`,
  `sup_abs_deriv_logMobiusStep_eq_edgeInfluence`, `sup_abs_partialDeriv_treeLogRatioRecursionH`.
- `\eqref{eq:defSignedGamma}` and `\eqref{eq:SignedVsNormalGamma}`: `signedEdgeInfluence`,
  `abs_signedEdgeInfluence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11657

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Pinned Gibbs marginals and root-ratio recursions -/

section TreeRecursions

/-- Pinned event `∀ v : K, σ v.1 = τ v` on configurations `σ : V → Bool`. -/
def pinnedEvent {V : Type*} (K : Finset V) (τ : K → Bool) : Set (V → Bool) :=
  {σ : V → Bool | ∀ v : K, σ v.1 = τ v}

/-- Measurability of `pinnedEvent K τ`. -/
theorem measurableSet_pinnedEvent {V : Type*} [Finite V] (K : Finset V) (τ : K → Bool) :
    MeasurableSet (pinnedEvent K τ) := by
  have heq : pinnedEvent K τ = ⋂ v : K, {σ : V → Bool | σ v.1 = τ v} := by
    ext σ; simp [pinnedEvent]
  rw [heq]
  exact MeasurableSet.iInter fun v ↦
    @measurable_pi_apply V (fun _ ↦ Bool) _ v.1 {τ v} (measurableSet_singleton (τ v))

/-- Unnormalized pinned Boltzmann partition sum on a finite graph `G`. -/
noncomputable def pinnedSpinGlassWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool) : ℝ :=
  let _ := Classical.decEq V
  ∑ σ : V → Bool, if ∀ v : K, σ v.1 = τ v then spinGlassIndWeight G J β σ else 0

/-- Definitional unfolding of `pinnedSpinGlassWeight`. -/
theorem pinnedSpinGlassWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (K : Finset V) (τ : K → Bool) :
    pinnedSpinGlassWeight G J β K τ =
      let _ := Classical.decEq V
      ∑ σ : V → Bool, if ∀ v : K, σ v.1 = τ v then spinGlassIndWeight G J β σ else 0 := rfl

/-- Strictly positive unnormalized pinned partition sum for every consistent pinning `(K, τ)`. -/
theorem pinnedSpinGlassWeight_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (K : Finset V) (τ : K → Bool) : 0 < pinnedSpinGlassWeight G J β K τ := by
  classical
  let σ₀ : V → Bool := fun v ↦ if hv : v ∈ K then τ ⟨v, hv⟩ else true
  have hσ₀ : ∀ v : K, σ₀ v.1 = τ v := fun v ↦ by simp [σ₀, v.2]
  rw [pinnedSpinGlassWeight_def]
  refine Finset.sum_pos' (fun σ _ ↦ by
    split_ifs
    · exact (spinGlassIndWeight_pos G J β σ).le
    · exact le_rfl) ⟨σ₀, Finset.mem_univ _, by simp [hσ₀, spinGlassIndWeight_pos]⟩

/-- Conditional spin-glass Gibbs distribution `μ(· | K, τ)` given pinned spins `τ` on `K`. -/
noncomputable def condPinnedSpinGlassMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool) : Measure (V → Bool) :=
  (spinGlassGibbsMeasure G J β)[|pinnedEvent K τ]

/-- Definitional unfolding of `condPinnedSpinGlassMeasure`. -/
theorem condPinnedSpinGlassMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool) :
    condPinnedSpinGlassMeasure G J β K τ = (spinGlassGibbsMeasure G J β)[|pinnedEvent K τ] := rfl

/-- Positivity of `spinGlassGibbsMeasure G J β (pinnedEvent K τ)`. -/
theorem spinGlassGibbsMeasure_pinnedEvent_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool) :
    0 < spinGlassGibbsMeasure G J β (pinnedEvent K τ) := by
  classical
  let σ₀ : V → Bool := fun v ↦ if hv : v ∈ K then τ ⟨v, hv⟩ else true
  have hmem : σ₀ ∈ pinnedEvent K τ := fun v ↦ by simp [σ₀, v.2]
  have hsing : {σ₀} ⊆ pinnedEvent K τ := Set.singleton_subset_iff.mpr hmem
  refine lt_of_lt_of_le ?_ (measure_mono hsing)
  rw [spinGlassGibbsMeasure_singleton, ENNReal.ofReal_pos]
  exact div_pos (spinGlassIndWeight_pos G J β σ₀) (spinGlassIndPartition_pos G J β)

/-- For every `K : Finset V` and `τ : K → Bool`, `condPinnedSpinGlassMeasure G J β K τ` is a
probability measure. -/
instance instIsProbabilityMeasureCondPinnedSpinGlassMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool) :
    IsProbabilityMeasure (condPinnedSpinGlassMeasure G J β K τ) := by
  rw [condPinnedSpinGlassMeasure_def]
  exact cond_isProbabilityMeasure (spinGlassGibbsMeasure_pinnedEvent_pos G J β K τ).ne'

/-- Exact finite-sum evaluation of `condPinnedSpinGlassMeasure G J β K τ` on any event
`{σ | P σ}`. -/
theorem condPinnedSpinGlassMeasure_real_eval {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool) (P : (V → Bool) → Prop) :
    let _ := Classical.decEq V
    (condPinnedSpinGlassMeasure G J β K τ).real {σ : V → Bool | P σ} =
      (∑ σ : V → Bool, @ite ℝ ((∀ v : K, σ v.1 = τ v) ∧ P σ) (Classical.propDecidable _)
          (spinGlassIndWeight G J β σ) 0) /
        pinnedSpinGlassWeight G J β K τ := by
  classical
  intro _
  let instV : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have huniv_eq : @Finset.univ (V → Bool) instV =
      @Finset.univ (V → Bool) Pi.instFintype :=
    Finset.ext fun _ ↦ by simp only [Finset.mem_univ]
  have hpin_real : (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) =
      pinnedSpinGlassWeight G J β K τ / spinGlassIndPartition G J β := by
    change (@latticeGibbsMeasure (V → Bool) instV _
      (spinGlassIndWeight G J β)).real (pinnedEvent K τ) = _
    rw [latticeGibbsMeasure_real_apply (fun η ↦ (spinGlassIndWeight_pos G J β η).le)]
    simp only [spinGlassIndPartition_def, Set.indicator_apply, huniv_eq, pinnedSpinGlassWeight_def]
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ by
      by_cases h : ∀ v : K, σ v.1 = τ v
      · have hm : σ ∈ pinnedEvent K τ := h
        rw [ite_eq_left hm, ite_eq_left h]
      · have hm : σ ∉ pinnedEvent K τ := h
        rw [ite_eq_right hm, ite_eq_right h]
  have hinter_real : (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ ∩ {σ : V → Bool | P σ}) =
      (∑ σ : V → Bool, if (∀ v : K, σ v.1 = τ v) ∧ P σ then spinGlassIndWeight G J β σ else 0) /
        spinGlassIndPartition G J β := by
    change (@latticeGibbsMeasure (V → Bool) instV _
      (spinGlassIndWeight G J β)).real (pinnedEvent K τ ∩ {σ : V → Bool | P σ}) = _
    rw [latticeGibbsMeasure_real_apply (fun η ↦ (spinGlassIndWeight_pos G J β η).le)]
    simp only [spinGlassIndPartition_def, Set.indicator_apply, huniv_eq]
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ by
      by_cases h : (∀ v : K, σ v.1 = τ v) ∧ P σ
      · have hm : σ ∈ pinnedEvent K τ ∩ {η : V → Bool | P η} := ⟨h.1, h.2⟩
        rw [ite_eq_left hm, ite_eq_left h]
      · have hm : σ ∉ pinnedEvent K τ ∩ {η : V → Bool | P η} := fun ⟨h1, h2⟩ ↦ h ⟨h1, h2⟩
        rw [ite_eq_right hm, ite_eq_right h]
  rw [condPinnedSpinGlassMeasure_def, measureReal_def, cond_apply (measurableSet_pinnedEvent K τ),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    hinter_real, hpin_real]
  have hpart : spinGlassIndPartition G J β ≠ 0 := (spinGlassIndPartition_pos G J β).ne'
  have hpin : pinnedSpinGlassWeight G J β K τ ≠ 0 := (pinnedSpinGlassWeight_pos G J β K τ).ne'
  field_simp [hpart, hpin]
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ])
    fun _ _ ↦ by split_ifs <;> rfl

/-- Ratio of root marginals `R_r^{K, τ} = μ_r(+1 | K, τ) / μ_r(-1 | K, τ)` in `ℝ≥0∞`
(`\eqref{eq:DefOfR}`). -/
noncomputable def rootMarginalRatio {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (K : Finset V) (τ : K → Bool) : ℝ≥0∞ :=
  condPinnedSpinGlassMeasure G J β K τ {σ : V → Bool | σ r = true} /
    condPinnedSpinGlassMeasure G J β K τ {σ : V → Bool | σ r = false}

/-- Definitional unfolding of `rootMarginalRatio`. -/
theorem rootMarginalRatio_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (K : Finset V) (τ : K → Bool) :
    rootMarginalRatio G J β r K τ =
      condPinnedSpinGlassMeasure G J β K τ {σ : V → Bool | σ r = true} /
        condPinnedSpinGlassMeasure G J β K τ {σ : V → Bool | σ r = false} := rfl

/-- Single-edge Möbius ratio step on `ℝ≥0∞`, handling `x = ⊤` continuously as `exp(β J_e)`. -/
noncomputable def mobiusRatioStep (β J_e : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ENNReal.ofReal (Real.exp (β * J_e))
  else (ENNReal.ofReal (Real.exp (β * J_e)) * x + 1) / (x + ENNReal.ofReal (Real.exp (β * J_e)))

/-- Tree ratio recursion operator `F_Δ : [0, ∞]^Δ → [0, ∞]` (`sec:TreeRecurInf`). -/
noncomputable def treeRatioRecursionF (Δ : ℕ) (β : ℝ) (J_edge : Fin Δ → ℝ)
    (x : Fin Δ → ℝ≥0∞) : ℝ≥0∞ :=
  ∏ i : Fin Δ, mobiusRatioStep β (J_edge i) (x i)

/-- Real-valued tree ratio recursion operator `F_Δ` on positive finite ratios. -/
noncomputable def treeRatioRecursionFReal (Δ : ℕ) (β : ℝ) (J_edge : Fin Δ → ℝ)
    (x : Fin Δ → ℝ) : ℝ :=
  ∏ i : Fin Δ, (Real.exp (β * J_edge i) * x i + 1) / (x i + Real.exp (β * J_edge i))

/-- Log-ratio tree recursion operator `H_Δ(y_1, ..., y_Δ) = log ∘ F_Δ ∘ exp`
(`sec:TreeRecurInf`). -/
noncomputable def treeLogRatioRecursionH (Δ : ℕ) (β : ℝ) (J_edge : Fin Δ → ℝ)
    (y : Fin Δ → ℝ) : ℝ :=
  ∑ i : Fin Δ,
    Real.log ((Real.exp (β * J_edge i + y i) + 1) / (Real.exp (y i) + Real.exp (β * J_edge i)))

/-- Exact relation `exp (H_Δ y) = F_Δ (exp ∘ y)`. -/
theorem exp_treeLogRatioRecursionH (Δ : ℕ) (β : ℝ) (J_edge : Fin Δ → ℝ) (y : Fin Δ → ℝ) :
    Real.exp (treeLogRatioRecursionH Δ β J_edge y) =
      treeRatioRecursionFReal Δ β J_edge (fun i ↦ Real.exp (y i)) := by
  rw [treeLogRatioRecursionH, Real.exp_sum, treeRatioRecursionFReal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos : 0 < (Real.exp (β * J_edge i + y i) + 1) /
      (Real.exp (y i) + Real.exp (β * J_edge i)) := by positivity
  rw [Real.exp_log hpos, Real.exp_add]

private lemma sigma_subtype_ext {α V : Type*} {P : α → Set V} {a b : α} (hab : a = b)
    (x : V) (ha : x ∈ P a) (hb : x ∈ P b) :
    (⟨a, ⟨x, ha⟩⟩ : Σ i, P i) = ⟨b, ⟨x, hb⟩⟩ := by
  subst hab
  rfl

private lemma star_branch_mem_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    ∀ x : V, x ≠ r →
      ∃! v : T.neighborSet r,
        (T.deleteEdges {s(r, v.1)}).connectedComponentMk x =
          (T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1 := by
  classical
  intro x hxr
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r x
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hxr.symm
  let v := p.snd
  have hadj : T.Adj r v := p.adj_snd hnil
  have hnd : s(r, v) ∉ p.tail.edges := by
    have hcons : p = SimpleGraph.Walk.cons hadj p.tail := (p.cons_tail_eq hnil).symm
    have hp' : (SimpleGraph.Walk.cons hadj p.tail).IsPath := hcons ▸ hp
    exact (List.nodup_cons.mp hp'.edges_nodup).1
  have hreach : (T.deleteEdges {s(r, v)}).Reachable v x := by
    refine ⟨p.tail.transfer (T.deleteEdges {s(r, v)}) fun e he ↦ ?_⟩
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨p.tail.edges_subset_edgeSet he, fun heq ↦ hnd (heq ▸ he)⟩
  refine ⟨⟨v, hadj⟩, (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm, ?_⟩
  rintro ⟨v', hadj'⟩ hcomp'
  have hadj_v' : T.Adj r v' := hadj'
  have hreach' : (T.deleteEdges {s(r, v')}).Reachable v' x :=
    (SimpleGraph.ConnectedComponent.eq.mp hcomp').symm
  obtain ⟨q', hq'⟩ := hreach'.exists_isPath
  let p' : T.Walk r x := SimpleGraph.Walk.cons hadj_v' (q'.mapLe (SimpleGraph.deleteEdges_le _))
  have hp'_path : p'.IsPath := by
    dsimp only [p']
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hq'.mapLe (SimpleGraph.deleteEdges_le _), fun hrq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hrq
    rcases hrq with ⟨y, hy, hyr⟩
    rw [SimpleGraph.Hom.ofLE_apply] at hyr
    rw [hyr] at hy
    have hy_reach : (T.deleteEdges {s(r, v')}).Reachable v' r := ⟨q'.takeUntil r hy⟩
    have hbr : T.IsBridge s(r, v') :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj_v'
    exact (SimpleGraph.isBridge_iff.mp hbr) hy_reach.symm
  have hp_eq : p = p' := (hT.existsUnique_path r x).unique hp hp'_path
  have hsnd : p.snd = p'.snd := congrArg SimpleGraph.Walk.snd hp_eq
  have hp'_snd : p'.snd = v' := SimpleGraph.Walk.snd_cons _ hadj_v'
  exact Subtype.ext (hsnd.trans hp'_snd).symm

private lemma star_branch_not_mem_root {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {r v : V} (hadj : T.Adj r v) :
    (T.deleteEdges {s(r, v)}).connectedComponentMk r ≠
      (T.deleteEdges {s(r, v)}).connectedComponentMk v := by
  intro heq
  have hbr : T.IsBridge s(r, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  exact (SimpleGraph.isBridge_iff.mp hbr) (SimpleGraph.ConnectedComponent.eq.mp heq)

private noncomputable def starVertexEquiv {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) :
    V ≃ Unit ⊕ Σ v : T.neighborSet r,
      ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1) := by
  classical
  have huniq := star_branch_mem_iff T hT r
  exact
    { toFun := fun x ↦
        if hxr : x = r then Sum.inl ()
        else Sum.inr ⟨(huniq x hxr).choose, ⟨x, (huniq x hxr).choose_spec.1⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl () => r
        | Sum.inr ⟨_, ⟨x, _⟩⟩ => x
      left_inv := fun x ↦ by
        by_cases hxr : x = r <;> simp [hxr]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨v, ⟨x, hx⟩⟩
        · simp
        · have hxr : x ≠ r := fun h ↦
            star_branch_not_mem_root T hT v.2 ((congrArg _ h).symm.trans hx)
          have hv_eq : (huniq x hxr).choose = v := ((huniq x hxr).choose_spec.2 v hx).symm
          simp only [dite_eq_right hxr]
          congr 1
          exact Sigma.ext hv_eq (by subst hv_eq; rfl) }

private lemma spinGlassIndEnergy_star {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (r : V) (σ : V → Bool) :
    let _ : Fintype (T.neighborSet r) := Fintype.ofFinite _
    spinGlassIndEnergy T J σ =
      ∑ v : T.neighborSet r,
        let Tv := T.deleteEdges {s(r, v.1)}
        let cv := Tv.connectedComponentMk v.1
        let _ : Fintype cv := Fintype.ofFinite _
        (spinGlassIndEnergy cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) +
          (if σ r = σ v.1 then J s(r, v.1) else 0)) := by
  intro instN
  classical
  let B (v : T.neighborSet r) :=
    ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1)
  have hsub_disj : ∀ (v₁ v₂ : T.neighborSet r) (x : V), x ∈ B v₁ → x ∈ B v₂ → v₁ = v₂ := by
    intro v₁ v₂ x hx₁ hx₂
    have hxr : x ≠ r := fun h ↦
      star_branch_not_mem_root T hT v₁.2 ((congrArg _ h).symm.trans hx₁)
    exact (star_branch_mem_iff T hT r x hxr).unique hx₁ hx₂
  have hadj_iff : ∀ a b : V, T.Adj a b ↔
      (∃ v : T.neighborSet r, a = r ∧ b = v.1) ∨
      (∃ v : T.neighborSet r, a = v.1 ∧ b = r) ∨
      (∃ v : T.neighborSet r, ∃ ha : a ∈ B v, ∃ hb : b ∈ B v,
        ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
          ⟨a, ha⟩ ⟨b, hb⟩) := fun a b ↦ by
    refine ⟨fun hab ↦ ?_, fun h ↦ ?_⟩
    · by_cases har : a = r
      · subst har; exact Or.inl ⟨⟨b, hab⟩, rfl, rfl⟩
      · by_cases hbr : b = r
        · subst hbr; exact Or.inr (Or.inl ⟨⟨a, hab.symm⟩, rfl, rfl⟩)
        · obtain ⟨va, hva, _⟩ := star_branch_mem_iff T hT r a har
          obtain ⟨vb, hvb, hvb_uniq⟩ := star_branch_mem_iff T hT r b hbr
          have hadj_del : (T.deleteEdges {s(r, va.1)}).Adj a b :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact har h1
              · exact hbr h2⟩
          have hcomp_eq : (T.deleteEdges {s(r, va.1)}).connectedComponentMk b =
              (T.deleteEdges {s(r, va.1)}).connectedComponentMk va.1 :=
            (SimpleGraph.ConnectedComponent.sound hadj_del.reachable).symm.trans hva
          have hv_eq : vb = va := (hvb_uniq va hcomp_eq).symm
          subst hv_eq
          exact Or.inr (Or.inr ⟨vb, hva, hcomp_eq, hadj_del⟩)
    · rcases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, ha, hb, hadj_v⟩
      · exact v.2
      · exact v.2.symm
      · rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.deleteEdges_adj] at hadj_v
        exact hadj_v.1
  have hfintype_eq : ∀ (v : T.neighborSet r),
      @spinGlassIndEnergy (B v) (Fintype.ofFinite _) (B v).toSimpleGraph
        (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) =
      spinGlassIndEnergy (B v).toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) :=
    fun v ↦ by
      simp only [spinGlassIndEnergy_def]
      congr 1
      have hu : @Finset.univ (B v) (Fintype.ofFinite _) = @Finset.univ (B v) _ :=
        Finset.ext fun _ ↦ by simp only [Finset.mem_univ]
      rw [hu]
  have hrhs_eq :
      (∑ v : T.neighborSet r,
        let Tv := T.deleteEdges {s(r, v.1)}
        let cv := Tv.connectedComponentMk v.1
        let _ : Fintype cv := Fintype.ofFinite _
        (spinGlassIndEnergy cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) +
          (if σ r = σ v.1 then J s(r, v.1) else 0))) =
      ∑ v : T.neighborSet r,
        (spinGlassIndEnergy (B v).toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) +
          (if σ r = σ v.1 then J s(r, v.1) else 0)) :=
    Finset.sum_congr rfl fun v _ ↦ by dsimp only; rw [hfintype_eq v]
  rw [hrhs_eq, spinGlassIndEnergy_def, Finset.sum_add_distrib]
  let P1 (a b : V) : Prop := ∃ v : T.neighborSet r, a = r ∧ b = v.1
  let P2 (a b : V) : Prop := ∃ v : T.neighborSet r, a = v.1 ∧ b = r
  let P3 (a b : V) : Prop := ∃ v : T.neighborSet r, ∃ ha : a ∈ B v, ∃ hb : b ∈ B v,
    ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩
  have hsplit : (∑ a : V, ∑ b : V, if T.Adj a b ∧ σ a = σ b then J s(a, b) else 0) =
      (∑ a : V, ∑ b : V, if P1 a b ∧ σ a = σ b then J s(a, b) else 0) +
      (∑ a : V, ∑ b : V, if P2 a b ∧ σ a = σ b then J s(a, b) else 0) +
      (∑ a : V, ∑ b : V, if P3 a b ∧ σ a = σ b then J s(a, b) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : P1 a b <;> by_cases h2 : P2 a b <;> by_cases h3 : P3 a b <;>
      by_cases hσ : σ a = σ b
    · rcases h1 with ⟨_, rfl, _⟩; rcases h2 with ⟨v₂, ha2, _⟩
      exact absurd ha2 (show T.Adj _ v₂.1 from v₂.2).ne
    · simp [h1, h2, h3, hσ]
    · rcases h1 with ⟨_, rfl, _⟩; rcases h2 with ⟨v₂, ha2, _⟩
      exact absurd ha2 (show T.Adj _ v₂.1 from v₂.2).ne
    · simp [h1, h2, h3, hσ]
    · rcases h1 with ⟨_, rfl, _⟩; rcases h3 with ⟨v₃, ha, _, _⟩
      exact absurd ha (star_branch_not_mem_root T hT v₃.2)
    · simp [h1, h2, h3, hσ]
    · have hadj : T.Adj a b := (hadj_iff a b).mpr (Or.inl h1)
      simp [hadj, h1, h2, h3, hσ]
    · simp [h1, h2, h3, hσ]
    · rcases h2 with ⟨_, _, rfl⟩; rcases h3 with ⟨v₃, _, hb, _⟩
      exact absurd hb (star_branch_not_mem_root T hT v₃.2)
    · simp [h1, h2, h3, hσ]
    · have hadj : T.Adj a b := (hadj_iff a b).mpr (Or.inr (Or.inl h2))
      simp [hadj, h1, h2, h3, hσ]
    · simp [h1, h2, h3, hσ]
    · have hadj : T.Adj a b := (hadj_iff a b).mpr (Or.inr (Or.inr h3))
      simp [hadj, h1, h2, h3, hσ]
    · simp [h1, h2, h3, hσ]
    · have hnot : ¬ T.Adj a b := fun h ↦ by
        rcases (hadj_iff a b).mp h with h' | h' | h' <;> contradiction
      simp [hnot, h1, h2, h3, hσ]
    · simp [h1, h2, h3, hσ]
  have hp1 : (∑ a : V, ∑ b : V, if P1 a b ∧ σ a = σ b then J s(a, b) else 0) =
      ∑ v : T.neighborSet r, if σ r = σ v.1 then J s(r, v.1) else 0 := by
    rw [Fintype.sum_eq_single r (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [P1, ha])]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun b ↦ T.Adj r b))
      (p := (· ∈ T.neighborSet r))
      (fun b ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (T.mem_neighborSet r b).symm)
      (fun b ↦ if σ r = σ b then J s(r, b) else 0), Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hadj : T.Adj r b
    · have hp : P1 r b := ⟨⟨b, hadj⟩, rfl, rfl⟩
      simp [hadj, hp]
    · have hnp : ¬ P1 r b := fun ⟨v, _, hbv⟩ ↦ hadj (hbv ▸ v.2)
      simp [hadj, hnp]
  have hp2 : (∑ a : V, ∑ b : V, if P2 a b ∧ σ a = σ b then J s(a, b) else 0) =
      ∑ v : T.neighborSet r, if σ r = σ v.1 then J s(r, v.1) else 0 := by
    rw [Finset.sum_comm, Fintype.sum_eq_single r (fun b hb ↦ Finset.sum_eq_zero fun a _ ↦ by
      simp [P2, hb])]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun a ↦ T.Adj r a))
      (p := (· ∈ T.neighborSet r))
      (fun a ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (T.mem_neighborSet r a).symm)
      (fun a ↦ if σ r = σ a then J s(r, a) else 0), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hadj : T.Adj r a
    · have hp : P2 a r := ⟨⟨a, hadj⟩, rfl, rfl⟩
      simp [hadj, hp, eq_comm, Sym2.eq_swap]
    · have hnp : ¬ P2 a r := fun ⟨v, hav, _⟩ ↦ hadj (hav ▸ v.2)
      simp [hadj, hnp]
  have hp3 : (∑ a : V, ∑ b : V, if P3 a b ∧ σ a = σ b then J s(a, b) else 0) =
      2 * ∑ v : T.neighborSet r,
        spinGlassIndEnergy ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph
          (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) := by
    have hsub_sum : ∀ (v : T.neighborSet r) (f : V → ℝ),
        (∑ x : B v, f x.1) = ∑ a : V, if a ∈ B v then f a else 0 := fun v f ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ ↦ b.1)
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
        (fun b₁ _ b₂ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    have hcomp_sum : ∀ v : T.neighborSet r,
        2 * spinGlassIndEnergy ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph
          (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) =
        ∑ a : V, ∑ b : V,
          if ha : a ∈ B v then
            if hb : b ∈ B v then
              if ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
                  ⟨a, ha⟩ ⟨b, hb⟩ ∧ σ a = σ b then J s(a, b) else 0
            else 0
          else 0 := fun v ↦ by
      rw [spinGlassIndEnergy_def, ← mul_assoc]
      norm_num
      have hstep1 :
          (∑ u : B v, ∑ w : B v,
            @ite ℝ (((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
                u w ∧ σ u.1 = σ w.1) (Classical.propDecidable _) (J s(u.1, w.1)) 0) =
          ∑ x : B v, (fun a ↦ if ha : a ∈ B v then
            ∑ y : B v,
              if ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
                  ⟨a, ha⟩ y ∧ σ a = σ y.1 then J s(a, y.1) else 0
          else 0) x.1 :=
        Finset.sum_congr rfl fun x _ ↦ by
          simp only [x.2, ↓reduceDIte]
          exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
      rw [hstep1, hsub_sum v (fun a ↦ if ha : a ∈ B v then
        ∑ y : B v,
          if ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
              ⟨a, ha⟩ y ∧ σ a = σ y.1 then J s(a, y.1) else 0
      else 0)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ B v
      · simp only [ha, ↓reduceDIte]
        have hstep2 :
            (∑ y : B v,
              if ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
                  ⟨a, ha⟩ y ∧ σ a = σ y.1 then J s(a, y.1) else 0) =
            ∑ y : B v, (fun b ↦ if hb : b ∈ B v then
              if ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
                  ⟨a, ha⟩ ⟨b, hb⟩ ∧ σ a = σ b then J s(a, b) else 0
            else 0) y.1 :=
          Finset.sum_congr rfl fun y _ ↦ by simp [y.2]
        rw [hstep2, hsub_sum v (fun b ↦ if hb : b ∈ B v then
          if ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
              ⟨a, ha⟩ ⟨b, hb⟩ ∧ σ a = σ b then J s(a, b) else 0
        else 0)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : b ∈ B v <;> simp [hb]
      · simp [ha]
    have hsum_comp :
        (2 * ∑ v : T.neighborSet r,
          spinGlassIndEnergy ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph
            (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1)) =
        ∑ v : T.neighborSet r, ∑ a : V, ∑ b : V,
          if ha : a ∈ B v then
            if hb : b ∈ B v then
              if ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
                  ⟨a, ha⟩ ⟨b, hb⟩ ∧ σ a = σ b then J s(a, b) else 0
            else 0
          else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ hcomp_sum v
    rw [hsum_comp]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2
      ext a
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h3 : P3 a b
    · rcases h3 with ⟨v, ha, hb, hadj_v⟩
      rw [Fintype.sum_eq_single v (fun v' hv' ↦ by
        by_cases ha' : a ∈ B v'
        · exact absurd (hsub_disj v' v a ha' ha) hv'
        · simp [ha'])]
      have hp3_ab : P3 a b := ⟨v, ha, hb, hadj_v⟩
      simp [hp3_ab, ha, hb, hadj_v]
    · refine ((Finset.sum_eq_zero fun v _ ↦ ?_).trans
        (ite_eq_right (fun (h : P3 a b ∧ σ a = σ b) ↦ h3 h.1)).symm).symm
      by_cases ha : a ∈ B v
      · by_cases hb : b ∈ B v
        · have hnot : ¬ ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1).toSimpleGraph.Adj
              ⟨a, ha⟩ ⟨b, hb⟩ := fun hadj_v ↦ h3 ⟨v, ha, hb, hadj_v⟩
          simp [ha, hb, hnot]
        · simp [ha, hb]
      · simp [ha]
  have hdiag : (∑ u : V, ∑ v : V,
      @ite ℝ (T.Adj u v ∧ σ u = σ v) (Classical.propDecidable _) (J s(u, v)) 0) =
      (∑ a : V, ∑ b : V, if T.Adj a b ∧ σ a = σ b then J s(a, b) else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hdiag, hsplit, hp1, hp2, hp3]
  ring

/-- Exact star-branch decomposition of pinned Boltzmann weights at an unpinned vertex `r ∉ K` in
any finite tree `T`. -/
theorem sum_spinGlassIndWeight_star {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (K : Finset V) (hrK : r ∉ K) (τ : K → Bool) (s : Bool) :
    let _ : Fintype (T.neighborSet r) := Fintype.ofFinite _
    (∑ σ : V → Bool, if (∀ x : K, σ x.1 = τ x) ∧ σ r = s then
        spinGlassIndWeight T J β σ else 0) =
      ∏ v : T.neighborSet r,
        let Tv := T.deleteEdges {s(r, v.1)}
        let cv := Tv.connectedComponentMk v.1
        let _ : Fintype cv := Fintype.ofFinite _
        let Jv : Sym2 cv → ℝ := J ∘ Sym2.map Subtype.val
        let Kv : Finset cv := Finset.univ.filter (fun x ↦ x.1 ∈ K)
        let τv : Kv → Bool := fun x ↦ τ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        let root_v : cv := ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
        Real.exp (β * J s(r, v.1)) *
          (∑ σv : cv → Bool,
            if (∀ x : Kv, σv x.1 = τv x) ∧ σv root_v = s then
              spinGlassIndWeight cv.toSimpleGraph Jv β σv else 0) +
        (∑ σv : cv → Bool,
          if (∀ x : Kv, σv x.1 = τv x) ∧ σv root_v = !s then
            spinGlassIndWeight cv.toSimpleGraph Jv β σv else 0) := by
  intro instN
  classical
  let B (v : T.neighborSet r) :=
    ((T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1)
  have hweight : ∀ σ : V → Bool, spinGlassIndWeight T J β σ =
      (∏ v : T.neighborSet r,
        @spinGlassIndWeight (B v) (Fintype.ofFinite _) (B v).toSimpleGraph
          (J ∘ Sym2.map Subtype.val) β (fun x ↦ σ x.1)) *
      ∏ v : T.neighborSet r, Real.exp (β * (if σ r = σ v.1 then J s(r, v.1) else 0)) := fun σ ↦ by
    rw [spinGlassIndWeight_def, spinGlassIndEnergy_star T hT J r σ,
      Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [mul_add, Real.exp_add]
    rfl
  let equivCfg : (V → Bool) ≃ Bool × (∀ v : T.neighborSet r, B v → Bool) :=
    (Equiv.piCongrLeft (fun _ ↦ Bool) (starVertexEquiv T hT r)).trans
      ((Equiv.sumArrowEquivProdArrow Unit (Σ v : T.neighborSet r, B v) Bool).trans
        (Equiv.prodCongr (Equiv.funUnique Unit Bool)
          (Equiv.piCurry (fun (v : T.neighborSet r) (_ : B v) ↦ Bool))))
  have hequiv_r : ∀ (s₀ : Bool) (σ_br : ∀ v : T.neighborSet r, B v → Bool),
      equivCfg.symm (s₀, σ_br) r = s₀ := fun s₀ σ_br ↦ by
    simp [equivCfg, starVertexEquiv]
  have hequiv_branch : ∀ (s₀ : Bool) (σ_br : ∀ v : T.neighborSet r, B v → Bool)
      (v : T.neighborSet r) (y : B v),
      equivCfg.symm (s₀, σ_br) y.1 = σ_br v y := fun s₀ σ_br v y ↦ by
    have hyr : y.1 ≠ r := fun h ↦
      star_branch_not_mem_root T hT v.2 ((congrArg _ h).symm.trans y.2)
    have hv_eq : (star_branch_mem_iff T hT r y.1 hyr).choose = v :=
      ((star_branch_mem_iff T hT r y.1 hyr).choose_spec.2 v y.2).symm
    have hstar : starVertexEquiv T hT r y.1 = Sum.inr ⟨v, y⟩ := by
      simp only [starVertexEquiv, Equiv.coe_fn_mk, dite_eq_right hyr]
      congr 1
      exact sigma_subtype_ext (P := fun w : T.neighborSet r ↦ (B w : Set V)) hv_eq y.1 _ y.2
    simp only [equivCfg, Equiv.symm_trans_apply, Equiv.piCongrLeft_symm_apply, hstar]
    rfl
  have hpin_iff : ∀ (s₀ : Bool) (σ_br : ∀ v : T.neighborSet r, B v → Bool),
      (∀ x : K, equivCfg.symm (s₀, σ_br) x.1 = τ x) ↔
        ∀ (v : T.neighborSet r) (y : @Finset.filter (B v) (fun x : B v ↦ x.1 ∈ K) _
            (@Finset.univ (B v) (Fintype.ofFinite _))),
          σ_br v y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ := fun s₀ σ_br ↦ by
    refine ⟨fun h v y ↦ ?_, fun h x ↦ ?_⟩
    · rw [← hequiv_branch s₀ σ_br v y.1]
      exact h ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
    · have hxr : x.1 ≠ r := fun h0 ↦ hrK (h0 ▸ x.2)
      obtain ⟨v, hv, _⟩ := star_branch_mem_iff T hT r x.1 hxr
      have hy_mem : (⟨x.1, hv⟩ : B v) ∈ @Finset.filter (B v) (fun z : B v ↦ z.1 ∈ K) _
          (@Finset.univ (B v) (Fintype.ofFinite _)) :=
        Finset.mem_filter.mpr ⟨@Finset.mem_univ (B v) (Fintype.ofFinite _) _, x.2⟩
      have h1 := h v ⟨⟨x.1, hv⟩, hy_mem⟩
      rw [hequiv_branch s₀ σ_br v ⟨x.1, hv⟩]
      exact h1
  rw [← Fintype.sum_equiv equivCfg.symm
    (fun p : Bool × (∀ v : T.neighborSet r, B v → Bool) ↦
      if (∀ x : K, equivCfg.symm p x.1 = τ x) ∧ equivCfg.symm p r = s then
        spinGlassIndWeight T J β (equivCfg.symm p) else 0)
    (fun σ : V → Bool ↦
      if (∀ x : K, σ x.1 = τ x) ∧ σ r = s then spinGlassIndWeight T J β σ else 0)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single s (fun s₀ hs₀ ↦ Finset.sum_eq_zero fun σ_br _ ↦ by
    simp [hequiv_r, hs₀])]
  have hterm : ∀ σ_br : ∀ v : T.neighborSet r, B v → Bool,
      (if (∀ x : K, equivCfg.symm (s, σ_br) x.1 = τ x) ∧ equivCfg.symm (s, σ_br) r = s then
        spinGlassIndWeight T J β (equivCfg.symm (s, σ_br)) else 0) =
      ∏ v : T.neighborSet r,
        if ∀ y : @Finset.filter (B v) (fun x : B v ↦ x.1 ∈ K) _
            (@Finset.univ (B v) (Fintype.ofFinite _)),
            σ_br v y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
          @spinGlassIndWeight (B v) (Fintype.ofFinite _) (B v).toSimpleGraph
            (J ∘ Sym2.map Subtype.val) β (σ_br v) *
          Real.exp (β * (if s = σ_br v ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
            then J s(r, v.1) else 0))
        else 0 := fun σ_br ↦ by
    simp only [hequiv_r, hpin_iff, and_true, hweight]
    by_cases hp : ∀ (v : T.neighborSet r) (y : @Finset.filter (B v) (fun x : B v ↦ x.1 ∈ K) _
        (@Finset.univ (B v) (Fintype.ofFinite _))),
        σ_br v y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
    · rw [ite_eq_left hp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [ite_eq_left (hp v)]
      have heq_fn : (fun x : B v ↦ equivCfg.symm (s, σ_br) x.1) = σ_br v :=
        funext fun y ↦ hequiv_branch s σ_br v y
      have heq_v : equivCfg.symm (s, σ_br) v.1 =
          σ_br v ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩ :=
        hequiv_branch s σ_br v ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
      rw [heq_fn, heq_v]
    · rw [ite_eq_right (fun h ↦ hp h)]
      push Not at hp
      rcases hp with ⟨v₀, y₀, hy₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀)
        (ite_eq_right fun h ↦ hy₀ (h y₀))).symm
  simp_rw [hterm]
  have hprod_sum :
      (∑ σ_br : ∀ v : T.neighborSet r, B v → Bool,
        ∏ v : T.neighborSet r,
          if ∀ y : @Finset.filter (B v) (fun x : B v ↦ x.1 ∈ K) _
              (@Finset.univ (B v) (Fintype.ofFinite _)),
              σ_br v y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
            @spinGlassIndWeight (B v) (Fintype.ofFinite _) (B v).toSimpleGraph
              (J ∘ Sym2.map Subtype.val) β (σ_br v) *
            Real.exp (β * (if s = σ_br v ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
              then J s(r, v.1) else 0))
          else 0) =
      ∏ v : T.neighborSet r,
        @Finset.sum (B v → Bool) ℝ _
          (@Finset.univ (B v → Bool)
            (@Pi.instFintype (B v) (fun _ ↦ Bool) _ (Fintype.ofFinite _) (fun _ ↦ inferInstance)))
          (fun σv ↦
            if ∀ y : @Finset.filter (B v) (fun x : B v ↦ x.1 ∈ K) _
                (@Finset.univ (B v) (Fintype.ofFinite _)),
                σv y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
              @spinGlassIndWeight (B v) (Fintype.ofFinite _) (B v).toSimpleGraph
                (J ∘ Sym2.map Subtype.val) β σv *
              Real.exp (β * (if s = σv ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
                then J s(r, v.1) else 0))
            else 0) := by
    let g := fun (v : T.neighborSet r) (σv : B v → Bool) ↦
      if ∀ y : @Finset.filter (B v) (fun x : B v ↦ x.1 ∈ K) _
          (@Finset.univ (B v) (Fintype.ofFinite _)),
          σv y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
        @spinGlassIndWeight (B v) (Fintype.ofFinite _) (B v).toSimpleGraph
          (J ∘ Sym2.map Subtype.val) β σv *
        Real.exp (β * (if s = σv ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
          then J s(r, v.1) else 0))
      else 0
    have hps := @Fintype.prod_sum (T.neighborSet r) ℝ instN _ (Classical.decEq _)
      (fun v ↦ B v → Bool)
      (fun v ↦ @Pi.instFintype (B v) (fun _ ↦ Bool) _ (Fintype.ofFinite _) (fun _ ↦ inferInstance))
      g
    have huniv_pi : @Finset.univ (∀ v : T.neighborSet r, B v → Bool) _ =
        @Finset.univ (∀ v : T.neighborSet r, B v → Bool)
          (@Pi.instFintype (T.neighborSet r) (fun v ↦ B v → Bool)
            (Classical.decEq _) instN
            (fun v ↦ @Pi.instFintype (B v) (fun _ ↦ Bool) _
              (Fintype.ofFinite _) (fun _ ↦ inferInstance))) :=
      Finset.ext fun _ ↦ by simp only [Finset.mem_univ]
    rw [huniv_pi]
    exact hps.symm
  rw [hprod_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let _ : Fintype (B v) := Fintype.ofFinite _
  let rv : B v := ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
  have hsplit_v : (∑ σv : B v → Bool,
      if ∀ y : Finset.univ.filter (fun x : B v ↦ x.1 ∈ K),
          σv y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
        spinGlassIndWeight (B v).toSimpleGraph
          (J ∘ Sym2.map Subtype.val) β σv *
        Real.exp (β * (if s = σv rv then J s(r, v.1) else 0))
      else 0) =
      Real.exp (β * J s(r, v.1)) *
        (∑ σv : B v → Bool,
          if (∀ y : Finset.univ.filter (fun x : B v ↦ x.1 ∈ K),
              σv y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) ∧
              σv rv = s then
            spinGlassIndWeight (B v).toSimpleGraph
              (J ∘ Sym2.map Subtype.val) β σv
          else 0) +
      (∑ σv : B v → Bool,
        if (∀ y : Finset.univ.filter (fun x : B v ↦ x.1 ∈ K),
            σv y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) ∧
            σv rv = !s then
          spinGlassIndWeight (B v).toSimpleGraph
            (J ∘ Sym2.map Subtype.val) β σv
        else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σv _ ↦ ?_
    cases hσ : σv rv <;> cases s <;>
      by_cases hp : ∀ y : Finset.univ.filter (fun x : B v ↦ x.1 ∈ K),
        σv y.1 = τ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ <;>
      simp [hp, mul_comm]
  exact hsplit_v

private lemma rootMarginalRatio_eq_div_sum {W : Type*} [Fintype W] (G : SimpleGraph W)
    (JW : Sym2 W → ℝ) (β : ℝ) (w : W) (KW : Finset W) (τW : KW → Bool) :
    rootMarginalRatio G JW β w KW τW =
      ENNReal.ofReal (@Finset.sum (W → Bool) ℝ _ (@Finset.univ (W → Bool) (Fintype.ofFinite _))
        fun σ ↦ @ite ℝ ((∀ x : KW, σ x.1 = τW x) ∧ σ w = true)
          (Classical.propDecidable _) (spinGlassIndWeight G JW β σ) 0) /
      ENNReal.ofReal (@Finset.sum (W → Bool) ℝ _ (@Finset.univ (W → Bool) (Fintype.ofFinite _))
        fun σ ↦ @ite ℝ ((∀ x : KW, σ x.1 = τW x) ∧ σ w = false)
          (Classical.propDecidable _) (spinGlassIndWeight G JW β σ) 0) := by
  classical
  rw [rootMarginalRatio_def,
    ← ENNReal.ofReal_toReal (measure_ne_top _ {σ : W → Bool | σ w = true}),
    ← ENNReal.ofReal_toReal (measure_ne_top _ {σ : W → Bool | σ w = false}),
    ← measureReal_def, ← measureReal_def,
    condPinnedSpinGlassMeasure_real_eval G JW β KW τW (fun σ ↦ σ w = true),
    condPinnedSpinGlassMeasure_real_eval G JW β KW τW (fun σ ↦ σ w = false)]
  have hpin_pos : 0 < pinnedSpinGlassWeight G JW β KW τW :=
    pinnedSpinGlassWeight_pos G JW β KW τW
  let num1 : ℝ := @Finset.sum (W → Bool) ℝ _ (@Finset.univ (W → Bool) (Fintype.ofFinite _))
    fun σ ↦ @ite ℝ ((∀ x : KW, σ x.1 = τW x) ∧ σ w = true)
      (Classical.propDecidable _) (spinGlassIndWeight G JW β σ) 0
  let num2 : ℝ := @Finset.sum (W → Bool) ℝ _ (@Finset.univ (W → Bool) (Fintype.ofFinite _))
    fun σ ↦ @ite ℝ ((∀ x : KW, σ x.1 = τW x) ∧ σ w = false)
      (Classical.propDecidable _) (spinGlassIndWeight G JW β σ) 0
  have hnum1_nn : 0 ≤ num1 :=
    Finset.sum_nonneg fun σ _ ↦ by
      split_ifs <;> [exact (spinGlassIndWeight_pos G JW β σ).le; exact le_rfl]
  have hnum2_nn : 0 ≤ num2 :=
    Finset.sum_nonneg fun σ _ ↦ by
      split_ifs <;> [exact (spinGlassIndWeight_pos G JW β σ).le; exact le_rfl]
  have huniv_W : ∀ (f : (W → Bool) → ℝ),
      (∑ σ : W → Bool, f σ) =
        @Finset.sum (W → Bool) ℝ _ (@Finset.univ (W → Bool) (Fintype.ofFinite _)) f := fun f ↦
    Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun _ _ ↦ rfl
  rw [huniv_W, huniv_W]
  change ENNReal.ofReal (num1 / pinnedSpinGlassWeight G JW β KW τW) /
    ENNReal.ofReal (num2 / pinnedSpinGlassWeight G JW β KW τW) =
    ENNReal.ofReal num1 / ENNReal.ofReal num2
  by_cases hnum2_0 : num2 = 0
  · have hnum1_pos : 0 < num1 := by
      have htot : pinnedSpinGlassWeight G JW β KW τW = num1 + num2 := by
        rw [pinnedSpinGlassWeight_def, huniv_W, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        cases σ w <;> by_cases hp : ∀ x : KW, σ x.1 = τW x <;> simp [hp]
      linarith
    rw [hnum2_0, zero_div, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hnum1_pos),
      ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hnum1_pos hpin_pos))]
  · have hnum2_pos : 0 < num2 := lt_of_le_of_ne hnum2_nn (Ne.symm hnum2_0)
    rw [← ENNReal.ofReal_div_of_pos (div_pos hnum2_pos hpin_pos),
      ← ENNReal.ofReal_div_of_pos hnum2_pos,
      div_div_div_cancel_right₀ hpin_pos.ne']

private lemma mobiusRatioStep_ofReal_div (β J_e wp wm : ℝ)
    (hwp_nn : 0 ≤ wp) (hwm_nn : 0 ≤ wm) (hpos : 0 < wp + wm) :
    ENNReal.ofReal (Real.exp (β * J_e) * wp + wm) /
      ENNReal.ofReal (Real.exp (β * J_e) * wm + wp) =
      mobiusRatioStep β J_e (ENNReal.ofReal wp / ENNReal.ofReal wm) := by
  classical
  rw [mobiusRatioStep]
  by_cases hwm0 : wm = 0
  · have hwp_pos : 0 < wp := by linarith
    have htop : ENNReal.ofReal wp / ENNReal.ofReal wm = ⊤ := by
      rw [hwm0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hwp_pos)]
    rw [ite_eq_left htop, hwm0, add_zero, mul_zero, zero_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hwp_pos) ENNReal.ofReal_ne_top]
  · have hwm_pos : 0 < wm := lt_of_le_of_ne hwm_nn (Ne.symm hwm0)
    have hnot_top : ENNReal.ofReal wp / ENNReal.ofReal wm ≠ ⊤ :=
      ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hwm_pos)
    rw [ite_eq_right hnot_top]
    have h1 : ENNReal.ofReal (Real.exp (β * J_e) * wp + wm) =
        (ENNReal.ofReal (Real.exp (β * J_e)) * (ENNReal.ofReal wp / ENNReal.ofReal wm) + 1) *
          ENNReal.ofReal wm := by
      rw [add_mul, mul_assoc,
        ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hwm_pos) ENNReal.ofReal_ne_top,
        one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hwp_nn) hwm_nn]
    have h2 : ENNReal.ofReal (Real.exp (β * J_e) * wm + wp) =
        (ENNReal.ofReal wp / ENNReal.ofReal wm + ENNReal.ofReal (Real.exp (β * J_e))) *
          ENNReal.ofReal wm := by
      rw [add_mul,
        ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hwm_pos) ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add hwp_nn (mul_nonneg (Real.exp_pos _).le hwm_nn), add_comm]
    rw [h1, h2,
      ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_ne_zero_iff.mpr hwm_pos) ENNReal.ofReal_ne_top]

/-- Marginal ratio at a neighbor `v : T.neighborSet r` in its branch component of
`T.deleteEdges {s(r, v.1)}`. -/
noncomputable def branchMarginalRatio {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (K : Finset V) (τ : K → Bool)
    (v : T.neighborSet r) : ℝ≥0∞ :=
  let Tv := T.deleteEdges {s(r, v.1)}
  let cv := Tv.connectedComponentMk v.1
  let _ : Fintype cv := Fintype.ofFinite _
  rootMarginalRatio cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β
    ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
    (Finset.univ.filter (fun x ↦ x.1 ∈ K))
    (fun x ↦ τ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩)

/-- Definitional unfolding of `branchMarginalRatio`. -/
theorem branchMarginalRatio_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (K : Finset V) (τ : K → Bool)
    (v : T.neighborSet r) :
    branchMarginalRatio T J β r K τ v =
      let Tv := T.deleteEdges {s(r, v.1)}
      let cv := Tv.connectedComponentMk v.1
      let _ : Fintype cv := Fintype.ofFinite _
      rootMarginalRatio cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β
        ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
        (Finset.univ.filter (fun x ↦ x.1 ∈ K))
        (fun x ↦ τ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩) := rfl

/-- Exact tree recursion `R_r^{K, τ} = F_Δ(R_{w_1}^{K, τ}, …, R_{w_Δ}^{K, τ})` for the root
marginal ratio at any unpinned vertex `r ∉ K` in a finite tree `T`. -/
theorem rootMarginalRatio_eq_treeRatioRecursionF {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (K : Finset V)
    (hrK : r ∉ K) (τ : K → Bool) :
    let _ : Fintype (T.neighborSet r) := Fintype.ofFinite _
    let n := Fintype.card (T.neighborSet r)
    let e : Fin n ≃ T.neighborSet r := (Fintype.equivFin (T.neighborSet r)).symm
    rootMarginalRatio T J β r K τ =
      treeRatioRecursionF n β (fun i ↦ J s(r, (e i).1))
        (fun i ↦ branchMarginalRatio T J β r K τ (e i)) := by
  intro instN n e
  let bw : T.neighborSet r → Bool → ℝ := fun v s ↦
    let cv := (T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1
    let _ : Fintype cv := Fintype.ofFinite _
    let Kv : Finset cv := Finset.univ.filter (fun x ↦ x.1 ∈ K)
    @Finset.sum (cv → Bool) ℝ _ (@Finset.univ (cv → Bool) (Fintype.ofFinite _)) fun σv ↦
      @ite ℝ ((∀ x : Kv, σv x.1 = τ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩) ∧
          σv ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩ = s)
        (Classical.propDecidable _)
        (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σv) 0
  have hbw_nn : ∀ (v : T.neighborSet r) (s : Bool), 0 ≤ bw v s := fun v s ↦ by
    dsimp only [bw]
    let cv := (T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1
    let _ : Fintype cv := Fintype.ofFinite _
    exact Finset.sum_nonneg fun σv _ ↦ by
      split_ifs <;> [exact (spinGlassIndWeight_pos _ _ β σv).le; exact le_rfl]
  have hbw_pos : ∀ v : T.neighborSet r, 0 < bw v true + bw v false := fun v ↦ by
    let cv := (T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1
    let _ : Fintype cv := Fintype.ofFinite _
    let Kv : Finset cv := Finset.univ.filter (fun x ↦ x.1 ∈ K)
    let τv : Kv → Bool := fun x ↦ τ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have htot := pinnedSpinGlassWeight_pos cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β Kv τv
    have hsum_pm : pinnedSpinGlassWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β Kv τv =
        bw v true + bw v false := by
      dsimp only [bw]
      rw [pinnedSpinGlassWeight_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun σv _ ↦ ?_
      by_cases hp : ∀ x : Kv, σv x.1 = τv x
      · cases σv ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩
        · rw [ite_eq_left hp, ite_eq_right (fun h ↦ Bool.false_ne_true h.2),
            ite_eq_left ⟨hp, rfl⟩, zero_add]
        · rw [ite_eq_left hp, ite_eq_left ⟨hp, rfl⟩,
            ite_eq_right (fun h ↦ Bool.false_ne_true h.2.symm), add_zero]
      · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp h.1), ite_eq_right (fun h ↦ hp h.1), add_zero]
    linarith
  have hstar_bw : ∀ s : Bool,
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite _)) fun σ ↦
        @ite ℝ ((∀ x : K, σ x.1 = τ x) ∧ σ r = s)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      ∏ v : T.neighborSet r, (Real.exp (β * J s(r, v.1)) * bw v s + bw v (!s)) := fun s ↦ by
    have hlhs : (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite _))
        fun σ ↦ @ite ℝ ((∀ x : K, σ x.1 = τ x) ∧ σ r = s)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
        ∑ σ : V → Bool, if (∀ x : K, σ x.1 = τ x) ∧ σ r = s then
          spinGlassIndWeight T J β σ else 0 :=
      Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ])
        fun _ _ ↦ by split_ifs <;> rfl
    rw [hlhs, sum_spinGlassIndWeight_star T hT J β r K hrK τ s]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    dsimp only [bw]
    let cv := (T.deleteEdges {s(r, v.1)}).connectedComponentMk v.1
    let _ : Fintype cv := Fintype.ofFinite _
    congr 1
    · congr 1
      exact Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ])
        fun _ _ ↦ by split_ifs <;> rfl
    · exact Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ])
        fun _ _ ↦ by split_ifs <;> rfl
  rw [rootMarginalRatio_eq_div_sum T J β r K τ, hstar_bw true, hstar_bw false, treeRatioRecursionF]
  simp only [Bool.not_true, Bool.not_false]
  have hp1 : (∏ v : T.neighborSet r,
      ENNReal.ofReal (Real.exp (β * J s(r, v.1)) * bw v true + bw v false)) =
      ∏ i : Fin n,
        ENNReal.ofReal (Real.exp (β * J s(r, (e i).1)) * bw (e i) true + bw (e i) false) :=
    (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  have hp2 : (∏ v : T.neighborSet r,
      ENNReal.ofReal (Real.exp (β * J s(r, v.1)) * bw v false + bw v true)) =
      ∏ i : Fin n,
        ENNReal.ofReal (Real.exp (β * J s(r, (e i).1)) * bw (e i) false + bw (e i) true) :=
    (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  rw [ENNReal.ofReal_prod_of_nonneg (fun v _ ↦ add_nonneg
      (mul_nonneg (Real.exp_pos _).le (hbw_nn v true)) (hbw_nn v false)),
    ENNReal.ofReal_prod_of_nonneg (fun v _ ↦ add_nonneg
      (mul_nonneg (Real.exp_pos _).le (hbw_nn v false)) (hbw_nn v true)),
    hp1, hp2,
    ← ENNReal.prod_div_distrib_of_ne_top (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mobiusRatioStep_ofReal_div β (J s(r, (e i).1)) (bw (e i) true) (bw (e i) false)
    (hbw_nn (e i) true) (hbw_nn (e i) false) (hbw_pos (e i)), branchMarginalRatio_def]
  let cv := (T.deleteEdges {s(r, (e i).1)}).connectedComponentMk (e i).1
  let _ : Fintype cv := Fintype.ofFinite _
  congr 1
  exact (rootMarginalRatio_eq_div_sum cv.toSimpleGraph _ β _ _ _).symm

/-- Log-ratio tree recursion `log R_r^{K, τ} = H_Δ(log R_{w_1}^{K, τ}, …, log R_{w_Δ}^{K, τ})`
when all child marginal ratios lie in `(0, ∞)`. -/
theorem log_rootMarginalRatio_eq_treeLogRatioRecursionH {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (K : Finset V)
    (hrK : r ∉ K) (τ : K → Bool) :
    let _ : Fintype (T.neighborSet r) := Fintype.ofFinite _
    let n := Fintype.card (T.neighborSet r)
    let e : Fin n ≃ T.neighborSet r := (Fintype.equivFin (T.neighborSet r)).symm
    (∀ v : T.neighborSet r,
      branchMarginalRatio T J β r K τ v ≠ 0 ∧ branchMarginalRatio T J β r K τ v ≠ ⊤) →
    Real.log (rootMarginalRatio T J β r K τ).toReal =
      treeLogRatioRecursionH n β (fun i ↦ J s(r, (e i).1))
        (fun i ↦ Real.log (branchMarginalRatio T J β r K τ (e i)).toReal) := by
  intro instN n e hfin
  classical
  rw [rootMarginalRatio_eq_treeRatioRecursionF T hT J β r K hrK τ, treeRatioRecursionF]
  have hstep : ∀ i : Fin n,
      let Ri := branchMarginalRatio T J β r K τ (e i)
      mobiusRatioStep β (J s(r, (e i).1)) Ri =
        ENNReal.ofReal ((Real.exp (β * J s(r, (e i).1) + Real.log Ri.toReal) + 1) /
          (Real.exp (Real.log Ri.toReal) + Real.exp (β * J s(r, (e i).1)))) := fun i ↦ by
    intro Ri
    rcases hfin (e i) with ⟨h0, htop⟩
    have hRi_pos : 0 < Ri.toReal := ENNReal.toReal_pos h0 htop
    rw [mobiusRatioStep, ite_eq_right (fun h ↦ htop h), Real.exp_add, Real.exp_log hRi_pos]
    have hden_pos : 0 < Ri.toReal + Real.exp (β * J s(r, (e i).1)) := by positivity
    rw [ENNReal.ofReal_div_of_pos hden_pos,
      ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hRi_pos.le) zero_le_one,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal htop, ENNReal.ofReal_one,
      ENNReal.ofReal_add hRi_pos.le (Real.exp_pos _).le, ENNReal.ofReal_toReal htop]
  rw [Finset.prod_congr rfl fun i _ ↦ hstep i]
  set f : Fin n → ℝ := fun i ↦
    let Ri := branchMarginalRatio T J β r K τ (e i)
    (Real.exp (β * J s(r, (e i).1) + Real.log Ri.toReal) + 1) /
      (Real.exp (Real.log Ri.toReal) + Real.exp (β * J s(r, (e i).1)))
  have hpos_term : ∀ i : Fin n, 0 < f i := fun _ ↦ by dsimp only [f]; positivity
  have hprod_ofReal : (∏ i : Fin n, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i : Fin n, f i) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hpos_term i).le).symm
  rw [hprod_ofReal, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (hpos_term i).le),
    Real.log_prod (fun i _ ↦ (hpos_term i).ne')]
  rfl

/-! ### 2. Edge influences, signed edge influences, and gradient supremum (`cl:WhatIsGamma`) -/

/-- Edge influence `Γ_e = |1 - exp(β J_e)| / (1 + exp(β J_e))` (`\eqref{eq:whatisgamma}`). -/
noncomputable def edgeInfluence (β J_e : ℝ) : ℝ :=
  |1 - Real.exp (β * J_e)| / (1 + Real.exp (β * J_e))

/-- Definitional unfolding of `edgeInfluence`. -/
theorem edgeInfluence_def (β J_e : ℝ) :
    edgeInfluence β J_e = |1 - Real.exp (β * J_e)| / (1 + Real.exp (β * J_e)) := rfl

/-- Signed edge influence `Γ̂_e = (exp(β J_e) - 1) / (1 + exp(β J_e))`
(`\eqref{eq:defSignedGamma}`). -/
noncomputable def signedEdgeInfluence (β J_e : ℝ) : ℝ :=
  (Real.exp (β * J_e) - 1) / (1 + Real.exp (β * J_e))

/-- Definitional unfolding of `signedEdgeInfluence`. -/
theorem signedEdgeInfluence_def (β J_e : ℝ) :
    signedEdgeInfluence β J_e = (Real.exp (β * J_e) - 1) / (1 + Real.exp (β * J_e)) := rfl

/-- Exact relation `|Γ̂_e| = Γ_e` (`\eqref{eq:SignedVsNormalGamma}`). -/
@[simp, grind =]
theorem abs_signedEdgeInfluence (β J_e : ℝ) :
    |signedEdgeInfluence β J_e| = edgeInfluence β J_e := by
  rw [signedEdgeInfluence, edgeInfluence, abs_div,
    abs_of_pos (by positivity : 0 < 1 + Real.exp (β * J_e)), abs_sub_comm]

/-- Nonnegativity `0 ≤ Γ_e`. -/
theorem edgeInfluence_nonneg (β J_e : ℝ) : 0 ≤ edgeInfluence β J_e := by
  rw [edgeInfluence]; positivity

/-- Strict upper bound `Γ_e < 1`. -/
theorem edgeInfluence_lt_one (β J_e : ℝ) : edgeInfluence β J_e < 1 := by
  rw [edgeInfluence, div_lt_one (by positivity : 0 < 1 + Real.exp (β * J_e))]
  have hexp : 0 < Real.exp (β * J_e) := Real.exp_pos _
  rw [abs_lt]; constructor <;> linarith

/-- Non-strict upper bound `Γ_e ≤ 1`. -/
theorem edgeInfluence_le_one (β J_e : ℝ) : edgeInfluence β J_e ≤ 1 :=
  (edgeInfluence_lt_one β J_e).le

/-- At `β = 0`, `Γ_e = 0`. -/
@[simp, grind =]
theorem edgeInfluence_zero_beta (J_e : ℝ) : edgeInfluence 0 J_e = 0 := by
  simp [edgeInfluence]

/-- At `J_e = 0`, `Γ_e = 0`. -/
@[simp, grind =]
theorem edgeInfluence_zero_coupling (β : ℝ) : edgeInfluence β 0 = 0 := by
  simp [edgeInfluence]

/-- Square identity `Γ_e ^ 2 = ((1 - exp(β J_e)) / (1 + exp(β J_e))) ^ 2`. -/
theorem edgeInfluence_sq_eq (β J_e : ℝ) :
    edgeInfluence β J_e ^ 2 = ((1 - Real.exp (β * J_e)) / (1 + Real.exp (β * J_e))) ^ 2 := by
  rw [edgeInfluence, div_pow, div_pow, sq_abs]

/-- Single-coordinate log-ratio recursion map
`h_e(x) = log ((exp(β J_e + x) + 1) / (exp x + exp(β J_e)))`. -/
noncomputable def logMobiusStep (β J_e x : ℝ) : ℝ :=
  Real.log ((Real.exp (β * J_e + x) + 1) / (Real.exp x + Real.exp (β * J_e)))

/-- Exact derivative formula for `logMobiusStep β J_e` (`cl:WhatIsGamma`). -/
theorem hasDerivAt_logMobiusStep (β J_e x : ℝ) :
    HasDerivAt (logMobiusStep β J_e)
      (-(1 - Real.exp (2 * β * J_e)) * Real.exp x /
        ((Real.exp (β * J_e + x) + 1) * (Real.exp x + Real.exp (β * J_e)))) x := by
  let b := Real.exp (β * J_e)
  have hb_pos : 0 < b := Real.exp_pos _
  have hfn : logMobiusStep β J_e = fun t : ℝ ↦
      Real.log ((b * Real.exp t + 1) / (Real.exp t + b)) := by
    ext t; simp [logMobiusStep, b, Real.exp_add]
  rw [hfn]
  have hd_num : HasDerivAt (fun t : ℝ ↦ b * Real.exp t + 1) (b * Real.exp x) x := by
    simpa using ((Real.hasDerivAt_exp x).const_mul b).add_const 1
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.exp t + b) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).add_const b
  have hden_ne : Real.exp x + b ≠ 0 := by positivity
  have hd_quo : HasDerivAt (fun t : ℝ ↦ (b * Real.exp t + 1) / (Real.exp t + b))
      ((b * Real.exp x * (Real.exp x + b) - (b * Real.exp x + 1) * Real.exp x) /
        (Real.exp x + b) ^ 2) x :=
    hd_num.div hd_den hden_ne
  have hquo_ne : (b * Real.exp x + 1) / (Real.exp x + b) ≠ 0 := by positivity
  convert hd_quo.log hquo_ne using 1
  have hb2 : Real.exp (2 * β * J_e) = b ^ 2 := by
    rw [show 2 * β * J_e = β * J_e + β * J_e by ring, Real.exp_add, sq]
  rw [hb2, show Real.exp (β * J_e + x) = b * Real.exp x by rw [Real.exp_add]]
  have hpos1 : b * Real.exp x + 1 ≠ 0 := by positivity
  field_simp [hden_ne, hpos1]
  ring

/-- Pointwise upper bound `|deriv (logMobiusStep β J_e) x| ≤ edgeInfluence β J_e`. -/
theorem abs_deriv_logMobiusStep_le (β J_e x : ℝ) :
    |deriv (logMobiusStep β J_e) x| ≤ edgeInfluence β J_e := by
  rw [(hasDerivAt_logMobiusStep β J_e x).deriv, edgeInfluence]
  let b := Real.exp (β * J_e)
  let t := Real.exp x
  have hb : 0 < b := Real.exp_pos _
  have ht : 0 < t := Real.exp_pos _
  have hb2 : Real.exp (2 * β * J_e) = b ^ 2 := by
    rw [show 2 * β * J_e = β * J_e + β * J_e by ring, Real.exp_add, sq]
  rw [hb2, show Real.exp (β * J_e + x) = b * t by rw [Real.exp_add]]
  have hden1 : 0 < (b * t + 1) * (t + b) := by positivity
  have hden2 : 0 < 1 + b := by positivity
  rw [abs_div, abs_of_pos hden1, abs_mul, abs_neg, abs_of_pos ht,
    show 1 - b ^ 2 = (1 - b) * (1 + b) by ring, abs_mul, abs_of_pos hden2]
  rw [div_le_div_iff₀ hden1 hden2]
  have hsq : 0 ≤ b * (t - 1) ^ 2 := by positivity
  have hmul : |1 - b| * (1 + b) * t * (1 + b) ≤ |1 - b| * ((b * t + 1) * (t + b)) := by
    nlinarith [abs_nonneg (1 - b)]
  linarith

/-- Attainment at `x = 0`: `|deriv (logMobiusStep β J_e) 0| = edgeInfluence β J_e`. -/
theorem abs_deriv_logMobiusStep_zero (β J_e : ℝ) :
    |deriv (logMobiusStep β J_e) 0| = edgeInfluence β J_e := by
  rw [(hasDerivAt_logMobiusStep β J_e 0).deriv, edgeInfluence]
  let b := Real.exp (β * J_e)
  have hb : 0 < b := Real.exp_pos _
  have hb2 : Real.exp (2 * β * J_e) = b ^ 2 := by
    rw [show 2 * β * J_e = β * J_e + β * J_e by ring, Real.exp_add, sq]
  rw [hb2, add_zero, Real.exp_zero, mul_one,
    show 1 - b ^ 2 = (1 - b) * (1 + b) by ring, abs_div, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < 1 + b),
    abs_of_pos (by positivity : 0 < (b + 1) * (1 + b))]
  have h1b : 1 + b ≠ 0 := by positivity
  field_simp [h1b]
  ring

/-- **Claim `cl:WhatIsGamma` (`\eqref{eq:whatisgamma}`, 1D supremum)**:
`⨆ x : ℝ, |deriv (logMobiusStep β J_e) x| = edgeInfluence β J_e`. -/
theorem sup_abs_deriv_logMobiusStep_eq_edgeInfluence (β J_e : ℝ) :
    (⨆ x : ℝ, |deriv (logMobiusStep β J_e) x|) = edgeInfluence β J_e := by
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun x ↦ abs_deriv_logMobiusStep_le β J_e x
  · rw [← abs_deriv_logMobiusStep_zero β J_e]
    exact le_ciSup
      ⟨edgeInfluence β J_e, Set.forall_mem_range.mpr (abs_deriv_logMobiusStep_le β J_e)⟩ 0

/-- **Claim `cl:WhatIsGamma` (`\eqref{def:OfGammae}` & `\eqref{eq:whatisgamma}`)**:
For every `i : Fin Δ`, `⨆ x, |∂H_Δ / ∂x_i| = edgeInfluence β (J_edge i)`. -/
theorem sup_abs_partialDeriv_treeLogRatioRecursionH (Δ : ℕ) (β : ℝ) (J_edge : Fin Δ → ℝ)
    (i : Fin Δ) :
    (⨆ x : Fin Δ → ℝ,
      |deriv (fun t : ℝ ↦ treeLogRatioRecursionH Δ β J_edge (Function.update x i t)) (x i)|) =
      edgeInfluence β (J_edge i) := by
  have hderiv_eq : ∀ x : Fin Δ → ℝ,
      deriv (fun t : ℝ ↦ treeLogRatioRecursionH Δ β J_edge (Function.update x i t)) (x i) =
        deriv (logMobiusStep β (J_edge i)) (x i) := fun x ↦ by
    have hdecomp : (fun t : ℝ ↦ treeLogRatioRecursionH Δ β J_edge (Function.update x i t)) =
        fun t : ℝ ↦ logMobiusStep β (J_edge i) t +
          ∑ j ∈ Finset.univ.erase i, logMobiusStep β (J_edge j) (x j) := by
      ext t
      rw [treeLogRatioRecursionH, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, logMobiusStep]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hdecomp]
    exact ((hasDerivAt_logMobiusStep β (J_edge i) (x i)).add_const _).deriv.trans
      (hasDerivAt_logMobiusStep β (J_edge i) (x i)).deriv.symm
  simp_rw [hderiv_eq]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun x ↦ abs_deriv_logMobiusStep_le β (J_edge i) (x i)
  · rw [← abs_deriv_logMobiusStep_zero β (J_edge i)]
    refine le_ciSup
      ⟨edgeInfluence β (J_edge i), Set.forall_mem_range.mpr fun x ↦
        abs_deriv_logMobiusStep_le β (J_edge i) (x i)⟩ (fun _ ↦ 0)

end TreeRecursions

end Papers.arxiv_2302_11657
