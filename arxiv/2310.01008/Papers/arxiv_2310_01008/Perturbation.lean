module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Arthur Dumas, Sven
   Schewe, "An Objective Improvement Approach to Solving Discounted Payoff Games",
   arXiv:2310.01008, https://arxiv.org/abs/2310.01008, DOI:
   https://doi.org/10.4204/EPTCS.390.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2310_01008.ObjectiveImprovement
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Gap Bounds, Weight Perturbations, and Almost-Sure Sharpness and Improvingness

This module formalizes Section 5.4 (`Making Games Sharp and Improving`, `ssec:sharpeing`) of
Dell'Erba, Dumas, and Schewe, *An Objective Improvement Approach to Solving Discounted Payoff Games*
(`arXiv:2310.01008`).

Uniform independent sampling on bounded real intervals is represented using the canonical product
measure `MeasureTheory.Measure.pi` over `TauCeti.Probability.uniformMeasure`.

## Main definitions

- `DiscountedPayoffGame.strategyGap`, `gameGap`: The gap $\gamma_\sigma$ of a non-co-optimal
  strategy and the gap $\gamma$ of a DPG.
- `DiscountedPayoffGame.withWeight`, `perturbWeight`: Replacing or perturbing edge weights of a
  DPG while keeping vertices, owners, edges, and discount factors fixed.
- `DiscountedPayoffGame.extendEdgeWeights`: Extending a map `G.Edge → ℝ` of edge offset factors to
  `V × V → ℝ`.

## Main results

- `DiscountedPayoffGame.lem_gap_perturbation` (Lemma 3 / `\label{lem9}`): Perturbing every edge
  weight by at most $\frac{1 - \lambda^*}{3}\gamma$ preserves co-optimality (every co-optimal
  strategy of the perturbed game is co-optimal for the original game).
- `DiscountedPayoffGame.lem_ae_sharp` (Lemma 4 / `\label{l10}`): Adding independent uniform noise
  on $(-\varepsilon, \varepsilon)$ ($\varepsilon > 0$) to every edge weight almost surely produces
  a sharp DPG (also proved for arbitrary independent atomless probability measures in
  `ae_isSharp_perturbWeight`).
- `DiscountedPayoffGame.cor_gap_and_ae_sharp` (Corollary 2, Section 5.4): For
  $0 < \varepsilon \le \frac{1 - \lambda^*}{3}\gamma$, adding independent uniform noise on
  $(-\varepsilon, \varepsilon)$ yields a game that is almost surely sharp and whose co-optimal
  strategies are co-optimal for the original game.
- `DiscountedPayoffGame.thm_ae_improving` and `thm_ae_improving_uniform` (Theorem 4 /
  `\label{t13}`): For a sharp DPG and independent atomless distributions on $(0, \infty)$ (in
  particular uniform on $(a, b)$ with $0 < a < b$), almost surely all distinct feasible bases have
  pairwise distinct objective values for every strategy, and the DPG is improving.
-/

public section

namespace Papers.arxiv_2310_01008

namespace DiscountedPayoffGame

open MeasureTheory

variable {V : Type*} [Fintype V]

/-! ### Strategy Gap, Game Gap, and Weight Perturbations (Lemma 3 / `\label{lem9}`) -/

/-- The gap $\gamma_\sigma = -\min \{ \mathrm{offset}(\mathrm{val}(\sigma), e) \mid e \in E \}$
of a joint strategy `σ` (Section 5.4). -/
noncomputable def strategyGap (G : DiscountedPayoffGame V) (σ : G.JointStrategy) : ℝ :=
  -(if h : G.edges.Nonempty then G.edges.inf' h (fun e ↦ G.offset σ.val e) else 0)

theorem exists_offset_eq_neg_strategyGap {G : DiscountedPayoffGame V} (σ : G.JointStrategy)
    (hE : G.edges.Nonempty) : ∃ e ∈ G.edges, -G.offset σ.val e = G.strategyGap σ := by
  unfold strategyGap
  simp only [hE, ↓reduceDIte]
  obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hE (fun e ↦ G.offset σ.val e)
  exact ⟨e, he, by linarith⟩

theorem strategyGap_pos_of_not_isCoOptimal {G : DiscountedPayoffGame V} {σ : G.JointStrategy}
    (hnc : ¬ σ.IsCoOptimal) : 0 < G.strategyGap σ := by
  rw [isCoOptimal_iff_satisfiesH_val, satisfiesH_iff] at hnc
  push Not at hnc
  obtain ⟨e, he, hneg⟩ := hnc
  have hE : G.edges.Nonempty := ⟨e, he⟩
  unfold strategyGap
  simp only [hE, ↓reduceDIte]
  have hle : G.edges.inf' hE (fun e' ↦ G.offset σ.val e') ≤ G.offset σ.val e :=
    Finset.inf'_le (fun e' ↦ G.offset σ.val e') he
  linarith

/-- The finite set of non-co-optimal joint strategies of `G`. -/
noncomputable def nonCoOptimalStrategies (G : DiscountedPayoffGame V) :
    Finset G.JointStrategy := by
  classical
  exact Finset.univ.filter fun σ ↦ ¬ σ.IsCoOptimal

theorem nonCoOptimalStrategies_nonempty {G : DiscountedPayoffGame V}
    (hnc : ∃ σ : G.JointStrategy, ¬ σ.IsCoOptimal) :
    G.nonCoOptimalStrategies.Nonempty := by
  classical
  obtain ⟨σ, hσ⟩ := hnc
  exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩

/-- The gap $\gamma = \min \{ \gamma_\sigma \mid \sigma \text{ not co-optimal} \}$ of a DPG `G`
having at least one non-co-optimal strategy (Section 5.4, Footnote 2). -/
noncomputable def gameGap (G : DiscountedPayoffGame V)
    (hnc : ∃ σ : G.JointStrategy, ¬ σ.IsCoOptimal) : ℝ :=
  G.nonCoOptimalStrategies.inf' (G.nonCoOptimalStrategies_nonempty hnc) G.strategyGap

theorem gameGap_pos {G : DiscountedPayoffGame V}
    (hnc : ∃ σ : G.JointStrategy, ¬ σ.IsCoOptimal) : 0 < G.gameGap hnc := by
  classical
  unfold gameGap
  rw [Finset.lt_inf'_iff]
  intro σ hσ
  exact G.strategyGap_pos_of_not_isCoOptimal (Finset.mem_filter.mp hσ).2

theorem gameGap_le_strategyGap {G : DiscountedPayoffGame V}
    (hnc : ∃ σ : G.JointStrategy, ¬ σ.IsCoOptimal) {σ : G.JointStrategy}
    (hσ : ¬ σ.IsCoOptimal) : G.gameGap hnc ≤ G.strategyGap σ := by
  classical
  unfold gameGap
  exact Finset.inf'_le G.strategyGap (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)

/-- Replacing the edge weight function of `G` with `w'` while preserving owners, edges, and
discount factors. -/
def withWeight (G : DiscountedPayoffGame V) (w' : V × V → ℝ) : DiscountedPayoffGame V where
  owner := G.owner
  edges := G.edges
  no_sinks := G.no_sinks
  weight := w'
  discount := G.discount
  discount_nonneg := G.discount_nonneg
  discount_lt_one := G.discount_lt_one

theorem withWeight_owner (G : DiscountedPayoffGame V) (w' : V × V → ℝ) :
    (G.withWeight w').owner = G.owner := by rfl

theorem withWeight_edges (G : DiscountedPayoffGame V) (w' : V × V → ℝ) :
    (G.withWeight w').edges = G.edges := by rfl

theorem withWeight_weight (G : DiscountedPayoffGame V) (w' : V × V → ℝ) :
    (G.withWeight w').weight = w' := by rfl

theorem withWeight_discount (G : DiscountedPayoffGame V) (w' : V × V → ℝ) :
    (G.withWeight w').discount = G.discount := by rfl

/-- Transport a joint strategy between two games with the same edge set. -/
def JointStrategy.castEdges {G₁ G₂ : DiscountedPayoffGame V} (h : G₁.edges = G₂.edges)
    (σ : G₁.JointStrategy) : G₂.JointStrategy where
  toFun := σ.toFun
  mem_edges v := h ▸ σ.mem_edges v

/-- Perturbing the edge weights of `G` by adding `δ e` to every edge `e ∈ G.edges`. -/
noncomputable def perturbWeight (G : DiscountedPayoffGame V) (δ : G.Edge → ℝ) :
    DiscountedPayoffGame V := by
  classical
  exact G.withWeight fun e ↦ if h : e ∈ G.edges then G.weight e + δ ⟨e, h⟩ else G.weight e

theorem perturbWeight_owner (G : DiscountedPayoffGame V) (δ : G.Edge → ℝ) :
    (G.perturbWeight δ).owner = G.owner := by
  classical
  simp [perturbWeight, withWeight_owner]

theorem perturbWeight_edges (G : DiscountedPayoffGame V) (δ : G.Edge → ℝ) :
    (G.perturbWeight δ).edges = G.edges := by
  classical
  simp [perturbWeight, withWeight_edges]

theorem perturbWeight_discount (G : DiscountedPayoffGame V) (δ : G.Edge → ℝ) :
    (G.perturbWeight δ).discount = G.discount := by
  classical
  simp [perturbWeight, withWeight_discount]

theorem perturbWeight_weight_of_mem (G : DiscountedPayoffGame V) (δ : G.Edge → ℝ)
    {e : V × V} (he : e ∈ G.edges) :
    (G.perturbWeight δ).weight e = G.weight e + δ ⟨e, he⟩ := by
  classical
  simp [perturbWeight, withWeight, he]

theorem abs_val_sub_withWeight_val_le {G : DiscountedPayoffGame V} {w' : V × V → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ e ∈ G.edges, |G.weight e - w' e| ≤ δ)
    (σ : G.JointStrategy) (v : V) :
    let σ' : (G.withWeight w').JointStrategy := σ.castEdges (G.withWeight_edges w').symm
    |σ.val v - σ'.val v| ≤ δ / (1 - G.contraction) := by
  intro σ'
  have h1 : σ.val v - σ'.val v =
      ∑' i : ℕ, (G.weight ((σ.play v).edge i) - w' ((σ.play v).edge i)) *
        (σ.play v).cumDiscount i := by
    have hedge : ∀ i : ℕ, (σ'.play v).edge i = (σ.play v).edge i := by
      intro i
      rw [σ'.play_edge, σ.play_edge]
      rfl
    have hcum : ∀ i : ℕ, (σ'.play v).cumDiscount i = (σ.play v).cumDiscount i := by
      intro i
      rw [Play.cumDiscount_eq_prod, Play.cumDiscount_eq_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hedge j, G.withWeight_discount]
    rw [σ.val_eq_outcome, σ'.val_eq_outcome, Play.outcome_eq_tsum, Play.outcome_eq_tsum]
    rw [← (σ.play v).summable_term.tsum_sub (σ'.play v).summable_term]
    congr 1
    ext i
    rw [hedge i, hcum i, G.withWeight_weight]
    ring
  rw [h1]
  have hgeom : Summable fun i : ℕ ↦ δ * G.contraction ^ i :=
    (summable_geometric_of_lt_one G.contraction_nonneg G.contraction_lt_one).mul_left δ
  have hbound : ∀ i : ℕ,
      ‖(G.weight ((σ.play v).edge i) - w' ((σ.play v).edge i)) * (σ.play v).cumDiscount i‖ ≤
        δ * G.contraction ^ i := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((σ.play v).cumDiscount_nonneg i)]
    exact mul_le_mul (hw _ ((σ.play v).mem_edges i)) ((σ.play v).cumDiscount_le_pow i)
      ((σ.play v).cumDiscount_nonneg i) hδ
  have hsumm : Summable fun i : ℕ ↦
      ‖(G.weight ((σ.play v).edge i) - w' ((σ.play v).edge i)) * (σ.play v).cumDiscount i‖ :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hbound hgeom
  calc |∑' i : ℕ, (G.weight ((σ.play v).edge i) - w' ((σ.play v).edge i)) *
          (σ.play v).cumDiscount i|
      = ‖∑' i : ℕ, (G.weight ((σ.play v).edge i) - w' ((σ.play v).edge i)) *
          (σ.play v).cumDiscount i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i : ℕ, ‖(G.weight ((σ.play v).edge i) - w' ((σ.play v).edge i)) *
          (σ.play v).cumDiscount i‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' i : ℕ, δ * G.contraction ^ i := hsumm.tsum_le_tsum hbound hgeom
    _ = δ * ∑' i : ℕ, G.contraction ^ i := tsum_mul_left
    _ = δ * (1 - G.contraction)⁻¹ := by
        rw [tsum_geometric_of_lt_one G.contraction_nonneg G.contraction_lt_one]
    _ = δ / (1 - G.contraction) := by rw [div_eq_mul_inv]

/-- **Lemma 3**: Let $\mathcal{G}$ be a DPG with contraction $\lambda^*$ and gap
$\gamma$, and let $\mathcal{G}'$ differ from $\mathcal{G}$ only in its edge weights $w'$ such that
$|w_e - w'_e| \le \frac{1 - \lambda^*}{3}\gamma$ for all $e \in E$. Then every joint co-optimal
strategy of $\mathcal{G}'$ is also co-optimal for $\mathcal{G}$. -/
theorem lem_gap_perturbation {G : DiscountedPayoffGame V}
    (hnc : ∃ σ : G.JointStrategy, ¬ σ.IsCoOptimal) {w' : V × V → ℝ}
    (hw : ∀ e ∈ G.edges, |G.weight e - w' e| ≤ (1 - G.contraction) / 3 * G.gameGap hnc)
    (σ' : (G.withWeight w').JointStrategy) (hcoopt' : σ'.IsCoOptimal) :
    (σ'.castEdges (G.withWeight_edges w')).IsCoOptimal := by
  by_contra hnotcoopt
  let σ : G.JointStrategy := σ'.castEdges (G.withWeight_edges w')
  have hσ'_eq : σ.castEdges (G.withWeight_edges w').symm = σ' := by
    ext v; rfl
  have hγ_pos : 0 < G.gameGap hnc := G.gameGap_pos hnc
  have h1m_pos : 0 < 1 - G.contraction := by linarith [G.contraction_lt_one]
  have hδ_nonneg : 0 ≤ (1 - G.contraction) / 3 * G.gameGap hnc := by positivity
  -- Since `σ` is not co-optimal, `G.edges` is nonempty and some edge `e` attains `strategyGap σ`.
  have hE : G.edges.Nonempty := by
    have h0 := hnotcoopt
    rw [isCoOptimal_iff_satisfiesH_val, satisfiesH_iff] at h0
    push Not at h0
    obtain ⟨e, he, _⟩ := h0
    exact ⟨e, he⟩
  obtain ⟨e, heE, he_gap⟩ := G.exists_offset_eq_neg_strategyGap σ hE
  have hgap_ge : G.gameGap hnc ≤ -G.offset σ.val e := by
    rw [he_gap]
    exact G.gameGap_le_strategyGap hnc hnotcoopt
  -- Valuation difference bound: `|σ.val u - σ'.val u| ≤ γ / 3` for all `u`.
  have hval_diff : ∀ u : V, |σ.val u - σ'.val u| ≤ G.gameGap hnc / 3 := by
    intro u
    have h := G.abs_val_sub_withWeight_val_le hδ_nonneg hw σ u
    dsimp only at h
    rw [hσ'_eq] at h
    have hcalc : (1 - G.contraction) / 3 * G.gameGap hnc / (1 - G.contraction) =
        G.gameGap hnc / 3 := by
      have hne : 1 - G.contraction ≠ 0 := ne_of_gt h1m_pos
      field_simp [hne]
    rw [hcalc] at h
    exact h
  -- Offset difference bound: `|offset'(σ'.val, e) - offset(σ.val, e)| ≤ (2 / 3) * γ < γ`.
  have hoff_diff : |(G.withWeight w').offset σ'.val e - G.offset σ.val e| ≤
      2 / 3 * G.gameGap hnc := by
    have hdiff_eq : |(G.withWeight w').offset σ'.val e - G.offset σ.val e| =
        |(σ.val e.1 - σ'.val e.1) - (G.weight e - w' e) -
          G.discount e * (σ.val e.2 - σ'.val e.2)| := by
      cases hv : G.owner e.1
      · have hv' : (G.withWeight w').owner e.1 = .min := by rw [G.withWeight_owner]; exact hv
        rw [(G.withWeight w').offset_of_min hv', G.offset_of_min hv,
          G.withWeight_weight, G.withWeight_discount]
        congr 1; ring
      · have hv' : (G.withWeight w').owner e.1 = .max := by rw [G.withWeight_owner]; exact hv
        rw [(G.withWeight w').offset_of_max hv', G.offset_of_max hv,
          G.withWeight_weight, G.withWeight_discount]
        rw [← abs_neg]
        congr 1; ring
    rw [hdiff_eq]
    have htri :
        |(σ.val e.1 - σ'.val e.1) - (G.weight e - w' e) -
          G.discount e * (σ.val e.2 - σ'.val e.2)| ≤
        |σ.val e.1 - σ'.val e.1| + |G.weight e - w' e| +
          G.discount e * |σ.val e.2 - σ'.val e.2| := by
      have h1 := abs_sub ((σ.val e.1 - σ'.val e.1) - (G.weight e - w' e))
        (G.discount e * (σ.val e.2 - σ'.val e.2))
      have h2 := abs_sub (σ.val e.1 - σ'.val e.1) (G.weight e - w' e)
      rw [abs_mul, abs_of_nonneg (G.discount_nonneg e heE)] at h1
      linarith
    have h3 : G.discount e * |σ.val e.2 - σ'.val e.2| ≤ G.contraction * (G.gameGap hnc / 3) :=
      mul_le_mul (G.discount_le_contraction heE) (hval_diff e.2) (abs_nonneg _)
        G.contraction_nonneg
    have h4 := hval_diff e.1
    have h5 := hw e heE
    linarith
  have hoff_neg : (G.withWeight w').offset σ'.val e < 0 := by
    have hle := (abs_sub_le_iff.mp hoff_diff).1
    linarith
  have hfeas' : 0 ≤ (G.withWeight w').offset σ'.val e :=
    (satisfiesH_iff (G.withWeight w') σ'.val).mp
      ((isCoOptimal_iff_satisfiesH_val σ').mp hcoopt') e (by rw [G.withWeight_edges]; exact heE)
  linarith

/-! ### Measure-Theoretic Null-Graph Lemma on Product Spaces -/

private lemma uniformMeasure_singleton_zero {a b : ℝ} (x : ℝ) :
    TauCeti.Probability.uniformMeasure a b {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : ({x} : Set ℝ) ∩ Set.Ioc a b ⊆ {x} := Set.inter_subset_left
  have hvol : volume (({x} : Set ℝ) ∩ Set.Ioc a b) = 0 :=
    measure_mono_null hsub Real.volume_singleton
  rw [hvol, mul_zero]

/-- On a finite product of atomless probability measures on `ℝ`, the graph
`{x | x i₀ = F (x|_{≠i₀})}` of any measurable function `F` of the remaining coordinates has
measure `0`. -/
private lemma measure_pi_setOf_coord_eq_zero {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hnoatom : ∀ i (x : ℝ), μ i {x} = 0) (i₀ : ι)
    {F : ({ i : ι // i ≠ i₀ } → ℝ) → ℝ} (hF : Measurable F) :
    Measure.pi μ { x : ι → ℝ | x i₀ = F (fun j ↦ x j.1) } = 0 := by
  classical
  let p : ι → Prop := fun i ↦ i = i₀
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd μ p
  let T : Set (({ i : ι // p i } → ℝ) × ({ i : ι // ¬ p i } → ℝ)) :=
    { z | z.1 = fun _ ↦ F z.2 }
  have hT_meas : MeasurableSet T :=
    measurableSet_eq_fun measurable_fst (Measurable.of_eval fun _ ↦ hF.comp measurable_snd)
  have hpre : e ⁻¹' T = { x : ι → ℝ | x i₀ = F (fun j ↦ x j.1) } := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, e,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
    constructor
    · intro h
      exact congr_fun h ⟨i₀, rfl⟩
    · intro h
      ext ⟨i, hi⟩
      change x i = F (fun j ↦ x j.1)
      rw [hi]
      exact h
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply_symm hT_meas]
  trans (∫⁻ _ : { i : ι // ¬ p i } → ℝ, 0 ∂Measure.pi fun i : { i : ι // ¬ p i } ↦ μ i.1)
  · refine lintegral_congr fun y ↦ ?_
    have hset : ((fun g ↦ (g, y)) ⁻¹' T) = ({fun _ ↦ F y} : Set (Subtype p → ℝ)) := by
      ext g
      simp [T]
    rw [hset]
    have hpi : ({fun _ ↦ F y} : Set (Subtype p → ℝ)) = Set.univ.pi fun _ ↦ {F y} := by
      ext h
      simp [funext_iff]
    rw [hpi, @Measure.pi_pi _ _ (Subtype.fintype p)]
    refine Finset.prod_eq_zero (@Finset.mem_univ (Subtype p) (Subtype.fintype p) ⟨i₀, rfl⟩) ?_
    exact hnoatom i₀ (F y)
  · simp

/-! ### Almost-Sure Sharpness (Lemma 4 / `\label{l10}` and Corollary 2) -/

/-- General atomless version of Lemma 4: perturbing every edge weight independently
by any atomless probability distributions almost surely yields a sharp DPG. -/
theorem ae_isSharp_perturbWeight (G : DiscountedPayoffGame V)
    (μ : G.Edge → Measure ℝ) [∀ e, IsProbabilityMeasure (μ e)]
    (hnoatom : ∀ e (x : ℝ), μ e {x} = 0) :
    ∀ᵐ δ ∂Measure.pi μ, (G.perturbWeight δ).IsSharp := by
  classical
  -- For any fixed pair of distinct bases `b₁ ≠ b₂` of `G`, `basisVal b₁ ≠ basisVal b₂` a.s.
  let BasePairs : Finset (Finset (V × V) × Finset (V × V)) :=
    (G.edges.powerset ×ˢ G.edges.powerset).filter fun bp ↦
      G.IsBasis bp.1 ∧ G.IsBasis bp.2 ∧ bp.1 ≠ bp.2
  have hpair_ae : ∀ bp ∈ BasePairs,
      ∀ᵐ δ ∂Measure.pi μ,
        ∀ (hb₁ : (G.perturbWeight δ).IsBasis bp.1) (hb₂ : (G.perturbWeight δ).IsBasis bp.2),
          (G.perturbWeight δ).basisVal bp.1 hb₁ ≠ (G.perturbWeight δ).basisVal bp.2 hb₂ := by
    intro ⟨b₁, b₂⟩ hbp
    have hmem := (Finset.mem_filter.mp hbp).2
    have hb₁ : G.IsBasis b₁ := hmem.1
    have hb₂ : G.IsBasis b₂ := hmem.2.1
    have hne : b₁ ≠ b₂ := hmem.2.2
    -- Since `b₁.card = b₂.card` and `b₁ ≠ b₂`, there is an edge `e₀ ∈ b₁ \ b₂`.
    have hex_diff : ∃ e₀ ∈ b₁, e₀ ∉ b₂ := by
      by_contra hall
      push Not at hall
      have hsub : b₁ ⊆ b₂ := fun e he ↦ hall e he
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hb₁.card_eq, hb₂.card_eq]))
    obtain ⟨e₀, he₀_b₁, he₀_not_b₂⟩ := hex_diff
    let i₀ : G.Edge := ⟨e₀, hb₁.subset he₀_b₁⟩
    -- Define `F(rest)` as the unique value of `δ i₀` making `e₀` sharp at `basisVal b₂`.
    let extendZero : ({ i : G.Edge // i ≠ i₀ } → ℝ) → (G.Edge → ℝ) :=
      fun rest i ↦ if h : i = i₀ then 0 else rest ⟨i, h⟩
    have hb₂_ext : ∀ rest, (G.perturbWeight (extendZero rest)).IsBasis b₂ := by
      intro rest
      exact (isBasis_congr_edges_discount (G₁ := G) (G₂ := G.perturbWeight (extendZero rest))
        (G.perturbWeight_edges _).symm
        (fun e _ ↦ by rw [G.perturbWeight_discount]) b₂).mp hb₂
    let val₂Fun : ({ i : G.Edge // i ≠ i₀ } → ℝ) → (V → ℝ) :=
      fun rest ↦ (G.perturbWeight (extendZero rest)).basisVal b₂ (hb₂_ext rest)
    let F : ({ i : G.Edge // i ≠ i₀ } → ℝ) → ℝ :=
      fun rest ↦ val₂Fun rest e₀.1 - G.discount e₀ * val₂Fun rest e₀.2 - G.weight e₀
    -- Show `F` is continuous (hence measurable) via `G.basisLinearEquiv b₂ hb₂`.
    have hval₂_eq_equiv : ∀ rest,
        val₂Fun rest = (G.basisLinearEquiv b₂ hb₂).symm
          (fun e : b₂ ↦ playerSign (G.owner e.1.1) *
            (G.weight e.1 + extendZero rest ⟨e.1, hb₂.subset e.2⟩)) := by
      intro rest
      apply ((G.isBasis_iff_injective b₂).mp hb₂).2.2
      ext ⟨e, he⟩
      rw [G.basisLinearMap_apply, G.basisLinearMap_apply]
      have h1 := (G.perturbWeight (extendZero rest)).offset_basisVal_of_mem (hb₂_ext rest) he
      rw [offset_eq_edgeDual_sub] at h1
      have h2 := congr_fun ((G.basisLinearEquiv b₂ hb₂).apply_symm_apply
        (fun e' : b₂ ↦ playerSign (G.owner e'.1.1) *
          (G.weight e'.1 + extendZero rest ⟨e'.1, hb₂.subset e'.2⟩))) ⟨e, he⟩
      rw [G.basisLinearEquiv_apply hb₂] at h2
      have hdual_eq : (G.perturbWeight (extendZero rest)).edgeDual e (val₂Fun rest) =
          G.edgeDual e (val₂Fun rest) := by
        rw [edgeDual_apply, edgeDual_apply, G.perturbWeight_owner, G.perturbWeight_discount]
      have hrhs_eq : (G.perturbWeight (extendZero rest)).edgeRhs e =
          playerSign (G.owner e.1) * (G.weight e + extendZero rest ⟨e, hb₂.subset he⟩) := by
        rw [edgeRhs_eq, G.perturbWeight_owner, G.perturbWeight_weight_of_mem _ (hb₂.subset he)]
      rw [hdual_eq, hrhs_eq] at h1
      linarith
    have hcont_val₂ : Continuous val₂Fun := by
      have hfun_eq : val₂Fun = fun rest ↦ (G.basisLinearEquiv b₂ hb₂).symm
          (fun e : b₂ ↦ playerSign (G.owner e.1.1) *
            (G.weight e.1 + extendZero rest ⟨e.1, hb₂.subset e.2⟩)) :=
        funext hval₂_eq_equiv
      rw [hfun_eq]
      refine (G.basisLinearEquiv b₂ hb₂).symm.toLinearMap.continuous_of_finiteDimensional.comp ?_
      refine continuous_pi fun e ↦ continuous_const.mul (continuous_const.add ?_)
      dsimp only [extendZero]
      split_ifs with h
      · exact continuous_const
      · exact continuous_apply _
    have hF_meas : Measurable F :=
      (((continuous_apply e₀.1).comp hcont_val₂).sub
        (continuous_const.mul ((continuous_apply e₀.2).comp hcont_val₂))).sub
        continuous_const |>.measurable
    -- Show bad `δ` lies in `{ δ | δ i₀ = F (fun j ↦ δ j.1) }`, which has measure `0`.
    have hnull : Measure.pi μ { δ : G.Edge → ℝ | δ i₀ = F (fun j ↦ δ j.1) } = 0 :=
      measure_pi_setOf_coord_eq_zero μ hnoatom i₀ hF_meas
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro δ hbad
    simp only [Set.mem_ofPred_eq] at hbad ⊢
    push Not at hbad
    obtain ⟨hb₁', hb₂', hval_eq⟩ := hbad
    -- Because `e₀ ∉ b₂`, `basisVal b₂` agrees with `val₂Fun (fun j ↦ δ j.1)`.
    have hval₂_indep :
        (G.perturbWeight δ).basisVal b₂ hb₂' = val₂Fun (fun j ↦ δ j.1) := by
      apply basisVal_congr_weight (G₁ := G.perturbWeight δ)
        (G₂ := G.perturbWeight (extendZero fun j ↦ δ j.1))
        (fun e _ ↦ by rw [G.perturbWeight_discount, G.perturbWeight_discount])
        hb₂' (hb₂_ext (fun j ↦ δ j.1))
      intro e he
      have heE : e ∈ G.edges := hb₂.subset he
      have hne_i₀ : (⟨e, heE⟩ : G.Edge) ≠ i₀ := by
        intro h
        have heq : e = e₀ := congr_arg Subtype.val h
        exact he₀_not_b₂ (heq ▸ he)
      rw [G.perturbWeight_weight_of_mem δ heE, G.perturbWeight_weight_of_mem _ heE]
      simp [extendZero, hne_i₀]
    have hsharp_e₀ := (G.perturbWeight δ).offset_basisVal_of_mem hb₁' he₀_b₁
    rw [offset_eq_zero_iff, hval_eq, hval₂_indep,
      G.perturbWeight_weight_of_mem δ (hb₁.subset he₀_b₁),
      G.perturbWeight_discount] at hsharp_e₀
    dsimp only [F]
    linarith
  have hall_ae : ∀ᵐ δ ∂Measure.pi μ, ∀ bp ∈ BasePairs,
      ∀ (hb₁ : (G.perturbWeight δ).IsBasis bp.1) (hb₂ : (G.perturbWeight δ).IsBasis bp.2),
        (G.perturbWeight δ).basisVal bp.1 hb₁ ≠ (G.perturbWeight δ).basisVal bp.2 hb₂ :=
    (ae_ball_iff BasePairs.countable_toSet).mpr hpair_ae
  filter_upwards [hall_ae] with δ hδ
  rw [isSharp_iff_basisVal_injOn_feasible]
  intro b₁ b₂ hb₁' hb₂' _ _ hval_eq
  by_contra hne
  have hb₁ : G.IsBasis b₁ :=
    (isBasis_congr_edges_discount (G₁ := G) (G₂ := G.perturbWeight δ)
      (G.perturbWeight_edges δ).symm (fun _ _ ↦ by rw [G.perturbWeight_discount]) b₁).mpr hb₁'
  have hb₂ : G.IsBasis b₂ :=
    (isBasis_congr_edges_discount (G₁ := G) (G₂ := G.perturbWeight δ)
      (G.perturbWeight_edges δ).symm (fun _ _ ↦ by rw [G.perturbWeight_discount]) b₂).mpr hb₂'
  have hmem : (b₁, b₂) ∈ BasePairs := by
    simp only [BasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hb₁.subset, hb₂.subset⟩, hb₁, hb₂, hne⟩
  exact hδ (b₁, b₂) hmem hb₁' hb₂' hval_eq

/-- **Lemma 4**: Adding independently uniformly at random drawn values from
$(-\varepsilon, \varepsilon)$ ($\varepsilon > 0$) to every edge weight of a DPG $\mathcal{G}$
almost surely yields a sharp DPG. -/
theorem lem_ae_sharp (G : DiscountedPayoffGame V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ δ ∂Measure.pi (fun _ : G.Edge ↦ TauCeti.Probability.uniformMeasure (-ε) ε),
      (G.perturbWeight δ).IsSharp := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-ε) ε) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  exact G.ae_isSharp_perturbWeight
    (fun _ ↦ TauCeti.Probability.uniformMeasure (-ε) ε)
    (fun _ x ↦ uniformMeasure_singleton_zero x)

/-- **Corollary 2** (Section 5.4): Adding independent uniform noise from $(-\varepsilon,
\varepsilon)$ with $0 < \varepsilon \le \frac{1 - \lambda^*}{3}\gamma$ to every edge weight almost
surely yields a sharp DPG $\mathcal{G}'$ such that every co-optimal strategy of $\mathcal{G}'$ is
co-optimal for $\mathcal{G}$. -/
theorem cor_gap_and_ae_sharp (G : DiscountedPayoffGame V)
    (hnc : ∃ σ : G.JointStrategy, ¬ σ.IsCoOptimal) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - G.contraction) / 3 * G.gameGap hnc) :
    ∀ᵐ δ ∂Measure.pi (fun _ : G.Edge ↦ TauCeti.Probability.uniformMeasure (-ε) ε),
      (G.perturbWeight δ).IsSharp ∧
      ∀ σ' : (G.perturbWeight δ).JointStrategy, σ'.IsCoOptimal →
        (σ'.castEdges (G.perturbWeight_edges δ)).IsCoOptimal := by
  classical
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-ε) ε) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let μ := Measure.pi (fun _ : G.Edge ↦ TauCeti.Probability.uniformMeasure (-ε) ε)
  have hbox : ∀ᵐ δ ∂μ, ∀ e : G.Edge, δ e ∈ Set.Ioc (-ε) ε := by
    have hrect : μ (Set.univ.pi fun _ : G.Edge ↦ Set.Ioc (-ε) ε)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
      rw [Measure.pi_pi]
      have h1 : TauCeti.Probability.uniformMeasure (-ε) ε (Set.Ioc (-ε) ε) = 1 := by
        have hcompl : TauCeti.Probability.uniformMeasure (-ε) ε (Set.Ioc (-ε) ε)ᶜ = 0 :=
          ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
        have hprob := prob_compl_eq_one_sub
          (μ := TauCeti.Probability.uniformMeasure (-ε) ε)
          (measurableSet_Ioc (a := -ε) (b := ε))
        rw [hcompl] at hprob
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hprob.symm)
      simp [h1]
    have hae : ∀ᵐ δ ∂μ, δ ∈ Set.univ.pi fun _ : G.Edge ↦ Set.Ioc (-ε) ε := ae_iff.mpr hrect
    filter_upwards [hae] with δ hδ e
    exact hδ e (Set.mem_univ e)
  filter_upwards [G.lem_ae_sharp hε_pos, hbox] with δ hsharp hδ_mem
  refine ⟨hsharp, fun σ' hcoopt' ↦ ?_⟩
  let w' : V × V → ℝ := fun e ↦ if h : e ∈ G.edges then G.weight e + δ ⟨e, h⟩ else G.weight e
  have hw : ∀ e ∈ G.edges, |G.weight e - w' e| ≤
      (1 - G.contraction) / 3 * G.gameGap hnc := by
    intro e he
    have hw' : w' e = G.weight e + δ ⟨e, he⟩ := by simp [w', he]
    rw [hw']
    have hsub : G.weight e - (G.weight e + δ ⟨e, he⟩) = -δ ⟨e, he⟩ := by ring
    rw [hsub, abs_neg]
    have hmem := hδ_mem ⟨e, he⟩
    have habs : |δ ⟨e, he⟩| ≤ ε := abs_le.mpr ⟨le_of_lt hmem.1, hmem.2⟩
    exact le_trans habs hε_le
  exact G.lem_gap_perturbation hnc hw σ' hcoopt'

/-! ### Almost-Sure Improvingness via Random Offset Factors (Theorem 4 / `\label{t13}`) -/

/-- Extending a family of edge offset factors `α : G.Edge → ℝ` to `V × V → ℝ` (default `1` off
`G.edges`). -/
noncomputable def extendEdgeWeights (G : DiscountedPayoffGame V) (α : G.Edge → ℝ)
    (e : V × V) : ℝ := by
  classical
  exact if h : e ∈ G.edges then α ⟨e, h⟩ else 1

theorem extendEdgeWeights_of_mem (G : DiscountedPayoffGame V) (α : G.Edge → ℝ)
    {e : V × V} (he : e ∈ G.edges) : G.extendEdgeWeights α e = α ⟨e, he⟩ := by
  classical
  simp [extendEdgeWeights, he]

/-- Key algebraic lemma in the proof of Theorem 4 (`\label{t13}`, lines 683–690):
for any strategy `σ` and any two distinct valuations `val₁ ≠ val₂`, there exists a vertex `v`
whose strategy edge `(v, σ v)` has strictly different offsets at `val₁` and `val₂`. -/
theorem exists_offset_ne_of_val_ne (G : DiscountedPayoffGame V) (σ : G.JointStrategy)
    {val₁ val₂ : V → ℝ} (hne : val₁ ≠ val₂) :
    ∃ v : V, G.offset val₁ (v, σ.toFun v) ≠ G.offset val₂ (v, σ.toFun v) := by
  by_contra hall
  push Not at hall
  have hV : (Finset.univ : Finset V).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hne
    ext v
    exact absurd (Finset.mem_univ v) (by rw [hE]; simp)
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ |val₁ u - val₂ u|) hV
  have hpos : 0 < |val₁ v - val₂ v| := by
    by_contra hle
    push Not at hle
    apply hne
    ext u
    have hu : |val₁ u - val₂ u| ≤ 0 := le_trans (hvmax u (Finset.mem_univ u)) hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hu (abs_nonneg _)))
  have heq_off := hall v
  have hdiff : val₁ v - val₂ v =
      G.discount (v, σ.toFun v) * (val₁ (σ.toFun v) - val₂ (σ.toFun v)) := by
    cases hv : G.owner v
    · rw [G.offset_of_min hv, G.offset_of_min hv] at heq_off
      linarith
    · rw [G.offset_of_max hv, G.offset_of_max hv] at heq_off
      linarith
  have habs : |val₁ v - val₂ v| =
      G.discount (v, σ.toFun v) * |val₁ (σ.toFun v) - val₂ (σ.toFun v)| := by
    rw [hdiff, abs_mul, abs_of_nonneg (G.discount_nonneg _ (σ.mem_edges v))]
  have hle : G.discount (v, σ.toFun v) * |val₁ (σ.toFun v) - val₂ (σ.toFun v)| ≤
      G.discount (v, σ.toFun v) * |val₁ v - val₂ v| :=
    mul_le_mul_of_nonneg_left (hvmax (σ.toFun v) (Finset.mem_univ _))
      (G.discount_nonneg _ (σ.mem_edges v))
  have hlt : G.discount (v, σ.toFun v) * |val₁ v - val₂ v| < 1 * |val₁ v - val₂ v| :=
    mul_lt_mul_of_pos_right (G.discount_lt_one _ (σ.mem_edges v)) hpos
  linarith

/-- **Theorem 4** (`\label{t13}`, general atomless distributions over `(0, ∞)`, Footnote 3):
if each offset factor $\alpha_e$ is selected independently from an atomless probability
distribution supported on $(0, \infty)$, then for a sharp DPG $\mathcal{G}$, almost surely:
1. every sampled offset factor is strictly positive;
2. for every strategy $\sigma$, all distinct feasible bases have pairwise distinct objective values
   $f'_\sigma(\mathrm{val}(b_1)) \neq f'_\sigma(\mathrm{val}(b_2))$; and
3. $\mathcal{G}$ is improving for $\alpha$. -/
theorem thm_ae_improving {G : DiscountedPayoffGame V} (hsharp : G.IsSharp)
    (μ : G.Edge → Measure ℝ) [∀ e, IsProbabilityMeasure (μ e)]
    (hnoatom : ∀ e (x : ℝ), μ e {x} = 0)
    (hpos : ∀ e, ∀ᵐ x ∂μ e, 0 < x) :
    ∀ᵐ α ∂Measure.pi μ,
      (∀ e : G.Edge, 0 < α e) ∧
      (∀ (σ : G.JointStrategy) (b₁ b₂ : Finset (V × V)) (hb₁ : G.IsBasis b₁) (hb₂ : G.IsBasis b₂),
        G.SatisfiesH (G.basisVal b₁ hb₁) → G.SatisfiesH (G.basisVal b₂ hb₂) → b₁ ≠ b₂ →
        G.weightedObjFun (G.extendEdgeWeights α) σ (G.basisVal b₁ hb₁) ≠
          G.weightedObjFun (G.extendEdgeWeights α) σ (G.basisVal b₂ hb₂)) ∧
      G.IsImproving (G.extendEdgeWeights α) := by
  classical
  -- Step 1: Almost surely all `α e > 0`.
  have hae_pos : ∀ᵐ α ∂Measure.pi μ, ∀ e : G.Edge, 0 < α e := by
    have hrect : Measure.pi μ (Set.univ.pi fun _ : G.Edge ↦ Set.Ioi (0 : ℝ))ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
      rw [Measure.pi_pi]
      have h1 : ∀ e : G.Edge, μ e (Set.Ioi (0 : ℝ)) = 1 := by
        intro e
        have hcompl : μ e (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp (hpos e)
        have hprob := prob_compl_eq_one_sub (μ := μ e) (measurableSet_Ioi (a := (0 : ℝ)))
        rw [hcompl] at hprob
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hprob.symm)
      simp [h1]
    have hae : ∀ᵐ α ∂Measure.pi μ, α ∈ Set.univ.pi fun _ : G.Edge ↦ Set.Ioi (0 : ℝ) :=
      ae_iff.mpr hrect
    filter_upwards [hae] with α hα e
    exact hα e (Set.mem_univ e)
  -- Step 2: For each fixed `(σ, b₁, b₂)` with `b₁ ≠ b₂` feasible bases,
  -- `weightedObjFun α σ val₁ ≠ weightedObjFun α σ val₂` a.s.
  let Triples :=
    ((Finset.univ : Finset G.JointStrategy) ×ˢ
      (G.edges.powerset ×ˢ G.edges.powerset)).filter fun t ↦
        G.IsFeasibleBasis t.2.1 ∧ G.IsFeasibleBasis t.2.2 ∧ t.2.1 ≠ t.2.2
  have htriple_ae : ∀ t ∈ Triples,
      ∀ᵐ α ∂Measure.pi μ,
        ∀ (hb₁ : G.IsBasis t.2.1) (hb₂ : G.IsBasis t.2.2),
          G.SatisfiesH (G.basisVal t.2.1 hb₁) → G.SatisfiesH (G.basisVal t.2.2 hb₂) →
          G.weightedObjFun (G.extendEdgeWeights α) t.1 (G.basisVal t.2.1 hb₁) ≠
            G.weightedObjFun (G.extendEdgeWeights α) t.1 (G.basisVal t.2.2 hb₂) := by
    intro ⟨σ, b₁, b₂⟩ ht
    have hmem := (Finset.mem_filter.mp ht).2
    obtain ⟨hb₁, hfeas₁⟩ := isFeasibleBasis_iff.mp hmem.1
    obtain ⟨hb₂, hfeas₂⟩ := isFeasibleBasis_iff.mp hmem.2.1
    have hne : b₁ ≠ b₂ := hmem.2.2
    set val₁ : V → ℝ := G.basisVal b₁ hb₁
    set val₂ : V → ℝ := G.basisVal b₂ hb₂
    have hval_ne : val₁ ≠ val₂ := fun heq ↦
      hne ((G.isSharp_iff_basisVal_injOn_feasible.mp hsharp) b₁ b₂ hb₁ hb₂ hfeas₁ hfeas₂ heq)
    obtain ⟨v₀, hv₀_ne⟩ := G.exists_offset_ne_of_val_ne σ hval_ne
    let i₀ : G.Edge := ⟨(v₀, σ.toFun v₀), σ.mem_edges v₀⟩
    let Δ : V → ℝ := fun v ↦ G.offset val₁ (v, σ.toFun v) - G.offset val₂ (v, σ.toFun v)
    have hΔ₀ : Δ v₀ ≠ 0 := sub_ne_zero.mpr hv₀_ne
    -- Express the critical value of `α i₀` as a linear (hence measurable) function of `α|_{≠ i₀}`.
    let F : ({ i : G.Edge // i ≠ i₀ } → ℝ) → ℝ := fun rest ↦
      -(∑ v ∈ Finset.univ.erase v₀,
        (if h : (⟨(v, σ.toFun v), σ.mem_edges v⟩ : G.Edge) = i₀ then 0
          else rest ⟨⟨(v, σ.toFun v), σ.mem_edges v⟩, h⟩) * Δ v) / Δ v₀
    have hF_meas : Measurable F := by
      refine Measurable.div_const (Measurable.neg ?_) _
      refine Finset.measurable_sum _ fun v _ ↦ Measurable.mul_const ?_ _
      split_ifs with h
      · exact measurable_const
      · exact measurable_pi_apply _
    have hnull : Measure.pi μ { α : G.Edge → ℝ | α i₀ = F (fun j ↦ α j.1) } = 0 :=
      measure_pi_setOf_coord_eq_zero μ hnoatom i₀ hF_meas
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro α hbad
    simp only [Set.mem_ofPred_eq] at hbad ⊢
    push Not at hbad
    obtain ⟨hb₁', hb₂', _, _, heq⟩ := hbad
    -- Because `IsBasis` is a `Prop`, `basisVal b₁ hb₁' = val₁` and `basisVal b₂ hb₂' = val₂`.
    have heq' : G.weightedObjFun (G.extendEdgeWeights α) σ val₁ -
        G.weightedObjFun (G.extendEdgeWeights α) σ val₂ = 0 := sub_eq_zero.mpr heq
    rw [weightedObjFun_eq_sum, weightedObjFun_eq_sum, ← Finset.sum_sub_distrib] at heq'
    have hterm : ∀ v : V,
        G.weightedOffset (G.extendEdgeWeights α) val₁ (v, σ.toFun v) -
          G.weightedOffset (G.extendEdgeWeights α) val₂ (v, σ.toFun v) =
        α ⟨(v, σ.toFun v), σ.mem_edges v⟩ * Δ v := by
      intro v
      rw [weightedOffset_eq, weightedOffset_eq, G.extendEdgeWeights_of_mem α (σ.mem_edges v)]
      dsimp only [Δ]
      ring
    simp_rw [hterm] at heq'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at heq'
    have hsum_eq :
        ∑ v ∈ Finset.univ.erase v₀, α ⟨(v, σ.toFun v), σ.mem_edges v⟩ * Δ v =
        ∑ v ∈ Finset.univ.erase v₀,
          (if h : (⟨(v, σ.toFun v), σ.mem_edges v⟩ : G.Edge) = i₀ then 0
            else α ⟨(v, σ.toFun v), σ.mem_edges v⟩) * Δ v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne_v : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      have hne_i : (⟨(v, σ.toFun v), σ.mem_edges v⟩ : G.Edge) ≠ i₀ := fun h ↦
        hne_v (congr_arg (fun e : G.Edge ↦ e.1.1) h)
      simp [hne_i]
    dsimp only [F]
    rw [← hsum_eq]
    have : α i₀ * Δ v₀ = -(∑ v ∈ Finset.univ.erase v₀,
        α ⟨(v, σ.toFun v), σ.mem_edges v⟩ * Δ v) := by
      change α i₀ * Δ v₀ + _ = 0 at heq'
      linarith
    exact eq_div_of_mul_eq hΔ₀ this
  have hall_triples : ∀ᵐ α ∂Measure.pi μ, ∀ t ∈ Triples,
      ∀ (hb₁ : G.IsBasis t.2.1) (hb₂ : G.IsBasis t.2.2),
        G.SatisfiesH (G.basisVal t.2.1 hb₁) → G.SatisfiesH (G.basisVal t.2.2 hb₂) →
        G.weightedObjFun (G.extendEdgeWeights α) t.1 (G.basisVal t.2.1 hb₁) ≠
          G.weightedObjFun (G.extendEdgeWeights α) t.1 (G.basisVal t.2.2 hb₂) :=
    (ae_ball_iff Triples.countable_toSet).mpr htriple_ae
  filter_upwards [hae_pos, hall_triples] with α hα_pos hα_dist
  refine ⟨hα_pos, fun σ b₁ b₂ hb₁ hb₂ hfeas₁ hfeas₂ hne ↦ ?_, ?_⟩
  · have hmem : (σ, b₁, b₂) ∈ Triples := by
      simp only [Triples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_powerset, true_and]
      exact ⟨⟨hb₁.subset, hb₂.subset⟩, isFeasibleBasis_iff.mpr ⟨hb₁, hfeas₁⟩,
        isFeasibleBasis_iff.mpr ⟨hb₂, hfeas₂⟩, hne⟩
    exact hα_dist (σ, b₁, b₂) hmem hb₁ hb₂ hfeas₁ hfeas₂
  · refine G.isImproving_of_isSharp hsharp fun e he ↦ ?_
    rw [G.extendEdgeWeights_of_mem α he]
    exact hα_pos ⟨e, he⟩

/-- **Theorem 4** (`\label{t13}`, uniform distribution on a bounded positive interval `(a, b)`):
if each offset factor $\alpha_e$ is selected independently uniformly at random from a bounded
interval `(a, b)` of positive numbers (`0 < a < b`), then a sharp DPG $\mathcal{G}$ almost surely
has pairwise distinct objective values across feasible bases for all strategies and is improving. -/
theorem thm_ae_improving_uniform {G : DiscountedPayoffGame V} (hsharp : G.IsSharp)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ α ∂Measure.pi (fun _ : G.Edge ↦ TauCeti.Probability.uniformMeasure a b),
      (∀ e : G.Edge, 0 < α e) ∧
      (∀ (σ : G.JointStrategy) (b₁ b₂ : Finset (V × V)) (hb₁ : G.IsBasis b₁) (hb₂ : G.IsBasis b₂),
        G.SatisfiesH (G.basisVal b₁ hb₁) → G.SatisfiesH (G.basisVal b₂ hb₂) → b₁ ≠ b₂ →
        G.weightedObjFun (G.extendEdgeWeights α) σ (G.basisVal b₁ hb₁) ≠
          G.weightedObjFun (G.extendEdgeWeights α) σ (G.basisVal b₂ hb₂)) ∧
      G.IsImproving (G.extendEdgeWeights α) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  refine thm_ae_improving hsharp (fun _ ↦ TauCeti.Probability.uniformMeasure a b)
    (fun _ x ↦ uniformMeasure_singleton_zero x) fun _ ↦ ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  exact lt_trans ha hx.1

end DiscountedPayoffGame

end Papers.arxiv_2310_01008
