module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.DiracCombination
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Source Statement Discrepancies and Counterexamples

Formalizes explicit counterexamples (on genuine parameter spaces, Borel probability measures,
Lévy–Prokhorov metric, Gaussian error densities, and discrete-time abstract parabolic systems)
together with sharp repaired formulations for four mathematical discrepancies in
`main.tex` (`arXiv:2304.12327v1`).

## Main declarations

- **Parameter sets & Dirac mixtures**: `ParamBox`, `isCompact_paramBox`, `paramBox_subset_pos`,
  `paramBoxPt₁`, `paramBoxPt₂`, `paramNodeA`, `paramNodeB`, `diracProbMeasure`,
  `twoNodeProbMeasure`.
- **Discrepancy 1 (Unbounded $C_b(Q)$ neighborhood collapse)**: `unboundedCbNeighborhood`,
  `mem_unboundedCbNeighborhood_eq_iff`, `unboundedCbNeighborhood_eq_singleton`,
  `counterexample_prohorov_cb_neighborhood`,
  `tendsto_levyProkhorovDist_iff_tendsto_integral_bcf`.
- **Discrepancy 2 (Non-i.i.d. single-subject uninformative tail)**: `Q₂`, `q₂A`, `q₂B`,
  `parabolicFormℂ`, `parabolicStateℂ`, `parabolicStateℂ_zero`, `parabolicOutput`, `stdNormalPdf`,
  `parabolicDensity`, `subjectLikelihood`, `jointLikelihood`, `trueParamDist`, `trueMarginalLaw`,
  `trueJointLaw`, `identifiable_product_cdf_Iic`, `identifiable_product_cdf_interval`,
  `tendsto_kiefer_expectation_nhdsWithin_zero`, `diracMle`, `measurable_diracMle`,
  `counterexample_theorem2_non_iid_inconsistency`, `counterexample_theorem2_ae_all_maximizers`.
- **Discrepancy 3 (Non-compactness and non-attainment over rational-weight $\mathcal{P}_M(Q)$ and
  the open simplex)**: `approxOutput3`, `approxObs3`, `approxLikelihood3`, `cubicFactor`,
  `pStar`, `irrational_pStar`, `counterexample_rational_PM_no_maximizer`, `openSimplex₂`,
  `closedSimplex₂`, `simplexObj₂`, `counterexample_open_simplex_boundary_maximizer`.
- **Discrepancy 4 (Reversed inequalities in the convergence proof)**:
  `maximizer_satisfies_ge_not_le`, `witnessOutput1`, `witnessLikelihood1`,
  `counterexample_theorem3_reversed_inequality`, `asymptotic_maximizer_ge_of_tendsto`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2304.12327v1`):
1. **Section 2 (`\label{sec:2}`, lines 238–248)**: `B_\epsilon(P)` tests against unbounded
   `f \in C_b(Q)` (`| \int_Q f d\tilde{P} - \int_Q f dP | < \epsilon`) and equates this with
   `\rho(P, \tilde{P}) < \epsilon` (line 245); scaling `f` gives `B_\epsilon(P) = {P}`.
2. **Section 4 (`\label{sec:4}`, Theorem 2, lines 367–378)**: Product CDF identifiability at
   fixed `m` (line 370) and the Kiefer–Wolfowitz bound (line 375) allow `u_{0,i} = 0` for all
   `i \ge 1`, causing every global maximizer to concentrate at a single Dirac atom at Prohorov
   distance `1 / 2` from `P_0` a.s.
3. **Section 2 (`\ref{eq.Ptilde}`, line 272) & Section 5 (`\ref{eq.PhatnmNM}`, Theorem 3 line
   400, line 434)**: Rational weights `p_j \in [0, 1] \cap \mathbb{Q}` make `\mathcal{P}_M(Q)`
   non-compact (`p^* = (9 - \sqrt{39})/6 \notin \mathbb{Q}`), and `p_j \in \mathbb{R}^+ =
   (0, \infty)` (line 434) excludes boundary maximizers such as `(1, 0)`.
4. **Section 5 (`\label{sec:5}`, `\ref{eq.inequality}` line 414, line 420)**: The proof writes
   `\mathcal{L}^N(\hat{P}^N) \le \mathcal{L}^N(P_M)` and `\mathcal{L}(\hat{P}) \le \mathcal{L}(P)`
   for a maximizer `\hat{P}^N`, reversing the required `\ge` inequalities.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Real BoundedContinuousFunction Interval InnerProductSpace

namespace Papers.arxiv_2304_12327

/-! ### Genuine Compact Parameter Boxes and Two-Point Dirac Mixtures -/

section ParameterSets

/-- A compact rectangular parameter box `[1/4, 2] × [1/4, 2] ⊆ (0, ∞) × (0, ∞)`. -/
abbrev ParamBox : Set (ℝ × ℝ) := Set.Icc (1 / 4 : ℝ) 2 ×ˢ Set.Icc (1 / 4 : ℝ) 2

/-- `ParamBox` is a compact subset of `ℝ × ℝ`. -/
theorem isCompact_paramBox : IsCompact ParamBox := isCompact_Icc.prod isCompact_Icc

/-- Every parameter pair in `ParamBox` has strictly positive coordinates. -/
theorem paramBox_subset_pos : ParamBox ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := fun _ hq ↦
  ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hq.1.1,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hq.2.1⟩

instance : CompactSpace ParamBox := isCompact_iff_compactSpace.mp isCompact_paramBox

/-- First benchmark parameter point `(1/2, 1/2)` in `ParamBox`. -/
@[expose] def paramBoxPt₁ : ParamBox :=
  ⟨(1 / 2, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

/-- Second benchmark parameter point `(3/2, 1/2)` in `ParamBox`. -/
@[expose] def paramBoxPt₂ : ParamBox :=
  ⟨(3 / 2, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

/-- First benchmark grid node `(1, 1/2)` in `ParamBox`. -/
@[expose] def paramNodeA : ParamBox :=
  ⟨(1, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

/-- Second benchmark grid node `(1, 3/2)` in `ParamBox`. -/
@[expose] def paramNodeB : ParamBox :=
  ⟨(1, 3 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

/-- The Dirac point-mass probability measure at `q : Q`. -/
@[expose] def diracProbMeasure {Q : Type*} [MeasurableSpace Q] (q : Q) :
    MeasureTheory.ProbabilityMeasure Q :=
  ⟨MeasureTheory.Measure.dirac q, MeasureTheory.Measure.dirac.isProbabilityMeasure⟩

/-- Definitional unfolding of `diracProbMeasure`. -/
theorem diracProbMeasure_def {Q : Type*} [MeasurableSpace Q] (q : Q) :
    diracProbMeasure q =
      ⟨MeasureTheory.Measure.dirac q, MeasureTheory.Measure.dirac.isProbabilityMeasure⟩ := rfl

/-- Underlying measure of `diracProbMeasure`. -/
@[simp, grind =]
theorem coe_diracProbMeasure {Q : Type*} [MeasurableSpace Q] (q : Q) :
    ((diracProbMeasure q : MeasureTheory.ProbabilityMeasure Q) : MeasureTheory.Measure Q) =
      MeasureTheory.Measure.dirac q := rfl

/-- Two-point convex combination `p • δ_{q₁} + (1 - p) • δ_{q₂}` as a Borel probability measure. -/
@[expose] def twoNodeProbMeasure {Q : Type*} [MeasurableSpace Q] (q₁ q₂ : Q) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : MeasureTheory.ProbabilityMeasure Q :=
  ⟨MeasureTheory.weightedDiracSum (fun b : Bool ↦ if b then q₁ else q₂)
      (fun b : Bool ↦ if b then p else 1 - p),
    MeasureTheory.isProbabilityMeasure_weightedDiracSum _
      (fun b ↦ by cases b <;> simp [hp0, hp1]) (by simp)⟩

/-- Definitional unfolding of `twoNodeProbMeasure`. -/
theorem twoNodeProbMeasure_def {Q : Type*} [MeasurableSpace Q] (q₁ q₂ : Q) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoNodeProbMeasure q₁ q₂ p hp0 hp1 : MeasureTheory.Measure Q) =
      MeasureTheory.weightedDiracSum (fun b : Bool ↦ if b then q₁ else q₂)
        (fun b : Bool ↦ if b then p else 1 - p) := rfl

/-- Bochner integral against `twoNodeProbMeasure` evaluates as a convex combination. -/
@[simp, grind =]
theorem integral_twoNodeProbMeasure {Q : Type*} [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (q₁ q₂ : Q) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Q → ℝ) :
    ∫ q, g q ∂(twoNodeProbMeasure q₁ q₂ p hp0 hp1 : MeasureTheory.Measure Q) =
      p * g q₁ + (1 - p) * g q₂ := by
  rw [twoNodeProbMeasure_def, MeasureTheory.integral_weightedDiracSum_of_nonneg _
    (fun b ↦ by cases b <;> simp [hp0, hp1])]
  simp

end ParameterSets

/-! ### Discrepancy 1: Unbounded $C_b(Q)$ Neighborhood Collapse -/

section Discrepancy1

/-- The `ε`-neighborhood defined by testing against all unbounded `f : Q →ᵇ ℝ` without a norm
constraint. -/
@[expose] def unboundedCbNeighborhood {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    (P : MeasureTheory.ProbabilityMeasure Q) (ε : ℝ) : Set (MeasureTheory.ProbabilityMeasure Q) :=
  {P' : MeasureTheory.ProbabilityMeasure Q | ∀ f : BoundedContinuousFunction Q ℝ,
    |∫ q, f q ∂(P' : MeasureTheory.Measure Q) - ∫ q, f q ∂(P : MeasureTheory.Measure Q)| < ε}

/-- Definitional unfolding of `unboundedCbNeighborhood`. -/
theorem unboundedCbNeighborhood_def {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    (P : MeasureTheory.ProbabilityMeasure Q) (ε : ℝ) :
    unboundedCbNeighborhood P ε =
      {P' : MeasureTheory.ProbabilityMeasure Q | ∀ f : BoundedContinuousFunction Q ℝ,
        |∫ q, f q ∂(P' : MeasureTheory.Measure Q) -
          ∫ q, f q ∂(P : MeasureTheory.Measure Q)| < ε} := rfl

/-- Membership characterization for `unboundedCbNeighborhood`. -/
@[simp, grind =]
theorem mem_unboundedCbNeighborhood_iff {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    {P P' : MeasureTheory.ProbabilityMeasure Q} {ε : ℝ} :
    P' ∈ unboundedCbNeighborhood P ε ↔
      ∀ f : BoundedContinuousFunction Q ℝ,
        |∫ q, f q ∂(P' : MeasureTheory.Measure Q) -
          ∫ q, f q ∂(P : MeasureTheory.Measure Q)| < ε := Iff.rfl

/-- For every `ε > 0` on any metric Borel space `Q`, scaling test functions in `C_b(Q)` forces
`P' ∈ unboundedCbNeighborhood P ε ↔ P' = P`. -/
theorem mem_unboundedCbNeighborhood_eq_iff {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] {P P' : MeasureTheory.ProbabilityMeasure Q} {ε : ℝ} (hε : 0 < ε) :
    P' ∈ unboundedCbNeighborhood P ε ↔ P' = P := by
  refine ⟨fun hP' ↦ ?_, fun hEq ↦ ?_⟩
  · have hint_eq : ∀ f : BoundedContinuousFunction Q ℝ,
        ∫ q, f q ∂(P' : Measure Q) = ∫ q, f q ∂(P : Measure Q) := by
      intro f; by_contra hne
      set Δ : ℝ := ∫ q, f q ∂(P' : Measure Q) - ∫ q, f q ∂(P : Measure Q)
      have hΔ : 0 < |Δ| := abs_pos.mpr (sub_ne_zero.mpr hne)
      set c : ℝ := (ε + 1) / |Δ|
      have hscaled := hP' (c • f)
      have hlin : ∫ q, (c • f) q ∂(P' : Measure Q) - ∫ q, (c • f) q ∂(P : Measure Q) = c * Δ := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, Δ]; ring
      rw [hlin, abs_mul, abs_of_pos (div_pos (by linarith) hΔ),
        div_mul_cancel₀ (ε + 1) hΔ.ne'] at hscaled
      linarith
    have hclosed_le : ∀ (Q₁ Q₂ : ProbabilityMeasure Q),
        (∀ f : BoundedContinuousFunction Q ℝ,
          ∫ q, f q ∂(Q₁ : Measure Q) = ∫ q, f q ∂(Q₂ : Measure Q)) →
        ∀ F : Set Q, IsClosed F → (Q₁ : Measure Q) F ≤ (Q₂ : Measure Q) F :=
      fun Q₁ Q₂ hq F hF ↦ by
        have htend : Tendsto (fun _ : ℕ ↦ Q₁) atTop (𝓝 Q₂) :=
          ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
            simpa only [hq f] using tendsto_const_nhds
        simpa only [limsup_const] using
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htend hF
    apply ProbabilityMeasure.toMeasure_injective
    exact ext_of_generate_finite _
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      (fun F hF ↦ le_antisymm (hclosed_le P' P hint_eq F hF)
        (hclosed_le P P' (fun f ↦ (hint_eq f).symm) F hF)) (by simp)
  · subst hEq; intro f; simpa only [sub_self, abs_zero] using hε

/-- On any metric Borel space `Q`, the unbounded-`C_b(Q)` neighborhood of `P` of radius `ε > 0`
collapses to the singleton `{P}`. -/
theorem unboundedCbNeighborhood_eq_singleton {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (P : MeasureTheory.ProbabilityMeasure Q) {ε : ℝ} (hε : 0 < ε) :
    unboundedCbNeighborhood P ε = {P} :=
  Set.ext fun _ ↦ mem_unboundedCbNeighborhood_eq_iff hε

/-- Explicit witness on `ParamBox`: distinct Dirac measures at `(1/2, 1/2)` and `(3/2, 1/2)` have
Lévy–Prokhorov distance at most `1 < 2`, yet `δ_{q₂} ∉ unboundedCbNeighborhood δ_{q₁} 2`. -/
theorem counterexample_prohorov_cb_neighborhood :
    let P : MeasureTheory.ProbabilityMeasure ParamBox := diracProbMeasure paramBoxPt₁
    let P' : MeasureTheory.ProbabilityMeasure ParamBox := diracProbMeasure paramBoxPt₂
    MeasureTheory.levyProkhorovDist (P : MeasureTheory.Measure ParamBox)
        (P' : MeasureTheory.Measure ParamBox) ≤ 1 ∧
      MeasureTheory.levyProkhorovDist (P : MeasureTheory.Measure ParamBox)
        (P' : MeasureTheory.Measure ParamBox) < 2 ∧
      P' ∉ unboundedCbNeighborhood P 2 := by
  dsimp only
  set P : MeasureTheory.ProbabilityMeasure ParamBox := diracProbMeasure paramBoxPt₁
  set P' : MeasureTheory.ProbabilityMeasure ParamBox := diracProbMeasure paramBoxPt₂
  have hle_one :
      MeasureTheory.levyProkhorovDist (P : Measure ParamBox) (P' : Measure ParamBox) ≤ 1 := by
    have hedist := levyProkhorovEDist_le_max_measure_univ
      (P : Measure ParamBox) (P' : Measure ParamBox)
    rw [measure_univ, measure_univ, max_self] at hedist
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hedist).trans_eq ENNReal.toReal_one
  refine ⟨hle_one, lt_of_le_of_lt hle_one (by norm_num), fun hmem ↦ ?_⟩
  let f : BoundedContinuousFunction ParamBox ℝ :=
    { toFun := fun q ↦ 3 * q.1.1
      continuous_toFun := continuous_const.mul (continuous_fst.comp continuous_subtype_val)
      map_bounded' := ⟨12, fun x y ↦ by
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [x.2.1.1, y.2.1.2], by linarith [x.2.1.2, y.2.1.1]⟩⟩ }
  have hdiff := hmem f
  have hintP' : ∫ q, f q ∂(P' : Measure ParamBox) = 9 / 2 := by
    change ∫ q, f q ∂Measure.dirac paramBoxPt₂ = 9 / 2
    rw [integral_dirac]; norm_num [f, paramBoxPt₂]
  have hintP : ∫ q, f q ∂(P : Measure ParamBox) = 3 / 2 := by
    change ∫ q, f q ∂Measure.dirac paramBoxPt₁ = 3 / 2
    rw [integral_dirac]; norm_num [f, paramBoxPt₁]
  rw [hintP', hintP] at hdiff; norm_num at hdiff

/-- Repaired characterization on any separable metric Borel space: convergence to `0` in the
Lévy–Prokhorov metric is equivalent to convergence of integrals against every `f : Q →ᵇ ℝ`. -/
theorem tendsto_levyProkhorovDist_iff_tendsto_integral_bcf {Q : Type*} [MetricSpace Q]
    [SeparableSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : ℕ → MeasureTheory.ProbabilityMeasure Q} {P₀ : MeasureTheory.ProbabilityMeasure Q} :
    Filter.Tendsto
        (fun n ↦ MeasureTheory.levyProkhorovDist
          (P n : MeasureTheory.Measure Q) (P₀ : MeasureTheory.Measure Q))
        Filter.atTop (nhds 0) ↔
      ∀ f : BoundedContinuousFunction Q ℝ,
        Filter.Tendsto (fun n ↦ ∫ q, f q ∂(P n : MeasureTheory.Measure Q)) Filter.atTop
          (nhds (∫ q, f q ∂(P₀ : MeasureTheory.Measure Q))) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)
  have heq : (fun n ↦ MeasureTheory.levyProkhorovDist (P n : Measure Q) (P₀ : Measure Q)) =
      (fun n ↦ dist (e (P n)) (e P₀)) := rfl
  rw [heq, ← tendsto_iff_dist_tendsto_zero,
    ← ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact ⟨fun h ↦ by simpa only [Function.comp_def, e.symm_apply_apply] using
      (e.symm.continuous.tendsto (e P₀)).comp h, fun h ↦ (e.continuous.tendsto P₀).comp h⟩

end Discrepancy1

/-! ### Discrepancy 2: Non-i.i.d. Single-Subject Uninformative Tail -/

section Discrepancy2

/-- Genuine two-point compact parameter set `Q₂ = {(1, 1/2), (1, 3/2)} ⊆ (0, ∞) × (0, ∞)`. -/
abbrev Q₂ : Set (ℝ × ℝ) := {(1, 1 / 2), (1, 3 / 2)}

/-- `Q₂` is compact. -/
theorem isCompact_Q₂ : IsCompact Q₂ := (Set.toFinite Q₂).isCompact

/-- Every parameter pair in `Q₂` lies in `(0, ∞) × (0, ∞)`. -/
theorem Q₂_subset_pos : Q₂ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := fun _ hq ↦ by
  rcases hq with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

instance : CompactSpace Q₂ := isCompact_iff_compactSpace.mp isCompact_Q₂
instance : Finite Q₂ := (Set.toFinite Q₂).to_subtype

/-- First parameter point `q_a = (1, 1/2) ∈ Q₂`. -/
@[expose] def q₂A : Q₂ := ⟨(1, 1 / 2), by simp⟩

/-- Second parameter point `q_b = (1, 3/2) ∈ Q₂`. -/
@[expose] def q₂B : Q₂ := ⟨(1, 3 / 2), by simp⟩

/-- Every element of `Q₂` equals `q₂A` or `q₂B`. -/
theorem q₂_eq_or_eq (q : Q₂) : q = q₂A ∨ q = q₂B := by
  rcases q with ⟨val, hval⟩; rcases hval with h1 | h2
  · left; exact Subtype.ext h1
  · right; exact Subtype.ext h2

private lemma q₂_fst_eq_one (q : Q₂) : q.1.1 = 1 := by
  rcases q₂_eq_or_eq q with rfl | rfl <;> rfl

/-- `q₂A` and `q₂B` are distinct. -/
theorem q₂A_ne_q₂B : q₂A ≠ q₂B := by
  intro h; have := congrArg (fun q : Q₂ ↦ q.1.2) h; norm_num [q₂A, q₂B] at this

/-- The metric distance between `q₂A` and `q₂B` is `1`. -/
theorem dist_q₂A_q₂B : dist q₂A q₂B = 1 := by
  change max (dist (1 : ℝ) 1) (dist (1 / 2 : ℝ) (3 / 2)) = 1
  simp only [dist_self, Real.dist_eq]; norm_num

/-- Weight assigned by `P : ProbabilityMeasure Q₂` to the atom `{q₂A}`. -/
@[expose] def weightA (P : MeasureTheory.ProbabilityMeasure Q₂) : ℝ :=
  (P : MeasureTheory.Measure Q₂).real {q₂A}

/-- Definitional unfolding of `weightA`. -/
theorem weightA_def (P : MeasureTheory.ProbabilityMeasure Q₂) :
    weightA P = (P : MeasureTheory.Measure Q₂).real {q₂A} := rfl

/-- `weightA P` is nonnegative. -/
theorem weightA_nonneg (P : MeasureTheory.ProbabilityMeasure Q₂) : 0 ≤ weightA P :=
  measureReal_nonneg

/-- `weightA P` is at most `1`. -/
theorem weightA_le_one (P : MeasureTheory.ProbabilityMeasure Q₂) : weightA P ≤ 1 := by
  rw [weightA_def, ← probReal_univ (μ := (P : Measure Q₂))]
  exact measureReal_mono (subset_univ _) (measure_ne_top _ _)

@[simp]
private lemma weightA_twoNodeProbMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    weightA (twoNodeProbMeasure q₂A q₂B p hp0 hp1) = p := by
  rw [weightA_def, measureReal_def, twoNodeProbMeasure_def,
    MeasureTheory.weightedDiracSum_apply_of_measurableSingleton, Fintype.sum_bool]
  simp [q₂A_ne_q₂B.symm, ENNReal.toReal_ofReal hp0]

private lemma measureReal_q₂B (P : MeasureTheory.ProbabilityMeasure Q₂) :
    (P : MeasureTheory.Measure Q₂).real {q₂B} = 1 - weightA P := by
  have hdisj : Disjoint ({q₂A} : Set Q₂) {q₂B} := Set.disjoint_singleton.mpr q₂A_ne_q₂B
  have hunion : ({q₂A} : Set Q₂) ∪ {q₂B} = Set.univ := by
    ext q; simp only [mem_union, mem_singleton_iff, mem_univ, iff_true]; exact q₂_eq_or_eq q
  have h1 : (P : Measure Q₂).real {q₂A} + (P : Measure Q₂).real {q₂B} = 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton q₂B), hunion, probReal_univ]
  linarith [weightA_def P]

/-- Every probability measure on `Q₂` decomposes as
`weightA P • δ_{q₂A} + (1 - weightA P) • δ_{q₂B}`. -/
theorem eq_twoNodeProbMeasure_weightA (P : MeasureTheory.ProbabilityMeasure Q₂) :
    P = twoNodeProbMeasure q₂A q₂B (weightA P) (weightA_nonneg P) (weightA_le_one P) := by
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_iff_measureReal_singleton.mpr fun x ↦ ?_
  rcases q₂_eq_or_eq x with rfl | rfl
  · exact (weightA_twoNodeProbMeasure _ _ _).symm
  · rw [measureReal_q₂B P, measureReal_q₂B _, weightA_twoNodeProbMeasure]

private lemma measure_Q₂_eq_sum (P : MeasureTheory.ProbabilityMeasure Q₂) (E : Set Q₂) :
    (P : MeasureTheory.Measure Q₂) E =
      ENNReal.ofReal (weightA P) * E.indicator 1 q₂A +
        ENNReal.ofReal (1 - weightA P) * E.indicator 1 q₂B := by
  have hP := congrArg (fun Qp : ProbabilityMeasure Q₂ ↦ (Qp : Measure Q₂) E)
    (eq_twoNodeProbMeasure_weightA P)
  rw [hP, twoNodeProbMeasure_def,
    MeasureTheory.weightedDiracSum_apply_of_measurableSingleton, Fintype.sum_bool]
  simp

private lemma thickening_Q₂_eq_self {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (E : Set Q₂) :
    Metric.thickening ε E = E := by
  refine Subset.antisymm (fun y hy ↦ ?_) (self_subset_thickening hε0 E)
  obtain ⟨x, hxE, hdist⟩ := Metric.mem_thickening_iff.mp hy
  rcases q₂_eq_or_eq x with rfl | rfl <;> rcases q₂_eq_or_eq y with rfl | rfl
  · exact hxE
  · exfalso; rw [dist_comm, dist_q₂A_q₂B] at hdist; linarith
  · exfalso; rw [dist_q₂A_q₂B] at hdist; linarith
  · exact hxE

/-- Exact Lévy–Prokhorov distance between two probability measures on `Q₂`. -/
theorem levyProkhorovDist_Q₂_eq_abs_sub (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q₂) :
    MeasureTheory.levyProkhorovDist
        (P₁ : MeasureTheory.Measure Q₂) (P₂ : MeasureTheory.Measure Q₂) =
      |weightA P₁ - weightA P₂| := by
  set p₁ : ℝ := weightA P₁; set p₂ : ℝ := weightA P₂
  have hp₁0 : 0 ≤ p₁ := weightA_nonneg P₁; have hp₁1 : p₁ ≤ 1 := weightA_le_one P₁
  have hp₂0 : 0 ≤ p₂ := weightA_nonneg P₂; have hp₂1 : p₂ ≤ 1 := weightA_le_one P₂
  refine le_antisymm ?_ ?_
  · refine levyProkhorovDist_le_of_forall_le _ _ (abs_nonneg _) fun ε E hε _ ↦ ?_
    have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hε
    rcases le_or_gt ε 1 with hε1 | hε1
    · rw [thickening_Q₂_eq_self hε_pos hε1 E, measure_Q₂_eq_sum P₁ E, measure_Q₂_eq_sum P₂ E]
      by_cases hA : q₂A ∈ E <;> by_cases hB : q₂B ∈ E
      · simp only [indicator_of_mem hA, indicator_of_mem hB, Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_add hp₁0 (by linarith), ← ENNReal.ofReal_add hp₂0 (by linarith),
          add_sub_cancel, add_sub_cancel]
        exact le_self_add
      · simp only [indicator_of_mem hA, indicator_of_notMem hB, Pi.one_apply, mul_one, mul_zero,
          add_zero]
        rw [← ENNReal.ofReal_add hp₂0 hε_pos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hε).2])
      · simp only [indicator_of_notMem hA, indicator_of_mem hB, Pi.one_apply, mul_zero, mul_one,
          zero_add]
        rw [← ENNReal.ofReal_add (by linarith) hε_pos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hε).1])
      · simp [indicator_of_notMem hA, indicator_of_notMem hB]
    · rcases eq_or_ne E ∅ with rfl | hEne
      · simp
      · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hEne
        have hthick : Metric.thickening ε E = Set.univ := by
          ext y; simp only [Metric.mem_thickening_iff, mem_univ, iff_true]; refine ⟨x₀, hx₀, ?_⟩
          rcases q₂_eq_or_eq y with rfl | rfl <;> rcases q₂_eq_or_eq x₀ with rfl | rfl <;>
            simp [dist_q₂A_q₂B, dist_comm, hε_pos, hε1]
        rw [hthick, measure_univ]; exact prob_le_one.trans le_self_add
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set c : ℝ := MeasureTheory.levyProkhorovDist (P₁ : Measure Q₂) (P₂ : Measure Q₂) + δ
    have hc_pos : 0 < c := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ
    rcases le_or_gt 1 c with hc1 | hc1
    · have habs : |p₁ - p₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩; linarith
    · have hedist_lt :
          levyProkhorovEDist (P₁ : Measure Q₂) (P₂ : Measure Q₂) < ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
        exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (lt_add_of_pos_right _ hδ)
      have hbound : ∀ {R₁ R₂ : ProbabilityMeasure Q₂},
          levyProkhorovEDist (R₁ : Measure Q₂) (R₂ : Measure Q₂) < ENNReal.ofReal c →
          weightA R₁ ≤ weightA R₂ + c := by
        intro R₁ R₂ hlt
        have hm := left_measure_le_of_levyProkhorovEDist_lt hlt (measurableSet_singleton q₂A)
        rw [ENNReal.toReal_ofReal hc_pos.le, thickening_Q₂_eq_self hc_pos hc1.le {q₂A},
          ← ofReal_measureReal, ← ofReal_measureReal, ← weightA_def R₁, ← weightA_def R₂,
          ← ENNReal.ofReal_add (weightA_nonneg R₂) hc_pos.le] at hm
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (weightA_nonneg R₂) hc_pos.le)).mp hm
      have h1 : p₁ ≤ p₂ + c := hbound hedist_lt
      have h2 : p₂ ≤ p₁ + c := hbound (by rwa [levyProkhorovEDist_comm])
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sesquilinear form `a(q; u, ψ) = q₁ u conj(ψ)` on `V = H = ℂ` for the one-step discrete
parabolic system. -/
@[expose] def parabolicFormℂ (q : Q₂) (u ψ : ℂ) : ℂ := (q.1.1 : ℂ) * u * starRingEnd ℂ ψ

/-- Boundedness of `parabolicFormℂ` with constant `1`. -/
theorem norm_parabolicFormℂ_le (q : Q₂) (u ψ : ℂ) :
    ‖parabolicFormℂ q u ψ‖ ≤ 1 * ‖u‖ * ‖ψ‖ := by
  simp only [parabolicFormℂ, q₂_fst_eq_one q, Complex.ofReal_one, one_mul, norm_mul,
    RingHomIsometric.norm_map, le_rfl]

/-- Coercivity of `parabolicFormℂ` with `μ₀ = 1` and `λ₀ = 0`. -/
theorem re_parabolicFormℂ_ge (q : Q₂) (ψ : ℂ) :
    1 * ‖ψ‖ ^ 2 ≤ (parabolicFormℂ q ψ ψ).re + 0 * ‖ψ‖ ^ 2 := by
  simp only [parabolicFormℂ, q₂_fst_eq_one q, Complex.ofReal_one, one_mul, zero_mul, add_zero]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Lipschitz parameter continuity of `parabolicFormℂ`. -/
theorem norm_parabolicFormℂ_sub_le (q₁ q₂ : Q₂) (u ψ : ℂ) :
    ‖parabolicFormℂ q₁ u ψ - parabolicFormℂ q₂ u ψ‖ ≤ dist q₁ q₂ * ‖u‖ * ‖ψ‖ := by
  have hsub : parabolicFormℂ q₁ u ψ - parabolicFormℂ q₂ u ψ =
      ((q₁.1.1 - q₂.1.1 : ℝ) : ℂ) * u * starRingEnd ℂ ψ := by
    simp only [parabolicFormℂ, Complex.ofReal_sub]; ring
  rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RingHomIsometric.norm_map]
  have hd : |q₁.1.1 - q₂.1.1| ≤ dist q₁ q₂ :=
    (Real.dist_eq q₁.1.1 q₂.1.1).symm.le.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg u)) (norm_nonneg ψ)

/-- Mild-solution state trajectory `x(t; q)` in `ℂ` for `x₀ = 0`, `B(q) u₀ = q₂ u₀`,
`C(q) x = x.re`. -/
@[expose] def parabolicStateℂ (q : Q₂) (u₀ t : ℝ) : ℂ :=
  ((u₀ * q.1.2 * (1 - Real.exp (-q.1.1 * t)) / q.1.1 : ℝ) : ℂ)

/-- Initial condition `x(0; q) = 0`. -/
theorem parabolicStateℂ_zero (q : Q₂) (u₀ : ℝ) : parabolicStateℂ q u₀ 0 = 0 := by
  simp [parabolicStateℂ]

/-- Differential equation `dx/dt = -q₁ x + q₂ u₀` satisfied by `parabolicStateℂ`. -/
theorem hasDerivAt_parabolicStateℂ (q : Q₂) (u₀ t : ℝ) :
    HasDerivAt (parabolicStateℂ q u₀)
      (-(q.1.1 : ℂ) * parabolicStateℂ q u₀ t + ((q.1.2 * u₀ : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -q.1.1 * s) (-q.1.1) t := by
    simpa using (hasDerivAt_id t).const_mul (-q.1.1)
  have hr : HasDerivAt
      (fun s : ℝ ↦ u₀ * q.1.2 * (1 - Real.exp (-q.1.1 * s)) / q.1.1)
      (q.1.2 * u₀ * Real.exp (-q.1.1 * t)) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).sub h1.exp).const_mul
      (u₀ * q.1.2)).div_const q.1.1 |>.congr_deriv ?_
    rw [q₂_fst_eq_one q]; ring
  refine hr.ofReal_comp.congr_deriv ?_
  dsimp only [parabolicStateℂ]; rw [q₂_fst_eq_one q]; push_cast; ring

/-- Variation-of-constants integral representation at sampling step `τ = 1`. -/
theorem parabolicStateℂ_one_eq_integral (q : Q₂) (u₀ : ℝ) :
    (∫ s in (0 : ℝ)..1, Complex.exp (-(q.1.1 : ℂ) * (s : ℂ)) * ((q.1.2 * u₀ : ℝ) : ℂ)) =
      parabolicStateℂ q u₀ 1 := by
  have hderiv : ∀ s ∈ ([[0, 1]] : Set ℝ),
      HasDerivAt (fun r : ℝ ↦ -Complex.exp (-(q.1.1 : ℂ) * (r : ℂ)) * ((q.1.2 * u₀ : ℝ) : ℂ))
        (Complex.exp (-(q.1.1 : ℂ) * (s : ℂ)) * ((q.1.2 * u₀ : ℝ) : ℂ)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(q.1.1 : ℂ) * (r : ℂ)) (-(q.1.1 : ℂ)) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul (-(q.1.1 : ℂ))
    refine ((h1.cexp.neg).mul_const ((q.1.2 * u₀ : ℝ) : ℂ)).congr_deriv ?_
    rw [q₂_fst_eq_one q]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-(q.1.1 : ℂ) * (s : ℂ)) * ((q.1.2 * u₀ : ℝ) : ℂ)).intervalIntegrable 0 1)]
  dsimp only [parabolicStateℂ]; rw [q₂_fst_eq_one q]
  simp only [Complex.ofReal_one, neg_mul, one_mul, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, div_one, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [show Complex.exp (-1 : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; norm_num]
  ring

/-- Subject-dependent control input `u_{0,i}`: `1` for `i = 0`, `0` for `i ≥ 1`. -/
@[expose] def parabolicInput (i : ℕ) : ℝ := if i = 0 then 1 else 0

/-- Discrete-time output `y_{1,i}(q) = (C(q) x_{1,i}(q))` at `k = 1`, `τ = 1`. -/
@[expose] def parabolicOutput (i : ℕ) (q : Q₂) : ℝ :=
  (parabolicStateℂ q (parabolicInput i) 1).re

/-- Definitional unfolding of `parabolicOutput`. -/
theorem parabolicOutput_def (i : ℕ) (q : Q₂) :
    parabolicOutput i q = (parabolicStateℂ q (parabolicInput i) 1).re := rfl

/-- For `i = 0`, `parabolicOutput 0 q = q₂ (1 - exp(-q₁)) / q₁`. -/
theorem parabolicOutput_zero (q : Q₂) :
    parabolicOutput 0 q = q.1.2 * (1 - Real.exp (-q.1.1)) / q.1.1 := by
  have hexp : (Complex.exp (-((q.1.1 : ℝ) : ℂ))).re = Real.exp (-q.1.1) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  simp [parabolicOutput, parabolicStateℂ, parabolicInput, hexp]

/-- For `i ≠ 0`, `parabolicOutput i q = 0` identically on `Q₂`. -/
theorem parabolicOutput_of_ne_zero {i : ℕ} (hi : i ≠ 0) (q : Q₂) :
    parabolicOutput i q = 0 := by
  simp [parabolicOutput, parabolicStateℂ, parabolicInput, hi]

/-- At `i = 0`, the outputs at `q₂A` and `q₂B` satisfy `0 < y_{1,0}(q₂A) < y_{1,0}(q₂B)`. -/
theorem parabolicOutput_zero_bounds :
    0 < parabolicOutput 0 q₂A ∧ parabolicOutput 0 q₂A < parabolicOutput 0 q₂B := by
  have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simp only [parabolicOutput_zero, q₂A, q₂B]; constructor <;> linarith

/-- Standard normal probability density `φ = gaussianPDFReal 0 1`. -/
@[expose] def stdNormalPdf (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Definitional unfolding of `stdNormalPdf`. -/
theorem stdNormalPdf_def (x : ℝ) :
    stdNormalPdf x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl

/-- `stdNormalPdf` is strictly positive everywhere. -/
theorem stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

/-- `stdNormalPdf` is continuous on `ℝ`. -/
theorem continuous_stdNormalPdf : Continuous stdNormalPdf := by
  unfold stdNormalPdf ProbabilityTheory.gaussianPDFReal; fun_prop

/-- `stdNormalPdf` is bounded above by `stdNormalPdf 0`. -/
theorem stdNormalPdf_le_zero (x : ℝ) : stdNormalPdf x ≤ stdNormalPdf 0 := by
  simp only [stdNormalPdf, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [sq_nonneg x]

/-- Strict monotonicity of `stdNormalPdf` in the squared distance from `0`. -/
theorem stdNormalPdf_lt_of_sq_lt {x y : ℝ} (h : x ^ 2 < y ^ 2) :
    stdNormalPdf y < stdNormalPdf x := by
  simp only [stdNormalPdf, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  linarith

private lemma continuous_stdNormalPdf_sub (c : ℝ) :
    Continuous (fun v : ℝ ↦ stdNormalPdf (v - c)) :=
  continuous_stdNormalPdf.comp (continuous_id.sub continuous_const)

private lemma integrable_stdNormalPdf_sub (c : ℝ) :
    Integrable (fun v : ℝ ↦ stdNormalPdf (v - c)) volume := by
  have heq : (fun v : ℝ ↦ stdNormalPdf (v - c)) = ProbabilityTheory.gaussianPDFReal c 1 :=
    funext fun v ↦ by simp [stdNormalPdf_def, ProbabilityTheory.gaussianPDFReal_sub]
  rw [heq]; exact ProbabilityTheory.integrable_gaussianPDFReal c 1

private lemma integral_pos_interval_stdNormalPdf {a b : ℝ} (hab : a < b) :
    0 < ∫ x in a..b, stdNormalPdf x :=
  intervalIntegral.integral_pos hab continuous_stdNormalPdf.continuousOn
    (fun x _ ↦ (stdNormalPdf_pos x).le) ⟨a, ⟨le_rfl, hab.le⟩, stdNormalPdf_pos a⟩

/-- Subject-level conditional density `f_i(v; q) = φ(v - y_{1,i}(q))`. -/
@[expose] def parabolicDensity (i : ℕ) (v : ℝ) (q : Q₂) : ℝ :=
  stdNormalPdf (v - parabolicOutput i q)

/-- Definitional unfolding of `parabolicDensity`. -/
theorem parabolicDensity_def (i : ℕ) (v : ℝ) (q : Q₂) :
    parabolicDensity i v q = stdNormalPdf (v - parabolicOutput i q) := rfl

/-- Continuity of `q ↦ f_i(v; q)` on `Q₂`. -/
theorem continuous_parabolicDensity_param (i : ℕ) (v : ℝ) :
    Continuous (parabolicDensity i v) := by
  by_cases hi : i = 0
  · subst hi
    have hout : Continuous (parabolicOutput 0) := by
      rw [show parabolicOutput 0 = fun q : Q₂ ↦ q.1.2 * (1 - Real.exp (-q.1.1)) / q.1.1 from
        funext parabolicOutput_zero]
      refine Continuous.div ((continuous_snd.comp continuous_subtype_val).mul
        (continuous_const.sub (Real.continuous_exp.comp
          (continuous_fst.comp continuous_subtype_val).neg)))
        (continuous_fst.comp continuous_subtype_val) fun q ↦ ?_
      rw [q₂_fst_eq_one q]; exact one_ne_zero
    exact continuous_stdNormalPdf.comp (continuous_const.sub hout)
  · have heq : parabolicDensity i v = fun _ : Q₂ ↦ stdNormalPdf v :=
      funext fun q ↦ by simp [parabolicDensity, parabolicOutput_of_ne_zero hi q]
    rw [heq]; exact continuous_const

/-- Borel measurability of `v ↦ f_i(v; q)` on `ℝ`. -/
theorem measurable_parabolicDensity_obs (i : ℕ) (q : Q₂) :
    Measurable (fun v ↦ parabolicDensity i v q) :=
  (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp
    (measurable_id.sub_const (parabolicOutput i q))

/-- Subject-level likelihood contribution `L_i(P; v) = ∫_{Q₂} f_i(v; q) dP(q)`. -/
@[expose] def subjectLikelihood (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂) (v : ℝ) : ℝ :=
  ∫ q, parabolicDensity i v q ∂(P : MeasureTheory.Measure Q₂)

/-- Definitional unfolding of `subjectLikelihood`. -/
theorem subjectLikelihood_def (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂) (v : ℝ) :
    subjectLikelihood i P v = ∫ q, parabolicDensity i v q ∂(P : MeasureTheory.Measure Q₂) := rfl

/-- Exact evaluation of `subjectLikelihood 0 P v` in terms of `weightA P`. -/
theorem subjectLikelihood_zero_eq (P : MeasureTheory.ProbabilityMeasure Q₂) (v : ℝ) :
    subjectLikelihood 0 P v =
      weightA P * stdNormalPdf (v - parabolicOutput 0 q₂A) +
        (1 - weightA P) * stdNormalPdf (v - parabolicOutput 0 q₂B) := by
  conv_lhs =>
    rw [subjectLikelihood_def, eq_twoNodeProbMeasure_weightA P,
      integral_twoNodeProbMeasure q₂A q₂B (weightA P) (weightA_nonneg P) (weightA_le_one P)]
  rfl

/-- For `i ≠ 0`, `subjectLikelihood i P v = stdNormalPdf v` is independent of `P`. -/
theorem subjectLikelihood_of_ne_zero {i : ℕ} (hi : i ≠ 0)
    (P : MeasureTheory.ProbabilityMeasure Q₂) (v : ℝ) :
    subjectLikelihood i P v = stdNormalPdf v := by
  have hconst : (fun q : Q₂ ↦ parabolicDensity i v q) = fun _ ↦ stdNormalPdf v :=
    funext fun q ↦ by simp [parabolicDensity, parabolicOutput_of_ne_zero hi q]
  rw [subjectLikelihood_def, hconst, integral_const, probReal_univ, one_smul]

/-- Joint `m`-subject likelihood `L_{n, m}(P; Y) = ∏_{i : Fin m} L_i(P; Y_i)`. -/
@[expose] def jointLikelihood (m : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂)
    (Y : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, subjectLikelihood i.1 P (Y i)

/-- Definitional unfolding of `jointLikelihood`. -/
theorem jointLikelihood_def (m : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂) (Y : Fin m → ℝ) :
    jointLikelihood m P Y = ∏ i : Fin m, subjectLikelihood i.1 P (Y i) := rfl

/-- True mixing distribution `P₀ = (1/2)(δ_{q_a} + δ_{q_b}) ∈ P(Q₂)`. -/
@[expose] def trueParamDist : MeasureTheory.ProbabilityMeasure Q₂ :=
  twoNodeProbMeasure q₂A q₂B (1 / 2) (by norm_num) (by norm_num)

/-- Definitional unfolding of `trueParamDist`. -/
theorem trueParamDist_def :
    trueParamDist = twoNodeProbMeasure q₂A q₂B (1 / 2) (by norm_num) (by norm_num) := rfl

/-- `weightA trueParamDist = 1 / 2`. -/
theorem weightA_trueParamDist : weightA trueParamDist = 1 / 2 :=
  weightA_twoNodeProbMeasure (1 / 2) (by norm_num) (by norm_num)

/-- Prohorov distance from any `P : ProbabilityMeasure Q₂` to `trueParamDist` equals
`|weightA P - 1 / 2|`. -/
theorem levyProkhorovDist_trueParamDist (P : MeasureTheory.ProbabilityMeasure Q₂) :
    MeasureTheory.levyProkhorovDist
        (P : MeasureTheory.Measure Q₂) (trueParamDist : MeasureTheory.Measure Q₂) =
      |weightA P - 1 / 2| := by
  rw [levyProkhorovDist_Q₂_eq_abs_sub, weightA_trueParamDist]

/-- True marginal density `v ↦ L_i(P₀; v)` of subject `i`. -/
@[expose] def trueMarginalDensity (i : ℕ) (v : ℝ) : ℝ :=
  subjectLikelihood i trueParamDist v

/-- Definitional unfolding of `trueMarginalDensity`. -/
theorem trueMarginalDensity_def (i : ℕ) (v : ℝ) :
    trueMarginalDensity i v = subjectLikelihood i trueParamDist v := rfl

/-- `trueMarginalDensity i v` is strictly positive everywhere. -/
theorem trueMarginalDensity_pos (i : ℕ) (v : ℝ) : 0 < trueMarginalDensity i v := by
  by_cases hi : i = 0
  · subst hi; rw [trueMarginalDensity_def, subjectLikelihood_zero_eq, weightA_trueParamDist]
    linarith [stdNormalPdf_pos (v - parabolicOutput 0 q₂A),
      stdNormalPdf_pos (v - parabolicOutput 0 q₂B)]
  · rw [trueMarginalDensity_def, subjectLikelihood_of_ne_zero hi]; exact stdNormalPdf_pos v

/-- `trueMarginalDensity i` is continuous on `ℝ`. -/
theorem continuous_trueMarginalDensity (i : ℕ) : Continuous (trueMarginalDensity i) := by
  by_cases hi : i = 0
  · subst hi
    have heq : trueMarginalDensity 0 = fun v ↦
        (1 / 2) * stdNormalPdf (v - parabolicOutput 0 q₂A) +
          (1 / 2) * stdNormalPdf (v - parabolicOutput 0 q₂B) := funext fun v ↦ by
      rw [trueMarginalDensity_def, subjectLikelihood_zero_eq, weightA_trueParamDist]; norm_num
    rw [heq]; exact (continuous_const.mul (continuous_stdNormalPdf_sub _)).add
      (continuous_const.mul (continuous_stdNormalPdf_sub _))
  · have heq : trueMarginalDensity i = stdNormalPdf :=
      funext fun v ↦ by rw [trueMarginalDensity_def, subjectLikelihood_of_ne_zero hi]
    rw [heq]; exact continuous_stdNormalPdf

/-- `trueMarginalDensity i` is Lebesgue integrable on `ℝ` with integral `1`. -/
theorem integrable_trueMarginalDensity (i : ℕ) :
    Integrable (trueMarginalDensity i) volume ∧ ∫ v, trueMarginalDensity i v = 1 := by
  by_cases hi : i = 0
  · subst hi
    have heq : trueMarginalDensity 0 = fun v ↦
        (1 / 2) * ProbabilityTheory.gaussianPDFReal (parabolicOutput 0 q₂A) 1 v +
          (1 / 2) * ProbabilityTheory.gaussianPDFReal (parabolicOutput 0 q₂B) 1 v :=
      funext fun v ↦ by
        rw [trueMarginalDensity_def, subjectLikelihood_zero_eq, weightA_trueParamDist]
        simp only [stdNormalPdf_def, ProbabilityTheory.gaussianPDFReal_sub, zero_add]; norm_num
    rw [heq]
    have hA := ProbabilityTheory.integrable_gaussianPDFReal (parabolicOutput 0 q₂A) 1
    have hB := ProbabilityTheory.integrable_gaussianPDFReal (parabolicOutput 0 q₂B) 1
    refine ⟨(hA.const_mul (1 / 2)).add (hB.const_mul (1 / 2)), ?_⟩
    rw [integral_add (hA.const_mul (1 / 2)) (hB.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero]
    norm_num
  · have heq : trueMarginalDensity i = ProbabilityTheory.gaussianPDFReal 0 1 :=
      funext fun v ↦ by rw [trueMarginalDensity_def, subjectLikelihood_of_ne_zero hi]; rfl
    rw [heq]; exact ⟨ProbabilityTheory.integrable_gaussianPDFReal 0 1,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- True marginal probability distribution of subject `i`'s observation `Y_{1,i}`. -/
@[expose] def trueMarginalLaw (i : ℕ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun v ↦ ENNReal.ofReal (trueMarginalDensity i v))

/-- `trueMarginalLaw i` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_trueMarginalLaw (i : ℕ) :
    MeasureTheory.IsProbabilityMeasure (trueMarginalLaw i) where
  measure_univ := by
    rw [trueMarginalLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have ⟨hint, hval⟩ := integrable_trueMarginalDensity i
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun v ↦ (trueMarginalDensity_pos i v).le), hval, ENNReal.ofReal_one]

/-- True joint `m`-subject product distribution on `Fin m → ℝ`. -/
@[expose] def trueJointLaw (m : ℕ) : MeasureTheory.Measure (Fin m → ℝ) :=
  MeasureTheory.Measure.pi (fun i : Fin m ↦ trueMarginalLaw i.1)

private lemma subjectLikelihood_zero_fun (P : MeasureTheory.ProbabilityMeasure Q₂) :
    (fun v : ℝ ↦ subjectLikelihood 0 P v) = fun v ↦
      weightA P * stdNormalPdf (v - parabolicOutput 0 q₂A) +
        (1 - weightA P) * stdNormalPdf (v - parabolicOutput 0 q₂B) :=
  funext (subjectLikelihood_zero_eq P)

private lemma ne_prod_of_twoNode_ne {m : ℕ} (hm : 0 < m)
    {P₁ : MeasureTheory.ProbabilityMeasure Q₂} (hP₁ : P₁ ≠ trueParamDist)
    {F : ℕ → MeasureTheory.ProbabilityMeasure Q₂ → ℝ}
    (htail_eq : ∀ i : ℕ, i ≠ 0 → ∀ P, F i P = F i trueParamDist)
    (htail_pos : ∀ i : ℕ, i ≠ 0 → 0 < F i trueParamDist)
    {c₀ c₁ : ℝ} (hc_ne : c₀ ≠ c₁)
    (hF0 : ∀ P, F 0 P = weightA P * c₀ + (1 - weightA P) * c₁) :
    (∏ i : Fin m, F i.1 P₁) ≠ (∏ i : Fin m, F i.1 trueParamDist) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hprod_tail : 0 < ∏ i ∈ Finset.univ.erase i₀, F i.1 trueParamDist :=
    Finset.prod_pos fun i hi ↦ htail_pos i.1 (fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0))
  have hfactor : ∀ P : ProbabilityMeasure Q₂,
      (∏ i : Fin m, F i.1 P) = F 0 P * (∏ i ∈ Finset.univ.erase i₀, F i.1 trueParamDist) :=
    fun P ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
      exact htail_eq i.1 (fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)) P
  rw [hfactor P₁, hfactor trueParamDist]
  intro heq
  have h0 := mul_right_cancel₀ hprod_tail.ne' heq
  rw [hF0 P₁, hF0 trueParamDist, weightA_trueParamDist] at h0
  have hp_ne : weightA P₁ ≠ 1 / 2 := by
    intro hp; apply hP₁; rw [eq_twoNodeProbMeasure_weightA P₁, trueParamDist_def]; congr 1
  rcases mul_eq_zero.mp (show (weightA P₁ - 1 / 2) * (c₀ - c₁) = 0 by linarith) with h1 | h2
  · exact hp_ne (sub_eq_zero.mp h1)
  · exact hc_ne (sub_eq_zero.mp h2)

/-- Product CDF identifiability over lower orthants `(-∞, z_i]` holds at every sample size
`m ≥ 1`. -/
theorem identifiable_product_cdf_Iic {m : ℕ} (hm : 0 < m)
    {P₁ : MeasureTheory.ProbabilityMeasure Q₂} (hP₁ : P₁ ≠ trueParamDist) :
    ∃ z : Fin m → ℝ,
      (∏ i : Fin m, ∫ v in Set.Iic (z i), subjectLikelihood i.1 P₁ v) ≠
        (∏ i : Fin m, ∫ v in Set.Iic (z i), subjectLikelihood i.1 trueParamDist v) := by
  let μ₀ : ℝ := parabolicOutput 0 q₂A; let μ₁ : ℝ := parabolicOutput 0 q₂B
  have hint0 : Integrable stdNormalPdf volume := by
    simpa only [sub_zero] using integrable_stdNormalPdf_sub 0
  refine ⟨fun i ↦ if i.1 = 0 then μ₀ else 1, ne_prod_of_twoNode_ne hm hP₁
    (F := fun i P ↦ ∫ v in Set.Iic (if i = 0 then μ₀ else 1), subjectLikelihood i P v)
    (fun i hi P ↦ by simp only [hi, ↓reduceIte, subjectLikelihood_of_ne_zero hi])
    (fun i hi ↦ ?_)
    (c₀ := ∫ v in Set.Iic μ₀, stdNormalPdf (v - μ₀))
    (c₁ := ∫ v in Set.Iic μ₀, stdNormalPdf (v - μ₁)) ?_ ?_⟩
  · simp only [hi, ↓reduceIte, subjectLikelihood_of_ne_zero hi]
    have hint_pos := integral_pos_interval_stdNormalPdf zero_lt_one
    rw [intervalIntegral.integral_of_le zero_le_one] at hint_pos
    exact lt_of_lt_of_le hint_pos (setIntegral_mono_set hint0.integrableOn
      (ae_of_all _ fun v ↦ (stdNormalPdf_pos v).le) Ioc_subset_Iic_self.eventuallySubset)
  · have hshift : ∀ c : ℝ,
        (∫ v in Set.Iic μ₀, stdNormalPdf (v - c)) = ∫ t in Set.Iic (μ₀ - c), stdNormalPdf t :=
      fun c ↦ by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
        have hfun : (fun v : ℝ ↦ (Set.Iic μ₀).indicator (fun w ↦ stdNormalPdf (w - c)) v) =
            (fun v : ℝ ↦ (Set.Iic (μ₀ - c)).indicator stdNormalPdf (v - c)) := by
          ext v; by_cases hv : v ≤ μ₀
          · simp [Set.indicator, hv, sub_le_sub_right hv c]
          · have hv' : ¬ v - c ≤ μ₀ - c := fun h ↦ hv ((sub_le_sub_iff_right c).mp h)
            simp [Set.indicator, hv, hv']
        rw [hfun]; exact integral_sub_right_eq_self ((Set.Iic (μ₀ - c)).indicator stdNormalPdf) c
    rw [hshift μ₀, hshift μ₁, sub_self]
    have hneg : μ₀ - μ₁ < 0 := sub_neg.mpr parabolicOutput_zero_bounds.2
    intro heq
    rw [(Iic_union_Ioc_eq_Iic hneg.le).symm, setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hint0.integrableOn hint0.integrableOn] at heq
    linarith [show 0 < ∫ t in Set.Ioc (μ₀ - μ₁) 0, stdNormalPdf t by
      rw [← intervalIntegral.integral_of_le hneg.le]; exact integral_pos_interval_stdNormalPdf hneg]
  · intro P; simp only [↓reduceIte]
    rw [subjectLikelihood_zero_fun P, integral_add
      ((integrable_stdNormalPdf_sub μ₀).integrableOn.const_mul _)
      ((integrable_stdNormalPdf_sub μ₁).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul]

/-- Product identifiability also holds for the literal `[0, z_i]` integral printed in the source
statement at every sample size `m ≥ 1`. -/
theorem identifiable_product_cdf_interval {m : ℕ} (hm : 0 < m)
    {P₁ : MeasureTheory.ProbabilityMeasure Q₂} (hP₁ : P₁ ≠ trueParamDist) :
    ∃ z : Fin m → ℝ,
      (∏ i : Fin m, ∫ v in (0 : ℝ)..(z i), subjectLikelihood i.1 P₁ v) ≠
        (∏ i : Fin m, ∫ v in (0 : ℝ)..(z i), subjectLikelihood i.1 trueParamDist v) := by
  let μ₀ : ℝ := parabolicOutput 0 q₂A; let μ₁ : ℝ := parabolicOutput 0 q₂B
  have hμ₁_eq : μ₁ = 3 * μ₀ := by simp only [μ₀, μ₁, parabolicOutput_zero, q₂A, q₂B]; ring
  refine ⟨fun i ↦ if i.1 = 0 then μ₀ else 1, ne_prod_of_twoNode_ne hm hP₁
    (F := fun i P ↦ ∫ v in (0 : ℝ)..(if i = 0 then μ₀ else 1), subjectLikelihood i P v)
    (fun i hi P ↦ by simp only [hi, ↓reduceIte, subjectLikelihood_of_ne_zero hi])
    (fun i hi ↦ by
      simp only [hi, ↓reduceIte, subjectLikelihood_of_ne_zero hi]
      exact integral_pos_interval_stdNormalPdf zero_lt_one)
    (c₀ := ∫ v in (0 : ℝ)..μ₀, stdNormalPdf (v - μ₀))
    (c₁ := ∫ v in (0 : ℝ)..μ₀, stdNormalPdf (v - μ₁)) ?_ ?_⟩
  · have hsub_pos :
        0 < ∫ v in (0 : ℝ)..μ₀, (stdNormalPdf (v - μ₀) - stdNormalPdf (v - μ₁)) := by
      refine intervalIntegral.integral_pos parabolicOutput_zero_bounds.1
        ((continuous_stdNormalPdf_sub μ₀).sub (continuous_stdNormalPdf_sub μ₁)).continuousOn
        (fun v hv ↦ sub_nonneg.mpr (stdNormalPdf_lt_of_sq_lt ?_).le)
        ⟨μ₀ / 2, ⟨by linarith [parabolicOutput_zero_bounds.1],
          by linarith [parabolicOutput_zero_bounds.1]⟩, sub_pos.mpr (stdNormalPdf_lt_of_sq_lt ?_)⟩
      · have hv0 : 0 < v := hv.1; have hv1 : v ≤ μ₀ := hv.2
        have hsq : (v - μ₁) ^ 2 - (v - μ₀) ^ 2 = 4 * μ₀ * (2 * μ₀ - v) := by rw [hμ₁_eq]; ring
        nlinarith [parabolicOutput_zero_bounds.1]
      · have hsq : (μ₀ / 2 - μ₁) ^ 2 - (μ₀ / 2 - μ₀) ^ 2 = 6 * μ₀ ^ 2 := by rw [hμ₁_eq]; ring
        nlinarith [sq_pos_of_pos parabolicOutput_zero_bounds.1]
    rw [intervalIntegral.integral_sub ((continuous_stdNormalPdf_sub μ₀).intervalIntegrable 0 μ₀)
      ((continuous_stdNormalPdf_sub μ₁).intervalIntegrable 0 μ₀)] at hsub_pos
    linarith
  · intro P; simp only [↓reduceIte]
    rw [subjectLikelihood_zero_fun P, intervalIntegral.integral_add
      (((continuous_stdNormalPdf_sub μ₀).const_mul _).intervalIntegrable 0 μ₀)
      (((continuous_stdNormalPdf_sub μ₁).const_mul _).intervalIntegrable 0 μ₀),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Local supremum `sup_{P' ∈ B_ε(P)} L_i(P'; v)` over the Prohorov ball of radius `ε`. -/
@[expose] def supBallLikelihood (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂) (ε v : ℝ) : ℝ :=
  sSup ((fun P' : MeasureTheory.ProbabilityMeasure Q₂ ↦ subjectLikelihood i P' v) ''
    {P' : MeasureTheory.ProbabilityMeasure Q₂ |
      MeasureTheory.levyProkhorovDist
        (P' : MeasureTheory.Measure Q₂) (P : MeasureTheory.Measure Q₂) < ε})

/-- Definitional unfolding of `supBallLikelihood`. -/
theorem supBallLikelihood_def (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂) (ε v : ℝ) :
    supBallLikelihood i P ε v =
      sSup ((fun P' : MeasureTheory.ProbabilityMeasure Q₂ ↦ subjectLikelihood i P' v) ''
        {P' : MeasureTheory.ProbabilityMeasure Q₂ |
          MeasureTheory.levyProkhorovDist
            (P' : MeasureTheory.Measure Q₂) (P : MeasureTheory.Measure Q₂) < ε}) := rfl

private def twoNodeAffine (p A B : ℝ) : ℝ := p * A + (1 - p) * B

private lemma twoNodeAffine_pos {p A B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 < A) (hB : 0 < B) : 0 < twoNodeAffine p A B := by
  dsimp only [twoNodeAffine]; rcases eq_or_lt_of_le hp0 with rfl | hpos <;> nlinarith

private lemma twoNodeAffine_le_two_avg {p A B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 < A) (hB : 0 < B) : twoNodeAffine p A B ≤ 2 * twoNodeAffine (1 / 2) A B := by
  dsimp only [twoNodeAffine]; nlinarith

private lemma supBallLikelihood_of_ne_zero {i : ℕ} (hi : i ≠ 0)
    (P : MeasureTheory.ProbabilityMeasure Q₂) {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    supBallLikelihood i P ε v = stdNormalPdf v := by
  have hset : ((fun P' : ProbabilityMeasure Q₂ ↦ subjectLikelihood i P' v) ''
      {P' : ProbabilityMeasure Q₂ |
        levyProkhorovDist (P' : Measure Q₂) (P : Measure Q₂) < ε}) = {stdNormalPdf v} := by
    ext x; simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨P', _, h⟩ ↦ h ▸ subjectLikelihood_of_ne_zero hi P' v,
      fun hx ↦ ⟨P, by rwa [levyProkhorovDist_self],
        (subjectLikelihood_of_ne_zero hi P v).trans hx.symm⟩⟩
  rw [supBallLikelihood_def, hset, csSup_singleton]

private lemma supBallLikelihood_zero_eq (P : MeasureTheory.ProbabilityMeasure Q₂)
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    supBallLikelihood 0 P ε v =
      max (twoNodeAffine (max 0 (weightA P - ε))
            (stdNormalPdf (v - parabolicOutput 0 q₂A))
            (stdNormalPdf (v - parabolicOutput 0 q₂B)))
          (twoNodeAffine (min 1 (weightA P + ε))
            (stdNormalPdf (v - parabolicOutput 0 q₂A))
            (stdNormalPdf (v - parabolicOutput 0 q₂B))) := by
  set p : ℝ := weightA P; set pLo : ℝ := max 0 (p - ε); set pHi : ℝ := min 1 (p + ε)
  set A : ℝ := stdNormalPdf (v - parabolicOutput 0 q₂A)
  set B : ℝ := stdNormalPdf (v - parabolicOutput 0 q₂B)
  have hp0 : 0 ≤ p := weightA_nonneg P; have hp1 : p ≤ 1 := weightA_le_one P
  have hpLo0 : 0 ≤ pLo := le_max_left 0 (p - ε); have hpLo_le : pLo ≤ p := max_le hp0 (by linarith)
  have hpHi1 : pHi ≤ 1 := min_le_left 1 (p + ε); have hp_le_Hi : p ≤ pHi := le_min hp1 (by linarith)
  have hne : ((fun P' : ProbabilityMeasure Q₂ ↦ subjectLikelihood 0 P' v) ''
      {P' : ProbabilityMeasure Q₂ |
        levyProkhorovDist (P' : Measure Q₂) (P : Measure Q₂) < ε}).Nonempty :=
    ⟨subjectLikelihood 0 P v, P, by rw [mem_ofPred_eq, levyProkhorovDist_self]; exact hε, rfl⟩
  rw [supBallLikelihood_def]; refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_; rintro _ ⟨P', hP'dist, rfl⟩; dsimp only
    rw [subjectLikelihood_zero_eq P' v]
    change twoNodeAffine (weightA P') A B ≤ max (twoNodeAffine pLo A B) (twoNodeAffine pHi A B)
    rw [mem_ofPred_eq, levyProkhorovDist_Q₂_eq_abs_sub P' P] at hP'dist
    have hp'_ge : pLo ≤ weightA P' :=
      max_le (weightA_nonneg P') (by linarith [(abs_lt.mp hP'dist).1])
    have hp'_le : weightA P' ≤ pHi :=
      le_min (weightA_le_one P') (by linarith [(abs_lt.mp hP'dist).2])
    have hlin : ∀ {x y : ℝ}, twoNodeAffine x A B - twoNodeAffine y A B = (x - y) * (A - B) :=
      fun {x y} ↦ by dsimp only [twoNodeAffine]; ring
    rcases le_or_gt A B with hAB | hAB
    · exact le_max_of_le_left (by have := hlin (x := pLo) (y := weightA P'); nlinarith)
    · exact le_max_of_le_right (by have := hlin (x := pHi) (y := weightA P'); nlinarith)
  · have hbdd : BddAbove ((fun P' : ProbabilityMeasure Q₂ ↦ subjectLikelihood 0 P' v) ''
        {P' : ProbabilityMeasure Q₂ |
          levyProkhorovDist (P' : Measure Q₂) (P : Measure Q₂) < ε}) := by
      refine ⟨stdNormalPdf 0, ?_⟩; rintro _ ⟨P', _, rfl⟩; dsimp only
      rw [subjectLikelihood_zero_eq P' v]
      nlinarith [stdNormalPdf_le_zero (v - parabolicOutput 0 q₂A),
        stdNormalPdf_le_zero (v - parabolicOutput 0 q₂B), weightA_nonneg P', weightA_le_one P']
    have hbranch : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → |q - p| ≤ ε →
        twoNodeAffine q A B ≤ sSup ((fun P' : ProbabilityMeasure Q₂ ↦ subjectLikelihood 0 P' v) ''
          {P' : ProbabilityMeasure Q₂ |
            levyProkhorovDist (P' : Measure Q₂) (P : Measure Q₂) < ε}) := fun q hq0 hq1 hqp ↦ by
      let seq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 1)) * q + (1 / ((n : ℝ) + 1)) * p
      have hseq_lim : Tendsto seq atTop (𝓝 q) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto seq atTop (𝓝 ((1 - 0) * q + 0 * p)) :=
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const q).add (hinv.mul_const p)
        simpa only [sub_zero, one_mul, zero_mul, add_zero] using h1
      refine le_of_tendsto'
        ((hseq_lim.mul_const A).add ((tendsto_const_nhds.sub hseq_lim).mul_const B)) fun n ↦ ?_
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      let Qn : ProbabilityMeasure Q₂ := twoNodeProbMeasure q₂A q₂B (seq n)
        (by dsimp only [seq]; nlinarith) (by dsimp only [seq]; nlinarith)
      have hdist : levyProkhorovDist (Qn : Measure Q₂) (P : Measure Q₂) < ε := by
        rw [levyProkhorovDist_Q₂_eq_abs_sub, weightA_twoNodeProbMeasure]
        have hsub : seq n - p = (1 - 1 / ((n : ℝ) + 1)) * (q - p) := by dsimp only [seq]; ring
        rw [hsub, abs_mul, abs_of_nonneg (by linarith)]
        rcases eq_or_lt_of_le (abs_nonneg (q - p)) with h0 | hpos
        · rw [← h0, mul_zero]; exact hε
        · nlinarith
      have hle := le_csSup hbdd ⟨Qn, hdist, rfl⟩; dsimp only at hle
      rw [subjectLikelihood_zero_eq, weightA_twoNodeProbMeasure] at hle; exact hle
    exact max_le
      (hbranch pLo hpLo0 (hpLo_le.trans hp1)
        (abs_le.mpr ⟨by linarith [le_max_right 0 (p - ε)], by linarith⟩))
      (hbranch pHi (hp0.trans hp_le_Hi) hpHi1
        (abs_le.mpr ⟨by linarith, by linarith [min_le_right 1 (p + ε)]⟩))

/-- Integrand `[log (sup_{P' ∈ B_ε(P)} L_i(P'; v) / L_i(P₀; v))]^+` in the Kiefer–Wolfowitz
integrability condition. -/
@[expose] def kieferIntegrand (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂) (ε v : ℝ) : ℝ :=
  max (Real.log (supBallLikelihood i P ε v / trueMarginalDensity i v)) 0

/-- Definitional unfolding of `kieferIntegrand`. -/
theorem kieferIntegrand_def (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂) (ε v : ℝ) :
    kieferIntegrand i P ε v =
      max (Real.log (supBallLikelihood i P ε v / trueMarginalDensity i v)) 0 := rfl

private lemma supBallLikelihood_pos (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂)
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) : 0 < supBallLikelihood i P ε v := by
  by_cases hi : i = 0
  · subst hi; rw [supBallLikelihood_zero_eq P hε v]
    exact lt_max_of_lt_left (twoNodeAffine_pos (le_max_left _ _)
      (max_le zero_le_one (by linarith [weightA_le_one P]))
      (stdNormalPdf_pos _) (stdNormalPdf_pos _))
  · rw [supBallLikelihood_of_ne_zero hi P hε v]; exact stdNormalPdf_pos v

private lemma kieferIntegrand_bounds (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂)
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    0 ≤ kieferIntegrand i P ε v ∧ kieferIntegrand i P ε v ≤ Real.log 2 := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨le_max_right _ _, max_le ?_ hlog2_nn⟩
  have hden_pos : 0 < trueMarginalDensity i v := trueMarginalDensity_pos i v
  refine Real.log_le_log (div_pos (supBallLikelihood_pos i P hε v) hden_pos)
    ((div_le_iff₀ hden_pos).mpr ?_)
  by_cases hi : i = 0
  · subst hi; rw [supBallLikelihood_zero_eq P hε v]
    rw [show trueMarginalDensity 0 v = twoNodeAffine (1 / 2)
      (stdNormalPdf (v - parabolicOutput 0 q₂A)) (stdNormalPdf (v - parabolicOutput 0 q₂B)) from by
        rw [trueMarginalDensity_def, subjectLikelihood_zero_eq, weightA_trueParamDist]; rfl]
    exact max_le
      (twoNodeAffine_le_two_avg (le_max_left _ _)
        (max_le zero_le_one (by linarith [weightA_le_one P]))
        (stdNormalPdf_pos _) (stdNormalPdf_pos _))
      (twoNodeAffine_le_two_avg (le_min zero_le_one (by linarith [weightA_nonneg P]))
        (min_le_left _ _) (stdNormalPdf_pos _) (stdNormalPdf_pos _))
  · rw [supBallLikelihood_of_ne_zero hi P hε v, trueMarginalDensity_def,
      subjectLikelihood_of_ne_zero hi]
    linarith [stdNormalPdf_pos v]

private lemma continuous_kieferIntegrand (i : ℕ) (P : MeasureTheory.ProbabilityMeasure Q₂)
    {ε : ℝ} (hε : 0 < ε) : Continuous (kieferIntegrand i P ε) := by
  by_cases hi : i = 0
  · subst hi
    have hsup_cont : Continuous (supBallLikelihood 0 P ε) := by
      rw [show supBallLikelihood 0 P ε = fun v ↦
          max (twoNodeAffine (max 0 (weightA P - ε)) (stdNormalPdf (v - parabolicOutput 0 q₂A))
                (stdNormalPdf (v - parabolicOutput 0 q₂B)))
              (twoNodeAffine (min 1 (weightA P + ε)) (stdNormalPdf (v - parabolicOutput 0 q₂A))
                (stdNormalPdf (v - parabolicOutput 0 q₂B))) from
        funext (supBallLikelihood_zero_eq P hε)]
      exact ((continuous_const.mul (continuous_stdNormalPdf_sub _)).add
        (continuous_const.mul (continuous_stdNormalPdf_sub _))).max
        ((continuous_const.mul (continuous_stdNormalPdf_sub _)).add
          (continuous_const.mul (continuous_stdNormalPdf_sub _)))
    exact ((hsup_cont.div (continuous_trueMarginalDensity 0)
      fun v ↦ (trueMarginalDensity_pos 0 v).ne').log
      fun v ↦ (div_pos (supBallLikelihood_pos 0 P hε v)
        (trueMarginalDensity_pos 0 v)).ne').max continuous_const
  · have heq : kieferIntegrand i P ε = fun _ ↦ 0 := funext fun v ↦ by
      rw [kieferIntegrand_def, supBallLikelihood_of_ne_zero hi P hε v,
        trueMarginalDensity_def, subjectLikelihood_of_ne_zero hi,
        div_self (stdNormalPdf_pos v).ne', Real.log_one, max_self]
    rw [heq]; exact continuous_const

/-- For every subject `i` and every `P : ProbabilityMeasure Q₂`, the Kiefer–Wolfowitz
expectation converges as `ε → 0⁺` to a finite limit bounded by `log 2`. -/
theorem tendsto_kiefer_expectation_nhdsWithin_zero (i : ℕ)
    (P : MeasureTheory.ProbabilityMeasure Q₂) :
    Filter.Tendsto
        (fun ε ↦ ∫ v, kieferIntegrand i P ε v ∂(trueMarginalLaw i))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ v, max (Real.log (subjectLikelihood i P v / trueMarginalDensity i v)) 0
          ∂(trueMarginalLaw i))) ∧
      (∫ v, max (Real.log (subjectLikelihood i P v / trueMarginalDensity i v)) 0
        ∂(trueMarginalLaw i)) ≤ Real.log 2 := by
  have hlim_pt : ∀ v : ℝ, Tendsto (fun ε ↦ kieferIntegrand i P ε v)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (max (Real.log (subjectLikelihood i P v / trueMarginalDensity i v)) 0)) := by
    intro v; by_cases hi : i = 0
    · subst hi
      have hclamp : ∀ {c : ℝ} {f : ℝ → ℝ}, Continuous f → f 0 = c →
          Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c) :=
        fun hf h0 ↦ by simpa only [h0] using (hf.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hlo := hclamp (continuous_const.max (continuous_const.sub continuous_id))
        (by simp [weightA_nonneg P] : max (0 : ℝ) (weightA P - 0) = weightA P)
      have hhi := hclamp (continuous_const.min (continuous_const.add continuous_id))
        (by simp [weightA_le_one P] : min (1 : ℝ) (weightA P + 0) = weightA P)
      set A : ℝ := stdNormalPdf (v - parabolicOutput 0 q₂A)
      set B : ℝ := stdNormalPdf (v - parabolicOutput 0 q₂B)
      have hsup_lim : Tendsto (fun ε ↦ supBallLikelihood 0 P ε v)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (subjectLikelihood 0 P v)) := by
        have hmax := ((hlo.mul_const A).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hlo).mul_const B)).max
          ((hhi.mul_const A).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hhi).mul_const B))
        rw [max_self, ← subjectLikelihood_zero_eq P v] at hmax
        refine hmax.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (supBallLikelihood_zero_eq P hε v).symm
      have hnum_pos : 0 < subjectLikelihood 0 P v := by
        rw [subjectLikelihood_zero_eq]
        exact twoNodeAffine_pos (weightA_nonneg P) (weightA_le_one P)
          (stdNormalPdf_pos _) (stdNormalPdf_pos _)
      exact ((hsup_lim.div_const (trueMarginalDensity 0 v)).log
        (div_pos hnum_pos (trueMarginalDensity_pos 0 v)).ne').max tendsto_const_nhds
    · have heq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), kieferIntegrand i P ε v = 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [kieferIntegrand_def, supBallLikelihood_of_ne_zero hi P hε v,
          trueMarginalDensity_def, subjectLikelihood_of_ne_zero hi,
          div_self (stdNormalPdf_pos v).ne', Real.log_one, max_self]
      rw [trueMarginalDensity_def, subjectLikelihood_of_ne_zero hi,
        subjectLikelihood_of_ne_zero hi, div_self (stdNormalPdf_pos v).ne', Real.log_one, max_self]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
  have hbound_ae : ∀ {ε : ℝ}, 0 < ε →
      ∀ᵐ v ∂(trueMarginalLaw i), ‖kieferIntegrand i P ε v‖ ≤ Real.log 2 :=
    fun hε ↦ ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (kieferIntegrand_bounds i P hε v).1]
      exact (kieferIntegrand_bounds i P hε v).2
  have hint_eps : ∀ {ε : ℝ}, 0 < ε → Integrable (kieferIntegrand i P ε) (trueMarginalLaw i) :=
    fun hε ↦ Integrable.of_bound (continuous_kieferIntegrand i P hε).aestronglyMeasurable
      (Real.log 2) (hbound_ae hε)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := trueMarginalLaw i) (fun _ : ℝ ↦ Real.log 2)
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (hint_eps hε).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hbound_ae hε)
    (integrable_const (Real.log 2)) (ae_of_all _ hlim_pt)
  refine ⟨htend, le_of_tendsto htend ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_mono (hint_eps hε) (integrable_const (Real.log 2))
    fun v ↦ (kieferIntegrand_bounds i P hε v).2).trans_eq (by simp [probReal_univ])

/-- Measurable Dirac maximum likelihood estimator selecting `δ_{q₂A}` when `Y₀ ≤ (μ₀ + μ₁)/2`
and `δ_{q₂B}` otherwise. -/
@[expose] def diracMle (m : ℕ) (Y : Fin m → ℝ) : MeasureTheory.ProbabilityMeasure Q₂ :=
  if h : 0 < m then
    if Y ⟨0, h⟩ ≤ (parabolicOutput 0 q₂A + parabolicOutput 0 q₂B) / 2 then
      diracProbMeasure q₂A else diracProbMeasure q₂B
  else diracProbMeasure q₂A

/-- Definitional unfolding of `diracMle` for `0 < m`. -/
theorem diracMle_def {m : ℕ} (hm : 0 < m) (Y : Fin m → ℝ) :
    diracMle m Y =
      if Y ⟨0, hm⟩ ≤ (parabolicOutput 0 q₂A + parabolicOutput 0 q₂B) / 2 then
        diracProbMeasure q₂A else diracProbMeasure q₂B :=
  dite_eq_left hm

/-- `diracMle m` is Borel measurable on `Fin m → ℝ`. -/
theorem measurable_diracMle (m : ℕ) : Measurable (diracMle m) := by
  by_cases hm : 0 < m
  · have heq : diracMle m = fun Y : Fin m → ℝ ↦
        if Y ⟨0, hm⟩ ≤ (parabolicOutput 0 q₂A + parabolicOutput 0 q₂B) / 2 then
          diracProbMeasure q₂A else diracProbMeasure q₂B := funext (diracMle_def hm)
    rw [heq]; exact Measurable.ite
      (measurableSet_le (measurable_pi_apply (⟨0, hm⟩ : Fin m)) measurable_const)
      measurable_const measurable_const
  · have heq : diracMle m = fun _ : Fin m → ℝ ↦ diracProbMeasure q₂A :=
      funext fun Y ↦ dite_eq_right hm
    rw [heq]; exact measurable_const

private lemma jointLikelihood_factor {m : ℕ} (hm : 0 < m)
    (P : MeasureTheory.ProbabilityMeasure Q₂) (Y : Fin m → ℝ) :
    jointLikelihood m P Y =
      subjectLikelihood 0 P (Y ⟨0, hm⟩) * ∏ i ∈ Finset.univ.erase ⟨0, hm⟩, stdNormalPdf (Y i) := by
  rw [jointLikelihood_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩)]
  exact congrArg _ (Finset.prod_congr rfl fun i hi ↦
    subjectLikelihood_of_ne_zero (fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)) P (Y i))

private lemma stdNormalPdf_sub_cmp (y : ℝ) :
    let μ₀ := parabolicOutput 0 q₂A; let μ₁ := parabolicOutput 0 q₂B
    (y < (μ₀ + μ₁) / 2 → stdNormalPdf (y - μ₁) < stdNormalPdf (y - μ₀)) ∧
      ((μ₀ + μ₁) / 2 < y → stdNormalPdf (y - μ₀) < stdNormalPdf (y - μ₁)) ∧
      (y = (μ₀ + μ₁) / 2 → stdNormalPdf (y - μ₀) = stdNormalPdf (y - μ₁)) := by
  dsimp only
  set μ₀ : ℝ := parabolicOutput 0 q₂A; set μ₁ : ℝ := parabolicOutput 0 q₂B
  have hμ : μ₀ < μ₁ := parabolicOutput_zero_bounds.2
  have hsq : (y - μ₁) ^ 2 - (y - μ₀) ^ 2 = (2 * y - (μ₀ + μ₁)) * (μ₀ - μ₁) := by ring
  refine ⟨fun hlt ↦ stdNormalPdf_lt_of_sq_lt (by nlinarith),
    fun hgt ↦ stdNormalPdf_lt_of_sq_lt (by nlinarith), fun heq ↦ ?_⟩
  subst heq
  simp [stdNormalPdf_def, ProbabilityTheory.gaussianPDFReal,
    show ((μ₀ + μ₁) / 2 - μ₁) ^ 2 = ((μ₀ + μ₁) / 2 - μ₀) ^ 2 by ring]

private lemma weightA_diracProbMeasure :
    weightA (diracProbMeasure q₂A) = 1 ∧ weightA (diracProbMeasure q₂B) = 0 :=
  ⟨by rw [weightA_def, measureReal_def, coe_diracProbMeasure,
        Measure.dirac_apply_of_mem (mem_singleton q₂A), ENNReal.toReal_one],
   by simp [weightA_def, measureReal_def, Measure.dirac_apply', q₂A_ne_q₂B.symm]⟩

private lemma subjectLikelihood_zero_optimality (P : MeasureTheory.ProbabilityMeasure Q₂) (y : ℝ) :
    let mid := (parabolicOutput 0 q₂A + parabolicOutput 0 q₂B) / 2
    (y ≤ mid → subjectLikelihood 0 P y ≤ subjectLikelihood 0 (diracProbMeasure q₂A) y) ∧
    (mid ≤ y → subjectLikelihood 0 P y ≤ subjectLikelihood 0 (diracProbMeasure q₂B) y) ∧
    (y < mid → subjectLikelihood 0 (diracProbMeasure q₂A) y ≤ subjectLikelihood 0 P y →
      weightA P = 1) ∧
    (mid < y → subjectLikelihood 0 (diracProbMeasure q₂B) y ≤ subjectLikelihood 0 P y →
      weightA P = 0) := by
  dsimp only
  have hp0 : 0 ≤ weightA P := weightA_nonneg P; have hp1 : weightA P ≤ 1 := weightA_le_one P
  rw [subjectLikelihood_zero_eq P y,
    subjectLikelihood_zero_eq (diracProbMeasure q₂A) y, weightA_diracProbMeasure.1,
    subjectLikelihood_zero_eq (diracProbMeasure q₂B) y, weightA_diracProbMeasure.2]
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_, fun hlt _ ↦ ?_, fun hgt _ ↦ ?_⟩
  · rcases lt_or_eq_of_le hle with hlt | heq
    · have := (stdNormalPdf_sub_cmp y).1 hlt; nlinarith
    · have := (stdNormalPdf_sub_cmp y).2.2 heq; nlinarith
  · rcases lt_or_eq_of_le hge with hgt | heq
    · have := (stdNormalPdf_sub_cmp y).2.1 hgt; nlinarith
    · have := (stdNormalPdf_sub_cmp y).2.2 heq.symm; nlinarith
  · have := (stdNormalPdf_sub_cmp y).1 hlt; nlinarith
  · have := (stdNormalPdf_sub_cmp y).2.1 hgt; nlinarith

/-- For every `m ≥ 1` and every observation vector `Y : Fin m → ℝ`, `diracMle m Y` is a global
maximizer of `jointLikelihood m (·) Y`, yet its Lévy–Prokhorov distance to `trueParamDist` is
identically `1 / 2`. -/
theorem counterexample_theorem2_non_iid_inconsistency {m : ℕ} (hm : 0 < m) (Y : Fin m → ℝ) :
    (∀ P : MeasureTheory.ProbabilityMeasure Q₂,
      jointLikelihood m P Y ≤ jointLikelihood m (diracMle m Y) Y) ∧
      MeasureTheory.levyProkhorovDist
        (diracMle m Y : MeasureTheory.Measure Q₂)
        (trueParamDist : MeasureTheory.Measure Q₂) = 1 / 2 := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨fun P ↦ ?_, ?_⟩
  · rw [jointLikelihood_factor hm P Y, jointLikelihood_factor hm (diracMle m Y) Y]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ (stdNormalPdf_pos _).le)
    rw [diracMle_def hm Y]; split_ifs with hle
    · exact (subjectLikelihood_zero_optimality P (Y i₀)).1 hle
    · exact (subjectLikelihood_zero_optimality P (Y i₀)).2.1 (le_of_not_ge hle)
  · rw [levyProkhorovDist_trueParamDist, diracMle_def hm Y]; split_ifs with hle
    · rw [weightA_diracProbMeasure.1]; norm_num
    · rw [weightA_diracProbMeasure.2]; norm_num

/-- Almost surely under the true `m`-subject joint distribution `trueJointLaw m`, every global
maximizer `P_hat` of `jointLikelihood m (·) Y` has Lévy–Prokhorov distance `1 / 2` to
`trueParamDist`. -/
theorem counterexample_theorem2_ae_all_maximizers {m : ℕ} (hm : 0 < m) :
    ∀ᵐ Y ∂(trueJointLaw m),
      ∀ P_hat : MeasureTheory.ProbabilityMeasure Q₂,
        (∀ P : MeasureTheory.ProbabilityMeasure Q₂,
          jointLikelihood m P Y ≤ jointLikelihood m P_hat Y) →
        MeasureTheory.levyProkhorovDist
          (P_hat : MeasureTheory.Measure Q₂)
          (trueParamDist : MeasureTheory.Measure Q₂) = 1 / 2 := by
  let i₀ : Fin m := ⟨0, hm⟩
  let mid : ℝ := (parabolicOutput 0 q₂A + parabolicOutput 0 q₂B) / 2
  have hae_marg : ∀ᵐ y ∂(trueMarginalLaw 0), y ≠ mid := by
    rw [ae_iff]; exact withDensity_absolutelyContinuous _ _ (by simp)
  have hae_joint : ∀ᵐ Y ∂(trueJointLaw m), Y i₀ ≠ mid := by
    have hmp := measurePreserving_eval (fun i : Fin m ↦ trueMarginalLaw i.1) i₀
    have hmap : Measure.map (Function.eval i₀) (trueJointLaw m) = trueMarginalLaw 0 := hmp.map_eq
    have hae' : ∀ᵐ y ∂(Measure.map (Function.eval i₀) (trueJointLaw m)), y ≠ mid := by
      rwa [hmap]
    exact (ae_map_iff hmp.measurable.aemeasurable (measurableSet_singleton mid).compl).mp hae'
  filter_upwards [hae_joint] with Y hY P_hat hmax
  have htail_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, stdNormalPdf (Y i) :=
    Finset.prod_pos fun i _ ↦ stdNormalPdf_pos (Y i)
  have hconcl : ∀ {q₀ : Q₂} {p₀ : ℝ},
      (subjectLikelihood 0 (diracProbMeasure q₀) (Y i₀) ≤ subjectLikelihood 0 P_hat (Y i₀) →
        weightA P_hat = p₀) → |p₀ - 1 / 2| = 1 / 2 →
      levyProkhorovDist (P_hat : Measure Q₂) (trueParamDist : Measure Q₂) = 1 / 2 :=
    fun {q₀ p₀} himp habs ↦ by
      have hle := hmax (diracProbMeasure q₀)
      rw [jointLikelihood_factor hm _ Y, jointLikelihood_factor hm P_hat Y] at hle
      rw [levyProkhorovDist_trueParamDist, himp (le_of_mul_le_mul_right hle htail_pos), habs]
  rcases lt_or_gt_of_ne hY with hlt | hgt
  · exact hconcl ((subjectLikelihood_zero_optimality P_hat (Y i₀)).2.2.1 hlt) (by norm_num)
  · exact hconcl ((subjectLikelihood_zero_optimality P_hat (Y i₀)).2.2.2 hgt) (by norm_num)

end Discrepancy2

/-! ### Discrepancy 3: Non-Compactness and Non-Attainment Over Rational-Weight $\mathcal{P}_M(Q)$ -/

section Discrepancy3

/-- Continuous output maps `y_i^N : ParamBox → ℝ` for `i = 0, 1, 2` (`m = 3`). -/
@[expose] def approxOutput3 (i : Fin 3) (q : ParamBox) : ℝ :=
  match i with
  | ⟨0, _⟩ => -Real.sqrt (2 * Real.log 3) * (q.1.2 - 1 / 2)
  | ⟨1, _⟩ => -Real.sqrt (2 * Real.log 2) * (3 / 2 - q.1.2)
  | ⟨2, _⟩ => -Real.sqrt (2 * Real.log (3 / 2)) * (3 / 2 - q.1.2)

/-- Observation vector `ŷ = (0, 0, 0)` for the 3-subject rational-weight counterexample. -/
@[expose] def approxObs3 : Fin 3 → ℝ := fun _ ↦ 0

/-- 3-subject approximate likelihood `L_{n, 3}^N(P; ŷ)` on `ParamBox`. -/
@[expose] def approxLikelihood3 (P : MeasureTheory.ProbabilityMeasure ParamBox) : ℝ :=
  ∏ i : Fin 3, ∫ q, stdNormalPdf (approxObs3 i - approxOutput3 i q)
    ∂(P : MeasureTheory.Measure ParamBox)

/-- Definitional unfolding of `approxLikelihood3`. -/
theorem approxLikelihood3_def (P : MeasureTheory.ProbabilityMeasure ParamBox) :
    approxLikelihood3 P =
      ∏ i : Fin 3, ∫ q, stdNormalPdf (approxObs3 i - approxOutput3 i q)
        ∂(P : MeasureTheory.Measure ParamBox) := rfl

/-- Cubic polynomial `(1 + 2p)(2 - p)(3 - p)` governing the 2-node likelihood profile. -/
@[expose] def cubicFactor (p : ℝ) : ℝ := (1 + 2 * p) * (2 - p) * (3 - p)

/-- Definitional unfolding of `cubicFactor`. -/
theorem cubicFactor_def (p : ℝ) : cubicFactor p = (1 + 2 * p) * (2 - p) * (3 - p) := rfl

/-- Unique global maximizer `p^* = (9 - √39) / 6 ∈ (0, 1)` of `cubicFactor` on `[0, 1]`. -/
@[expose] def pStar : ℝ := (9 - Real.sqrt 39) / 6

/-- Definitional unfolding of `pStar`. -/
theorem pStar_def : pStar = (9 - Real.sqrt 39) / 6 := rfl

private lemma stdNormalPdf_sqrt_two_log {a : ℝ} (ha : 1 ≤ a) :
    stdNormalPdf (Real.sqrt (2 * Real.log a)) = stdNormalPdf 0 / a := by
  simp only [stdNormalPdf_def, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one,
    sub_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
  rw [Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg ha)), neg_div,
    mul_div_cancel_left₀ _ two_ne_zero, Real.exp_neg,
    Real.exp_log (lt_of_lt_of_le zero_lt_one ha), div_eq_mul_inv]

/-- Exact formula `L_{n, 3}^N(P_p; ŷ) = (φ(0)^3 / 18) (1 + 2p)(2 - p)(3 - p)` for `p ∈ [0, 1]`. -/
theorem approxLikelihood3_twoNode (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    approxLikelihood3 (twoNodeProbMeasure paramNodeA paramNodeB p hp0 hp1) =
      (stdNormalPdf 0 ^ 3 / 18) * cubicFactor p := by
  rw [approxLikelihood3_def, Fin.prod_univ_three]
  simp only [integral_twoNodeProbMeasure, approxObs3, zero_sub]
  have h0B : -approxOutput3 0 paramNodeB = Real.sqrt (2 * Real.log 3) := by
    simp only [approxOutput3, paramNodeB]; norm_num
  have h1A : -approxOutput3 1 paramNodeA = Real.sqrt (2 * Real.log 2) := by
    simp only [approxOutput3, paramNodeA]; norm_num
  have h2A : -approxOutput3 2 paramNodeA = Real.sqrt (2 * Real.log (3 / 2)) := by
    simp only [approxOutput3, paramNodeA]; norm_num
  rw [h0B, h1A, h2A]
  simp only [approxOutput3, paramNodeA, paramNodeB, sub_self, mul_zero, neg_zero,
    stdNormalPdf_sqrt_two_log (by norm_num : (1 : ℝ) ≤ 3),
    stdNormalPdf_sqrt_two_log (by norm_num : (1 : ℝ) ≤ 2),
    stdNormalPdf_sqrt_two_log (by norm_num : (1 : ℝ) ≤ 3 / 2), cubicFactor_def]
  field_simp; ring

private lemma pStar_bounds : 1 / 3 < pStar ∧ pStar < 1 / 2 := by
  have hgt : (6 : ℝ) < Real.sqrt 39 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.sqrt 39 < 7 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [pStar_def]; exact ⟨by linarith, by linarith⟩

/-- `pStar` lies strictly inside `(1/3, 1/2) ⊆ (0, 1)`. -/
theorem pStar_mem_Ioo : pStar ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [pStar_bounds.1], by linarith [pStar_bounds.2]⟩

/-- `pStar = (9 - √39) / 6` is irrational. -/
theorem irrational_pStar : ∀ r : ℚ, (r : ℝ) ≠ pStar := by
  have h39 : Irrational (Real.sqrt 39) := irrational_sqrt_ofNat_iff.mpr fun ⟨k, hk⟩ ↦ by
    have hk_le : k ≤ 6 := by nlinarith
    interval_cases k <;> omega
  intro r hr; exact h39 ⟨9 - 6 * r, by push_cast; rw [pStar_def] at hr; linarith⟩

/-- Strict global optimality of `pStar` on `[0, 1]`. -/
theorem approxLikelihood3_lt_pStar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ pStar) :
    approxLikelihood3 (twoNodeProbMeasure paramNodeA paramNodeB p hp0 hp1) <
      approxLikelihood3
        (twoNodeProbMeasure paramNodeA paramNodeB pStar
          pStar_mem_Ioo.1.le pStar_mem_Ioo.2.le) := by
  rw [approxLikelihood3_twoNode, approxLikelihood3_twoNode]
  refine mul_lt_mul_of_pos_left ?_ (by have := stdNormalPdf_pos 0; positivity)
  have hquad : 6 * pStar ^ 2 - 18 * pStar + 7 = 0 := by
    rw [pStar_def]
    linear_combination (1 / 6 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 39)
  have hfactor : cubicFactor pStar - cubicFactor p = (p - pStar) ^ 2 * (9 - 2 * p - 4 * pStar) := by
    rw [cubicFactor_def, cubicFactor_def]; linear_combination (pStar - p) * hquad
  linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp))
    (by linarith [pStar_bounds.2] : 0 < 9 - 2 * p - 4 * pStar)]

/-- Non-attainment over rational-weight 2-node mixtures `P_r = r δ_{q₁} + (1 - r) δ_{q₂}`:
every rational weight `r ∈ [0, 1]` is strictly outperformed by another rational weight
`r' ∈ [0, 1]`. -/
theorem counterexample_rational_PM_no_maximizer (r : ℚ) (hr0 : 0 ≤ (r : ℝ)) (hr1 : (r : ℝ) ≤ 1) :
    ∃ r' : ℚ, ∃ (hr'0 : 0 ≤ (r' : ℝ)) (hr'1 : (r' : ℝ) ≤ 1),
      approxLikelihood3 (twoNodeProbMeasure paramNodeA paramNodeB r hr0 hr1) <
        approxLikelihood3 (twoNodeProbMeasure paramNodeA paramNodeB r' hr'0 hr'1) := by
  let g : ℝ → ℝ := fun p ↦ (stdNormalPdf 0 ^ 3 / 18) * cubicFactor p
  have hg_cont : Continuous g := by unfold g cubicFactor; fun_prop
  have hlt_g : g (r : ℝ) < g pStar := by
    simpa only [g, approxLikelihood3_twoNode] using
      approxLikelihood3_lt_pStar hr0 hr1 (irrational_pStar r)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hg_cont.tendsto pStar)
    (g pStar - g (r : ℝ)) (sub_pos.mpr hlt_g)
  obtain ⟨r', har', hr'p⟩ := exists_rat_btwn
    (max_lt pStar_mem_Ioo.1 (by linarith : pStar - δ / 2 < pStar))
  refine ⟨r', (le_max_left 0 (pStar - δ / 2)).trans har'.le,
    hr'p.le.trans pStar_mem_Ioo.2.le, ?_⟩
  rw [approxLikelihood3_twoNode, approxLikelihood3_twoNode]
  have hdist : dist (g (r' : ℝ)) (g pStar) < g pStar - g (r : ℝ) :=
    hδ_ball (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'p)]
                linarith [le_max_right 0 (pStar - δ / 2)])
  rw [Real.dist_eq] at hdist; change g (r : ℝ) < g (r' : ℝ); linarith [(abs_lt.mp hdist).1]

/-- Open positive simplex `{(p₁, p₂) | p₁ > 0, p₂ > 0, p₁ + p₂ = 1}`. -/
@[expose] def openSimplex₂ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 = 1}

/-- Closed simplex `{(p₁, p₂) | p₁ ≥ 0, p₂ ≥ 0, p₁ + p₂ = 1}`. -/
@[expose] def closedSimplex₂ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1}

/-- 1-subject Gaussian mixture objective `p₁ φ(0) + p₂ φ(-1)` for `y₁(q₁) = 0, y₁(q₂) = 1`,
`ŷ₁ = 0`. -/
@[expose] def simplexObj₂ (p : ℝ × ℝ) : ℝ :=
  p.1 * stdNormalPdf (0 - 0) + p.2 * stdNormalPdf (0 - 1)

/-- Boundary maximizer counterexample for the open simplex: `(1, 0)` is the unique global
maximizer of `simplexObj₂` on `closedSimplex₂`, so no strictly positive point in `openSimplex₂`
attains a maximum. -/
theorem counterexample_open_simplex_boundary_maximizer :
    (1, 0) ∈ closedSimplex₂ ∧
      (∀ p ∈ closedSimplex₂, simplexObj₂ p ≤ simplexObj₂ (1, 0)) ∧
      (∀ p ∈ closedSimplex₂, simplexObj₂ p = simplexObj₂ (1, 0) → p = (1, 0)) ∧
      (∀ p ∈ openSimplex₂, ∃ p' ∈ openSimplex₂, simplexObj₂ p < simplexObj₂ p') := by
  have hpdf_lt : stdNormalPdf (0 - 1) < stdNormalPdf (0 - 0) :=
    stdNormalPdf_lt_of_sq_lt (by norm_num)
  have hdiff : ∀ p : ℝ × ℝ, p.1 + p.2 = 1 →
      simplexObj₂ (1, 0) - simplexObj₂ p = p.2 * (stdNormalPdf (0 - 0) - stdNormalPdf (0 - 1)) :=
    fun p hp ↦ by
      have hp1 : p.1 = 1 - p.2 := by linarith
      simp only [simplexObj₂, hp1]; ring
  refine ⟨⟨zero_le_one, le_rfl, add_zero 1⟩,
    fun p hp ↦ by linarith [hdiff p hp.2.2, mul_nonneg hp.2.1 (sub_nonneg.mpr hpdf_lt.le)],
    fun p hp heq ↦ ?_, fun p hp ↦ ?_⟩
  · have hp2 : p.2 = 0 := (mul_eq_zero.mp (by linarith [hdiff p hp.2.2])).resolve_right
      (sub_ne_zero.mpr hpdf_lt.ne')
    ext; · linarith [hp.2.2]
    · exact hp2
  · refine ⟨(1 - p.2 / 2, p.2 / 2), ⟨by linarith [hp.1, hp.2.2], by linarith [hp.2.1], by ring⟩, ?_⟩
    have h1 := hdiff (1 - p.2 / 2, p.2 / 2) (by ring); dsimp only at h1
    have hsub : simplexObj₂ (1 - p.2 / 2, p.2 / 2) - simplexObj₂ p =
        (p.2 / 2) * (stdNormalPdf (0 - 0) - stdNormalPdf (0 - 1)) := by
      linear_combination hdiff p hp.2.2 - h1
    linarith [mul_pos (by linarith [hp.2.1] : 0 < p.2 / 2) (sub_pos.mpr hpdf_lt)]

end Discrepancy3

/-! ### Discrepancy 4: Reversed Inequalities in the Convergence Proof -/

section Discrepancy4

/-- A global maximizer `P_hat ∈ S` satisfies `L P_hat ≥ L P` (not `≤`, unless `L` is constant). -/
theorem maximizer_satisfies_ge_not_le {α : Type*} {S : Set α} {L : α → ℝ} {P_hat : α}
    (hP_hat : P_hat ∈ S) (hmax : ∀ P ∈ S, L P ≤ L P_hat) :
    (∀ P ∈ S, L P_hat ≥ L P) ∧
      ((∀ P ∈ S, L P_hat ≤ L P) ↔ ∀ P₁ ∈ S, ∀ P₂ ∈ S, L P₁ = L P₂) :=
  ⟨hmax, ⟨fun hrev P₁ hP₁ P₂ hP₂ ↦
    (le_antisymm (hmax P₁ hP₁) (hrev P₁ hP₁)).trans (le_antisymm (hmax P₂ hP₂) (hrev P₂ hP₂)).symm,
    fun hconst P hP ↦ (hconst P_hat hP_hat P hP).le⟩⟩

/-- Continuous output map `y_1^N(q) = q₂ - 1/2` on `ParamBox`. -/
@[expose] def witnessOutput1 (q : ParamBox) : ℝ := q.1.2 - 1 / 2

/-- 1-subject Gaussian likelihood `L(P) = ∫_{ParamBox} φ(0 - y_1^N(q)) dP(q)`. -/
@[expose] def witnessLikelihood1 (P : MeasureTheory.ProbabilityMeasure ParamBox) : ℝ :=
  ∫ q, stdNormalPdf (0 - witnessOutput1 q) ∂(P : MeasureTheory.Measure ParamBox)

/-- Definitional unfolding of `witnessLikelihood1`. -/
theorem witnessLikelihood1_def (P : MeasureTheory.ProbabilityMeasure ParamBox) :
    witnessLikelihood1 P =
      ∫ q, stdNormalPdf (0 - witnessOutput1 q) ∂(P : MeasureTheory.Measure ParamBox) := rfl

/-- Explicit `m = 1, M = 2` witness on `ParamBox`: `P_hat = δ_{q₁}` maximizes `witnessLikelihood1`
while `witnessLikelihood1 (δ_{q₂}) < witnessLikelihood1 (δ_{q₁})`. -/
theorem counterexample_theorem3_reversed_inequality :
    let P_hat : MeasureTheory.ProbabilityMeasure ParamBox := diracProbMeasure paramNodeA
    let P₂ : MeasureTheory.ProbabilityMeasure ParamBox := diracProbMeasure paramNodeB
    (∀ P : MeasureTheory.ProbabilityMeasure ParamBox,
      witnessLikelihood1 P ≤ witnessLikelihood1 P_hat) ∧
      witnessLikelihood1 P₂ < witnessLikelihood1 P_hat ∧
      ¬ (witnessLikelihood1 P_hat ≤ witnessLikelihood1 P₂) := by
  have hP_hat_val : witnessLikelihood1 (diracProbMeasure paramNodeA) = stdNormalPdf 0 := by
    rw [witnessLikelihood1_def, coe_diracProbMeasure, integral_dirac]
    simp [witnessOutput1, paramNodeA]
  have hP₂_val : witnessLikelihood1 (diracProbMeasure paramNodeB) = stdNormalPdf (-1) := by
    rw [witnessLikelihood1_def, coe_diracProbMeasure, integral_dirac,
      show 0 - witnessOutput1 paramNodeB = -1 by simp [witnessOutput1, paramNodeB]; norm_num]
  have hcont : Continuous (fun q : ParamBox ↦ stdNormalPdf (0 - witnessOutput1 q)) :=
    continuous_stdNormalPdf.comp
      (continuous_const.sub ((continuous_snd.comp continuous_subtype_val).sub continuous_const))
  have hlt : stdNormalPdf (-1) < stdNormalPdf 0 := stdNormalPdf_lt_of_sq_lt (by norm_num)
  refine ⟨fun P ↦ ?_, hP₂_val ▸ hP_hat_val ▸ hlt, hP₂_val ▸ hP_hat_val ▸ not_le.mpr hlt⟩
  rw [witnessLikelihood1_def, hP_hat_val]
  exact (integral_mono (Integrable.of_bound hcont.aestronglyMeasurable (stdNormalPdf 0)
    (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalPdf_pos _).le]; exact stdNormalPdf_le_zero _))
    (integrable_const (stdNormalPdf 0)) (fun q ↦ stdNormalPdf_le_zero _)).trans_eq
    (by simp [probReal_univ])

/-- Repaired asymptotic maximizer inequality: if `P_hat_seq k` maximizes `L_seq k` on `S_seq k`,
`L_seq k (P_hat_seq k) → L P_hat`, and `R_seq k ∈ S_seq k` satisfies `L_seq k (R_seq k) → L P`,
then `L P ≤ L P_hat` (i.e. `L P_hat ≥ L P`). -/
theorem asymptotic_maximizer_ge_of_tendsto {α : Type*} {L_seq : ℕ → α → ℝ} {L : α → ℝ}
    {S_seq : ℕ → Set α} {P_hat_seq : ℕ → α} {P_hat P : α} {R_seq : ℕ → α}
    (hmax : ∀ k, ∀ R ∈ S_seq k, L_seq k R ≤ L_seq k (P_hat_seq k))
    (hR_mem : ∀ k, R_seq k ∈ S_seq k)
    (hlim_hat : Filter.Tendsto (fun k ↦ L_seq k (P_hat_seq k)) Filter.atTop (nhds (L P_hat)))
    (hlim_R : Filter.Tendsto (fun k ↦ L_seq k (R_seq k)) Filter.atTop (nhds (L P))) :
    L P ≤ L P_hat :=
  le_of_tendsto_of_tendsto' hlim_R hlim_hat fun k ↦ hmax k (R_seq k) (hR_mem k)

end Discrepancy4

end Papers.arxiv_2304_12327
