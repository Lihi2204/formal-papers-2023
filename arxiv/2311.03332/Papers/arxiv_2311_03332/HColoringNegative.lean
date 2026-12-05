module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Alkis Kalavasis, Anthimos
   Vardis Kandiros, "Learning Hard-Constrained Models with One Sample", arXiv:2311.03332 (v1),
   https://arxiv.org/abs/2311.03332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_03332.Defs
public import Papers.arxiv_2311_03332.HColoringDefs

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Negative Results for Single-Sample Learning of $H$-Colorings (`arXiv:2311.03332v1`)

This module formalizes the exponential-family KL-variance identity (Lemma 18) and all negative
identifiability results for single-sample parameter estimation in $H$-coloring models (Theorem 2,
Theorem 20, Theorem 21, and the Rainbow-insufficiency theorem) from Andreas Galanis, Alkis
Kalavasis, and Anthimos Vardis Kandiros, *"Learning Hard-Constrained Models with One Sample"*
(`arXiv:2311.03332v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2311.03332».klDiv_expFamilyMeasure_ne_top`,
  `Papers.«arxiv-2311.03332».toReal_klDiv_expFamilyMeasure`: exponential-family finite KL
  divergence and second-order mean-value variance identity (`lemma:exp family kl`).
- `Papers.«arxiv-2311.03332».starConstraintDigraph`,
  `Papers.«arxiv-2311.03332».singleStarGraph`,
  `Papers.«arxiv-2311.03332».dobrushinInfluence_singleStarGraph_leaf_center_eq_one`,
  `Papers.«arxiv-2311.03332».not_satisfiesDobrushinHCol_singleStarGraph`: errata formalization
  on $K_{1, m}$ showing the leaf-to-center Dobrushin entry equals $1$.
- `Papers.«arxiv-2311.03332».twinStarGraph`, `Papers.«arxiv-2311.03332».dobrushin_insufficient`:
  repaired $K_{2, n}$ counterexample proving `thm:dobrushin insufficient`.
- `Papers.«arxiv-2311.03332».evenCycleGraph`,
  `Papers.«arxiv-2311.03332».dobrushin_shlosman_insufficient`: even-cycle $C_{2(n+2)}$
  counterexample proving `thm:ds insufficient`.
- `Papers.«arxiv-2311.03332».disjointCliquesGraph`,
  `Papers.«arxiv-2311.03332».proper_coloring_rainbow_insufficient`: disjoint $q$-cliques
  counterexample proving `t:q_coloring_2`.
- `Papers.«arxiv-2311.03332».hcoloring_negative_results`: combined Theorem 2 statement with
  Footnote 3 normalization $\beta_{1, q} = \beta_{2, q} = 0$ and $\|\bm\beta_1 - \bm\beta_2\|_\infty
  = 1$.

## Source correspondence

- `output.tex` (`arXiv:2311.03332v1`):
  - Lemma 18 (`lemma:exp family kl`, lines 1443–1465): `toReal_klDiv_expFamilyMeasure`.
  - Theorem 20 (`thm:dobrushin insufficient`, lines 1508–1562): `dobrushin_insufficient`,
    `not_satisfiesDobrushinHCol_singleStarGraph`.
  - Theorem 21 (`thm:ds insufficient`, lines 1565–1585): `dobrushin_shlosman_insufficient`.
  - `t:q_coloring_2` (lines 1602–1628): `proper_coloring_rainbow_insufficient`.
  - Theorem 2 (`theorem:negative results`, lines 516–536): `hcoloring_negative_results`.
-/

public section

open Finset Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_03332

/-! ### 1. Exponential Family KL-Variance Identity (`lemma:exp family kl`) -/

section ExpFamilyKL

variable {Ω : Type*} {q : ℕ}

private lemma expFamilyMeasure_real_singleton [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) (σ : Ω) :
    (expFamilyMeasure hS H β).real {σ} =
      @ite ℝ (σ ∈ S) (Classical.propDecidable _)
        (Real.exp (∑ s : Fin q, β s * H σ s) / expFamilyZ S H β) 0 := by
  classical
  rw [expFamilyMeasure_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ σ (MeasurableSet.of_discrete)]
  split_ifs with hσ
  · rw [expFamilyPMF_apply_of_mem hS H β hσ, ENNReal.toReal_ofReal
      (div_nonneg (Real.exp_pos _).le (expFamilyZ_pos hS H β).le)]
  · rw [expFamilyPMF_apply_of_notMem hS H β hσ, ENNReal.toReal_zero]

private lemma expFamily_integral_eq [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) (f : Ω → ℝ) :
    (∫ σ : Ω, f σ ∂expFamilyMeasure hS H β) =
      (∑ σ ∈ S, f σ * Real.exp (∑ s : Fin q, β s * H σ s)) / expFamilyZ S H β := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Finset.sum_div]
  have hterm : ∀ σ : Ω, (expFamilyMeasure hS H β).real {σ} • f σ =
      if σ ∈ S then f σ * Real.exp (∑ s : Fin q, β s * H σ s) / expFamilyZ S H β else 0 :=
    fun σ ↦ by rw [expFamilyMeasure_real_singleton, smul_eq_mul]; split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma expFamilyMeasure_absolutelyContinuous [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ) (β γ : Fin q → ℝ) :
    expFamilyMeasure hS H β ≪ expFamilyMeasure hS H γ := by
  refine Measure.AbsolutelyContinuous.mk fun E _ hEγ ↦ ?_
  rw [expFamilyMeasure_def] at hEγ ⊢
  rw [PMF.toMeasure_apply_eq_zero_iff (p := expFamilyPMF hS H γ) MeasurableSet.of_discrete,
    Set.disjoint_left] at hEγ
  rw [PMF.toMeasure_apply_eq_zero_iff (p := expFamilyPMF hS H β) MeasurableSet.of_discrete,
    Set.disjoint_left]
  intro σ hσ_supp hσE
  have hmem : σ ∈ S := by
    by_contra hnot
    exact hσ_supp (expFamilyPMF_apply_of_notMem hS H β hnot)
  refine hEγ (fun h0 ↦ ?_) hσE
  rw [expFamilyPMF_apply_of_mem hS H γ hmem] at h0
  exact (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (expFamilyZ_pos hS H γ))).ne' h0

theorem klDiv_expFamilyMeasure_ne_top [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β γ : Fin q → ℝ) :
    InformationTheory.klDiv (expFamilyMeasure hS H β) (expFamilyMeasure hS H γ) ≠ ⊤ :=
  InformationTheory.klDiv_ne_top
    (expFamilyMeasure_absolutelyContinuous hS H β γ) Integrable.of_finite

private lemma toReal_klDiv_expFamilyMeasure_eq_sub_expectation [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β γ : Fin q → ℝ) :
    (InformationTheory.klDiv (expFamilyMeasure hS H β) (expFamilyMeasure hS H γ)).toReal =
      Real.log (expFamilyZ S H γ) - Real.log (expFamilyZ S H β) -
        ∫ σ : Ω, (∑ s : Fin q, (γ s - β s) * H σ s) ∂expFamilyMeasure hS H β := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let μ := expFamilyMeasure hS H β
  let ν := expFamilyMeasure hS H γ
  have hmeas_univ : μ Set.univ = ν Set.univ := by simp
  rw [InformationTheory.toReal_klDiv_of_measure_eq
      (expFamilyMeasure_absolutelyContinuous hS H β γ) hmeas_univ,
    MeasureTheory.integral_fintype Integrable.of_finite,
    MeasureTheory.integral_fintype Integrable.of_finite]
  have hZβ := expFamilyZ_pos hS H β
  have hZγ := expFamilyZ_pos hS H γ
  have hpt : ∀ σ : Ω, μ.real {σ} • llr μ ν σ =
      (Real.log (expFamilyZ S H γ) - Real.log (expFamilyZ S H β)) * μ.real {σ} -
        μ.real {σ} • ∑ s : Fin q, (γ s - β s) * H σ s := fun σ ↦ by
    by_cases hσ : σ ∈ S
    · have hνσ : ν {σ} ≠ 0 := by
        dsimp only [ν]
        rw [expFamilyMeasure_def, PMF.toMeasure_apply_singleton _ σ MeasurableSet.of_discrete,
          expFamilyPMF_apply_of_mem hS H γ hσ]
        exact (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZγ)).ne'
      have hμr : μ.real {σ} = Real.exp (∑ s : Fin q, β s * H σ s) / expFamilyZ S H β := by
        simp [μ, expFamilyMeasure_real_singleton, hσ]
      have hνr : ν.real {σ} = Real.exp (∑ s : Fin q, γ s * H σ s) / expFamilyZ S H γ := by
        simp [ν, expFamilyMeasure_real_singleton, hσ]
      have hrn : (μ.rnDeriv ν σ).toReal = μ.real {σ} / ν.real {σ} := by
        rw [Measure.rnDeriv_eq_measure_singleton_div hνσ (measure_ne_top ν {σ}),
          ENNReal.toReal_div, measureReal_def, measureReal_def]
      have hratio : μ.real {σ} / ν.real {σ} =
          Real.exp (∑ s : Fin q, (β s - γ s) * H σ s) * (expFamilyZ S H γ / expFamilyZ S H β) := by
        rw [hμr, hνr, show (∑ s : Fin q, (β s - γ s) * H σ s) =
          (∑ s : Fin q, β s * H σ s) - (∑ s : Fin q, γ s * H σ s) by
            simp_rw [sub_mul, Finset.sum_sub_distrib], Real.exp_sub]
        field_simp [hZβ.ne', hZγ.ne']
      have hllr : llr μ ν σ = -(∑ s : Fin q, (γ s - β s) * H σ s) +
          Real.log (expFamilyZ S H γ) - Real.log (expFamilyZ S H β) := by
        rw [llr_def]; dsimp only
        rw [hrn, hratio, Real.log_mul (Real.exp_pos _).ne' (div_pos hZγ hZβ).ne',
          Real.log_exp, Real.log_div hZγ.ne' hZβ.ne', show (∑ s : Fin q, (β s - γ s) * H σ s) =
            -∑ s : Fin q, (γ s - β s) * H σ s by
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ by ring]
        ring
      rw [hllr, smul_eq_mul, smul_eq_mul]; ring
    · have hμ0 : μ.real {σ} = 0 := by simp [μ, expFamilyMeasure_real_singleton, hσ]
      simp [hμ0]
  rw [Finset.sum_congr rfl (fun σ _ ↦ hpt σ), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_one : ∑ σ : Ω, μ.real {σ} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, MeasureTheory.probReal_univ]
  rw [hsum_one, mul_one]

private lemma hasDerivAt_expFamilyWeight (H : Ω → Fin q → ℝ)
    (β γ : Fin q → ℝ) (t : ℝ) (σ : Ω) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (∑ s : Fin q, (β s + u * (γ s - β s)) * H σ s))
      ((∑ s : Fin q, (γ s - β s) * H σ s) *
        Real.exp (∑ s : Fin q, (β s + t * (γ s - β s)) * H σ s)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ ∑ s : Fin q, (β s + u * (γ s - β s)) * H σ s)
      (∑ s : Fin q, (γ s - β s) * H σ s) t :=
    HasDerivAt.fun_sum fun s _ ↦ by
      simpa using (((hasDerivAt_id t).mul_const (γ s - β s)).const_add (β s)).mul_const (H σ s)
  simpa [mul_comm] using hlin.exp

private lemma hasDerivAt_expFamilyLogZ [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β γ : Fin q → ℝ) (t : ℝ) :
    let d : Ω → ℝ := fun σ ↦ ∑ s : Fin q, (γ s - β s) * H σ s
    let θ : ℝ → Fin q → ℝ := fun u s ↦ β s + u * (γ s - β s)
    HasDerivAt (fun u ↦ Real.log (expFamilyZ S H (θ u)))
      (∫ σ : Ω, d σ ∂expFamilyMeasure hS H (θ t)) t := by
  intro d θ
  have hsum : HasDerivAt (fun u ↦ ∑ σ ∈ S, Real.exp (∑ s : Fin q, θ u s * H σ s))
      (∑ σ ∈ S, d σ * Real.exp (∑ s : Fin q, θ t s * H σ s)) t :=
    HasDerivAt.fun_sum fun σ _ ↦ hasDerivAt_expFamilyWeight H β γ t σ
  have hZeq : (fun u ↦ expFamilyZ S H (θ u)) =ᶠ[𝓝 t]
      fun u ↦ ∑ σ ∈ S, Real.exp (∑ s : Fin q, θ u s * H σ s) :=
    Filter.Eventually.of_forall fun u ↦ expFamilyZ_def S H (θ u)
  have hZ := hsum.congr_of_eventuallyEq hZeq
  simpa [expFamily_integral_eq, d, θ] using hZ.log (expFamilyZ_pos hS H (θ t)).ne'

private lemma hasDerivAt_expFamilyExpectation [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β γ : Fin q → ℝ) (t : ℝ) :
    let d : Ω → ℝ := fun σ ↦ ∑ s : Fin q, (γ s - β s) * H σ s
    let θ : ℝ → Fin q → ℝ := fun u s ↦ β s + u * (γ s - β s)
    HasDerivAt (fun u ↦ ∫ σ : Ω, d σ ∂expFamilyMeasure hS H (θ u))
      (ProbabilityTheory.variance d (expFamilyMeasure hS H (θ t))) t := by
  intro d θ
  let w : Ω → ℝ → ℝ := fun σ u ↦ Real.exp (∑ s : Fin q, θ u s * H σ s)
  let Z : ℝ → ℝ := fun u ↦ expFamilyZ S H (θ u)
  let N : ℝ → ℝ := fun u ↦ ∑ σ ∈ S, d σ * w σ u
  have hw := fun σ ↦ hasDerivAt_expFamilyWeight H β γ t σ
  have hZ : HasDerivAt Z (N t) t := by
    have hsum : HasDerivAt (fun u ↦ ∑ σ ∈ S, w σ u) (N t) t :=
      HasDerivAt.fun_sum fun σ _ ↦ hw σ
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ expFamilyZ_def S H (θ u))
  have hN : HasDerivAt N (∑ σ ∈ S, d σ ^ 2 * w σ t) t :=
    HasDerivAt.fun_sum fun σ _ ↦ by simpa [sq, mul_assoc] using (hw σ).const_mul (d σ)
  have hZ_pos : 0 < Z t := expFamilyZ_pos hS H (θ t)
  have hdiv := (hN.div hZ hZ_pos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ expFamily_integral_eq hS H (θ u) d)
  have hvar : ((∑ σ ∈ S, d σ ^ 2 * w σ t) * Z t - N t * N t) / Z t ^ 2 =
      ProbabilityTheory.variance d (expFamilyMeasure hS H (θ t)) := by
    rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
    change _ = (∫ σ : Ω, d σ ^ 2 ∂expFamilyMeasure hS H (θ t)) -
      (∫ σ : Ω, d σ ∂expFamilyMeasure hS H (θ t)) ^ 2
    rw [expFamily_integral_eq, expFamily_integral_eq]
    change _ = (∑ σ ∈ S, d σ ^ 2 * w σ t) / Z t - (N t / Z t) ^ 2
    field_simp [hZ_pos.ne']
  exact hvar ▸ hdiv

/-- **Exponential Family KL-Variance Identity (`lemma:exp family kl`, `output.tex:1443-1465`)**:
For any finite exponential family on `S : Finset Ω` and parameters `β, γ : Fin q → ℝ`, there exists
`ξ ∈ Set.Ioo (0 : ℝ) 1` such that
`klDiv(P_β ‖ P_γ) = (1 / 2) * Var_{P_{β + ξ(γ - β)}}(⟨γ - β, H(σ)⟩)`. -/
theorem toReal_klDiv_expFamilyMeasure [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β γ : Fin q → ℝ) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1,
      (InformationTheory.klDiv (expFamilyMeasure hS H β) (expFamilyMeasure hS H γ)).toReal =
        (1 / 2 : ℝ) *
          ProbabilityTheory.variance (fun σ : Ω ↦ ∑ s : Fin q, (γ s - β s) * H σ s)
            (expFamilyMeasure hS H (fun s ↦ β s + ξ * (γ s - β s))) := by
  let d : Ω → ℝ := fun σ ↦ ∑ s : Fin q, (γ s - β s) * H σ s
  let θ : ℝ → Fin q → ℝ := fun u s ↦ β s + u * (γ s - β s)
  let g : ℝ → ℝ := fun u ↦ Real.log (expFamilyZ S H (θ u))
  let g' : ℝ → ℝ := fun u ↦ ∫ σ : Ω, d σ ∂expFamilyMeasure hS H (θ u)
  let g'' : ℝ → ℝ := fun u ↦ ProbabilityTheory.variance d (expFamilyMeasure hS H (θ u))
  let φ : ℝ → ℝ := fun u ↦ g 1 - g u - (1 - u) * g' u
  let ψ : ℝ → ℝ := fun u ↦ (1 - u) ^ 2
  have h1u : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := fun u ↦ by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hφ : ∀ u : ℝ, HasDerivAt φ (-(1 - u) * g'' u) u := fun u ↦
    (((hasDerivAt_expFamilyLogZ hS H β γ u).const_sub (g 1)).sub
      ((h1u u).mul (hasDerivAt_expFamilyExpectation hS H β γ u))).congr_deriv (by ring)
  have hψ : ∀ u : ℝ, HasDerivAt ψ (-2 * (1 - u)) u := fun u ↦
    ((h1u u).pow 2).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (f := φ) (f' := fun u ↦ -(1 - u) * g'' u) (g := ψ) (g' := fun u ↦ -2 * (1 - u))
    (by norm_num : (0 : ℝ) < 1) (fun u _ ↦ (hφ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hφ u) (fun u _ ↦ (hψ u).continuousAt.continuousWithinAt) (fun u _ ↦ hψ u)
  have h1mξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.2.ne'
  simp only [φ, ψ, sub_self, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow, one_mul] at hratio
  have hrem : g 1 - g 0 - g' 0 = (1 / 2 : ℝ) * g'' ξ := by
    have hcancel : (-(1 - ξ) * g'' ξ) = (-(1 - ξ)) * (2 * (g 1 - g 0 - g' 0)) := by
      calc (-(1 - ξ) * g'' ξ) = (0 - 1) * (-(1 - ξ) * g'' ξ) * (-1) := by ring
        _ = (0 - (g 1 - g 0 - g' 0)) * (-2 * (1 - ξ)) * (-1) := by rw [hratio]
        _ = (-(1 - ξ)) * (2 * (g 1 - g 0 - g' 0)) := by ring
    linarith [mul_left_cancel₀ (neg_ne_zero.mpr h1mξ) hcancel]
  have hkl : (InformationTheory.klDiv (expFamilyMeasure hS H β) (expFamilyMeasure hS H γ)).toReal =
      g 1 - g 0 - g' 0 := by
    rw [toReal_klDiv_expFamilyMeasure_eq_sub_expectation hS H β γ]
    dsimp only [g, g', d]
    rw [show θ 0 = β by ext s; simp [θ], show θ 1 = γ by ext s; simp [θ]]
  exact ⟨ξ, hξ, hkl.trans hrem⟩

end ExpFamilyKL

/-! ### 2. Star Constraint Digraph, Single-Center Errata, and Dobrushin Insufficiency -/

section DobrushinNegative

/-- Complete bipartite star constraint digraph $K_{1, q-1}$ on `Fin q`: color `0` is adjacent to all
nonzero colors `1, ..., q - 1`, and nonzero colors are only adjacent to `0`. -/
def starConstraintDigraph (q : ℕ) : Digraph (Fin q) where
  Adj r s := (r.1 = 0 ∧ 0 < s.1) ∨ (0 < r.1 ∧ s.1 = 0)

@[simp]
theorem starConstraintDigraph_adj (q : ℕ) (r s : Fin q) :
    (starConstraintDigraph q).Adj r s ↔ (r.1 = 0 ∧ 0 < s.1) ∨ (0 < r.1 ∧ s.1 = 0) := Iff.rfl

theorem isSymmetric_starConstraintDigraph (q : ℕ) : (starConstraintDigraph q).IsSymmetric :=
  fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩

/-- Single-center star graph $K_{1, m}$ on `Fin (m + 1)` with center `0` and leaves `1, ..., m`. -/
def singleStarGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u.1 = 0 ∧ 0 < v.1) ∨ (0 < u.1 ∧ v.1 = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

@[simp]
theorem singleStarGraph_adj (m : ℕ) (u v : Fin (m + 1)) :
    (singleStarGraph m).Adj u v ↔ (u.1 = 0 ∧ 0 < v.1) ∨ (0 < u.1 ∧ v.1 = 0) := Iff.rfl

instance instDecidableRelSingleStarGraph (m : ℕ) : DecidableRel (singleStarGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 = 0 ∧ 0 < v.1) ∨ (0 < u.1 ∧ v.1 = 0)))

private def starAltColoring {V : Type*} (isLeft : V → Bool) {q : ℕ} (hq : 2 ≤ q) :
    V → Fin q :=
  fun v ↦ if isLeft v then ⟨0, by omega⟩ else ⟨1, by omega⟩

private lemma isHColoring_starConstraint_of_bipartite {V : Type*} (G : SimpleGraph V)
    (isLeft : V → Bool) {q : ℕ} (hq : 2 ≤ q)
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → isLeft u ≠ isLeft v) :
    IsHColoring G (starConstraintDigraph q) (starAltColoring isLeft hq) := by
  rw [isHColoring_iff]
  intro u v huv
  have hne := hbip huv
  dsimp [starAltColoring]
  cases hu : isLeft u <;> cases hv : isLeft v <;> simp_all

lemma singleStarGraph_colorable (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ σ, IsHColoring (singleStarGraph m) (starConstraintDigraph q) σ :=
  ⟨starAltColoring (fun v : Fin (m + 1) ↦ decide (v.1 = 0)) hq,
    isHColoring_starConstraint_of_bipartite _ _ hq fun u v huv ↦ by
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv, show 0 < v.1 → v.1 ≠ 0 by omega,
        show 0 < u.1 → u.1 ≠ 0 by omega]⟩

private lemma isProbabilityMeasure_hcolNhdCondMarginal {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    {v : V} {τ : V → Fin q} (hcon : IsNhdConsistent G H v τ) :
    IsProbabilityMeasure (hcolNhdCondMarginal G H hΩ β v τ) := by
  rw [hcolNhdCondMarginal_def]
  rcases isNhdConsistent_iff.mp hcon with ⟨σ, hσ, heq⟩
  have hpos : 0 < hcolMeasure G H hΩ β {σ} := by
    rw [hcolMeasure_def, PMF.toMeasure_apply_singleton _ σ MeasurableSet.of_discrete,
      hcolPMF_apply_of_isHColoring hΩ β hσ]
    exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (hcolZ_pos hΩ β))
  have hne : hcolMeasure G H hΩ β {η : V → Fin q | ∀ u : V, G.Adj v u → η u = τ u} ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.mpr heq)))
  have := ProbabilityTheory.cond_isProbabilityMeasure hne
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr this

private lemma hcolNhdCondMarginal_eq_dirac_of_forced {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    {v : V} {τ : V → Fin q} (hcon : IsNhdConsistent G H v τ) (c : Fin q)
    (hforce : ∀ σ : V → Fin q, IsHColoring G H σ →
      (∀ u : V, G.Adj v u → σ u = τ u) → σ v = c) :
    hcolNhdCondMarginal G H hΩ β v τ = Measure.dirac c := by
  have := isProbabilityMeasure_hcolNhdCondMarginal hΩ β hcon
  refine Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun s hs ↦ ?_)
  by_cases hcs : c ∈ s
  · rw [show (Measure.dirac c) s = 1 by simp [hcs]]; exact prob_le_one
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hcs, hcolNhdCondMarginal_def,
      Measure.map_apply Measurable.of_discrete hs,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
    have hnull : hcolMeasure G H hΩ β
        ({σ : V → Fin q | ∀ u : V, G.Adj v u → σ u = τ u} ∩ (fun σ ↦ σ v) ⁻¹' s) = 0 := by
      rw [hcolMeasure_def,
        PMF.toMeasure_apply_eq_zero_iff (p := hcolPMF G H hΩ β) MeasurableSet.of_discrete,
        Set.disjoint_left]
      intro σ hσ_supp ⟨hσE, hσs⟩
      have hσ_col : IsHColoring G H σ := by
        by_contra hnot
        exact hσ_supp (hcolPMF_apply_of_not_isHColoring hΩ β hnot)
      exact hcs (hforce σ hσ_col hσE ▸ hσs)
    change _ * hcolMeasure G H hΩ β _ ≤ 0
    rw [hnull, mul_zero]

private lemma dobrushinInfluence_eq_zero_of_forced {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    (v w : V)
    (hconst : ∀ p ∈ dobrushinPairFinset G H v w,
      hcolNhdCondMarginal G H hΩ β v p.1 = hcolNhdCondMarginal G H hΩ β v p.2) :
    dobrushinInfluence G H hΩ β v w = 0 := by
  rw [dobrushinInfluence_def]
  refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
  · rw [hconst p hp, probTvDist_self]
  · obtain ⟨p₀, hp₀⟩ := dobrushinPairFinset_nonempty (G := G) (H := H) hΩ v w
    exact Finset.le_sup'_of_le _ hp₀ (probTvDist_nonneg _ _)

/-- **Errata lemma (`output.tex:1528-1561`)**: On the single-center star $K_{1, m}$ ($m \ge 1$) with
$H = K_{1, q-1}$ ($q \ge 3$), the leaf-to-center Dobrushin entry $R_{u_1, v}$ equals $1$ (not
$1 - 1/q$), because changing the center color from $0$ to $1$ shifts the leaf's conditional
marginal between disjoint supports $\{1, \dots, q-1\}$ and $\{0\}$. -/
theorem dobrushinInfluence_singleStarGraph_leaf_center_eq_one {m q : ℕ} (hm : 1 ≤ m) (hq : 3 ≤ q)
    (hΩ : ∃ σ, IsHColoring (singleStarGraph m) (starConstraintDigraph q) σ) (β : Fin q → ℝ) :
    dobrushinInfluence (singleStarGraph m) (starConstraintDigraph q) hΩ β
      ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := by
  let G := singleStarGraph m
  let H := starConstraintDigraph q
  let v₀ : Fin (m + 1) := ⟨0, by omega⟩
  let u₁ : Fin (m + 1) := ⟨1, by omega⟩
  let τ₀ := starAltColoring (fun w : Fin (m + 1) ↦ decide (w.1 = 0)) (by omega : 2 ≤ q)
  let τ₁ : Fin (m + 1) → Fin q := fun _ ↦ ⟨1, by omega⟩
  let σ₁ := starAltColoring (fun w : Fin (m + 1) ↦ decide (w.1 ≠ 0)) (by omega : 2 ≤ q)
  have hτ₀_col : IsHColoring G H τ₀ :=
    isHColoring_starConstraint_of_bipartite G _ (by omega) fun a b hab ↦ by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, show ∀ k : ℕ, 0 < k → k ≠ 0 by omega]
  have hσ₁_col : IsHColoring G H σ₁ :=
    isHColoring_starConstraint_of_bipartite G _ (by omega) fun a b hab ↦ by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, show ∀ k : ℕ, 0 < k → k ≠ 0 by omega]
  have hτ₀_con : IsNhdConsistent G H u₁ τ₀ := isNhdConsistent_iff.mpr ⟨τ₀, hτ₀_col, fun _ _ ↦ rfl⟩
  have hτ₁_con : IsNhdConsistent G H u₁ τ₁ :=
    isNhdConsistent_iff.mpr ⟨σ₁, hσ₁_col, fun u hu ↦ by
      rcases hu with ⟨hu₁, _⟩ | ⟨_, hu0⟩
      · exact absurd hu₁ (by simp [u₁])
      · have hu_eq : u = 0 := Fin.ext hu0
        simp [σ₁, starAltColoring, τ₁, hu_eq]⟩
  have hpair : (τ₀, τ₁) ∈ dobrushinPairFinset G H u₁ v₀ :=
    mem_dobrushinPairFinset.mpr ⟨fun z hz ↦ by
      have hzv : z.1 ≠ 0 := fun h ↦ hz (Fin.ext h)
      dsimp only [τ₀, starAltColoring, τ₁]
      rw [ite_eq_right_iff.mpr (by simp [hzv])], hτ₀_con, hτ₁_con⟩
  have hle : dobrushinInfluence G H hΩ β u₁ v₀ ≤ 1 := by
    rw [dobrushinInfluence_def]
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rcases mem_dobrushinPairFinset.mp hp with ⟨_, hp1, hp2⟩
    have := isProbabilityMeasure_hcolNhdCondMarginal hΩ β hp1
    have := isProbabilityMeasure_hcolNhdCondMarginal hΩ β hp2
    exact probTvDist_le_one _ _
  have hge : 1 ≤ probTvDist (hcolNhdCondMarginal G H hΩ β u₁ τ₀)
      (hcolNhdCondMarginal G H hΩ β u₁ τ₁) := by
    have := isProbabilityMeasure_hcolNhdCondMarginal hΩ β hτ₀_con
    have hμ1 : hcolNhdCondMarginal G H hΩ β u₁ τ₁ = Measure.dirac ⟨0, by omega⟩ :=
      hcolNhdCondMarginal_eq_dirac_of_forced hΩ β hτ₁_con ⟨0, by omega⟩ fun σ hσ heq ↦ by
        have hadj : G.Adj u₁ v₀ := Or.inr ⟨by simp [u₁], by simp [v₀]⟩
        have hH := isHColoring_iff.mp hσ hadj
        rw [heq v₀ hadj, starConstraintDigraph_adj] at hH
        rcases hH with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact Fin.ext h0
        · simp [τ₁] at h1
    have h0_zero : (hcolNhdCondMarginal G H hΩ β u₁ τ₀).real {⟨0, by omega⟩} = 0 := by
      rw [measureReal_eq_zero_iff, hcolNhdCondMarginal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
      have hnull : hcolMeasure G H hΩ β
          ({σ : Fin (m + 1) → Fin q | ∀ u, G.Adj u₁ u → σ u = τ₀ u} ∩
            (fun σ ↦ σ u₁) ⁻¹' {⟨0, by omega⟩}) = 0 := by
        rw [hcolMeasure_def,
          PMF.toMeasure_apply_eq_zero_iff (p := hcolPMF G H hΩ β) MeasurableSet.of_discrete,
          Set.disjoint_left]
        intro σ hσ_supp ⟨hσE, hσ0⟩
        have hσ_col : IsHColoring G H σ := by
          by_contra hnot
          exact hσ_supp (hcolPMF_apply_of_not_isHColoring hΩ β hnot)
        have hadj : G.Adj u₁ v₀ := Or.inr ⟨by simp [u₁], by simp [v₀]⟩
        have hH := isHColoring_iff.mp hσ_col hadj
        have hσu : σ u₁ = ⟨0, by omega⟩ := hσ0
        rw [hσu, hσE v₀ hadj, starConstraintDigraph_adj] at hH
        rcases hH with ⟨_, h0⟩ | ⟨h0, _⟩ <;> simp [τ₀, starAltColoring, v₀] at h0
      simp [hnull]
    rw [hμ1, probTvDist_comm, probTvDist_dirac_left, h0_zero, sub_zero]
  refine le_antisymm hle (hge.trans ?_)
  rw [dobrushinInfluence_def]
  exact Finset.le_sup' (fun p ↦ probTvDist (hcolNhdCondMarginal G H hΩ β u₁ p.1)
    (hcolNhdCondMarginal G H hΩ β u₁ p.2)) hpair

/-- **Errata lemma (`output.tex:1528-1561`)**: On `K_{1, m}` with `H = K_{1, q-1}`,
Dobrushin's condition fails (`R_{u_1, v_0} = 1`). -/
theorem not_satisfiesDobrushinHCol_singleStarGraph {m q : ℕ} (hm : 1 ≤ m) (hq : 3 ≤ q)
    (hΩ : ∃ σ, IsHColoring (singleStarGraph m) (starConstraintDigraph q) σ) (β : Fin q → ℝ) :
    ¬ SatisfiesDobrushinHCol (singleStarGraph m) (starConstraintDigraph q) hΩ β := by
  intro hdob
  let u₁ : Fin (m + 1) := ⟨1, by omega⟩
  let v₀ : Fin (m + 1) := ⟨0, by omega⟩
  have hlt := satisfiesDobrushinHCol_iff.mp hdob u₁
  have hmem : v₀ ∈ (singleStarGraph m).neighborFinset u₁ := by
    rw [SimpleGraph.mem_neighborFinset, singleStarGraph_adj]
    exact Or.inr ⟨by simp [u₁], by simp [v₀]⟩
  have hle : dobrushinInfluence (singleStarGraph m) (starConstraintDigraph q) hΩ β u₁ v₀ ≤
      ∑ w ∈ (singleStarGraph m).neighborFinset u₁,
        dobrushinInfluence (singleStarGraph m) (starConstraintDigraph q) hΩ β u₁ w :=
    Finset.single_le_sum (fun w _ ↦ by
      rw [dobrushinInfluence_def]
      obtain ⟨p₀, hp₀⟩ := dobrushinPairFinset_nonempty
        (G := singleStarGraph m) (H := starConstraintDigraph q) hΩ u₁ w
      exact Finset.le_sup'_of_le _ hp₀ (probTvDist_nonneg _ _)) hmem
  rw [dobrushinInfluence_singleStarGraph_leaf_center_eq_one hm hq hΩ β] at hle
  linarith

/-- Twin-center complete bipartite graph $K_{2, n}$ on `Fin (n + 2)` with centers `{0, 1}` and
leaves `{2, ..., n + 1}`. -/
def twinStarGraph (n : ℕ) : SimpleGraph (Fin (n + 2)) where
  Adj u v := (u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

@[simp]
theorem twinStarGraph_adj (n : ℕ) (u v : Fin (n + 2)) :
    (twinStarGraph n).Adj u v ↔ (u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2) := Iff.rfl

instance instDecidableRelTwinStarGraph (n : ℕ) : DecidableRel (twinStarGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2)))

lemma twinStarGraph_colorable (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ σ, IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ :=
  ⟨starAltColoring (fun v : Fin (n + 2) ↦ decide (v.1 < 2)) hq,
    isHColoring_starConstraint_of_bipartite _ _ hq fun u v huv ↦ by
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp <;> omega⟩

private lemma twinStarGraph_isHColoring_dichotomy {n q : ℕ} {σ : Fin (n + 2) → Fin q}
    (hn : 1 ≤ n) (hσ : IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ) :
    ((∀ u : Fin (n + 2), u.1 < 2 → (σ u).1 = 0) ∧
      (∀ u : Fin (n + 2), 2 ≤ u.1 → 0 < (σ u).1)) ∨
    ((∀ u : Fin (n + 2), u.1 < 2 → 0 < (σ u).1) ∧
      (∀ u : Fin (n + 2), 2 ≤ u.1 → (σ u).1 = 0)) := by
  let v₀ : Fin (n + 2) := ⟨0, by omega⟩
  let u₀ : Fin (n + 2) := ⟨2, by omega⟩
  have hadj0 : (twinStarGraph n).Adj v₀ u₀ := Or.inl ⟨by simp [v₀], by simp [u₀]⟩
  have hH0 := isHColoring_iff.mp hσ hadj0
  rw [starConstraintDigraph_adj] at hH0
  rcases hH0 with ⟨_, hu0⟩ | ⟨_, hu0⟩
  · refine Or.inl ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have := isHColoring_iff.mp hσ (Or.inl ⟨ha, by simp [u₀]⟩ : (twinStarGraph n).Adj a u₀)
      rw [starConstraintDigraph_adj] at this; rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    · have := isHColoring_iff.mp hσ (Or.inl ⟨by simp [v₀], hb⟩ : (twinStarGraph n).Adj v₀ b)
      rw [starConstraintDigraph_adj] at this; rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · refine Or.inr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have := isHColoring_iff.mp hσ (Or.inl ⟨ha, by simp [u₀]⟩ : (twinStarGraph n).Adj a u₀)
      rw [starConstraintDigraph_adj] at this; rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    · have := isHColoring_iff.mp hσ (Or.inl ⟨by simp [v₀], hb⟩ : (twinStarGraph n).Adj v₀ b)
      rw [starConstraintDigraph_adj] at this; rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> omega

private lemma twinStarGraph_isHColoring_iff {n q : ℕ} (hn : 1 ≤ n) (σ : Fin (n + 2) → Fin q) :
    IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ ↔
      ((∀ u : Fin (n + 2), u.1 < 2 → (σ u).1 = 0) ∧
        (∀ u : Fin (n + 2), 2 ≤ u.1 → 0 < (σ u).1)) ∨
      ((∀ u : Fin (n + 2), u.1 < 2 → 0 < (σ u).1) ∧
        (∀ u : Fin (n + 2), 2 ≤ u.1 → (σ u).1 = 0)) := by
  refine ⟨twinStarGraph_isHColoring_dichotomy hn, fun h ↦ ?_⟩
  rw [isHColoring_iff]
  intro u v huv
  rcases h with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨hL u hu, hR v hv⟩
  · exact Or.inr ⟨hR u hu, hL v hv⟩
  · exact Or.inr ⟨hL u hu, hR v hv⟩
  · exact Or.inl ⟨hR u hu, hL v hv⟩

private lemma hcolNhdCondMarginal_eq_of_eq_on_nhd_coloring {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    {v : V} {τ₁ τ₂ : V → Fin q}
    (hequiv : ∀ σ : V → Fin q, IsHColoring G H σ →
      ((∀ u : V, G.Adj v u → σ u = τ₁ u) ↔ (∀ u : V, G.Adj v u → σ u = τ₂ u))) :
    hcolNhdCondMarginal G H hΩ β v τ₁ = hcolNhdCondMarginal G H hΩ β v τ₂ := by
  rw [hcolNhdCondMarginal_def, hcolNhdCondMarginal_def]
  let μ := hcolMeasure G H hΩ β
  let E₁ : Set (V → Fin q) := {σ : V → Fin q | ∀ u : V, G.Adj v u → σ u = τ₁ u}
  let E₂ : Set (V → Fin q) := {σ : V → Fin q | ∀ u : V, G.Adj v u → σ u = τ₂ u}
  have hnull : ∀ A B : Set (V → Fin q),
      (∀ σ : V → Fin q, IsHColoring G H σ → σ ∈ A → σ ∈ B) → μ (A \ B) = 0 := fun A B hAB ↦ by
    rw [show μ = hcolMeasure G H hΩ β from rfl, hcolMeasure_def,
      PMF.toMeasure_apply_eq_zero_iff (p := hcolPMF G H hΩ β) MeasurableSet.of_discrete,
      Set.disjoint_left]
    intro σ hσ_supp ⟨hA, hB⟩
    have hσ : IsHColoring G H σ := by
      by_contra hnot; exact hσ_supp (hcolPMF_apply_of_not_isHColoring hΩ β hnot)
    exact hB (hAB σ hσ hA)
  have hmeas_eq_of_sub : ∀ A B : Set (V → Fin q),
      (∀ σ : V → Fin q, IsHColoring G H σ → (σ ∈ A ↔ σ ∈ B)) → μ A = μ B := fun A B hiff ↦ by
    have hA_eq := measure_eq_measure_of_null_sdiff (μ := μ) (s := A ∩ B) (t := A)
      Set.inter_subset_left (by
        rw [show A \ (A ∩ B) = A \ B by ext x; simp]
        exact hnull A B fun σ hσ hA ↦ (hiff σ hσ).mp hA)
    have hB_eq := measure_eq_measure_of_null_sdiff (μ := μ) (s := A ∩ B) (t := B)
      Set.inter_subset_right (by
        rw [show B \ (A ∩ B) = B \ A by ext x; simp]
        exact hnull B A fun σ hσ hB ↦ (hiff σ hσ).mpr hB)
    exact hA_eq.symm.trans hB_eq
  have hcond : μ[|E₁] = μ[|E₂] := by
    ext s hs
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      hmeas_eq_of_sub E₁ E₂ hequiv,
      hmeas_eq_of_sub (E₁ ∩ s) (E₂ ∩ s) fun σ hσ ↦ by
        simp only [Set.mem_inter_iff]; exact and_congr_left fun _ ↦ hequiv σ hσ]
  rw [hcond]

private lemma starConstraint_forced_of_nbr {V : Type*} {q : ℕ} (G : SimpleGraph V)
    {v z : V} (hvz : G.Adj v z) (τ : V → Fin q)
    (hτ : IsHColoring G (starConstraintDigraph q) τ)
    {σ : V → Fin q} (hσ : IsHColoring G (starConstraintDigraph q) σ) (hsz : σ z = τ z) :
    ((σ v).1 = 0 ↔ (τ v).1 = 0) := by
  have h1 := isHColoring_iff.mp hσ hvz
  have h2 := isHColoring_iff.mp hτ hvz
  rw [hsz, starConstraintDigraph_adj] at h1
  rw [starConstraintDigraph_adj] at h2
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    constructor <;> intro h <;> omega

private lemma dobrushinInfluence_star_eq_zero_of_two_nbrs {V : Type*} [Fintype V] {q : ℕ}
    (hq : 2 ≤ q) (G : SimpleGraph V)
    (hΩ : ∃ σ, IsHColoring G (starConstraintDigraph q) σ) (β : Fin q → ℝ) (v w : V)
    (htwo : ∃ z : V, G.Adj v z ∧ z ≠ w) :
    dobrushinInfluence G (starConstraintDigraph q) hΩ β v w = 0 := by
  refine dobrushinInfluence_eq_zero_of_forced hΩ β v w fun p hp ↦ ?_
  rcases mem_dobrushinPairFinset.mp hp with ⟨heq_ne, hp1, hp2⟩
  rcases isNhdConsistent_iff.mp hp1 with ⟨σ₁, hσ₁, hσ₁_nhd⟩
  rcases isNhdConsistent_iff.mp hp2 with ⟨σ₂, hσ₂, hσ₂_nhd⟩
  rcases htwo with ⟨z, hvz, hzw⟩
  have hσz : σ₁ z = σ₂ z := (hσ₁_nhd z hvz).trans ((heq_ne z hzw).trans (hσ₂_nhd z hvz).symm)
  have h01 : (σ₁ v).1 = 0 ↔ (σ₂ v).1 = 0 := starConstraint_forced_of_nbr G hvz σ₂ hσ₂ hσ₁ hσz
  by_cases hσ₁0 : (σ₁ v).1 = 0
  · have hσ₂0 : (σ₂ v).1 = 0 := h01.mp hσ₁0
    exact (hcolNhdCondMarginal_eq_dirac_of_forced hΩ β hp1 ⟨0, by omega⟩ fun η hη hη_nhd ↦
      Fin.ext ((starConstraint_forced_of_nbr G hvz σ₁ hσ₁ hη
        ((hη_nhd z hvz).trans (hσ₁_nhd z hvz).symm)).mpr hσ₁0)).trans
      (hcolNhdCondMarginal_eq_dirac_of_forced hΩ β hp2 ⟨0, by omega⟩ fun η hη hη_nhd ↦
        Fin.ext ((starConstraint_forced_of_nbr G hvz σ₂ hσ₂ hη
          ((hη_nhd z hvz).trans (hσ₂_nhd z hvz).symm)).mpr hσ₂0)).symm
  · have hσ₂0 : (σ₂ v).1 ≠ 0 := fun h ↦ hσ₁0 (h01.mpr h)
    have hnbr_zero : ∀ u, G.Adj v u →
        σ₁ u = ⟨0, by omega⟩ ∧ σ₂ u = ⟨0, by omega⟩ := fun u hvu ↦ by
      have h1 := isHColoring_iff.mp hσ₁ hvu
      have h2 := isHColoring_iff.mp hσ₂ hvu
      rw [starConstraintDigraph_adj] at h1 h2
      refine ⟨?_, ?_⟩
      · rcases h1 with ⟨_, _⟩ | ⟨_, h0⟩ <;> [exact absurd ‹_› hσ₁0; exact Fin.ext h0]
      · rcases h2 with ⟨_, _⟩ | ⟨_, h0⟩ <;> [exact absurd ‹_› hσ₂0; exact Fin.ext h0]
    refine hcolNhdCondMarginal_eq_of_eq_on_nhd_coloring hΩ β fun η _ ↦ ?_
    refine ⟨fun h u hvu ↦ ?_, fun h u hvu ↦ ?_⟩
    · have h1 := h u hvu
      rwa [← hσ₁_nhd u hvu, (hnbr_zero u hvu).1, ← (hnbr_zero u hvu).2, hσ₂_nhd u hvu] at h1
    · have h2 := h u hvu
      rwa [← hσ₂_nhd u hvu, (hnbr_zero u hvu).2, ← (hnbr_zero u hvu).1, hσ₁_nhd u hvu] at h2

theorem dobrushinInfluence_twinStarGraph_eq_zero {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hΩ : ∃ σ, IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ) (β : Fin q → ℝ)
    (v w : Fin (n + 2)) :
    dobrushinInfluence (twinStarGraph n) (starConstraintDigraph q) hΩ β v w = 0 := by
  refine dobrushinInfluence_star_eq_zero_of_two_nbrs hq (twinStarGraph n) hΩ β v w ?_
  by_cases hv : v.1 < 2
  · by_cases hw2 : w.1 = 2
    · exact ⟨⟨3, by omega⟩, Or.inl ⟨hv, by simp⟩, Fin.ne_of_val_ne (by simp; omega)⟩
    · exact ⟨⟨2, by omega⟩, Or.inl ⟨hv, by simp⟩, Fin.ne_of_val_ne (by simp; omega)⟩
  · by_cases hw0 : w.1 = 0
    · exact ⟨⟨1, by omega⟩, Or.inr ⟨by omega, by simp⟩, Fin.ne_of_val_ne (by simp; omega)⟩
    · exact ⟨⟨0, by omega⟩, Or.inr ⟨by omega, by simp⟩, Fin.ne_of_val_ne (by simp; omega)⟩

theorem satisfiesDobrushinHCol_twinStarGraph {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hΩ : ∃ σ, IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ) (β : Fin q → ℝ) :
    SatisfiesDobrushinHCol (twinStarGraph n) (starConstraintDigraph q) hΩ β := by
  rw [satisfiesDobrushinHCol_iff]
  intro v; simp [dobrushinInfluence_twinStarGraph_eq_zero hn hq hΩ β v]

theorem satisfiesDobrushinShlosmanHCol_twinStarGraph {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hΩ : ∃ σ, IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ) (β : Fin q → ℝ) :
    SatisfiesDobrushinShlosmanHCol (twinStarGraph n) (starConstraintDigraph q) hΩ β := by
  rw [satisfiesDobrushinShlosmanHCol_iff]
  intro v; simp [dobrushinInfluence_twinStarGraph_eq_zero hn hq hΩ β _ v]

private lemma norm_sub_indicator0_eq_one {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) (hab : |a - b| = 1) :
    ‖(fun i : Fin q ↦ if i.1 = 0 then a else 0) -
      (fun i : Fin q ↦ if i.1 = 0 then b else 0)‖ = 1 := by
  let f : Fin q → ℝ := (fun i ↦ if i.1 = 0 then a else 0) - fun i ↦ if i.1 = 0 then b else 0
  have h1 : ∀ i : Fin q, ‖f i‖ ≤ 1 := fun i ↦ by
    by_cases hi : i.1 = 0 <;> simp [f, hi, Real.norm_eq_abs, hab]
  have h2 : ‖f ⟨0, by omega⟩‖ = 1 := by simp [f, Real.norm_eq_abs, hab]
  refine le_antisymm ?_ (h2 ▸ norm_le_pi_norm f ⟨0, by omega⟩)
  rw [Pi.norm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ (by exact_mod_cast h1 i : ‖f i‖₊ ≤ (1 : ℝ≥0))

private lemma measureReal_not_isHColoring_eq_zero {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (H : Digraph (Fin q)) (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) :
    (hcolMeasure G H hΩ β).real {σ : V → Fin q | ¬ IsHColoring G H σ} = 0 := by
  classical
  let s : Finset (V → Fin q) := Finset.univ.filter fun σ ↦ ¬ IsHColoring G H σ
  rw [show ({σ : V → Fin q | ¬ IsHColoring G H σ} : Set _) = (s : Set _) by ext σ; simp [s],
    ← sum_measureReal_singleton (μ := hcolMeasure G H hΩ β) s]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  rw [measureReal_def, hcolMeasure_def,
    PMF.toMeasure_apply_singleton _ σ MeasurableSet.of_discrete,
    hcolPMF_apply_of_not_isHColoring hΩ β (Finset.mem_filter.mp hσ).2, ENNReal.toReal_zero]

private lemma card_twinStarGraph_typeA (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    ((hcolFinset (twinStarGraph n) (starConstraintDigraph q)).filter
      (fun σ : Fin (n + 2) → Fin q ↦ (σ ⟨0, by omega⟩).1 = 0)).card = (q - 1) ^ n := by
  classical
  have hcard : Fintype.card (Fin n → Fin (q - 1)) = (q - 1) ^ n := by simp
  rw [← hcard]
  refine Finset.card_bij
    (fun (σ : Fin (n + 2) → Fin q) _ (i : Fin n) ↦ ⟨(σ ⟨i.1 + 2, by omega⟩).1 - 1, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun σ₁ h₁ σ₂ h₂ heq ↦ ?_) (fun f _ ↦ ?_)
  · simp only [Finset.mem_filter, mem_hcolFinset] at h₁ h₂
    ext v
    rcases twinStarGraph_isHColoring_dichotomy hn h₁.1 with ⟨hL1, hR1⟩ | ⟨hL1, _⟩
    · rcases twinStarGraph_isHColoring_dichotomy hn h₂.1 with ⟨hL2, hR2⟩ | ⟨hL2, _⟩
      · by_cases hv : v.1 < 2
        · rw [hL1 v hv, hL2 v hv]
        · have hv2 : 2 ≤ v.1 := by omega
          have hi := congrArg Fin.val (congr_fun heq ⟨v.1 - 2, by omega⟩)
          have hidx : (⟨(v.1 - 2) + 2, by omega⟩ : Fin (n + 2)) = v := Fin.ext (by simp; omega)
          dsimp only at hi; rw [hidx] at hi
          have := hR1 v hv2; have := hR2 v hv2; omega
      · exfalso; have := hL2 ⟨0, by omega⟩ (by simp); omega
    · exfalso; have := hL1 ⟨0, by omega⟩ (by simp); omega
  · let σ : Fin (n + 2) → Fin q := fun v ↦
      if v.1 < 2 then ⟨0, by omega⟩
      else ⟨(f ⟨(v.1 - 2) % n, Nat.mod_lt _ (by omega)⟩).1 + 1, by omega⟩
    have hσ_col : IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ := by
      rw [twinStarGraph_isHColoring_iff hn]
      refine Or.inl ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · dsimp only [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      · dsimp only [σ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; simp
    refine ⟨σ, Finset.mem_filter.mpr ⟨mem_hcolFinset.mpr hσ_col, ?_⟩, ?_⟩
    · dsimp only [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp : (0 : ℕ) < 2) h]
    · ext i
      have hi_ge : ¬ i.1 + 2 < 2 := by omega
      dsimp only [σ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ge]
      simp [Nat.mod_eq_of_lt i.2]

private lemma card_twinStarGraph_typeB (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    ((hcolFinset (twinStarGraph n) (starConstraintDigraph q)).filter
      (fun σ : Fin (n + 2) → Fin q ↦ 0 < (σ ⟨0, by omega⟩).1)).card = (q - 1) ^ 2 := by
  classical
  have hcard : Fintype.card (Fin 2 → Fin (q - 1)) = (q - 1) ^ 2 := by simp
  rw [← hcard]
  refine Finset.card_bij
    (fun (σ : Fin (n + 2) → Fin q) _ (i : Fin 2) ↦ ⟨(σ ⟨i.1, by omega⟩).1 - 1, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun σ₁ h₁ σ₂ h₂ heq ↦ ?_) (fun f _ ↦ ?_)
  · simp only [Finset.mem_filter, mem_hcolFinset] at h₁ h₂
    ext v
    rcases twinStarGraph_isHColoring_dichotomy hn h₁.1 with ⟨hL1, _⟩ | ⟨hL1, hR1⟩
    · exfalso; have := hL1 ⟨0, by omega⟩ (by simp); omega
    · rcases twinStarGraph_isHColoring_dichotomy hn h₂.1 with ⟨hL2, _⟩ | ⟨hL2, hR2⟩
      · exfalso; have := hL2 ⟨0, by omega⟩ (by simp); omega
      · by_cases hv : v.1 < 2
        · have hi := congrArg Fin.val (congr_fun heq ⟨v.1, hv⟩)
          have hidx : (⟨v.1, by omega⟩ : Fin (n + 2)) = v := Fin.ext rfl
          dsimp only at hi; rw [hidx] at hi
          have := hL1 v hv; have := hL2 v hv; omega
        · have hv2 : 2 ≤ v.1 := by omega
          rw [hR1 v hv2, hR2 v hv2]
  · let σ : Fin (n + 2) → Fin q := fun v ↦
      if v.1 < 2 then ⟨(f ⟨v.1 % 2, Nat.mod_lt _ (by omega)⟩).1 + 1, by omega⟩ else ⟨0, by omega⟩
    have hσ_col : IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ := by
      rw [twinStarGraph_isHColoring_iff hn]
      refine Or.inr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · dsimp only [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]; simp
      · dsimp only [σ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    refine ⟨σ, Finset.mem_filter.mpr ⟨mem_hcolFinset.mpr hσ_col, ?_⟩, ?_⟩
    · dsimp only [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp : (0 : ℕ) < 2) h]; simp
    · ext i
      dsimp only [σ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd i.2 h]
      simp [Nat.mod_eq_of_lt i.2]

private lemma twinStarGraph_colorCount0_and_weight {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {σ : Fin (n + 2) → Fin q} (hσ : IsHColoring (twinStarGraph n) (starConstraintDigraph q) σ)
    (b : ℝ) :
    ((σ ⟨0, by omega⟩).1 = 0 →
      colorCount σ ⟨0, by omega⟩ = 2 ∧
        (∑ i : Fin q, (if i.1 = 0 then b else 0) * (colorCount σ i : ℝ)) = 2 * b) ∧
    (0 < (σ ⟨0, by omega⟩).1 →
      colorCount σ ⟨0, by omega⟩ = n ∧
        (∑ i : Fin q, (if i.1 = 0 then b else 0) * (colorCount σ i : ℝ)) = n * b) := by
  have hsum : ∀ c : ℕ, colorCount σ ⟨0, by omega⟩ = c →
      (∑ i : Fin q, (if i.1 = 0 then b else 0) * (colorCount σ i : ℝ)) = (c : ℝ) * b :=
    fun c hc ↦ by
      have hsingle : (∑ i : Fin q, (if i.1 = 0 then b else 0) * (colorCount σ i : ℝ)) =
          b * (colorCount σ ⟨0, by omega⟩ : ℝ) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle, hc, mul_comm]
  have h01 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  constructor
  · intro h0
    have hc : colorCount σ ⟨0, by omega⟩ = 2 := by
      rcases twinStarGraph_isHColoring_dichotomy hn hσ with ⟨hL, hR⟩ | ⟨hL, _⟩
      · rw [colorCount_def, show (Finset.univ.filter fun v : Fin (n + 2) ↦ σ v = ⟨0, by omega⟩) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          refine ⟨fun hv ↦ ?_, fun hv ↦ hL v (by rcases hv with h | h <;> omega)⟩
          by_contra hv2; have := hR v (by omega); omega, Finset.card_pair h01]
      · exfalso; have := hL ⟨0, by omega⟩ (by simp); omega
    exact ⟨hc, hsum 2 hc⟩
  · intro hpos
    have hc : colorCount σ ⟨0, by omega⟩ = n := by
      rcases twinStarGraph_isHColoring_dichotomy hn hσ with ⟨hL, _⟩ | ⟨hL, hR⟩
      · exfalso; have := hL ⟨0, by omega⟩ (by simp); omega
      · rw [colorCount_def, show (Finset.univ.filter fun v : Fin (n + 2) ↦ σ v = ⟨0, by omega⟩) =
            Finset.univ.filter fun v : Fin (n + 2) ↦ 2 ≤ v.1 by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          refine ⟨fun hv ↦ ?_, fun hv ↦ hR v hv⟩
          by_contra hv2; have := hL v (by omega); omega]
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (n + 2)))) (p := fun v ↦ 2 ≤ v.1)
        have h2 : (Finset.univ.filter fun v : Fin (n + 2) ↦ ¬ 2 ≤ v.1) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [h2, Finset.card_pair h01, Finset.card_univ, Fintype.card_fin] at hcompl; omega
    exact ⟨hc, hsum n hc⟩

private lemma bernoulli_variance_two_values {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω)
    (X : Ω → ℝ) (a b : ℝ) (hA : ∀ ω ∈ A, X ω = a) (hAc : ∀ ω ∉ A, X ω = b) :
    ProbabilityTheory.variance X μ = (μ.real A) * (1 - μ.real A) * (a - b) ^ 2 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete,
    MeasureTheory.integral_fintype Integrable.of_finite,
    MeasureTheory.integral_fintype Integrable.of_finite]
  have hμA : ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω ∈ A), μ.real {ω} = μ.real A := by
    rw [sum_measureReal_singleton]; congr 1; ext ω; simp
  have hμAc : ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω ∉ A), μ.real {ω} = 1 - μ.real A := by
    have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Ω))
      (p := fun ω ↦ ω ∈ A) (f := fun ω ↦ μ.real {ω})
    have huniv : ∑ ω : Ω, μ.real {ω} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, MeasureTheory.probReal_univ]
    linarith [htot, hμA, huniv]
  have hmom : ∀ (f : Ω → ℝ) (c d : ℝ), (∀ ω ∈ A, f ω = c) → (∀ ω ∉ A, f ω = d) →
      (∑ ω : Ω, μ.real {ω} • f ω) = μ.real A * c + (1 - μ.real A) * d := fun f c d hc hd ↦ by
    have hsplit : ∀ ω : Ω, μ.real {ω} • f ω =
        (if ω ∈ A then μ.real {ω} * c else 0) + (if ω ∉ A then μ.real {ω} * d else 0) :=
      fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω, hc, hd, smul_eq_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      ← Finset.sum_mul, ← Finset.sum_mul, hμA, hμAc]
  rw [hmom X a b hA hAc, hmom (X ^ 2) (a ^ 2) (b ^ 2)
    (fun ω hω ↦ by simp [hA ω hω]) (fun ω hω ↦ by simp [hAc ω hω])]
  ring

/-- **Dobrushin Does Not Suffice (`thm:dobrushin insufficient`, `output.tex:1508-1562`)** -/
theorem dobrushin_insufficient (n q : ℕ) (hn : 3 ≤ n) (hq : 3 ≤ q) :
    let G := twinStarGraph n
    let H := starConstraintDigraph q
    let hΩ : ∃ σ, IsHColoring G H σ := twinStarGraph_colorable n (by omega)
    let β₁ : Fin q → ℝ := fun i ↦ if i.1 = 0 then -2 else 0
    let β₂ : Fin q → ℝ := fun i ↦ if i.1 = 0 then -1 else 0
    ‖β₁ - β₂‖ = 1 ∧
      β₁ ⟨q - 1, by omega⟩ = 0 ∧ β₂ ⟨q - 1, by omega⟩ = 0 ∧
      (∀ β : Fin q → ℝ, SatisfiesDobrushinHCol G H hΩ β) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        let βt : Fin q → ℝ := fun i ↦ β₁ i + t * (β₂ i - β₁ i)
        0 < ProbabilityTheory.variance (fun σ : Fin (n + 2) → Fin q ↦
              (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ βt) ∧
          ProbabilityTheory.variance (fun σ : Fin (n + 2) → Fin q ↦
              (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ βt) ≤
            16 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ))) ∧
      (InformationTheory.klDiv (hcolMeasure G H hΩ β₁) (hcolMeasure G H hΩ β₂)).toReal ≤
        8 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) := by
  classical
  intro G H hΩ β₁ β₂
  have hq0 : (⟨q - 1, by omega⟩ : Fin q).1 ≠ 0 := by simp; omega
  have hnorm : ‖β₁ - β₂‖ = 1 :=
    norm_sub_indicator0_eq_one (by omega) (-2) (-1) (by norm_num)
  have hvar_seg : ∀ b ∈ Set.Icc (-2 : ℝ) (-1 : ℝ),
      let βb : Fin q → ℝ := fun i ↦ if i.1 = 0 then b else 0
      0 < ProbabilityTheory.variance (fun σ : Fin (n + 2) → Fin q ↦
            (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ βb) ∧
        ProbabilityTheory.variance (fun σ : Fin (n + 2) → Fin q ↦
            (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ βb) ≤
          16 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) := by
    intro b hb βb
    let μ := hcolMeasure G H hΩ βb
    let B : Set (Fin (n + 2) → Fin q) := {σ | IsHColoring G H σ ∧ 0 < (σ ⟨0, by omega⟩).1}
    let S_A := (hcolFinset G H).filter fun σ ↦ (σ ⟨0, by omega⟩).1 = 0
    let S_B := (hcolFinset G H).filter fun σ ↦ 0 < (σ ⟨0, by omega⟩).1
    have hdisj : Disjoint S_A S_B := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
      simp only [S_A, S_B, Finset.mem_filter] at h1 h2; omega
    have hunion : S_A ∪ S_B = hcolFinset G H := by
      ext σ; simp only [S_A, S_B, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
      by_cases h0 : (σ ⟨0, by omega⟩).1 = 0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, Nat.pos_of_ne_zero h0⟩
    have hZ_eq : hcolZ G H βb =
        ((q - 1 : ℕ) : ℝ) ^ n * Real.exp (2 * b) +
          ((q - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((n : ℝ) * b) := by
      rw [hcolZ_def, ← hunion, Finset.sum_union hdisj]
      have hA_sum : ∑ σ ∈ S_A, Real.exp (∑ i : Fin q, βb i * (colorCount σ i : ℝ)) =
          ((q - 1 : ℕ) : ℝ) ^ n * Real.exp (2 * b) := by
        have hconst : ∀ σ ∈ S_A,
            Real.exp (∑ i : Fin q, βb i * (colorCount σ i : ℝ)) = Real.exp (2 * b) :=
          fun σ hσ ↦ by
            simp only [S_A, Finset.mem_filter, mem_hcolFinset] at hσ
            rw [(twinStarGraph_colorCount0_and_weight (by omega) (by omega) hσ.1 b).1 hσ.2 |>.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast card_twinStarGraph_typeA n q (by omega) (by omega)
      have hB_sum : ∑ σ ∈ S_B, Real.exp (∑ i : Fin q, βb i * (colorCount σ i : ℝ)) =
          ((q - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((n : ℝ) * b) := by
        have hconst : ∀ σ ∈ S_B,
            Real.exp (∑ i : Fin q, βb i * (colorCount σ i : ℝ)) =
              Real.exp ((n : ℝ) * b) := fun σ hσ ↦ by
          simp only [S_B, Finset.mem_filter, mem_hcolFinset] at hσ
          rw [(twinStarGraph_colorCount0_and_weight (by omega) (by omega) hσ.1 b).2 hσ.2 |>.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast card_twinStarGraph_typeB n q (by omega) (by omega)
      rw [hA_sum, hB_sum]
    have hZ_pos : 0 < hcolZ G H βb := hcolZ_pos hΩ βb
    have hμB : μ.real B = ((q - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((n : ℝ) * b) / hcolZ G H βb := by
      have hB_fin : B = (S_B : Set (Fin (n + 2) → Fin q)) := by
        ext σ; simp only [B, S_B, Finset.mem_coe, Finset.mem_filter, mem_hcolFinset,
          Set.mem_ofPred_eq]
      have hterm : ∀ σ ∈ S_B, μ.real {σ} = Real.exp ((n : ℝ) * b) / hcolZ G H βb :=
        fun σ hσ ↦ by
          simp only [S_B, Finset.mem_filter, mem_hcolFinset] at hσ
          dsimp only [μ]
          rw [measureReal_def, hcolMeasure_def,
            PMF.toMeasure_apply_singleton _ σ MeasurableSet.of_discrete,
            hcolPMF_apply_of_isHColoring hΩ βb hσ.1,
            ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le),
            (twinStarGraph_colorCount0_and_weight (by omega) (by omega) hσ.1 b).2 hσ.2 |>.2]
      rw [hB_fin, ← sum_measureReal_singleton (μ := μ) S_B, Finset.sum_congr rfl hterm,
        Finset.sum_const, nsmul_eq_mul, card_twinStarGraph_typeB n q (by omega) (by omega)]
      push_cast; ring
    let X : (Fin (n + 2) → Fin q) → ℝ := fun σ ↦ (colorCount σ ⟨0, by omega⟩ : ℝ)
    let XB : (Fin (n + 2) → Fin q) → ℝ := fun σ ↦ if σ ∈ B then (n : ℝ) else 2
    have hvar_eq : ProbabilityTheory.variance X μ =
        μ.real B * (1 - μ.real B) * ((n : ℝ) - 2) ^ 2 := by
      have hae : X =ᵐ[μ] XB := by
        refine ae_iff.mpr ((measureReal_eq_zero_iff (μ := μ)).mp ?_)
        have hsub : {σ | ¬ X σ = XB σ} ⊆ {σ | ¬ IsHColoring G H σ} := fun σ hne hσ ↦ by
          apply hne
          by_cases h0 : (σ ⟨0, by omega⟩).1 = 0
          · have hnotB : σ ∉ B := fun h ↦ by simp only [B, Set.mem_ofPred_eq] at h; omega
            dsimp only [X, XB]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotB]
            exact_mod_cast (twinStarGraph_colorCount0_and_weight (by omega) (by omega)
              hσ b).1 h0 |>.1
          · have hpos : 0 < (σ ⟨0, by omega⟩).1 := Nat.pos_of_ne_zero h0
            have hinB : σ ∈ B := ⟨hσ, hpos⟩
            dsimp only [X, XB]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hinB h]
            exact_mod_cast (twinStarGraph_colorCount0_and_weight (by omega) (by omega)
              hσ b).2 hpos |>.1
        exact le_antisymm
          ((measureReal_mono hsub).trans (measureReal_not_isHColoring_eq_zero G H hΩ βb).le)
          measureReal_nonneg
      rw [ProbabilityTheory.variance_congr hae]
      exact bernoulli_variance_two_values μ B XB n 2
        (fun σ hσ ↦ by simp [XB, hσ]) (fun σ hσ ↦ by simp [XB, hσ])
    have hq2 : (2 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ q - 1)
    have hB_pos : 0 < μ.real B := by
      rw [hμB]; exact div_pos (mul_pos (pow_pos (by linarith) 2) (Real.exp_pos _)) hZ_pos
    have hA_pos : 0 < ((q - 1 : ℕ) : ℝ) ^ n * Real.exp (2 * b) / hcolZ G H βb :=
      div_pos (mul_pos (pow_pos (by linarith) n) (Real.exp_pos _)) hZ_pos
    have h1mB : 1 - μ.real B = ((q - 1 : ℕ) : ℝ) ^ n * Real.exp (2 * b) / hcolZ G H βb := by
      rw [hμB, one_sub_div hZ_pos.ne', hZ_eq]; ring
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · rw [hvar_eq]
      exact mul_pos (mul_pos hB_pos (sub_pos.mpr (by linarith))) (sq_pos_of_pos (by linarith))
    · have hB_ub : μ.real B ≤ 16 * Real.exp (-(n : ℝ)) := by
        have hden_ge : ((q - 1 : ℕ) : ℝ) ^ n * Real.exp (2 * b) ≤ hcolZ G H βb := by
          rw [hZ_eq]
          exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by linarith) 2) (Real.exp_pos _).le)
        have hdiv : μ.real B ≤ ((q - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((n : ℝ) * b) /
            (((q - 1 : ℕ) : ℝ) ^ n * Real.exp (2 * b)) := by
          rw [hμB]
          exact div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg (by linarith) 2) (Real.exp_pos _).le)
            (mul_pos (pow_pos (by linarith) n) (Real.exp_pos _)) hden_ge
        have h1 : μ.real B ≤ (((q - 1 : ℕ) : ℝ) ^ 2 / ((q - 1 : ℕ) : ℝ) ^ n) *
            (Real.exp ((n : ℝ) * b) / Real.exp (2 * b)) := by
          linarith [show ((q - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((n : ℝ) * b) /
              (((q - 1 : ℕ) : ℝ) ^ n * Real.exp (2 * b)) =
              (((q - 1 : ℕ) : ℝ) ^ 2 / ((q - 1 : ℕ) : ℝ) ^ n) *
                (Real.exp ((n : ℝ) * b) / Real.exp (2 * b)) by ring]
        have hpow_div : ((q - 1 : ℕ) : ℝ) ^ 2 / ((q - 1 : ℕ) : ℝ) ^ n ≤ 1 :=
          div_le_one_of_le₀ (pow_le_pow_right₀ (by linarith) (by omega))
            (pow_nonneg (by linarith) n)
        have he2 : Real.exp 2 < 8 := by
          have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [hsq]; nlinarith [Real.exp_pos 1]
        have hexp_ratio : Real.exp ((n : ℝ) * b) / Real.exp (2 * b) ≤
            16 * Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_sub]
          have hsub : (n : ℝ) * b - 2 * b ≤ 2 - (n : ℝ) := by nlinarith [hb.1, hb.2]
          have hle : Real.exp ((n : ℝ) * b - 2 * b) ≤ Real.exp 2 * Real.exp (-(n : ℝ)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          nlinarith [Real.exp_pos (-(n : ℝ))]
        have hmul := mul_le_mul hpow_div hexp_ratio
          (div_nonneg (Real.exp_pos ((n : ℝ) * b)).le (Real.exp_pos (2 * b)).le) (by linarith)
        linarith
      rw [hvar_eq]
      have hB1 : μ.real B * (1 - μ.real B) ≤ μ.real B :=
        mul_le_of_le_one_right hB_pos.le (by linarith)
      have hn_sq : ((n : ℝ) - 2) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul hB1 hn_sq (sq_nonneg _) hB_pos.le]
  have hvar_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let βt : Fin q → ℝ := fun i ↦ β₁ i + t * (β₂ i - β₁ i)
      0 < ProbabilityTheory.variance (fun σ : Fin (n + 2) → Fin q ↦
            (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ βt) ∧
        ProbabilityTheory.variance (fun σ : Fin (n + 2) → Fin q ↦
            (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ βt) ≤
          16 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) := by
    intro t ht βt
    have hβeq : βt = fun i : Fin q ↦ if i.1 = 0 then (-2 : ℝ) + t else 0 := by
      ext i; by_cases hi : i.1 = 0
      · simp [βt, β₁, β₂, hi]; ring
      · simp [βt, β₁, β₂, hi]
    rw [hβeq]
    exact hvar_seg (-2 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hnorm, by simp [β₁, hq0], by simp [β₂, hq0],
    fun β ↦ satisfiesDobrushinHCol_twinStarGraph (by omega) (by omega) hΩ β, hvar_t, ?_⟩
  rw [hcolMeasure_eq_expFamilyMeasure, hcolMeasure_eq_expFamilyMeasure]
  obtain ⟨ξ, hξ_mem, hkl⟩ := toReal_klDiv_expFamilyMeasure (hcolFinset_nonempty hΩ)
    (fun σ i ↦ (colorCount σ i : ℝ)) β₁ β₂
  rw [hkl]
  have hdiff_sum : (fun σ : Fin (n + 2) → Fin q ↦
      ∑ s : Fin q, (β₂ s - β₁ s) * (colorCount σ s : ℝ)) =
      fun σ : Fin (n + 2) → Fin q ↦ (colorCount σ ⟨0, by omega⟩ : ℝ) := by
    ext σ; rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · dsimp only [β₁, β₂]; norm_num
    · intro s _ hs; simp [β₁, β₂, show s.1 ≠ 0 from fun h ↦ hs (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiff_sum, ← hcolMeasure_eq_expFamilyMeasure (G := G) (H := H) hΩ]
  linarith [(hvar_t ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩).2]

end DobrushinNegative

/-! ### 3. Dobrushin–Shlosman Does Not Suffice (`thm:ds insufficient`) -/

section DobrushinShlosmanNegative

/-- Even cycle $C_{2(n + 2)}$ on `Fin (2 * (n + 2))` with at least 4 vertices so `C` is a simple
graph with degree 2 at every vertex. -/
def evenCycleGraph (n : ℕ) : SimpleGraph (Fin (2 * (n + 2))) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) % (2 * (n + 2)) = v.1 ∨ (v.1 + 1) % (2 * (n + 2)) = u.1)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem evenCycleGraph_adj (n : ℕ) (u v : Fin (2 * (n + 2))) :
    (evenCycleGraph n).Adj u v ↔
      u ≠ v ∧ ((u.1 + 1) % (2 * (n + 2)) = v.1 ∨ (v.1 + 1) % (2 * (n + 2)) = u.1) := Iff.rfl

instance instDecidableRelEvenCycleGraph (n : ℕ) : DecidableRel (evenCycleGraph n).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u.1 + 1) % (2 * (n + 2)) = v.1 ∨ (v.1 + 1) % (2 * (n + 2)) = u.1)))

lemma evenCycleGraph_colorable (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ σ, IsHColoring (evenCycleGraph n) (starConstraintDigraph q) σ :=
  ⟨starAltColoring (fun v : Fin (2 * (n + 2)) ↦ decide (v.1 % 2 = 0)) hq,
    isHColoring_starConstraint_of_bipartite _ _ hq fun u v ⟨_, hor⟩ ↦ by
      have hpar_succ : ∀ a b : ℕ, (a + 1) % (2 * (n + 2)) = b → a % 2 ≠ b % 2 :=
        fun a b hab ↦ by
          rw [← hab, Nat.mod_mod_of_dvd _ ⟨n + 2, by ring⟩]
          omega
      have hmod : u.1 % 2 ≠ v.1 % 2 :=
        hor.elim (hpar_succ u.1 v.1) fun h ↦ (hpar_succ v.1 u.1 h).symm
      intro hdec
      apply hmod
      by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0 <;> simp_all⟩

private lemma evenCycleGraph_isHColoring_parity {n q : ℕ} {σ : Fin (2 * (n + 2)) → Fin q}
    (hσ : IsHColoring (evenCycleGraph n) (starConstraintDigraph q) σ) :
    ∀ u : Fin (2 * (n + 2)),
      (((σ u).1 = 0 ↔ (σ ⟨0, by omega⟩).1 = 0) ↔ u.1 % 2 = 0) := by
  have hstep : ∀ (k : ℕ) (hk : k < 2 * (n + 2)),
      (((σ ⟨k, hk⟩).1 = 0 ↔ (σ ⟨0, by omega⟩).1 = 0) ↔ k % 2 = 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < 2 * (n + 2) := by omega
      have ih' := ih hk'
      have hadj : (evenCycleGraph n).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
        refine ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, Or.inl ?_⟩
        simp [Nat.mod_eq_of_lt hk]
      have hH := isHColoring_iff.mp hσ hadj
      rw [starConstraintDigraph_adj] at hH
      have hopp : ¬ ((σ ⟨k + 1, hk⟩).1 = 0 ↔ (σ ⟨k, hk'⟩).1 = 0) := by
        rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro hiff <;> omega
      have hmod : (k + 1) % 2 = 0 ↔ ¬ k % 2 = 0 := by omega
      tauto
  intro u
  exact hstep u.1 u.2

private lemma evenCycleGraph_two_nbrs (n : ℕ) (v w : Fin (2 * (n + 2))) :
    ∃ z : Fin (2 * (n + 2)), (evenCycleGraph n).Adj v z ∧ z ≠ w := by
  let N := 2 * (n + 2)
  let v_prev : Fin N := ⟨(v.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  let v_next : Fin N := ⟨(v.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprev_val : v_prev.1 = if v.1 = 0 then N - 1 else v.1 - 1 := by
    dsimp only [v_prev]
    have hvN := v.2
    split_ifs with hv0
    · rw [hv0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show v.1 + N - 1 = (v.1 - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hnext_val : v_next.1 = if v.1 + 1 = N then 0 else v.1 + 1 := by
    dsimp only [v_next]
    have hvN := v.2
    split_ifs with hlast
    · rw [hlast, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hv_prev : (evenCycleGraph n).Adj v v_prev := by
    refine ⟨fun h ↦ ?_, Or.inr ?_⟩
    · have hval := congrArg Fin.val h
      rw [hprev_val] at hval
      split_ifs at hval <;> omega
    · change (v_prev.1 + 1) % N = v.1
      rw [hprev_val]
      split_ifs with hv0
      · rw [show N - 1 + 1 = N by omega, Nat.mod_self, hv0]
      · rw [show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt v.2]
  have hv_next : (evenCycleGraph n).Adj v v_next := by
    refine ⟨fun h ↦ ?_, Or.inl rfl⟩
    have hval := congrArg Fin.val h
    rw [hnext_val] at hval
    split_ifs at hval <;> omega
  have hpn : v_prev ≠ v_next := fun h ↦ by
    have hval := congrArg Fin.val h
    rw [hprev_val, hnext_val] at hval
    have hvN := v.2
    have hN4 : 4 ≤ N := by omega
    split_ifs at hval <;> omega
  by_cases h1 : v_prev = w
  · exact ⟨v_next, hv_next, fun h ↦ hpn (h1.trans h.symm)⟩
  · exact ⟨v_prev, hv_prev, h1⟩

private lemma evenCycleGraph_count0_eq {n q : ℕ} (hq : 1 ≤ q) {σ : Fin (2 * (n + 2)) → Fin q}
    (hσ : IsHColoring (evenCycleGraph n) (starConstraintDigraph q) σ) :
    colorCount σ ⟨0, by omega⟩ = n + 2 := by
  have hpar := evenCycleGraph_isHColoring_parity hσ
  rw [colorCount_def]
  have hcard_mod : ∀ r : ℕ, r < 2 →
      (Finset.univ.filter fun u : Fin (2 * (n + 2)) ↦ u.1 % 2 = r).card = n + 2 := fun r hr ↦ by
    have hbij : (Finset.univ.filter fun u : Fin (2 * (n + 2)) ↦ u.1 % 2 = r).card =
        Fintype.card (Fin (n + 2)) :=
      Finset.card_bij (fun u _ ↦ ⟨u.1 / 2, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ h₁ u₂ h₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have := congrArg Fin.val heq; dsimp only at this; ext; omega)
        (fun k _ ↦ ⟨⟨2 * k.1 + r, by omega⟩, by simp; omega, by ext; simp; omega⟩)
    simpa using hbij
  by_cases h0 : (σ ⟨0, by omega⟩).1 = 0
  · rw [show (Finset.univ.filter fun u : Fin (2 * (n + 2)) ↦ σ u = ⟨0, by omega⟩) =
        Finset.univ.filter fun u : Fin (2 * (n + 2)) ↦ u.1 % 2 = 0 by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have := hpar u; tauto]
    exact hcard_mod 0 (by omega)
  · rw [show (Finset.univ.filter fun u : Fin (2 * (n + 2)) ↦ σ u = ⟨0, by omega⟩) =
        Finset.univ.filter fun u : Fin (2 * (n + 2)) ↦ u.1 % 2 = 1 by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have := hpar u; omega]
    exact hcard_mod 1 (by omega)

/-- **Dobrushin–Shlosman Does Not Suffice (`thm:ds insufficient`, `output.tex:1565-1585`)** -/
theorem dobrushin_shlosman_insufficient (n q : ℕ) (hq : 3 ≤ q) :
    let G := evenCycleGraph n
    let H := starConstraintDigraph q
    let hΩ : ∃ σ, IsHColoring G H σ := evenCycleGraph_colorable n (by omega)
    let β₁ : Fin q → ℝ := 0
    let β₂ : Fin q → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    ‖β₁ - β₂‖ = 1 ∧
      β₁ ⟨q - 1, by omega⟩ = 0 ∧ β₂ ⟨q - 1, by omega⟩ = 0 ∧
      (∀ β : Fin q → ℝ, SatisfiesDobrushinShlosmanHCol G H hΩ β) ∧
      (∀ β : Fin q → ℝ,
        ProbabilityTheory.variance (fun σ : Fin (2 * (n + 2)) → Fin q ↦
          (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ β) = 0) ∧
      (InformationTheory.klDiv (hcolMeasure G H hΩ β₁) (hcolMeasure G H hΩ β₂)).toReal = 0 := by
  classical
  intro G H hΩ β₁ β₂
  have hq0 : (⟨q - 1, by omega⟩ : Fin q).1 ≠ 0 := by simp; omega
  have hnorm : ‖β₁ - β₂‖ = 1 := by
    rw [show β₁ = fun i : Fin q ↦ if i.1 = 0 then (0 : ℝ) else 0 by ext i; simp [β₁]]
    exact norm_sub_indicator0_eq_one (by omega) 0 1 (by norm_num)
  have hds : ∀ β : Fin q → ℝ, SatisfiesDobrushinShlosmanHCol G H hΩ β := fun β ↦ by
    rw [satisfiesDobrushinShlosmanHCol_iff]; intro v
    rw [Finset.sum_eq_zero fun w _ ↦ dobrushinInfluence_star_eq_zero_of_two_nbrs
      (by omega) G hΩ β w v (evenCycleGraph_two_nbrs n w v)]
    norm_num
  have hvar : ∀ β : Fin q → ℝ,
      ProbabilityTheory.variance (fun σ : Fin (2 * (n + 2)) → Fin q ↦
        (colorCount σ ⟨0, by omega⟩ : ℝ)) (hcolMeasure G H hΩ β) = 0 := fun β ↦ by
    have hae : (fun σ : Fin (2 * (n + 2)) → Fin q ↦ (colorCount σ ⟨0, by omega⟩ : ℝ)) =ᵐ[
        hcolMeasure G H hΩ β] fun _ ↦ (n + 2 : ℝ) := by
      refine ae_iff.mpr ((measureReal_eq_zero_iff (μ := hcolMeasure G H hΩ β)).mp ?_)
      have hsub : {σ : Fin (2 * (n + 2)) → Fin q |
          ¬ (colorCount σ ⟨0, by omega⟩ : ℝ) = (n + 2 : ℝ)} ⊆
          {σ : Fin (2 * (n + 2)) → Fin q | ¬ IsHColoring G H σ} :=
        fun σ hne hσ ↦ hne (by exact_mod_cast evenCycleGraph_count0_eq (by omega) hσ)
      exact le_antisymm
        ((measureReal_mono hsub).trans (measureReal_not_isHColoring_eq_zero G H hΩ β).le)
        measureReal_nonneg
    rw [ProbabilityTheory.variance_congr hae]
    have h0 : (fun _ : Fin (2 * (n + 2)) → Fin q ↦ (n + 2 : ℝ)) =
        fun ω ↦ (0 : (Fin (2 * (n + 2)) → Fin q) → ℝ) ω + (n + 2 : ℝ) := by ext; simp
    rw [h0, ProbabilityTheory.variance_add_const Measurable.of_discrete.aestronglyMeasurable,
      ProbabilityTheory.variance_zero]
  refine ⟨hnorm, by simp [β₁], by simp [β₂, hq0], hds, hvar, ?_⟩
  rw [hcolMeasure_eq_expFamilyMeasure, hcolMeasure_eq_expFamilyMeasure]
  obtain ⟨ξ, _, hkl⟩ := toReal_klDiv_expFamilyMeasure (hcolFinset_nonempty hΩ)
    (fun σ i ↦ (colorCount σ i : ℝ)) β₁ β₂
  rw [hkl]
  have hdiff_sum : (fun σ : Fin (2 * (n + 2)) → Fin q ↦
      ∑ s : Fin q, (β₂ s - β₁ s) * (colorCount σ s : ℝ)) =
      fun σ : Fin (2 * (n + 2)) → Fin q ↦ (colorCount σ ⟨0, by omega⟩ : ℝ) := by
    ext σ; rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [β₁, β₂]
    · intro s _ hs; simp [β₁, β₂, show s.1 ≠ 0 from fun h ↦ hs (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiff_sum, ← hcolMeasure_eq_expFamilyMeasure (G := G) (H := H) hΩ, hvar _, mul_zero]

end DobrushinShlosmanNegative

/-! ### 4. Rainbow Condition Insufficiency (`t:q_coloring_2`) -/

section RainbowNegative

/-- Disjoint union of `m + 1` cliques of size `q` on `Fin ((m + 1) * q)`. -/
def disjointCliquesGraph (q m : ℕ) : SimpleGraph (Fin ((m + 1) * q)) where
  Adj u v := u ≠ v ∧ u.1 / q = v.1 / q
  symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem disjointCliquesGraph_adj (q m : ℕ) (u v : Fin ((m + 1) * q)) :
    (disjointCliquesGraph q m).Adj u v ↔ u ≠ v ∧ u.1 / q = v.1 / q := Iff.rfl

instance instDecidableRelDisjointCliquesGraph (q m : ℕ) :
    DecidableRel (disjointCliquesGraph q m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.1 / q = v.1 / q))

lemma disjointCliquesGraph_colorable (q m : ℕ) (hq : 1 ≤ q) :
    ∃ σ, IsHColoring (disjointCliquesGraph q m) (properColoringDigraph q) σ := by
  refine ⟨fun u ↦ ⟨u.1 % q, Nat.mod_lt _ (by omega)⟩, ?_⟩
  rw [isHColoring_properColoringDigraph_iff]
  intro u v ⟨hne, hdiv⟩ hmod
  apply hne
  have h1 := congrArg Fin.val hmod; dsimp only at h1
  ext; rw [← Nat.div_add_mod u.1 q, ← Nat.div_add_mod v.1 q, hdiv, h1]

private lemma mul_add_div_eq {a b q : ℕ} (hq : 0 < q) (hb : b < q) : (a * q + b) / q = a := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hb, zero_add]

private lemma div_lt_succ_of_lt_mul {x m q : ℕ} (hx : x < (m + 1) * q) : x / q < m + 1 :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) q ▸ hx)

private lemma disjointCliquesGraph_degree_le (q m : ℕ) (hq : 1 ≤ q)
    (u : Fin ((m + 1) * q)) : (disjointCliquesGraph q m).degree u ≤ q - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let block : Finset (Fin ((m + 1) * q)) := Finset.univ.filter fun v ↦ u.1 / q = v.1 / q
  have hsub : (disjointCliquesGraph q m).neighborFinset u ⊆ block.erase u := fun v hv ↦ by
    rw [SimpleGraph.mem_neighborFinset, disjointCliquesGraph_adj] at hv
    rw [Finset.mem_erase, Finset.mem_filter]; exact ⟨hv.1.symm, Finset.mem_univ _, hv.2⟩
  have hcard_block : block.card = q := by
    have hbij : block.card = Fintype.card (Fin q) := by
      refine Finset.card_bij (fun v _ ↦ ⟨v.1 % q, Nat.mod_lt _ (by omega)⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun v₁ h₁ v₂ h₂ heq ↦ ?_) (fun r _ ↦ ?_)
      · simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have h1 := congrArg Fin.val heq; dsimp only at h1
        ext; rw [← Nat.div_add_mod v₁.1 q, ← Nat.div_add_mod v₂.1 q, ← h₁, ← h₂, h1]
      · have hu_blk : u.1 / q ≤ m := Nat.lt_succ_iff.mp (div_lt_succ_of_lt_mul u.2)
        refine ⟨⟨(u.1 / q) * q + r.1, by nlinarith [r.2]⟩, ?_, ?_⟩
        · simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (mul_add_div_eq (by omega) r.2).symm
        · ext; simp [Nat.add_mod, Nat.mod_eq_of_lt r.2]
    simpa using hbij
  exact (Finset.card_le_card hsub).trans
    (by rw [Finset.card_erase_of_mem (by simp [block]), hcard_block])

private lemma disjointCliquesGraph_counts_eq (q m : ℕ) (hq : 1 ≤ q)
    {σ : Fin ((m + 1) * q) → Fin q}
    (hσ : IsHColoring (disjointCliquesGraph q m) (properColoringDigraph q) σ) (r : Fin q) :
    colorCount σ r = m + 1 ∧
      oneRainbowCount (disjointCliquesGraph q m) (properColoringDigraph q) σ r = m + 1 := by
  classical
  have hblk_bij : ∀ b : Fin (m + 1), ∃! j : Fin q,
      σ ⟨b.1 * q + j.1, by nlinarith [b.2, j.2]⟩ = r := fun b ↦ by
    let f : Fin q → Fin q := fun j ↦ σ ⟨b.1 * q + j.1, by nlinarith [b.2, j.2]⟩
    have hinj : Function.Injective f := fun j₁ j₂ hj ↦ by
      by_contra hne
      have hune : (⟨b.1 * q + j₁.1, by nlinarith [b.2, j₁.2]⟩ : Fin ((m + 1) * q)) ≠
          ⟨b.1 * q + j₂.1, by nlinarith [b.2, j₂.2]⟩ := fun h ↦ hne (by
        have := congrArg Fin.val h; dsimp only at this; ext; omega)
      have hdiv : (b.1 * q + j₁.1) / q = (b.1 * q + j₂.1) / q := by
        rw [mul_add_div_eq (by omega) j₁.2, mul_add_div_eq (by omega) j₂.2]
      exact (isHColoring_properColoringDigraph_iff.mp hσ ⟨hune, hdiv⟩) hj
    obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj r
    exact ⟨j, hj, fun j' hj' ↦ hinj (hj'.trans hj.symm)⟩
  have hc : colorCount σ r = m + 1 := by
    rw [colorCount_def]
    have hbij : (Finset.univ.filter fun v : Fin ((m + 1) * q) ↦ σ v = r).card =
        Fintype.card (Fin (m + 1)) := by
      refine Finset.card_bij (fun v _ ↦ ⟨v.1 / q, div_lt_succ_of_lt_mul v.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun v₁ h₁ v₂ h₂ heq ↦ ?_) (fun b _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        by_contra hne
        exact (isHColoring_properColoringDigraph_iff.mp hσ ⟨hne, congrArg Fin.val heq⟩)
          (h₁.trans h₂.symm)
      · obtain ⟨j, hj, _⟩ := hblk_bij b
        refine ⟨⟨b.1 * q + j.1, by nlinarith [b.2, j.2]⟩, by simp [hj], ?_⟩
        ext; exact mul_add_div_eq (by omega) j.2
    simpa using hbij
  have hr_eq_c : oneRainbowCount (disjointCliquesGraph q m) (properColoringDigraph q) σ r =
      colorCount σ r := by
    rw [oneRainbowCount_def, colorCount_def]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hcan ↦ ?_, fun hσv ↦ hσv ▸ canRecolor_self hσ v⟩
    have hcan_col := canRecolor_iff.mp hcan
    have hv_lt : v.1 / q < m + 1 := div_lt_succ_of_lt_mul v.2
    obtain ⟨j, hj, _⟩ := hblk_bij ⟨v.1 / q, hv_lt⟩
    let w : Fin ((m + 1) * q) := ⟨(v.1 / q) * q + j.1, by nlinarith [hv_lt, j.2]⟩
    by_cases hvw : v = w
    · rw [hvw]; exact hj
    · exfalso
      have hdiff := isHColoring_properColoringDigraph_iff.mp hcan_col
        ⟨hvw, (mul_add_div_eq (by omega) j.2).symm⟩
      rw [updateCoord_same, updateCoord_of_ne (Ne.symm hvw)] at hdiff
      exact hdiff hj.symm
  exact ⟨hc, hr_eq_c.trans hc⟩

/-- **Regime $q \le d + 1$ & Rainbow Insufficiency (`t:q_coloring_2`, `output.tex:1602-1628`)** -/
theorem proper_coloring_rainbow_insufficient (q d : ℕ) (hq : 2 ≤ q) (hd : q ≤ d + 1) :
    let G := disjointCliquesGraph q
    let H := properColoringDigraph q
    let hΩ : ∀ m : ℕ, ∃ σ, IsHColoring (G m) H σ := fun m ↦
      disjointCliquesGraph_colorable q m (by omega)
    (∀ m : ℕ, (G m).maxDegree ≤ d) ∧
      (∀ β : Fin q → ℝ, SatisfiesRainbowSeq G H hΩ β) ∧
      (∀ (m : ℕ) (β₁ β₂ : Fin q → ℝ),
        hcolMeasure (G m) H (hΩ m) β₁ = hcolMeasure (G m) H (hΩ m) β₂ ∧
        InformationTheory.klDiv (hcolMeasure (G m) H (hΩ m) β₁)
          (hcolMeasure (G m) H (hΩ m) β₂) = 0) := by
  classical
  intro G H hΩ
  have hmax : ∀ m : ℕ, (G m).maxDegree ≤ d := fun m ↦
    SimpleGraph.maxDegree_le_of_forall_degree_le _ d fun u ↦
      (disjointCliquesGraph_degree_le q m (by omega) u).trans (by omega)
  have havg : ∀ m : ℕ, avgDegree (G m) ≤ ((q - 1 : ℕ) : ℝ) := fun m ↦ by
    rw [avgDegree_eq]
    have hsum : (∑ v : Fin ((m + 1) * q), ((G m).degree v : ℝ)) ≤
        ∑ _v : Fin ((m + 1) * q), ((q - 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ by
        exact_mod_cast disjointCliquesGraph_degree_le q m (by omega) v
    have hconst : (∑ _v : Fin ((m + 1) * q), ((q - 1 : ℕ) : ℝ)) =
        (Fintype.card (Fin ((m + 1) * q)) : ℝ) * ((q - 1 : ℕ) : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Fintype.card (Fin ((m + 1) * q)) := by
      simp only [Fintype.card_fin, Nat.cast_pos]; nlinarith
    exact (div_le_iff₀ hpos).mpr (by linarith [hsum, hconst])
  have hrain : ∀ β : Fin q → ℝ, SatisfiesRainbowSeq G H hΩ β := fun β ↦ by
    rw [satisfiesRainbowSeq_iff]
    refine ⟨⟨((q - 1 : ℕ) : ℝ), havg⟩, fun r _ ↦ ?_⟩
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        liminf (fun m : ℕ ↦ (hcolMeasure (G m) H (hΩ m) β).real
          {σ | ε * (Fintype.card (Fin ((m + 1) * q)) : ℝ) <
            (oneRainbowCount (G m) H σ r : ℝ)}) atTop = 1 := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (q : ℝ))] with ε hε
      have hconst : ∀ m : ℕ, (hcolMeasure (G m) H (hΩ m) β).real
          {σ | ε * (Fintype.card (Fin ((m + 1) * q)) : ℝ) <
            (oneRainbowCount (G m) H σ r : ℝ)} = 1 := fun m ↦ by
        have hsub : {σ | ¬ IsHColoring (G m) H σ}ᶜ ⊆
            {σ | ε * (Fintype.card (Fin ((m + 1) * q)) : ℝ) <
              (oneRainbowCount (G m) H σ r : ℝ)} := fun σ hσ ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hσ
          simp only [Set.mem_ofPred_eq, Fintype.card_fin]
          rw [(disjointCliquesGraph_counts_eq q m (by omega) hσ r).2]
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
          have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          calc
            ε * (((m + 1) * q : ℕ) : ℝ) = ε * (((m : ℝ) + 1) * (q : ℝ)) := by push_cast; ring
            _ < (1 / (q : ℝ)) * (((m : ℝ) + 1) * (q : ℝ)) :=
              mul_lt_mul_of_pos_right hε.2 (mul_pos hm_pos hq_pos)
            _ = ((m + 1 : ℕ) : ℝ) := by push_cast; field_simp [hq_pos.ne']
        have hcompl_one : (hcolMeasure (G m) H (hΩ m) β).real
            {σ | ¬ IsHColoring (G m) H σ}ᶜ = 1 := by
          rw [measureReal_compl MeasurableSet.of_discrete, MeasureTheory.probReal_univ,
            measureReal_not_isHColoring_eq_zero (G m) H (hΩ m) β, sub_zero]
        exact le_antisymm measureReal_le_one (hcompl_one ▸ measureReal_mono hsub)
      simp_rw [hconst]
      exact (tendsto_const_nhds (x := (1 : ℝ))).liminf_eq
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hmeas_eq : ∀ (m : ℕ) (β₁ β₂ : Fin q → ℝ),
      hcolMeasure (G m) H (hΩ m) β₁ = hcolMeasure (G m) H (hΩ m) β₂ := fun m β₁ β₂ ↦ by
    have hsum_val : ∀ (β : Fin q → ℝ) {σ : Fin ((m + 1) * q) → Fin q},
        IsHColoring (G m) H σ →
        ∑ i : Fin q, β i * (colorCount σ i : ℝ) = (m + 1 : ℝ) * ∑ i : Fin q, β i :=
      fun β σ hσ ↦ by
        have hterm : ∀ i : Fin q, β i * (colorCount σ i : ℝ) = (m + 1 : ℝ) * β i := fun i ↦ by
          rw [(disjointCliquesGraph_counts_eq q m (by omega) hσ i).1]
          push_cast; ring
        simp_rw [hterm, ← Finset.mul_sum]
    have hZ_eq : ∀ β : Fin q → ℝ, hcolZ (G m) H β =
        ((hcolFinset (G m) H).card : ℝ) * Real.exp ((m + 1 : ℝ) * ∑ i : Fin q, β i) :=
      fun β ↦ by
        rw [hcolZ_def]
        have hconst : ∀ σ ∈ hcolFinset (G m) H,
            Real.exp (∑ i : Fin q, β i * (colorCount σ i : ℝ)) =
              Real.exp ((m + 1 : ℝ) * ∑ i : Fin q, β i) := fun σ hσ ↦ by
          rw [hsum_val β (mem_hcolFinset.mp hσ)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hpmf : hcolPMF (G m) H (hΩ m) β₁ = hcolPMF (G m) H (hΩ m) β₂ := by
      ext σ
      by_cases hσ : IsHColoring (G m) H σ
      · rw [hcolPMF_apply_of_isHColoring (hΩ m) β₁ hσ,
          hcolPMF_apply_of_isHColoring (hΩ m) β₂ hσ,
          hZ_eq β₁, hZ_eq β₂, hsum_val β₁ hσ, hsum_val β₂ hσ]
        have hcard_ne : ((hcolFinset (G m) H).card : ℝ) ≠ 0 := by
          exact_mod_cast (hcolFinset_nonempty (hΩ m)).card_pos.ne'
        have hexp_ne1 : Real.exp ((m + 1 : ℝ) * ∑ i : Fin q, β₁ i) ≠ 0 := (Real.exp_pos _).ne'
        have hexp_ne2 : Real.exp ((m + 1 : ℝ) * ∑ i : Fin q, β₂ i) ≠ 0 := (Real.exp_pos _).ne'
        congr 1
        field_simp [hcard_ne, hexp_ne1, hexp_ne2]
      · rw [hcolPMF_apply_of_not_isHColoring (hΩ m) β₁ hσ,
          hcolPMF_apply_of_not_isHColoring (hΩ m) β₂ hσ]
    rw [hcolMeasure_def, hcolMeasure_def, hpmf]
  exact ⟨hmax, hrain, fun m β₁ β₂ ↦ ⟨hmeas_eq m β₁ β₂, by
    rw [hmeas_eq m β₁ β₂, InformationTheory.klDiv_self]⟩⟩

end RainbowNegative

/-! ### 5. Combined Negative Results (`theorem:negative results`) -/

section CombinedNegativeResults

/-- **Negative Results for Parameter Estimation for $H$-Colorings (`theorem:negative results`,
`output.tex:516-536`)**: Combining Theorems B.1, B.2, and B.3 across all `n : ℕ` (in particular
all `n ≥ 1`, with `q ≥ 3` in Parts 1–2 with Footnote 3 normalization `β₁(q - 1) = β₂(q - 1) = 0`
and `‖β₁ - β₂‖ = 1`, and `q ≥ 2` with `q = d + 1` in Part 3):
1. Dobrushin's condition does not suffice (`KL = O(n^2 exp(-n))`).
2. Dobrushin–Shlosman's condition does not suffice (`KL = 0`).
3. The 1-Rainbow Condition does not suffice (`KL = 0` for all `β₁, β₂`). -/
theorem hcoloring_negative_results (n q : ℕ) :
    (∀ hq : 3 ≤ q,
      let m := max n 3
      let G := twinStarGraph m
      let H := starConstraintDigraph q
      let hΩ : ∃ σ, IsHColoring G H σ := twinStarGraph_colorable m (by omega)
      let β₁ : Fin q → ℝ := fun i ↦ if i.1 = 0 then -2 else 0
      let β₂ : Fin q → ℝ := fun i ↦ if i.1 = 0 then -1 else 0
      ‖β₁ - β₂‖ = 1 ∧ β₁ ⟨q - 1, by omega⟩ = 0 ∧ β₂ ⟨q - 1, by omega⟩ = 0 ∧
        (∀ β : Fin q → ℝ, SatisfiesDobrushinHCol G H hΩ β) ∧
        (InformationTheory.klDiv (hcolMeasure G H hΩ β₁) (hcolMeasure G H hΩ β₂)).toReal ≤
          8 * (m : ℝ) ^ 2 * Real.exp (-(m : ℝ))) ∧
    (∀ hq : 3 ≤ q,
      let G := evenCycleGraph n
      let H := starConstraintDigraph q
      let hΩ : ∃ σ, IsHColoring G H σ := evenCycleGraph_colorable n (by omega)
      let β₁ : Fin q → ℝ := 0
      let β₂ : Fin q → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
      ‖β₁ - β₂‖ = 1 ∧ β₁ ⟨q - 1, by omega⟩ = 0 ∧ β₂ ⟨q - 1, by omega⟩ = 0 ∧
        (∀ β : Fin q → ℝ, SatisfiesDobrushinShlosmanHCol G H hΩ β) ∧
        (InformationTheory.klDiv (hcolMeasure G H hΩ β₁) (hcolMeasure G H hΩ β₂)).toReal = 0) ∧
    (∀ hq : 2 ≤ q,
      let G := disjointCliquesGraph q
      let H := properColoringDigraph q
      let hΩ : ∀ m : ℕ, ∃ σ, IsHColoring (G m) H σ := fun m ↦
        disjointCliquesGraph_colorable q m (by omega)
      (∀ β : Fin q → ℝ, SatisfiesRainbowSeq G H hΩ β) ∧
      (∀ (m : ℕ) (β₁ β₂ : Fin q → ℝ),
        (InformationTheory.klDiv (hcolMeasure (G m) H (hΩ m) β₁)
          (hcolMeasure (G m) H (hΩ m) β₂)).toReal = 0)) := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rcases dobrushin_insufficient (max n 3) q (le_max_right n 3) hq with ⟨h1, h2, h3, h4, _, h6⟩
    exact ⟨h1, h2, h3, h4, h6⟩
  · rcases dobrushin_shlosman_insufficient n q hq with ⟨h1, h2, h3, h4, _, h6⟩
    exact ⟨h1, h2, h3, h4, h6⟩
  · rcases proper_coloring_rainbow_insufficient q (q - 1) hq (by omega) with ⟨_, hrain, hkl⟩
    exact ⟨hrain, fun m β₁ β₂ ↦ by rw [(hkl m β₁ β₂).2, ENNReal.toReal_zero]⟩

end CombinedNegativeResults

end Papers.arxiv_2311_03332
