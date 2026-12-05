module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congwen Liu, Heng Xu, "Lipschitz continuity
   of the solutions to the Dirichlet problems for the invariant Laplacians", arXiv:2304.07760 (v1),
   https://arxiv.org/abs/2304.07760v1, DOI: https://doi.org/10.1016/j.jmaa.2024.128447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2304_07760.Basic
public import Papers.arxiv_2304_07760.PoissonKernel
public import Papers.arxiv_2304_07760.DirichletExistence

import PaperLib.Analysis.HarmonicAnalysis.SphereRieszPotential
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.OddBinomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Counterexamples to Lipschitz Continuity for Invariant Laplacians (`ϑ ≤ 0`)

This module formalizes Section 3 and Theorem 1.1(i) of Liu and Xu (`arXiv:2304.07760v1`), showing
that for `n ≥ 2` and `-1 / 2 < ϑ ≤ 0`, Lipschitz continuous boundary data on `𝕊ⁿ⁻¹` need not
produce a Lipschitz continuous solution to the `Δ_ϑ`-Dirichlet problem on `𝔹ⁿ`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07760.counterexampleBoundaryZero`,
  `Papers.arxiv_2304_07760.lipschitzWith_counterexampleBoundaryZero`,
  `Papers.arxiv_2304_07760.not_lipschitzOn_invPoissonExtension_zero`:
  for `ϑ = 0` and all `n ≥ 2`, the `1`-Lipschitz boundary function `φ(ζ) = |ζ₂|` has radial
  difference quotient diverging logarithmically as `r → 1⁻` along the `e₁`-axis, so its Euclidean
  Poisson extension fails to be Lipschitz on `𝔹ⁿ`.
* `Papers.arxiv_2304_07760.radial_deriv_invPoissonIntegral_one_eq`,
  `Papers.arxiv_2304_07760.radial_deriv_invPoissonIntegral_one_eq_euler`,
  `Papers.arxiv_2304_07760.radial_deriv_invPoissonIntegral_one_asymptotic`,
  `Papers.arxiv_2304_07760.not_lipschitzOn_invPoissonExtension_one_of_neg`:
  for `-1 / 2 < ϑ < 0`, the constant boundary data `φ ≡ 1` produces a solution whose radial
  derivative has exact two-sided asymptotic order `(1 - ‖x‖²) ^ (2 * ϑ)` near `𝕊ⁿ⁻¹`, hence is
  not Lipschitz on `𝔹ⁿ`.
* `Papers.arxiv_2304_07760.invPoissonIntegral_one_fin_three_of_ne_zero`:
  explicit closed-form radial evaluation in dimension `n = 3`.
* `Papers.arxiv_2304_07760.exists_lipschitz_not_lipschitz_sol_of_le_zero`:
  Theorem 1.1(i) on `Metric.ball 0 1` (and on `Metric.closedBall 0 1` via
  `exists_lipschitz_not_lipschitz_closedBall_sol_of_le_zero`).

## Source correspondence

`main.tex` (Sections 1 & 3, lines 221–237, 430–467):
* Section 3, `ϑ = 0` (`[AKM08, Example 1]`, line 432): `counterexampleBoundaryZero`,
  `lipschitzWith_counterexampleBoundaryZero`, `not_lipschitzOn_invPoissonExtension_zero`.
* Section 3, `-1/2 < ϑ < 0` (lines 434–440): `radial_deriv_invPoissonIntegral_one_eq`,
  `radial_deriv_invPoissonIntegral_one_eq_euler`.
* `\eqref{eqn:bdybhvr}` (lines 441–452): `radial_deriv_invPoissonIntegral_one_asymptotic`,
  `not_lipschitzOn_invPoissonExtension_one_of_neg`.
* `Remark 2` (`n = 3`, lines 456–467): `invPoissonIntegral_one_fin_three_of_ne_zero`.
* , Part (i) (lines 221–237):
  `exists_lipschitz_not_lipschitz_sol_of_le_zero`,
  `exists_lipschitz_not_lipschitz_closedBall_sol_of_le_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07760

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Case `ϑ = 0`: Logarithmic Boundary Blowup for `φ(ζ) = |ζ₂|` -/

/-- The `1`-Lipschitz boundary function `φ(ζ) = |ζ ⟨1, _⟩|` on `𝕊ⁿ⁻¹` (`n ≥ 2`) used as the
counterexample for the Euclidean Dirichlet problem (`ϑ = 0`). -/
def counterexampleBoundaryZero {n : ℕ} (hn : 2 ≤ n)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  |(ζ : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩|

/-- Unapplied definitional unfolding of `counterexampleBoundaryZero`. -/
theorem counterexampleBoundaryZero_def {n : ℕ} (hn : 2 ≤ n) :
    counterexampleBoundaryZero hn =
      fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        |(ζ : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| := by
  rfl

/-- Pointwise evaluation of `counterexampleBoundaryZero`. -/
@[simp]
theorem counterexampleBoundaryZero_apply {n : ℕ} (hn : 2 ≤ n)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    counterexampleBoundaryZero hn ζ = |(ζ : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| := by
  rfl

/-- The boundary datum `counterexampleBoundaryZero hn` is `1`-Lipschitz on `𝕊ⁿ⁻¹`. -/
theorem lipschitzWith_counterexampleBoundaryZero {n : ℕ} (hn : 2 ≤ n) :
    LipschitzWith 1 (counterexampleBoundaryZero hn) := by
  refine LipschitzWith.of_dist_le_mul fun ζ η ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm,
    counterexampleBoundaryZero_apply, counterexampleBoundaryZero_apply]
  calc |(|(ζ : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| -
          |(η : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩|)|
      ≤ |(ζ : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩ -
          (η : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ ‖(ζ : EuclideanSpace ℝ (Fin n)) - (η : EuclideanSpace ℝ (Fin n))‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((ζ : EuclideanSpace ℝ (Fin n)) - (η : EuclideanSpace ℝ (Fin n)))
            ⟨1, by omega⟩

private lemma integral_abs_coord_div_norm_pow_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    {k : Fin n} (hk0 : k ≠ ⟨0, by omega⟩) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |(ζ : EuclideanSpace ℝ (Fin n)) k| /
          ‖r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) -
            (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |(ζ : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩| /
          ‖r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) -
            (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₁ k
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let TS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map T (fun y hy ↦ by simpa using hy)
  have hTS_meas : Measurable TS := T.continuous.measurable.subtype_map _
  have hσ0 : σ i₀ = i₀ := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
    · exact hk0.symm
  have hTe₀ : T e₀ = e₀ := by
    ext j
    simp [T, e₀, hσ0]
  have hT_k : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (TS ζ : EuclideanSpace ℝ (Fin n)) k = (ζ : EuclideanSpace ℝ (Fin n)) i₁ := by
    intro ζ
    simp [TS, T, σ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have hT_norm : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖r • e₀ - (TS ζ : EuclideanSpace ℝ (Fin n))‖ = ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ := by
    intro ζ
    have h1 : r • e₀ - (TS ζ : EuclideanSpace ℝ (Fin n)) =
        T (r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))) := by
      rw [map_sub, map_smul, hTe₀]
      rfl
    rw [h1, T.norm_map]
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun ζ ↦
    |(ζ : EuclideanSpace ℝ (Fin n)) k| / ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
  have hf_meas : Measurable f := by
    dsimp only [f]
    fun_prop
  have hmap := integral_map hTS_meas.aemeasurable hf_meas.aestronglyMeasurable
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
  rw [T.map_uniformSphereMeasure] at hmap
  have hgoal :
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |(ζ : EuclideanSpace ℝ (Fin n)) k| /
          ‖r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) -
            (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := rfl
  rw [hgoal, hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [f]
  rw [hT_k, hT_norm]

private lemma sqrt_one_sub_sq_le_sum_abs_erase {n : ℕ} (hn : 2 ≤ n)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Real.sqrt (1 - ((ζ : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) ^ 2) ≤
      ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), |(ζ : EuclideanSpace ℝ (Fin n)) k| := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hζ_norm : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hsum_sq : ∑ k : Fin n, ((ζ : EuclideanSpace ℝ (Fin n)) k) ^ 2 = 1 := by
    have hsq := EuclideanSpace.real_norm_sq_eq (ζ : EuclideanSpace ℝ (Fin n))
    rw [hζ_norm, one_pow] at hsq
    exact hsq.symm
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin n ↦ ((ζ : EuclideanSpace ℝ (Fin n)) k) ^ 2) (Finset.mem_univ i₀)
  rw [hsum_sq] at hsplit
  have hrem : 1 - ((ζ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2 =
      ∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k| ^ 2 := by
    have h1 : 1 - ((ζ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2 =
        ∑ k ∈ Finset.univ.erase i₀, ((ζ : EuclideanSpace ℝ (Fin n)) k) ^ 2 := by
      linarith
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq_abs]
  have hsq_le : ∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k| ^ 2 ≤
      (∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
  rw [hrem]
  calc Real.sqrt (∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k| ^ 2)
      ≤ Real.sqrt ((∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k|) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = ∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k| :=
        Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)

private lemma tendsto_integral_sqrt_one_sub_sq_div_norm_pow_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun r : ℝ ↦
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.sqrt (1 - ((ζ : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) ^ 2) /
            ‖r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) -
              (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (𝓝[<] (1 : ℝ)) atTop := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set b : ℝ := ((n : ℝ) - 1) / 2
  have hb : 0 < b := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [b]; linarith
  have hbb_pos : 0 < ProbabilityTheory.beta b b := ProbabilityTheory.beta_pos hb hb
  let c₀ : ℝ := (2 / ProbabilityTheory.beta b b) *
    ((1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (5 : ℝ) ^ (-((n : ℝ) / 2)))
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; positivity
  have hlog : Tendsto (fun r : ℝ ↦ c₀ * Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2))
      (𝓝[<] (1 : ℝ)) atTop := by
    have hsq_zero : Tendsto (fun r : ℝ ↦ (1 - r) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun r : ℝ ↦ (1 - r) ^ 2) (𝓝 (1 : ℝ)) (𝓝 ((1 - 1) ^ 2)) :=
          ((continuous_const.sub continuous_id).pow 2).continuousAt
        simpa using h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sq_pos_of_pos (sub_pos.mpr hr)
    have hdiv_top : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) / (1 - r) ^ 2) (𝓝[<] (1 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero.comp hsq_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact (Real.tendsto_log_atTop.comp hdiv_top).const_mul_atTop hc₀_pos
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hr1 : r < 1 := hr.2
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr_sq_lt : (1 - r) ^ 2 < 1 / 2 := by nlinarith [hr.1, hr.2]
  have hrewrite : (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.sqrt (1 - ((ζ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) /
          ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n) =
      fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.sqrt (1 - ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫ ^ 2) /
          (1 + r ^ 2 - 2 * r * ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫) ^ ((n : ℝ) / 2) := by
    ext ζ
    have hζ : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have hinner : ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫ = (ζ : EuclideanSpace ℝ (Fin n)) i₀ := by
      simp [e₀, EuclideanSpace.inner_single_left]
    have hsq : ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        1 + r ^ 2 - 2 * r * ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫ := by
      rw [norm_sub_sq_real, norm_smul, he₀, hζ, Real.norm_eq_abs, abs_of_nonneg hr0,
        inner_smul_left]
      simp only [conj_trivial]
      ring
    have hpow : ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n =
        (1 + r ^ 2 - 2 * r * ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫) ^ ((n : ℝ) / 2) := by
      conv_lhs =>
        rw [← Real.rpow_natCast ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ n,
          show (n : ℝ) = ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) by push_cast; ring,
          Real.rpow_mul (norm_nonneg _), Real.rpow_natCast, hsq]
    rw [hpow, hinner]
  rw [hrewrite]
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2) / (1 + r ^ 2 - 2 * r * s) ^ ((n : ℝ) / 2)
  have hmeas_g : Measurable g := by dsimp only [g]; fun_prop
  have hmap1 : ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ s : ℝ, g s ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫)) :=
    (integral_map (by fun_prop) hmeas_g.aestronglyMeasurable).symm
  change c₀ * Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2) ≤
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g ⟪e₀, (ζ : EuclideanSpace ℝ (Fin n))⟫
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  rw [hmap1, TauCeti.Probability.map_inner_uniformSphereMeasure
    (by simpa [finrank_euclideanSpace_fin] using hn) e₀, he₀]
  simp only [finrank_euclideanSpace_fin, one_mul]
  rw [integral_map (by fun_prop) hmeas_g.aestronglyMeasurable,
    ← TauCeti.Probability.betaMeasure_map_one_sub b b,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by dsimp only [g]; fun_prop)),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hb hb, smul_eq_mul]
  let F : ℝ → ℝ := fun u ↦
    2 * (u ^ ((n : ℝ) / 2 - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1) /
      ((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2))
  have hcongr : ∫ u in Ioo (0 : ℝ) 1,
      (u ^ (b - 1) * (1 - u) ^ (b - 1)) • g (-1 + 2 * (1 - u)) =
      ∫ u in Ioo (0 : ℝ) 1, F u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp only [g, F]
    have h1 : 1 - (-1 + 2 * (1 - u)) ^ 2 = 4 * (u * (1 - u)) := by ring
    have h2 : 1 + r ^ 2 - 2 * r * (-1 + 2 * (1 - u)) = (1 - r) ^ 2 + 4 * r * u := by ring
    have hsqrt : Real.sqrt (4 * (u * (1 - u))) = 2 * (u ^ (1 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hu.1.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hu_pow : u ^ (b - 1) * u ^ (1 / 2 : ℝ) = u ^ ((n : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hu.1]
      congr 1; dsimp only [b]; ring
    have h1mu_pow : (1 - u) ^ (b - 1) * (1 - u) ^ (1 / 2 : ℝ) = (1 - u) ^ ((n : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add (sub_pos.mpr hu.2)]
      congr 1; dsimp only [b]; ring
    rw [h1, h2, hsqrt, smul_eq_mul]
    calc (u ^ (b - 1) * (1 - u) ^ (b - 1)) *
          (2 * (u ^ (1 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ)) /
            ((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2))
        = 2 * ((u ^ (b - 1) * u ^ (1 / 2 : ℝ)) * ((1 - u) ^ (b - 1) * (1 - u) ^ (1 / 2 : ℝ)) /
            ((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2)) := by ring
      _ = 2 * (u ^ ((n : ℝ) / 2 - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1) /
            ((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2)) := by rw [hu_pow, h1mu_pow]
  rw [hcongr]
  have hn_half_ge : (0 : ℝ) ≤ (n : ℝ) / 2 - 1 := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1) := by
    have hbase := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hb⟩).const_mul
      (2 * (((1 - r) ^ 2) ^ ((n : ℝ) / 2))⁻¹)
    refine hbase.mono' (Measurable.aestronglyMeasurable (by dsimp only [F]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
    have hF_nn : 0 ≤ F u := by dsimp only [F]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    have hu_le : u ^ ((n : ℝ) / 2 - 1) ≤ u ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu.2.le (by dsimp only [b]; linarith)
    have h1mu_le : (1 - u) ^ ((n : ℝ) / 2 - 1) ≤ (1 - u) ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_ge h1mu (by linarith) (by dsimp only [b]; linarith)
    have hden_ge : (1 - r) ^ 2 ≤ (1 - r) ^ 2 + 4 * r * u := by
      have : 0 ≤ 4 * r * u := by positivity
      linarith
    have hb0 : 0 ≤ u ^ (b - 1) := by positivity
    have hb1 : 0 ≤ (1 - u) ^ (b - 1) := by positivity
    have h1mu_nn : 0 ≤ (1 - u) ^ ((n : ℝ) / 2 - 1) := by positivity
    have hden_inv_nn : 0 ≤ (((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2))⁻¹ := by positivity
    dsimp only [F]
    rw [div_eq_mul_inv]
    calc 2 * (u ^ ((n : ℝ) / 2 - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1) *
          (((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2))⁻¹)
        ≤ 2 * (u ^ (b - 1) * (1 - u) ^ (b - 1) * (((1 - r) ^ 2) ^ ((n : ℝ) / 2))⁻¹) := by
          gcongr
      _ = 2 * (((1 - r) ^ 2) ^ ((n : ℝ) / 2))⁻¹ * (u ^ (b - 1) * (1 - u) ^ (b - 1)) := by
          ring
  have hsub : Ioo ((1 - r) ^ 2) (1 / 2 : ℝ) ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨lt_trans (sq_pos_of_pos h1mr) hu.1, by linarith [hu.2]⟩
  have hmono_set : ∫ u in Ioo ((1 - r) ^ 2) (1 / 2 : ℝ), F u ≤ ∫ u in Ioo (0 : ℝ) 1, F u :=
    setIntegral_mono_set hF_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu0 : 0 < u := hu.1
        have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
        dsimp only [F]
        positivity)
      (Eventually.of_forall hsub)
  have hlower_int :
      (2 * ((1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (5 : ℝ) ^ (-((n : ℝ) / 2)))) *
        Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2) ≤
      ∫ u in Ioo ((1 - r) ^ 2) (1 / 2 : ℝ), F u := by
    rw [← integral_inv_of_pos (sq_pos_of_pos h1mr) (by norm_num : (0 : ℝ) < 1 / 2),
      intervalIntegral.integral_of_le h1mr_sq_lt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    have hinv_int : IntegrableOn
        (fun u : ℝ ↦
          (2 * ((1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (5 : ℝ) ^ (-((n : ℝ) / 2)))) * u⁻¹)
        (Ioo ((1 - r) ^ 2) (1 / 2 : ℝ)) := by
      have hint_inv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume ((1 - r) ^ 2) (1 / 2) :=
        intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by
          rw [Set.uIcc_of_le h1mr_sq_lt.le] at hu
          exact (lt_of_lt_of_le (sq_pos_of_pos h1mr) hu.1).ne') continuousOn_id
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h1mr_sq_lt.le] at hint_inv
      exact hint_inv.const_mul _
    refine setIntegral_mono_on hinv_int (hF_int.mono_set hsub) measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := lt_trans (sq_pos_of_pos h1mr) hu.1
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have h1mu_ge : (1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≤ (1 - u) ^ ((n : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow (by norm_num) (by linarith [hu.2]) hn_half_ge
    have hden_le : (1 - r) ^ 2 + 4 * r * u ≤ 5 * u := by nlinarith [hu.1, hr1]
    have hden_pow : ((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2) ≤
        (5 : ℝ) ^ ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) hu0.le]
      exact Real.rpow_le_rpow (by positivity) hden_le (by positivity)
    have hinv_den : (5 : ℝ) ^ (-((n : ℝ) / 2)) * u ^ (-((n : ℝ) / 2)) ≤
        (((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2))⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg hu0.le, ← mul_inv]
      exact inv_anti₀ (by positivity) hden_pow
    have hupow : u ^ ((n : ℝ) / 2 - 1) * u ^ (-((n : ℝ) / 2)) = u⁻¹ := by
      rw [← Real.rpow_add hu0, show (n : ℝ) / 2 - 1 + -((n : ℝ) / 2) = (-1 : ℝ) by ring,
        Real.rpow_neg_one]
    have hu_nn : 0 ≤ u ^ ((n : ℝ) / 2 - 1) := by positivity
    have h1mu_nn : 0 ≤ (1 - u) ^ ((n : ℝ) / 2 - 1) := by positivity
    dsimp only [F]
    rw [div_eq_mul_inv]
    calc (2 * ((1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (5 : ℝ) ^ (-((n : ℝ) / 2)))) * u⁻¹
        = 2 * (((1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (5 : ℝ) ^ (-((n : ℝ) / 2))) *
            (u ^ ((n : ℝ) / 2 - 1) * u ^ (-((n : ℝ) / 2)))) := by rw [hupow]; ring
      _ = 2 * (u ^ ((n : ℝ) / 2 - 1) * (1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) *
            ((5 : ℝ) ^ (-((n : ℝ) / 2)) * u ^ (-((n : ℝ) / 2)))) := by ring
      _ ≤ 2 * (u ^ ((n : ℝ) / 2 - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1) *
            (((1 - r) ^ 2 + 4 * r * u) ^ ((n : ℝ) / 2))⁻¹) := by gcongr
  calc c₀ * Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2)
      = (1 / ProbabilityTheory.beta b b) *
          ((2 * ((1 / 2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (5 : ℝ) ^ (-((n : ℝ) / 2)))) *
            Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2)) := by dsimp only [c₀]; ring
    _ ≤ (1 / ProbabilityTheory.beta b b) * ∫ u in Ioo ((1 - r) ^ 2) (1 / 2 : ℝ), F u := by gcongr
    _ ≤ (1 / ProbabilityTheory.beta b b) * ∫ u in Ioo (0 : ℝ) 1, F u := by gcongr

/-- **Case `ϑ = 0` (`n ≥ 2`)**: the Euclidean Poisson extension of the `1`-Lipschitz boundary
function `counterexampleBoundaryZero hn` is not Lipschitz on `Metric.ball 0 1`. -/
theorem not_lipschitzOn_invPoissonExtension_zero {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ K : ℝ≥0,
      LipschitzOnWith K (invPoissonExtension 0 (counterexampleBoundaryZero hn))
        (Metric.ball 0 1) := by
  rintro ⟨K, hK_ball⟩
  let φ := counterexampleBoundaryZero hn
  let u := invPoissonExtension 0 φ
  have hφ_cont : Continuous φ := (lipschitzWith_counterexampleBoundaryZero hn).continuous
  have hsol := isInvHarmonicDirichletSol_invPoissonExtension hn (by norm_num : -(1 / 2 : ℝ) < 0)
    hφ_cont
  have hsol_cont :
      ContinuousOn u (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    simpa [closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] using hsol.continuousOn
  have hK_cb : LipschitzOnWith K u (Metric.closedBall 0 1) := by
    simpa [u, φ, closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] using
      hK_ball.closure hsol_cont
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀_sph : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [e₀]
  have he₀_cb : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Metric.sphere_subset_closedBall he₀_sph
  have hu_e₀ : u e₀ = 0 := by
    dsimp only [u]
    rw [invPoissonExtension_eq_on_sphere 0 φ ⟨e₀, he₀_sph⟩]
    simp [φ, e₀, i₀]
  let J : ℝ → ℝ := fun r ↦
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(ζ : EuclideanSpace ℝ (Fin n)) i₁| / ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hJ_le : ∀ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → J r ≤ (K : ℝ) := by
    intro r hr
    have hr_norm : ‖r • e₀‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      simp [e₀]
    have hr_ball : r • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hr_norm]
      exact hr.2
    have hr_cb : r • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.ball_subset_closedBall hr_ball
    have hdist_le := hK_cb.dist_le_mul e₀ he₀_cb (r • e₀) hr_cb
    rw [Real.dist_eq, hu_e₀, zero_sub, abs_neg, dist_eq_norm] at hdist_le
    have hnorm_diff : ‖e₀ - r • e₀‖ = 1 - r := by
      have h1 : e₀ - r • e₀ = (1 - r) • e₀ := by module
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr.2)]
      simp [e₀]
    rw [hnorm_diff] at hdist_le
    have hu_re₀ : u (r • e₀) = (1 - r ^ 2) * J r := by
      dsimp only [u]
      rw [invPoissonExtension_eq_of_mem_ball 0 φ hr_ball, invPoissonIntegral_apply,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      have hc0 : poissonConst n 0 = 1 := by
        have hn_pos : 0 < (n : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [poissonConst_def]
        simp [(Real.Gamma_pos_of_pos hn_pos).ne']
      dsimp only
      rw [invPoissonKernel_apply, hc0, hr_norm]
      simp only [mul_zero, add_zero, Real.rpow_one, one_mul, Real.rpow_natCast, φ,
        counterexampleBoundaryZero_apply]
      ring
    rw [hu_re₀] at hdist_le
    have hJ_nn : 0 ≤ J r := integral_nonneg fun ζ ↦ by positivity
    have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
    have h1pr : 1 ≤ 1 + r := by linarith [hr.1]
    have hprod : (1 - r) * J r ≤ (K : ℝ) * (1 - r) := by
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [hfac, abs_of_nonneg (by positivity)] at hdist_le
      calc (1 - r) * J r = (1 - r) * 1 * J r := by ring
        _ ≤ (1 - r) * (1 + r) * J r := by gcongr
        _ ≤ (K : ℝ) * (1 - r) := hdist_le
    rw [mul_comm (K : ℝ) (1 - r)] at hprod
    exact (mul_le_mul_iff_of_pos_left h1mr).mp hprod
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hsqrt_le : ∀ r : ℝ, r ∈ Ioo (0 : ℝ) 1 →
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.sqrt (1 - ((ζ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) /
          ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ((n - 1 : ℕ) : ℝ) * (K : ℝ) := by
    intro r hr
    have hsum_eq : ((n - 1 : ℕ) : ℝ) * J r =
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k|) /
            ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      have hcard : (Finset.univ.erase i₀).card = n - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      have h1 : ((n - 1 : ℕ) : ℝ) * J r =
          ∑ k ∈ Finset.univ.erase i₀,
            ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              |(ζ : EuclideanSpace ℝ (Fin n)) k| /
                ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
        have hcongr : ∀ k ∈ Finset.univ.erase i₀,
            ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              |(ζ : EuclideanSpace ℝ (Fin n)) k| /
                ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = J r :=
          fun k hk ↦ integral_abs_coord_div_norm_pow_eq hn (Finset.ne_of_mem_erase hk)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [h1, ← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        dsimp only
        rw [Finset.sum_div]
      · intro k _
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        have hne : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := by
          intro ζ h0
          have hζ : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
          have hnorm : ‖r • e₀‖ = 1 := by
            have := sub_eq_zero.mp (norm_eq_zero.mp h0)
            rw [this, hζ]
          have : ‖r • e₀‖ = r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]; simp [e₀]
          linarith [hr.2]
        fun_prop (disch := intro ζ; exact pow_ne_zero n (hne ζ))
    have hdom_int : Integrable
        (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k|) /
            ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      have hne : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := by
        intro ζ h0
        have hζ : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
        have hnorm : ‖r • e₀‖ = 1 := by
          have := sub_eq_zero.mp (norm_eq_zero.mp h0)
          rw [this, hζ]
        have : ‖r • e₀‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]; simp [e₀]
        linarith [hr.2]
      fun_prop (disch := intro ζ; exact pow_ne_zero n (hne ζ))
    have hint_le :
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.sqrt (1 - ((ζ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) /
            ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∑ k ∈ Finset.univ.erase i₀, |(ζ : EuclideanSpace ℝ (Fin n)) k|) /
            ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ n
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ ↦ by positivity) hdom_int ?_
      filter_upwards with ζ
      exact div_le_div_of_nonneg_right (sqrt_one_sub_sq_le_sum_abs_erase hn ζ) (by positivity)
    rw [← hsum_eq] at hint_le
    exact hint_le.trans (mul_le_mul_of_nonneg_left (hJ_le r hr) hn1_pos.le)
  have htend := tendsto_integral_sqrt_one_sub_sq_div_norm_pow_atTop hn
  have hev1 := htend.eventually (Filter.eventually_ge_atTop (((n - 1 : ℕ) : ℝ) * (K : ℝ) + 1))
  have hev2 := Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨r, hr1, hr2⟩ := (hev1.and hev2).exists
  have hcontra : ((n - 1 : ℕ) : ℝ) * (K : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) * (K : ℝ) :=
    hr1.trans (hsqrt_le r hr2)
  linarith

/-! ### 2. Case `-1 / 2 < ϑ < 0`: Radial Derivative Blowup for `φ ≡ 1` -/

/-- Exact hypergeometric formula for the radial Euler derivative `x · ∇(𝒫_ϑ[1])(x)` on `𝔹ⁿ`:
`fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x x =`
`poissonDerivConst n ϑ * ₂F₁(1 - ϑ, n / 2 - ϑ; n / 2 + 1; ‖x‖²) * ‖x‖²`. -/
theorem radial_deriv_invPoissonIntegral_one_eq {n : ℕ} (hn : 2 ≤ n) (ϑ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x x =
      poissonDerivConst n ϑ *
        ordinaryHypergeometric (1 - ϑ) ((n : ℝ) / 2 - ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) *
        ‖x‖ ^ 2 := by
  rw [fderiv_apply_self_eq_sum]
  have hterm : ∀ j : Fin n,
      x j * fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x (EuclideanSpace.single j 1) =
        poissonDerivConst n ϑ *
          ordinaryHypergeometric (1 - ϑ) ((n : ℝ) / 2 - ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) *
          (x j) ^ 2 := by
    intro j
    rw [fderiv_invPoissonIntegral_apply ϑ continuous_const hx (EuclideanSpace.single j 1)]
    simp only [mul_one, integral_fderiv_invPoissonKernel_single hn ϑ hx j]
    ring
  simp_rw [hterm, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

/-- Euler-transformed radial derivative formula:
`fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x x =`
`poissonDerivConst n ϑ * ₂F₁(n / 2 + ϑ, 1 + ϑ; n / 2 + 1; ‖x‖²) * ‖x‖² * (1 - ‖x‖²) ^ (2 * ϑ)`. -/
theorem radial_deriv_invPoissonIntegral_one_eq_euler {n : ℕ} (hn : 2 ≤ n) (ϑ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x x =
      poissonDerivConst n ϑ *
        ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) *
        ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ (2 * ϑ) := by
  have hx_norm : ‖x‖ < 1 := by simpa using hx
  have hx_sq : |‖x‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
  have hc : ∀ k : ℕ, ((n : ℝ) / 2 + 1) + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  rw [radial_deriv_invPoissonIntegral_one_eq hn ϑ hx,
    Real.ordinaryHypergeometric_euler_transform (1 - ϑ) ((n : ℝ) / 2 - ϑ) hc hx_sq]
  have h1 : ((n : ℝ) / 2 + 1) - (1 - ϑ) - ((n : ℝ) / 2 - ϑ) = 2 * ϑ := by ring
  have h2 : ((n : ℝ) / 2 + 1) - (1 - ϑ) = (n : ℝ) / 2 + ϑ := by ring
  have h3 : ((n : ℝ) / 2 + 1) - ((n : ℝ) / 2 - ϑ) = 1 + ϑ := by ring
  rw [h1, h2, h3]
  ring

/-- Exact two-sided boundary blowup asymptotic for the radial Euler derivative of `𝒫_ϑ[1]`: for
`n ≥ 2` and `-1 / 2 < ϑ < 0`, there exist `c > 0` and `C > 0` such that
`c * (1 - ‖x‖²) ^ (2 * ϑ) ≤ fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x x ≤`
`C * (1 - ‖x‖²) ^ (2 * ϑ)` for all `x ∈ Metric.ball 0 1` with `1 / 2 ≤ ‖x‖`. -/
theorem radial_deriv_invPoissonIntegral_one_asymptotic {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ}
    (hϑ1 : -(1 / 2 : ℝ) < ϑ) (hϑ2 : ϑ < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, 1 / 2 ≤ ‖x‖ →
        c * (1 - ‖x‖ ^ 2) ^ (2 * ϑ) ≤
          fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x x ∧
        fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x x ≤
          C * (1 - ‖x‖ ^ 2) ^ (2 * ϑ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_pos : 0 < poissonDerivConst n ϑ := by
    rw [poissonDerivConst_def]
    have hnum1 : 0 < -2 * ϑ := by linarith
    have hnum2 : 0 < (n : ℝ) - 2 - 2 * ϑ := by linarith
    have hpc := poissonConst_pos hn hϑ1
    positivity
  let L_hg : ℝ :=
    Real.Gamma ((n : ℝ) / 2 + 1) * Real.Gamma (-2 * ϑ) /
      (Real.Gamma (1 - ϑ) * Real.Gamma ((n : ℝ) / 2 - ϑ))
  have hL_hg_pos : 0 < L_hg := by
    have h1 : 0 < (n : ℝ) / 2 + 1 := by linarith
    have h2 : 0 < -2 * ϑ := by linarith
    have h3 : 0 < 1 - ϑ := by linarith
    have h4 : 0 < (n : ℝ) / 2 - ϑ := by linarith
    exact div_pos
      (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))
      (mul_pos (Real.Gamma_pos_of_pos h3) (Real.Gamma_pos_of_pos h4))
  have hlim_hg :
      Tendsto (ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1))
        (𝓝[<] 1) (𝓝 L_hg) := by
    have ht := Real.tendsto_ordinaryHypergeometric_one_left
      (a := (n : ℝ) / 2 + ϑ) (b := 1 + ϑ) (c := (n : ℝ) / 2 + 1)
      (fun k ↦ by positivity) (by linarith)
    convert ht using 2
    dsimp only [L_hg]
    rw [show ((n : ℝ) / 2 + 1) - ((n : ℝ) / 2 + ϑ) - (1 + ϑ) = -2 * ϑ by ring,
      show ((n : ℝ) / 2 + 1) - ((n : ℝ) / 2 + ϑ) = 1 - ϑ by ring,
      show ((n : ℝ) / 2 + 1) - (1 + ϑ) = (n : ℝ) / 2 - ϑ by ring]
  have hcoeff_nn : ∀ k : ℕ, 0 ≤
      ordinaryHypergeometricCoefficient ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) k := by
    intro k
    have ha_pos : 0 < (n : ℝ) / 2 + ϑ := by linarith
    have hb_pos : 0 < 1 + ϑ := by linarith
    have hc_pos : 0 < (n : ℝ) / 2 + 1 := by linarith
    have h1 : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) / 2 + ϑ) :=
      ascPochhammer_pos k _ ha_pos
    have h2 : 0 < (ascPochhammer ℝ k).eval (1 + ϑ) :=
      ascPochhammer_pos k _ hb_pos
    have h3 : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) / 2 + 1) :=
      ascPochhammer_pos k _ hc_pos
    simp only [ordinaryHypergeometricCoefficient]
    positivity
  refine ⟨poissonDerivConst n ϑ * (1 / 4), poissonDerivConst n ϑ * L_hg,
    by positivity, by positivity, fun x hx hx_ge ↦ ?_⟩
  have hx_norm : ‖x‖ < 1 := by simpa using hx
  have hx_sq_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have hx_sq_lt : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hx_sq_le : ‖x‖ ^ 2 ≤ 1 := hx_sq_lt.le
  have hx_sq_ge : (1 / 4 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
  have h1mx_pos : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq_lt
  have hhg_ge : 1 ≤
      ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) := by
    have hsum := hasSum_ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1)
      (z := ‖x‖ ^ 2) (by rwa [Real.norm_eq_abs, abs_of_nonneg hx_sq_nn])
    have h0 := hsum.summable.le_tsum 0
      (fun k _ ↦ mul_nonneg (hcoeff_nn k) (pow_nonneg hx_sq_nn k))
    rw [hsum.tsum_eq] at h0
    simpa [ordinaryHypergeometricCoefficient] using h0
  have hhg_le :
      ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) ≤ L_hg := by
    have hsum_x := hasSum_ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1)
      (z := ‖x‖ ^ 2) (by rwa [Real.norm_eq_abs, abs_of_nonneg hx_sq_nn])
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 1,
        ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) ≤
          ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) t := by
      filter_upwards [Ico_mem_nhdsLT hx_sq_lt] with t ht
      have ht_nn : 0 ≤ t := hx_sq_nn.trans ht.1
      have hsum_t := hasSum_ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1)
        (z := t) (by rw [Real.norm_eq_abs, abs_of_nonneg ht_nn]; exact ht.2)
      rw [← hsum_x.tsum_eq, ← hsum_t.tsum_eq]
      exact Summable.tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_sq_nn ht.1 k) (hcoeff_nn k))
        hsum_x.summable hsum_t.summable
    exact ge_of_tendsto hlim_hg hev
  rw [radial_deriv_invPoissonIntegral_one_eq_euler hn ϑ hx]
  refine ⟨?_, ?_⟩
  · calc (poissonDerivConst n ϑ * (1 / 4)) * (1 - ‖x‖ ^ 2) ^ (2 * ϑ)
        = poissonDerivConst n ϑ * 1 * (1 / 4) * (1 - ‖x‖ ^ 2) ^ (2 * ϑ) := by ring
      _ ≤ poissonDerivConst n ϑ *
            ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) *
            ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ (2 * ϑ) := by
          gcongr
  · calc poissonDerivConst n ϑ *
          ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) *
          ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ (2 * ϑ)
        ≤ poissonDerivConst n ϑ * L_hg * 1 * (1 - ‖x‖ ^ 2) ^ (2 * ϑ) := by
          have hhg_nn : 0 ≤
              ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) :=
            by linarith
          gcongr
      _ = (poissonDerivConst n ϑ * L_hg) * (1 - ‖x‖ ^ 2) ^ (2 * ϑ) := by ring

/-- **Case `-1 / 2 < ϑ < 0`**: the `Δ_ϑ`-Poisson extension of the constant boundary function `1`
is not Lipschitz on `Metric.ball 0 1`. -/
theorem not_lipschitzOn_invPoissonExtension_one_of_neg {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ}
    (hϑ1 : -(1 / 2 : ℝ) < ϑ) (hϑ2 : ϑ < 0) :
    ¬ ∃ K : ℝ≥0,
      LipschitzOnWith K (invPoissonExtension ϑ (fun _ ↦ 1))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rintro ⟨K, hK⟩
  obtain ⟨c, _, hc_pos, _, hasymp⟩ := radial_deriv_invPoissonIntegral_one_asymptotic hn hϑ1 hϑ2
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hbound : ∀ r : ℝ, r ∈ Ioo (1 / 2 : ℝ) 1 → c * (1 - r ^ 2) ^ (2 * ϑ) ≤ (K : ℝ) := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hx_norm : ‖r • e₀‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, he₀, mul_one]
    have hx_ball : r • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hx_norm]
      exact hr.2
    have hdiff_at : DifferentiableAt ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀) :=
      ((contDiffOn_invPoissonIntegral ϑ continuous_const).differentiableOn two_ne_zero
        (r • e₀) hx_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)
    have hderiv_le : ‖fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀)‖ ≤ (K : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
      have hline : HasDerivAt (fun t : ℝ ↦ invPoissonIntegral ϑ (fun _ ↦ 1) (r • e₀ + t • v))
          (fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀) v) 0 := by
        have h1 : HasFDerivAt (invPoissonIntegral ϑ (fun _ ↦ 1))
            (fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀)) (r • e₀ + (0 : ℝ) • v) := by
          simpa using hdiff_at.hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ r • e₀ + t • v) ((1 : ℝ) • v) 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (r • e₀)
        simpa [Function.comp_def] using h1.comp_hasDerivAt (0 : ℝ) h2
      have hball_nhds :
          ∀ᶠ t : ℝ in 𝓝 0, r • e₀ + t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (Metric.isOpen_ball.mem_nhds (by simpa using hx_ball))
      have h_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
          ‖t⁻¹ • (invPoissonIntegral ϑ (fun _ ↦ 1) (r • e₀ + (0 + t) • v) -
            invPoissonIntegral ϑ (fun _ ↦ 1) (r • e₀ + (0 : ℝ) • v))‖ ≤
            (K : ℝ) * ‖v‖ := by
        filter_upwards [eventually_mem_nhdsWithin, hball_nhds.filter_mono nhdsWithin_le_nhds] with
          t ht0 ht_ball
        have ht_ball' : r • e₀ + t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := ht_ball
        have hlip := hK.dist_le_mul _ ht_ball' _ hx_ball
        rw [invPoissonExtension_eq_of_mem_ball ϑ _ ht_ball',
          invPoissonExtension_eq_of_mem_ball ϑ _ hx_ball, dist_eq_norm, dist_eq_norm,
          add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
        rw [zero_add, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
          inv_mul_eq_div]
        have ht_pos : 0 < |t| := abs_pos.mpr ht0
        calc |invPoissonIntegral ϑ (fun _ ↦ 1) (r • e₀ + t • v) -
                invPoissonIntegral ϑ (fun _ ↦ 1) (r • e₀)| / |t|
            ≤ ((K : ℝ) * (|t| * ‖v‖)) / |t| := div_le_div_of_nonneg_right hlip ht_pos.le
          _ = (K : ℝ) * ‖v‖ := by
              rw [mul_left_comm (K : ℝ) |t| ‖v‖, mul_div_cancel_left₀ _ ht_pos.ne']
      exact le_of_tendsto hline.tendsto_slope_zero.norm h_ev
    have hrad_le : |fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀) (r • e₀)| ≤ (K : ℝ) := by
      calc |fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀) (r • e₀)|
          = ‖fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀) (r • e₀)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) (r • e₀)‖ * ‖r • e₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K : ℝ) * 1 := by
            rw [hx_norm]
            gcongr
            exact hr.2.le
        _ = (K : ℝ) := mul_one _
    have hasymp_r := (hasymp (r • e₀) hx_ball (by rw [hx_norm]; exact hr.1.le)).1
    rw [hx_norm] at hasymp_r
    exact (hasymp_r.trans (le_abs_self _)).trans hrad_le
  have htend_pow : Tendsto (fun r : ℝ ↦ c * (1 - r ^ 2) ^ (2 * ϑ)) (𝓝[<] (1 : ℝ)) atTop := by
    have h1mr2_pos : ∀ r : ℝ, r ∈ Ioo (-1 : ℝ) 1 → 0 < 1 - r ^ 2 := fun r hr ↦ by
      have : 0 < (1 - r) * (1 + r) := mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1])
      linarith
    have h1mr2_zero : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝 (1 : ℝ)) (𝓝 (1 - 1 ^ 2)) :=
          (continuous_const.sub (continuous_id.pow 2)).continuousAt
        simpa using h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
        exact h1mr2_pos r hr
    have hrpow_top : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) ^ (2 * ϑ)) (𝓝[<] (1 : ℝ)) atTop := by
      have h1 := tendsto_rpow_atTop (by linarith : 0 < -(2 * ϑ))
      have h2 := h1.comp tendsto_inv_nhdsGT_zero
      refine (h2.comp h1mr2_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
      dsimp only [Function.comp_apply]
      have hpos : 0 < 1 - r ^ 2 := h1mr2_pos r hr
      rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_neg]
    exact hrpow_top.const_mul_atTop hc_pos
  have hev1 := htend_pow.eventually (Filter.eventually_ge_atTop ((K : ℝ) + 1))
  have hev2 := Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨r, hr1, hr2⟩ := (hev1.and hev2).exists
  have hle := hbound r hr2
  linarith

/-! ### 3. Explicit Three-Dimensional Evaluation and Counterexample Existence (`ϑ ≤ 0`) -/

/-- Explicit closed-form radial evaluation in dimension `3`: for `-(1 / 2 : ℝ) < ϑ` and
`x ∈ Metric.ball 0 1` with `x ≠ 0`,
`𝒫_ϑ[1](x) = 2 ^ (-1 - 2 * ϑ) * (((1 + ‖x‖) ^ (1 + 2 * ϑ) - (1 - ‖x‖) ^ (1 + 2 * ϑ)) / ‖x‖)`. -/
theorem invPoissonIntegral_one_fin_three_of_ne_zero {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    invPoissonIntegral ϑ (fun _ ↦ 1) x =
      (2 : ℝ) ^ (-1 - 2 * ϑ) *
        (((1 + ‖x‖) ^ (1 + 2 * ϑ) - (1 - ‖x‖) ^ (1 + 2 * ϑ)) / ‖x‖) := by
  have hx_norm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hx_norm_lt : |‖x‖| < 1 := by
    rw [abs_of_nonneg (norm_nonneg x)]
    simpa using hx
  rw [invPoissonIntegral_apply]
  simp only [mul_one, integral_invPoissonKernel (by decide : 2 ≤ 3) ϑ hx]
  rw [poissonConst_def,
    show ((3 : ℕ) : ℝ) / 2 - 1 - ϑ = 1 / 2 - ϑ by norm_num,
    show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num]
  exact Real.gamma_ratio_mul_ordinaryHypergeometric_three_halves hϑ hx_norm_ne hx_norm_lt

/-- **Non-Lipschitz counterexamples for `-1 / 2 < ϑ ≤ 0`**: for every `n ≥ 2` and
`-(1 / 2 : ℝ) < ϑ ≤ 0`, there exist a Lipschitz boundary function `φ : 𝕊ⁿ⁻¹ → ℝ` and a
classical `Δ_ϑ`-Dirichlet solution `u` with boundary data `φ` such that `u` is not Lipschitz on
`Metric.ball 0 1`. -/
theorem exists_lipschitz_not_lipschitz_sol_of_le_zero {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ}
    (hϑ1 : -(1 / 2 : ℝ) < ϑ) (hϑ2 : ϑ ≤ 0) :
    ∃ (L : ℝ≥0) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith L φ ∧ IsInvHarmonicDirichletSol ϑ φ u ∧
        ¬ ∃ K : ℝ≥0, LipschitzOnWith K u (Metric.ball 0 1) := by
  rcases eq_or_lt_of_le hϑ2 with rfl | hϑ_neg
  · refine ⟨1, counterexampleBoundaryZero hn,
      invPoissonExtension 0 (counterexampleBoundaryZero hn),
      lipschitzWith_counterexampleBoundaryZero hn,
      isInvHarmonicDirichletSol_invPoissonExtension hn hϑ1
        (lipschitzWith_counterexampleBoundaryZero hn).continuous,
      not_lipschitzOn_invPoissonExtension_zero hn⟩
  · refine ⟨0, fun _ ↦ 1, invPoissonExtension ϑ (fun _ ↦ 1),
      LipschitzWith.const 1,
      isInvHarmonicDirichletSol_invPoissonExtension hn hϑ1 continuous_const,
      not_lipschitzOn_invPoissonExtension_one_of_neg hn hϑ1 hϑ_neg⟩

/-- Non-Lipschitz counterexample existence on the closed unit ball `Metric.closedBall 0 1` for
`n ≥ 2` and `-(1 / 2 : ℝ) < ϑ ≤ 0`. -/
theorem exists_lipschitz_not_lipschitz_closedBall_sol_of_le_zero {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ}
    (hϑ1 : -(1 / 2 : ℝ) < ϑ) (hϑ2 : ϑ ≤ 0) :
    ∃ (L : ℝ≥0) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith L φ ∧ IsInvHarmonicDirichletSol ϑ φ u ∧
        ¬ ∃ K : ℝ≥0, LipschitzOnWith K u (Metric.closedBall 0 1) := by
  obtain ⟨L, φ, u, hφ, hu, hnot⟩ := exists_lipschitz_not_lipschitz_sol_of_le_zero hn hϑ1 hϑ2
  exact ⟨L, φ, u, hφ, hu, fun ⟨K, hK⟩ ↦ hnot ⟨K, hK.mono Metric.ball_subset_closedBall⟩⟩

end Papers.arxiv_2304_07760
