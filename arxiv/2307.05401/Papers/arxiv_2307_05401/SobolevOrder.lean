module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Ordering of Sharp Negative-Exponent Sobolev Inequalities on `Sⁿ`

For a positive continuous function `φ` on the unit round sphere
`Sⁿ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` equipped with its Riemannian volume
measure `μ = TauCeti.riemannianVolume (𝓡 n) Sⁿ` of total volume
`|Sⁿ| = TauCeti.roundSphereVolume n`, this module formalizes the Hölder and Jensen comparisons among
the negative-exponent Sobolev inequalities of order `2m = n + 1` (for odd `n ≥ 3`) and their
limiting logarithmic form:

1. **Hölder and Jensen comparison inequalities on `Sⁿ`**:
   - subcritical-to-critical Hölder comparison `rpow_integral_le_critical_of_Ioo` for
     `1 < β < 2n + 1`;
   - Jensen lower bound `exp_neg_two_avg_log_le_rpow` for `γ > 0`;
   - Jensen upper bound `rpow_avg_le_exp_neg_two_avg_log` for `α < 1`;
   - direct Hölder comparison `rpow_direct_comparison` between `α < 1` and `1 < β`.
2. **Sign of the GJMS constant and the implication chain**:
   - `gamma_ratio_neg_of_odd_half_succ`: `Γ(n / 2 + m) / Γ(n / 2 - m) < 0` for odd `n ≥ 3` and
     `m = (n + 1) / 2`;
   - `SobolevIneqAt` and `LogSobolevIneqAt`: the family of sharp Sobolev inequalities at exponent
     `α` and the limiting logarithmic inequality for any energy value `E : ℝ`;
   - the full implication chain `sobolevIneqAt_of_critical`, `logSobolevIneqAt_of_sobolevIneqAt`,
     `sobolevIneqAt_of_logSobolevIneqAt`, and the direct bridge `sobolevIneqAt_of_beta_direct`,
     valid for every `E : ℝ` (automatically handling both `E < 0` and `0 ≤ E`);
   - exact equality for positive constant functions (`sobolevIneqAt_const_eq`,
     `logSobolevIneqAt_const_eq`);
   - concrete counterexamples `sSobolev_limit_two_counterexample` and
     `sSobolev_limit_three_counterexample` on `S³` for the `γ ∈ ℝ` range claim.

## Main declarations

* `Papers.«arxiv-2307.05401».rpow_integral_le_critical_of_Ioo`
* `Papers.«arxiv-2307.05401».exp_neg_two_avg_log_le_rpow`
* `Papers.«arxiv-2307.05401».rpow_avg_le_exp_neg_two_avg_log`
* `Papers.«arxiv-2307.05401».rpow_direct_comparison`
* `Papers.«arxiv-2307.05401».gamma_ratio_neg_of_odd_half_succ`
* `Papers.«arxiv-2307.05401».SobolevIneqAt`, `Papers.«arxiv-2307.05401».sobolevIneqAt_iff`,
  `Papers.«arxiv-2307.05401».LogSobolevIneqAt`, `Papers.«arxiv-2307.05401».logSobolevIneqAt_iff`
* `Papers.«arxiv-2307.05401».sobolevIneqAt_of_critical`,
  `Papers.«arxiv-2307.05401».logSobolevIneqAt_of_sobolevIneqAt`,
  `Papers.«arxiv-2307.05401».sobolevIneqAt_of_logSobolevIneqAt`,
  `Papers.«arxiv-2307.05401».sobolevIneqAt_of_beta_direct`
* `Papers.«arxiv-2307.05401».sobolevIneqAt_const_eq`,
  `Papers.«arxiv-2307.05401».logSobolevIneqAt_const_eq`
* `Papers.«arxiv-2307.05401».sSobolev_limit_two_counterexample`,
  `Papers.«arxiv-2307.05401».sSobolev_limit_three_counterexample`

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* `\label{eq-Sobolev}`: `Papers.«arxiv-2307.05401».SobolevIneqAt`.
* `\label{eq-sSobolev-limit}`, `\label{cor-SS-limit}`:
  `Papers.«arxiv-2307.05401».LogSobolevIneqAt`,
  `Papers.«arxiv-2307.05401».logSobolevIneqAt_const_eq`.
* `\label{prop-order}`: `Papers.«arxiv-2307.05401».sobolevIneqAt_of_critical`,
  `Papers.«arxiv-2307.05401».logSobolevIneqAt_of_sobolevIneqAt`,
  `Papers.«arxiv-2307.05401».sobolevIneqAt_of_logSobolevIneqAt`, together with the direct comparison
  `Papers.«arxiv-2307.05401».sobolevIneqAt_of_beta_direct` and the underlying Hölder/Jensen bounds
  `Papers.«arxiv-2307.05401».rpow_integral_le_critical_of_Ioo`,
  `Papers.«arxiv-2307.05401».exp_neg_two_avg_log_le_rpow`,
  `Papers.«arxiv-2307.05401».rpow_avg_le_exp_neg_two_avg_log`, and
  `Papers.«arxiv-2307.05401».rpow_direct_comparison`.

## Formalization notes

In `main.tex` (`arXiv:2307.05401`, proof of `\label{prop-order}`),
`\label{eq-sSobolev-limit-2}` and `\label{eq-sSobolev-limit-3}` are stated "for any
`\gamma \in \mathbb{R}`". Raising Jensen's inequality to the power `2 / \gamma` reverses the
inequality for `\gamma < 0` whenever Jensen's inequality is strict (and divides by `0` at
`\gamma = 0`). The repaired inequalities (`exp_neg_two_avg_log_le_rpow` and
`rpow_avg_le_exp_neg_two_avg_log`) require `\gamma > 0`, which holds in both intended applications
(`\gamma = \beta - 1 > 0` and `\gamma = 1 - \alpha > 0`), and `sSobolev_limit_two_counterexample`
and `sSobolev_limit_three_counterexample` exhibit smooth positive counterexamples on `S³` for
`\gamma = -1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private Helpers for Sphere Integrals -/

private lemma integral_rpow_pos {n : ℕ}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) (s : ℝ) :
    0 < ∫ x, (φ x) ^ s ∂riemannianVolume (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let μ := riemannianVolume (𝓡 n) S
  have : Nonempty S :=
    ⟨⟨EuclideanSpace.single 0 1, by simp [S]⟩⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hcont : Continuous (fun x : S ↦ (φ x) ^ s) :=
    hφ_cont.rpow_const fun x ↦ Or.inl (hφ_pos x).ne'
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hm_pos : 0 < (φ x₀) ^ s := Real.rpow_pos_of_pos (hφ_pos x₀) s
  have hint : Integrable (fun x : S ↦ (φ x) ^ s) μ := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hconst_le : ∫ _ : S, (φ x₀) ^ s ∂μ ≤ ∫ x : S, (φ x) ^ s ∂μ :=
    integral_mono (integrable_const _) hint fun x ↦ hx₀ (mem_univ x)
  have hvol : 0 < roundSphereVolume n := roundSphereVolume_pos n
  have hconst_eq : ∫ _ : S, (φ x₀) ^ s ∂μ = roundSphereVolume n * (φ x₀) ^ s := by
    rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
      riemannianTotalVolume_sphere_eq_roundSphereVolume]
  rw [hconst_eq] at hconst_le
  exact lt_of_lt_of_le (mul_pos hvol hm_pos) hconst_le

private lemma memLp_rpow_of_continuous_pos {n : ℕ}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) (s : ℝ) (p : ENNReal) :
    MemLp (fun x ↦ (φ x) ^ s) p
      (riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let μ := riemannianVolume (𝓡 n) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hcont : Continuous (fun x : S ↦ (φ x) ^ s) :=
    hφ_cont.rpow_const fun x ↦ Or.inl (hφ_pos x).ne'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C (.of_forall fun x ↦ hC x (mem_univ x))

private lemma exp_avg_log_le_avg_rpow {n : ℕ}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) (c : ℝ) :
    Real.exp ((c / roundSphereVolume n) *
        ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≤
      (roundSphereVolume n)⁻¹ *
        ∫ x, (φ x) ^ c ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let μ := riemannianVolume (𝓡 n) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
  let ν : Measure S := ENNReal.ofReal (roundSphereVolume n)⁻¹ • μ
  have : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, riemannianVolume_sphere_univ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le),
      inv_mul_cancel₀ hvol_pos.ne', ENNReal.ofReal_one]⟩
  have hlog_cont : Continuous (fun x : S ↦ c * Real.log (φ x)) :=
    continuous_const.mul (hφ_cont.log fun x ↦ (hφ_pos x).ne')
  have hexp_cont : Continuous (Real.exp ∘ fun x : S ↦ c * Real.log (φ x)) :=
    Real.continuous_exp.comp hlog_cont
  have hlog_int : Integrable (fun x : S ↦ c * Real.log (φ x)) ν :=
    hlog_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_int : Integrable (Real.exp ∘ fun x : S ↦ c * Real.log (φ x)) ν :=
    hexp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjensen := convexOn_exp.map_integral_le (μ := ν)
    Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) hlog_int hexp_int
  have hsmul : ∀ f : S → ℝ,
      ∫ x : S, f x ∂ν = (roundSphereVolume n)⁻¹ * ∫ x : S, f x ∂μ := fun f ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hvol_pos.le), smul_eq_mul]
  have hlhs : ∫ x : S, c * Real.log (φ x) ∂ν =
      (c / roundSphereVolume n) * ∫ x : S, Real.log (φ x) ∂μ := by
    rw [integral_const_mul, hsmul]
    ring
  have hrhs : ∫ x : S, Real.exp (c * Real.log (φ x)) ∂ν =
      (roundSphereVolume n)⁻¹ * ∫ x : S, (φ x) ^ c ∂μ := by
    rw [hsmul]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_comm, Real.rpow_def_of_pos (hφ_pos x)]
  simpa only [hlhs, hrhs] using hjensen

/-! ### Section 1: Core Hölder and Jensen Inequalities on `Sⁿ` -/

/-- **Subcritical-to-critical Hölder comparison on `Sⁿ`.** For `1 ≤ n`, `1 < β < 2n + 1`, and a
positive continuous function `φ` on `Sⁿ`,
`(∫ φ^(1 - β) dμ)^(2 / (β - 1)) ≤ |Sⁿ|^((2n + 1 - β) / (n (β - 1))) * (∫ φ^(-2n) dμ)^(1 / n)`. -/
theorem rpow_integral_le_critical_of_Ioo {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ1 : 1 < β) (hβ2 : β < 2 * n + 1)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) :
    (∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (β - 1)) ≤
      (roundSphereVolume n) ^ ((2 * (n : ℝ) + 1 - β) / ((n : ℝ) * (β - 1))) *
        (∫ x, (φ x) ^ (-(2 * (n : ℝ))) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (1 / (n : ℝ)) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let μ := riemannianVolume (𝓡 n) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hβ1_pos : 0 < β - 1 := by linarith
  have hdiff_pos : 0 < 2 * (n : ℝ) + 1 - β := by linarith
  set p : ℝ := (2 * (n : ℝ)) / (β - 1)
  set q : ℝ := (2 * (n : ℝ)) / (2 * (n : ℝ) + 1 - β)
  have hp_gt : 1 < p := by
    rw [one_lt_div hβ1_pos]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp only [p, q]
    field_simp
    ring
  have hf_mem : MemLp (fun x : S ↦ (φ x) ^ (1 - β)) (ENNReal.ofReal p) μ :=
    memLp_rpow_of_continuous_pos hφ_cont hφ_pos (1 - β) (ENNReal.ofReal p)
  have hg_mem : MemLp (fun _ : S ↦ (1 : ℝ)) (ENNReal.ofReal q) μ :=
    memLp_const 1
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall fun x : S ↦ (Real.rpow_pos_of_pos (hφ_pos x) (1 - β)).le)
    (.of_forall fun _ : S ↦ zero_le_one) hf_mem hg_mem
  have hL : ∫ x : S, (φ x) ^ (1 - β) * 1 ∂μ = ∫ x : S, (φ x) ^ (1 - β) ∂μ := by
    simp only [mul_one]
  have hR1 : ∫ x : S, ((φ x) ^ (1 - β)) ^ p ∂μ = ∫ x : S, (φ x) ^ (-(2 * (n : ℝ))) ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (hφ_pos x).le]
    congr 1
    dsimp only [p]
    field_simp
    ring
  have hR2 : ∫ _ : S, (1 : ℝ) ^ q ∂μ = roundSphereVolume n := by
    simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one]
    rw [← riemannianTotalVolume_def, riemannianTotalVolume_sphere_eq_roundSphereVolume]
  rw [hL, hR1, hR2] at hholder
  have hbase_nn : 0 ≤ ∫ x : S, (φ x) ^ (1 - β) ∂μ :=
    (integral_rpow_pos hφ_cont hφ_pos (1 - β)).le
  have hpow := Real.rpow_le_rpow hbase_nn hholder (show 0 ≤ 2 / (β - 1) by positivity)
  have hvol_nn : 0 ≤ roundSphereVolume n := (roundSphereVolume_pos n).le
  have hcrit_nn : 0 ≤ ∫ x : S, (φ x) ^ (-(2 * (n : ℝ))) ∂μ :=
    (integral_rpow_pos hφ_cont hφ_pos (-(2 * (n : ℝ)))).le
  rw [Real.mul_rpow (Real.rpow_nonneg hcrit_nn _) (Real.rpow_nonneg hvol_nn _),
    ← Real.rpow_mul hcrit_nn, ← Real.rpow_mul hvol_nn, mul_comm] at hpow
  have hexp1 : 1 / q * (2 / (β - 1)) = (2 * (n : ℝ) + 1 - β) / ((n : ℝ) * (β - 1)) := by
    dsimp only [q]; field_simp
  have hexp2 : 1 / p * (2 / (β - 1)) = 1 / (n : ℝ) := by
    dsimp only [p]; field_simp
  simpa only [hexp1, hexp2] using hpow

/-- **Jensen lower bound from negative-exponent integrals on `Sⁿ`.** For `0 < γ` and a
positive continuous function `φ` on `Sⁿ`,
`exp (-(2 / |Sⁿ|) ∫ log φ dμ) ≤ (|Sⁿ|⁻¹ ∫ φ^(-γ) dμ)^(2 / γ)`. -/
theorem exp_neg_two_avg_log_le_rpow {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) :
    Real.exp (-(2 / roundSphereVolume n) *
        ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≤
      ((roundSphereVolume n)⁻¹ *
        ∫ x, (φ x) ^ (-γ) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / γ) := by
  have hj := exp_avg_log_le_avg_rpow hφ_cont hφ_pos (-γ)
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hj (show 0 ≤ 2 / γ by positivity)
  rw [← Real.exp_mul] at hpow
  have hexp : (-γ / roundSphereVolume n *
      ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * (2 / γ) =
      -(2 / roundSphereVolume n) *
        ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hvol_ne : roundSphereVolume n ≠ 0 := (roundSphereVolume_pos n).ne'
    field_simp
  simpa only [hexp] using hpow

/-- **Jensen upper bound for positive-exponent integrals on `Sⁿ`.** For `α < 1` and a
positive continuous function `φ` on `Sⁿ`,
`(|Sⁿ|⁻¹ ∫ φ^(1 - α) dμ)^(2 / (α - 1)) ≤ exp (-(2 / |Sⁿ|) ∫ log φ dμ)`. -/
theorem rpow_avg_le_exp_neg_two_avg_log {n : ℕ} {α : ℝ} (hα : α < 1)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) :
    ((roundSphereVolume n)⁻¹ *
        ∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) ≤
      Real.exp (-(2 / roundSphereVolume n) *
        ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have hγ : 0 < 1 - α := by linarith
  have hj := exp_avg_log_le_avg_rpow hφ_cont hφ_pos (1 - α)
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hj (show 0 ≤ 2 / (1 - α) by positivity)
  rw [← Real.exp_mul] at hpow
  have hexp : ((1 - α) / roundSphereVolume n *
      ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * (2 / (1 - α)) =
      (2 / roundSphereVolume n) *
        ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    have hγ_ne : 1 - α ≠ 0 := hγ.ne'
    have hvol_ne : roundSphereVolume n ≠ 0 := (roundSphereVolume_pos n).ne'
    field_simp
  rw [hexp] at hpow
  have hinv := inv_anti₀ (Real.exp_pos _) hpow
  rw [← Real.exp_neg, ← Real.rpow_neg
    (mul_nonneg (inv_nonneg.mpr (roundSphereVolume_pos n).le)
      (integral_rpow_pos hφ_cont hφ_pos (1 - α)).le)] at hinv
  have heq_neg : -(2 / (1 - α)) = 2 / (α - 1) := by
    have h1 : 1 - α ≠ 0 := by linarith
    have h2 : α - 1 ≠ 0 := by linarith
    field_simp
    ring
  have heq_mul : -((2 / roundSphereVolume n) *
      ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
      -(2 / roundSphereVolume n) *
        ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by ring
  simpa only [heq_neg, heq_mul] using hinv

/-- **Direct Hölder comparison across `α < 1 < β` on `Sⁿ`.** For `α < 1`, `1 < β`, and a
positive continuous function `φ` on `Sⁿ`,
`(∫ φ^(1 - α) dμ)^(1 / (α - 1)) ≤`
`|Sⁿ|^((α - β) / ((β - 1)(1 - α))) * (∫ φ^(1 - β) dμ)^(1 / (β - 1))`. -/
theorem rpow_direct_comparison {n : ℕ} {α β : ℝ} (hα : α < 1) (hβ : 1 < β)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) :
    (∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (1 / (α - 1)) ≤
      (roundSphereVolume n) ^ ((α - β) / ((β - 1) * (1 - α))) *
        (∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (1 / (β - 1)) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let μ := riemannianVolume (𝓡 n) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hvol_eq : riemannianTotalVolume (𝓡 n) S = roundSphereVolume n :=
    riemannianTotalVolume_sphere_eq_roundSphereVolume
  have h1α_pos : 0 < 1 - α := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hβα_pos : 0 < β - α := by linarith
  set p : ℝ := (β - α) / (β - 1)
  set q : ℝ := (β - α) / (1 - α)
  set s : ℝ := (1 - α) * (β - 1) / (β - α)
  have hp_gt : 1 < p := by
    rw [one_lt_div hβ1_pos]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp only [p, q]
    field_simp
    ring
  have hf_mem : MemLp (fun x : S ↦ (φ x) ^ s) (ENNReal.ofReal p) μ :=
    memLp_rpow_of_continuous_pos hφ_cont hφ_pos s (ENNReal.ofReal p)
  have hg_mem : MemLp (fun x : S ↦ (φ x) ^ (-s)) (ENNReal.ofReal q) μ :=
    memLp_rpow_of_continuous_pos hφ_cont hφ_pos (-s) (ENNReal.ofReal q)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall fun x : S ↦ (Real.rpow_pos_of_pos (hφ_pos x) s).le)
    (.of_forall fun x : S ↦ (Real.rpow_pos_of_pos (hφ_pos x) (-s)).le) hf_mem hg_mem
  have hL : ∫ x : S, (φ x) ^ s * (φ x) ^ (-s) ∂μ = roundSphereVolume n := by
    have hcongr : ∫ x : S, (φ x) ^ s * (φ x) ^ (-s) ∂μ = ∫ _ : S, (1 : ℝ) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Real.rpow_add (hφ_pos x), add_neg_cancel, Real.rpow_zero]
    rw [hcongr, integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def, hvol_eq]
  have hR1 : ∫ x : S, ((φ x) ^ s) ^ p ∂μ = ∫ x : S, (φ x) ^ (1 - α) ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (hφ_pos x).le]
    congr 1
    dsimp only [s, p]
    field_simp
  have hR2 : ∫ x : S, ((φ x) ^ (-s)) ^ q ∂μ = ∫ x : S, (φ x) ^ (1 - β) ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (hφ_pos x).le]
    congr 1
    dsimp only [s, q]
    have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
    have hβα_ne : β - α ≠ 0 := hβα_pos.ne'
    field_simp
    ring
  rw [hL, hR1, hR2] at hholder
  set Iα := ∫ x : S, (φ x) ^ (1 - α) ∂μ
  set Iβ := ∫ x : S, (φ x) ^ (1 - β) ∂μ
  have hIα_pos : 0 < Iα := integral_rpow_pos hφ_cont hφ_pos (1 - α)
  have hIβ_pos : 0 < Iβ := integral_rpow_pos hφ_cont hφ_pos (1 - β)
  have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
  have hexp_pos : 0 ≤ (β - α) / ((β - 1) * (1 - α)) := by positivity
  have hpow := Real.rpow_le_rpow hvol_pos.le hholder hexp_pos
  rw [Real.mul_rpow (Real.rpow_nonneg hIα_pos.le _) (Real.rpow_nonneg hIβ_pos.le _),
    ← Real.rpow_mul hIα_pos.le, ← Real.rpow_mul hIβ_pos.le] at hpow
  have hp_exp : 1 / p * ((β - α) / ((β - 1) * (1 - α))) = 1 / (1 - α) := by
    dsimp only [p]; field_simp
  have hq_exp : 1 / q * ((β - α) / ((β - 1) * (1 - α))) = 1 / (β - 1) := by
    dsimp only [q]; field_simp
  rw [hp_exp, hq_exp] at hpow
  have hstep : Iα ^ (1 / (α - 1)) * (roundSphereVolume n) ^ ((β - α) / ((β - 1) * (1 - α))) ≤
      Iβ ^ (1 / (β - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hIα_pos.le (1 / (α - 1)))
    have hα_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne
    have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
    have hcancel : Iα ^ (1 / (α - 1)) * (Iα ^ (1 / (1 - α)) * Iβ ^ (1 / (β - 1))) =
        Iβ ^ (1 / (β - 1)) := by
      rw [← mul_assoc, ← Real.rpow_add hIα_pos,
        show 1 / (α - 1) + 1 / (1 - α) = 0 by field_simp; ring, Real.rpow_zero, one_mul]
    simpa only [hcancel] using hmul
  have hmul2 := mul_le_mul_of_nonneg_left hstep
    (Real.rpow_nonneg hvol_pos.le ((α - β) / ((β - 1) * (1 - α))))
  have hvol_cancel : (roundSphereVolume n) ^ ((α - β) / ((β - 1) * (1 - α))) *
      (Iα ^ (1 / (α - 1)) * (roundSphereVolume n) ^ ((β - α) / ((β - 1) * (1 - α)))) =
      Iα ^ (1 / (α - 1)) := by
    rw [mul_left_comm, ← Real.rpow_add hvol_pos,
      show (α - β) / ((β - 1) * (1 - α)) + (β - α) / ((β - 1) * (1 - α)) = 0 by ring,
      Real.rpow_zero, mul_one]
  simpa only [hvol_cancel] using hmul2

/-! ### Section 2: Sign of the GJMS Constant and Sobolev Inequality Predicates -/

/-- For odd `n ≥ 3` and `m = (n + 1) / 2`, the GJMS constant ratio
`Γ(n / 2 + m) / Γ(n / 2 - m)` is strictly negative. -/
theorem gamma_ratio_neg_of_odd_half_succ {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
      Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ)) < 0 := by
  obtain ⟨k, hk⟩ := hn_odd
  have hm : (n + 1) / 2 = k + 1 := by omega
  have hnum_pos : 0 < Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) := by
    apply Real.Gamma_pos_of_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    positivity
  have hden_eq : (n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by
    rw [hm, hk]
    push_cast
    ring
  have hden_neg : Real.Gamma (-(1 / 2 : ℝ)) < 0 := by
    have hrec : Real.Gamma (-(1 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) :=
      Real.Gamma_add_one (by norm_num)
    have hpos : 0 < Real.Gamma (-(1 / 2 : ℝ) + 1) := by
      apply Real.Gamma_pos_of_pos
      norm_num
    nlinarith
  rw [hden_eq]
  exact div_neg_of_pos_of_neg hnum_pos hden_neg

/-- The sharp negative-exponent Sobolev inequality `\eqref{eq-Sobolev}_\alpha` at exponent `α` for
a function `φ : Sⁿ → ℝ` with associated GJMS energy value `E : ℝ`. -/
def SobolevIneqAt (n : ℕ) (α : ℝ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) (E : ℝ) : Prop :=
  (∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) * E ≥
    (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
      Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
    (roundSphereVolume n) ^ ((α + 1) / (α - 1))

/-- Definitional unfolding of `SobolevIneqAt`. -/
@[simp, grind =]
theorem sobolevIneqAt_iff (n : ℕ) (α : ℝ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) (E : ℝ) :
    SobolevIneqAt n α φ E ↔
      (∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) * E ≥
        (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
        (roundSphereVolume n) ^ ((α + 1) / (α - 1)) :=
  Iff.rfl

/-- The limiting logarithmic Sobolev inequality `\eqref{eq-sSobolev-limit}` (corresponding to
`α = 1`) for a function `φ : Sⁿ → ℝ` with associated GJMS energy value `E : ℝ`. -/
def LogSobolevIneqAt (n : ℕ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) (E : ℝ) : Prop :=
  Real.exp (-(2 / roundSphereVolume n) *
      ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
    ((roundSphereVolume n)⁻¹ * E) ≥
    Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
      Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))

/-- Definitional unfolding of `LogSobolevIneqAt`. -/
@[simp, grind =]
theorem logSobolevIneqAt_iff (n : ℕ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) (E : ℝ) :
    LogSobolevIneqAt n φ E ↔
      Real.exp (-(2 / roundSphereVolume n) *
          ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
            (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
        ((roundSphereVolume n)⁻¹ * E) ≥
        Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ)) :=
  Iff.rfl

/-! ### Section 3: Implication Chain and Direct Comparison -/

private lemma sobolevIneqAt_of_nonneg_energy {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (α : ℝ)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) {E : ℝ} (hE : 0 ≤ E) :
    SobolevIneqAt n α φ E := by
  rw [sobolevIneqAt_iff]
  have hγ_neg := gamma_ratio_neg_of_odd_half_succ hn_odd hn3
  have hvol_pos := roundSphereVolume_pos n
  have hI_nn : 0 ≤ (∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) :=
    Real.rpow_nonneg (integral_rpow_pos hφ_cont hφ_pos (1 - α)).le _
  have hrhs_neg := mul_neg_of_neg_of_pos hγ_neg
    (Real.rpow_pos_of_pos hvol_pos ((α + 1) / (α - 1)))
  exact le_trans hrhs_neg.le (mul_nonneg hI_nn hE)

private lemma logSobolevIneqAt_of_nonneg_energy {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} {E : ℝ} (hE : 0 ≤ E) :
    LogSobolevIneqAt n φ E := by
  rw [logSobolevIneqAt_iff]
  have hγ_neg := gamma_ratio_neg_of_odd_half_succ hn_odd hn3
  have hvol_pos := roundSphereVolume_pos n
  have hlhs_nn : 0 ≤ Real.exp (-(2 / roundSphereVolume n) *
      ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * ((roundSphereVolume n)⁻¹ * E) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr hvol_pos.le) hE)
  exact le_trans hγ_neg.le hlhs_nn

/-- **First implication (`\eqref{eq-Sobolev}_{2n+1} → \eqref{eq-Sobolev}_β`).** For odd `n ≥ 3`,
`1 < β < 2n + 1`, a positive continuous `φ : Sⁿ → ℝ`, and any `E : ℝ`, the critical Sobolev
inequality at `2n + 1` implies the subcritical Sobolev inequality at `β`. -/
theorem sobolevIneqAt_of_critical {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) {β : ℝ}
    (hβ1 : 1 < β) (hβ2 : β < 2 * n + 1)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) {E : ℝ}
    (hcrit : SobolevIneqAt n (2 * (n : ℝ) + 1) φ E) :
    SobolevIneqAt n β φ E := by
  by_cases hE : 0 ≤ E
  · exact sobolevIneqAt_of_nonneg_energy hn_odd hn3 β hφ_cont hφ_pos hE
  · push Not at hE
    rw [sobolevIneqAt_iff] at hcrit ⊢
    have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
    have hholder := rpow_integral_le_critical_of_Ioo (by omega) hβ1 hβ2 hφ_cont hφ_pos
    have hstep : (roundSphereVolume n) ^ ((2 * (n : ℝ) + 1 - β) / ((n : ℝ) * (β - 1))) *
        ((∫ x, (φ x) ^ (-(2 * (n : ℝ))) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (1 / (n : ℝ)) * E) ≤
        (∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (β - 1)) * E := by
      simpa only [mul_assoc] using mul_le_mul_of_nonpos_right hholder hE.le
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hβ_ne : β - 1 ≠ 0 := by linarith
    have hcrit' : (∫ x, (φ x) ^ (-(2 * (n : ℝ))) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (1 / (n : ℝ)) * E ≥
        (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
        (roundSphereVolume n) ^ (((n : ℝ) + 1) / (n : ℝ)) := by
      have h1 : 1 - (2 * (n : ℝ) + 1) = -(2 * (n : ℝ)) := by ring
      have h2 : 2 / (2 * (n : ℝ) + 1 - 1) = 1 / (n : ℝ) := by field_simp; ring
      have h3 : (2 * (n : ℝ) + 1 + 1) / (2 * (n : ℝ) + 1 - 1) = ((n : ℝ) + 1) / (n : ℝ) := by
        field_simp; ring
      simpa only [h1, h2, h3] using hcrit
    have hmul := mul_le_mul_of_nonneg_left hcrit'
      (Real.rpow_pos_of_pos hvol_pos ((2 * (n : ℝ) + 1 - β) / ((n : ℝ) * (β - 1)))).le
    have hrhs_eq : (roundSphereVolume n) ^ ((2 * (n : ℝ) + 1 - β) / ((n : ℝ) * (β - 1))) *
        ((Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
        (roundSphereVolume n) ^ (((n : ℝ) + 1) / (n : ℝ))) =
        (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
        (roundSphereVolume n) ^ ((β + 1) / (β - 1)) := by
      rw [mul_left_comm, ← Real.rpow_add hvol_pos]
      congr 2
      field_simp
      ring
    rw [hrhs_eq] at hmul
    exact le_trans hmul hstep

/-- **Second implication (`\eqref{eq-Sobolev}_β → \eqref{eq-sSobolev-limit}`).** For odd `n ≥ 3`,
`1 < β`, a positive continuous `φ : Sⁿ → ℝ`, and any `E : ℝ`, the Sobolev inequality at `β`
implies the limiting logarithmic Sobolev inequality. -/
theorem logSobolevIneqAt_of_sobolevIneqAt {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) {β : ℝ}
    (hβ1 : 1 < β)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) {E : ℝ}
    (hβ : SobolevIneqAt n β φ E) :
    LogSobolevIneqAt n φ E := by
  by_cases hE : 0 ≤ E
  · exact logSobolevIneqAt_of_nonneg_energy hn_odd hn3 hE
  · push Not at hE
    rw [sobolevIneqAt_iff] at hβ
    rw [logSobolevIneqAt_iff]
    have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
    have hβ_pos : 0 < β - 1 := by linarith
    have hj := exp_neg_two_avg_log_le_rpow hβ_pos hφ_cont hφ_pos
    have hneg_avg : (roundSphereVolume n)⁻¹ * E ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hvol_pos.le) hE.le
    have hstep := mul_le_mul_of_nonpos_right hj hneg_avg
    have hI_pos : 0 < ∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      integral_rpow_pos hφ_cont hφ_pos (1 - β)
    have hrewrite : ((roundSphereVolume n)⁻¹ *
        ∫ x, (φ x) ^ (-(β - 1)) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (β - 1)) *
        ((roundSphereVolume n)⁻¹ * E) =
        (roundSphereVolume n) ^ (-((β + 1) / (β - 1))) *
        ((∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (β - 1)) * E) := by
      rw [show -(β - 1) = 1 - β by ring,
        Real.mul_rpow (inv_nonneg.mpr hvol_pos.le) hI_pos.le,
        Real.inv_rpow hvol_pos.le, ← Real.rpow_neg hvol_pos.le,
        ← Real.rpow_neg_one (roundSphereVolume n)]
      have hrearr : (roundSphereVolume n) ^ (-(2 / (β - 1))) *
          (∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
            (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (β - 1)) *
          ((roundSphereVolume n) ^ (-1 : ℝ) * E) =
          ((roundSphereVolume n) ^ (-(2 / (β - 1))) * (roundSphereVolume n) ^ (-1 : ℝ)) *
          ((∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
            (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (β - 1)) * E) := by ring
      rw [hrearr, ← Real.rpow_add hvol_pos]
      congr 2
      have hβ_ne : β - 1 ≠ 0 := hβ_pos.ne'
      field_simp
      ring
    rw [hrewrite] at hstep
    have hmul := mul_le_mul_of_nonneg_left hβ
      (Real.rpow_pos_of_pos hvol_pos (-((β + 1) / (β - 1)))).le
    have hcancel : (roundSphereVolume n) ^ (-((β + 1) / (β - 1))) *
        ((Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
        (roundSphereVolume n) ^ ((β + 1) / (β - 1))) =
        Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hvol_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hcancel] at hmul
    exact le_trans hmul hstep

/-- **Third implication (`\eqref{eq-sSobolev-limit} → \eqref{eq-Sobolev}_α`).** For odd `n ≥ 3`,
`α < 1`, a positive continuous `φ : Sⁿ → ℝ`, and any `E : ℝ`, the limiting logarithmic Sobolev
inequality implies the Sobolev inequality at `α`. -/
theorem sobolevIneqAt_of_logSobolevIneqAt {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) {α : ℝ}
    (hα : α < 1)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) {E : ℝ}
    (hlog : LogSobolevIneqAt n φ E) :
    SobolevIneqAt n α φ E := by
  by_cases hE : 0 ≤ E
  · exact sobolevIneqAt_of_nonneg_energy hn_odd hn3 α hφ_cont hφ_pos hE
  · push Not at hE
    rw [logSobolevIneqAt_iff] at hlog
    rw [sobolevIneqAt_iff]
    have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
    have hj := rpow_avg_le_exp_neg_two_avg_log hα hφ_cont hφ_pos
    have hstep := mul_le_mul_of_nonpos_right hj hE.le
    have hI_pos : 0 < ∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      integral_rpow_pos hφ_cont hφ_pos (1 - α)
    have hα_ne : α - 1 ≠ 0 := by linarith
    have hmul_log := mul_le_mul_of_nonneg_left hlog
      (Real.rpow_pos_of_pos hvol_pos ((α + 1) / (α - 1))).le
    have hstep2 := mul_le_mul_of_nonneg_left hstep
      (Real.rpow_pos_of_pos hvol_pos (2 / (α - 1))).le
    have hlhs_eq : (roundSphereVolume n) ^ (2 / (α - 1)) *
        (((roundSphereVolume n)⁻¹ *
          ∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
            (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) * E) =
        (∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) * E := by
      rw [Real.mul_rpow (inv_nonneg.mpr hvol_pos.le) hI_pos.le, Real.inv_rpow hvol_pos.le,
        ← Real.rpow_neg hvol_pos.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hvol_pos,
        add_neg_cancel, Real.rpow_zero, one_mul]
    have hmid_eq : (roundSphereVolume n) ^ (2 / (α - 1)) *
        (Real.exp (-(2 / roundSphereVolume n) *
          ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
            (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * E) =
        (roundSphereVolume n) ^ ((α + 1) / (α - 1)) *
        (Real.exp (-(2 / roundSphereVolume n) *
          ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
            (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
          ((roundSphereVolume n)⁻¹ * E)) := by
      rw [← Real.rpow_neg_one (roundSphereVolume n)]
      have hrearr : (roundSphereVolume n) ^ ((α + 1) / (α - 1)) *
          (Real.exp (-(2 / roundSphereVolume n) *
            ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
              (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
            ((roundSphereVolume n) ^ (-1 : ℝ) * E)) =
          ((roundSphereVolume n) ^ ((α + 1) / (α - 1)) * (roundSphereVolume n) ^ (-1 : ℝ)) *
          (Real.exp (-(2 / roundSphereVolume n) *
            ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 n)
              (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * E) := by ring
      rw [hrearr, ← Real.rpow_add hvol_pos]
      congr 2
      field_simp
      ring
    rw [hlhs_eq, hmid_eq] at hstep2
    rw [mul_comm ((roundSphereVolume n) ^ ((α + 1) / (α - 1)))] at hmul_log
    exact le_trans hmul_log hstep2

/-- **Direct comparison (`\eqref{eq-Sobolev}_β → \eqref{eq-Sobolev}_α`).** For odd `n ≥ 3`,
`α < 1 < β`, a positive continuous `φ : Sⁿ → ℝ`, and any `E : ℝ`, the Sobolev inequality at `β`
directly implies the Sobolev inequality at `α` via Hölder's inequality without passing through the
limiting logarithmic inequality. -/
theorem sobolevIneqAt_of_beta_direct {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) {α β : ℝ}
    (hα : α < 1) (hβ1 : 1 < β)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) {E : ℝ}
    (hβ : SobolevIneqAt n β φ E) :
    SobolevIneqAt n α φ E := by
  by_cases hE : 0 ≤ E
  · exact sobolevIneqAt_of_nonneg_energy hn_odd hn3 α hφ_cont hφ_pos hE
  · push Not at hE
    rw [sobolevIneqAt_iff] at hβ ⊢
    have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
    have hcomp := rpow_direct_comparison hα hβ1 hφ_cont hφ_pos
    have hIα_nn : 0 ≤ ∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      (integral_rpow_pos hφ_cont hφ_pos (1 - α)).le
    have hIβ_nn : 0 ≤ ∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      (integral_rpow_pos hφ_cont hφ_pos (1 - β)).le
    have hsq := Real.rpow_le_rpow (Real.rpow_nonneg hIα_nn _) hcomp (show (0 : ℝ) ≤ 2 by norm_num)
    rw [Real.mul_rpow (Real.rpow_nonneg hvol_pos.le _) (Real.rpow_nonneg hIβ_nn _),
      ← Real.rpow_mul hIα_nn, ← Real.rpow_mul hvol_pos.le, ← Real.rpow_mul hIβ_nn] at hsq
    have he1 : 1 / (α - 1) * 2 = 2 / (α - 1) := by ring
    have he2 : 1 / (β - 1) * 2 = 2 / (β - 1) := by ring
    have he3 : (α - β) / ((β - 1) * (1 - α)) * 2 = 2 * (α - β) / ((β - 1) * (1 - α)) := by ring
    rw [he1, he2, he3] at hsq
    have hstep : (roundSphereVolume n) ^ (2 * (α - β) / ((β - 1) * (1 - α))) *
        ((∫ x, (φ x) ^ (1 - β) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (β - 1)) * E) ≤
        (∫ x, (φ x) ^ (1 - α) ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) * E := by
      simpa only [mul_assoc] using mul_le_mul_of_nonpos_right hsq hE.le
    have hmul := mul_le_mul_of_nonneg_left hβ
      (Real.rpow_pos_of_pos hvol_pos (2 * (α - β) / ((β - 1) * (1 - α)))).le
    have hrhs_eq : (roundSphereVolume n) ^ (2 * (α - β) / ((β - 1) * (1 - α))) *
        ((Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
        (roundSphereVolume n) ^ ((β + 1) / (β - 1))) =
        (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
        (roundSphereVolume n) ^ ((α + 1) / (α - 1)) := by
      rw [mul_left_comm, ← Real.rpow_add hvol_pos]
      congr 2
      have h1 : α - 1 ≠ 0 := by linarith
      have h2 : 1 - α ≠ 0 := by linarith
      have h3 : β - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hrhs_eq] at hmul
    exact le_trans hmul hstep

/-! ### Section 4: Exact Equality for Positive Constant Functions -/

/-- Positive constant functions `φ ≡ c` with energy
`E = c² * (Γ(n / 2 + m) / Γ(n / 2 - m)) * |Sⁿ|` achieve exact equality in `\eqref{eq-Sobolev}_α`
for every `α ≠ 1`. -/
theorem sobolevIneqAt_const_eq {n : ℕ} {α c : ℝ} (hα : α ≠ 1) (hc : 0 < c) :
    (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, c ^ (1 - α) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (2 / (α - 1)) *
      (c ^ 2 * (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
        Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) * roundSphereVolume n) =
      (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
        Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) *
      (roundSphereVolume n) ^ ((α + 1) / (α - 1)) := by
  have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
  have hα_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
    riemannianTotalVolume_sphere_eq_roundSphereVolume,
    Real.mul_rpow hvol_pos.le (Real.rpow_nonneg hc.le _),
    ← Real.rpow_mul hc.le,
    show (1 - α) * (2 / (α - 1)) = -2 by field_simp; ring]
  set γ := Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
    Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))
  have hc_cancel : c ^ (-2 : ℝ) * c ^ 2 = 1 := by
    rw [show c ^ 2 = c ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  have hvol_comb : (roundSphereVolume n) ^ (2 / (α - 1)) * roundSphereVolume n =
      (roundSphereVolume n) ^ ((α + 1) / (α - 1)) := by
    nth_rw 2 [← Real.rpow_one (roundSphereVolume n)]
    rw [← Real.rpow_add hvol_pos]
    congr 1
    field_simp
    ring
  calc (roundSphereVolume n) ^ (2 / (α - 1)) * c ^ (-2 : ℝ) * (c ^ 2 * γ * roundSphereVolume n)
      = γ * ((roundSphereVolume n) ^ (2 / (α - 1)) * roundSphereVolume n) *
          (c ^ (-2 : ℝ) * c ^ 2) := by ring
    _ = γ * (roundSphereVolume n) ^ ((α + 1) / (α - 1)) := by
        rw [hvol_comb, hc_cancel, mul_one]

/-- Positive constant functions `φ ≡ c` with energy
`E = c² * (Γ(n / 2 + m) / Γ(n / 2 - m)) * |Sⁿ|` achieve exact equality in
`\eqref{eq-sSobolev-limit}`. -/
theorem logSobolevIneqAt_const_eq {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Real.exp (-(2 / roundSphereVolume n) *
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Real.log c ∂riemannianVolume (𝓡 n)
          (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
      ((roundSphereVolume n)⁻¹ *
        (c ^ 2 * (Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
          Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))) * roundSphereVolume n)) =
      Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
        Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ)) := by
  have hvol_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
  have hvol_ne : roundSphereVolume n ≠ 0 := hvol_pos.ne'
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
    riemannianTotalVolume_sphere_eq_roundSphereVolume,
    show -(2 / roundSphereVolume n) * (roundSphereVolume n * Real.log c) =
      -(2 * Real.log c) by field_simp,
    Real.exp_neg, show (2 : ℝ) * Real.log c = Real.log (c ^ 2) by
      rw [Real.log_pow]; norm_num,
    Real.exp_log (sq_pos_of_pos hc)]
  set γ := Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
    Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ))
  have hc2_ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
  field_simp

/-! ### Section 5: Counterexamples for Negative `γ` in `\eqref{eq-sSobolev-limit-2}` and
`\eqref{eq-sSobolev-limit-3}` -/

private lemma log_one_add_le_sub_sq_div_four {u : ℝ} (hu1 : -1 / 2 ≤ u) (hu2 : u ≤ 1 / 2) :
    Real.log (1 + u) ≤ u - u ^ 2 / 4 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 4)
  have hderiv : ∀ t : ℝ, -1 < t →
      HasDerivAt g (t * (t - 1) / (2 * (1 + t))) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa only [Function.comp_def, id_eq, one_div] using
        ((hasDerivAt_id t).const_add 1).log (by dsimp only [id]; linarith)
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 4) (1 - t / 2) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4)
          (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / 4) t := by
        simpa using (((hasDerivAt_id t).pow 2).div_const (4 : ℝ))
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
        convert hd using 1
        ring
      exact (hasDerivAt_id t).sub hsq
    have hsub := h1.sub h2
    have hden : 1 + t ≠ 0 := by linarith
    convert hsub using 1
    field_simp
    ring
  rcases le_total u 0 with hu0 | hu0
  · have hmono : MonotoneOn g (Icc (-1 / 2 : ℝ) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
          fun t ht ↦ by linarith [ht.1]
      · refine fun t ht ↦ ?_
        rw [interior_Icc] at ht
        exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t (by linarith [ht.1])).deriv]
        have hnum : 0 ≤ t * (t - 1) :=
          mul_nonneg_of_nonpos_of_nonpos ht.2.le (by linarith [ht.2])
        have hden : 0 < 2 * (1 + t) := by linarith [ht.1]
        exact div_nonneg hnum hden.le
    have hle := hmono ⟨hu1, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith
  · have hanti : AntitoneOn g (Icc (0 : ℝ) (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
          fun t ht ↦ by linarith [ht.1]
      · refine fun t ht ↦ ?_
        rw [interior_Icc] at ht
        exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t (by linarith [ht.1])).deriv]
        have hnum : t * (t - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht.1.le (by linarith [ht.2])
        have hden : 0 < 2 * (1 + t) := by linarith [ht.1]
        exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨hu0, hu2⟩ hu0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith

private lemma sub_sq_div_two_le_log_one_add {ε : ℝ} (hε : 0 ≤ ε) :
    ε - ε ^ 2 / 2 ≤ Real.log (1 + ε) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, -1 < t →
      HasDerivAt h (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa only [Function.comp_def, id_eq, one_div] using
        ((hasDerivAt_id t).const_add 1).log (by dsimp only [id]; linarith)
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (((hasDerivAt_id t).pow 2).div_const (2 : ℝ))
      exact (hasDerivAt_id t).sub hsq
    have hsub := h1.sub h2
    have hden : 1 + t ≠ 0 := by linarith
    convert hsub using 1
    field_simp
    ring
  have hmono : MonotoneOn h (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
        fun t ht ↦ by linarith [mem_Ici.mp ht]
    · refine fun t ht ↦ ?_
      rw [interior_Ici] at ht
      exact (hderiv t (by linarith [mem_Ioi.mp ht])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t (by linarith [mem_Ioi.mp ht])).deriv]
      exact div_nonneg (sq_nonneg t) (by linarith [mem_Ioi.mp ht])
  have hge := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hε) hε
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hge
  dsimp only [h] at hge
  linarith

private lemma integral_neg_symm_sphere_three
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) :
    ∫ x, f (-x) ∂riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ∫ x, f x ∂riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let S := sphere (0 : E) 1
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hcoe : (e.unitSphereEquiv : S → S) = e.unitSphereIsometryEquiv.toHomeomorph :=
    funext fun x ↦ Subtype.ext (by simp)
  have hmeas : MeasurableEmbedding (e.unitSphereEquiv : S → S) :=
    hcoe ▸ e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  rw [← (measurePreserving_unitSphereEquiv_riemannianVolume (n := 3) e).integral_comp hmeas f]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hx : e.unitSphereEquiv x = -x := Subtype.ext (by simp [e])
  rw [hx]

private lemma coord_zero_abs_le_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    |(x : EuclideanSpace ℝ (Fin 4)) 0| ≤ 1 := by
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere x
  simpa [Real.norm_eq_abs, hnorm] using
    (PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 4)) 0)

private lemma coord_zero_integral_eq_zero :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (x : EuclideanSpace ℝ (Fin 4)) 0 ∂riemannianVolume (𝓡 3)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0 := by
  let E := EuclideanSpace ℝ (Fin 4)
  let S := sphere (0 : E) 1
  let μ := riemannianVolume (𝓡 3) S
  have hsym := integral_neg_symm_sphere_three (fun x : S ↦ (x : E) 0)
  have hneg : ∫ x : S, ((-x : S) : E) 0 ∂μ = -∫ x : S, (x : E) 0 ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hcoe : ((-x : S) : E) = -(x : E) := rfl
    rw [hcoe, PiLp.neg_apply]
  linarith

private lemma coord_zero_sq_integral_pos :
    0 < ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ((x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 ∂riemannianVolume (𝓡 3)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let S := sphere (0 : E) 1
  have he₀_mem : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ S := by
    simp [S, E]
  let e₀ : S := ⟨EuclideanSpace.single 0 1, he₀_mem⟩
  have hpos := TauCeti.integral_abs_inner_rpow_pos (n := 3) (s := 2) (by norm_num) e₀
  have hcongr : (fun z : S ↦ |⟪(e₀ : E), (z : E)⟫| ^ (2 : ℝ)) =
      fun z : S ↦ ((z : E) 0) ^ 2 := by
    funext z
    have hinner : ⟪(e₀ : E), (z : E)⟫ = (z : E) 0 := by
      dsimp only [e₀]
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hinner, Real.rpow_two, sq_abs]
  rwa [hcongr] at hpos

private def counterexamplePhi (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  4 + (x : EuclideanSpace ℝ (Fin 4)) 0

private lemma counterexamplePhi_pos (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < counterexamplePhi x := by
  have hx := abs_le.mp (coord_zero_abs_le_one x)
  dsimp [counterexamplePhi]
  linarith

private lemma coord_zero_continuous :
    Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 4)) 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val

private lemma coord_zero_integrable :
    Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (x : EuclideanSpace ℝ (Fin 4)) 0)
      (riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : IsFiniteMeasure (riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    isFiniteMeasure_riemannianVolume_sphere
  exact coord_zero_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma coord_zero_sq_integrable :
    Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        ((x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2)
      (riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : IsFiniteMeasure (riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    isFiniteMeasure_riemannianVolume_sphere
  exact (coord_zero_continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma counterexample_phi_contMDiff :
    ContMDiff (𝓡 3) 𝓘(ℝ) ω counterexamplePhi := by
  let E := EuclideanSpace ℝ (Fin 4)
  let S := sphere (0 : E) 1
  have hproj : ContDiff ℝ ω (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, E) ω (Subtype.val : S → E) :=
    contMDiff_coe_sphere (m := ω)
  exact contMDiff_const.add ((hproj.contMDiff).comp hcoe)

private lemma counterexample_phi_avg_log_bound :
    let E := EuclideanSpace ℝ (Fin 4)
    let S := sphere (0 : E) 1
    let μ := riemannianVolume (𝓡 3) S
    (roundSphereVolume 3)⁻¹ * ∫ x : S, Real.log (counterexamplePhi x) ∂μ ≤
      Real.log 4 - (roundSphereVolume 3)⁻¹ * (∫ x : S, ((x : E) 0) ^ 2 ∂μ) / 64 := by
  let E := EuclideanSpace ℝ (Fin 4)
  let S := sphere (0 : E) 1
  let μ := riemannianVolume (𝓡 3) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hvol_pos : 0 < roundSphereVolume 3 := roundSphereVolume_pos 3
  have hint_log : Integrable (fun x : S ↦ Real.log (counterexamplePhi x)) μ :=
    (counterexample_phi_contMDiff.continuous.log
      fun x ↦ (counterexamplePhi_pos x).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hcont_rhs : Continuous (fun x : S ↦
      Real.log 4 + (x : E) 0 / 4 - ((x : E) 0) ^ 2 / 64) :=
    (continuous_const.add (coord_zero_continuous.div_const 4)).sub
      ((coord_zero_continuous.pow 2).div_const 64)
  have hint_rhs : Integrable (fun x : S ↦
      Real.log 4 + (x : E) 0 / 4 - ((x : E) 0) ^ 2 / 64) μ :=
    hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : S, Real.log (counterexamplePhi x) ≤
      Real.log 4 + (x : E) 0 / 4 - ((x : E) 0) ^ 2 / 64 := fun x ↦ by
    have hx := abs_le.mp (coord_zero_abs_le_one x)
    have hlog_eq : Real.log (counterexamplePhi x) =
        Real.log 4 + Real.log (1 + (x : E) 0 / 4) := by
      have hmul : counterexamplePhi x = 4 * (1 + (x : E) 0 / 4) := by
        dsimp [counterexamplePhi]; ring
      rw [hmul, Real.log_mul (by norm_num) (by linarith)]
    have hbd := log_one_add_le_sub_sq_div_four (u := (x : E) 0 / 4)
      (by linarith) (by linarith)
    linarith [hbd, show ((x : E) 0 / 4) ^ 2 / 4 = ((x : E) 0) ^ 2 / 64 by ring]
  have hmono := integral_mono hint_log hint_rhs hpt
  have hrhs_eq : ∫ x : S, (Real.log 4 + (x : E) 0 / 4 - ((x : E) 0) ^ 2 / 64) ∂μ =
      Real.log 4 * roundSphereVolume 3 - (∫ x : S, ((x : E) 0) ^ 2 ∂μ) / 64 := by
    rw [integral_sub (f := fun x : S ↦ Real.log 4 + (x : E) 0 / 4)
        (g := fun x : S ↦ ((x : E) 0) ^ 2 / 64)
        ((integrable_const _).add (coord_zero_integrable.div_const 4))
        (coord_zero_sq_integrable.div_const 64),
      integral_add (f := fun _ : S ↦ Real.log 4) (g := fun x : S ↦ (x : E) 0 / 4)
        (integrable_const _) (coord_zero_integrable.div_const 4),
      integral_div, coord_zero_integral_eq_zero, zero_div, add_zero,
      integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
      riemannianTotalVolume_sphere_eq_roundSphereVolume, integral_div]
    ring
  rw [hrhs_eq] at hmono
  have hdiv := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_pos.le)
  have hlhs_simp : (roundSphereVolume 3)⁻¹ *
      (Real.log 4 * roundSphereVolume 3 - (∫ x : S, ((x : E) 0) ^ 2 ∂μ) / 64) =
      Real.log 4 - (roundSphereVolume 3)⁻¹ * (∫ x : S, ((x : E) 0) ^ 2 ∂μ) / 64 := by
    have hvol_ne : roundSphereVolume 3 ≠ 0 := hvol_pos.ne'
    field_simp
  linarith

private lemma counterexample_phi_avg_log_lt :
    (roundSphereVolume 3)⁻¹ *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          Real.log (counterexamplePhi x) ∂riemannianVolume (𝓡 3)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) <
      Real.log 4 := by
  have hbd := counterexample_phi_avg_log_bound
  have hvol_pos : 0 < roundSphereVolume 3 := roundSphereVolume_pos 3
  have ht2_pos :
      0 < (roundSphereVolume 3)⁻¹ *
        (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ((x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 ∂riemannianVolume (𝓡 3)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) / 64 :=
    div_pos (mul_pos (inv_pos.mpr hvol_pos) coord_zero_sq_integral_pos) (by norm_num)
  linarith

/-- Concrete counterexample on `S³` showing that `\eqref{eq-sSobolev-limit-2}` in
`arXiv:2307.05401` fails for `γ < 0`: with `φ(x) = 4 + x₀` (smooth and strictly positive on
`S³`) and `γ = -1`, `(⨍ φ^(-γ))^(2 / γ) < exp (-2 ⨍ log φ)`. -/
theorem sSobolev_limit_two_counterexample :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ) ω φ ∧ (∀ x, 0 < φ x) ∧
      ∃ γ : ℝ, γ < 0 ∧
        ((roundSphereVolume 3)⁻¹ *
            ∫ x, (φ x) ^ (-γ) ∂riemannianVolume (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ^ (2 / γ) <
          Real.exp (-(2 / roundSphereVolume 3) *
            ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine ⟨counterexamplePhi, counterexample_phi_contMDiff, counterexamplePhi_pos,
    -1, by norm_num, ?_⟩
  have hvol_ne : roundSphereVolume 3 ≠ 0 := (roundSphereVolume_pos 3).ne'
  have hrhs_int :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (counterexamplePhi x) ^ (-(-1 : ℝ)) ∂riemannianVolume (𝓡 3)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 4 * roundSphereVolume 3 := by
    have : IsFiniteMeasure (riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      isFiniteMeasure_riemannianVolume_sphere
    have hcongr :
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          (counterexamplePhi x) ^ (-(-1 : ℝ))) =
          fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
            4 + (x : EuclideanSpace ℝ (Fin 4)) 0 := by
      funext x; simp [counterexamplePhi]
    rw [hcongr, integral_add (integrable_const _) coord_zero_integrable,
      coord_zero_integral_eq_zero, add_zero, integral_const, smul_eq_mul,
      ← riemannianTotalVolume_def, riemannianTotalVolume_sphere_eq_roundSphereVolume]
    ring
  have hrhs_val :
      ((roundSphereVolume 3)⁻¹ *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (counterexamplePhi x) ^ (-(-1 : ℝ)) ∂riemannianVolume (𝓡 3)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ^ (2 / (-1 : ℝ)) = 1 / 16 := by
    rw [hrhs_int, mul_comm (roundSphereVolume 3)⁻¹, mul_assoc, mul_inv_cancel₀ hvol_ne, mul_one,
      show (2 / (-1 : ℝ)) = -2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  have havg_lt := counterexample_phi_avg_log_lt
  have hexp_lt :
      1 / 16 < Real.exp (-(2 / roundSphereVolume 3) *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          Real.log (counterexamplePhi x) ∂riemannianVolume (𝓡 3)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have h16 : (1 / 16 : ℝ) = Real.exp (-2 * Real.log 4) := by
      rw [show (-2 : ℝ) * Real.log 4 = -(2 * Real.log 4) by ring, Real.exp_neg,
        show (2 : ℝ) * Real.log 4 = Real.log (4 ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by norm_num)]
      norm_num
    rw [h16, Real.exp_lt_exp]
    have heq :
        -(2 / roundSphereVolume 3) *
          ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            Real.log (counterexamplePhi x) ∂riemannianVolume (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          -2 * ((roundSphereVolume 3)⁻¹ *
            ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
              Real.log (counterexamplePhi x) ∂riemannianVolume (𝓡 3)
                (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by ring
    linarith
  linarith

/-- Concrete counterexample on `S³` showing that `\eqref{eq-sSobolev-limit-3}` in
`arXiv:2307.05401` fails for `γ < 0`: with `φ(x) = 4 + x₀` (smooth and strictly positive on
`S³`) and `γ = -1`, `(⨍ φ^γ)^(2 / γ) < exp (2 ⨍ log φ)`. -/
theorem sSobolev_limit_three_counterexample :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ) ω φ ∧ (∀ x, 0 < φ x) ∧
      ∃ γ : ℝ, γ < 0 ∧
        ((roundSphereVolume 3)⁻¹ *
            ∫ x, (φ x) ^ γ ∂riemannianVolume (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ^ (2 / γ) <
          Real.exp ((2 / roundSphereVolume 3) *
            ∫ x, Real.log (φ x) ∂riemannianVolume (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let S := sphere (0 : E) 1
  let μ := riemannianVolume (𝓡 3) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hvol_pos : 0 < roundSphereVolume 3 := roundSphereVolume_pos 3
  have hvol_ne : roundSphereVolume 3 ≠ 0 := hvol_pos.ne'
  let φ := counterexamplePhi
  have hcont : Continuous φ := counterexample_phi_contMDiff.continuous
  have hpos : ∀ x : S, 0 < φ x := counterexamplePhi_pos
  refine ⟨φ, counterexample_phi_contMDiff, hpos, -1, by norm_num, ?_⟩
  let y : S → ℝ := fun x ↦ 4 / φ x
  have hy_bounds : ∀ x : S, 4 / 5 ≤ y x ∧ y x ≤ 4 / 3 := fun x ↦ by
    have hx := abs_le.mp (coord_zero_abs_le_one x)
    have h3 : (3 : ℝ) ≤ φ x := by dsimp [φ, counterexamplePhi]; linarith
    have h5 : φ x ≤ 5 := by dsimp [φ, counterexamplePhi]; linarith
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  have hy_cont : Continuous y := continuous_const.div hcont fun x ↦ (hpos x).ne'
  have hy_int : Integrable y μ :=
    hy_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let E_t2 : ℝ := (roundSphereVolume 3)⁻¹ * ∫ x : S, ((x : E) 0) ^ 2 ∂μ
  have hE_t2_pos : 0 < E_t2 := mul_pos (inv_pos.mpr hvol_pos) coord_zero_sq_integral_pos
  have hE_t2_le_one : E_t2 ≤ 1 := by
    have hle : ∫ x : S, ((x : E) 0) ^ 2 ∂μ ≤ ∫ _ : S, (1 : ℝ) ∂μ := by
      refine integral_mono coord_zero_sq_integrable (integrable_const _) fun x ↦ ?_
      have hx := coord_zero_abs_le_one x
      nlinarith [abs_nonneg ((x : E) 0), sq_abs ((x : E) 0)]
    have h1 : ∫ _ : S, (1 : ℝ) ∂μ = roundSphereVolume 3 := by
      rw [integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def,
        riemannianTotalVolume_sphere_eq_roundSphereVolume]
    rw [h1] at hle
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hvol_pos.le)
    simpa [E_t2, inv_mul_cancel₀ hvol_ne] using this
  let y_avg : ℝ := (roundSphereVolume 3)⁻¹ * ∫ x : S, y x ∂μ
  let ε : ℝ := y_avg - 1
  have hy_avg_pos : 0 < y_avg := by
    have h4 : (fun x : S ↦ (4 : ℝ) * (φ x) ^ (-1 : ℝ)) = y := by
      funext x; rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    have hpos_int : 0 < ∫ x : S, (φ x) ^ (-1 : ℝ) ∂μ :=
      integral_rpow_pos hcont hpos (-1)
    have hvol4 : y_avg = 4 * ((roundSphereVolume 3)⁻¹ * ∫ x : S, (φ x) ^ (-1 : ℝ) ∂μ) := by
      dsimp [y_avg]; rw [← h4, integral_const_mul]; ring
    rw [hvol4]; positivity
  have hvol1 : ∫ _ : S, (1 : ℝ) ∂μ = roundSphereVolume 3 := by
    rw [integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def,
      riemannianTotalVolume_sphere_eq_roundSphereVolume]
  have hε_eq : ε = (roundSphereVolume 3)⁻¹ * ∫ x : S, (y x - 1) ∂μ := by
    dsimp [ε, y_avg]
    rw [integral_sub hy_int (integrable_const _), hvol1]
    field_simp
  have hsym_sum : 2 * ∫ x : S, (y x - 1) ∂μ =
      ∫ x : S, 2 * ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2) ∂μ := by
    have hneg_y : ∫ x : S, (y (-x) - 1) ∂μ = ∫ x : S, (y x - 1) ∂μ :=
      integral_neg_symm_sphere_three (fun x : S ↦ y x - 1)
    have hint_sub : Integrable (fun x : S ↦ y x - 1) μ := hy_int.sub (integrable_const _)
    have hcont_neg : Continuous (fun x : S ↦ -x) :=
      Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _
    have hint_neg : Integrable (fun x : S ↦ y (-x) - 1) μ :=
      ((hy_cont.comp hcont_neg).sub continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hadd : 2 * ∫ x : S, (y x - 1) ∂μ = ∫ x : S, ((y x - 1) + (y (-x) - 1)) ∂μ := by
      rw [two_mul]
      conv_lhs => rhs; rw [← hneg_y]
      rw [← integral_add hint_sub hint_neg]
    rw [hadd]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hx := abs_le.mp (coord_zero_abs_le_one x)
    have h4p : 4 + (x : E) 0 ≠ 0 := by linarith
    have h4m : 4 - (x : E) 0 ≠ 0 := by linarith
    have h16 : 16 - ((x : E) 0) ^ 2 ≠ 0 := by nlinarith
    have hyneg : y (-x) = 4 / (4 - (x : E) 0) := by
      change 4 / (4 + ((-(x : E)) 0)) = 4 / (4 - (x : E) 0)
      rw [PiLp.neg_apply, ← sub_eq_add_neg]
    rw [hyneg]
    dsimp [y, φ, counterexamplePhi]
    field_simp
    ring
  have hden_cont : Continuous (fun x : S ↦ ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2)) := by
    refine Continuous.div (coord_zero_continuous.pow 2)
      (continuous_const.sub (coord_zero_continuous.pow 2)) fun x ↦ ?_
    have hx := abs_le.mp (coord_zero_abs_le_one x)
    nlinarith [sq_abs ((x : E) 0)]
  have hint_den : Integrable (fun x : S ↦ ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2)) μ :=
    hden_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hε_sym : ε = (roundSphereVolume 3)⁻¹ *
      ∫ x : S, ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2) ∂μ := by
    have h2 : 2 * ∫ x : S, (y x - 1) ∂μ =
        2 * ∫ x : S, ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2) ∂μ := by
      rw [hsym_sum, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    have hsub_eq : ∫ x : S, (y x - 1) ∂μ =
        ∫ x : S, ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2) ∂μ := by linarith
    rw [hε_eq, hsub_eq]
  have hε_lower : E_t2 / 16 ≤ ε := by
    have hmono : ∫ x : S, ((x : E) 0) ^ 2 / 16 ∂μ ≤
        ∫ x : S, ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2) ∂μ := by
      refine integral_mono (coord_zero_sq_integrable.div_const 16) hint_den fun x ↦ ?_
      have hx := abs_le.mp (coord_zero_abs_le_one x)
      have hpos_den : 0 < 16 - ((x : E) 0) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) hpos_den (by nlinarith [sq_nonneg ((x : E) 0)])
    rw [integral_div] at hmono
    rw [hε_sym]
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_pos.le)
    linarith [show (roundSphereVolume 3)⁻¹ * ((∫ x : S, ((x : E) 0) ^ 2 ∂μ) / 16) =
      E_t2 / 16 by dsimp [E_t2]; ring]
  have hε_upper : ε ≤ E_t2 / 15 := by
    have hmono : ∫ x : S, ((x : E) 0) ^ 2 / (16 - ((x : E) 0) ^ 2) ∂μ ≤
        ∫ x : S, ((x : E) 0) ^ 2 / 15 ∂μ := by
      refine integral_mono hint_den (coord_zero_sq_integrable.div_const 15) fun x ↦ ?_
      have hx := abs_le.mp (coord_zero_abs_le_one x)
      have hbd : ((x : E) 0) ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg ((x : E) 0), sq_abs ((x : E) 0)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    rw [integral_div] at hmono
    rw [hε_sym]
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_pos.le)
    linarith [show (roundSphereVolume 3)⁻¹ * ((∫ x : S, ((x : E) 0) ^ 2 ∂μ) / 15) =
      E_t2 / 15 by dsimp [E_t2]; ring]
  have hε_nonneg : 0 ≤ ε := le_trans (by positivity) hε_lower
  have hlog_y_bd : (roundSphereVolume 3)⁻¹ * ∫ x : S, Real.log (y x) ∂μ ≤
      ε - E_t2 / 100 := by
    have hint_logy : Integrable (fun x : S ↦ Real.log (y x)) μ :=
      (hy_cont.log fun x ↦ by linarith [(hy_bounds x).1]).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun x : S ↦ (y x - 1) - ((x : E) 0) ^ 2 / 100) μ :=
      (hy_int.sub (integrable_const _)).sub (coord_zero_sq_integrable.div_const 100)
    have hpt : ∀ x : S, Real.log (y x) ≤ (y x - 1) - ((x : E) 0) ^ 2 / 100 := fun x ↦ by
      have hx := abs_le.mp (coord_zero_abs_le_one x)
      have hyb := hy_bounds x
      have hbd := log_one_add_le_sub_sq_div_four (u := y x - 1) (by linarith) (by linarith)
      rw [show 1 + (y x - 1) = y x by ring] at hbd
      have hsq_lb : ((x : E) 0) ^ 2 / 25 ≤ (y x - 1) ^ 2 := by
        have h4p : 0 < φ x := hpos x
        have h4le : φ x ≤ 5 := by dsimp [φ, counterexamplePhi]; linarith
        have hy1 : (y x - 1) ^ 2 = ((x : E) 0) ^ 2 / (φ x) ^ 2 := by
          dsimp [y, φ, counterexamplePhi]
          have hne : 4 + (x : E) 0 ≠ 0 := by linarith
          field_simp
          ring
        rw [hy1]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h4p) (by nlinarith)
      linarith [hbd, hsq_lb]
    have hmono := integral_mono hint_logy hint_rhs hpt
    rw [integral_sub (f := fun x : S ↦ y x - 1) (g := fun x : S ↦ ((x : E) 0) ^ 2 / 100)
        (hy_int.sub (integrable_const _)) (coord_zero_sq_integrable.div_const 100),
      integral_div] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_pos.le)
    rw [mul_sub, ← hε_eq] at hmul
    linarith [show (roundSphereVolume 3)⁻¹ * ((∫ x : S, ((x : E) 0) ^ 2 ∂μ) / 100) =
      E_t2 / 100 by dsimp [E_t2]; ring]
  have hgap : ε - E_t2 / 100 < ε - ε ^ 2 / 2 := by
    have hsq_lt : ε ^ 2 / 2 < E_t2 / 100 := by
      have h1 : ε ^ 2 / 2 ≤ (E_t2 / 15) ^ 2 / 2 := by
        have hsq : ε ^ 2 ≤ (E_t2 / 15) ^ 2 :=
          pow_le_pow_left₀ hε_nonneg hε_upper 2
        linarith
      have h2 : (E_t2 / 15) ^ 2 / 2 ≤ E_t2 / 450 := by nlinarith
      linarith
    linarith
  have hlog_yavg := sub_sq_div_two_le_log_one_add hε_nonneg
  rw [show 1 + ε = y_avg by dsimp [ε]; ring] at hlog_yavg
  have hlog_strict : (roundSphereVolume 3)⁻¹ * ∫ x : S, Real.log (y x) ∂μ < Real.log y_avg :=
    lt_of_le_of_lt hlog_y_bd (lt_of_lt_of_le hgap hlog_yavg)
  have hint_logphi : Integrable (fun x : S ↦ Real.log (φ x)) μ :=
    (hcont.log fun x ↦ (hpos x).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlogy_eq : (roundSphereVolume 3)⁻¹ * ∫ x : S, Real.log (y x) ∂μ =
      Real.log 4 - (roundSphereVolume 3)⁻¹ * ∫ x : S, Real.log (φ x) ∂μ := by
    have hcongr : (fun x : S ↦ Real.log (y x)) = fun x : S ↦ Real.log 4 - Real.log (φ x) := by
      funext x
      dsimp [y]
      exact Real.log_div (by norm_num) (hpos x).ne'
    rw [hcongr, integral_sub (integrable_const _) hint_logphi, integral_const, smul_eq_mul,
      ← riemannianTotalVolume_def, riemannianTotalVolume_sphere_eq_roundSphereVolume]
    field_simp
  let A : ℝ := (roundSphereVolume 3)⁻¹ * ∫ x : S, (φ x) ^ (-1 : ℝ) ∂μ
  have hA_pos : 0 < A :=
    mul_pos (inv_pos.mpr hvol_pos) (integral_rpow_pos hcont hpos (-1))
  have hy_avg_eq : y_avg = 4 * A := by
    have h4 : (fun x : S ↦ (4 : ℝ) * (φ x) ^ (-1 : ℝ)) = y := by
      funext x; rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    dsimp [y_avg, A]; rw [← h4, integral_const_mul]; ring
  have hlog_yavg_eq : Real.log y_avg = Real.log 4 + Real.log A := by
    rw [hy_avg_eq, Real.log_mul (by norm_num) hA_pos.ne']
  rw [hlogy_eq, hlog_yavg_eq] at hlog_strict
  have hcmp : -Real.log A < (roundSphereVolume 3)⁻¹ * ∫ x : S, Real.log (φ x) ∂μ := by
    linarith
  have hexp_lt : Real.exp (-2 * Real.log A) <
      Real.exp ((2 / roundSphereVolume 3) * ∫ x : S, Real.log (φ x) ∂μ) := by
    rw [Real.exp_lt_exp]
    have heq : (2 / roundSphereVolume 3) * ∫ x : S, Real.log (φ x) ∂μ =
        2 * ((roundSphereVolume 3)⁻¹ * ∫ x : S, Real.log (φ x) ∂μ) := by ring
    linarith
  have hrpow_eq : A ^ (2 / (-1 : ℝ)) = Real.exp (-2 * Real.log A) := by
    rw [show (2 / (-1 : ℝ)) = -2 by norm_num, Real.rpow_def_of_pos hA_pos]
    ring_nf
  dsimp [A] at hrpow_eq
  linarith [hrpow_eq, hexp_lt]

end Papers.arxiv_2307_05401

end
