module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CarlemanRegression
public import PaperLib.Probability.EmpiricalProcess.HilbertChaining
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2310_07817.Estimation
public import Papers.arxiv_2310_07817.WeakFrechetExistence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Counterexamples for Smoothness, M-Estimation Rate, Kernel, and Matrix-Scaling Discrepancies

This module formalizes compiling counterexamples under standard Lean axioms for Items 2, 3, 5, 6,
and 8 of `README.md#formalization-notes` for Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*
(`draft3.tex`):
1. Omission of absolute values $|\cdot|$ around cross-covariances in Assumptions 8 and 10
   (`\label{ass:cov:smooth1}` line 722, `\label{ass:rkhs:smooth2}` line 751;
   `README.md#formalization-notes` Item 5).
2. Quadratic M-estimation rate $\Theta(\alpha_n^{1/2})$ vs claimed $O_P(\alpha_n)$ under uniform
   $O_P(\alpha_n)$ objective perturbations without local difference-modulus Lipschitz control
   (`\label{thm:rate}` lines 782–792, `\label{ass:exists}`–`\label{ass:curv}` lines 1153–1175;
   `README.md#formalization-notes` Item 6).
3. Failure of positive semidefiniteness for the inhomogeneous linear kernel
   $\kappa_X(x_1, x_2) = c + \langle x_1, x_2 \rangle$ when $c < 0$
   (`\label{theorem:global linear frechet}` line 556; `README.md#formalization-notes` Item 2).
4. Non-isometry and non-convexity of the un-squared Gromov distance kernel
   $\kappa(y, y') = \frac{1}{2}[d_Y(y, y_0) + d_Y(y', y_0) - d_Y(y, y')]$ vs $d_Y^2$
   (Section 3.3 lines 588–590; `README.md#formalization-notes` Item 3).
5. Coordinate-representation and Tikhonov regularization sample-size scaling mismatches
   ($n^{-1} G_X^\dagger$ vs $n G_X^\dagger$ and $(G_X + \epsilon_X I_n)^{-1}$ vs
   $(G_X + n \epsilon_X I_n)^{-1}$) in Section 4.2 (`draft3.tex` lines 660, 683;
   `README.md#formalization-notes`
   Item 8).

## Main declarations

* `exists_onesided_smoothness_unbounded_regOp`
* `exists_theorem8_rate_not_linear_counterexample`
* `not_posSemidef_linearKernel_of_neg`
* `exists_gromovDistanceKernel_dist_not_isometry`
* `exists_sec42_matrix_scaling_mismatch_counterexample`

## Source correspondence

In `draft3.tex`:
* `\label{ass:cov:smooth1}`, `\label{ass:rkhs:smooth2}` (lines 722, 751):
  `exists_onesided_smoothness_unbounded_regOp`.
* `\label{thm:rate}`, `\label{ass:curv}`
  (lines 782–792, 1153–1175): `exists_theorem8_rate_not_linear_counterexample`.
* `\label{theorem:global linear frechet}` (line 556): `not_posSemidef_linearKernel_of_neg`.
* Section 3.3 distance-induced kernel remark (lines 588–590):
  `exists_gromovDistanceKernel_dist_not_isometry`.
* Section 4.2 lines 660 & 683:
  `exists_sec42_matrix_scaling_mismatch_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Items 2, 3, 5, 6, and 8).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2310_07817

/-! ### 3. Erratum 3 (`draft3.tex` lines 722, 751): Omitted `|·|` in Smoothness Assumptions -/

section Erratum3

/-- **Counterexample to Erratum 3 (`draft3.tex` lines 722 & 751)**:
without absolute values around `E[(φ_j(X) - E[φ_j(X)]) d_Y^k(Y, y)]`, there exist a probability
space `(Ω, P)`, a compact metric space `Ω_Y`, a Mercer-type positive summable eigenvalue sequence
`λ_j = 8^{-(j+1)}`, centered orthogonal functions `φ_j(X)` with `E[(φ_j(X) - E[φ_j(X)])²] = λ_j`,
and `β = 1` such that the literal one-sided inequality
`E[(φ_j(X) - E[φ_j(X)]) d_Y^k(Y, y)] ≤ λ_j ^ (2 + β)` holds for all `j : ℕ`, `y : Ω_Y`, and
`k ∈ {1, 2}` (because the covariance is negative), yet the generalized Fourier series
`∑_j (E[(φ_j(X) - E[φ_j(X)]) d_Y^2(Y, y₀)] / λ_j)^2` diverges — refuting boundedness of the
centered regression operator `Σ_XX† Σ_{XU(y₀)}`. -/
theorem exists_onesided_smoothness_unbounded_regOp :
    ∃ (Ω Ω_Y : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : MetricSpace Ω_Y) (_ : CompactSpace Ω_Y)
      (lam : ℕ → ℝ) (φX : ℕ → Ω → ℝ) (Y : Ω → Ω_Y) (y₀ : Ω_Y),
      (∀ j, 0 < lam j) ∧
      Summable lam ∧
      (∀ j, Integrable (φX j) P) ∧
      (∀ j, ∫ ω, φX j ω ∂P = 0) ∧
      (∀ i j, ∫ ω, φX i ω * φX j ω ∂P = if i = j then lam j else 0) ∧
      (∀ (j : ℕ) (y : Ω_Y) (k : ℕ), k = 1 ∨ k = 2 →
        Integrable (fun ω ↦ (φX j ω - ∫ ω', φX j ω' ∂P) * dist (Y ω) y ^ k) P ∧
        ∫ ω, (φX j ω - ∫ ω', φX j ω' ∂P) * dist (Y ω) y ^ k ∂P ≤ lam j ^ 3) ∧
      ¬ Summable (fun j : ℕ ↦
        ((∫ ω, (φX j ω - ∫ ω', φX j ω' ∂P) * dist (Y ω) y₀ ^ 2 ∂P) / lam j) ^ 2) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp_ne : p ≠ 0 := by
    intro h; have hv : (p : ℝ) = 0 := congrArg Subtype.val h; norm_num [p] at hv
  let P : Measure ℕ := geometricMeasure p
  let Ω_Y := Set.Icc (-1 : ℝ) 1
  have hcomp : CompactSpace Ω_Y := isCompact_iff_compactSpace.mp isCompact_Icc
  let y₀ : Ω_Y := ⟨0, by norm_num, by norm_num⟩
  let ym : Ω_Y := ⟨-1, by norm_num, by norm_num⟩
  let yp : Ω_Y := ⟨1, by norm_num, by norm_num⟩
  let lam : ℕ → ℝ := fun j ↦ (1 / 8 : ℝ) ^ (j + 1)
  let c : ℝ := √(1 / 52 : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 1 / 52 := Real.sq_sqrt (by norm_num)
  let φX : ℕ → ℕ → ℝ := fun j n ↦
    if n = 3 * j then -c
    else if n = 3 * j + 1 then 4 * c
    else if n = 3 * j + 2 then -4 * c
    else 0
  let Y : ℕ → Ω_Y := fun n ↦
    if n % 3 = 0 then ym
    else if n % 3 = 1 then y₀
    else yp
  have hφ_v0 (j : ℕ) : φX j (3 * j) = -c := by simp [φX]
  have hφ_v1 (j : ℕ) : φX j (3 * j + 1) = 4 * c := by simp [φX]
  have hφ_v2 (j : ℕ) : φX j (3 * j + 2) = -4 * c := by simp [φX]
  have hφ_other (j n : ℕ) (h0 : n ≠ 3 * j) (h1 : n ≠ 3 * j + 1) (h2 : n ≠ 3 * j + 2) :
      φX j n = 0 := by simp [φX, h0, h1, h2]
  have hp_prob (n : ℕ) : (1 - (p : ℝ)) ^ n * (p : ℝ) = (1 / 2 : ℝ) ^ (n + 1) := by
    have hp1 : (1 - (p : ℝ)) = 1 / 2 := by norm_num [p]
    have hp2 : (p : ℝ) = 1 / 2 := by norm_num [p]
    rw [hp1, hp2, pow_succ]
  have hpow0 (j : ℕ) : (1 / 2 : ℝ) ^ (3 * j + 1) = 4 * lam j := by
    simp only [lam]
    have h1 : (1 / 8 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ (3 * (j + 1)) := by
      rw [pow_mul]; norm_num
    have h2 : 3 * (j + 1) = (3 * j + 1) + 2 := by omega
    rw [h1, h2, pow_add]; norm_num; ring
  have hpow1 (j : ℕ) : (1 / 2 : ℝ) ^ (3 * j + 2) = 2 * lam j := by
    simp only [lam]
    have h1 : (1 / 8 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ (3 * (j + 1)) := by
      rw [pow_mul]; norm_num
    have h2 : 3 * (j + 1) = (3 * j + 2) + 1 := by omega
    rw [h1, h2, pow_succ]; ring
  have hpow2 (j : ℕ) : (1 / 2 : ℝ) ^ (3 * j + 3) = lam j := by
    simp only [lam]
    have h1 : (1 / 8 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ (3 * (j + 1)) := by
      rw [pow_mul]; norm_num
    have h2 : 3 * (j + 1) = 3 * j + 3 := by omega
    rw [h1, h2]
  have htsum_triple {g : ℕ → ℝ} (j : ℕ)
      (hg : ∀ n, n ≠ 3 * j → n ≠ 3 * j + 1 → n ≠ 3 * j + 2 → g n = 0) :
      ∑' n : ℕ, ((1 - (p : ℝ)) ^ n * (p : ℝ)) • g n =
        4 * lam j * g (3 * j) + 2 * lam j * g (3 * j + 1) + lam j * g (3 * j + 2) := by
    have h12 : 3 * j + 1 ≠ 3 * j + 2 := by omega
    rw [tsum_eq_sum (s := {3 * j, 3 * j + 1, 3 * j + 2})]
    · rw [Finset.sum_insert (by simp), Finset.sum_pair h12]
      simp only [smul_eq_mul, hp_prob, hpow0, hpow1, hpow2]
      ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [hg n hn.1 hn.2.1 hn.2.2, smul_zero]
  have hφ_int (j : ℕ) : Integrable (φX j) P := by
    rw [integrable_geometricMeasure_iff hp_ne]
    refine summable_of_ne_finset_zero (s := {3 * j, 3 * j + 1, 3 * j + 2}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hφ_other j n hn.1 hn.2.1 hn.2.2, norm_zero, mul_zero]
  have hφ_mean (j : ℕ) : ∫ n, φX j n ∂P = 0 := by
    rw [integral_geometricMeasure hp_ne, htsum_triple j (hφ_other j), hφ_v0, hφ_v1, hφ_v2]
    ring
  have hφ_orth (i j : ℕ) : ∫ n, φX i n * φX j n ∂P = if i = j then lam j else 0 := by
    rw [integral_geometricMeasure hp_ne]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl,
        htsum_triple i (fun n h0 h1 h2 ↦ by rw [hφ_other i n h0 h1 h2, mul_zero]),
        hφ_v0, hφ_v1, hφ_v2]
      calc 4 * lam i * (-c * -c) + 2 * lam i * (4 * c * (4 * c)) + lam i * (-4 * c * (-4 * c))
          = 52 * lam i * c ^ 2 := by ring
        _ = lam i := by rw [hc_sq]; ring
    · rw [ite_eq_right hij]
      have hzero (n : ℕ) : ((1 - (p : ℝ)) ^ n * (p : ℝ)) • (φX i n * φX j n) = 0 := by
        by_cases hn : n = 3 * i ∨ n = 3 * i + 1 ∨ n = 3 * i + 2
        · rcases hn with rfl | rfl | rfl
          · rw [hφ_other j (3 * i) (by omega) (by omega) (by omega), mul_zero, smul_zero]
          · rw [hφ_other j (3 * i + 1) (by omega) (by omega) (by omega), mul_zero, smul_zero]
          · rw [hφ_other j (3 * i + 2) (by omega) (by omega) (by omega), mul_zero, smul_zero]
        · push Not at hn
          rw [hφ_other i n hn.1 hn.2.1 hn.2.2, zero_mul, smul_zero]
      simp_rw [hzero, tsum_zero]
  have hY0 (j : ℕ) : Y (3 * j) = ym := by
    have hm : (3 * j) % 3 = 0 := by omega
    simp [Y, hm]
  have hY1 (j : ℕ) : Y (3 * j + 1) = y₀ := by
    have hm : (3 * j + 1) % 3 = 1 := by omega
    simp [Y, hm]
  have hY2 (j : ℕ) : Y (3 * j + 2) = yp := by
    have hm : (3 * j + 2) % 3 = 2 := by omega
    simp [Y, hm]
  have hlam_pos (j : ℕ) : 0 < lam j := by positivity
  have hlam_sum : Summable lam := by
    simpa only [lam, pow_succ'] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).mul_left (1 / 8)
  have hcov_eval (j : ℕ) (y : Ω_Y) (k : ℕ) :
      ∫ n, (φX j n - ∫ n', φX j n' ∂P) * dist (Y n) y ^ k ∂P =
        4 * c * lam j *
          (2 * dist y₀ y ^ k - dist ym y ^ k - dist yp y ^ k) := by
    simp_rw [hφ_mean j, sub_zero]
    rw [integral_geometricMeasure hp_ne,
      htsum_triple j (fun n h0 h1 h2 ↦ by rw [hφ_other j n h0 h1 h2, zero_mul]),
      hφ_v0, hφ_v1, hφ_v2, hY0, hY1, hY2]
    ring
  have hdist_ym (y : Ω_Y) : dist ym y = (y : ℝ) + 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [y.2.1] : (-1 : ℝ) - y ≤ 0)]
    ring
  have hdist_y0 (y : Ω_Y) : dist y₀ y = |(y : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]; simp [y₀]
  have hdist_yp (y : Ω_Y) : dist yp y = 1 - (y : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [y.2.2] : (0 : ℝ) ≤ 1 - y)]
  have hsmooth (j : ℕ) (y : Ω_Y) (k : ℕ) (hk : k = 1 ∨ k = 2) :
      Integrable (fun n ↦ (φX j n - ∫ n', φX j n' ∂P) * dist (Y n) y ^ k) P ∧
      ∫ n, (φX j n - ∫ n', φX j n' ∂P) * dist (Y n) y ^ k ∂P ≤ lam j ^ 3 := by
    refine ⟨?_, ?_⟩
    · rw [integrable_geometricMeasure_iff hp_ne]
      refine summable_of_ne_finset_zero (s := {3 * j, 3 * j + 1, 3 * j + 2}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [hφ_mean j, sub_zero, hφ_other j n hn.1 hn.2.1 hn.2.2, zero_mul, norm_zero, mul_zero]
    · rw [hcov_eval]
      have hneg_factor : 2 * dist y₀ y ^ k - dist ym y ^ k - dist yp y ^ k ≤ 0 := by
        rw [hdist_y0, hdist_ym, hdist_yp]
        have hy1 : (-1 : ℝ) ≤ y := y.2.1
        have hy2 : (y : ℝ) ≤ 1 := y.2.2
        rcases hk with rfl | rfl
        · simp only [pow_one]
          rcases le_or_gt 0 (y : ℝ) with hy0 | hy0
          · rw [abs_of_nonneg hy0]; linarith
          · rw [abs_of_neg hy0]; linarith
        · rw [sq_abs]; nlinarith
      have hnonpos : 4 * c * lam j * (2 * dist y₀ y ^ k - dist ym y ^ k - dist yp y ^ k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg_factor
      exact hnonpos.trans (pow_nonneg (hlam_pos j).le 3)
  have hdiv : ¬ Summable (fun j : ℕ ↦
      ((∫ n, (φX j n - ∫ n', φX j n' ∂P) * dist (Y n) y₀ ^ 2 ∂P) / lam j) ^ 2) := by
    have hconst : (fun j : ℕ ↦
        ((∫ n, (φX j n - ∫ n', φX j n' ∂P) * dist (Y n) y₀ ^ 2 ∂P) / lam j) ^ 2) =
        fun _ : ℕ ↦ 64 * c ^ 2 := by
      funext j
      rw [hcov_eval j y₀ 2, hdist_y0 y₀, hdist_ym y₀, hdist_yp y₀]
      have hlam_ne : lam j ≠ 0 := (hlam_pos j).ne'
      simp only [y₀, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        one_pow, mul_zero, zero_sub, sub_zero]
      field_simp [hlam_ne]
      ring
    rw [hconst]
    intro hsum
    have ht := hsum.tendsto_atTop_zero
    rw [hc_sq] at ht
    exact absurd ht (by norm_num)
  exact ⟨ℕ, Ω_Y, inferInstance, P, inferInstance, inferInstance, hcomp, lam, φX, Y, y₀,
    hlam_pos, hlam_sum, hφ_int, hφ_mean, hφ_orth, hsmooth, hdiv⟩

end Erratum3

/-! ### 4. Erratum 4 (`draft3.tex` lines 782–792, 1153–1175): `Θ(α_n^{1/2})` M-Estimator Rate -/

section Erratum4

private lemma coveringNumber_ball_unitIcc_le_two_div {δ ε : ℝ} (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let y₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    ((Metric.coveringNumber (Real.toNNReal (δ * ε)) (Metric.ball y₀ δ)).toNat : ℝ) ≤ 2 / ε := by
  intro y₀
  set R : ℝ := min δ 1
  have hR_pos : 0 < R := lt_min hδ zero_lt_one
  have hR_le_δ : R ≤ δ := min_le_left δ 1
  have hR_le_1 : R ≤ 1 := min_le_right δ 1
  let N : ℕ := Nat.ceil (1 / ε)
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let c_val : Fin N → ℝ := fun k ↦ -R + (2 * (k : ℝ) + 1) * R / (N : ℝ)
  have hc_lt (k : Fin N) : -R < c_val k ∧ c_val k < R := by
    have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor
    · simp only [c_val]
      have hpos : 0 < (2 * (k : ℝ) + 1) * R / (N : ℝ) := by positivity
      linarith
    · simp only [c_val]
      have hlt2R : (2 * (k : ℝ) + 1) * R / (N : ℝ) < 2 * R := by
        rw [div_lt_iff₀ hN_real_pos]; nlinarith
      linarith
  let pt : Fin N → Set.Icc (-1 : ℝ) 1 := fun k ↦
    ⟨c_val k, ⟨by linarith [(hc_lt k).1], by linarith [(hc_lt k).2]⟩⟩
  have hC_sub : Set.range pt ⊆ Metric.ball y₀ δ := by
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [pt, y₀, sub_zero, abs_lt]
    exact ⟨by linarith [(hc_lt k).1], by linarith [(hc_lt k).2]⟩
  have hC_cov : Metric.IsCover (Real.toNNReal (δ * ε)) (Metric.ball y₀ δ) (Set.range pt) := by
    intro y hy
    have hy_abs : |(y : ℝ)| < δ := by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, y₀] using hy
    have hy_R : -R ≤ (y : ℝ) ∧ (y : ℝ) ≤ R := by
      refine ⟨?_, le_min (le_of_lt (abs_lt.mp hy_abs).2) y.2.2⟩
      have h1 : -δ ≤ (y : ℝ) := le_of_lt (abs_lt.mp hy_abs).1
      have h2 : (-1 : ℝ) ≤ (y : ℝ) := y.2.1
      rcases le_total δ 1 with hle | hle
      · rw [show R = δ from min_eq_left hle]; exact h1
      · rw [show R = 1 from min_eq_right hle]; exact h2
    let u : ℝ := ((y : ℝ) + R) * (N : ℝ) / (2 * R)
    have hu_nonneg : 0 ≤ u := div_nonneg (mul_nonneg (by linarith [hy_R.1]) hN_real_pos.le)
      (by positivity)
    have hu_le_N : u ≤ (N : ℝ) := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * R)]
      nlinarith [hy_R.2]
    let k0 : ℕ := min (N - 1) ⌊u⌋₊
    have hk0_lt : k0 < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one)
    refine ⟨pt ⟨k0, hk0_lt⟩, ⟨⟨k0, hk0_lt⟩, rfl⟩, ?_⟩
    change edist y (pt ⟨k0, hk0_lt⟩) ≤ (Real.toNNReal (δ * ε) : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    have hRN_le : R / (N : ℝ) ≤ δ * ε := by
      rw [div_le_iff₀ hN_real_pos]
      have h1 : (1 : ℝ) ≤ ε * (N : ℝ) := (div_le_iff₀' hε0).mp (Nat.le_ceil (1 / ε))
      calc R ≤ δ * 1 := by linarith
        _ ≤ δ * (ε * (N : ℝ)) := mul_le_mul_of_nonneg_left h1 hδ.le
        _ = δ * ε * (N : ℝ) := by ring
    suffices hstep : |(y : ℝ) - c_val ⟨k0, hk0_lt⟩| ≤ R / (N : ℝ) from hstep.trans hRN_le
    rw [le_div_iff₀ hN_real_pos, ← abs_of_pos hN_real_pos, ← abs_mul]
    have hmul_eq : ((y : ℝ) - c_val ⟨k0, hk0_lt⟩) * (N : ℝ) =
        ((y : ℝ) + R) * (N : ℝ) - (2 * (k0 : ℝ) + 1) * R := by
      change ((y : ℝ) - (-R + (2 * (k0 : ℝ) + 1) * R / (N : ℝ))) * (N : ℝ) = _
      field_simp [hN_real_pos.ne']; ring
    rw [hmul_eq]
    by_cases hcmp : ⌊u⌋₊ ≤ N - 1
    · have hk0_eq : (k0 : ℝ) = (⌊u⌋₊ : ℝ) := by exact_mod_cast min_eq_right hcmp
      have hfl : (⌊u⌋₊ : ℝ) * (2 * R) ≤ ((y : ℝ) + R) * (N : ℝ) :=
        (le_div_iff₀ (by positivity : 0 < 2 * R)).mp (Nat.floor_le hu_nonneg)
      have hfu : ((y : ℝ) + R) * (N : ℝ) < ((⌊u⌋₊ : ℝ) + 1) * (2 * R) :=
        (div_lt_iff₀ (by positivity : 0 < 2 * R)).mp (Nat.lt_floor_add_one u)
      rw [hk0_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hk0_eq : k0 = N - 1 := min_eq_left (le_of_not_ge hcmp)
      have hge_N : (N : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast (by omega : N ≤ ⌊u⌋₊)
      have hu_eq_N : u = (N : ℝ) := le_antisymm hu_le_N (hge_N.trans (Nat.floor_le hu_nonneg))
      have hy_eq_R : (y : ℝ) = R := by
        have h1 : ((y : ℝ) + R) * (N : ℝ) = (N : ℝ) * (2 * R) :=
          (div_eq_iff (by positivity : (2 * R) ≠ 0)).mp hu_eq_N
        nlinarith
      have hN_cast : (k0 : ℝ) = (N : ℝ) - 1 := by
        rw [hk0_eq, Nat.cast_sub hN_pos, Nat.cast_one]
      rw [hy_eq_R, hN_cast]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcov_le : Metric.coveringNumber (Real.toNNReal (δ * ε)) (Metric.ball y₀ δ) ≤ (N : ℕ∞) := by
    refine (hC_cov.coveringNumber_le_encard hC_sub).trans ?_
    have hfin : (Set.range pt).encard ≤ (Finset.univ.image pt : Set (Set.Icc (-1 : ℝ) 1)).encard :=
      Set.encard_le_encard fun _ ⟨k, hk⟩ ↦
        hk ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_univ k))
    refine hfin.trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Finset.card_image_le.trans_eq (by simp))
  have htoNat : (Metric.coveringNumber (Real.toNNReal (δ * ε)) (Metric.ball y₀ δ)).toNat ≤ N :=
    Nat.cast_le.mp ((ENat.natCast_toNat (hcov_le.trans_lt (ENat.natCast_lt_top N)).ne).symm ▸
      hcov_le)
  have hN_le : (N : ℝ) ≤ 2 / ε := (Nat.ceil_lt_add_one (by positivity)).le.trans <| by
    rw [div_add_one hε0.ne', div_le_div_iff₀ hε0 hε0]; nlinarith
  exact (Nat.cast_le.mpr htoNat).trans hN_le

private lemma integrableOn_and_entropy_ball_unitIcc_le {δ : ℝ} (hδ : 0 < δ) :
    let y₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    IntegrableOn
      (fun ε : ℝ ↦ √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε))
        (Metric.ball y₀ δ)).toNat : ℝ))) (Set.Ioc 0 1) ∧
    ∫ ε in Set.Ioc 0 1, √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε))
        (Metric.ball y₀ δ)).toNat : ℝ)) ≤ 2 * √2 := by
  intro y₀
  have hcomp : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have htb : TotallyBounded (Metric.ball y₀ δ) :=
    TotallyBounded.subset (by simp) isCompact_univ.totallyBounded
  have hne_top {r : ℝ≥0} (hr : 0 < r) : Metric.coveringNumber r (Metric.ball y₀ δ) ≠ ⊤ := by
    obtain ⟨C, hCB, hC_fin, hC_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr.ne' htb
    exact ((hC_cov.coveringNumber_le_encard hCB).trans_lt (Set.encard_lt_top_iff.mpr hC_fin)).ne
  let g : ℝ → ℝ := fun ε ↦
    √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε)) (Metric.ball y₀ δ)).toNat : ℝ))
  have hanti : AntitoneOn g (Set.Ioi 0) := fun ε₁ hε₁ ε₂ hε₂ hle ↦ by
    have hr1 : 0 < Real.toNNReal (δ * ε₁) := Real.toNNReal_pos.mpr (mul_pos hδ hε₁)
    have hr2 : 0 < Real.toNNReal (δ * ε₂) := Real.toNNReal_pos.mpr (mul_pos hδ hε₂)
    have hnat : (Metric.coveringNumber (Real.toNNReal (δ * ε₂)) (Metric.ball y₀ δ)).toNat ≤
        (Metric.coveringNumber (Real.toNNReal (δ * ε₁)) (Metric.ball y₀ δ)).toNat :=
      ENat.toNat_le_toNat (Metric.coveringNumber_anti
        (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hle hδ.le))) (hne_top hr1)
    have hpos : 0 < (Metric.coveringNumber (Real.toNNReal (δ * ε₂)) (Metric.ball y₀ δ)).toNat :=
      Nat.pos_of_ne_zero fun h0 ↦
        (Metric.coveringNumber_pos_iff.mpr ⟨y₀, Metric.mem_ball_self hδ⟩).ne'
          ((ENat.natCast_toNat (hne_top hr2)).symm.trans (by simp [h0]))
    exact Real.sqrt_le_sqrt (add_le_add_right
      (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hnat)) 1)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1)) := by
    have hmeas_k (k : ℕ) : Measurable (fun ε : ℝ ↦ g (max ε (1 / (k + 1 : ℝ)))) := by
      have hk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      exact Antitone.measurable fun ε₁ ε₂ hle ↦
        hanti (lt_of_lt_of_le hk (le_max_right _ _)) (lt_of_lt_of_le hk (le_max_right _ _))
          (max_le_max_right _ hle)
    have htend : ∀ᵐ ε ∂(volume.restrict (Set.Ioc 0 1)),
        Tendsto (fun k : ℕ ↦ g (max ε (1 / (k + 1 : ℝ)))) atTop (𝓝 (g ε)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun ε hε ↦ ?_
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε.1
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      dsimp only
      rw [max_eq_left <| (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hK.le]
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmeas_k k).aestronglyMeasurable) htend
  let dom : ℝ → ℝ := fun ε ↦ √2 * ε ^ (-(1 / 2 : ℝ))
  have hdom_int : IntegrableOn dom (Set.Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul √2
  have hg_le_dom {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) : g ε ≤ dom ε := by
    have hpos_cov : 0 < ((Metric.coveringNumber (Real.toNNReal (δ * ε))
        (Metric.ball y₀ δ)).toNat : ℝ) :=
      Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 ↦
        (Metric.coveringNumber_pos_iff.mpr ⟨y₀, Metric.mem_ball_self hδ⟩).ne'
          ((ENat.natCast_toNat (hne_top (Real.toNNReal_pos.mpr (mul_pos hδ hε.1)))).symm.trans
            (by simp [h0]))
    have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε))
        (Metric.ball y₀ δ)).toNat : ℝ) ≤ Real.log (2 / ε) :=
      Real.log_le_log hpos_cov (coveringNumber_ball_unitIcc_le_two_div hδ hε.1 hε.2)
    have hlog_sub : Real.log (2 / ε) ≤ 2 / ε - 1 :=
      Real.log_le_sub_one_of_pos (div_pos zero_lt_two hε.1)
    have h1 : g ε ≤ √(2 * ε⁻¹) := Real.sqrt_le_sqrt (by rw [div_eq_mul_inv] at *; linarith)
    refine h1.trans_eq ?_
    simp only [dom]
    rw [Real.sqrt_mul zero_le_two]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le]
  have hg_int : IntegrableOn g (Set.Ioc 0 1) := by
    refine hdom_int.mono' hg_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun ε hε ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hg_le_dom hε)
  refine ⟨hg_int, ?_⟩
  have hint_le : ∫ ε in Set.Ioc 0 1, g ε ≤ ∫ ε in Set.Ioc 0 1, dom ε :=
    setIntegral_mono_on hg_int hdom_int measurableSet_Ioc fun ε hε ↦ hg_le_dom hε
  have hdom_eval : ∫ ε in Set.Ioc 0 1, dom ε = 2 * √2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [dom]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  exact hint_le.trans_eq hdom_eval

/-- **Counterexample to Erratum 4 (`draft3.tex` lines 782–792, 1153–1175)**:
there exist a compact metric space `(Ω_Y, d_Y)`, a point `y₀ ∈ Ω_Y`, and a population objective
`J : Ω_Y → ℝ` satisfying well-separated uniqueness of `y₀`, uniformly bounded local Dudley metric
entropy integrals over `Metric.ball y₀ δ` for all `δ > 0`, and global quadratic curvature
`dist y y₀ ^ 2 ≤ J y - J y₀` (`β = 2`), such that for every rate sequence `α : ℕ → ℝ` tending to
`0` with `0 < α n ≤ 1 / 2`, there exist perturbed objectives `J_seq : ℕ → Ω_Y → ℝ` with unique
global minimizers `y_seq : ℕ → Ω_Y` satisfying uniform objective error `|J_seq n y - J y| ≤ α n`,
yet `dist (y_seq n) y₀ = √(α n / 2)` so `dist (y_seq n) y₀ / α n → ∞` as `n → ∞` — refuting the
claimed linear rate `O(α_n)` in general quadratic M-estimation without Lipschitz modulus control on
the objective perturbation increments. -/
theorem exists_theorem8_rate_not_linear_counterexample :
    ∃ (Ω_Y : Type) (_ : MetricSpace Ω_Y) (_ : CompactSpace Ω_Y)
      (y₀ : Ω_Y) (J : Ω_Y → ℝ),
      (∀ y : Ω_Y, y ≠ y₀ → J y₀ < J y) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y : Ω_Y, ε < dist y y₀ → δ ≤ J y - J y₀) ∧
      (∃ C > 0, ∀ δ > 0,
        IntegrableOn (fun ε : ℝ ↦ √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε))
          (Metric.ball y₀ δ)).toNat : ℝ))) (Set.Ioc 0 1) ∧
        ∫ ε in Set.Ioc 0 1, √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε))
          (Metric.ball y₀ δ)).toNat : ℝ)) ≤ C) ∧
      (∀ y : Ω_Y, dist y y₀ ^ 2 ≤ J y - J y₀) ∧
      (∀ α : ℕ → ℝ, (∀ n, 0 < α n ∧ α n ≤ 1 / 2) → Tendsto α atTop (𝓝 0) →
        ∃ (J_seq : ℕ → Ω_Y → ℝ) (y_seq : ℕ → Ω_Y),
          (∀ n, ∀ y : Ω_Y, y ≠ y_seq n → J_seq n (y_seq n) < J_seq n y) ∧
          (∀ n y, |J_seq n y - J y| ≤ α n) ∧
          (∀ n, dist (y_seq n) y₀ = √(α n / 2)) ∧
          Tendsto (fun n ↦ dist (y_seq n) y₀ / α n) atTop atTop) := by
  let Ω_Y := Set.Icc (-1 : ℝ) 1
  have hcomp : CompactSpace Ω_Y := isCompact_iff_compactSpace.mp isCompact_Icc
  let y₀ : Ω_Y := ⟨0, by norm_num, by norm_num⟩
  let J : Ω_Y → ℝ := fun y ↦ (y : ℝ) ^ 2
  have hdist_y0 (y : Ω_Y) : dist y y₀ = |(y : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]; simp [y₀]
  have hJ_uniq (y : Ω_Y) (hne : y ≠ y₀) : J y₀ < J y := by
    have hy0 : (y : ℝ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
    simp only [J, y₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_pos_of_ne_zero hy0
  have hJ_sep (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ y : Ω_Y, ε < dist y y₀ → δ ≤ J y - J y₀ := by
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy ↦ ?_⟩
    rw [hdist_y0] at hy
    simp only [J, y₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [← sq_abs (y : ℝ)]
    nlinarith [abs_nonneg (y : ℝ)]
  have hentropy : ∃ C > 0, ∀ δ > 0,
      IntegrableOn (fun ε : ℝ ↦ √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε))
        (Metric.ball y₀ δ)).toNat : ℝ))) (Set.Ioc 0 1) ∧
      ∫ ε in Set.Ioc 0 1, √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ * ε))
        (Metric.ball y₀ δ)).toNat : ℝ)) ≤ C :=
    ⟨2 * √2, by positivity, fun δ hδ ↦ integrableOn_and_entropy_ball_unitIcc_le hδ⟩
  have hcurv (y : Ω_Y) : dist y y₀ ^ 2 ≤ J y - J y₀ := by
    rw [hdist_y0, sq_abs]
    simp [J, y₀]
  refine ⟨Ω_Y, inferInstance, hcomp, y₀, J, hJ_uniq, hJ_sep, hentropy, hcurv, ?_⟩
  intro α hα hα_tend
  let r : ℕ → ℝ := fun n ↦ √(α n / 2)
  have hr_pos (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (div_pos (hα n).1 zero_lt_two)
  have hr_sq (n : ℕ) : (r n) ^ 2 = α n / 2 := Real.sq_sqrt (div_nonneg (hα n).1.le zero_le_two)
  have hr_le_half (n : ℕ) : r n ≤ 1 / 2 := by
    have h1 : α n / 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [(hα n).2]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, h1⟩)
  let y_seq : ℕ → Ω_Y := fun n ↦ ⟨r n, ⟨by linarith [hr_pos n], by linarith [hr_le_half n]⟩⟩
  let J_seq : ℕ → Ω_Y → ℝ := fun n y ↦
    (y : ℝ) ^ 2 - α n * max 0 (1 - |(y : ℝ) - r n| / r n)
  have hJn_min (n : ℕ) (y : Ω_Y) (hne : y ≠ y_seq n) : J_seq n (y_seq n) < J_seq n y := by
    have hy_ne : (y : ℝ) ≠ r n := fun h ↦ hne (Subtype.ext h)
    have hα_eq : α n = 2 * (r n) ^ 2 := by linarith [hr_sq n]
    have hmin_val : J_seq n (y_seq n) = -(r n) ^ 2 := by
      simp only [J_seq, y_seq, sub_self, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one,
        mul_one, hα_eq]
      ring
    rw [hmin_val]
    simp only [J_seq, hα_eq]
    by_cases htent : 1 - |(y : ℝ) - r n| / r n ≤ 0
    · rw [max_eq_left htent, mul_zero, sub_zero]
      nlinarith [sq_nonneg (y : ℝ), sq_pos_of_pos (hr_pos n)]
    · push Not at htent
      rw [max_eq_right htent.le]
      have hprod : 2 * (r n) ^ 2 * (1 - |(y : ℝ) - r n| / r n) =
          2 * (r n) ^ 2 - 2 * r n * |(y : ℝ) - r n| := by
        field_simp [(hr_pos n).ne']
      rw [hprod]
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)]
        have hpos_sq : 0 < ((y : ℝ) - r n) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy_ne)
        nlinarith
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        nlinarith [hr_pos n]
  have hJn_err (n : ℕ) (y : Ω_Y) : |J_seq n y - J y| ≤ α n := by
    have hdiff : J_seq n y - J y = -(α n * max 0 (1 - |(y : ℝ) - r n| / r n)) := by
      simp only [J_seq, J]; ring
    have hmax_nonneg : 0 ≤ max (0 : ℝ) (1 - |(y : ℝ) - r n| / r n) := le_max_left _ _
    have hmax_le_one : max (0 : ℝ) (1 - |(y : ℝ) - r n| / r n) ≤ 1 :=
      max_le zero_le_one (by linarith [div_nonneg (abs_nonneg ((y : ℝ) - r n)) (hr_pos n).le])
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (hα n).1.le hmax_nonneg)]
    nlinarith [(hα n).1]
  have hdist_yn (n : ℕ) : dist (y_seq n) y₀ = √(α n / 2) := by
    rw [hdist_y0]
    exact abs_of_pos (hr_pos n)
  have hdiv_tend : Tendsto (fun n ↦ dist (y_seq n) y₀ / α n) atTop atTop := by
    have hfun : (fun n ↦ dist (y_seq n) y₀ / α n) = fun n ↦ (√(2 * α n))⁻¹ := by
      funext n
      rw [hdist_yn n]
      have hα_pos : 0 < α n := (hα n).1
      have hsqrt_pos : 0 < √(2 * α n) := Real.sqrt_pos.mpr (by positivity)
      rw [div_eq_iff hα_pos.ne', eq_inv_mul_iff_mul_eq₀ hsqrt_pos.ne']
      calc √(2 * α n) * √(α n / 2)
          = √((2 * α n) * (α n / 2)) := (Real.sqrt_mul (by positivity) _).symm
        _ = √((α n) ^ 2) := by congr 1; ring
        _ = α n := Real.sqrt_sq hα_pos.le
    rw [hfun]
    have h2α_zero : Tendsto (fun n ↦ 2 * α n) atTop (𝓝 0) := by
      simpa using hα_tend.const_mul 2
    have hsqrt_zero : Tendsto (fun n ↦ √(2 * α n)) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp h2α_zero
    have hsqrt_gt : Tendsto (fun n ↦ √(2 * α n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsqrt_zero,
        Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (mul_pos zero_lt_two (hα n).1)⟩
    exact tendsto_inv_nhdsGT_zero.comp hsqrt_gt
  exact ⟨J_seq, y_seq, hJn_min, hJn_err, hdist_yn, hdiv_tend⟩

end Erratum4

/-! ### 5. Erratum 5 (`draft3.tex` line 556): Inhomogeneous Linear Kernel with `c < 0` -/

/-- **Counterexample to Erratum 5 (`draft3.tex` line 556)**: for every negative constant `c < 0`
and every dimension `p : ℕ`, the inhomogeneous linear kernel `κ(x₁, x₂) = c + ⟪x₁, x₂⟫_ℝ` on
`EuclideanSpace ℝ (Fin p)` fails to be positive semidefinite (evaluating on the singleton `0`
with weight `1` yields `c < 0`). -/
theorem not_posSemidef_linearKernel_of_neg {c : ℝ} (hc : c < 0) (p : ℕ) :
    ¬ Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin p) ↦ c + ⟪x, y⟫_ℝ) := by
  intro hpsd
  have hnn := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2
    (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin p))) (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [Fin.sum_univ_one, star_trivial, one_mul, mul_one, inner_zero_left, add_zero] at hnn
  linarith

/-! ### 6. Erratum 6 (`draft3.tex` lines 588–590): Un-squared Distance Kernel `d_Y` vs `d_Y^2` -/

/-- **Counterexample to Erratum 6 (`draft3.tex` lines 588–590)**: on the separable negative-type
metric space `Ω_Y = Set.Icc (0 : ℝ) 4` (`y₀ = 0`), the un-squared Gromov distance kernel
`κ(y, y') = (dist y y₀ + dist y' y₀ - dist y y') / 2` generates a complete real scalar RKHS `H`,
yet its feature map `y ↦ RKHS.kerFun H y 1` fails to be an `Isometry` with respect to `dist`
(since `‖κ(·, 4) - κ(·, 0)‖ = √4 = 2 ≠ 4 = dist 4 0`). -/
theorem exists_gromovDistanceKernel_dist_not_isometry :
    let Ω_Y := Set.Icc (0 : ℝ) 4
    let y₀ : Ω_Y := ⟨0, by norm_num, by norm_num⟩
    TopologicalSpace.SeparableSpace Ω_Y ∧
    IsNegativeType Ω_Y (fun y y' ↦ dist y y') ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H Ω_Y ℝ),
      (∀ y y', RKHS.kernel H y y' 1 = gromovDistanceKernel (fun a b : Ω_Y ↦ dist a b) y₀ y y') ∧
      ¬ Isometry (fun y : Ω_Y ↦ RKHS.kerFun H y 1) := by
  let Ω_Y := Set.Icc (0 : ℝ) 4
  let y₀ : Ω_Y := ⟨0, by norm_num, by norm_num⟩
  let y₄ : Ω_Y := ⟨4, by norm_num, by norm_num⟩
  have hsep : TopologicalSpace.SeparableSpace Ω_Y := inferInstance
  have hneg : IsNegativeType Ω_Y (fun y y' ↦ dist y y') := by
    rw [isNegativeType_iff]
    refine ⟨fun x y ↦ dist_comm x y, fun n _ z α hα ↦ ?_⟩
    have hid (a b : Ω_Y) : dist a b = (a : ℝ) + (b : ℝ) - 2 * min (a : ℝ) (b : ℝ) := by
      change |(a : ℝ) - (b : ℝ)| = _
      rcases le_total (a : ℝ) (b : ℝ) with hab | hab
      · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
      · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab)]; ring
    have hlin : ∑ i : Fin n, ∑ j : Fin n, α i * α j * ((z i : ℝ) + (z j : ℝ)) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, α i * α j * (z i : ℝ)) =
          (∑ i : Fin n, α i * (z i : ℝ)) * (∑ j : Fin n, α j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ i : Fin n, ∑ j : Fin n, α i * α j * (z j : ℝ)) =
          (∑ i : Fin n, α i) * (∑ j : Fin n, α j * (z j : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, hα, mul_zero, zero_mul, add_zero]
    have hmin_int (a b : Ω_Y) : min (a : ℝ) (b : ℝ) =
        ∫ t in Set.Ioc (0 : ℝ) 4,
          (Set.Ioc 0 (a : ℝ)).indicator (1 : ℝ → ℝ) t *
          (Set.Ioc 0 (b : ℝ)).indicator (1 : ℝ → ℝ) t := by
      have hind_eq : (fun t : ℝ ↦ (Set.Ioc 0 (a : ℝ)).indicator (1 : ℝ → ℝ) t *
            (Set.Ioc 0 (b : ℝ)).indicator (1 : ℝ → ℝ) t) =
          (Set.Ioc 0 (min (a : ℝ) (b : ℝ))).indicator (1 : ℝ → ℝ) := by
        funext t
        by_cases ht : t ∈ Set.Ioc 0 (min (a : ℝ) (b : ℝ))
        · have ha : t ∈ Set.Ioc 0 (a : ℝ) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
          have hb : t ∈ Set.Ioc 0 (b : ℝ) := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
          simp [ht, ha, hb]
        · rw [Set.indicator_of_notMem ht]
          simp only [Set.mem_Ioc, le_min_iff, not_and_or] at ht
          rcases ht with h0 | (ha | hb)
          · have hna : t ∉ Set.Ioc 0 (a : ℝ) := fun h ↦ h0 h.1
            simp [hna]
          · have hna : t ∉ Set.Ioc 0 (a : ℝ) := fun h ↦ ha h.2
            simp [hna]
          · have hnb : t ∉ Set.Ioc 0 (b : ℝ) := fun h ↦ hb h.2
            simp [hnb]
      have hsub : Set.Ioc 0 (min (a : ℝ) (b : ℝ)) ⊆ Set.Ioc 0 4 :=
        Set.Ioc_subset_Ioc_right ((min_le_left _ _).trans a.2.2)
      rw [hind_eq, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
        sub_zero]
      exact (max_eq_left (le_min a.2.1 b.2.1)).symm
    have hmin_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, α i * α j * min (z i : ℝ) (z j : ℝ) := by
      have hsq_eq : ∫ t in Set.Ioc (0 : ℝ) 4,
            (∑ i : Fin n, α i * (Set.Ioc 0 (z i : ℝ)).indicator (1 : ℝ → ℝ) t) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, α i * α j * min (z i : ℝ) (z j : ℝ) := by
        have hexp (t : ℝ) :
            (∑ i : Fin n, α i * (Set.Ioc 0 (z i : ℝ)).indicator (1 : ℝ → ℝ) t) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, α i * α j *
              ((Set.Ioc 0 (z i : ℝ)).indicator (1 : ℝ → ℝ) t *
               (Set.Ioc 0 (z j : ℝ)).indicator (1 : ℝ → ℝ) t) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hexp]
        have hij_int (i j : Fin n) : IntegrableOn (fun t : ℝ ↦ α i * α j *
            ((Set.Ioc 0 (z i : ℝ)).indicator (1 : ℝ → ℝ) t *
             (Set.Ioc 0 (z j : ℝ)).indicator (1 : ℝ → ℝ) t)) (Set.Ioc 0 4) volume := by
          have hind_m : AEStronglyMeasurable (fun t : ℝ ↦
              (Set.Ioc 0 (z i : ℝ)).indicator (1 : ℝ → ℝ) t *
              (Set.Ioc 0 (z j : ℝ)).indicator (1 : ℝ → ℝ) t) (volume.restrict (Set.Ioc 0 4)) :=
            ((measurable_one.indicator measurableSet_Ioc).mul
              (measurable_one.indicator measurableSet_Ioc)).aestronglyMeasurable
          exact ((integrableOn_const (hs := by simp [Real.volume_Ioc]) (C := (1 : ℝ))).mono' hind_m
            (Eventually.of_forall fun t ↦ by
              by_cases hi : t ∈ Set.Ioc 0 (z i : ℝ) <;>
                by_cases hj : t ∈ Set.Ioc 0 (z j : ℝ) <;> simp [hi, hj])).const_mul _
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hij_int i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ hij_int i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, ← hmin_int (z i) (z j)]
      rw [← hsq_eq]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have htot : (∑ i : Fin n, ∑ j : Fin n, α i * α j * dist (z i) (z j)) =
        (∑ i : Fin n, ∑ j : Fin n, α i * α j * ((z i : ℝ) + (z j : ℝ))) -
          2 * ∑ i : Fin n, ∑ j : Fin n, α i * α j * min (z i : ℝ) (z j : ℝ) := by
      simp_rw [hid, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  obtain ⟨H, _, _, _, _, hker, hsqrt⟩ :=
    exists_rkhs_sqrt_dist_isometry_of_isNegativeType hneg (fun y ↦ dist_self y) y₀
  refine ⟨hsep, hneg, H, inferInstance, inferInstance, inferInstance, inferInstance, hker,
    fun hiso ↦ ?_⟩
  have h1 := hiso.dist_eq y₄ y₀
  rw [dist_eq_norm, hsqrt y₄ y₀] at h1
  have hd4 : dist y₄ y₀ = 4 := by
    change |(4 : ℝ) - 0| = 4; norm_num
  rw [hd4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h1
  norm_num at h1

/-! ### 8. Erratum 8 (`draft3.tex` lines 660, 683): Matrix Coordinate & Regularization Scaling -/

section Erratum8

/-- **Counterexample to Erratum 8 (`draft3.tex` lines 660 & 683)**:
for `n = 2`, the scalar linear-kernel RKHS on `ℝ`, sample covariates `X = (-1, 1)`, responses
`Y = (0, 2)`, evaluation point `x = 1`, `y = 0`, and `ε = 1`:
1. `G := centeredGramMatrix M X = !![1, -1; -1, 1]` has Moore–Penrose pseudoinverse
   `G_pinv := (4 : ℝ)⁻¹ • G` (`G * G_pinv * G = G`, `G_pinv * G * G_pinv = G_pinv`, with symmetric
   products);
2. there exists a spanning coordinate vector `c_x : Fin 2 → ℝ` for `k(·, 1) - μ̂_X` in the centered
   sample system, and the true empirical Tikhonov objective equals `3`;
3. for *every* spanning coordinate `c_x` of `k(·, 1) - μ̂_X`, the unscaled formula of
   `draft3.tex:683` using `(G + ε I_n)⁻¹` evaluates to `10 / 3 ≠ 3` (whereas
   `empTikhonovObjective_eq_matrix_form_of_span` with `(G + n * ε • I_n)⁻¹` yields `3`);
4. the `draft3.tex:660` pseudoinverse coordinate matrix `(2⁻¹ • G_pinv)` fails the projection
   identity on the range vector `![1, -1]` (`((2⁻¹ • G) * (2⁻¹ • G_pinv)) *ᵥ ![1, -1] ≠ ![1, -1]`),
   whereas `(2 • G_pinv)` satisfies `((2⁻¹ • G) * (2 • G_pinv)) *ᵥ ![1, -1] = ![1, -1]`. -/
theorem exists_sec42_matrix_scaling_mismatch_counterexample :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M ℝ ℝ),
      let X : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
      let Y : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 2
      let G := centeredGramMatrix M X
      let G_pinv : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ)⁻¹ • G
      let h_Y : Fin 2 → ℝ := fun i ↦ dist (Y i) (0 : ℝ) ^ 2
      (G * G_pinv * G = G ∧ G_pinv * G * G_pinv = G_pinv ∧
        (G * G_pinv).IsSymm ∧ (G_pinv * G).IsSymm) ∧
      (∃ c_x : Fin 2 → ℝ,
        RKHS.kerFun M 1 1 - empFeatureMean M X = spanCoordMap (empCenteredFeature M X) c_x) ∧
      empTikhonovObjective M X Y zero_lt_one 1 0 = 3 ∧
      (∀ c_x : Fin 2 → ℝ,
        RKHS.kerFun M 1 1 - empFeatureMean M X = spanCoordMap (empCenteredFeature M X) c_x →
        (2 : ℝ)⁻¹ * (∑ i : Fin 2, h_Y i) +
          dotProduct h_Y ((G * (G + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).mulVec c_x) =
          10 / 3 ∧
        (2 : ℝ)⁻¹ * (∑ i : Fin 2, h_Y i) +
          dotProduct h_Y ((G * (G + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).mulVec c_x) ≠
          empTikhonovObjective M X Y zero_lt_one 1 0) ∧
      (((2 : ℝ)⁻¹ • G) * ((2 : ℝ)⁻¹ • G_pinv)).mulVec ![1, -1] ≠ ![1, -1] ∧
      (((2 : ℝ)⁻¹ • G) * ((2 : ℝ) • G_pinv)).mulVec ![1, -1] = ![1, -1] := by
  let k : Matrix ℝ ℝ ℝ := Matrix.of fun a b ↦ a * b
  have hk_psd : k.PosSemidef :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := id) fun a b ↦ by
      simp [k, RCLike.inner_apply, mul_comm]
  let K : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) := TauCeti.positiveDefiniteKernelOperator k
  have hK : K.PosSemidef := TauCeti.posSemidef_positiveDefiniteKernelOperator hk_psd
  let : Fact K.PosSemidef := ⟨hK⟩
  let M := RKHS.OfKernel K
  have hMker : ∀ a b : ℝ, RKHS.kernel M a b 1 = a * b := fun a b ↦ by
    change (RKHS.kernel (RKHS.OfKernel K) a b) 1 = a * b
    rw [RKHS.OfKernel.kernel_ofKernel]
    simpa [K, k] using TauCeti.positiveDefiniteKernelOperator_apply k a b (1 : ℝ)
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
  let Y : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 2
  let G := centeredGramMatrix M X
  let G_pinv : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ)⁻¹ • G
  let h_Y : Fin 2 → ℝ := fun i ↦ dist (Y i) (0 : ℝ) ^ 2
  have hneg : RKHS.kerFun M (-1) 1 + RKHS.kerFun M 1 1 = 0 := by
    have hsq : ‖RKHS.kerFun M (-1) 1 + RKHS.kerFun M 1 1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, RKHS.norm_sq_kerFun_one, RKHS.norm_sq_kerFun_one,
        RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, hMker, hMker, hMker]
      norm_num
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hmean_zero : empFeatureMean M X = 0 := by
    rw [empFeatureMean_def, Fin.sum_univ_two]
    simp only [X, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hneg, smul_zero]
  have hfeat (i : Fin 2) : empCenteredFeature M X i = RKHS.kerFun M (X i) 1 := by
    rw [empCenteredFeature_def, hmean_zero, sub_zero]
  have hG00 : G 0 0 = 1 := by
    change centeredGramMatrix M X 0 0 = 1
    rw [centeredGramMatrix_apply_eq_inner, hfeat, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply,
      hMker]
    simp [X]
  have hG01 : G 0 1 = -1 := by
    change centeredGramMatrix M X 0 1 = -1
    rw [centeredGramMatrix_apply_eq_inner, hfeat, hfeat, RKHS.inner_kerFun_one_real,
      RKHS.kerFun_apply, hMker]
    simp [X]
  have hG10 : G 1 0 = -1 := by
    have hsym := congrFun (congrFun (centeredGramMatrix_isSymm M X).eq 0) 1
    simpa [G, Matrix.transpose_apply, hG01] using hsym
  have hG11 : G 1 1 = 1 := by
    change centeredGramMatrix M X 1 1 = 1
    rw [centeredGramMatrix_apply_eq_inner, hfeat, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply,
      hMker]
    simp [X]
  have hG_mat : G = !![1, -1; -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hG00, hG01, hG10, hG11]
  have hmp1 : G * G_pinv * G = G := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_pinv, hG_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmp2 : G_pinv * G * G_pinv = G_pinv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_pinv, hG_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmp3 : (G * G_pinv).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_pinv, hG_mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hmp4 : (G_pinv * G).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_pinv, hG_mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hspan_ex : ∃ c_x : Fin 2 → ℝ,
      RKHS.kerFun M 1 1 - empFeatureMean M X = spanCoordMap (empCenteredFeature M X) c_x := by
    refine ⟨![0, 1], ?_⟩
    rw [hmean_zero, sub_zero, spanCoordMap_apply, Fin.sum_univ_two, hfeat 0, hfeat 1]
    simp [X]
  have hR_apply (i : Fin 2) :
      (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one)
        ((4 : ℝ)⁻¹ • empCenteredFeature M X i) = (2 : ℝ)⁻¹ • empCenteredFeature M X i := by
    have hneg_feat : empCenteredFeature M X 0 + empCenteredFeature M X 1 = 0 := by
      simpa [Fin.sum_univ_two] using sum_empCenteredFeature M two_pos X
    have hf1 : empCenteredFeature M X 1 = -empCenteredFeature M X 0 :=
      eq_neg_of_add_eq_zero_right hneg_feat
    fin_cases i
    · change (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one)
        ((4 : ℝ)⁻¹ • empCenteredFeature M X 0) = (2 : ℝ)⁻¹ • empCenteredFeature M X 0
      rw [ContinuousLinearMap.posAddSmulEquiv_apply, empCenteredCovOp_apply, Fin.sum_univ_two,
        one_smul, real_inner_smul_right, real_inner_smul_right,
        ← centeredGramMatrix_apply_eq_inner, ← centeredGramMatrix_apply_eq_inner,
        show centeredGramMatrix M X 0 0 = 1 from hG00,
        show centeredGramMatrix M X 1 0 = -1 from hG10, hf1]
      norm_num; module
    · change (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one)
        ((4 : ℝ)⁻¹ • empCenteredFeature M X 1) = (2 : ℝ)⁻¹ • empCenteredFeature M X 1
      rw [ContinuousLinearMap.posAddSmulEquiv_apply, empCenteredCovOp_apply, Fin.sum_univ_two,
        one_smul, real_inner_smul_right, real_inner_smul_right,
        ← centeredGramMatrix_apply_eq_inner, ← centeredGramMatrix_apply_eq_inner,
        show centeredGramMatrix M X 0 1 = -1 from hG01,
        show centeredGramMatrix M X 1 1 = 1 from hG11, hf1]
      norm_num; module
  have hR_symm (i : Fin 2) :
      (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one).symm
        ((2 : ℝ)⁻¹ • empCenteredFeature M X i) = (4 : ℝ)⁻¹ • empCenteredFeature M X i := by
    rw [← hR_apply i, ContinuousLinearEquiv.symm_apply_apply]
  have hw_eval (i : Fin 2) : empTikhonovWeights M X zero_lt_one 1 i =
      (2 : ℝ)⁻¹ + (4 : ℝ)⁻¹ * (1 * X i) := by
    rw [empTikhonovWeights_def, hmean_zero, sub_zero]
    have h2 : ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2, hR_symm i, real_inner_smul_right, hfeat, RKHS.inner_kerFun_one_real,
      RKHS.kerFun_apply, hMker]
    ring
  have hw0 : empTikhonovWeights M X zero_lt_one 1 0 = 1 / 4 := by
    rw [hw_eval 0]; simp [X]; norm_num
  have hw1 : empTikhonovWeights M X zero_lt_one 1 1 = 3 / 4 := by
    rw [hw_eval 1]; simp [X]; norm_num
  have hobj : empTikhonovObjective M X Y zero_lt_one 1 0 = 3 := by
    rw [empTikhonovObjective_eq_sum_weights, Fin.sum_univ_two, hw0, hw1]
    simp only [Y, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Real.dist_eq]
    norm_num
  have hunscaled (c_x : Fin 2 → ℝ)
      (hcx : RKHS.kerFun M 1 1 - empFeatureMean M X =
        spanCoordMap (empCenteredFeature M X) c_x) :
      (2 : ℝ)⁻¹ * (∑ i : Fin 2, h_Y i) +
          dotProduct h_Y ((G * (G + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).mulVec c_x) =
          10 / 3 ∧
        (2 : ℝ)⁻¹ * (∑ i : Fin 2, h_Y i) +
          dotProduct h_Y ((G * (G + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).mulVec c_x) ≠
          empTikhonovObjective M X Y zero_lt_one 1 0 := by
    have hcx_diff : c_x 1 - c_x 0 = 1 := by
      have hin := congrArg (fun f : M ↦ ⟪f, RKHS.kerFun M 1 1⟫_ℝ) hcx
      rw [hmean_zero, sub_zero, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, hMker, mul_one,
        spanCoordMap_apply, Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hfeat 0, hfeat 1, RKHS.inner_kerFun_one_real,
        RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, RKHS.kerFun_apply, hMker, hMker] at hin
      simp only [X, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at hin
      linarith
    let A_unscaled : Matrix (Fin 2) (Fin 2) ℝ :=
      G + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 3; 1 / 3, 2 / 3]
    have hAB : A_unscaled * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A_unscaled, B, hG_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hAinv : A_unscaled⁻¹ = B := Matrix.inv_eq_right_inv hAB
    have hval : (2 : ℝ)⁻¹ * (∑ i : Fin 2, h_Y i) +
        dotProduct h_Y ((G * A_unscaled⁻¹).mulVec c_x) = 10 / 3 := by
      rw [hAinv, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
      simp only [h_Y, Y, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Real.dist_eq,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, hG_mat, B,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      linarith
    refine ⟨hval, ?_⟩
    rw [hval, hobj]
    norm_num
  have hpinv_bad : (((2 : ℝ)⁻¹ • G) * ((2 : ℝ)⁻¹ • G_pinv)).mulVec ![1, -1] ≠ ![1, -1] := by
    intro heq
    have h0 := congrFun heq 0
    simp [G_pinv, hG_mat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h0
    norm_num at h0
  have hpinv_good : (((2 : ℝ)⁻¹ • G) * ((2 : ℝ) • G_pinv)).mulVec ![1, -1] = ![1, -1] := by
    ext i
    fin_cases i <;>
      simp [G_pinv, hG_mat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨hmp1, hmp2, hmp3, hmp4⟩, hspan_ex, hobj, hunscaled, hpinv_bad, hpinv_good⟩

end Erratum8

end Papers.arxiv_2310_07817
