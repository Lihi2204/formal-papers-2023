module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.HudsonIdentity.GammaLogMoments

import PaperLib.InformationTheory.Entropy.Gamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Paper Envelope `M(μ)` and Universal Rational Envelope for Gamma Log Moments

This module formalizes the rational-logarithmic upper-bound candidate `M(μ)` from Example 2
(`main.tex:380–406`) of S. B. Kologrivova and E. A. Pchelintsev, *Improved parameter estimation
for a family of exponential distributions* (`arXiv:2308.02641`, `v1`), including its small-shape
failure at `μ = 1`, its validity for `μ ≥ 2`, its unique global minimum `μ₀ ∈ (1.86, 1.87)`
(`main.tex:394`, `fig2.png`), and the repaired universal envelope `gammaLogSqRationalEnvelope`
valid on all of `(0, ∞)`.

## Main declarations

- **Paper candidate `M(μ)` (`Papers.arxiv_2308_02641`)**: `gammaLogSqPaperBound`,
  `gammaLogSqPaperBound_def`, `gammaLogSqPaperBound_eq_div`,
  `polygamma_one_add_sq_digamma_lt_gammaLogSqPaperBound_of_nonneg`,
  `polygamma_one_add_sq_digamma_lt_gammaLogSqPaperBound`,
  `gammaLogSqPaperBound_one_lt_polygamma_one_add_sq_digamma_one`,
  `gammaLogSqPaperBound_le_max_endpoints`,
  `existsUnique_deriv_gammaLogSqPaperBound_eq_zero`,
  `existsUnique_isMinOn_gammaLogSqPaperBound_Ioi`.
- **Universal repaired envelope (`Papers.arxiv_2308_02641`)**:
  `gammaLogSqRationalEnvelope`, `gammaLogSqRationalEnvelope_def`,
  `polygamma_one_add_sq_digamma_lt_gammaLogSqRationalEnvelope`,
  `gammaLogSqRationalEnvelope_le_max_endpoints`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory PaperLib.Real Real Set
open scoped Topology

namespace Papers.arxiv_2308_02641

/-- Rational-logarithmic expression
`1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) + (log μ - 1 / (2 * μ)) ^ 2`
proposed as an upper bound for `polygamma 1 μ + digamma μ ^ 2` in Example 2 (`main.tex:380`). -/
@[expose] def gammaLogSqPaperBound (μ : ℝ) : ℝ :=
  1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) + (log μ - 1 / (2 * μ)) ^ 2

/-- Definitional expansion of `gammaLogSqPaperBound`. -/
theorem gammaLogSqPaperBound_def (μ : ℝ) :
    gammaLogSqPaperBound μ =
      1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) + (log μ - 1 / (2 * μ)) ^ 2 := rfl

/-- Single-fraction form of `gammaLogSqPaperBound` for `μ ≠ 0`. -/
theorem gammaLogSqPaperBound_eq_div {μ : ℝ} (hμ : μ ≠ 0) :
    gammaLogSqPaperBound μ =
      (12 * μ ^ 2 - 12 * μ ^ 2 * log μ + 9 * μ + 12 * μ ^ 3 * log μ ^ 2 + 2) /
        (12 * μ ^ 3) := by
  rw [gammaLogSqPaperBound_def]; field_simp [hμ]; ring

/-- Whenever `0 < μ` and `0 ≤ digamma μ + log μ - 1 / (2 * μ)`, `gammaLogSqPaperBound μ` strictly
bounds `polygamma 1 μ + digamma μ ^ 2` from above. -/
theorem polygamma_one_add_sq_digamma_lt_gammaLogSqPaperBound_of_nonneg {μ : ℝ} (hμ : 0 < μ)
    (hsum : 0 ≤ digamma μ + log μ - 1 / (2 * μ)) :
    polygamma 1 μ + digamma μ ^ 2 < gammaLogSqPaperBound μ := by
  have htri := polygamma_one_lt_inv_add_inv_two_mul_sq_add_inv_six_mul_cube hμ
  have hdig_upper : digamma μ < log μ - 1 / (2 * μ) := by
    linarith [one_div_two_mul_lt_log_sub_digamma hμ]
  rw [gammaLogSqPaperBound_def]; nlinarith

/-- For every `μ ≥ 2`, `polygamma 1 μ + digamma μ ^ 2 < gammaLogSqPaperBound μ` holds
unconditionally. -/
theorem polygamma_one_add_sq_digamma_lt_gammaLogSqPaperBound {μ : ℝ} (hμ : 2 ≤ μ) :
    polygamma 1 μ + digamma μ ^ 2 < gammaLogSqPaperBound μ := by
  have hμ_pos : 0 < μ := by linarith
  refine polygamma_one_add_sq_digamma_lt_gammaLogSqPaperBound_of_nonneg hμ_pos ?_
  have hdig2 : digamma 2 = 1 - eulerMascheroniConstant := by
    have h := digamma_apply_add_one (x := 1) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, digamma_one, div_one] at h; linarith
  have hdig_ge : digamma 2 ≤ digamma μ :=
    strictMonoOn_digamma_Ioi.monotoneOn (by norm_num : (0 : ℝ) < 2) hμ_pos hμ
  have hinv_le : 1 / (2 * μ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith [eulerMascheroniConstant_lt_two_thirds, hdig2, hdig_ge, log_le_log (by norm_num) hμ,
    log_two_gt_d9]

/-- **Counterexample at `μ = 1`**: `gammaLogSqPaperBound 1 < polygamma 1 1 + digamma 1 ^ 2`,
showing that `M(μ)` underestimates `E[(log X)^2]` for small shape parameters when
`digamma μ < 0` reverses the squaring inequality on `digamma μ < log μ - 1 / (2 * μ)`. -/
theorem gammaLogSqPaperBound_one_lt_polygamma_one_add_sq_digamma_one :
    gammaLogSqPaperBound 1 < polygamma 1 1 + digamma 1 ^ 2 := by
  have hpaper : gammaLogSqPaperBound 1 = 23 / 12 := by
    rw [gammaLogSqPaperBound_def, log_one]; norm_num
  have htrue : polygamma 1 1 + digamma 1 ^ 2 = Real.pi ^ 2 / 6 + eulerMascheroniConstant ^ 2 := by
    rw [polygamma_one_one, digamma_one]; ring
  have hs1 := digamma_apply_add_one (x := 1) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs2 := digamma_apply_add_one (x := 2) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, digamma_one] at hs1
  rw [show (2 : ℝ) + 1 = 3 by norm_num, hs1] at hs2
  have hγ_num : (568 / 1000 : ℝ) < eulerMascheroniConstant := by
    linarith [one_div_two_mul_lt_log_sub_digamma (by norm_num : (0 : ℝ) < 3), hs2, log_three_lt_d9]
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [(by norm_num : (3.1415 : ℝ) = 31415 / 10000)] using pi_gt_d4
  rw [hpaper, htrue]
  linarith [sq_lt_sq' (by linarith [Real.pi_pos]) hpi, sq_lt_sq' (by linarith) hγ_num]

private lemma hasDerivAt_inv_const_mul_pow (c : ℝ) (hc : c ≠ 0) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (c * y ^ (n + 1))⁻¹)
      (-(c * ((n + 1 : ℕ) : ℝ) * x ^ n) / (c * x ^ (n + 1)) ^ 2) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ c * y ^ (n + 1)) (c * ((n + 1 : ℕ) : ℝ) * x ^ n) x :=
    ((((hasDerivAt_id x).pow (n + 1)).const_mul c).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [id_eq, Nat.add_sub_cancel]; ring)
  exact hp.inv (mul_ne_zero hc (pow_ne_zero (n + 1) hx))

private lemma hasDerivAt_gammaLogSqPaperBound {x : ℝ} (hx : 0 < x) :
    HasDerivAt gammaLogSqPaperBound
      ((2 * x * log x + log x - 2 - 3 / (2 * x) - 1 / (2 * x ^ 2)) / x ^ 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hd1 : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := by simpa using hasDerivAt_inv hx0
  have hd2 := hasDerivAt_inv_const_mul_pow 2 two_ne_zero 1 hx0
  have hd3 := hasDerivAt_inv_const_mul_pow 6 (by norm_num) 2 hx0
  have hp : HasDerivAt (fun y : ℝ ↦ (2 * y)⁻¹)
      (-(2 * ((0 + 1 : ℕ) : ℝ) * x ^ 0) / (2 * x ^ 1) ^ 2) x :=
    (hasDerivAt_inv_const_mul_pow 2 two_ne_zero 0 hx0).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [zero_add, pow_one])
  have hin : HasDerivAt (fun y : ℝ ↦ log y - (2 * y)⁻¹) (x⁻¹ + 2 / (2 * x) ^ 2) x :=
    (((hasDerivAt_log hx0).sub hp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num; ring)
  have hd4 : HasDerivAt (fun y : ℝ ↦ (log y - (2 * y)⁻¹) ^ 2)
      (2 * (log x - (2 * x)⁻¹) * (x⁻¹ + 2 / (2 * x) ^ 2)) x :=
    ((hin.pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  refine ((((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [gammaLogSqPaperBound_def, one_div])).congr_deriv ?_
  norm_num; field_simp [hx0]; ring

private def paperBoundAux (x : ℝ) : ℝ :=
  2 * x * log x + log x - 2 - 3 / (2 * x) - 1 / (2 * x ^ 2)

private lemma strictMonoOn_paperBoundAux_Ioi : StrictMonoOn paperBoundAux (Ioi 0) := by
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt paperBoundAux (2 * log x + 2 + 1 / x + (3 / 2) / x ^ 2 + 1 / x ^ 3) x := by
    have hx0 : x ≠ 0 := hx.out.ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y * log y) (2 * log x + 2) x :=
      ((((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_log hx0)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp only [id_eq]; field_simp [hx0])
    have h2 : HasDerivAt (fun y : ℝ ↦ log y) (1 / x) x := by
      simpa [one_div] using hasDerivAt_log hx0
    have h3 : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y⁻¹) (-((3 / 2 : ℝ) / x ^ 2)) x :=
      (((hasDerivAt_inv hx0).const_mul (3 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (((((h1.add h2).sub_const 2).sub h3).sub
      (hasDerivAt_inv_const_mul_pow 2 two_ne_zero 1 hx0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp only [paperBoundAux, Pi.sub_apply, Pi.add_apply, one_div]; ring)).congr_deriv ?_
    norm_num; field_simp [hx0]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; have hx_pos : 0 < x := hx; rw [(hd x hx_pos).deriv]
  have hlog_lower : 1 - 1 / x ≤ log x := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [log_inv] at h; rw [one_div]; linarith
  have hcomb : 2 * (1 - 1 / x) + 2 + 1 / x + (3 / 2) / x ^ 2 + 1 / x ^ 3 =
      (8 * x ^ 3 - 2 * x ^ 2 + 3 * x + 2) / (2 * x ^ 3) := by field_simp [hx_pos.ne']; ring
  have hbase_pos : 0 < 2 * (1 - 1 / x) + 2 + 1 / x + (3 / 2) / x ^ 2 + 1 / x ^ 3 := by
    rw [hcomb]
    exact div_pos (by nlinarith [mul_nonneg hx_pos.le (sq_nonneg (2 * x - 1))]) (by positivity)
  linarith

/-- **Endpoint maximum (quasiconvexity) of `gammaLogSqPaperBound`**: on every compact interval
`[a, b] ⊆ (0, ∞)`, `gammaLogSqPaperBound` attains its maximum at an endpoint. -/
theorem gammaLogSqPaperBound_le_max_endpoints {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hμ : μ ∈ Set.Icc a b) :
    gammaLogSqPaperBound μ ≤ max (gammaLogSqPaperBound a) (gammaLogSqPaperBound b) :=
  endpoint_max_of_mul_sq_deriv_strictMonoOn (fun _ hx ↦ hasDerivAt_gammaLogSqPaperBound hx)
    (strictMonoOn_paperBoundAux_Ioi.congr fun x (hx : 0 < x) ↦ by
      dsimp only [paperBoundAux]; field_simp [hx.ne']) ha hab hμ

private lemma paperBoundAux_neg_at_186_div_100 : paperBoundAux (186 / 100) < 0 := by
  have hz := abs_log_sub_add_sum_range_le (x := (43 / 93 : ℝ)) (by norm_num) 7
  rw [show (1 : ℝ) - 43 / 93 = (186 / 100 : ℝ)⁻¹ by norm_num, log_inv, ← sub_eq_add_neg,
    abs_sub_comm] at hz
  have hub := (abs_sub_le_iff.mp hz).1
  norm_num [Finset.sum_range_succ] at hub; dsimp [paperBoundAux]; nlinarith

private lemma paperBoundAux_pos_at_187_div_100 : 0 < paperBoundAux (187 / 100) := by
  have hz := abs_log_sub_add_sum_range_le (x := (87 / 187 : ℝ)) (by norm_num) 7
  rw [show (1 : ℝ) - 87 / 187 = (187 / 100 : ℝ)⁻¹ by norm_num, log_inv, ← sub_eq_add_neg,
    abs_sub_comm] at hz
  have hlb := (abs_sub_le_iff.mp hz).2
  norm_num [Finset.sum_range_succ] at hlb; dsimp [paperBoundAux]; nlinarith

/-- **Unique critical point of `gammaLogSqPaperBound` on `(0, ∞)`**: there exists a unique
`μ₀ > 0` with `deriv gammaLogSqPaperBound μ₀ = 0`; moreover `μ₀ ∈ (186 / 100, 187 / 100)` and `μ₀`
is the unique global minimizer of `gammaLogSqPaperBound` on `(0, ∞)`. -/
theorem existsUnique_deriv_gammaLogSqPaperBound_eq_zero :
    ∃! μ₀ : ℝ, 0 < μ₀ ∧ deriv gammaLogSqPaperBound μ₀ = 0 := by
  have hd_aux {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ paperBoundAux x := by
    have hx0 : x ≠ 0 := hx.ne'
    have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ 2 * y * log y) x :=
      (differentiableAt_id.const_mul 2).mul (differentiableAt_log hx0)
    have h3 : DifferentiableAt ℝ (fun y : ℝ ↦ 3 / (2 * y)) x :=
      (differentiableAt_const (3 : ℝ)).div (differentiableAt_id.const_mul 2) (by positivity)
    have h4 : DifferentiableAt ℝ (fun y : ℝ ↦ 1 / (2 * y ^ 2)) x :=
      (differentiableAt_const (1 : ℝ)).div ((differentiableAt_id.pow 2).const_mul 2)
        (by positivity)
    exact ((((h1.add (differentiableAt_log hx0)).sub (differentiableAt_const 2)).sub h3).sub
      h4).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcont : ContinuousOn paperBoundAux (Icc (186 / 100 : ℝ) (187 / 100)) :=
    fun x hx ↦ (hd_aux (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨μ₀, hμ₀_mem, hψ₁_zero⟩ := intermediate_value_Icc (by norm_num) hcont
    ⟨paperBoundAux_neg_at_186_div_100.le, paperBoundAux_pos_at_187_div_100.le⟩
  have hμ₀_pos : 0 < μ₀ := by linarith [hμ₀_mem.1]
  have hd_iff {x : ℝ} (hx : 0 < x) : deriv gammaLogSqPaperBound x = 0 ↔ paperBoundAux x = 0 := by
    rw [(hasDerivAt_gammaLogSqPaperBound hx).deriv, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right (by positivity), fun h ↦ Or.inl h⟩
  refine ⟨μ₀, ⟨hμ₀_pos, (hd_iff hμ₀_pos).mpr hψ₁_zero⟩, fun y ⟨hy_pos, hy_deriv⟩ ↦ ?_⟩
  exact strictMonoOn_paperBoundAux_Ioi.injOn hy_pos hμ₀_pos
    (((hd_iff hy_pos).mp hy_deriv).trans hψ₁_zero.symm)

/-- The unique critical point of `gammaLogSqPaperBound` lies strictly inside
`(186 / 100, 187 / 100)` and is the strict global minimizer of `gammaLogSqPaperBound` on `(0, ∞)`.
-/
theorem existsUnique_isMinOn_gammaLogSqPaperBound_Ioi :
    ∃ μ₀ ∈ Set.Ioo (186 / 100 : ℝ) (187 / 100),
      deriv gammaLogSqPaperBound μ₀ = 0 ∧
        ∀ x > 0, x ≠ μ₀ → gammaLogSqPaperBound μ₀ < gammaLogSqPaperBound x := by
  obtain ⟨μ₀, ⟨hμ₀_pos, hμ₀_deriv⟩, _⟩ := existsUnique_deriv_gammaLogSqPaperBound_eq_zero
  have hd_eq {x : ℝ} (hx : 0 < x) : deriv gammaLogSqPaperBound x = paperBoundAux x / x ^ 2 :=
    (hasDerivAt_gammaLogSqPaperBound hx).deriv
  have hψ₁_zero : paperBoundAux μ₀ = 0 := by
    have h := hμ₀_deriv; rw [hd_eq hμ₀_pos, div_eq_zero_iff] at h
    exact h.resolve_right (by positivity)
  have hgt_left : (186 / 100 : ℝ) < μ₀ := by
    by_contra hle; push Not at hle
    linarith [strictMonoOn_paperBoundAux_Ioi.monotoneOn hμ₀_pos (by norm_num) hle,
      paperBoundAux_neg_at_186_div_100]
  have hlt_right : μ₀ < (187 / 100 : ℝ) := by
    by_contra hge; push Not at hge
    linarith [strictMonoOn_paperBoundAux_Ioi.monotoneOn (by norm_num) hμ₀_pos hge,
      paperBoundAux_pos_at_187_div_100]
  refine ⟨μ₀, ⟨hgt_left, hlt_right⟩, hμ₀_deriv, fun x hx hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (convex_Icc x μ₀)
      (fun y hy ↦ (hasDerivAt_gammaLogSqPaperBound (hx.trans_le hy.1)).continuousAt
        |>.continuousWithinAt)
      (fun y hy ↦ ?_) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    rw [interior_Icc] at hy; have hy_pos : 0 < y := hx.trans hy.1; rw [hd_eq hy_pos]
    have hneg := strictMonoOn_paperBoundAux_Ioi hy_pos hμ₀_pos hy.2
    rw [hψ₁_zero] at hneg; exact div_neg_of_neg_of_pos hneg (sq_pos_of_pos hy_pos)
  · refine strictMonoOn_of_deriv_pos (convex_Icc μ₀ x)
      (fun y hy ↦ (hasDerivAt_gammaLogSqPaperBound (hμ₀_pos.trans_le hy.1)).continuousAt
        |>.continuousWithinAt)
      (fun y hy ↦ ?_) ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    rw [interior_Icc] at hy; have hy_pos : 0 < y := hμ₀_pos.trans hy.1; rw [hd_eq hy_pos]
    have hpos := strictMonoOn_paperBoundAux_Ioi hμ₀_pos hy_pos hy.1
    rw [hψ₁_zero] at hpos; exact div_pos hpos (sq_pos_of_pos hy_pos)

/-- **Universal rational-logarithmic envelope** for `polygamma 1 μ + digamma μ ^ 2` valid on
all of `(0, ∞)`. -/
@[expose] def gammaLogSqRationalEnvelope (μ : ℝ) : ℝ :=
  1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) +
    max ((log μ - 1 / (2 * μ)) ^ 2) ((log μ - 1 / μ) ^ 2)

/-- Definitional expansion of `gammaLogSqRationalEnvelope`. -/
theorem gammaLogSqRationalEnvelope_def (μ : ℝ) :
    gammaLogSqRationalEnvelope μ =
      1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) +
        max ((log μ - 1 / (2 * μ)) ^ 2) ((log μ - 1 / μ) ^ 2) := rfl

/-- **Universal envelope bound**: for every `μ > 0`,
`polygamma 1 μ + digamma μ ^ 2 < gammaLogSqRationalEnvelope μ`. -/
theorem polygamma_one_add_sq_digamma_lt_gammaLogSqRationalEnvelope {μ : ℝ} (hμ : 0 < μ) :
    polygamma 1 μ + digamma μ ^ 2 < gammaLogSqRationalEnvelope μ := by
  have htri := polygamma_one_lt_inv_add_inv_two_mul_sq_add_inv_six_mul_cube hμ
  have hdig_upper : digamma μ < log μ - 1 / (2 * μ) := by
    linarith [one_div_two_mul_lt_log_sub_digamma hμ]
  have hdig_lower : log μ - 1 / μ < digamma μ := by linarith [log_sub_digamma_lt_one_div hμ]
  rw [gammaLogSqRationalEnvelope_def]
  rcases le_or_gt 0 (digamma μ) with h0 | h0
  · exact lt_of_lt_of_le (by nlinarith) (add_le_add_right (le_max_left _ _) _)
  · exact lt_of_lt_of_le (by nlinarith) (add_le_add_right (le_max_right _ _) _)

private lemma hasDerivAt_rational_log_family (α : ℝ) {x : ℝ} (hx : 0 < x) (hxα : α ≠ 0) :
    HasDerivAt
      (fun y : ℝ ↦ 1 / y + 1 / (2 * y ^ 2) + 1 / (6 * y ^ 3) + (log y - 1 / (α * y)) ^ 2)
      ((2 * x * log x + (2 / α) * log x - (1 + 2 / α) - (1 + 2 / α ^ 2) / x - 1 / (2 * x ^ 2)) /
        x ^ 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hd1 : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := by simpa using hasDerivAt_inv hx0
  have hd2 := hasDerivAt_inv_const_mul_pow 2 two_ne_zero 1 hx0
  have hd3 := hasDerivAt_inv_const_mul_pow 6 (by norm_num) 2 hx0
  have hp : HasDerivAt (fun y : ℝ ↦ (α * y)⁻¹)
      (-(α * ((0 + 1 : ℕ) : ℝ) * x ^ 0) / (α * x ^ 1) ^ 2) x :=
    (hasDerivAt_inv_const_mul_pow α hxα 0 hx0).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [zero_add, pow_one])
  have hin : HasDerivAt (fun y : ℝ ↦ log y - (α * y)⁻¹) (x⁻¹ + α / (α * x) ^ 2) x :=
    (((hasDerivAt_log hx0).sub hp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num; ring)
  have hd4 : HasDerivAt (fun y : ℝ ↦ (log y - (α * y)⁻¹) ^ 2)
      (2 * (log x - (α * x)⁻¹) * (x⁻¹ + α / (α * x) ^ 2)) x :=
    ((hin.pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  refine ((((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [one_div])).congr_deriv ?_
  norm_num; field_simp [hx0, hxα]; ring

private lemma strictMonoOn_aux_family (c1 c0 c_inv : ℝ) (hc0 : 2 ≤ c1) (hcinv : 3 / 2 ≤ c_inv) :
    StrictMonoOn
      (fun x : ℝ ↦ 2 * x * log x + (c1 - 1) * log x - c0 - c_inv / x - 1 / (2 * x ^ 2))
      (Ioi 0) := by
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt
        (fun y : ℝ ↦ 2 * y * log y + (c1 - 1) * log y - c0 - c_inv / y - 1 / (2 * y ^ 2))
        (2 * log x + 2 + (c1 - 1) / x + c_inv / x ^ 2 + 1 / x ^ 3) x := by
    have hx0 : x ≠ 0 := hx.out.ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y * log y) (2 * log x + 2) x :=
      ((((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_log hx0)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp only [id_eq]; field_simp [hx0])
    have h2 : HasDerivAt (fun y : ℝ ↦ (c1 - 1) * log y) ((c1 - 1) / x) x :=
      (((hasDerivAt_log hx0).const_mul (c1 - 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ ↦ c_inv * y⁻¹) (-(c_inv / x ^ 2)) x :=
      (((hasDerivAt_inv hx0).const_mul c_inv).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (((((h1.add h2).sub_const c0).sub h3).sub
      (hasDerivAt_inv_const_mul_pow 2 two_ne_zero 1 hx0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply, one_div]; ring))
      |>.congr_deriv ?_
    norm_num; field_simp [hx0]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; have hx_pos : 0 < x := hx; rw [(hd x hx_pos).deriv]
  have hlog_lower : 1 - 1 / x ≤ log x := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [log_inv] at h; rw [one_div]; linarith
  have hc1_ge : 1 / x ≤ (c1 - 1) / x := div_le_div_of_nonneg_right (by linarith) hx_pos.le
  have hcinv_ge : (3 / 2) / x ^ 2 ≤ c_inv / x ^ 2 :=
    div_le_div_of_nonneg_right hcinv (sq_nonneg x)
  have hcomb : 2 * (1 - 1 / x) + 2 + 1 / x + (3 / 2) / x ^ 2 + 1 / x ^ 3 =
      (8 * x ^ 3 - 2 * x ^ 2 + 3 * x + 2) / (2 * x ^ 3) := by field_simp [hx_pos.ne']; ring
  have hbase_pos : 0 < 2 * (1 - 1 / x) + 2 + 1 / x + (3 / 2) / x ^ 2 + 1 / x ^ 3 := by
    rw [hcomb]
    exact div_pos (by nlinarith [mul_nonneg hx_pos.le (sq_nonneg (2 * x - 1))]) (by positivity)
  linarith

private lemma gammaLogSqBranch_le_max_endpoints (α : ℝ) (hα : 0 < α) (hα_le : α ≤ 2)
    {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hμ : μ ∈ Set.Icc a b) :
    1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) + (log μ - 1 / (α * μ)) ^ 2 ≤
      max (1 / a + 1 / (2 * a ^ 2) + 1 / (6 * a ^ 3) + (log a - 1 / (α * a)) ^ 2)
        (1 / b + 1 / (2 * b ^ 2) + 1 / (6 * b ^ 3) + (log b - 1 / (α * b)) ^ 2) := by
  let ψ : ℝ → ℝ := fun x ↦
    2 * x * log x + (2 / α) * log x - (1 + 2 / α) - (1 + 2 / α ^ 2) / x - 1 / (2 * x ^ 2)
  have hdg (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt
        (fun y : ℝ ↦ 1 / y + 1 / (2 * y ^ 2) + 1 / (6 * y ^ 3) + (log y - 1 / (α * y)) ^ 2)
        (ψ x / x ^ 2) x :=
    hasDerivAt_rational_log_family α hx hα.ne'
  have hc1 : 2 ≤ 2 / α + 1 := by
    have : 1 ≤ 2 / α := (one_le_div hα).mpr hα_le; linarith
  have hcinv : 3 / 2 ≤ 1 + 2 / α ^ 2 := by
    have hsq : α ^ 2 ≤ 4 := by nlinarith
    have hle : 1 / 2 ≤ 2 / α ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hα)]; linarith
    linarith
  have hψ_mono : StrictMonoOn ψ (Ioi 0) :=
    (strictMonoOn_aux_family (2 / α + 1) (1 + 2 / α) (1 + 2 / α ^ 2) hc1 hcinv).congr
      fun x _ ↦ by dsimp only [ψ]; ring
  exact endpoint_max_of_mul_sq_deriv_strictMonoOn hdg
    (hψ_mono.congr fun x (hx : 0 < x) ↦ by dsimp only [ψ]; field_simp [hx.ne']) ha hab hμ

/-- **Endpoint maximum (quasiconvexity) of `gammaLogSqRationalEnvelope`**: on every compact
interval `[a, b] ⊆ (0, ∞)`, the universal envelope `gammaLogSqRationalEnvelope` attains its
maximum at `a` or `b`. -/
theorem gammaLogSqRationalEnvelope_le_max_endpoints {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hμ : μ ∈ Set.Icc a b) :
    gammaLogSqRationalEnvelope μ ≤
      max (gammaLogSqRationalEnvelope a) (gammaLogSqRationalEnvelope b) := by
  rw [gammaLogSqRationalEnvelope_def, gammaLogSqRationalEnvelope_def,
    gammaLogSqRationalEnvelope_def]
  have h1 := gammaLogSqBranch_le_max_endpoints 2 (by norm_num) le_rfl ha hab hμ
  have h2 := gammaLogSqBranch_le_max_endpoints 1 one_pos (by norm_num) ha hab hμ
  simp only [one_mul] at h2
  have hL : 1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) + (log μ - 1 / (2 * μ)) ^ 2 ≤
      max (1 / a + 1 / (2 * a ^ 2) + 1 / (6 * a ^ 3) +
          max ((log a - 1 / (2 * a)) ^ 2) ((log a - 1 / a) ^ 2))
        (1 / b + 1 / (2 * b ^ 2) + 1 / (6 * b ^ 3) +
          max ((log b - 1 / (2 * b)) ^ 2) ((log b - 1 / b) ^ 2)) :=
    h1.trans (max_le_max
      (add_le_add_right (le_max_left _ _) _)
      (add_le_add_right (le_max_left _ _) _))
  have hR : 1 / μ + 1 / (2 * μ ^ 2) + 1 / (6 * μ ^ 3) + (log μ - 1 / μ) ^ 2 ≤
      max (1 / a + 1 / (2 * a ^ 2) + 1 / (6 * a ^ 3) +
          max ((log a - 1 / (2 * a)) ^ 2) ((log a - 1 / a) ^ 2))
        (1 / b + 1 / (2 * b ^ 2) + 1 / (6 * b ^ 3) +
          max ((log b - 1 / (2 * b)) ^ 2) ((log b - 1 / b) ^ 2)) :=
    h2.trans (max_le_max
      (add_le_add_right (le_max_right _ _) _)
      (add_le_add_right (le_max_right _ _) _))
  rw [add_max]
  exact max_le hL hR

end Papers.arxiv_2308_02641
