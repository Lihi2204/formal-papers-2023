module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_00596.MieLennardJones
public import Papers.arxiv_2307_00596.TodaCharacterization

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2307_00596.PotentialNormalForm

/-!
# Constant-Ratio (`m / n = \delta`) and Morse (`\delta = 1 / 2`) Asymptotic Normal Forms

Formalization of the Section 2.2 Remark (*on the limit at constant `m / n`*) establishing uniform
`O(1 / n)` convergence of the MLJ `\lambda`-normal form at fixed exponent ratio
`\delta = m / n \in (0, 1)` (both for real exponents and integer-exponent sequences
`(n, m) = (a k, b k)`), specialization at `\delta = 1 / 2` to the Morse normal form, and recovery
of `todaPotential` as `\delta \to 0^+` from Giancarlo Benettin, Giuseppe Orsatti, and Antonio Ponno,
*On the role of the integrable Toda model in one-dimensional molecular dynamics*
(`arXiv:2307.00596v1`), Section 2.2.

## Main declarations

- **Real-exponent reduced MLJ & constant-ratio limit**: `mljRealReducedPotential`,
  `isGenericMinimumAt_mljRealReducedPotential`, `lambdaNormalForm_mljRealReducedPotential`,
  `mljConstantRatioLimit`, `isLambdaNormalForm_mljConstantRatioLimit`,
  `exists_mljRealReduced_constRatio_sub_le`, `tendstoUniformlyOn_mljRealReduced_constRatio`.
- **Morse specialization & `\delta \to 0^+` Toda recovery**: `morseNormalForm`,
  `mljConstantRatioLimit_one_half`, `isLambdaNormalForm_morseNormalForm`,
  `exists_mljRealReduced_two_mul_morseNormalForm_sub_le`,
  `tendstoUniformlyOn_mljRealReduced_two_mul_morseNormalForm`,
  `morse_printed_omits_inv_lam_sq_counterexample`,
  `tendsto_mljConstantRatioLimit_nhdsWithin_zero`.
- **Integer-exponent bridges on `mljNormalForm`**: `mljRealReducedPotential_natCast`,
  `lambdaNormalForm_mljRealReduced_natCast`, `tendstoUniformlyOn_mljNormalForm_constRatio`,
  `sSup_abs_mljNormalForm_two_mul_sub_morseNormalForm_isBigO`,
  `tendstoUniformlyOn_mljNormalForm_two_mul_morseNormalForm`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 2.2 Remark (, , lines 476–493):
  `mljConstantRatioLimit`, `tendstoUniformlyOn_mljRealReduced_constRatio`,
  `tendstoUniformlyOn_mljNormalForm_constRatio`, `morseNormalForm`,
  `mljConstantRatioLimit_one_half`, `tendstoUniformlyOn_mljNormalForm_two_mul_morseNormalForm`,
  `tendsto_mljConstantRatioLimit_nhdsWithin_zero`.

## Formalization Notes

In `arXiv:2307.00596v1`, Eq. `(17)` (, lines 488–489) prints the `\delta = 1 / 2`
limit as `(9 / 2) * (e^{\lambda \xi / 3} - 1) ^ 2`, omitting `1 / \lambda^2` from Eq. `(16)`;
at `\lambda = -2` the printed formula has second derivative `4 \ne 1` at `0`
(`morse_printed_omits_inv_lam_sq_counterexample`), whereas `morseNormalForm` retains `1 / \lambda^2`
(`mljConstantRatioLimit_one_half`, `isLambdaNormalForm_morseNormalForm`).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

section AnalyticHelpers

private lemma abs_log_one_add_sub_le {h : ℝ} (hh : |h| ≤ 1 / 2) :
    |Real.log (1 + h) - h| ≤ 2 * h ^ 2 := by
  have hmem : ∀ s ∈ uIcc (0 : ℝ) h, |s| ≤ |h| ∧ 1 / 2 ≤ 1 + s := by
    intro s hs
    have habs : |s| ≤ |h| := by
      rcases le_total 0 h with h0 | h0
      · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    exact ⟨habs, by linarith [(abs_le.mp (habs.trans hh)).1]⟩
  have hd : ∀ s ∈ uIcc (0 : ℝ) h,
      HasDerivWithinAt (fun t ↦ Real.log (1 + t) - t) ((1 + s)⁻¹ - 1) (uIcc 0 h) s := by
    intro s hs; have hpos : (0 : ℝ) < 1 + s := by linarith [(hmem s hs).2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    exact (((h1.log hpos.ne').congr_deriv (by ring)).sub (hasDerivAt_id s)).hasDerivWithinAt
  have hb : ∀ s ∈ uIcc (0 : ℝ) h, ‖(1 + s)⁻¹ - 1‖ ≤ 2 * |h| := by
    intro s hs; obtain ⟨hsh, h1s⟩ := hmem s hs; have hpos : 0 < 1 + s := by linarith
    rw [Real.norm_eq_abs, show (1 + s)⁻¹ - 1 = -s / (1 + s) by field_simp; ring, abs_div, abs_neg,
      abs_of_pos hpos, div_le_iff₀ hpos]
    exact hsh.trans ((by ring : |h| = 2 * |h| * (1 / 2)).trans_le (by gcongr))
  simpa [Real.norm_eq_abs, sq, mul_assoc] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 h)
      left_mem_uIcc right_mem_uIcc

private lemma abs_exp_sub_exp_le {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  have hb : ∀ s ∈ uIcc y x, ‖Real.exp s‖ ≤ Real.exp B := by
    intro s hs; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), Real.exp_le_exp]
    rcases le_total y x with hyx | hxy
    · rw [uIcc_of_le hyx] at hs; exact hs.2.trans (abs_le.mp hx).2
    · rw [uIcc_of_ge hxy] at hs; exact hs.2.trans (abs_le.mp hy).2
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt) hb (convex_uIcc y x)
    left_mem_uIcc right_mem_uIcc

private lemma abs_div_sub_div_le {a' a d' d : ℝ} (hd : 0 < d) (hdd' : d / 2 ≤ d') :
    |a' / d' - a / d| ≤ 2 * (|a' - a| * d + |a| * |d' - d|) / d ^ 2 := by
  have hd' : 0 < d' := by linarith
  have hsub : a' / d' - a / d = ((a' - a) * d + a * (d - d')) / (d' * d) := by field_simp; ring
  rw [hsub, abs_div, abs_mul, abs_of_pos hd', abs_of_pos hd]
  have hnum : |(a' - a) * d + a * (d - d')| ≤ |a' - a| * d + |a| * |d' - d| := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hd, abs_mul, abs_sub_comm d d']
  calc |(a' - a) * d + a * (d - d')| / (d' * d)
      ≤ (|a' - a| * d + |a| * |d' - d|) / (d' * d) :=
        div_le_div_of_nonneg_right hnum (mul_pos hd' hd).le
    _ ≤ (|a' - a| * d + |a| * |d' - d|) / (d ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    _ = 2 * (|a' - a| * d + |a| * |d' - d|) / d ^ 2 := by ring


private lemma iteratedDeriv_rpow_one (r : ℝ) (k : ℕ) :
    iteratedDeriv k (fun ρ : ℝ ↦ ρ ^ r) 1 = (descPochhammer ℝ k).eval r := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, Real.one_rpow, mul_one]


private lemma descPochhammer_two_neg (p : ℝ) :
    (descPochhammer ℝ 2).eval (-p) = p * (p + 1) := by
  simp only [descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, Nat.cast_zero, sub_zero,
    Nat.cast_one, one_mul]; ring

private lemma descPochhammer_three_neg (p : ℝ) :
    (descPochhammer ℝ 3).eval (-p) = -p * (p + 1) * (p + 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right, Polynomial.eval_mul,
    descPochhammer_two_neg]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat, Nat.cast_ofNat]; ring

private lemma bounded_abs_le_const {I : Set ℝ} (hI : Bornology.IsBounded I) :
    ∃ R ≥ 0, ∀ ξ ∈ I, |ξ| ≤ R := by
  obtain ⟨R, hR⟩ := hI.exists_pos_norm_le
  exact ⟨R, hR.1.le, fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hR.2 ξ hξ⟩


end AnalyticHelpers

section ConstantRatioAndMorse

/-- Reduced real-exponent Mie–Lennard-Jones potential
`g_{p, q}(ρ) = (q ρ^{-p} - p ρ^{-q}) / (p - q)`. -/
noncomputable def mljRealReducedPotential (p q ρ : ℝ) : ℝ :=
  (q * ρ ^ (-p) - p * ρ ^ (-q)) / (p - q)

theorem mljRealReducedPotential_def (p q ρ : ℝ) :
    mljRealReducedPotential p q ρ = (q * ρ ^ (-p) - p * ρ ^ (-q)) / (p - q) := by rfl

private lemma analyticAt_rpow_const_of_pos {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ s ^ r) ρ := by
  have heq : (fun s : ℝ ↦ s ^ r) =ᶠ[𝓝 ρ] fun s : ℝ ↦ Real.exp (r * Real.log s) := by
    filter_upwards [lt_mem_nhds hρ] with s hs; rw [Real.rpow_def_of_pos hs, mul_comm]
  exact (analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_log hρ))).congr heq.symm

private lemma iteratedDeriv_mljRealReducedPotential_one (p q : ℝ) (k : ℕ) :
    iteratedDeriv k (mljRealReducedPotential p q) 1 =
      (q * (descPochhammer ℝ k).eval (-p) - p * (descPochhammer ℝ k).eval (-q)) / (p - q) := by
  have hfn : mljRealReducedPotential p q =
      fun ρ : ℝ ↦ (p - q)⁻¹ * (q * ρ ^ (-p) - p * ρ ^ (-q)) := by
    ext ρ; rw [mljRealReducedPotential_def, div_eq_inv_mul]
  have h1 : ContDiffAt ℝ k (fun ρ : ℝ ↦ q * ρ ^ (-p)) 1 :=
    (analyticAt_const.mul (analyticAt_rpow_const_of_pos one_pos (-p))).contDiffAt
  have h2 : ContDiffAt ℝ k (fun ρ : ℝ ↦ p * ρ ^ (-q)) 1 :=
    (analyticAt_const.mul (analyticAt_rpow_const_of_pos one_pos (-q))).contDiffAt
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub h1 h2,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_rpow_one, iteratedDeriv_rpow_one, div_eq_inv_mul]

/-- Value of `mljRealReducedPotential p q` at `1` when `q < p`. -/
theorem mljRealReducedPotential_one {p q : ℝ} (hq : q < p) :
    mljRealReducedPotential p q 1 = -1 := by
  rw [mljRealReducedPotential_def, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
  field_simp [(sub_pos.mpr hq).ne']; ring

/-- Second derivative of `mljRealReducedPotential p q` at `1` equals `p * q` (`q < p`). -/
theorem iteratedDeriv_two_mljRealReducedPotential_one {p q : ℝ} (hq : q < p) :
    iteratedDeriv 2 (mljRealReducedPotential p q) 1 = p * q := by
  rw [iteratedDeriv_mljRealReducedPotential_one p q 2, descPochhammer_two_neg,
    descPochhammer_two_neg]
  field_simp [(sub_pos.mpr hq).ne']; ring

/-- Third derivative of `mljRealReducedPotential p q` at `1` equals `-p * q * (p + q + 3)`. -/
theorem iteratedDeriv_three_mljRealReducedPotential_one {p q : ℝ} (hq : q < p) :
    iteratedDeriv 3 (mljRealReducedPotential p q) 1 = -p * q * (p + q + 3) := by
  rw [iteratedDeriv_mljRealReducedPotential_one p q 3, descPochhammer_three_neg,
    descPochhammer_three_neg]
  field_simp [(sub_pos.mpr hq).ne']; ring

/-- For `0 < q < p`, `mljRealReducedPotential p q` has a generic minimum at `1`. -/
theorem isGenericMinimumAt_mljRealReducedPotential {p q : ℝ} (hq0 : 0 < q) (hq : q < p) :
    IsGenericMinimumAt (mljRealReducedPotential p q) 1 := by
  have hp0 : 0 < p := hq0.trans hq
  rw [isGenericMinimumAt_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change AnalyticAt ℝ (fun ρ : ℝ ↦ (q * ρ ^ (-p) - p * ρ ^ (-q)) / (p - q)) 1
    exact ((analyticAt_const.mul (analyticAt_rpow_const_of_pos one_pos (-p))).sub
      (analyticAt_const.mul (analyticAt_rpow_const_of_pos one_pos (-q)))).div_const
  · rw [← iteratedDeriv_one, iteratedDeriv_mljRealReducedPotential_one p q 1]
    simp only [descPochhammer_one, Polynomial.eval_X]; ring
  · rw [iteratedDeriv_two_mljRealReducedPotential_one hq]; positivity
  · rw [iteratedDeriv_three_mljRealReducedPotential_one hq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp0.ne') hq0.ne') (by linarith)

/-- Closed-form $\lambda$-normal form of `mljRealReducedPotential p q` (`0 < q < p`, `lam ≠ 0`). -/
theorem lambdaNormalForm_mljRealReducedPotential {p q lam : ℝ} (hq0 : 0 < q) (hq : q < p)
    (hlam : lam ≠ 0) (ξ : ℝ) :
    lambdaNormalForm lam (mljRealReducedPotential p q) 1 ξ =
      (p + q + 3) ^ 2 / (lam ^ 2 * p * q * (p - q)) *
        (q * (1 - lam * ξ / (p + q + 3)) ^ (-p) -
          p * (1 - lam * ξ / (p + q + 3)) ^ (-q) + p - q) := by
  have hp0 : 0 < p := hq0.trans hq
  have hpq : p - q ≠ 0 := (sub_pos.mpr hq).ne'
  have hs3 : p + q + 3 ≠ 0 := by linarith
  rw [lambdaNormalForm_def, mljRealReducedPotential_one hq,
    iteratedDeriv_two_mljRealReducedPotential_one hq,
    iteratedDeriv_three_mljRealReducedPotential_one hq]
  have harg : 1 + lam * (p * q) * ξ / (-p * q * (p + q + 3)) = 1 - lam * ξ / (p + q + 3) := by
    field_simp [hp0.ne', hq0.ne', hs3]; ring
  rw [harg, mljRealReducedPotential_def]; field_simp [hlam, hp0.ne', hq0.ne', hpq, hs3]; ring

/-- Constant-ratio asymptotic limit potential `V_δ(ξ)`. -/
noncomputable def mljConstantRatioLimit (lam δ ξ : ℝ) : ℝ :=
  (1 + δ) ^ 2 / (lam ^ 2 * δ * (1 - δ)) *
    (δ * Real.exp (lam * ξ / (1 + δ)) - Real.exp (δ * lam * ξ / (1 + δ)) + 1 - δ)

theorem mljConstantRatioLimit_def (lam δ ξ : ℝ) :
    mljConstantRatioLimit lam δ ξ =
      (1 + δ) ^ 2 / (lam ^ 2 * δ * (1 - δ)) *
        (δ * Real.exp (lam * ξ / (1 + δ)) - Real.exp (δ * lam * ξ / (1 + δ)) + 1 - δ) := by rfl

/-- `mljConstantRatioLimit lam δ` satisfies `IsLambdaNormalForm` for `lam ≠ 0`, `0 < δ < 1`. -/
theorem isLambdaNormalForm_mljConstantRatioLimit {lam δ : ℝ} (hlam : lam ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsLambdaNormalForm (mljConstantRatioLimit lam δ) lam := by
  have h1d : 1 + δ ≠ 0 := by linarith
  have h1md : 1 - δ ≠ 0 := by linarith
  set C := (1 + δ) ^ 2 / (lam ^ 2 * δ * (1 - δ))
  have hfn : mljConstantRatioLimit lam δ = fun ξ : ℝ ↦
      C * ((1 - δ) + (δ * Real.exp (lam / (1 + δ) * ξ) - Real.exp (δ * lam / (1 + δ) * ξ))) := by
    ext ξ; rw [mljConstantRatioLimit_def]; dsimp [C]
    rw [show lam * ξ / (1 + δ) = lam / (1 + δ) * ξ by ring,
      show δ * lam * ξ / (1 + δ) = δ * lam / (1 + δ) * ξ by ring]; ring
  have hexp1 : ∀ k : ℕ, ContDiffAt ℝ k (fun ξ : ℝ ↦ δ * Real.exp (lam / (1 + δ) * ξ)) 0 :=
    fun k ↦ (analyticAt_const.mul
      (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))).contDiffAt
  have hexp2 : ∀ k : ℕ, ContDiffAt ℝ k (fun ξ : ℝ ↦ Real.exp (δ * lam / (1 + δ) * ξ)) 0 :=
    fun k ↦ (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).contDiffAt
  have hk_val (k : ℕ) (hk : 1 ≤ k) :
      iteratedDeriv k (mljConstantRatioLimit lam δ) 0 =
        C * (δ * (lam / (1 + δ)) ^ k - (δ * lam / (1 + δ)) ^ k) := by
    rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_const_add hk,
      iteratedDeriv_fun_sub (hexp1 k) (hexp2 k), iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_const_mul, iteratedDeriv_exp_const_mul]; simp
  refine ⟨by simp [mljConstantRatioLimit_def], ?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hk_val 1 le_rfl]; ring
  · rw [hk_val 2 (by decide)]; dsimp [C]; field_simp [hlam, hδ0.ne', h1d, h1md]
  · rw [hk_val 3 (by decide)]; dsimp [C]; field_simp [hlam, hδ0.ne', h1d, h1md]; ring

/-- **Quantitative `O(1 / p)` Constant-Ratio Asymptotics.** -/
theorem exists_mljRealReduced_constRatio_sub_le {lam δ : ℝ} {I : Set ℝ}
    (hlam : lam ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hI : Bornology.IsBounded I) :
    ∃ C > 0, ∃ P₀ > 0, ∀ p ≥ P₀, ∀ ξ ∈ I,
      |lambdaNormalForm lam (mljRealReducedPotential p (δ * p)) 1 ξ -
        mljConstantRatioLimit lam δ ξ| ≤ C / p := by
  obtain ⟨R, hR_nonneg, hR⟩ := bounded_abs_le_const hI
  have h1d : 0 < 1 + δ := by linarith
  have h1md : 0 < 1 - δ := by linarith
  set M := |lam| * R; have hM_nonneg : 0 ≤ M := by positivity
  set d_lim := lam ^ 2 * δ * (1 - δ) / (1 + δ) ^ 2; have hd_pos : 0 < d_lim := by positivity
  set K_arg := 3 * M / (1 + δ) ^ 2 + 2 * M ^ 2 / (1 + δ) ^ 2
  set B_arg := M / (1 + δ) + 1; set C_num := Real.exp B_arg * ((1 + δ) * K_arg)
  set M_lim := δ * Real.exp (M / (1 + δ)) + Real.exp (δ * M / (1 + δ)) + (1 - δ)
  set C_den := 12 * lam ^ 2 * δ * (1 - δ) / (1 + δ) ^ 3
  set C := 2 * (C_num * d_lim + M_lim * C_den) / d_lim ^ 2 + 1
  set P₀ := max 2 (max (2 * M / (1 + δ)) (max K_arg (2 * C_den / d_lim)))
  refine ⟨C, by positivity, P₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun p hp ξ hξ ↦ ?_⟩
  have hp_ge_two : 2 ≤ p := (le_max_left _ _).trans hp
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < δ * p := mul_pos hδ0 hp_pos
  have hqp : δ * p < p := mul_lt_of_lt_one_left hp_pos hδ1
  have hp1d : 0 < (1 + δ) * p + 3 := by positivity
  have hlamξ : |lam * ξ| ≤ M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR ξ hξ) (abs_nonneg lam)
  rw [lambdaNormalForm_mljRealReducedPotential hq_pos hqp hlam ξ, mljConstantRatioLimit_def]
  set s := lam * ξ / (p + δ * p + 3)
  have hsp3 : p + δ * p + 3 = (1 + δ) * p + 3 := by ring
  have hs_abs : |s| ≤ M / ((1 + δ) * p) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < p + δ * p + 3)]
    exact div_le_div₀ hM_nonneg hlamξ (by positivity) (by linarith)
  have hs_half : |s| ≤ 1 / 2 := by
    have h1 : 2 * M / (1 + δ) ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
    have hmul : 2 * M ≤ (1 + δ) * p := by have := (div_le_iff₀ h1d).mp h1; linarith
    exact hs_abs.trans ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith))
  have h1ms_pos : 0 < 1 - s := by linarith [(abs_le.mp hs_half).2]
  set Num_p := δ * (1 - s) ^ (-p) - (1 - s) ^ (-(δ * p)) + (1 - δ)
  set Den_p := lam ^ 2 * δ * (1 - δ) * p ^ 2 / ((1 + δ) * p + 3) ^ 2
  have hquot_p : (p + δ * p + 3) ^ 2 / (lam ^ 2 * p * (δ * p) * (p - δ * p)) *
      (δ * p * (1 - lam * ξ / (p + δ * p + 3)) ^ (-p) -
        p * (1 - lam * ξ / (p + δ * p + 3)) ^ (-(δ * p)) + p - δ * p) = Num_p / Den_p := by
    dsimp [Num_p, Den_p, s]; rw [hsp3]
    field_simp [hlam, hδ0.ne', h1md.ne', hp_pos.ne', (sub_pos.mpr hqp).ne', hp1d.ne']; ring
  set Num_lim := δ * Real.exp (lam * ξ / (1 + δ)) - Real.exp (δ * lam * ξ / (1 + δ)) + (1 - δ)
  have hquot_lim : (1 + δ) ^ 2 / (lam ^ 2 * δ * (1 - δ)) *
      (δ * Real.exp (lam * ξ / (1 + δ)) - Real.exp (δ * lam * ξ / (1 + δ)) + 1 - δ) =
      Num_lim / d_lim := by
    dsimp [Num_lim, d_lim]; field_simp [hlam, hδ0.ne', h1md.ne', h1d.ne']; ring
  rw [hquot_p, hquot_lim]
  have harg1 : |-p * Real.log (1 - s) - lam * ξ / (1 + δ)| ≤ K_arg / p := by
    have hlog := abs_log_one_add_sub_le (h := -s) (by simpa using hs_half)
    rw [show -p * Real.log (1 - s) - lam * ξ / (1 + δ) =
      -p * (Real.log (1 + -s) - -s) - 3 * (lam * ξ) / ((1 + δ) * ((1 + δ) * p + 3)) by
      rw [sub_eq_add_neg 1 s]; dsimp [s]; rw [hsp3]; field_simp [h1d.ne', hp1d.ne']; ring]
    have hp1 : |-p * (Real.log (1 + -s) - -s)| ≤ (2 * M ^ 2 / (1 + δ) ^ 2) / p := by
      rw [abs_mul, abs_neg, abs_of_pos hp_pos]
      have hsq : (-s) ^ 2 ≤ (M / ((1 + δ) * p)) ^ 2 := by
        rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
      exact (mul_le_mul_of_nonneg_left hlog hp_pos.le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two) hp_pos.le).trans_eq
          (by field_simp [h1d.ne', hp_pos.ne']))
    have hp2 : |3 * (lam * ξ) / ((1 + δ) * ((1 + δ) * p + 3))| ≤ (3 * M / (1 + δ) ^ 2) / p := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (mul_pos h1d hp1d)]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlamξ (by norm_num))
        (by positivity) (by nlinarith : (1 + δ) ^ 2 * p ≤ (1 + δ) * ((1 + δ) * p + 3))).trans_eq
        (by field_simp [h1d.ne', hp_pos.ne'])
    have htri := abs_add_le (-p * (Real.log (1 + -s) - -s))
      (-(3 * (lam * ξ) / ((1 + δ) * ((1 + δ) * p + 3))))
    rw [abs_neg, ← sub_eq_add_neg] at htri
    have hsum : (2 * M ^ 2 / (1 + δ) ^ 2) / p + (3 * M / (1 + δ) ^ 2) / p = K_arg / p := by
      dsimp [K_arg]; ring
    linarith [htri, hp1, hp2]
  have harg1_lim_bdd : |lam * ξ / (1 + δ)| ≤ B_arg := by
    rw [abs_div, abs_of_pos h1d]
    have h1 := div_le_div_of_nonneg_right hlamξ h1d.le; dsimp [B_arg]; linarith
  have harg1_bdd : |-p * Real.log (1 - s)| ≤ B_arg := by
    have hk : K_arg / p ≤ 1 := (div_le_one hp_pos).mpr
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp)
    have h1 : |lam * ξ / (1 + δ)| ≤ M / (1 + δ) := by
      rw [abs_div, abs_of_pos h1d]; exact div_le_div_of_nonneg_right hlamξ h1d.le
    have htri := abs_add_le (-p * Real.log (1 - s) - lam * ξ / (1 + δ)) (lam * ξ / (1 + δ))
    rw [show (-p * Real.log (1 - s) - lam * ξ / (1 + δ)) + lam * ξ / (1 + δ) =
      -p * Real.log (1 - s) by ring] at htri
    dsimp [B_arg]; linarith
  have hexp1_err : |(1 - s) ^ (-p) - Real.exp (lam * ξ / (1 + δ))| ≤
      Real.exp B_arg * K_arg / p := by
    rw [Real.rpow_def_of_pos h1ms_pos, mul_comm (Real.log (1 - s)) (-p)]
    exact (abs_exp_sub_exp_le harg1_bdd harg1_lim_bdd).trans
      ((mul_le_mul_of_nonneg_left harg1 (Real.exp_pos _).le).trans_eq (by ring))
  have harg2_bdd : |-(δ * p) * Real.log (1 - s)| ≤ B_arg := by
    rw [show -(δ * p) * Real.log (1 - s) = δ * (-p * Real.log (1 - s)) by ring, abs_mul,
      abs_of_pos hδ0]
    exact (mul_le_mul hδ1.le harg1_bdd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have harg2_lim_bdd : |δ * lam * ξ / (1 + δ)| ≤ B_arg := by
    rw [show δ * lam * ξ / (1 + δ) = δ * (lam * ξ / (1 + δ)) by ring, abs_mul, abs_of_pos hδ0]
    exact (mul_le_mul hδ1.le harg1_lim_bdd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hexp2_err : |(1 - s) ^ (-(δ * p)) - Real.exp (δ * lam * ξ / (1 + δ))| ≤
      Real.exp B_arg * K_arg / p := by
    rw [Real.rpow_def_of_pos h1ms_pos, mul_comm (Real.log (1 - s)) (-(δ * p))]
    have harg2 : |-(δ * p) * Real.log (1 - s) - δ * lam * ξ / (1 + δ)| ≤ K_arg / p := by
      rw [show -(δ * p) * Real.log (1 - s) - δ * lam * ξ / (1 + δ) =
        δ * (-p * Real.log (1 - s) - lam * ξ / (1 + δ)) by ring, abs_mul, abs_of_pos hδ0]
      exact (mul_le_mul hδ1.le harg1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_exp_sub_exp_le harg2_bdd harg2_lim_bdd).trans
      ((mul_le_mul_of_nonneg_left harg2 (Real.exp_pos _).le).trans_eq (by ring))
  have hnum_err : |Num_p - Num_lim| ≤ C_num / p := by
    rw [show Num_p - Num_lim = δ * ((1 - s) ^ (-p) - Real.exp (lam * ξ / (1 + δ))) -
      ((1 - s) ^ (-(δ * p)) - Real.exp (δ * lam * ξ / (1 + δ))) by dsimp [Num_p, Num_lim]; ring]
    have htri := abs_add_le (δ * ((1 - s) ^ (-p) - Real.exp (lam * ξ / (1 + δ))))
      (-((1 - s) ^ (-(δ * p)) - Real.exp (δ * lam * ξ / (1 + δ))))
    rw [abs_neg, abs_mul, abs_of_pos hδ0, ← sub_eq_add_neg] at htri
    exact htri.trans ((by gcongr : _ ≤ δ * (Real.exp B_arg * K_arg / p) +
      (Real.exp B_arg * K_arg / p)).trans_eq (by dsimp [C_num]; ring))
  have hden_err : |Den_p - d_lim| ≤ C_den / p := by
    rw [show Den_p - d_lim = lam ^ 2 * δ * (1 - δ) * (-(6 * (1 + δ) * p + 9)) /
      ((1 + δ) ^ 2 * ((1 + δ) * p + 3) ^ 2) by
        dsimp [Den_p, d_lim]; field_simp [h1d.ne', hp1d.ne']; ring,
      abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam), abs_of_pos hδ0,
      abs_of_pos h1md, abs_neg, abs_of_pos (by positivity : 0 < 6 * (1 + δ) * p + 9),
      abs_of_pos (mul_pos (pow_pos h1d 2) (pow_pos hp1d 2))]
    have hnum_le : 6 * (1 + δ) * p + 9 ≤ 12 * (1 + δ) * p := by nlinarith
    have hden_ge : (1 + δ) ^ 4 * p ^ 2 ≤ (1 + δ) ^ 2 * ((1 + δ) * p + 3) ^ 2 :=
      (by ring : (1 + δ) ^ 4 * p ^ 2 = (1 + δ) ^ 2 * ((1 + δ) * p) ^ 2).trans_le
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith : (1 + δ) * p ≤ (1 + δ) * p + 3) 2)
          (sq_nonneg _))
    exact (by gcongr : _ ≤ lam ^ 2 * δ * (1 - δ) * (12 * (1 + δ) * p) /
      ((1 + δ) ^ 4 * p ^ 2)).trans_eq (by dsimp [C_den]; field_simp [h1d.ne', hp_pos.ne'])
  have hden_half : d_lim / 2 ≤ Den_p := by
    have h1 : C_den / p ≤ d_lim / 2 := (div_le_iff₀ hp_pos).mpr (by
      have hmul := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp
      linarith [(div_le_iff₀ hd_pos).mp hmul])
    linarith [(abs_le.mp (hden_err.trans h1)).1]
  have hm_lim : |Num_lim| ≤ M_lim := by
    have ha2 := abs_add_le (δ * Real.exp (lam * ξ / (1 + δ))) (-Real.exp (δ * lam * ξ / (1 + δ)))
    rw [abs_neg, abs_mul, abs_of_pos hδ0, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), ← sub_eq_add_neg] at ha2
    have he1 : Real.exp (lam * ξ / (1 + δ)) ≤ Real.exp (M / (1 + δ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp hlamξ).2 h1d.le)
    have he2 : Real.exp (δ * lam * ξ / (1 + δ)) ≤ Real.exp (δ * M / (1 + δ)) := by
      rw [Real.exp_le_exp, mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp hlamξ).2 hδ0.le) h1d.le
    have ha1 := abs_add_le (δ * Real.exp (lam * ξ / (1 + δ)) - Real.exp (δ * lam * ξ / (1 + δ)))
      (1 - δ)
    rw [abs_of_pos h1md] at ha1; dsimp [Num_lim, M_lim]
    linarith [mul_le_mul_of_nonneg_left he1 hδ0.le]
  exact (abs_div_sub_div_le hd_pos hden_half).trans
    ((by gcongr : _ ≤ 2 * ((C_num / p) * d_lim + M_lim * (C_den / p)) / d_lim ^ 2).trans
      ((by ring : _ = (2 * (C_num * d_lim + M_lim * C_den) / d_lim ^ 2) / p).trans_le
        (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hp_pos.le)))

/-- **Uniform Constant-Ratio Convergence.** -/
theorem tendstoUniformlyOn_mljRealReduced_constRatio {lam δ : ℝ} {I : Set ℝ}
    (hlam : lam ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn (fun p : ℝ ↦ lambdaNormalForm lam (mljRealReducedPotential p (δ * p)) 1)
      (mljConstantRatioLimit lam δ) Filter.atTop I := by
  obtain ⟨C, _, P₀, hP₀, hbound⟩ := exists_mljRealReduced_constRatio_sub_le hlam hδ0 hδ1 hI
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε; refine Filter.eventually_atTop.mpr ⟨max P₀ (C / ε + 1), fun p hp ξ hξ ↦ ?_⟩
  have hp_pos : 0 < p := hP₀.trans_le ((le_max_left _ _).trans hp)
  have hp_gt : C / ε < p := by linarith [(le_max_right _ _).trans hp]
  rw [Real.dist_eq, abs_sub_comm]
  exact (hbound p ((le_max_left _ _).trans hp) ξ hξ).trans_lt
    ((div_lt_iff₀ hp_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hp_gt]))

/-- Exact $\lambda$-normal form `9 / (2 * lam ^ 2) * (exp (lam * ξ / 3) - 1) ^ 2` of Morse. -/
noncomputable def morseNormalForm (lam ξ : ℝ) : ℝ :=
  9 / (2 * lam ^ 2) * (Real.exp (lam * ξ / 3) - 1) ^ 2

theorem morseNormalForm_def (lam ξ : ℝ) :
    morseNormalForm lam ξ = 9 / (2 * lam ^ 2) * (Real.exp (lam * ξ / 3) - 1) ^ 2 := by rfl

/-- At `δ = 1 / 2`, `mljConstantRatioLimit lam (1 / 2) ξ = morseNormalForm lam ξ` (`lam ≠ 0`). -/
theorem mljConstantRatioLimit_one_half {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    mljConstantRatioLimit lam (1 / 2) ξ = morseNormalForm lam ξ := by
  rw [mljConstantRatioLimit_def, morseNormalForm_def]
  rw [show Real.exp (lam * ξ / (1 + 1 / 2)) = Real.exp (lam * ξ / 3) ^ 2 by
    rw [← Real.exp_nat_mul]; congr 1; ring,
    show Real.exp (1 / 2 * lam * ξ / (1 + 1 / 2)) = Real.exp (lam * ξ / 3) by congr 1; ring]
  field_simp [hlam]; ring

/-- `morseNormalForm lam` satisfies `IsLambdaNormalForm` for `lam ≠ 0`. -/
theorem isLambdaNormalForm_morseNormalForm {lam : ℝ} (hlam : lam ≠ 0) :
    IsLambdaNormalForm (morseNormalForm lam) lam := by
  rw [show morseNormalForm lam = mljConstantRatioLimit lam (1 / 2) from
    funext fun ξ ↦ (mljConstantRatioLimit_one_half hlam ξ).symm]
  exact isLambdaNormalForm_mljConstantRatioLimit hlam (by norm_num) (by norm_num)

/-- **Quantitative `O(1 / k)` Approximation of the Morse Normal Form (`m = k, n = 2k`).** -/
theorem exists_mljRealReduced_two_mul_morseNormalForm_sub_le {lam : ℝ} {I : Set ℝ}
    (hlam : lam ≠ 0) (hI : Bornology.IsBounded I) :
    ∃ C > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ ξ ∈ I,
      |lambdaNormalForm lam (mljRealReducedPotential (2 * (k : ℝ)) (k : ℝ)) 1 ξ -
        morseNormalForm lam ξ| ≤ C / (k : ℝ) := by
  obtain ⟨C₀, hC₀, P₀, _, hbound⟩ :=
    exists_mljRealReduced_constRatio_sub_le (δ := 1 / 2) hlam (by norm_num) (by norm_num) hI
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (P₀ / 2)
  refine ⟨C₀ / 2, by positivity, max K₁ 1, fun k hk ξ hξ ↦ ?_⟩
  have hk1 : P₀ / 2 < (k : ℝ) := hK₁.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hk))
  have h1 := hbound (2 * (k : ℝ)) (by linarith) ξ hξ
  rw [show (1 / 2 : ℝ) * (2 * (k : ℝ)) = (k : ℝ) by ring, mljConstantRatioLimit_one_half hlam ξ]
    at h1
  simpa [div_div, mul_comm (2 : ℝ)] using h1

/-- **Uniform Convergence of `V_{2k, k}` to `morseNormalForm lam`.** -/
theorem tendstoUniformlyOn_mljRealReduced_two_mul_morseNormalForm {lam : ℝ} {I : Set ℝ}
    (hlam : lam ≠ 0) (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn
      (fun k : ℕ ↦ lambdaNormalForm lam (mljRealReducedPotential (2 * (k : ℝ)) (k : ℝ)) 1)
      (morseNormalForm lam) Filter.atTop I := by
  have heq : (fun k : ℕ ↦ lambdaNormalForm lam (mljRealReducedPotential (2 * (k : ℝ)) (k : ℝ)) 1) =
      fun k : ℕ ↦ lambdaNormalForm lam
        (mljRealReducedPotential (2 * (k : ℝ)) ((1 / 2) * (2 * (k : ℝ)))) 1 := by ext k ξ; ring_nf
  rw [heq, ← funext (mljConstantRatioLimit_one_half hlam)]
  have ht := tendstoUniformlyOn_mljRealReduced_constRatio (δ := 1 / 2) hlam
    (by norm_num) (by norm_num) hI
  have ht2 := Filter.Tendsto.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  exact fun u hu ↦ ht2.eventually (ht u hu)

/-- Compiling witness showing omitting `1 / λ ^ 2` in the Morse formula gives second derivative
`4 ≠ 1` at `0` when `λ = -2`. -/
theorem morse_printed_omits_inv_lam_sq_counterexample :
    iteratedDeriv 2 (fun ξ : ℝ ↦ (9 / 2 : ℝ) * (Real.exp ((-2) * ξ / 3) - 1) ^ 2) 0 = 4 ∧
      iteratedDeriv 2 (morseNormalForm (-2)) 0 = 1 ∧
      morseNormalForm (-2) 1 ≠ (9 / 2 : ℝ) * (Real.exp ((-2) * (1 : ℝ) / 3) - 1) ^ 2 := by
  have hnorm := isLambdaNormalForm_morseNormalForm (lam := -2) (by norm_num)
  have hrel : (fun ξ : ℝ ↦ (9 / 2 : ℝ) * (Real.exp ((-2) * ξ / 3) - 1) ^ 2) =
      fun ξ : ℝ ↦ 4 * morseNormalForm (-2) ξ := by ext ξ; rw [morseNormalForm_def]; ring
  refine ⟨by rw [hrel, iteratedDeriv_const_mul_field, hnorm.iteratedDeriv_two_zero, mul_one],
    hnorm.iteratedDeriv_two_zero, fun hcontra ↦ ?_⟩
  rw [morseNormalForm_def] at hcontra
  have hpos : 0 < (Real.exp ((-2 : ℝ) * 1 / 3) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr
    fun heq ↦ by simp at heq)
  rcases mul_eq_zero.mp (by linarith : (9 / (2 * (-2 : ℝ) ^ 2) - (9 / 2 : ℝ)) *
      (Real.exp ((-2 : ℝ) * 1 / 3) - 1) ^ 2 = 0) with hcoeff | hzero
  · norm_num at hcoeff
  · exact hpos.ne' hzero

/-- **Toda Recovery as `δ → 0⁺`.** -/
theorem tendsto_mljConstantRatioLimit_nhdsWithin_zero {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    Tendsto (fun δ : ℝ ↦ mljConstantRatioLimit lam δ ξ) (𝓝[>] 0) (𝓝 (todaPotential lam ξ)) := by
  have hsplit : ∀ δ ∈ Ioo (0 : ℝ) 1, mljConstantRatioLimit lam δ ξ =
      ((1 + δ) ^ 2 / (lam ^ 2 * (1 - δ))) *
        (Real.exp (lam * ξ / (1 + δ)) - (Real.exp (δ * lam * ξ / (1 + δ)) - 1) / δ - 1) := by
    intro δ hδ; rw [mljConstantRatioLimit_def]
    field_simp [hδ.1.ne', (sub_pos.mpr hδ.2).ne', (by linarith [hδ.1] : 1 + δ ≠ 0)]; ring
  have hc1 : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ 2 / (lam ^ 2 * (1 - δ))) 0 :=
    ((continuousAt_const.add continuousAt_id).pow 2).div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by simp [hlam])
  have ht_pref : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ 2 / (lam ^ 2 * (1 - δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / lam ^ 2)) := by simpa using hc1.continuousWithinAt.tendsto
  have hc2 : ContinuousAt (fun δ : ℝ ↦ Real.exp (lam * ξ / (1 + δ))) 0 :=
    (Real.continuous_exp.continuousAt).comp
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num))
  have ht_exp1 : Tendsto (fun δ : ℝ ↦ Real.exp (lam * ξ / (1 + δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (lam * ξ))) := by simpa using hc2.continuousWithinAt.tendsto
  have ht_slope : Tendsto (fun δ : ℝ ↦ (Real.exp (δ * lam * ξ / (1 + δ)) - 1) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam * ξ)) := by
    let g : ℝ → ℝ := fun δ ↦ Real.exp (δ * lam * ξ / (1 + δ))
    have hg_deriv : HasDerivAt g (lam * ξ) 0 := by
      have hden : HasDerivAt (fun δ : ℝ ↦ 1 + δ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have hq : HasDerivAt (fun δ : ℝ ↦ (δ * (lam * ξ)) / (1 + δ)) _ 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (lam * ξ)).div hden (by norm_num)
      have harg' : HasDerivAt (fun δ : ℝ ↦ δ * lam * ξ / (1 + δ)) (lam * ξ) 0 := by
        rw [show (fun δ : ℝ ↦ δ * lam * ξ / (1 + δ)) = fun δ ↦ δ * (lam * ξ) / (1 + δ) by
          ext δ; ring]; simpa using hq
      simpa [g] using harg'.exp
    refine hg_deriv.tendsto_slope_zero_right.congr fun δ ↦ ?_; simp [g]; ring
  have ht_all : Tendsto (fun δ : ℝ ↦ ((1 + δ) ^ 2 / (lam ^ 2 * (1 - δ))) *
      (Real.exp (lam * ξ / (1 + δ)) - (Real.exp (δ * lam * ξ / (1 + δ)) - 1) / δ - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (todaPotential lam ξ)) := by
    rw [show todaPotential lam ξ = (1 / lam ^ 2) * (Real.exp (lam * ξ) - lam * ξ - 1) by
      rw [todaPotential_def]; ring]
    exact ht_pref.mul ((ht_exp1.sub ht_slope).sub tendsto_const_nhds)
  refine ht_all.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ; exact (hsplit δ hδ).symm

end ConstantRatioAndMorse

section IntegerExponentConstRatio

/-- Exact agreement of the real-exponent reduced MLJ potential at natural-number exponents with
`mljReducedPotential n m`. -/
@[simp]
theorem mljRealReducedPotential_natCast (n m : ℕ) (ρ : ℝ) :
    mljRealReducedPotential (n : ℝ) (m : ℝ) ρ = mljReducedPotential n m ρ := by
  rw [mljRealReducedPotential_def, mljReducedPotential_def,
    show -(n : ℝ) = (-(n : ℤ) : ℤ) by push_cast; rfl,
    show -(m : ℝ) = (-(m : ℤ) : ℤ) by push_cast; rfl,
    Real.rpow_intCast, Real.rpow_intCast]

/-- Exact agreement of `lambdaNormalForm lam (mljRealReducedPotential n m) 1` with
`mljNormalForm lam n m`. -/
@[simp]
theorem lambdaNormalForm_mljRealReduced_natCast (lam : ℝ) (n m : ℕ) :
    lambdaNormalForm lam (mljRealReducedPotential (n : ℝ) (m : ℝ)) 1 = mljNormalForm lam n m := by
  rw [mljNormalForm_def, funext (mljRealReducedPotential_natCast n m)]

/-- Uniform convergence of the integer-exponent MLJ normal form `mljNormalForm lam (a * k) (b * k)`
at fixed rational ratio `b / a ∈ (0, 1)` (`0 < b < a`) to `mljConstantRatioLimit lam (b / a)`. -/
theorem tendstoUniformlyOn_mljNormalForm_constRatio {lam : ℝ} (hlam : lam ≠ 0)
    {a b : ℕ} (hb : 0 < b) (hba : b < a) {I : Set ℝ} (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn (fun k : ℕ ↦ mljNormalForm lam (a * k) (b * k))
      (mljConstantRatioLimit lam ((b : ℝ) / a)) Filter.atTop I := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (hb.trans hba)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hδ0 : 0 < (b : ℝ) / a := div_pos hb_pos ha_pos
  have hδ1 : (b : ℝ) / a < 1 := (div_lt_one ha_pos).mpr (Nat.cast_lt.mpr hba)
  have heq : (fun k : ℕ ↦ mljNormalForm lam (a * k) (b * k)) =
      fun k : ℕ ↦ lambdaNormalForm lam
        (mljRealReducedPotential ((a : ℝ) * k) (((b : ℝ) / a) * ((a : ℝ) * k))) 1 := by
    ext k ξ
    rw [← lambdaNormalForm_mljRealReduced_natCast]
    have hmul : ((b : ℝ) / a) * ((a : ℝ) * k) = ((b * k : ℕ) : ℝ) := by
      push_cast; field_simp [ha_pos.ne']
    rw [hmul]; push_cast; rfl
  rw [heq]
  have ht := tendstoUniformlyOn_mljRealReduced_constRatio hlam hδ0 hδ1 hI
  have hta := Filter.Tendsto.const_mul_atTop ha_pos tendsto_natCast_atTop_atTop
  exact fun u hu ↦ hta.eventually (ht u hu)

/-- Supremum `O(1 / k)` convergence of the integer-exponent normal form
`mljNormalForm lam (2 * k) k` to `morseNormalForm lam` on any nonempty bounded set `I ⊆ ℝ`. -/
theorem sSup_abs_mljNormalForm_two_mul_sub_morseNormalForm_isBigO {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hIne : I.Nonempty) (hI : Bornology.IsBounded I) :
    (fun k : ℕ ↦ sSup ((fun ξ ↦ |mljNormalForm lam (2 * k) k ξ - morseNormalForm lam ξ|) '' I))
      =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / k) := by
  obtain ⟨C, _, K₀, hK₀⟩ := exists_mljRealReduced_two_mul_morseNormalForm_sub_le hlam hI
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨max K₀ 1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ ξ ∈ I, |mljNormalForm lam (2 * k) k ξ - morseNormalForm lam ξ| ≤ C / (k : ℝ) := by
    intro ξ hξ
    have h1 := hK₀ k ((le_max_left _ _).trans hk) ξ hξ
    rwa [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
      lambdaNormalForm_mljRealReduced_natCast] at h1
  have ⟨ξ₀, hξ₀⟩ := hIne
  have hsup_nonneg :
      0 ≤ sSup ((fun ξ ↦ |mljNormalForm lam (2 * k) k ξ - morseNormalForm lam ξ|) '' I) :=
    (abs_nonneg _).trans (le_csSup ⟨C / (k : ℝ), by rintro _ ⟨ξ, hξ, rfl⟩; exact hpt ξ hξ⟩
      ⟨ξ₀, hξ₀, rfl⟩)
  have hsup_le :
      sSup ((fun ξ ↦ |mljNormalForm lam (2 * k) k ξ - morseNormalForm lam ξ|) '' I) ≤
        C / (k : ℝ) :=
    csSup_le (hIne.image _) (by rintro _ ⟨ξ, hξ, rfl⟩; exact hpt ξ hξ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
    abs_of_pos (one_div_pos.mpr hk_pos)]
  simpa [div_eq_mul_inv] using hsup_le

/-- Uniform convergence of the integer-exponent normal form `mljNormalForm lam (2 * k) k` to
`morseNormalForm lam` on any bounded set `I ⊆ ℝ`. -/
theorem tendstoUniformlyOn_mljNormalForm_two_mul_morseNormalForm {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn (fun k : ℕ ↦ mljNormalForm lam (2 * k) k)
      (morseNormalForm lam) Filter.atTop I := by
  have h := tendstoUniformlyOn_mljNormalForm_constRatio (a := 2) (b := 1) hlam one_pos one_lt_two hI
  have h12 : ((1 : ℕ) : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num
  rwa [h12, funext (mljConstantRatioLimit_one_half hlam),
    show (fun k : ℕ ↦ mljNormalForm lam (2 * k) (1 * k)) =
      fun k : ℕ ↦ mljNormalForm lam (2 * k) k by ext k ξ; rw [one_mul]] at h


end IntegerExponentConstRatio

end Papers.arxiv_2307_00596
