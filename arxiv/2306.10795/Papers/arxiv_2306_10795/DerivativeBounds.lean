module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10795.Concentration
public import Papers.arxiv_2306_10795.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2306_10795.Moments
import Papers.arxiv_2306_10795.Potentials

/-!
# First- and Higher-Derivative Bounds for Random Polynomials

Formalization of the Gaussian/Berry–Esseen logarithmic-product tail tools, the conditional
first-derivative lower bound, its `|\log|`-erratum counterexample and
circular-law non-vacuity witness, and the conditional higher-derivative moment bounds from
Subhajit Ghosh, *On the Number of components of random
polynomial lemniscates* (`main.tex`, Sections 2 and 4).


## Main declarations

- **Gaussian CDF & Berry–Esseen log-product tail tools**:
  - `Papers.arxiv_2306_10795.half_sub_le_cdf_gaussianReal_neg`
  - `Papers.arxiv_2306_10795.measureReal_exp_le_prod_Ico_norm_sub_ge`
  - `Papers.arxiv_2306_10795.measureReal_prod_Ico_norm_sub_le_exp_neg_ge`
- **First-derivative lower bound**:
  - `Papers.arxiv_2306_10795.cond_real_exp_sqrt_le_norm_derivative_ge_sub`
  - `Papers.arxiv_2306_10795.cond_real_exp_sqrt_le_norm_derivative_ge`
  - `Papers.arxiv_2306_10795.exists_cond_real_exp_sqrt_le_norm_derivative_ge`
- **Erratum counterexample & non-vacuity witness**:
  - `Papers.arxiv_2306_10795.exists_derivative_L_bound_abs_log_erratum_counterexample`
  - `Papers.arxiv_2306_10795.exists_derivative_L_bound_witness`
- **Higher-derivative moment bounds**:
  - `Papers.arxiv_2306_10795.norm_hasseDeriv_monicFromRoots_eval_zero_div_le_of_sep`
  - `Papers.arxiv_2306_10795.cond_real_norm_hasseDeriv_div_deriv_le`
  - `Papers.arxiv_2306_10795.cond_real_inv_factorial_norm_iterated_deriv_div_deriv_le`

## Source correspondence

- `\label{derivative L bound}` (`main.tex`, lines 386–417) —
  `Papers.arxiv_2306_10795.cond_real_exp_sqrt_le_norm_derivative_ge_sub`,
  `Papers.arxiv_2306_10795.cond_real_exp_sqrt_le_norm_derivative_ge`,
  `Papers.arxiv_2306_10795.exists_cond_real_exp_sqrt_le_norm_derivative_ge`.
- `\label{higher derivative bounds}` (`main.tex`, lines 419–436) —
  `Papers.arxiv_2306_10795.norm_hasseDeriv_monicFromRoots_eval_zero_div_le_of_sep`,
  `Papers.arxiv_2306_10795.cond_real_norm_hasseDeriv_div_deriv_le`,
  `Papers.arxiv_2306_10795.cond_real_inv_factorial_norm_iterated_deriv_div_deriv_le`.
- Berry–Esseen log-product tail tools (`main.tex`, lines 759–763, 878–881) —
  `Papers.arxiv_2306_10795.half_sub_le_cdf_gaussianReal_neg`,
  `Papers.arxiv_2306_10795.measureReal_exp_le_prod_Ico_norm_sub_ge`,
  `Papers.arxiv_2306_10795.measureReal_prod_Ico_norm_sub_le_exp_neg_ge`.

## Formalization Notes

- In `\label{derivative L bound}` (`main.tex`, line 387), the literal condition
  `E[\left|\log|z - X_1|\right|] \ge -M/\sqrt{n}` includes an erroneous outer absolute value,
  making the inequality vacuously true for `M = 0`; the proof (`main.tex`, line 403) requires the
  signed expectation `E[\log|z - X_1|] \ge -M/\sqrt{n}`. With i.i.d. uniform roots on
  `(1 / 2) S^1` and `B = \{z : 1 / 4 \le |z| \le 1 / 2\}`, every `L^p` moment (`1 \le p \le 3`)
  and centered variance lower bound holds, `E[|\log|z - X_1||] \ge 0`, yet
  `P(|P_n'(X_1)| \ge e^{\sqrt{n}} \mid X_1 \in B) \le (1 / 2)^{n - 1} \to 0`; see
  `Papers.arxiv_2306_10795.exists_derivative_L_bound_abs_log_erratum_counterexample`.
- In `\label{derivative L bound}` (`main.tex`, lines 387, 407), the proof writes the uncentered
  second moment `\sigma^2(z) = E[(\log|z - X_j|)^2]` rather than `\mathrm{Var}(\log|z - X_j|)`
  and assumes a uniform positive lower bound on `\sigma^2(z)` from `L^p` upper bounds alone;
  formalizing the lemma requires an explicit uniform positive variance lower bound `v_0 > 0`,
  non-atomicity `P(X_1 = z) = 0`, `n \ge 2`, and `P(X_1 \in B_n) > 0` for conditioning.
- In `\label{higher derivative bounds}` (`main.tex`, line 420), under Mathlib's totalized
  `0^{-1} = 0` and `a / 0 = 0`, the bound holds unconditionally for all `1 \le n`, `1 \le k`, and
  measurable `B` (including `P(X_1 \in B) = 0`, where `cond` is the zero measure).
-/

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. Gaussian CDF and Berry–Esseen log-product tail tools -/

private lemma cond_real_apply_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s t : Set Ω} (hs : NullMeasurableSet s P) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, Measure.real,
    Measure.restrict_apply₀' hs, Set.inter_comm t s, ENNReal.toReal_inv, ← Measure.real,
    ← Measure.real, inv_mul_eq_div]

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∈ s) :
    P.real s = 1 := by
  have hcomp : P sᶜ = 0 := ae_iff.mp hs
  have hge : 1 ≤ P s := by
    have hu : P Set.univ ≤ P s + P sᶜ :=
      (le_of_eq (by rw [Set.union_compl_self])).trans (measure_union_le s sᶜ)
    rwa [hcomp, add_zero, measure_univ] at hu
  rw [Measure.real, le_antisymm prob_le_one hge, ENNReal.toReal_one]

/-- Lower bound for the standard normal CDF in the left half-line:
`1 / 2 - x ≤ cdf (gaussianReal 0 1) (-x)` for all `0 ≤ x`. -/
theorem half_sub_le_cdf_gaussianReal_neg {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 - x ≤ cdf (gaussianReal 0 1) (-x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hdiff : ∀ t : ℝ, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
    fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Icc (-x) 0) :=
    (Differentiable.continuous fun t ↦ (hdiff t).differentiableAt).continuousOn
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
    (gaussianPDFReal 0 1) (neg_lt_zero.mpr hx_pos) hcont fun t _ ↦ hdiff t
  have hpdf_le : gaussianPDFReal 0 1 c ≤ 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsqrt : (1 : ℝ) ≤ √(2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
    have hexp : Real.exp (-(c ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact (mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hc_eq : cdf (gaussianReal 0 1) 0 - cdf (gaussianReal 0 1) (-x) =
      gaussianPDFReal 0 1 c * x := by
    rw [hc, sub_neg_eq_add, zero_add, div_mul_cancel₀ _ hx_pos.ne']
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hc_eq
  nlinarith

private lemma ae_Ico_ne_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ}
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P) {z : ℂ}
    (hnoatom : P.real {ω | X 0 ω = z} = 0) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ j ∈ Finset.Ico 1 n, X j ω ≠ z := by
  have h0 : P {ω | X 0 ω = z} = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp hnoatom
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂P, X j ω ≠ z := fun j ↦ by
    rw [ae_iff]
    have hpre : {ω | ¬X j ω ≠ z} = X j ⁻¹' {z} := by ext ω; simp
    have hpre0 : {ω | X 0 ω = z} = X 0 ⁻¹' {z} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hident j).aemeasurable_fst
        (measurableSet_singleton z),
      (hident j).map_eq,
      Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst (measurableSet_singleton z),
      ← hpre0, h0]
  exact (Filter.eventually_all_finset (Finset.Ico 1 n)).mpr fun j _ ↦ hj j

private lemma berryEsseen_log_prod_Ico_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {z : ℂ} {v₀ C₃ : ℝ} (hv₀ : 0 < v₀)
    (hint3 : Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P)
    (hC₃ : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃)
    (hvar : v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P)
    {n : ℕ} (hn : 2 ≤ n) :
    let μ : ℝ := ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P
    let σ : ℝ := √(∫ ω, (Real.log ‖z - X 0 ω‖ - μ) ^ 2 ∂P)
    √v₀ ≤ σ ∧ ∀ x : ℝ,
      |P.real {ω | ((∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) - ((n : ℝ) - 1) * μ) /
          (σ * √((n : ℝ) - 1)) ≤ x} - cdf (gaussianReal 0 1) x| ≤
        24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) := by
  intro μ σ
  let L : Ω → ℝ := fun ω ↦ Real.log ‖z - X 0 ω‖
  let g : ℂ → ℝ := fun w ↦ Real.log ‖z - w‖
  have hg_meas : Measurable g := Real.measurable_log.comp
    (continuous_norm.comp (continuous_const.sub continuous_id)).measurable
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hL_aem : AEMeasurable L P := hg_meas.comp_aemeasurable (hX_aem 0)
  have hint3_nat : Integrable (fun ω ↦ |L ω| ^ 3) P :=
    hint3.congr (Filter.Eventually.of_forall fun ω ↦
      show |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) = |L ω| ^ 3 from Real.rpow_ofNat |L ω| 3)
  have hL_int : Integrable L P := by
    refine ((integrable_const (1 : ℝ)).add hint3_nat).mono' hL_aem.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    rcases le_or_gt |L ω| 1 with h1 | h1
    · linarith [pow_nonneg (abs_nonneg (L ω)) 3]
    · have hp : |L ω| ≤ |L ω| ^ 3 := by nlinarith [sq_nonneg |L ω|]
      linarith
  have hL_abs_int : Integrable (fun ω ↦ |L ω|) P := hL_int.abs
  have hL2_int : Integrable (fun ω ↦ L ω ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hint3_nat).mono'
      (hL_aem.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    rcases le_or_gt |L ω| 1 with h1 | h1
    · have : |L ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (L ω)]
      linarith [pow_nonneg (abs_nonneg (L ω)) 3]
    · have hp : |L ω| ^ 2 ≤ |L ω| ^ 3 := by nlinarith [sq_nonneg |L ω|]
      linarith
  have hL_sub3_bound : ∀ ω, |L ω - μ| ^ 3 ≤ 4 * (|L ω| ^ 3 + |μ| ^ 3) := fun ω ↦ by
    have htri : |L ω - μ| ≤ |L ω| + |μ| := abs_sub (L ω) μ
    have hcub : (|L ω| + |μ|) ^ 3 ≤ 4 * (|L ω| ^ 3 + |μ| ^ 3) := by
      nlinarith [sq_nonneg (|L ω| - |μ|), abs_nonneg (L ω), abs_nonneg μ]
    exact (pow_le_pow_left₀ (abs_nonneg _) htri 3).trans hcub
  have hL_sub3_int : Integrable (fun ω ↦ |L ω - μ| ^ 3) P := by
    refine ((hint3_nat.const_mul 4).add (integrable_const (4 * |μ| ^ 3))).mono'
      ((continuous_abs.pow 3).measurable.comp_aemeasurable
        (hL_aem.sub_const μ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    linarith [hL_sub3_bound ω]
  have hmu_cub : |μ| ^ 3 ≤ ∫ ω, |L ω| ^ 3 ∂P := by
    have habs_le : |μ| ≤ ∫ ω, |L ω| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm L
    have hjensen : (∫ ω, |L ω| ∂P) ^ 3 ≤ ∫ ω, |L ω| ^ 3 ∂P :=
      (convexOn_pow 3).map_integral_le (continuous_pow 3).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (L ω)) hL_abs_int hint3_nat
    exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 3).trans hjensen
  have hL_sub3_le : ∫ ω, |L ω - μ| ^ 3 ∂P ≤ 8 * C₃ := by
    have h1 : ∫ ω, |L ω - μ| ^ 3 ∂P ≤ ∫ ω, (4 * |L ω| ^ 3 + 4 * |μ| ^ 3) ∂P :=
      integral_mono hL_sub3_int ((hint3_nat.const_mul 4).add (integrable_const (4 * |μ| ^ 3)))
        fun ω ↦ by linarith [hL_sub3_bound ω]
    have h2 : ∫ ω, (4 * |L ω| ^ 3 + 4 * |μ| ^ 3) ∂P =
        4 * (∫ ω, |L ω| ^ 3 ∂P) + 4 * |μ| ^ 3 := by
      rw [integral_add (hint3_nat.const_mul 4) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hC₃_nat : ∫ ω, |L ω| ^ 3 ∂P ≤ C₃ := by
      have heq : (fun ω ↦ |L ω| ^ 3) = fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) := by
        ext ω; exact (Real.rpow_ofNat |L ω| 3).symm
      rw [heq]; exact hC₃
    linarith
  have hvar_nn : 0 ≤ ∫ ω, (L ω - μ) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hsqrt_v0_le : √v₀ ≤ σ := Real.sqrt_le_sqrt hvar
  have hσ_pos : 0 < σ := lt_of_lt_of_le (Real.sqrt_pos.mpr hv₀) hsqrt_v0_le
  have hσ_sq : ∫ ω, (L ω - μ) ^ 2 ∂P = σ ^ 2 := (Real.sq_sqrt hvar_nn).symm
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g (X (k + 1) ω) - μ
  have hind_Y : iIndepFun Y P :=
    (hind.precomp Nat.succ_injective).comp (fun _ w ↦ g w - μ) (fun _ ↦ hg_meas.sub_const μ)
  have hident_Y : ∀ j : ℕ, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    ((hident (j + 1)).trans (hident 1).symm).comp (hg_meas.sub_const μ)
  have hident_Y0 : IdentDistrib (Y 0) (fun ω ↦ L ω - μ) P P :=
    (hident 1).comp (hg_meas.sub_const μ)
  have hY0_int3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P :=
    (hident_Y0.comp (continuous_abs.pow 3).measurable).integrable_iff.mpr hL_sub3_int
  have hY0_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    rw [hident_Y0.integral_eq, integral_sub hL_int (integrable_const μ), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hY0_var : ∫ ω, Y 0 ω ^ 2 ∂P = σ ^ 2 := by
    have h := (hident_Y0.comp (measurable_id.pow_const 2)).integral_eq
    simpa only [Function.comp_apply, id_eq] using h.trans hσ_sq
  have hY0_cube_le : ∫ ω, |Y 0 ω| ^ 3 ∂P ≤ 8 * C₃ := by
    have h := (hident_Y0.comp (continuous_abs.pow 3).measurable).integral_eq
    simp only [Function.comp_apply] at h
    exact h.trans_le hL_sub3_le
  refine ⟨hsqrt_v0_le, fun x ↦ ?_⟩
  have hn_sub : 1 ≤ n - 1 := by omega
  have hsum_eq : ∀ ω, (∑ k ∈ Finset.range (n - 1), Y k ω) =
      (∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) - ((n : ℝ) - 1) * μ := fun ω ↦ by
    have hIco : ∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖ =
        ∑ k ∈ Finset.range (n - 1), g (X (k + 1) ω) := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [g, add_comm 1 k]
    rw [hIco, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbe := abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le hind_Y hident_Y hY0_int3
    hY0_mean hσ_pos hY0_var hn_sub x
  simp_rw [hsum_eq, hcast] at hbe
  refine hbe.trans ?_
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_n1_pos : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  have hv_cube : v₀ * √v₀ ≤ σ ^ 3 := by
    have h1 : (√v₀) ^ 3 ≤ σ ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_v0_le 3
    have h2 : (√v₀) ^ 3 = v₀ * √v₀ := by rw [pow_succ, Real.sq_sqrt hv₀.le]
    linarith
  have hnum_nn : 0 ≤ 3 * ∫ ω, |Y 0 ω| ^ 3 ∂P :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
  have hnum : 3 * ∫ ω, |Y 0 ω| ^ 3 ∂P ≤ 24 * C₃ := by linarith
  have h24_nn : 0 ≤ 24 * C₃ := hnum_nn.trans hnum
  have hden_pos : 0 < v₀ * √v₀ * √((n : ℝ) - 1) := by positivity
  have hden_le : v₀ * √v₀ * √((n : ℝ) - 1) ≤ σ ^ 3 * √((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hv_cube hsqrt_n1_pos.le
  exact div_le_div₀ h24_nn hnum hden_pos hden_le

/-- Fixed-`z` Berry–Esseen lower tail bound for the product `∏ j ∈ Ico 1 n, ‖z - X j ω‖ ≥ exp a`
when `n ≥ 2` and `a - (n - 1) * E[log ‖z - X 0‖] ≤ x_max * (√v₀ * √(n - 1))`. -/
theorem measureReal_exp_le_prod_Ico_norm_sub_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {z : ℂ} (hnoatom : P.real {ω | X 0 ω = z} = 0)
    {v₀ C₃ : ℝ} (hv₀ : 0 < v₀)
    (hint3 : Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P)
    (hC₃ : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃)
    (hvar : v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P)
    {n : ℕ} (hn : 2 ≤ n) {a x_max : ℝ} (hx_max : 0 ≤ x_max)
    (hbound : a - ((n : ℝ) - 1) * (∫ ω, Real.log ‖z - X 0 ω‖ ∂P) ≤
      x_max * (√v₀ * √((n : ℝ) - 1))) :
    cdf (gaussianReal 0 1) (-x_max) - 24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) ≤
      P.real {ω | Real.exp a ≤ ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖} := by
  let μ : ℝ := ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P
  let σ : ℝ := √(∫ ω, (Real.log ‖z - X 0 ω‖ - μ) ^ 2 ∂P)
  let S : Ω → ℝ := fun ω ↦
    ((∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) - ((n : ℝ) - 1) * μ) /
      (σ * √((n : ℝ) - 1))
  obtain ⟨hsqrt_v0_le, hbe⟩ :=
    berryEsseen_log_prod_Ico_bound hind hident hv₀ hint3 hC₃ hvar hn
  have hS_aem : AEMeasurable S P := by
    have hterm : ∀ j : ℕ, AEMeasurable (fun ω ↦ Real.log ‖z - X j ω‖) P := fun j ↦
      (Real.measurable_log.comp
        (continuous_norm.comp (continuous_const.sub continuous_id)).measurable).comp_aemeasurable
        (hident j).aemeasurable_fst
    exact ((Finset.aemeasurable_fun_sum (Finset.Ico 1 n) fun j _ ↦ hterm j).sub_const _).div_const _
  have hS_null : NullMeasurableSet {ω | S ω ≤ x_max} P :=
    hS_aem.nullMeasurable measurableSet_Iic
  have hcompl : P.real {ω | x_max < S ω} = 1 - P.real {ω | S ω ≤ x_max} := by
    have hset : {ω | x_max < S ω} = {ω | S ω ≤ x_max}ᶜ := by ext ω; simp [not_le]
    have hsum : P {ω | S ω ≤ x_max} + P {ω | S ω ≤ x_max}ᶜ = 1 := by
      rw [measure_add_measure_compl₀ hS_null, measure_univ]
    have hsum_real := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one]
      at hsum_real
    rw [hset, Measure.real, Measure.real]
    linarith
  have hgt : cdf (gaussianReal 0 1) (-x_max) - 24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) ≤
      P.real {ω | x_max < S ω} := by
    have hle := (abs_le.mp (hbe x_max)).2
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg x_max]
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_n1_pos : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  have hσ_pos : 0 < σ := lt_of_lt_of_le (Real.sqrt_pos.mpr hv₀) hsqrt_v0_le
  have hscale_pos : 0 < σ * √((n : ℝ) - 1) := mul_pos hσ_pos hsqrt_n1_pos
  have hae_ne := ae_Ico_ne_of_identDistrib hident hnoatom n
  have hmono_ae : P.real {ω | x_max < S ω} ≤
      P.real {ω | Real.exp a ≤ ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖} := by
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hae_ne] with ω hω_ne hω_S
    have h1 : x_max * (√v₀ * √((n : ℝ) - 1)) ≤ x_max * (σ * √((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_v0_le hsqrt_n1_pos.le) hx_max
    have h2 : x_max * (σ * √((n : ℝ) - 1)) <
        (∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) - ((n : ℝ) - 1) * μ := by
      dsimp only [S] at hω_S
      exact (lt_div_iff₀ hscale_pos).mp hω_S
    have ha_le : a ≤ ∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖ := by linarith
    have hexp_prod : Real.exp (∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) =
        ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖ := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j hj ↦
        Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hω_ne j hj).symm))
    rw [← hexp_prod]
    exact Real.exp_le_exp.mpr ha_le
  exact hgt.trans hmono_ae

/-- Fixed-`z` Berry–Esseen small-product lower bound for `∏ j ∈ Ico 1 n, ‖z - X j ω‖ ≤ exp (-a)`
when `n ≥ 2` and `a + (n - 1) * E[log ‖z - X 0‖] ≤ x_max * (√v₀ * √(n - 1))`. -/
theorem measureReal_prod_Ico_norm_sub_le_exp_neg_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {z : ℂ} (hnoatom : P.real {ω | X 0 ω = z} = 0)
    {v₀ C₃ : ℝ} (hv₀ : 0 < v₀)
    (hint3 : Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P)
    (hC₃ : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃)
    (hvar : v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P)
    {n : ℕ} (hn : 2 ≤ n) {a x_max : ℝ} (hx_max : 0 ≤ x_max)
    (hbound : a + ((n : ℝ) - 1) * (∫ ω, Real.log ‖z - X 0 ω‖ ∂P) ≤
      x_max * (√v₀ * √((n : ℝ) - 1))) :
    cdf (gaussianReal 0 1) (-x_max) - 24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) ≤
      P.real {ω | ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖ ≤ Real.exp (-a)} := by
  let μ : ℝ := ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P
  let σ : ℝ := √(∫ ω, (Real.log ‖z - X 0 ω‖ - μ) ^ 2 ∂P)
  let S : Ω → ℝ := fun ω ↦
    ((∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) - ((n : ℝ) - 1) * μ) /
      (σ * √((n : ℝ) - 1))
  obtain ⟨hsqrt_v0_le, hbe⟩ :=
    berryEsseen_log_prod_Ico_bound hind hident hv₀ hint3 hC₃ hvar hn
  have hle : cdf (gaussianReal 0 1) (-x_max) - 24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) ≤
      P.real {ω | S ω ≤ -x_max} := by
    have hlow := (abs_le.mp (hbe (-x_max))).1
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_n1_pos : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  have hσ_pos : 0 < σ := lt_of_lt_of_le (Real.sqrt_pos.mpr hv₀) hsqrt_v0_le
  have hscale_pos : 0 < σ * √((n : ℝ) - 1) := mul_pos hσ_pos hsqrt_n1_pos
  have hae_ne := ae_Ico_ne_of_identDistrib hident hnoatom n
  have hmono_ae : P.real {ω | S ω ≤ -x_max} ≤
      P.real {ω | ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖ ≤ Real.exp (-a)} := by
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hae_ne] with ω hω_ne hω_S
    have h1 : x_max * (√v₀ * √((n : ℝ) - 1)) ≤ x_max * (σ * √((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_v0_le hsqrt_n1_pos.le) hx_max
    have h2 : (∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) - ((n : ℝ) - 1) * μ ≤
        -x_max * (σ * √((n : ℝ) - 1)) := by
      dsimp only [S] at hω_S
      exact (div_le_iff₀ hscale_pos).mp hω_S
    have hsum_le : ∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖ ≤ -a := by linarith
    have hexp_prod : Real.exp (∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖) =
        ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖ := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j hj ↦
        Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hω_ne j hj).symm))
    rw [← hexp_prod]
    exact Real.exp_le_exp.mpr hsum_le
  exact hle.trans hmono_ae

/-! ### 2. Conditional lower bound on `|P_n'(X_0)|` (Lemma 2.6) -/

/-- Explicit finite-`n` conditional lower bound on `P(|P_n'(X_0)| ≥ exp √n ∣ X_0 ∈ B)` via
Fubini conditioning and Berry–Esseen. -/
theorem cond_real_exp_sqrt_le_norm_derivative_ge_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set ℂ} (hB : MeasurableSet B) (hB_pos : 0 < P.real {ω | X 0 ω ∈ B})
    {v₀ C₃ M : ℝ} (hv₀ : 0 < v₀) (hM : 0 ≤ M)
    (hnoatom : ∀ z ∈ B, P.real {ω | X 0 ω = z} = 0)
    (hmom3 : ∀ z ∈ B, Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P ∧
      ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃)
    (hvar : ∀ z ∈ B, v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P)
    {n : ℕ} (hn : 2 ≤ n)
    (hmean : ∀ z ∈ B, -M / √(n : ℝ) ≤ ∫ ω, Real.log ‖z - X 0 ω‖ ∂P) :
    cdf (gaussianReal 0 1) (-(√2 * (M + 1) / √v₀)) - 24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) ≤
      (P[|{ω | X 0 ω ∈ B}]).real
        {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖} := by
  have hn1 : 1 ≤ n := by omega
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  let Y : Ω → (Finset.Ico 1 n → ℂ) := fun ω j ↦ X j.1 ω
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX_aem j.1
  let S : Set (ℂ × (Finset.Ico 1 n → ℂ)) :=
    {p | Real.exp √(n : ℝ) ≤ ∏ j : Finset.Ico 1 n, ‖p.1 - p.2 j‖}
  have hS_cont : Continuous fun p : ℂ × (Finset.Ico 1 n → ℂ) ↦
      ∏ j : Finset.Ico 1 n, ‖p.1 - p.2 j‖ := by
    fun_prop
  have hS_meas : MeasurableSet S := (isClosed_Ici.preimage hS_cont).measurableSet
  have hevent_eq : {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖} =
      {ω | (X 0 ω, Y ω) ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S, randomRootPoly_def,
      derivative_monicFromRoots_eval_zero hn1 (fun i ↦ X i ω), norm_prod]
    rw [Finset.prod_coe_sort (Finset.Ico 1 n) (fun j ↦ ‖X 0 ω - X j ω‖)]
  rw [cond_real_apply_of_nullMeasurable (s := {ω | X 0 ω ∈ B})
    ((hX_aem 0).nullMeasurable hB), hevent_eq]
  change _ ≤ P.real {ω | X 0 ω ∈ B ∧ (X 0 ω, Y ω) ∈ S} / P.real {ω | X 0 ω ∈ B}
  rw [measureReal_mem_and_prod_eq_setIntegral hind hn1 (fun j _ ↦ hX_aem j) hB hS_meas]
  let c : ℝ := cdf (gaussianReal 0 1) (-(√2 * (M + 1) / √v₀)) -
    24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1))
  let f : ℂ → ℝ := fun z ↦ P.real {ω | (z, Y ω) ∈ S}
  have hf_meas : Measurable f := by
    have hfib : ∀ z : ℂ, f z = ((P.map Y) {y | (z, y) ∈ S}).toReal := fun z ↦ by
      dsimp only [f]
      have hfib_meas : MeasurableSet {y : Finset.Ico 1 n → ℂ | (z, y) ∈ S} :=
        hS_meas.preimage measurable_prodMk_left
      change (P (Y ⁻¹' {y | (z, y) ∈ S})).toReal = ((P.map Y) {y | (z, y) ∈ S}).toReal
      rw [Measure.map_apply_of_aemeasurable hY_aem hfib_meas]
    rw [show f = fun z ↦ ((P.map Y) {y | (z, y) ∈ S}).toReal from funext hfib]
    exact (measurable_measure_prodMk_left hS_meas).ennreal_toReal
  have hf_int : IntegrableOn f B (P.map (X 0)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hc_int : IntegrableOn (fun _ : ℂ ↦ c) B (P.map (X 0)) :=
    integrableOn_const (hs := measure_ne_top _ _)
  have hx_max_nn : 0 ≤ √2 * (M + 1) / √v₀ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hle_on : ∀ z ∈ B, c ≤ f z := fun z hz ↦ by
    have hbound : √(n : ℝ) - ((n : ℝ) - 1) * (∫ ω, Real.log ‖z - X 0 ω‖ ∂P) ≤
        (√2 * (M + 1) / √v₀) * (√v₀ * √((n : ℝ) - 1)) := by
      have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1_nn : 0 ≤ (n : ℝ) - 1 := by linarith
      have hmean_neg : -((n : ℝ) - 1) * (∫ ω, Real.log ‖z - X 0 ω‖ ∂P) ≤
          ((n : ℝ) - 1) * (M / √(n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (neg_le_neg (hmean z hz)) hn1_nn
        calc -((n : ℝ) - 1) * (∫ ω, Real.log ‖z - X 0 ω‖ ∂P)
            = ((n : ℝ) - 1) * (-∫ ω, Real.log ‖z - X 0 ω‖ ∂P) := by ring
          _ ≤ ((n : ℝ) - 1) * -(-M / √(n : ℝ)) := h1
          _ = ((n : ℝ) - 1) * (M / √(n : ℝ)) := by ring
      have hn_div : ((n : ℝ) - 1) * (M / √(n : ℝ)) ≤ M * √(n : ℝ) := by
        have hle_n : ((n : ℝ) - 1) / √(n : ℝ) ≤ (n : ℝ) / √(n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hsqrt_n_pos.le
        calc ((n : ℝ) - 1) * (M / √(n : ℝ)) = M * (((n : ℝ) - 1) / √(n : ℝ)) := by ring
          _ ≤ M * ((n : ℝ) / √(n : ℝ)) := mul_le_mul_of_nonneg_left hle_n hM
          _ = M * √(n : ℝ) := by rw [Real.div_sqrt]
      have hsqrt_le : √(n : ℝ) ≤ √2 * √((n : ℝ) - 1) := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by linarith)
      have hcancel : (√2 * (M + 1) / √v₀) * (√v₀ * √((n : ℝ) - 1)) =
          (M + 1) * (√2 * √((n : ℝ) - 1)) := by
        have hv_ne : √v₀ ≠ 0 := (Real.sqrt_pos.mpr hv₀).ne'
        field_simp [hv_ne]
      rw [hcancel]
      calc √(n : ℝ) - ((n : ℝ) - 1) * (∫ ω, Real.log ‖z - X 0 ω‖ ∂P)
          ≤ √(n : ℝ) + ((n : ℝ) - 1) * (M / √(n : ℝ)) := by linarith
        _ ≤ √(n : ℝ) + M * √(n : ℝ) := by linarith
        _ = (M + 1) * √(n : ℝ) := by ring
        _ ≤ (M + 1) * (√2 * √((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
    have hprod_eq : {ω | (z, Y ω) ∈ S} =
        {ω | Real.exp √(n : ℝ) ≤ ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖} := by
      ext ω
      dsimp only [Set.mem_ofPred_eq, S, Y]
      rw [Finset.prod_coe_sort (Finset.Ico 1 n) (fun j ↦ ‖z - X j ω‖)]
    dsimp only [c, f]
    rw [hprod_eq]
    exact measureReal_exp_le_prod_Ico_norm_sub_ge hind hident (hnoatom z hz) hv₀
      (hmom3 z hz).1 (hmom3 z hz).2 (hvar z hz) hn hx_max_nn hbound
  have hint_mono : ∫ _ in B, c ∂(P.map (X 0)) ≤ ∫ z in B, f z ∂(P.map (X 0)) :=
    setIntegral_mono_on hc_int hf_int hB hle_on
  have hB_map : (P.map (X 0)).real B = P.real {ω | X 0 ω ∈ B} := by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable (hX_aem 0) hB]; rfl
  rw [setIntegral_const, smul_eq_mul, hB_map, mul_comm] at hint_mono
  exact (le_div_iff₀ hB_pos).mpr hint_mono

/-- Large-`n` explicit-constant conditional lower bound on
`P(|P_n'(X_0)| ≥ exp √n ∣ X_0 ∈ B)`. -/
theorem cond_real_exp_sqrt_le_norm_derivative_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set ℂ} (hB : MeasurableSet B) (hB_pos : 0 < P.real {ω | X 0 ω ∈ B})
    {v₀ C₃ M : ℝ} (hv₀ : 0 < v₀) (hM : 0 ≤ M)
    (hnoatom : ∀ z ∈ B, P.real {ω | X 0 ω = z} = 0)
    (hmom3 : ∀ z ∈ B, Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P ∧
      ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃)
    (hvar : ∀ z ∈ B, v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P)
    {n : ℕ} (hn : 2 ≤ n)
    (hmean : ∀ z ∈ B, -M / √(n : ℝ) ≤ ∫ ω, Real.log ‖z - X 0 ω‖ ∂P)
    (hN : 48 * C₃ ≤ cdf (gaussianReal 0 1) (-(√2 * (M + 1) / √v₀)) *
      (v₀ * √v₀ * √((n : ℝ) - 1))) :
    (1 / 2 : ℝ) * cdf (gaussianReal 0 1) (-(√2 * (M + 1) / √v₀)) ≤
      (P[|{ω | X 0 ω ∈ B}]).real
        {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖} := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hden_pos : 0 < v₀ * √v₀ * √((n : ℝ) - 1) :=
    mul_pos (mul_pos hv₀ (Real.sqrt_pos.mpr hv₀)) (Real.sqrt_pos.mpr hn1_pos)
  have herr : 24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) ≤
      (1 / 2 : ℝ) * cdf (gaussianReal 0 1) (-(√2 * (M + 1) / √v₀)) := by
    rw [div_le_iff₀ hden_pos]; linarith
  have hsub := cond_real_exp_sqrt_le_norm_derivative_ge_sub hind hident hB hB_pos hv₀ hM hnoatom
    hmom3 hvar hn hmean
  linarith

/-- Existential source form of Lemma 2.6: under uniform `L^p`
logarithmic moment bounds (`1 ≤ p ≤ 3`), non-atomicity, a uniform positive variance lower bound
`v₀ > 0`, and signed mean lower bounds `-M / √n ≤ E[log ‖z - X 0‖]` on `B n ⊆ ball 0 1`, there
exist `c > 0` and `N : ℕ` such that `c ≤ P(|P_n'(X_0)| ≥ exp √n ∣ X_0 ∈ B n)` for all `n ≥ N`. -/
theorem exists_cond_real_exp_sqrt_le_norm_derivative_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (B : ℕ → Set ℂ) (hB_meas : ∀ n : ℕ, MeasurableSet (B n))
    (hB_sub : ∀ n : ℕ, B n ⊆ Metric.ball (0 : ℂ) 1)
    (hB_pos : ∀ n : ℕ, 1 ≤ n → 0 < P.real {ω | X 0 ω ∈ B n})
    (hnoatom : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.real {ω | X 0 ω = z} = 0)
    (hmom : ∀ p ∈ Set.Icc (1 : ℝ) 3, ∃ C > 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ p) P ∧
        ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P ≤ C)
    {v₀ M : ℝ} (hv₀ : 0 < v₀) (hM : 0 ≤ M)
    (hvar : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P)
    (hmean : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ B n, -M / √(n : ℝ) ≤ ∫ ω, Real.log ‖z - X 0 ω‖ ∂P) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
      c ≤ (P[|{ω | X 0 ω ∈ B n}]).real
        {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖} := by
  obtain ⟨C₃, _, hC₃⟩ := hmom 3 ⟨by norm_num, le_rfl⟩
  let Φ : ℝ := cdf (gaussianReal 0 1) (-(√2 * (M + 1) / √v₀))
  have hΦ_pos : 0 < Φ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hden_pos : 0 < Φ * (v₀ * √v₀) := mul_pos hΦ_pos (mul_pos hv₀ (Real.sqrt_pos.mpr hv₀))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((48 * C₃ / (Φ * (v₀ * √v₀))) ^ 2 + 1)
  refine ⟨(1 / 2 : ℝ) * Φ, by positivity, max N₀ 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hn1 : 1 ≤ n := by omega
  have hN_n : (48 * C₃ / (Φ * (v₀ * √v₀))) ^ 2 + 1 ≤ (n : ℝ) :=
    hN₀.trans (by exact_mod_cast le_of_max_le_left hn)
  have hsqrt_le : 48 * C₃ / (Φ * (v₀ * √v₀)) ≤ √((n : ℝ) - 1) := by
    have hnn : 0 ≤ 48 * C₃ / (Φ * (v₀ * √v₀)) := by
      refine div_nonneg (mul_nonneg (by norm_num) ?_) hden_pos.le
      exact (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans
        (hC₃ 0 (Metric.mem_ball_self zero_lt_one)).2
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by linarith)
  have hN_cond : 48 * C₃ ≤ Φ * (v₀ * √v₀ * √((n : ℝ) - 1)) := by
    have h1 := (div_le_iff₀ hden_pos).mp hsqrt_le
    linarith
  exact cond_real_exp_sqrt_le_norm_derivative_ge hind hident (hB_meas n) (hB_pos n hn1)
    hv₀ hM (fun z hz ↦ hnoatom z (hB_sub n hz)) (fun z hz ↦ hC₃ z (hB_sub n hz))
    (fun z hz ↦ hvar z (hB_sub n hz)) hn2 (hmean n hn1) hN_cond

/-! ### 3. Erratum counterexample (`|\log|` typo) and positive non-vacuity witness -/

private lemma infinitePi_eval_iIndepFun (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    iIndepFun (fun j (ω : ℕ → ℂ) ↦ ω j) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  iIndepFun_infinitePi (X := fun _ (x : ℂ) ↦ x) (fun _ ↦ measurable_id)

private lemma infinitePi_eval_identDistrib (μ : Measure ℂ) [IsProbabilityMeasure μ] (j : ℕ) :
    IdentDistrib (fun ω : ℕ → ℂ ↦ ω j) (fun ω : ℕ → ℂ ↦ ω 0)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩

private lemma integrable_eval_zero_infinitePi {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {f : ℂ → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω : ℕ → ℂ ↦ f (ω 0)) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  (integrable_map_measure (by rw [Measure.infinitePi_map_eval]; exact hf.aestronglyMeasurable)
    (measurable_pi_apply 0).aemeasurable).mp (by rwa [Measure.infinitePi_map_eval])

private lemma integral_eval_zero_infinitePi {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {f : ℂ → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ ω : ℕ → ℂ, f (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = ∫ x : ℂ, f x ∂μ := by
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω : ℕ → ℂ ↦ ω 0) = μ :=
    Measure.infinitePi_map_eval _ 0
  calc ∫ ω : ℕ → ℂ, f (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)
      = ∫ x : ℂ, f x ∂((Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω : ℕ → ℂ ↦ ω 0)) :=
        (integral_map (measurable_pi_apply 0).aemeasurable (by rwa [hmap])).symm
    _ = ∫ x : ℂ, f x ∂μ := by rw [hmap]

private lemma uniformCircleMeasure_half_eq_map :
    uniformCircleMeasure (1 / 2) =
      (uniformCircleMeasure 1).map (fun x : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * x) := by
  rw [uniformCircleMeasure_def, uniformCircleMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext u; simp only [Function.comp_apply, Complex.ofReal_one, one_mul]

private lemma integrable_continuous_uniformCircleMeasure_half {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : Continuous f) : Integrable f (uniformCircleMeasure (1 / 2)) := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_mem_closedBall_uniformCircleMeasure (r := 1 / 2) (by norm_num)] with x hx
  exact hM x hx

private lemma integral_norm_sub_sq_uniformCircleMeasure_half (z : ℂ) :
    ∫ x : ℂ, ‖z - x‖ ^ 2 ∂uniformCircleMeasure (1 / 2) = ‖z‖ ^ 2 + 1 / 4 := by
  let μ : Measure ℂ := uniformCircleMeasure (1 / 2)
  have hfun : (fun x : ℂ ↦ ‖z - x‖ ^ 2) =
      fun x : ℂ ↦ ‖z‖ ^ 2 - 2 * (z * conj x).re + ‖x‖ ^ 2 := by
    ext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    ring
  have hint1 : Integrable (fun _ : ℂ ↦ ‖z‖ ^ 2) μ := integrable_const _
  have hint2 : Integrable (fun x : ℂ ↦ 2 * (z * conj x).re) μ :=
    integrable_continuous_uniformCircleMeasure_half (by fun_prop)
  have hint3 : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) μ :=
    integrable_continuous_uniformCircleMeasure_half (by fun_prop)
  have hint12 : Integrable (fun x : ℂ ↦ ‖z‖ ^ 2 - 2 * (z * conj x).re) μ := hint1.sub hint2
  have hmean_zero : ∫ x : ℂ, 2 * (z * conj x).re ∂μ = 0 := by
    let u : Circle := Circle.exp Real.pi
    have hu : (u : ℂ) = -1 := by
      simp [u, Circle.coe_exp, Complex.exp_pi_mul_I]
    have hrot : μ.map (fun x : ℂ ↦ (u : ℂ) * x) = μ :=
      map_rotation_uniformCircleMeasure (1 / 2) u
    have hmap : ∫ x : ℂ, 2 * (z * conj ((u : ℂ) * x)).re ∂μ =
        ∫ x : ℂ, 2 * (z * conj x).re ∂μ := by
      have hm := integral_map (μ := μ) (φ := fun x : ℂ ↦ (u : ℂ) * x)
        (measurable_const_mul _).aemeasurable (f := fun x : ℂ ↦ 2 * (z * conj x).re)
        (by fun_prop)
      rw [hrot] at hm
      exact hm.symm
    have hneg : ∫ x : ℂ, 2 * (z * conj ((u : ℂ) * x)).re ∂μ =
        -(∫ x : ℂ, 2 * (z * conj x).re ∂μ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [hu]; simp only [neg_mul, one_mul, map_neg, mul_neg, Complex.neg_re]
    linarith
  have hsq_val : ∫ x : ℂ, ‖x‖ ^ 2 ∂μ = 1 / 4 := by
    have hae : (fun x : ℂ ↦ ‖x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 / 4 : ℝ) := by
      filter_upwards [ae_mem_sphere_uniformCircleMeasure (r := 1 / 2) (by norm_num)] with x hx
      rw [Metric.mem_sphere, dist_zero_right] at hx
      rw [hx]; norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hfun, integral_add hint12 hint3, integral_sub hint1 hint2, integral_const,
    probReal_univ, smul_eq_mul, one_mul, hmean_zero, sub_zero, hsq_val]

private lemma integral_norm_derivative_sq_uniformCircleMeasure_half {n : ℕ} (hn : 1 ≤ n) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ uniformCircleMeasure (1 / 2))
    let X : ℕ → (ℕ → ℂ) → ℂ := fun j ω ↦ ω j
    ∫ ω, ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ^ 2 ∂P = (1 / 2 : ℝ) ^ (n - 1) := by
  intro P X
  let μ : Measure ℂ := uniformCircleMeasure (1 / 2)
  have hind : iIndepFun X P := infinitePi_eval_iIndepFun μ
  have hX_meas : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (measurable_pi_apply j).aemeasurable
  let Y : (ℕ → ℂ) → (Finset.Ico 1 n → ℂ) := fun ω j ↦ X j.1 ω
  have hY_meas : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX_meas j.1
  have hmap_Y : P.map Y = Measure.pi (fun _ : Finset.Ico 1 n ↦ μ) := by
    have hind_sub : iIndepFun (fun j : Finset.Ico 1 n ↦ X j.1) P :=
      hind.precomp Subtype.val_injective
    have hpi := hind_sub.map_fun_eq_pi_map (fun j : Finset.Ico 1 n ↦ hX_meas j.1)
    change P.map Y = Measure.pi (fun _ : Finset.Ico 1 n ↦ μ)
    have hY_eq : Y = fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω := rfl
    rw [hY_eq, hpi]
    congr 1; funext j; exact Measure.infinitePi_map_eval _ j.1
  let f : ℂ → (Finset.Ico 1 n → ℂ) → ℝ := fun z y ↦ ∏ j : Finset.Ico 1 n, ‖z - y j‖ ^ 2
  have hf_meas : Measurable (Function.uncurry f) :=
    (by unfold f; fun_prop : Continuous (Function.uncurry f)).measurable
  have hsupp_mu : ∀ᵐ x ∂μ, ‖x‖ ≤ (1 : ℝ) :=
    (ae_mem_closedBall_uniformCircleMeasure (r := 1 / 2) (by norm_num)).mono fun x hx ↦ by
      simpa using hx
  have hsupp_Y : ∀ᵐ y ∂(P.map Y), ∀ j : Finset.Ico 1 n, ‖y j‖ ≤ (1 : ℝ) := by
    rw [hmap_Y]
    exact Filter.eventually_all.mpr fun j ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Finset.Ico 1 n ↦ μ) j).ae hsupp_mu
  have hint_prod : Integrable (fun p : ℂ × (Finset.Ico 1 n → ℂ) ↦ f p.1 p.2)
      (μ.prod (P.map Y)) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable ((4 : ℝ) ^ (n - 1)) ?_
    have h1 : ∀ᵐ p : ℂ × (Finset.Ico 1 n → ℂ) ∂(μ.prod (P.map Y)), ‖p.1‖ ≤ 1 :=
      Measure.quasiMeasurePreserving_fst.ae hsupp_mu
    have h2 : ∀ᵐ p : ℂ × (Finset.Ico 1 n → ℂ) ∂(μ.prod (P.map Y)),
        ∀ j : Finset.Ico 1 n, ‖p.2 j‖ ≤ 1 :=
      Measure.quasiMeasurePreserving_snd.ae hsupp_Y
    filter_upwards [h1, h2] with p hp1 hp2
    have hprod_le : ∏ j : Finset.Ico 1 n, ‖p.1 - p.2 j‖ ^ 2 ≤
        ∏ _j : Finset.Ico 1 n, (4 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ ?_
      have htri : ‖p.1 - p.2 j‖ ≤ 2 := (norm_sub_le p.1 (p.2 j)).trans (by linarith [hp2 j])
      have hsq : ‖p.1 - p.2 j‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)]
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico]
  have hrew : (fun ω ↦ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ^ 2) =
      fun ω ↦ f (X 0 ω) (Y ω) := by
    ext ω
    rw [randomRootPoly_def, derivative_monicFromRoots_eval_zero hn (fun i ↦ X i ω), norm_prod,
      ← Finset.prod_pow]
    dsimp only [f, Y]
    exact (Finset.prod_coe_sort (Finset.Ico 1 n) (fun j ↦ ‖X 0 ω - X j ω‖ ^ 2)).symm
  have hint_prod' : Integrable (fun p : ℂ × (Finset.Ico 1 n → ℂ) ↦ f p.1 p.2)
      (((P.map (X 0)).restrict Set.univ).prod (P.map fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω)) := by
    rw [Measure.restrict_univ, Measure.infinitePi_map_eval]
    exact hint_prod
  have hcond_eq := integral_mem_comp_eq_setIntegral hind hn (fun j _ ↦ hX_meas j)
    MeasurableSet.univ hf_meas hint_prod'
  have hset_univ : {ω : ℕ → ℂ | X 0 ω ∈ (Set.univ : Set ℂ)} = Set.univ := by ext; simp
  rw [hrew, ← setIntegral_univ (μ := P), ← hset_univ, hcond_eq, Measure.infinitePi_map_eval,
    setIntegral_univ]
  have hinner : ∀ z : ℂ, ∫ ω, f z (Y ω) ∂P = (‖z‖ ^ 2 + 1 / 4) ^ (n - 1) := fun z ↦ by
    have hmap_int : ∫ ω, f z (Y ω) ∂P =
        ∫ y : Finset.Ico 1 n → ℂ, ∏ j : Finset.Ico 1 n, ‖z - y j‖ ^ 2 ∂(P.map Y) := by
      symm
      exact integral_map hY_meas
        (by dsimp only [f]; fun_prop : Continuous fun y ↦ f z y).aestronglyMeasurable
    rw [hmap_int, hmap_Y, integral_fintype_prod_eq_pow (fun x : ℂ ↦ ‖z - x‖ ^ 2),
      integral_norm_sub_sq_uniformCircleMeasure_half, Fintype.card_coe, Nat.card_Ico]
  rw [show (fun z ↦ ∫ ω, f z (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P) =
      fun z ↦ (‖z‖ ^ 2 + 1 / 4) ^ (n - 1) from funext hinner]
  have hae_sph : (fun z : ℂ ↦ (‖z‖ ^ 2 + 1 / 4) ^ (n - 1)) =ᵐ[μ]
      fun _ ↦ (1 / 2 : ℝ) ^ (n - 1) := by
    filter_upwards [ae_mem_sphere_uniformCircleMeasure (r := 1 / 2) (by norm_num)] with z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [hz]; norm_num
  rw [integral_congr_ae hae_sph, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Erratum counterexample for the `|\log|` typo in Lemma 2.6 (`main.tex`, line 387)**:
for i.i.d. uniform random roots on `(1 / 2) S^1` and `B = {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 2}`,
every `L^p` moment (`1 ≤ p ≤ 3`), non-atomicity on `ball 0 1`, uniform positive variance lower
bound on `B`, and the literal `|\log|` condition `-(0 : ℝ) / √n ≤ E[|\log|z - X_0||]` hold, yet
`P(|P_n'(X_0)| ≥ exp √n ∣ X_0 ∈ B) → 0` as `n → ∞`. -/
theorem exists_derivative_L_bound_abs_log_erratum_counterexample :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℂ)) (X : ℕ → (ℕ → ℂ) → ℂ) (B : Set ℂ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        (∀ᵐ ω ∂P, X 0 ω ∈ Metric.closedBall (0 : ℂ) 1) ∧
        MeasurableSet B ∧ B ⊆ Metric.ball (0 : ℂ) 1 ∧
        0 < P.real {ω | X 0 ω ∈ B} ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, P.real {ω | X 0 ω = z} = 0) ∧
        (∀ p ∈ Set.Icc (1 : ℝ) 3, ∃ C > 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ p) P ∧
            ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P ≤ C) ∧
        (∃ v₀ > 0, ∀ z ∈ B,
          v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ z ∈ B,
          -(0 : ℝ) / √(n : ℝ) ≤ ∫ ω, |Real.log ‖z - X 0 ω‖| ∂P) ∧
        ∀ c > 0, ∃ N : ℕ, ∀ n ≥ N,
          (P[|{ω | X 0 ω ∈ B}]).real
            {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖} < c := by
  let μ : Measure ℂ := uniformCircleMeasure (1 / 2)
  let P : Measure (ℕ → ℂ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X : ℕ → (ℕ → ℂ) → ℂ := fun j ω ↦ ω j
  let B : Set ℂ := {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 2}
  have hmap0 : P.map (X 0) = μ := Measure.infinitePi_map_eval _ 0
  have hae_sph : ∀ᵐ ω ∂P, X 0 ω ∈ Metric.sphere (0 : ℂ) (1 / 2) := by
    rw [ae_iff]
    have hpre : {ω : ℕ → ℂ | X 0 ω ∉ Metric.sphere (0 : ℂ) (1 / 2)} =
        X 0 ⁻¹' (Metric.sphere (0 : ℂ) (1 / 2))ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0)
      Metric.isClosed_sphere.measurableSet.compl, hmap0]
    exact ae_iff.mp (ae_mem_sphere_uniformCircleMeasure (r := 1 / 2) (by norm_num))
  have hae_cb : ∀ᵐ ω ∂P, X 0 ω ∈ Metric.closedBall (0 : ℂ) 1 :=
    hae_sph.mono fun _ hx ↦ Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num)) hx
  have hB_meas : MeasurableSet B :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hB_sub : B ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2]
  have hae_B : ∀ᵐ ω ∂P, X 0 ω ∈ B := hae_sph.mono fun _ hx ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hx
    exact ⟨by linarith, by linarith⟩
  have hB_one : P.real {ω | X 0 ω ∈ B} = 1 := measureReal_eq_one_of_ae hae_B
  have hnoatom1 : ∀ w : ℂ, (uniformCircleMeasure 1).real {w} = 0 := fun w ↦ by
    have hle : ∀ t : ℝ, 0 < t → (uniformCircleMeasure 1).real {w} ≤ t := fun t ht ↦
      (measureReal_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self ht))).trans
        (uniformCircleMeasure_one_real_ball_le w ht.le)
    refine le_antisymm ?_ measureReal_nonneg
    by_contra! hpos
    linarith [hle _ (half_pos hpos)]
  have hnoatom : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.real {ω | X 0 ω = z} = 0 := fun z _ ↦ by
    have hpre : {ω : ℕ → ℂ | X 0 ω = z} = X 0 ⁻¹' {z} := rfl
    rw [hpre, Measure.real,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton z), hmap0]
    dsimp only [μ]
    rw [uniformCircleMeasure_half_eq_map,
      Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
    have hpre2 : (fun x : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * x) ⁻¹' {z} = {2 * z} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx; calc x = 2 * (((1 / 2 : ℝ) : ℂ) * x) := by push_cast; ring
          _ = 2 * z := by rw [hx]
      · intro hx; rw [hx]; push_cast; ring
    rw [hpre2, ← Measure.real]
    exact hnoatom1 (2 * z)
  have hmom : ∀ p ∈ Set.Icc (1 : ℝ) 3, ∃ C > 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ p) P ∧
        ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P ≤ C := fun p hp ↦ by
    have hp_pos : 0 < p := by linarith [hp.1]
    obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
      exists_integral_abs_log_norm_sub_rpow_le_radius_uniformCircleMeasure (R := 2) hp_pos
    let C : ℝ := 8 * (|Real.log 2| ^ p + C₂)
    refine ⟨C, by positivity, fun z hz ↦ ?_⟩
    have h2z_cb : 2 * z ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_ofNat]
      rw [Metric.mem_ball, dist_zero_right] at hz
      linarith
    have hpt : ∀ x : ℂ, |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ^ p ≤
        8 * (|Real.log 2| ^ p + |Real.log ‖2 * z - x‖| ^ p) := fun x ↦ by
      have hsub : z - ((1 / 2 : ℝ) : ℂ) * x = ((1 / 2 : ℝ) : ℂ) * (2 * z - x) := by
        push_cast; ring
      have hnorm : ‖z - ((1 / 2 : ℝ) : ℂ) * x‖ = (1 / 2 : ℝ) * ‖2 * z - x‖ := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have hlog_le : |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ≤
          |Real.log 2| + |Real.log ‖2 * z - x‖| := by
        by_cases h0 : 2 * z - x = 0
        · rw [hnorm, h0, norm_zero, mul_zero, Real.log_zero, abs_zero]
          exact add_nonneg (abs_nonneg _) le_rfl
        · have hpos : 0 < ‖2 * z - x‖ := norm_pos_iff.mpr h0
          rw [hnorm, Real.log_mul (by norm_num) hpos.ne',
            show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
          calc |-Real.log 2 + Real.log ‖2 * z - x‖|
              ≤ |-Real.log 2| + |Real.log ‖2 * z - x‖| := abs_add_le _ _
            _ = |Real.log 2| + |Real.log ‖2 * z - x‖| := by rw [abs_neg]
      let m := max |Real.log 2| |Real.log ‖2 * z - x‖|
      have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
      have hsum_le : |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ≤ 2 * m :=
        hlog_le.trans (by
          have h1 : |Real.log 2| ≤ m := le_max_left _ _
          have h2 : |Real.log ‖2 * z - x‖| ≤ m := le_max_right _ _
          linarith)
      have hpow_le : |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ^ p ≤ (2 * m) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hsum_le hp_pos.le
      have h2p : (2 : ℝ) ^ p ≤ 8 := by
        calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.2
          _ = 8 := by norm_num
      have hmp : m ^ p ≤ |Real.log 2| ^ p + |Real.log ‖2 * z - x‖| ^ p := by
        rcases le_total |Real.log 2| |Real.log ‖2 * z - x‖| with h12 | h12
        · have hm_eq : m = |Real.log ‖2 * z - x‖| := max_eq_right h12
          rw [hm_eq]; linarith [Real.rpow_nonneg (abs_nonneg (Real.log 2)) p]
        · have hm_eq : m = |Real.log 2| := max_eq_left h12
          rw [hm_eq]; linarith [Real.rpow_nonneg (abs_nonneg (Real.log ‖2 * z - x‖)) p]
      calc |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ^ p ≤ (2 * m) ^ p := hpow_le
        _ = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow (by norm_num) hm_nn
        _ ≤ 8 * m ^ p := mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hm_nn p)
        _ ≤ 8 * (|Real.log 2| ^ p + |Real.log ‖2 * z - x‖| ^ p) :=
            mul_le_mul_of_nonneg_left hmp (by norm_num)
    have hint1 : Integrable (fun x : ℂ ↦ |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ^ p)
        (uniformCircleMeasure 1) := by
      have hint_2z := integrable_abs_log_norm_sub_rpow_uniformCircleMeasure hp_pos (2 * z)
      have hm : Measurable (fun x : ℂ ↦ |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ^ p) :=
        ((continuous_abs.measurable.comp (Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).measurable)).pow_const p)
      refine ((integrable_const (|Real.log 2| ^ p) |>.add hint_2z).const_mul 8).mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpt x
    have hint_mu : Integrable (fun y : ℂ ↦ |Real.log ‖z - y‖| ^ p) μ := by
      dsimp only [μ]; rw [uniformCircleMeasure_half_eq_map]
      have haesm : AEStronglyMeasurable (fun y : ℂ ↦ |Real.log ‖z - y‖| ^ p)
          ((uniformCircleMeasure 1).map fun x : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * x) :=
        ((continuous_abs.measurable.comp (Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable)).pow_const p).aestronglyMeasurable
      exact (integrable_map_measure haesm (by fun_prop)).mpr hint1
    have hint_P : Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ p) P :=
      integrable_eval_zero_infinitePi hint_mu
    have hle_P : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P ≤ C := by
      have hm1 : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P =
          ∫ y : ℂ, |Real.log ‖z - y‖| ^ p ∂μ :=
        integral_eval_zero_infinitePi hint_mu.aestronglyMeasurable
      have hm2 : ∫ y : ℂ, |Real.log ‖z - y‖| ^ p ∂μ =
          ∫ x : ℂ, |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ^ p ∂(uniformCircleMeasure 1) := by
        dsimp only [μ]; rw [uniformCircleMeasure_half_eq_map]
        refine integral_map (by fun_prop) ?_
        exact ((continuous_abs.measurable.comp (Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable)).pow_const p).aestronglyMeasurable
      have hm3 : ∫ x : ℂ, |Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖| ^ p ∂(uniformCircleMeasure 1) ≤
          8 * (|Real.log 2| ^ p +
            ∫ x : ℂ, |Real.log ‖2 * z - x‖| ^ p ∂(uniformCircleMeasure 1)) := by
        have hint_dom : Integrable (fun x : ℂ ↦
            8 * (|Real.log 2| ^ p + |Real.log ‖2 * z - x‖| ^ p)) (uniformCircleMeasure 1) :=
          ((integrable_const _).add
            (integrable_abs_log_norm_sub_rpow_uniformCircleMeasure hp_pos (2 * z))).const_mul 8
        have hmono := integral_mono hint1 hint_dom hpt
        rw [integral_const_mul, integral_add (integrable_const _)
            (integrable_abs_log_norm_sub_rpow_uniformCircleMeasure hp_pos (2 * z)),
          integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
        exact hmono
      rw [hm1, hm2]
      refine hm3.trans ?_
      dsimp only [C]
      gcongr
      exact hC₂ (2 * z) h2z_cb
    exact ⟨hint_P, hle_P⟩
  have hvar : ∃ v₀ > 0, ∀ z ∈ B,
      v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P := by
    refine ⟨(1 / 8 : ℝ) * Real.log (5 / 4) ^ 2, by positivity, fun z hz ↦ ?_⟩
    have h2z_0 : 1 / 2 ≤ ‖2 * z‖ := by
      rw [norm_mul, Complex.norm_ofNat]; linarith [hz.1]
    have h2z_1 : ‖2 * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_ofNat]; linarith [hz.2]
    have hlow := uniformCircleMeasure_one_variance_log_lower_bound h2z_0 h2z_1
    have hf_ae : (fun x : ℂ ↦ Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖) =ᵐ[uniformCircleMeasure 1]
        fun x : ℂ ↦ -Real.log 2 + Real.log ‖2 * z - x‖ := by
      have hae_ne : ∀ᵐ x ∂uniformCircleMeasure 1, x ≠ 2 * z := by
        rw [ae_iff, show {x : ℂ | ¬x ≠ 2 * z} = {2 * z} by ext; simp]
        exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (hnoatom1 (2 * z))
      filter_upwards [hae_ne] with x hx
      have h0 : 2 * z - x ≠ 0 := sub_ne_zero.mpr hx.symm
      have hsub : z - ((1 / 2 : ℝ) : ℂ) * x = ((1 / 2 : ℝ) : ℂ) * (2 * z - x) := by
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Real.log_mul (by norm_num) (norm_pos_iff.mpr h0).ne', one_div, Real.log_inv]
    have hint_g : Integrable (fun x : ℂ ↦ Real.log ‖2 * z - x‖) (uniformCircleMeasure 1) :=
      integrable_log_norm_sub_uniformCircleMeasure (2 * z) 1
    have hint_f : Integrable (fun x : ℂ ↦ Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖)
        (uniformCircleMeasure 1) :=
      ((integrable_const (-Real.log 2)).add hint_g).congr hf_ae.symm
    have hmean_eq : ∫ x : ℂ, Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖ ∂(uniformCircleMeasure 1) =
        -Real.log 2 + ∫ x : ℂ, Real.log ‖2 * z - x‖ ∂(uniformCircleMeasure 1) := by
      rw [integral_congr_ae hf_ae, integral_add (integrable_const _) hint_g, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hP_mean : ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P =
        ∫ x : ℂ, Real.log ‖z - ((1 / 2 : ℝ) : ℂ) * x‖ ∂(uniformCircleMeasure 1) := by
      have hlog_aem : AEStronglyMeasurable (fun y : ℂ ↦ Real.log ‖z - y‖) μ :=
        (Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
      rw [integral_eval_zero_infinitePi hlog_aem]
      dsimp only [μ]; rw [uniformCircleMeasure_half_eq_map]
      exact integral_map (by fun_prop) (Real.measurable_log.comp (continuous_norm.comp
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    have hP_var : ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P =
        ∫ x : ℂ, (Real.log ‖2 * z - x‖ -
          ∫ y : ℂ, Real.log ‖2 * z - y‖ ∂uniformCircleMeasure 1) ^ 2 ∂uniformCircleMeasure 1 := by
      have haesm_base : Measurable
          (fun y : ℂ ↦ (Real.log ‖z - y‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2) :=
        ((Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable).sub_const _).pow_const 2
      rw [integral_eval_zero_infinitePi haesm_base.aestronglyMeasurable]
      dsimp only [μ]; rw [uniformCircleMeasure_half_eq_map,
        integral_map (by fun_prop) haesm_base.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with x hx
      rw [hP_mean, hmean_eq, hx]
      ring_nf
    linarith
  have hmean_abs : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ B,
      -(0 : ℝ) / √(n : ℝ) ≤ ∫ ω, |Real.log ‖z - X 0 ω‖| ∂P := fun n _ z _ ↦ by
    rw [neg_zero, zero_div]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨inferInstance, P, X, B, inferInstance, infinitePi_eval_iIndepFun μ,
    infinitePi_eval_identDistrib μ, hae_cb, hB_meas, hB_sub, by rw [hB_one]; exact zero_lt_one,
    hnoatom, hmom, hvar, hmean_abs, fun c hc ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_sub_atTop_nat 1)
  obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hc)))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hhalf_lt : (1 / 2 : ℝ) ^ (n - 1) < c := hN₀ n (le_of_max_le_left hn)
  have hcond_le : (P[|{ω | X 0 ω ∈ B}]).real
      {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖} ≤
      (1 / 2 : ℝ) ^ (n - 1) := by
    rw [cond_real_apply_of_nullMeasurable (s := {ω | X 0 ω ∈ B})
      ((measurable_pi_apply 0).nullMeasurable hB_meas), hB_one, div_one]
    have hmono : P.real ({ω | X 0 ω ∈ B} ∩
        {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖}) ≤
        P.real {ω | 1 ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ^ 2} := by
      refine measureReal_mono fun ω hω ↦ ?_
      dsimp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
      have h1 : (1 : ℝ) ≤ Real.exp √(n : ℝ) := Real.one_le_exp (Real.sqrt_nonneg _)
      have h2 : (1 : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ := h1.trans hω.2
      nlinarith
    have hint_sq : Integrable (fun ω ↦ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ^ 2) P := by
      have hae_le : ∀ᵐ ω ∂P, ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ^ 2 ≤ (1 : ℝ) := by
        have hae_all : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, ‖X j ω‖ ≤ (1 / 2 : ℝ) := by
          refine (Filter.eventually_all_finset (Finset.range n)).mpr fun j _ ↦ ?_
          have hmapj : P.map (X j) = μ := Measure.infinitePi_map_eval _ j
          rw [ae_iff]
          have hpre : {ω : ℕ → ℂ | ¬‖X j ω‖ ≤ 1 / 2} =
              X j ⁻¹' (Metric.closedBall (0 : ℂ) (1 / 2))ᶜ := by
            ext ω; simp [Metric.mem_closedBall, dist_zero_right]
          rw [hpre, ← Measure.map_apply (measurable_pi_apply j)
            Metric.isClosed_closedBall.measurableSet.compl, hmapj]
          exact ae_iff.mp ((ae_mem_sphere_uniformCircleMeasure (r := 1 / 2) (by norm_num)).mono
            fun x hx ↦ by
              rw [Metric.mem_sphere, dist_zero_right] at hx
              rw [Metric.mem_closedBall, dist_zero_right]
              linarith)
        filter_upwards [hae_all] with ω hω
        rw [randomRootPoly_def, derivative_monicFromRoots_eval_zero hn1 (fun i ↦ X i ω), norm_prod,
          ← Finset.prod_pow]
        refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun j hj ↦ ?_
        have h0 : ‖X 0 ω‖ ≤ 1 / 2 := hω 0 (Finset.mem_range.mpr hn1)
        have hj' : ‖X j ω‖ ≤ 1 / 2 := hω j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        have htri : ‖X 0 ω - X j ω‖ ≤ 1 := (norm_sub_le (X 0 ω) (X j ω)).trans (by linarith)
        nlinarith [norm_nonneg (X 0 ω - X j ω)]
      have hm : Measurable (fun ω : ℕ → ℂ ↦
          ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ^ 2) := by
        have heq : (fun ω : ℕ → ℂ ↦ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ^ 2) =
            fun ω ↦ ∏ j ∈ Finset.Ico 1 n, ‖ω 0 - ω j‖ ^ 2 := by
          ext ω
          rw [randomRootPoly_def, derivative_monicFromRoots_eval_zero hn1 (fun i ↦ X i ω),
            norm_prod, ← Finset.prod_pow]
        rw [heq]
        fun_prop
      exact Integrable.of_bound hm.aestronglyMeasurable 1
        (hae_le.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) hint_sq (1 : ℝ)
    rw [one_mul, integral_norm_derivative_sq_uniformCircleMeasure_half hn1] at hmarkov
    exact hmono.trans hmarkov
  linarith

/-- Positive `[Nontrivial]` non-vacuity witness for Lemma 2.6:
i.i.d. `circularLaw` roots with `B n = {z : ℂ | 1 - 1 / √n < ‖z‖ ∧ ‖z‖ < 1}` satisfy every
hypothesis and the uniform conditional lower bound of
`exists_cond_real_exp_sqrt_le_norm_derivative_ge` on `ℂ`. -/
theorem exists_derivative_L_bound_witness :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℂ)) (X : ℕ → (ℕ → ℂ) → ℂ) (B : ℕ → Set ℂ) (v₀ M : ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        (∀ᵐ ω ∂P, X 0 ω ∈ Metric.closedBall (0 : ℂ) 1) ∧
        (∀ n : ℕ, MeasurableSet (B n)) ∧ (∀ n : ℕ, B n ⊆ Metric.ball (0 : ℂ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → 0 < P.real {ω | X 0 ω ∈ B n}) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, P.real {ω | X 0 ω = z} = 0) ∧
        (∀ p ∈ Set.Icc (1 : ℝ) 3, ∃ C > 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ p) P ∧
            ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P ≤ C) ∧
        0 < v₀ ∧ 0 ≤ M ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ z ∈ B n, -M / √(n : ℝ) ≤ ∫ ω, Real.log ‖z - X 0 ω‖ ∂P) ∧
        ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
          c ≤ (P[|{ω | X 0 ω ∈ B n}]).real
            {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖} := by
  let P : Measure (ℕ → ℂ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.circularLaw)
  let X : ℕ → (ℕ → ℂ) → ℂ := fun j ω ↦ ω j
  let B : ℕ → Set ℂ := fun n ↦ {z : ℂ | 1 - 1 / √(n : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
  let v₀ : ℝ := (1 / 16 : ℝ) * Real.exp (-2)
  let M : ℝ := 1
  have hmap0 : P.map (X 0) = TauCeti.Probability.circularLaw := Measure.infinitePi_map_eval _ 0
  have hind : iIndepFun X P := infinitePi_eval_iIndepFun TauCeti.Probability.circularLaw
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P :=
    infinitePi_eval_identDistrib TauCeti.Probability.circularLaw
  have hae_ball : ∀ᵐ ω ∂P, X 0 ω ∈ Metric.ball (0 : ℂ) 1 := by
    rw [ae_iff]
    have hpre : {ω : ℕ → ℂ | X 0 ω ∉ Metric.ball (0 : ℂ) 1} =
        X 0 ⁻¹' (Metric.ball (0 : ℂ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) Metric.isOpen_ball.measurableSet.compl,
      hmap0]
    exact ae_iff.mp TauCeti.Probability.ae_mem_ball_circularLaw
  have hae_cb : ∀ᵐ ω ∂P, X 0 ω ∈ Metric.closedBall (0 : ℂ) 1 :=
    hae_ball.mono fun _ hx ↦ Metric.ball_subset_closedBall hx
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hB_sub : ∀ n : ℕ, B n ⊆ Metric.ball (0 : ℂ) 1 := fun n z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact hz.2
  have hB_pos : ∀ n : ℕ, 1 ≤ n → 0 < P.real {ω | X 0 ω ∈ B n} := fun n hn ↦ by
    have hpre : {ω : ℕ → ℂ | X 0 ω ∈ B n} = X 0 ⁻¹' B n := rfl
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_pi_apply 0) (hB_meas n), hmap0,
      ← Measure.real]
    let r : ℝ := 1 - 1 / √(n : ℝ)
    have hsqrt1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hr0 : 0 ≤ r := by
      dsimp only [r]; linarith [div_le_one_of_le₀ hsqrt1 (by positivity)]
    have hr1 : r < 1 := by
      dsimp only [r]
      have hpos : 0 < 1 / √(n : ℝ) := div_pos one_pos (by linarith)
      linarith
    have hdiff : B n = Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) r := by
      ext z
      simp only [B, Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right, not_le, r]
      exact and_comm
    have hcb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hr1
    have hball1 : TauCeti.Probability.circularLaw.real (Metric.ball (0 : ℂ) 1) = 1 :=
      measureReal_eq_one_of_ae TauCeti.Probability.ae_mem_ball_circularLaw
    have hcb_le : TauCeti.Probability.circularLaw.real (Metric.closedBall (0 : ℂ) r) ≤ r ^ 2 :=
      circularLaw_real_closedBall_le (0 : ℂ) hr0
    rw [hdiff, measureReal_sdiff hcb_sub Metric.isClosed_closedBall.measurableSet, hball1]
    nlinarith
  have hnoatom : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.real {ω | X 0 ω = z} = 0 := fun z _ ↦ by
    have hpre : {ω : ℕ → ℂ | X 0 ω = z} = X 0 ⁻¹' {z} := rfl
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton z),
      hmap0, ← Measure.real]
    have hcb0 : {z} = Metric.closedBall z 0 := by ext; simp
    have hle := circularLaw_real_closedBall_le z le_rfl
    rw [← hcb0, zero_pow two_ne_zero] at hle
    exact le_antisymm hle measureReal_nonneg
  have hmom : ∀ p ∈ Set.Icc (1 : ℝ) 3, ∃ C > 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ p) P ∧
        ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P ≤ C := fun p hp ↦ by
    have hp_pos : 0 < p := by linarith [hp.1]
    obtain ⟨_, _, C, hC_pos, hC⟩ := exists_bounds_integral_abs_log_norm_sub_rpow_circularLaw hp_pos
    refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
    have hint_c := integrable_abs_log_norm_sub_rpow_circularLaw hp_pos z
    have hint_P : Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ p) P :=
      integrable_eval_zero_infinitePi hint_c
    have hle_P : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ p ∂P ≤ C := by
      rw [integral_eval_zero_infinitePi hint_c.aestronglyMeasurable]
      exact (hC z (Metric.ball_subset_closedBall hz)).2
    exact ⟨hint_P, hle_P⟩
  have hv₀_pos : 0 < v₀ := by positivity
  have hM_nn : 0 ≤ M := by norm_num
  have hvar : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P := fun z hz ↦ by
    have haesm_log : AEStronglyMeasurable (fun x : ℂ ↦ Real.log ‖z - x‖)
        TauCeti.Probability.circularLaw :=
      (Real.measurable_log.comp (continuous_norm.comp
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    have hmean_eq : ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P =
        ∫ x : ℂ, Real.log ‖z - x‖ ∂TauCeti.Probability.circularLaw :=
      integral_eval_zero_infinitePi haesm_log
    have haesm_sq : AEStronglyMeasurable
        (fun x : ℂ ↦ (Real.log ‖z - x‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2)
        TauCeti.Probability.circularLaw :=
      ((Real.measurable_log.comp (continuous_norm.comp
        (continuous_const.sub continuous_id)).measurable).sub_const _ |>.pow_const
          2).aestronglyMeasurable
    rw [integral_eval_zero_infinitePi haesm_sq, hmean_eq]
    exact circularLaw_variance_log_lower_bound (Metric.ball_subset_closedBall hz)
  have hmean : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ B n,
      -M / √(n : ℝ) ≤ ∫ ω, Real.log ‖z - X 0 ω‖ ∂P := fun n hn z hz ↦ by
    have haesm : AEStronglyMeasurable (fun x : ℂ ↦ Real.log ‖z - x‖)
        TauCeti.Probability.circularLaw :=
      (Real.measurable_log.comp (continuous_norm.comp
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    rw [integral_eval_zero_infinitePi haesm,
      integral_log_norm_sub_circularLaw_of_mem_closedBall
        (Metric.ball_subset_closedBall (hB_sub n hz))]
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have h1 : 1 - ‖z‖ ≤ 1 / √(n : ℝ) := by linarith [hz.1]
    have h2 : 0 ≤ 1 - ‖z‖ := by linarith [hz.2]
    have h3 : 1 + ‖z‖ ≤ 2 := by linarith [hz.2]
    have hprod : 1 - ‖z‖ ^ 2 ≤ 2 / √(n : ℝ) := by
      have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
      rw [hfac]
      calc (1 - ‖z‖) * (1 + ‖z‖) ≤ (1 / √(n : ℝ)) * 2 :=
            mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = 2 / √(n : ℝ) := by ring
    calc -M / √(n : ℝ) = -(2 / √(n : ℝ)) / 2 := by dsimp only [M]; ring
      _ ≤ -(1 - ‖z‖ ^ 2) / 2 := by linarith
  exact ⟨inferInstance, P, X, B, v₀, M, inferInstance, hind, hident, hae_cb, hB_meas, hB_sub,
    hB_pos, hnoatom, hmom, hv₀_pos, hM_nn, hvar, hmean,
    exists_cond_real_exp_sqrt_le_norm_derivative_ge hind hident B hB_meas hB_sub hB_pos hnoatom
      hmom hv₀_pos hM_nn hvar hmean⟩

/-! ### 4. Conditional higher-derivative moment bounds (Lemma 2.7) -/

/-- Deterministic bound on the divided Hasse derivative `hasseDeriv k Q / Q'` at `z 0` when all
other roots `z j` (`1 ≤ j < n`) are separated from `z 0` by `r < ‖z 0 - z j‖` (`r > 0`). -/
theorem norm_hasseDeriv_monicFromRoots_eval_zero_div_le_of_sep
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {z : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ j ∈ Finset.Ico 1 n, r < ‖z 0 - z j‖) :
    ‖(Polynomial.hasseDeriv k (monicFromRoots n z)).eval (z 0) /
        (monicFromRoots n z).derivative.eval (z 0)‖ ≤
      (Nat.choose (n - 1) (k - 1) : ℝ) * r⁻¹ ^ (k - 1) := by
  have hz_ne : ∀ j ∈ Finset.Ico 1 n, z 0 ≠ z j := fun j hj ↦
    sub_ne_zero.mp (norm_pos_iff.mp (hr.trans (hz j hj)))
  rw [hasseDeriv_monicFromRoots_eval_zero_div hn hk hz_ne]
  calc ‖∑ t ∈ (Finset.Ico 1 n).powersetCard (k - 1), ∏ j ∈ t, (z 0 - z j)⁻¹‖
      ≤ ∑ t ∈ (Finset.Ico 1 n).powersetCard (k - 1), ‖∏ j ∈ t, (z 0 - z j)⁻¹‖ :=
        norm_sum_le _ _
    _ = ∑ t ∈ (Finset.Ico 1 n).powersetCard (k - 1), ∏ j ∈ t, ‖z 0 - z j‖⁻¹ := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp_rw [norm_prod, norm_inv]
    _ ≤ ∑ _t ∈ (Finset.Ico 1 n).powersetCard (k - 1), r⁻¹ ^ (k - 1) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        obtain ⟨hts, hcard⟩ := Finset.mem_powersetCard.mp ht
        calc ∏ j ∈ t, ‖z 0 - z j‖⁻¹
            ≤ ∏ _j ∈ t, r⁻¹ := Finset.prod_le_prod₀
                (fun j _ ↦ inv_nonneg.mpr (norm_nonneg (z 0 - z j)))
                fun j hj ↦ inv_anti₀ hr (hz j (hts hj)).le
          _ = r⁻¹ ^ (k - 1) := by rw [Finset.prod_const, hcard]
    _ = (Nat.choose (n - 1) (k - 1) : ℝ) * r⁻¹ ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Nat.card_Ico, nsmul_eq_mul]

/-- Unconditional conditional moment bound for higher Hasse derivatives (Lemma 2.7): for i.i.d.
`X`, measurable `B`, and `∫ ‖z - X 0‖⁻¹ ≤ C`
on `B`, `‖(hasseDeriv k P_n)(X_0) / P_n'(X_0)‖` is integrable wrt `P[|{ω | X 0 ω ∈ B}]` with
expectation at most `Nat.choose (n - 1) (k - 1) * C ^ (k - 1)`. -/
theorem cond_real_norm_hasseDeriv_div_deriv_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set ℂ} (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (hinv : ∀ z ∈ B, Integrable (fun ω ↦ ‖z - X 0 ω‖⁻¹) P ∧ ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P ≤ C)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Integrable (fun ω ↦
      ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω) /
        (randomRootPoly X n ω).derivative.eval (X 0 ω)‖) (P[|{ω | X 0 ω ∈ B}]) ∧
      ∫ ω, ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω) /
        (randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ∂(P[|{ω | X 0 ω ∈ B}]) ≤
        (Nat.choose (n - 1) (k - 1) : ℝ) * C ^ (k - 1) := by
  let s : Set Ω := {ω | X 0 ω ∈ B}
  have hs_nonneg : 0 ≤ (Nat.choose (n - 1) (k - 1) : ℝ) * C ^ (k - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC _)
  by_cases hs0 : P s = 0
  · have hcond0 : P[|s] = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hs0, smul_zero]
    rw [hcond0]
    exact ⟨integrable_zero_measure, by simpa using hs_nonneg⟩
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hs_pos : 0 < P.real s := ENNReal.toReal_pos hs0 (measure_ne_top P s)
  let F : Ω → ℝ := fun ω ↦
    ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω) /
      (randomRootPoly X n ω).derivative.eval (X 0 ω)‖
  let g : Finset ℕ → Ω → ℝ := fun t ω ↦ ∏ j ∈ t, ‖X 0 ω - X j ω‖⁻¹
  let G : Ω → ℝ := fun ω ↦ ∑ t ∈ (Finset.Ico 1 n).powersetCard (k - 1), g t ω
  have hF_aem : AEMeasurable F P := by
    have hnum_eq : (fun ω ↦ (Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω)) =
        fun ω ↦ ∑ t ∈ (Finset.range n).powersetCard k,
          ∏ j ∈ Finset.range n \ t, (X 0 ω - X j ω) := by
      ext ω
      rw [randomRootPoly_def, monicFromRoots_def, hasseDeriv_prod_sub_C_eval]
    have hden_eq : (fun ω ↦ (randomRootPoly X n ω).derivative.eval (X 0 ω)) =
        fun ω ↦ ∏ j ∈ Finset.Ico 1 n, (X 0 ω - X j ω) := by
      ext ω
      rw [randomRootPoly_def, derivative_monicFromRoots_eval_zero hn (fun i ↦ X i ω)]
    have hnum_aem : AEMeasurable
        (fun ω ↦ (Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω)) P := by
      rw [hnum_eq]
      exact Finset.aemeasurable_fun_sum _ fun t _ ↦ Finset.aemeasurable_fun_prod _ fun j _ ↦
        (hX_aem 0).sub (hX_aem j)
    have hden_aem : AEMeasurable
        (fun ω ↦ (randomRootPoly X n ω).derivative.eval (X 0 ω)) P := by
      rw [hden_eq]
      exact Finset.aemeasurable_fun_prod _ fun j _ ↦ (hX_aem 0).sub (hX_aem j)
    exact (hnum_aem.div hden_aem).norm
  have hF_le_G : ∀ ω, F ω ≤ G ω := fun ω ↦ by
    dsimp only [F, G, g]
    by_cases hder : (randomRootPoly X n ω).derivative.eval (X 0 ω) = 0
    · rw [hder, div_zero, norm_zero]
      exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)
    · have hz_ne : ∀ j ∈ Finset.Ico 1 n, (fun i ↦ X i ω) 0 ≠ (fun i ↦ X i ω) j := by
        rw [randomRootPoly_def, derivative_monicFromRoots_eval_zero hn (fun i ↦ X i ω)] at hder
        intro j hj hEq
        exact hder (Finset.prod_eq_zero hj (sub_eq_zero.mpr hEq))
      rw [randomRootPoly_def,
        hasseDeriv_monicFromRoots_eval_zero_div (z := fun i ↦ X i ω) hn hk hz_ne]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      simp_rw [norm_prod, norm_inv, le_rfl]
  have hg_bound : ∀ t ∈ (Finset.Ico 1 n).powersetCard (k - 1),
      IntegrableOn (g t) s P ∧ ∫ ω in s, g t ω ∂P ≤ P.real s * C ^ (k - 1) := by
    intro t ht
    obtain ⟨hts, htcard⟩ := Finset.mem_powersetCard.mp ht
    let f : ℂ → (Finset.Ico 1 n → ℂ) → ℝ≥0∞ := fun z y ↦
      ∏ j : Finset.Ico 1 n, if j.1 ∈ t then ENNReal.ofReal ‖z - y j‖⁻¹ else 1
    have hf_meas : Measurable (Function.uncurry f) := by
      refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
      by_cases hj : j.1 ∈ t
      · simp only [hj, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp
          ((continuous_norm.comp
            (continuous_fst.sub ((continuous_apply j).comp continuous_snd))).measurable.inv)
      · simp only [hj, ↓reduceIte]
        exact measurable_const
    have hfg : ∀ z : ℂ, ∀ y : ℕ → ℂ,
        ENNReal.ofReal (∏ j ∈ t, ‖z - y j‖⁻¹) =
          f z (fun j : Finset.Ico 1 n ↦ y j.1) := fun z y ↦ by
      dsimp only [f]
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)]
      symm
      calc ∏ j : Finset.Ico 1 n, (if j.1 ∈ t then ENNReal.ofReal ‖z - y j.1‖⁻¹ else 1)
          = ∏ j ∈ Finset.Ico 1 n, (if j ∈ t then ENNReal.ofReal ‖z - y j‖⁻¹ else 1) :=
            Finset.prod_coe_sort (Finset.Ico 1 n)
              (fun j ↦ if j ∈ t then ENNReal.ofReal ‖z - y j‖⁻¹ else 1)
        _ = ∏ j ∈ Finset.Ico 1 n ∩ t, ENNReal.ofReal ‖z - y j‖⁻¹ :=
            Finset.prod_ite_mem (Finset.Ico 1 n) t (fun j ↦ ENNReal.ofReal ‖z - y j‖⁻¹)
        _ = ∏ j ∈ t, ENNReal.ofReal ‖z - y j‖⁻¹ := by
            rw [Finset.inter_eq_right.mpr hts]
    have hg_aem : AEMeasurable (g t) P :=
      Finset.aemeasurable_fun_prod t fun j _ ↦
        (measurable_inv.comp continuous_norm.measurable).comp_aemeasurable
          ((hX_aem 0).sub (hX_aem j))
    have hlint_eq : ∫⁻ ω in s, ENNReal.ofReal (g t ω) ∂P =
        ∫⁻ z in B, (∫⁻ ω, f z (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P) ∂(P.map (X 0)) := by
      have h1 : (fun ω ↦ ENNReal.ofReal (g t ω)) =
          fun ω ↦ f (X 0 ω) (fun j : Finset.Ico 1 n ↦ X j.1 ω) := funext fun ω ↦ hfg (X 0 ω) (X · ω)
      rw [h1]
      exact lintegral_mem_comp_eq_setLIntegral hind hn (fun j _ ↦ hX_aem j) hB hf_meas
    have hinner_le : ∀ z ∈ B,
        ∫⁻ ω, f z (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P ≤ ENNReal.ofReal (C ^ (k - 1)) := by
      intro z hz
      have hsub_eq : (fun ω ↦ f z (fun j : Finset.Ico 1 n ↦ X j.1 ω)) =
          fun ω ↦ ENNReal.ofReal (∏ j : t, ‖z - X j.1 ω‖⁻¹) := by
        ext ω
        rw [← hfg z (X · ω), Finset.prod_coe_sort t (fun j ↦ ‖z - X j ω‖⁻¹)]
      rw [hsub_eq]
      let φ : ℂ → ℝ := fun x ↦ ‖z - x‖⁻¹
      have hφ_meas : Measurable φ :=
        (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv
      have hφ_int0 : Integrable φ (P.map (X 0)) :=
        (integrable_map_measure hφ_meas.aestronglyMeasurable (hX_aem 0)).mpr (hinv z hz).1
      let Yt : Ω → (t → ℂ) := fun ω j ↦ X j.1 ω
      have hYt_aem : AEMeasurable Yt P := aemeasurable_pi_iff.mpr fun j ↦ hX_aem j.1
      have hmap_Yt : P.map Yt = Measure.pi (fun _ : t ↦ P.map (X 0)) := by
        have hind_t : iIndepFun (fun j : t ↦ X j.1) P := hind.precomp Subtype.val_injective
        have hpi := hind_t.map_fun_eq_pi_map (fun j : t ↦ hX_aem j.1)
        change P.map Yt = Measure.pi (fun _ : t ↦ P.map (X 0))
        have hYt_eq : Yt = fun ω (j : t) ↦ X j.1 ω := rfl
        rw [hYt_eq, hpi]
        congr 1; funext j; exact (hident j.1).map_eq
      have hprod_meas : Measurable (fun y : t → ℂ ↦ ∏ j : t, φ (y j)) :=
        Finset.measurable_prod Finset.univ fun j _ ↦ hφ_meas.comp (continuous_apply j).measurable
      have hint_pi : Integrable (fun y : t → ℂ ↦ ∏ j : t, φ (y j)) (P.map Yt) := by
        rw [hmap_Yt]
        exact Integrable.fintype_prod (fun _ ↦ hφ_int0)
      have hint_P : Integrable (fun ω ↦ ∏ j : t, ‖z - X j.1 ω‖⁻¹) P :=
        (integrable_map_measure hprod_meas.aestronglyMeasurable hYt_aem).mp hint_pi
      have hint_val : ∫ ω, ∏ j : t, ‖z - X j.1 ω‖⁻¹ ∂P =
          (∫ ω, ‖z - X 0 ω‖⁻¹ ∂P) ^ (k - 1) := by
        have hm1 : ∫ ω, ∏ j : t, ‖z - X j.1 ω‖⁻¹ ∂P =
            ∫ y : t → ℂ, ∏ j : t, φ (y j) ∂(P.map Yt) :=
          (integral_map hYt_aem hprod_meas.aestronglyMeasurable).symm
        rw [hm1, hmap_Yt, integral_fintype_prod_eq_prod]
        have h0 : ∫ x : ℂ, φ x ∂(P.map (X 0)) = ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P :=
          integral_map (hX_aem 0) hφ_meas.aestronglyMeasurable
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, htcard, h0]
      have hnn : 0 ≤ ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P :=
        integral_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
      have hle_C : ∫ ω, ∏ j : t, ‖z - X j.1 ω‖⁻¹ ∂P ≤ C ^ (k - 1) := by
        rw [hint_val]
        exact pow_le_pow_left₀ hnn (hinv z hz).2 (k - 1)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_P
        (Filter.Eventually.of_forall fun _ ↦
          Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hle_C
    have hlint_le : ∫⁻ ω in s, ENNReal.ofReal (g t ω) ∂P ≤
        P s * ENNReal.ofReal (C ^ (k - 1)) := by
      calc ∫⁻ ω in s, ENNReal.ofReal (g t ω) ∂P
          = ∫⁻ z in B, (∫⁻ ω, f z (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P) ∂(P.map (X 0)) := hlint_eq
        _ ≤ ∫⁻ _ in B, ENNReal.ofReal (C ^ (k - 1)) ∂(P.map (X 0)) :=
            setLIntegral_mono' hB hinner_le
        _ = (P.map (X 0)) B * ENNReal.ofReal (C ^ (k - 1)) := by
            rw [setLIntegral_const, mul_comm]
        _ = P s * ENNReal.ofReal (C ^ (k - 1)) := by
            rw [Measure.map_apply_of_aemeasurable (hX_aem 0) hB]; rfl
    have hlint_lt_top : ∫⁻ ω in s, ENNReal.ofReal (g t ω) ∂P < ⊤ :=
      hlint_le.trans_lt (ENNReal.mul_lt_top (measure_lt_top P s) ENNReal.ofReal_lt_top)
    have hint_g : IntegrableOn (g t) s P :=
      (lintegral_ofReal_ne_top_iff_integrable hg_aem.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun _ ↦
          Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))).mp hlint_lt_top.ne
    have hofReal_le : ENNReal.ofReal (∫ ω in s, g t ω ∂P) ≤
        ENNReal.ofReal (P.real s * C ^ (k - 1)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_g
        (Filter.Eventually.of_forall fun _ ↦
          Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)),
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
      exact hlint_le
    have hint_le : ∫ ω in s, g t ω ∂P ≤ P.real s * C ^ (k - 1) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg (pow_nonneg hC _))).mp hofReal_le
    exact ⟨hint_g, hint_le⟩
  have hint_G_s : IntegrableOn G s P :=
    integrable_finsetSum _ fun t ht ↦ (hg_bound t ht).1
  have hG_int_s : ∫ ω in s, G ω ∂P ≤
      (Nat.choose (n - 1) (k - 1) : ℝ) * (P.real s * C ^ (k - 1)) := by
    dsimp only [G]
    rw [integral_finsetSum _ fun t ht ↦ (hg_bound t ht).1]
    exact (Finset.sum_le_sum fun t ht ↦ (hg_bound t ht).2).trans_eq (by
      rw [Finset.sum_const, Finset.card_powersetCard, Nat.card_Ico, nsmul_eq_mul])
  have hint_F_s : IntegrableOn F s P :=
    hint_G_s.mono' hF_aem.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hF_le_G ω)
  have hF_int_s : ∫ ω in s, F ω ∂P ≤ ∫ ω in s, G ω ∂P :=
    integral_mono hint_F_s hint_G_s hF_le_G
  have hinv_ne_top : (P s)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hs0
  refine ⟨?_, ?_⟩
  · rw [ProbabilityTheory.cond]
    exact hint_F_s.smul_measure hinv_ne_top
  · rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
      smul_eq_mul]
    have hmul : (P.real s)⁻¹ * ∫ ω in s, F ω ∂P ≤
        (P.real s)⁻¹ * ((Nat.choose (n - 1) (k - 1) : ℝ) * (P.real s * C ^ (k - 1))) :=
      mul_le_mul_of_nonneg_left (hF_int_s.trans hG_int_s) (inv_nonneg.mpr measureReal_nonneg)
    refine hmul.trans_eq ?_
    field_simp [hs_pos.ne']

/-- Unconditional conditional moment bound for higher iterated derivatives (Lemma 2.7):
`((Nat.factorial k : ℝ)⁻¹ * ‖P_n^{(k)}(X_0) / P_n'(X_0)‖)` is
integrable wrt `P[|{ω | X 0 ω ∈ B}]` with expectation at most
`Nat.choose (n - 1) (k - 1) * C ^ (k - 1)`. -/
theorem cond_real_inv_factorial_norm_iterated_deriv_div_deriv_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set ℂ} (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (hinv : ∀ z ∈ B, Integrable (fun ω ↦ ‖z - X 0 ω‖⁻¹) P ∧ ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P ≤ C)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Integrable (fun ω ↦
      (Nat.factorial k : ℝ)⁻¹ *
        ‖(Polynomial.derivative^[k] (randomRootPoly X n ω)).eval (X 0 ω) /
          (randomRootPoly X n ω).derivative.eval (X 0 ω)‖) (P[|{ω | X 0 ω ∈ B}]) ∧
      ∫ ω, (Nat.factorial k : ℝ)⁻¹ *
        ‖(Polynomial.derivative^[k] (randomRootPoly X n ω)).eval (X 0 ω) /
          (randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ∂(P[|{ω | X 0 ω ∈ B}]) ≤
        (Nat.choose (n - 1) (k - 1) : ℝ) * C ^ (k - 1) := by
  have heq : (fun ω ↦ (Nat.factorial k : ℝ)⁻¹ *
      ‖(Polynomial.derivative^[k] (randomRootPoly X n ω)).eval (X 0 ω) /
        (randomRootPoly X n ω).derivative.eval (X 0 ω)‖) =
      fun ω ↦ ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω) /
        (randomRootPoly X n ω).derivative.eval (X 0 ω)‖ := by
    ext ω
    rw [← factorial_mul_eval_hasseDeriv k (randomRootPoly X n ω) (X 0 ω), mul_div_assoc, norm_mul,
      Complex.norm_natCast]
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  rw [heq]
  exact cond_real_norm_hasseDeriv_div_deriv_le hind hident hB hC hinv hn hk

end

end Papers.arxiv_2306_10795
