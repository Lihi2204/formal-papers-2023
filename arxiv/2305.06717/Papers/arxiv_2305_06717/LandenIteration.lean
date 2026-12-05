module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Haine, "On a generalization of Jacobi's
   elegantissima", arXiv:2305.06717, https://arxiv.org/abs/2305.06717, DOI:
   https://doi.org/10.1016/j.physd.2023.133894. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Landen
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Papers.arxiv_2305_06717.PendulumMotions

import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Trigonometric
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemaître's Landen Iteration for the Simple Pendulum

Lean formalization (under standard Lean axioms) of Section 5 (together with the
ascending-vertical angle conventions and half-angle identities from Sections 3 and 4) of Luc Haine,
*"On a generalization of Jacobi's elegantissima"* (`arXiv:2305.06717`).

* **Ascending-vertical angles**: `oscillatoryAscAngle R k t = π + φ_osc(t)` and
  `circulatoryAscAngle R k t = π + φ_circ(t)`, with half-angle cosine/sine formulas in terms of
  `sn`, `cn`, and `dn`, periodicity, and quasi-periodicity.
* **Step 1 (iterated Landen decomposition of circulatory motion)**: one-step exact real identity
  `θ((R / R₁) t) = θ₁(t) + θ₁(t - T₁ / 2)` for `R₁ = R / k` and `k₁ = landenAscModulus k`,
  period doubling `T₁ = 4 K(k) √R = 2 (R₁ / R) T`, iterated sequences `landenIterModulus` and
  `landenIterRadius`, `j`-step period law `T_j = 2 ^ j (R_j / R) T`, sharp `ℝ` `2 ^ j`-term sum
  with winding offset `(2 ^ (j - 1) - 1) * (2 π)`, verbatim `Real.Angle` identity modulo `2 π`,
  and a `j = 2` counterexample on `ℝ`.
* **Step 2 (AGM iteration and limit radius `R_∞`)**: real AGM sequences `landenAgmA` and
  `landenAgmB` from `a₀ = R / k` and `b₀ = R`, Gauss's integral for `π / (2 M(a₀, b₀))`,
  telescoping ratio `R_n / R_{n + j} = b_n² / b_{n + j}²`, closed form
  `landenLimitRadius R k = (π / (2 k K'(k)))² R`, and convergence `R_j → R_∞`.
* **Step 3 (separatrix limit and modulo-`2π` regularization)**: limits `k_j → 1` and
  `θ_j(t) → 4 arctan(e^{t / √R_∞})`, divergence of the unregularized bilateral `ℤ`-series, and
  termwise `4 arctan(1 / x) = 2 π - 4 arctan x` regularization modulo `2 π`.
* **Step 4 (circulatory difference yielding oscillatory motion)**: exact real difference
  `θ₁(t) - θ₁(t - k₁ K(k₁) √R₁) = θ_osc(t)` for `k = landenDescModulus k₁` and `R = k R₁`,
  period equality `T₁ = T`, complementary Landen identities `K' = (1 + k'₁) K'₁`,
  `2 k₁ K'₁ √R₁ = 2 K' √R`, and `q'₁ = q'²`, and the `tsum` rearrangement to the generalized
  elegantissima series.

## Main declarations

* Ascending-vertical angles: `Pendulum.oscillatoryAscAngle`, `Pendulum.circulatoryAscAngle`,
  `Pendulum.cos_half_oscillatoryAscAngle`, `Pendulum.sin_half_oscillatoryAscAngle`,
  `Pendulum.cos_half_circulatoryAscAngle`, `Pendulum.sin_half_circulatoryAscAngle`.
* Step 1: `Pendulum.circulatoryAscAngle_mul_div_landenAscModulus`,
  `Pendulum.circulatoryPeriod_div_landenAscModulus`, `Pendulum.landenIterModulus`,
  `Pendulum.landenIterRadius`, `Pendulum.circulatoryPeriod_landenIter`,
  `Pendulum.sum_circulatoryAscAngle_landenIter`,
  `Pendulum.sum_circulatoryAscAngle_landenIter_angle`,
  `Pendulum.sum_circulatoryAscAngle_landenIter_two_ne`.
* Step 2: `Pendulum.landenAgmPair`, `Pendulum.landenAgmA`, `Pendulum.landenAgmB`,
  `Pendulum.pi_div_two_mul_agm_eq_integral`, `Pendulum.landenIterRadius_div_add_eq_agmB_sq_div`,
  `Pendulum.landenLimitRadius`, `Pendulum.tendsto_landenIterRadius`.
* Step 3: `Pendulum.separatrixAscAngle`, `Pendulum.tendsto_landenIterModulus`,
  `Pendulum.tendsto_circulatoryAscAngle_landenIter`,
  `Pendulum.not_summable_formal_separatrix_series`, `Pendulum.four_mul_arctan_one_div`,
  `Pendulum.arctan_nome_inv_term_eq_two_pi_sub`, `Pendulum.summable_circulatory_arctan_series`.
* Step 4: `Pendulum.circulatoryAscAngle_sub_half_period_eq_oscillatoryAscAngle`,
  `Pendulum.circulatoryPeriod_eq_oscillatoryPeriod_landenDesc`,
  `Pendulum.two_mul_legendreK_compl_sqrt_landenDesc`,
  `Pendulum.ellipticNome_compl_eq_sq_landenDesc`,
  `Pendulum.tsum_circulatory_sub_eq_tsum_oscillatory_landenDesc`.

## Source correspondence

Coverage of `main.tex` (Sections 3–4 half-angle formulas and
Section 5):
* Section 3 (`lines 157–163`): `Pendulum.oscillatoryAscAngle`,
  `Pendulum.cos_half_oscillatoryAscAngle`, `Pendulum.sin_half_oscillatoryAscAngle`.
* Section 4 (`lines 228–234`): `Pendulum.circulatoryAscAngle`,
  `Pendulum.cos_half_circulatoryAscAngle`, `Pendulum.sin_half_circulatoryAscAngle`.
* Section 5, Step 1 (`lines 269–325`): `Pendulum.circulatoryAscAngle_mul_div_landenAscModulus`,
  `Pendulum.circulatoryPeriod_div_landenAscModulus_eq_four_mul`,
  `Pendulum.circulatoryPeriod_div_landenAscModulus`,
  `Pendulum.cos_half_add_circulatoryAscAngle_sub_half_period`,
  `Pendulum.cos_half_add_circulatoryAscAngle_eq_neg_jacobiSn`,
  `Pendulum.landenDescModulus_landenAscModulus_and_sq`, `Pendulum.legendreK_eq_landenAscModulus`,
  `Pendulum.landenIterModulus`, `Pendulum.landenIterRadius`,
  `Pendulum.complementaryModulus_landenIterModulus_succ`, `Pendulum.circulatoryPeriod_landenIter`,
  `Pendulum.sum_circulatoryAscAngle_landenIter`,
  `Pendulum.sum_circulatoryAscAngle_landenIter_angle`,
  `Pendulum.sum_circulatoryAscAngle_landenIter_two_ne`.
* Section 5, Step 2 (`lines 328–385`):
  `Pendulum.landenIterRadius_div_succ_eq_gm_div_am`, `Pendulum.landenAgmA`, `Pendulum.landenAgmB`,
  `Pendulum.landenAgmB_zero_lt_landenAgmA_zero`, `Pendulum.tendsto_landenAgmA`,
  `Pendulum.tendsto_landenAgmB`, `Pendulum.pi_div_two_mul_agm_eq_integral`,
  `Pendulum.landenIterRadius_div_succ_eq_agm`, `Pendulum.landenIterRadius_div_add_eq_agmB_sq_div`,
  `Pendulum.div_landenIterRadius_eq_sq_div_agmB_sq`, `Pendulum.pi_div_two_mul_agm_landen_eq`,
  `Pendulum.landenLimitRadius`, `Pendulum.landenLimitRadius_eq_agm`,
  `Pendulum.tendsto_landenIterRadius`.
* Section 5, Step 3 (`lines 388–414`): `Pendulum.tendsto_landenIterModulus`,
  `Pendulum.separatrixAscAngle`, `Pendulum.separatrixAscAngle_zero`,
  `Pendulum.deriv_separatrixAscAngle_zero_pos`, `Pendulum.tendsto_circulatoryAscAngle_landenIter`,
  `Pendulum.separatrix_limit_exponent_eq`, `Pendulum.not_summable_formal_separatrix_series`,
  `Pendulum.four_mul_arctan_one_div`, `Pendulum.formal_separatrix_term_neg_nat`,
  `Pendulum.formal_separatrix_term_pos_nat`, `Pendulum.arctan_nome_inv_term_eq_two_pi_sub`,
  `Pendulum.arctan_nome_inv_term_angle_eq`, `Pendulum.summable_circulatory_arctan_series`.
* Section 5, Step 4 (`lines 416–458`):
  `Pendulum.circulatoryAscAngle_sub_half_period_eq_oscillatoryAscAngle`,
  `Pendulum.cos_half_circulatoryAscAngle_sub_eq_neg_div_mul_jacobiSn`,
  `Pendulum.cos_half_circulatoryAscAngle_sub_eq_neg_jacobiSn`,
  `Pendulum.circulatoryPeriod_eq_oscillatoryPeriod_landenDesc`,
  `Pendulum.legendreK_compl_landenDescModulus`, `Pendulum.two_mul_legendreK_compl_sqrt_landenDesc`,
  `Pendulum.ellipticNome_compl_eq_sq_landenDesc`,
  `Pendulum.oscillatoryAscAngle_sub_quarter_period_eq_sub_circulatoryAscAngle`,
  `Pendulum.tsum_circulatory_sub_eq_tsum_oscillatory_landenDesc`.

## Formalization Notes

* **Section 5, Step 1, `\label{dfc}` (`lines 317–319` of `arXiv:2305.06717`)**:
  With the analytic real-valued definition `θ_j(t) = π + 2 am(t / (k_j √R_j), k_j)` (`θ_j(0) = π`),
  iterating the one-step identity `θ((R / R₁) t) = θ₁(t) + θ₁(t - T₁ / 2)` requires shifting the
  `2 ^ (j - 1)` lower-half summands by `+T_{j + 1}` at each step to recenter the summation range
  onto `[-2 ^ j, 2 ^ j - 1]`. Because `θ_{j + 1}(u + T_{j + 1}) = θ_{j + 1}(u) + 2 π` on `ℝ`, for
  every `j ≥ 1` the `2 ^ j`-term finite sum in `\label{dfc}` equals
  `θ(t) + (2 ^ (j - 1) - 1) * (2 π)` on `ℝ` (`Pendulum.sum_circulatoryAscAngle_landenIter`). Thus
  `\label{dfc}` holds verbatim in `Real.Angle` (modulo `2 π`; see
  `Pendulum.sum_circulatoryAscAngle_landenIter_angle`) and on `ℝ` for `j = 1`, whereas on `ℝ` for
  `j ≥ 2` it differs by `(2 ^ (j - 1) - 1) * (2 π)` (witnessed at `R = 1`, `k = 3 / 5`, `j = 2`,
  `t = 0` in `Pendulum.sum_circulatoryAscAngle_landenIter_two_ne`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_06717

namespace Pendulum

open Filter JacobiElliptic MeasureTheory Set Topology TauCeti TauCeti.Real

/-! ### 1. Ascending-vertical angles and half-angle formulas -/

/-- Oscillatory pendulum angle `θ(t) = π + oscillatoryMotion R k t` from the ascending vertical. -/
def oscillatoryAscAngle (R k t : ℝ) : ℝ := Real.pi + oscillatoryMotion R k t

/-- Circulatory pendulum angle `θ(t) = π + circulatoryMotion R k t` from the ascending vertical. -/
def circulatoryAscAngle (R k t : ℝ) : ℝ := Real.pi + circulatoryMotion R k t

theorem oscillatoryAscAngle_def (R k t : ℝ) :
    oscillatoryAscAngle R k t = Real.pi + oscillatoryMotion R k t := rfl

theorem circulatoryAscAngle_def (R k t : ℝ) :
    circulatoryAscAngle R k t = Real.pi + circulatoryMotion R k t := rfl

@[simp, grind =] theorem oscillatoryAscAngle_zero (R k : ℝ) :
    oscillatoryAscAngle R k 0 = Real.pi := by simp [oscillatoryAscAngle_def]

@[simp, grind =] theorem circulatoryAscAngle_zero (R k : ℝ) :
    circulatoryAscAngle R k 0 = Real.pi := by simp [circulatoryAscAngle_def]

private lemma pi_add_div_two (x : ℝ) : (Real.pi + x) / 2 = x / 2 + Real.pi / 2 := by ring

/-- Half-angle cosine formula `cos(θ(t) / 2) = -k sn(t / √R, k)` for `|k| ≤ 1`. -/
theorem cos_half_oscillatoryAscAngle {k : ℝ} (hk : |k| ≤ 1) (R t : ℝ) :
    Real.cos (oscillatoryAscAngle R k t / 2) = -k * jacobiSn k (t / √R) := by
  rw [oscillatoryAscAngle_def, pi_add_div_two, Real.cos_add_pi_div_two,
    sin_half_oscillatoryMotion hk, neg_mul]

/-- Half-angle sine formula `sin(θ(t) / 2) = dn(t / √R, k)` for oscillatory motion. -/
theorem sin_half_oscillatoryAscAngle (R k t : ℝ) :
    Real.sin (oscillatoryAscAngle R k t / 2) = jacobiDn k (t / √R) := by
  rw [oscillatoryAscAngle_def, pi_add_div_two, Real.sin_add_pi_div_two, cos_half_oscillatoryMotion]

/-- Half-angle cosine formula `cos(θ(t) / 2) = -sn(t / (k √R), k)` for circulatory motion. -/
theorem cos_half_circulatoryAscAngle (R k t : ℝ) :
    Real.cos (circulatoryAscAngle R k t / 2) = -jacobiSn k (t / (k * √R)) := by
  rw [circulatoryAscAngle_def, pi_add_div_two, Real.cos_add_pi_div_two, sin_half_circulatoryMotion]

/-- Half-angle sine formula `sin(θ(t) / 2) = cn(t / (k √R), k)` for circulatory motion. -/
theorem sin_half_circulatoryAscAngle (R k t : ℝ) :
    Real.sin (circulatoryAscAngle R k t / 2) = jacobiCn k (t / (k * √R)) := by
  rw [circulatoryAscAngle_def, pi_add_div_two, Real.sin_add_pi_div_two, cos_half_circulatoryMotion]

/-- `oscillatoryAscAngle R k` has period `oscillatoryPeriod R k` (`0 < R`, `k ^ 2 < 1`). -/
theorem oscillatoryAscAngle_periodic {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) :
    Function.Periodic (oscillatoryAscAngle R k) (oscillatoryPeriod R k) := fun t ↦ by
  rw [oscillatoryAscAngle_def, oscillatoryAscAngle_def, oscillatoryMotion_periodic hR hk t]

/-- Integer-period quasi-periodicity of `circulatoryAscAngle R k` on `ℝ` (`0 < R`, `k ≠ 0`,
`k ^ 2 < 1`). -/
theorem circulatoryAscAngle_add_int_mul_period {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0)
    (hk : k ^ 2 < 1) (t : ℝ) (n : ℤ) :
    circulatoryAscAngle R k (t + n * circulatoryPeriod R k) =
      circulatoryAscAngle R k t + n * (2 * Real.pi) := by
  rw [circulatoryAscAngle_def, circulatoryAscAngle_def,
    circulatoryMotion_add_int_mul_period hR hk0 hk t n, add_assoc]

/-- Shifting `t` by one circulatory period advances `circulatoryAscAngle R k` by `2 π`. -/
theorem circulatoryAscAngle_add_period {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (t : ℝ) :
    circulatoryAscAngle R k (t + circulatoryPeriod R k) =
      circulatoryAscAngle R k t + 2 * Real.pi := by
  simpa using circulatoryAscAngle_add_int_mul_period hR hk0 hk t 1

/-- Modulo `2 π` (`Real.Angle`), `circulatoryAscAngle R k` has period `circulatoryPeriod R k`. -/
theorem circulatoryAscAngle_angle_periodic {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1) :
    Function.Periodic (fun t ↦ (circulatoryAscAngle R k t : Real.Angle))
      (circulatoryPeriod R k) := fun t ↦ by
  dsimp only
  rw [circulatoryAscAngle_add_period hR hk0 hk, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-! ### 2. Step 1: One-step and iterated Landen decomposition of circulatory motion -/

private lemma circulatoryPeriod_div_two (R k : ℝ) :
    circulatoryPeriod R k / 2 = k * legendreK k * √R := by rw [circulatoryPeriod_def]; ring

private lemma sqrt_landenDescModulus {k₁ : ℝ} (hk₁0 : 0 ≤ k₁) (hk₁1 : k₁ ^ 2 ≤ 1) :
    √(landenDescModulus k₁) = k₁ / (1 + complementaryModulus k₁) := by
  have hp : 0 < 1 + complementaryModulus k₁ := by linarith [complementaryModulus_nonneg k₁]
  rw [landenDescModulus_eq_sq_div hk₁1, Real.sqrt_sq (div_nonneg hk₁0 hp.le)]

private lemma legendreK_compl_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < legendreK √(1 - k ^ 2) :=
  legendreK_pos (by rw [Real.sq_sqrt (by nlinarith)]; nlinarith)

private lemma sum_Ico_int_split (f : ℤ → ℝ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Finset.Ico a c, f n) = (∑ n ∈ Finset.Ico a b, f n) + (∑ n ∈ Finset.Ico b c, f n) := by
  have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Ico_int_shift (f : ℤ → ℝ) (a b d : ℤ) :
    (∑ n ∈ Finset.Ico a b, f (n + d)) = ∑ n ∈ Finset.Ico (a + d) (b + d), f n := by
  refine Finset.sum_bij (fun n _ ↦ n + d) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - d, ?_, by omega⟩) (fun _ _ ↦ rfl) <;>
    (simp only [Finset.mem_Ico] at hn ⊢; omega)

/-- Half-angle cosine identity for `θ₁(t) + θ₁(t - k₁ K(k₁) √R₁)` (`0 < R₁`, `k₁ ≠ 0`,
`k₁ ^ 2 < 1`). -/
theorem cos_half_add_circulatoryAscAngle_sub_half_period {R₁ k₁ : ℝ} (hR₁ : 0 < R₁)
    (hk₁0 : k₁ ≠ 0) (hk₁ : k₁ ^ 2 < 1) (t : ℝ) :
    Real.cos ((circulatoryAscAngle R₁ k₁ t +
        circulatoryAscAngle R₁ k₁ (t - k₁ * legendreK k₁ * √R₁)) / 2) =
      -(1 + complementaryModulus k₁) * jacobiSn k₁ (t / (k₁ * √R₁)) *
        jacobiCn k₁ (t / (k₁ * √R₁)) / jacobiDn k₁ (t / (k₁ * √R₁)) := by
  set u := t / (k₁ * √R₁)
  have hdn : jacobiDn k₁ u ≠ 0 := (jacobiDn_pos hk₁ u).ne'
  have hshift : (t - k₁ * legendreK k₁ * √R₁) / (k₁ * √R₁) = u - legendreK k₁ := by
    simp only [u]; field_simp [hk₁0, (Real.sqrt_pos.2 hR₁).ne']
  rw [add_div, Real.cos_add, cos_half_circulatoryAscAngle, cos_half_circulatoryAscAngle,
    sin_half_circulatoryAscAngle, sin_half_circulatoryAscAngle, hshift,
    jacobiSn_sub_legendreK hk₁ u, jacobiCn_sub_legendreK hk₁ u]
  field_simp [hdn]; ring

/-- Landen `sn` form of the half-angle cosine of `θ₁(t) + θ₁(t - k₁ K(k₁) √R₁)` (`0 < R₁`,
`k₁ ≠ 0`, `k₁ ^ 2 < 1`). -/
theorem cos_half_add_circulatoryAscAngle_eq_neg_jacobiSn {R₁ k₁ : ℝ} (hR₁ : 0 < R₁)
    (hk₁0 : k₁ ≠ 0) (hk₁ : k₁ ^ 2 < 1) (t : ℝ) :
    Real.cos ((circulatoryAscAngle R₁ k₁ t +
        circulatoryAscAngle R₁ k₁ (t - k₁ * legendreK k₁ * √R₁)) / 2) =
      -jacobiSn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * t / (k₁ * √R₁)) := by
  rw [cos_half_add_circulatoryAscAngle_sub_half_period hR₁ hk₁0 hk₁ t,
    show (1 + complementaryModulus k₁) * t / (k₁ * √R₁) =
      (1 + complementaryModulus k₁) * (t / (k₁ * √R₁)) by ring,
    jacobiSn_landenDescModulus hk₁]
  ring

/-- Descending Landen relations for `k₁ = landenAscModulus k` (`0 ≤ k ≤ 1`):
`k = (1 - k'₁) / (1 + k'₁) = (k₁ / (1 + k'₁)) ^ 2` with `k'₁ = complementaryModulus k₁`. -/
theorem landenDescModulus_landenAscModulus_and_sq {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    let k₁ := landenAscModulus k
    k = (1 - complementaryModulus k₁) / (1 + complementaryModulus k₁) ∧
      k = (k₁ / (1 + complementaryModulus k₁)) ^ 2 := by
  intro k₁
  have hk₁_sq : k₁ ^ 2 ≤ 1 := by
    rcases hk1.eq_or_lt with rfl | hlt
    · simp [k₁]
    · exact (landenAscModulus_sq_lt_one hlt.ne).le
  have hdesc : landenDescModulus k₁ = k := landenDescModulus_landenAscModulus hk0 hk1
  exact ⟨by rw [← hdesc, landenDescModulus_def],
    by rw [← hdesc, landenDescModulus_eq_sq_div hk₁_sq]⟩

/-- Quarter-period Landen relation `K(k) = (1 + k'₁) * K(k₁) / 2` for `k₁ = landenAscModulus k`
(`0 ≤ k < 1`). -/
theorem legendreK_eq_landenAscModulus {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    legendreK k =
      (1 + complementaryModulus (landenAscModulus k)) * legendreK (landenAscModulus k) / 2 := by
  have h := legendreK_landenDescModulus (landenAscModulus_sq_lt_one hk1.ne)
  rwa [landenDescModulus_landenAscModulus hk0 hk1.le] at h

/-- For `0 < R` and `0 < k < 1`, `circulatoryPeriod (R / k) (landenAscModulus k) = 4 K(k) √R`. -/
theorem circulatoryPeriod_div_landenAscModulus_eq_four_mul {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) :
    circulatoryPeriod (R / k) (landenAscModulus k) = 4 * legendreK k * √R := by
  have hk_sqrt : √k ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
  have hp : 1 + k ≠ 0 := by linarith
  rw [circulatoryPeriod_def, legendreK_landenAscModulus hk0.le hk1, landenAscModulus_def,
    Real.sqrt_div hR.le]
  field_simp [hk_sqrt, hp]; ring

/-- Period-doubling relation `T₁ = 2 (R₁ / R) T` for `R₁ = R / k` and `k₁ = landenAscModulus k`
(`0 < R`, `0 < k < 1`). -/
theorem circulatoryPeriod_div_landenAscModulus {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    circulatoryPeriod (R / k) (landenAscModulus k) =
      2 * ((R / k) / R) * circulatoryPeriod R k := by
  rw [circulatoryPeriod_div_landenAscModulus_eq_four_mul hR hk0 hk1, circulatoryPeriod_def]
  field_simp [hR.ne', hk0.ne']; ring

/-- Exact one-step Landen decomposition of circulatory motion on `ℝ`: for `0 < R`, `0 < k < 1`,
`R₁ = R / k`, and `k₁ = landenAscModulus k`, `θ((R / R₁) * t) = θ₁(t) + θ₁(t - T₁ / 2)`. -/
theorem circulatoryAscAngle_mul_div_landenAscModulus {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) (t : ℝ) :
    circulatoryAscAngle R k ((R / (R / k)) * t) =
      circulatoryAscAngle (R / k) (landenAscModulus k) t +
        circulatoryAscAngle (R / k) (landenAscModulus k)
          (t - circulatoryPeriod (R / k) (landenAscModulus k) / 2) := by
  set k₁ := landenAscModulus k
  set R₁ := R / k
  have hk₁_mem : k₁ ∈ Ioo 0 1 := landenAscModulus_mem_Ioo hk0 hk1
  have hk₁_sq : k₁ ^ 2 < 1 := by nlinarith [hk₁_mem.1, hk₁_mem.2]
  have hR₁0 : √R₁ ≠ 0 := (Real.sqrt_pos.2 (div_pos hR hk0)).ne'
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have hk_sqrt : √k ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
  have hp : 1 + k ≠ 0 := by linarith
  set u := t / (k₁ * √R₁)
  have harg_lhs : (R / R₁) * t / (k * √R) = (1 + complementaryModulus k₁) * u := by
    simp only [R₁, k₁, u]
    rw [complementaryModulus_landenAscModulus hk0.le hk1.le, landenAscModulus_def,
      Real.sqrt_div hR.le]
    field_simp [hR.ne', hk0.ne', hR0, hk_sqrt, hp]; ring
  have harg_shift : (t - circulatoryPeriod R₁ k₁ / 2) / (k₁ * √R₁) = u - legendreK k₁ := by
    rw [circulatoryPeriod_div_two]; simp only [u]; field_simp [hk₁_mem.1.ne', hR₁0]
  have ham := jacobiAm_landenDescModulus hk₁_sq u
  rw [landenDescModulus_landenAscModulus hk0.le hk1.le] at ham
  rw [circulatoryAscAngle_def, circulatoryAscAngle_def, circulatoryAscAngle_def,
    circulatoryMotion_def, circulatoryMotion_def, circulatoryMotion_def, harg_lhs, harg_shift, ham]
  ring

/-- Iterated ascending Landen modulus `k_j` (`k_0 = k`, `k_{j + 1} = landenAscModulus k_j`). -/
def landenIterModulus (k : ℝ) : ℕ → ℝ
  | 0 => k
  | j + 1 => landenAscModulus (landenIterModulus k j)

/-- Iterated Landen pendulum radius sequence `R_j` (`R_0 = R`, `R_{j + 1} = R_j / k_j`). -/
def landenIterRadius (R k : ℝ) : ℕ → ℝ
  | 0 => R
  | j + 1 => landenIterRadius R k j / landenIterModulus k j

@[simp, grind =] theorem landenIterModulus_zero (k : ℝ) : landenIterModulus k 0 = k := rfl

@[simp, grind =] theorem landenIterModulus_succ (k : ℝ) (j : ℕ) :
    landenIterModulus k (j + 1) = landenAscModulus (landenIterModulus k j) := rfl

theorem landenIterModulus_one (k : ℝ) : landenIterModulus k 1 = landenAscModulus k := rfl

@[simp, grind =] theorem landenIterRadius_zero (R k : ℝ) : landenIterRadius R k 0 = R := rfl

@[simp, grind =] theorem landenIterRadius_succ (R k : ℝ) (j : ℕ) :
    landenIterRadius R k (j + 1) = landenIterRadius R k j / landenIterModulus k j := rfl

theorem landenIterRadius_one (R k : ℝ) : landenIterRadius R k 1 = R / k := rfl

/-- For `0 < k < 1`, every iterate `landenIterModulus k j` belongs to `(0, 1)`. -/
theorem landenIterModulus_mem_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    landenIterModulus k j ∈ Ioo 0 1 := by
  induction j with
  | zero => exact ⟨hk0, hk1⟩
  | succ j ih => exact landenAscModulus_mem_Ioo ih.1 ih.2

theorem landenIterModulus_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    0 < landenIterModulus k j := (landenIterModulus_mem_Ioo hk0 hk1 j).1

theorem landenIterModulus_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    landenIterModulus k j < 1 := (landenIterModulus_mem_Ioo hk0 hk1 j).2

theorem landenIterModulus_sq_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    landenIterModulus k j ^ 2 < 1 := by
  have h := landenIterModulus_mem_Ioo hk0 hk1 j; nlinarith [h.1, h.2]

/-- For `0 < R` and `0 < k < 1`, every iterate `landenIterRadius R k j` is strictly positive. -/
theorem landenIterRadius_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    0 < landenIterRadius R k j := by
  induction j with
  | zero => exact hR
  | succ j ih => exact div_pos ih (landenIterModulus_pos hk0 hk1 j)

/-- Complementary modulus recurrence `k'_{j + 1} = (1 - k_j) / (1 + k_j)` (`0 < k < 1`). -/
theorem complementaryModulus_landenIterModulus_succ {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    complementaryModulus (landenIterModulus k (j + 1)) =
      (1 - landenIterModulus k j) / (1 + landenIterModulus k j) :=
  complementaryModulus_landenAscModulus (landenIterModulus_pos hk0 hk1 j).le
    (landenIterModulus_lt_one hk0 hk1 j).le

/-- Consecutive radius ratio `R_j / R_{j + 1} = k_j` (`0 < R`, `0 < k < 1`). -/
theorem landenIterRadius_div_succ {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    landenIterRadius R k j / landenIterRadius R k (j + 1) = landenIterModulus k j := by
  rw [landenIterRadius_succ]
  field_simp [(landenIterRadius_pos hR hk0 hk1 j).ne', (landenIterModulus_pos hk0 hk1 j).ne']

/-- Period scaling law `T_j = 2 ^ j * (R_j / R) * T` for the `j`-th Landen circulatory motion
(`0 < R`, `0 < k < 1`). -/
theorem circulatoryPeriod_landenIter {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) (j : ℕ) :
    circulatoryPeriod (landenIterRadius R k j) (landenIterModulus k j) =
      2 ^ j * (landenIterRadius R k j / R) * circulatoryPeriod R k := by
  induction j with
  | zero => simp [hR.ne']
  | succ j ih =>
    have hRj : 0 < landenIterRadius R k j := landenIterRadius_pos hR hk0 hk1 j
    have hkj := landenIterModulus_mem_Ioo hk0 hk1 j
    rw [landenIterRadius_succ, landenIterModulus_succ,
      circulatoryPeriod_div_landenAscModulus hRj hkj.1 hkj.2, ih, pow_succ]
    field_simp [hRj.ne', hR.ne']

/-- Sharp `ℝ` form of the `j`-step Landen circulatory sum (`1 ≤ j`, `0 < R`, `0 < k < 1`): the
`2 ^ j`-term finite sum over `n ∈ [-2 ^ (j - 1), 2 ^ (j - 1))` equals
`circulatoryAscAngle R k t + (2 ^ (j - 1) - 1) * (2 π)`. -/
theorem sum_circulatoryAscAngle_landenIter {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    (∑ n ∈ Finset.Ico (-(2 ^ (j - 1) : ℤ)) (2 ^ (j - 1) : ℤ),
        circulatoryAscAngle (landenIterRadius R k j) (landenIterModulus k j)
          ((landenIterRadius R k j / R) * (t + n * circulatoryPeriod R k))) =
      circulatoryAscAngle R k t + ((2 : ℝ) ^ (j - 1) - 1) * (2 * Real.pi) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction m with
  | zero =>
    simp only [Nat.add_sub_cancel, pow_zero]
    rw [show Finset.Ico (-1 : ℤ) 1 = {-1, 0} by decide, Finset.sum_pair (by decide),
      landenIterRadius_one, landenIterModulus_one]
    have hstep := circulatoryAscAngle_mul_div_landenAscModulus hR hk0 hk1 (((R / k) / R) * t)
    rw [show R / (R / k) * (R / k / R * t) = t by field_simp [hR.ne', hk0.ne']] at hstep
    have hshift : (R / k / R) * (t + (-1 : ℤ) * circulatoryPeriod R k) =
        (R / k / R) * t - circulatoryPeriod (R / k) (landenAscModulus k) / 2 := by
      rw [circulatoryPeriod_div_landenAscModulus hR hk0 hk1]; push_cast; ring
    simp only [Int.cast_zero, zero_mul, add_zero, hshift, sub_self]; linarith
  | succ m ih =>
    specialize ih (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at ih ⊢
    set j := m + 1
    set M : ℤ := 2 ^ m
    have hM_pos : (0 : ℤ) < M := by positivity
    have h2j : (2 ^ j : ℤ) = 2 * M := by simp [j, M, pow_succ']
    set Rj := landenIterRadius R k j; set kj := landenIterModulus k j
    set Rj1 := landenIterRadius R k (j + 1); set kj1 := landenIterModulus k (j + 1)
    set T := circulatoryPeriod R k; set T1 := circulatoryPeriod Rj1 kj1
    have hRj : 0 < Rj := landenIterRadius_pos hR hk0 hk1 j
    have hkj := landenIterModulus_mem_Ioo hk0 hk1 j
    have hRj1 : 0 < Rj1 := landenIterRadius_pos hR hk0 hk1 (j + 1)
    have hkj1 := landenIterModulus_mem_Ioo hk0 hk1 (j + 1)
    have hkj1_sq : kj1 ^ 2 < 1 := landenIterModulus_sq_lt_one hk0 hk1 (j + 1)
    have hT1 : T1 = (4 * M : ℤ) * (Rj1 / R) * T := by
      have h := circulatoryPeriod_landenIter hR hk0 hk1 (j + 1)
      change T1 = 2 ^ (j + 1) * (Rj1 / R) * T at h
      rw [h, show (2 : ℝ) ^ (j + 1) = ((4 * M : ℤ) : ℝ) by simp [j, M, pow_succ']; ring]
    let v : ℤ → ℝ := fun n ↦ (Rj1 / R) * (t + n * T)
    have hterm (n : ℤ) : circulatoryAscAngle Rj kj ((Rj / R) * (t + n * T)) =
        circulatoryAscAngle Rj1 kj1 (v n) + circulatoryAscAngle Rj1 kj1 (v (n - 2 * M)) := by
      have hstep := circulatoryAscAngle_mul_div_landenAscModulus hRj hkj.1 hkj.2 (v n)
      change circulatoryAscAngle Rj kj ((Rj / Rj1) * v n) =
        circulatoryAscAngle Rj1 kj1 (v n) + circulatoryAscAngle Rj1 kj1 (v n - T1 / 2) at hstep
      have hlhs : (Rj / Rj1) * v n = (Rj / R) * (t + n * T) := by
        simp only [v]; field_simp [hRj1.ne', hR.ne']
      have hrhs : v n - T1 / 2 = v (n - 2 * M) := by simp only [v, hT1]; push_cast; ring
      rwa [hlhs, hrhs] at hstep
    have hsum_split :
        (∑ n ∈ Finset.Ico (-M) M, circulatoryAscAngle Rj kj ((Rj / R) * (t + n * T))) =
          (∑ n ∈ Finset.Ico (-M) M, circulatoryAscAngle Rj1 kj1 (v n)) +
            (∑ n ∈ Finset.Ico (-M) M, circulatoryAscAngle Rj1 kj1 (v (n - 2 * M))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ hterm n
    have hsecond_split := sum_Ico_int_split (fun n ↦ circulatoryAscAngle Rj1 kj1 (v (n - 2 * M)))
      (a := -M) (b := 0) (c := M) (by omega) (by omega)
    have hright_reindex : (∑ n ∈ Finset.Ico 0 M, circulatoryAscAngle Rj1 kj1 (v (n - 2 * M))) =
        ∑ n ∈ Finset.Ico (-2 * M) (-M), circulatoryAscAngle Rj1 kj1 (v n) := by
      simpa [sub_eq_add_neg, show 0 + -(2 * M) = -2 * M by ring,
        show M + -(2 * M) = -M by ring] using
        sum_Ico_int_shift (fun n ↦ circulatoryAscAngle Rj1 kj1 (v n)) 0 M (-(2 * M))
    have hleft_shift : (∑ n ∈ Finset.Ico (-M) 0, circulatoryAscAngle Rj1 kj1 (v (n - 2 * M))) =
        (∑ n ∈ Finset.Ico M (2 * M), circulatoryAscAngle Rj1 kj1 (v n)) -
          (M : ℝ) * (2 * Real.pi) := by
      have hper (n : ℤ) : circulatoryAscAngle Rj1 kj1 (v (n - 2 * M)) =
          circulatoryAscAngle Rj1 kj1 (v (n + 2 * M)) - 2 * Real.pi := by
        have hv : v (n + 2 * M) = v (n - 2 * M) + T1 := by simp only [v, hT1]; push_cast; ring
        have hp := circulatoryAscAngle_add_period hRj1 hkj1.1.ne' hkj1_sq (v (n - 2 * M))
        change circulatoryAscAngle Rj1 kj1 (v (n - 2 * M) + T1) = _ at hp
        rw [← hv] at hp; linarith
      have hbij : (∑ n ∈ Finset.Ico (-M) 0, circulatoryAscAngle Rj1 kj1 (v (n + 2 * M))) =
          ∑ n ∈ Finset.Ico M (2 * M), circulatoryAscAngle Rj1 kj1 (v n) := by
        simpa [show -M + 2 * M = M by ring] using
          sum_Ico_int_shift (fun n ↦ circulatoryAscAngle Rj1 kj1 (v n)) (-M) 0 (2 * M)
      have hcard : ((Finset.Ico (-M) 0).card : ℝ) = (M : ℝ) := by
        rw [Int.card_Ico, show (0 - -M).toNat = M.toNat by omega]
        exact_mod_cast Int.toNat_of_nonneg hM_pos.le
      rw [Finset.sum_congr rfl fun n _ ↦ hper n, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hbij, hcard]
    have htotal : (∑ n ∈ Finset.Ico (-(2 * M)) (2 * M), circulatoryAscAngle Rj1 kj1 (v n)) =
        (∑ n ∈ Finset.Ico (-2 * M) (-M), circulatoryAscAngle Rj1 kj1 (v n)) +
          (∑ n ∈ Finset.Ico (-M) M, circulatoryAscAngle Rj1 kj1 (v n)) +
          (∑ n ∈ Finset.Ico M (2 * M), circulatoryAscAngle Rj1 kj1 (v n)) := by
      rw [show -(2 * M) = -2 * M by ring,
        sum_Ico_int_split _ (a := -2 * M) (b := M) (c := 2 * M) (by omega) (by omega),
        sum_Ico_int_split _ (a := -2 * M) (b := -M) (c := M) (by omega) (by omega)]
    have hj_pi : ((2 : ℝ) ^ j - 1) * (2 * Real.pi) =
        ((2 : ℝ) ^ m - 1) * (2 * Real.pi) + (M : ℝ) * (2 * Real.pi) := by
      simp only [j, M, pow_succ']; push_cast; ring
    change (∑ n ∈ Finset.Ico (-M) M, circulatoryAscAngle Rj kj ((Rj / R) * (t + n * T))) = _ at ih
    rw [h2j]
    change (∑ n ∈ Finset.Ico (-(2 * M)) (2 * M), circulatoryAscAngle Rj1 kj1 (v n)) = _
    rw [htotal]; rw [hsum_split, hsecond_split, hright_reindex, hleft_shift] at ih
    linarith [ih, hj_pi]

/-- Modulo `2 π` (`Real.Angle`), Lemaître's `j`-step circulatory decomposition holds verbatim for
every `j ≥ 1` (`0 < R`, `0 < k < 1`). -/
theorem sum_circulatoryAscAngle_landenIter_angle {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    (circulatoryAscAngle R k t : Real.Angle) =
      ∑ n ∈ Finset.Ico (-(2 ^ (j - 1) : ℤ)) (2 ^ (j - 1) : ℤ),
        (circulatoryAscAngle (landenIterRadius R k j) (landenIterModulus k j)
          ((landenIterRadius R k j / R) * (t + n * circulatoryPeriod R k)) : Real.Angle) := by
  simp_rw [← Real.Angle.coe_coeHom]
  rw [← map_sum, Real.Angle.coe_coeHom, sum_circulatoryAscAngle_landenIter hR hk0 hk1 hj t]
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-(2 ^ (j - 1) - 1 : ℤ), by push_cast; ring⟩

/-- Concrete standing-assumption counterexample (`R = 1`, `k = 3 / 5 ∈ (0, 1)`, `j = 2 ≥ 1`,
`t = 0`) showing that on `ℝ` the unshifted `2 ^ j`-term sum differs from `circulatoryAscAngle R k t`
by `2 π ≠ 0`. -/
theorem sum_circulatoryAscAngle_landenIter_two_ne :
    (∑ n ∈ Finset.Ico (-(2 ^ (2 - 1) : ℤ)) (2 ^ (2 - 1) : ℤ),
        circulatoryAscAngle (landenIterRadius 1 (3 / 5) 2) (landenIterModulus (3 / 5) 2)
          ((landenIterRadius 1 (3 / 5) 2 / 1) * (0 + n * circulatoryPeriod 1 (3 / 5)))) ≠
      circulatoryAscAngle 1 (3 / 5) 0 := by
  rw [sum_circulatoryAscAngle_landenIter one_pos (by norm_num) (by norm_num) (by decide) 0]
  intro h; exact Real.pi_ne_zero (by linarith)

/-! ### 3. Step 2: AGM iteration, Gauss's formula, and limit radius `R_∞` -/

/-- Consecutive radius ratio in geometric-over-arithmetic-mean form (`0 < R`, `0 < k < 1`,
`1 ≤ n`): `R_n / R_{n + 1} = √(R_{n - 1} R_n) / ((R_{n - 1} + R_n) / 2)`. -/
theorem landenIterRadius_div_succ_eq_gm_div_am {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    landenIterRadius R k n / landenIterRadius R k (n + 1) =
      √(landenIterRadius R k (n - 1) * landenIterRadius R k n) /
        ((landenIterRadius R k (n - 1) + landenIterRadius R k n) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  set Rm := landenIterRadius R k m; set Rm1 := landenIterRadius R k (m + 1)
  have hRm : 0 < Rm := landenIterRadius_pos hR hk0 hk1 m
  have hRm1 : 0 < Rm1 := landenIterRadius_pos hR hk0 hk1 (m + 1)
  rw [landenIterRadius_div_succ hR hk0 hk1 (m + 1), landenIterModulus_succ, landenAscModulus_def,
    ← landenIterRadius_div_succ hR hk0 hk1 m, Real.sqrt_div hRm.le, Real.sqrt_mul hRm.le]
  change 2 * (√Rm / √Rm1) / (1 + Rm / Rm1) = √Rm * √Rm1 / ((Rm + Rm1) / 2)
  field_simp [hRm1.ne', (Real.sqrt_pos.2 hRm1).ne', show Rm + Rm1 ≠ 0 by linarith]
  rw [Real.sq_sqrt hRm1.le]; ring

/-- Coupled arithmetic-geometric mean pair `(a_n, b_n)` starting at `(R / k, R)`. -/
def landenAgmPair (R k : ℝ) : ℕ → ℝ × ℝ
  | 0 => (R / k, R)
  | n + 1 =>
    (((landenAgmPair R k n).1 + (landenAgmPair R k n).2) / 2,
      √((landenAgmPair R k n).1 * (landenAgmPair R k n).2))

/-- Arithmetic-mean sequence `a_n` from `a_0 = R / k` (`a_{n + 1} = (a_n + b_n) / 2`). -/
def landenAgmA (R k : ℝ) (n : ℕ) : ℝ := (landenAgmPair R k n).1

/-- Geometric-mean sequence `b_n` starting from `b_0 = R` (`b_{n + 1} = √(a_n b_n)`). -/
def landenAgmB (R k : ℝ) (n : ℕ) : ℝ := (landenAgmPair R k n).2

@[simp, grind =] theorem landenAgmA_zero (R k : ℝ) : landenAgmA R k 0 = R / k := rfl
@[simp, grind =] theorem landenAgmB_zero (R k : ℝ) : landenAgmB R k 0 = R := rfl

@[simp, grind =] theorem landenAgmA_succ (R k : ℝ) (n : ℕ) :
    landenAgmA R k (n + 1) = (landenAgmA R k n + landenAgmB R k n) / 2 := rfl

@[simp, grind =] theorem landenAgmB_succ (R k : ℝ) (n : ℕ) :
    landenAgmB R k (n + 1) = √(landenAgmA R k n * landenAgmB R k n) := rfl

/-- Initial AGM ordering `0 < b_0 = R < a_0 = R / k` (`0 < R`, `0 < k < 1`). -/
theorem landenAgmB_zero_lt_landenAgmA_zero {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    landenAgmB R k 0 < landenAgmA R k 0 := by
  rw [landenAgmB_zero, landenAgmA_zero, lt_div_iff₀ hk0]; exact mul_lt_of_lt_one_right hR hk1

private lemma landenAgm_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (n : ℕ) :
    0 < landenAgmA R k n ∧ 0 < landenAgmB R k n := by
  induction n with
  | zero => exact ⟨div_pos hR hk0, hR⟩
  | succ n ih =>
    rw [landenAgmA_succ, landenAgmB_succ]
    exact ⟨by linarith [ih.1, ih.2], Real.sqrt_pos.2 (mul_pos ih.1 ih.2)⟩

theorem landenAgmA_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (n : ℕ) : 0 < landenAgmA R k n :=
  (landenAgm_pos hR hk0 n).1

theorem landenAgmB_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (n : ℕ) : 0 < landenAgmB R k n :=
  (landenAgm_pos hR hk0 n).2

/-- Bridge between `(landenAgmB R k (n + 1), landenAgmA R k (n + 1))` and `NNReal.agmSequences`
(`0 ≤ R`, `0 ≤ k`). -/
theorem landenAgm_succ_eq_agmSequences {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k) (n : ℕ) :
    landenAgmB R k (n + 1) = ((NNReal.agmSequences (R / k).toNNReal R.toNNReal n).1 : ℝ) ∧
      landenAgmA R k (n + 1) = ((NNReal.agmSequences (R / k).toNNReal R.toNNReal n).2 : ℝ) := by
  have hRk : 0 ≤ R / k := div_nonneg hR hk
  induction n with
  | zero => simp [NNReal.agmSequences_zero, Real.coe_toNNReal R hR, Real.coe_toNNReal (R / k) hRk]
  | succ n ih =>
    rw [NNReal.agmSequences_succ', landenAgmB_succ R k (n + 1), landenAgmA_succ R k (n + 1),
      ih.1, ih.2]
    simp [mul_comm, add_comm]

/-- As `n → ∞`, `landenAgmA R k n` converges to `NNReal.agm (R / k).toNNReal R.toNNReal`
(`0 ≤ R`, `0 ≤ k`). -/
theorem tendsto_landenAgmA {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k) :
    Tendsto (landenAgmA R k) atTop (𝓝 (NNReal.agm (R / k).toNNReal R.toNNReal : ℝ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (NNReal.tendsto_coe.2 NNReal.tendsto_agmSequences_snd_agm).congr fun n ↦
    (landenAgm_succ_eq_agmSequences hR hk n).2.symm

/-- As `n → ∞`, `landenAgmB R k n` converges to `NNReal.agm (R / k).toNNReal R.toNNReal`
(`0 ≤ R`, `0 ≤ k`). -/
theorem tendsto_landenAgmB {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k) :
    Tendsto (landenAgmB R k) atTop (𝓝 (NNReal.agm (R / k).toNNReal R.toNNReal : ℝ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (NNReal.tendsto_coe.2 NNReal.tendsto_agmSequences_fst_agm).congr fun n ↦
    (landenAgm_succ_eq_agmSequences hR hk n).1.symm

/-- Gauss's trigonometric elliptic integral formula for the arithmetic-geometric mean (`0 < a₀`,
`0 < b₀`): `π / (2 M(a₀, b₀)) = ∫₀^{π / 2} dφ / √(a₀² cos² φ + b₀² sin² φ)`. -/
theorem pi_div_two_mul_agm_eq_integral {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Real.pi / (2 * (NNReal.agm a₀.toNNReal b₀.toNNReal : ℝ)) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / √(a₀ ^ 2 * Real.cos φ ^ 2 + b₀ ^ 2 * Real.sin φ ^ 2) := by
  have hagm := agmIntegral_eq_pi_div_two_div_agm (a := a₀.toNNReal) (b := b₀.toNNReal)
  rw [Real.coe_toNNReal a₀ ha₀.le, Real.coe_toNNReal b₀ hb₀.le, div_div] at hagm
  rw [← hagm, agmIntegral_def, ← integral_rpow_cos_sq_add_sin_sq_eq_integral_Ioi ha₀.ne' hb₀.ne']
  exact intervalIntegral.integral_congr fun φ _ ↦ by rw [one_div, Real.inv_sqrt_eq_rpow]

/-- Interval integrability of Gauss's trigonometric AGM integrand on `[0, π / 2]` for nonzero
axes. -/
theorem intervalIntegrable_gauss_agm {a₀ b₀ : ℝ} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    IntervalIntegrable (fun φ ↦ 1 / √(a₀ ^ 2 * Real.cos φ ^ 2 + b₀ ^ 2 * Real.sin φ ^ 2))
      volume 0 (Real.pi / 2) :=
  (intervalIntegrable_rpow_cos_sq_add_sin_sq ha₀ hb₀ 0 (Real.pi / 2)).congr fun φ _ ↦ by
    rw [one_div, Real.inv_sqrt_eq_rpow]

/-- At every step `n : ℕ`, `landenIterModulus k n = landenAgmB R k n / landenAgmA R k n` (`0 < R`,
`0 < k`). -/
theorem landenIterModulus_eq_agmB_div_agmA {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (n : ℕ) :
    landenIterModulus k n = landenAgmB R k n / landenAgmA R k n := by
  induction n with
  | zero =>
    rw [landenIterModulus_zero, landenAgmB_zero, landenAgmA_zero]; field_simp [hR.ne', hk0.ne']
  | succ n ih =>
    set a := landenAgmA R k n; set b := landenAgmB R k n
    have ha : 0 < a := landenAgmA_pos hR hk0 n; have hb : 0 < b := landenAgmB_pos hR hk0 n
    rw [landenIterModulus_succ, ih, landenAscModulus_def, landenAgmB_succ, landenAgmA_succ]
    change 2 * √(b / a) / (1 + b / a) = √(a * b) / ((a + b) / 2)
    rw [Real.sqrt_div hb.le, Real.sqrt_mul ha.le]
    field_simp [ha.ne', (Real.sqrt_pos.2 ha).ne', show a + b ≠ 0 by linarith]
    rw [Real.sq_sqrt ha.le]

/-- Step 2 ratio identity `R_n / R_{n + 1} = b_n / a_n` (`0 < R`, `0 < k < 1`). -/
theorem landenIterRadius_div_succ_eq_agm {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (n : ℕ) :
    landenIterRadius R k n / landenIterRadius R k (n + 1) =
      landenAgmB R k n / landenAgmA R k n := by
  rw [landenIterRadius_div_succ hR hk0 hk1 n, landenIterModulus_eq_agmB_div_agmA hR hk0 n]

/-- Telescoping squared-AGM identity `R_n / R_{n + j} = b_n ^ 2 / b_{n + j} ^ 2` (`0 < R`,
`0 < k < 1`). -/
theorem landenIterRadius_div_add_eq_agmB_sq_div {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (n j : ℕ) :
    landenIterRadius R k n / landenIterRadius R k (n + j) =
      landenAgmB R k n ^ 2 / landenAgmB R k (n + j) ^ 2 := by
  induction j with
  | zero => simp [(landenIterRadius_pos hR hk0 hk1 n).ne', (landenAgmB_pos hR hk0 n).ne']
  | succ j ih =>
    have hRnj : landenIterRadius R k (n + j) ≠ 0 := (landenIterRadius_pos hR hk0 hk1 (n + j)).ne'
    have hanj : 0 < landenAgmA R k (n + j) := landenAgmA_pos hR hk0 (n + j)
    have hbnj : 0 < landenAgmB R k (n + j) := landenAgmB_pos hR hk0 (n + j)
    have hstep : landenIterRadius R k (n + j) / landenIterRadius R k (n + j + 1) =
        landenAgmB R k (n + j) ^ 2 / landenAgmB R k (n + j + 1) ^ 2 := by
      rw [landenIterRadius_div_succ_eq_agm hR hk0 hk1 (n + j), landenAgmB_succ,
        Real.sq_sqrt (by positivity)]
      field_simp [hanj.ne', hbnj.ne']
    calc landenIterRadius R k n / landenIterRadius R k (n + (j + 1))
        = (landenIterRadius R k n / landenIterRadius R k (n + j)) *
            (landenIterRadius R k (n + j) / landenIterRadius R k (n + j + 1)) := by
          rw [← Nat.add_assoc]; field_simp [hRnj]
      _ = landenAgmB R k n ^ 2 / landenAgmB R k (n + (j + 1)) ^ 2 := by
          rw [ih, hstep, ← Nat.add_assoc]; field_simp [hbnj.ne']

/-- Specialization `R / R_j = R ^ 2 / b_j ^ 2` at `n = 0` (`0 < R`, `0 < k < 1`). -/
theorem div_landenIterRadius_eq_sq_div_agmB_sq {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (j : ℕ) :
    R / landenIterRadius R k j = R ^ 2 / landenAgmB R k j ^ 2 := by
  simpa using landenIterRadius_div_add_eq_agmB_sq_div hR hk0 hk1 0 j

/-- Explicit formula `R_j = b_j ^ 2 / R` for the `j`-th iterated Landen radius (`0 < R`,
`0 < k < 1`). -/
theorem landenIterRadius_eq_agmB_sq_div {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (j : ℕ) :
    landenIterRadius R k j = landenAgmB R k j ^ 2 / R := by
  have h := div_landenIterRadius_eq_sq_div_agmB_sq hR hk0 hk1 j
  field_simp [hR.ne', (landenIterRadius_pos hR hk0 hk1 j).ne', (landenAgmB_pos hR hk0 j).ne'] at h ⊢
  linarith

/-- Evaluation `π / (2 M(R / k, R)) = (k / R) * K'(k)` (`0 < R`, `0 < k < 1`). -/
theorem pi_div_two_mul_agm_landen_eq {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    Real.pi / (2 * (NNReal.agm (R / k).toNNReal R.toNNReal : ℝ)) =
      (k / R) * legendreK √(1 - k ^ 2) := by
  have hRk : 0 < R / k := div_pos hR hk0
  have hK' := legendreK_eq_pi_div_two_mul_agm (k := √(1 - k ^ 2))
    (by rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  rw [show √(1 - √(1 - k ^ 2) ^ 2) = k by
    rw [Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq hk0.le]] at hK'
  have hmul : NNReal.agm (R / k).toNNReal R.toNNReal =
      (R / k).toNNReal * NNReal.agm 1 k.toNNReal := by
    rw [← NNReal.agm_mul_distrib, mul_one, ← Real.toNNReal_mul hRk.le, div_mul_cancel₀ _ hk0.ne']
  have hagm_pos : (NNReal.agm 1 k.toNNReal : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.2 (NNReal.agm_pos zero_lt_one (Real.toNNReal_pos.2 hk0)).ne'
  rw [hmul, NNReal.coe_mul, Real.coe_toNNReal (R / k) hRk.le, hK']
  field_simp [hR.ne', hk0.ne', hagm_pos]

/-- Limit radius `R_∞ = (π / (2 k K'(k))) ^ 2 * R` of Lemaître's Landen iteration. -/
def landenLimitRadius (R k : ℝ) : ℝ := (Real.pi / (2 * k * legendreK √(1 - k ^ 2))) ^ 2 * R

theorem landenLimitRadius_def (R k : ℝ) :
    landenLimitRadius R k = (Real.pi / (2 * k * legendreK √(1 - k ^ 2))) ^ 2 * R := rfl

/-- For `0 < R` and `0 < k < 1`, `landenLimitRadius R k` is strictly positive. -/
theorem landenLimitRadius_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    0 < landenLimitRadius R k := by
  have hK' := legendreK_compl_pos hk0 hk1; rw [landenLimitRadius_def]; positivity

/-- AGM representation `landenLimitRadius R k = R * (M(R / k, R) / R) ^ 2` (`0 < R`,
`0 < k < 1`). -/
theorem landenLimitRadius_eq_agm {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    landenLimitRadius R k = R * ((NNReal.agm (R / k).toNNReal R.toNNReal : ℝ) / R) ^ 2 := by
  have hK' : legendreK √(1 - k ^ 2) ≠ 0 := (legendreK_compl_pos hk0 hk1).ne'
  have hagm_ne : (NNReal.agm (R / k).toNNReal R.toNNReal : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.2
      (NNReal.agm_pos (Real.toNNReal_pos.2 (div_pos hR hk0)) (Real.toNNReal_pos.2 hR)).ne'
  have h := pi_div_two_mul_agm_landen_eq hR hk0 hk1
  have hM : (NNReal.agm (R / k).toNNReal R.toNNReal : ℝ) / R =
      Real.pi / (2 * k * legendreK √(1 - k ^ 2)) := by
    field_simp [hR.ne', hk0.ne', hK', hagm_ne] at h ⊢; linarith
  rw [hM, landenLimitRadius_def, mul_comm]

/-- Convergence `lim_{j → ∞} R_j = R_∞` of the iterated Landen radii (`0 < R`, `0 < k < 1`). -/
theorem tendsto_landenIterRadius {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    Tendsto (landenIterRadius R k) atTop (𝓝 (landenLimitRadius R k)) := by
  have hsq := ((tendsto_landenAgmB hR.le hk0.le).pow 2).div_const R
  rw [show (NNReal.agm (R / k).toNNReal R.toNNReal : ℝ) ^ 2 / R = landenLimitRadius R k by
    rw [landenLimitRadius_eq_agm hR hk0 hk1]; field_simp [hR.ne']] at hsq
  exact hsq.congr fun j ↦ (landenIterRadius_eq_agmB_sq_div hR hk0 hk1 j).symm

/-! ### 4. Step 3: Separatrix limit, divergence, and modulo-`2π` regularization -/

/-- Ascending-vertical positive-velocity separatrix motion `θ_∞(t) = 4 arctan(e^{t / √R})`. -/
def separatrixAscAngle (R t : ℝ) : ℝ := 4 * Real.arctan (Real.exp (t / √R))

theorem separatrixAscAngle_def (R t : ℝ) :
    separatrixAscAngle R t = 4 * Real.arctan (Real.exp (t / √R)) := rfl

/-- `separatrixAscAngle R t` equals `π + separatrixPos R t`. -/
theorem separatrixAscAngle_eq_pi_add_separatrixPos (R t : ℝ) :
    separatrixAscAngle R t = Real.pi + separatrixPos R t := by
  rw [separatrixAscAngle_def, separatrixPos_def]; ring

@[simp, grind =] theorem separatrixAscAngle_zero (R : ℝ) : separatrixAscAngle R 0 = Real.pi := by
  rw [separatrixAscAngle_eq_pi_add_separatrixPos, separatrixPos_zero, add_zero]

/-- For `0 < R`, `deriv (separatrixAscAngle R) 0` is strictly positive (`= 2 / √R > 0`). -/
theorem deriv_separatrixAscAngle_zero_pos {R : ℝ} (hR : 0 < R) :
    0 < deriv (separatrixAscAngle R) 0 := by
  have hd : HasDerivAt (separatrixAscAngle R) (2 / (√R * Real.cosh (0 / √R))) 0 :=
    ((hasDerivAt_separatrixPos R 0).const_add Real.pi).congr_of_eventuallyEq
      (.of_forall fun t ↦ separatrixAscAngle_eq_pi_add_separatrixPos R t)
  rw [hd.deriv, zero_div, Real.cosh_zero, mul_one]
  exact div_pos two_pos (Real.sqrt_pos.2 hR)

/-- As `j → ∞`, the iterated ascending Landen modulus `k_j` converges to `1` (`0 < k < 1`). -/
theorem tendsto_landenIterModulus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Tendsto (landenIterModulus k) atTop (𝓝 1) := by
  have hR := tendsto_landenIterRadius one_pos hk0 hk1
  have hlim_ne : landenLimitRadius 1 k ≠ 0 := (landenLimitRadius_pos one_pos hk0 hk1).ne'
  have hdiv := hR.div ((tendsto_add_atTop_iff_nat 1).2 hR) hlim_ne
  rw [div_self hlim_ne] at hdiv
  exact hdiv.congr fun j ↦ landenIterRadius_div_succ one_pos hk0 hk1 j

private lemma pi_add_two_mul_arcsin_tanh (x : ℝ) :
    Real.pi + 2 * Real.arcsin (Real.tanh x) = 4 * Real.arctan (Real.exp x) := by
  set θ := Real.arctan (Real.exp x)
  have hθ0 : 0 < θ := Real.arctan_pos.2 (Real.exp_pos x)
  have hθ1 : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hsin : Real.sin (2 * θ - Real.pi / 2) = Real.tanh x := by
    rw [Real.sin_sub_pi_div_two, Real.cos_two_mul, Real.cos_sq_arctan,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [(Real.exp_pos x).ne', show 1 + Real.exp x ^ 2 ≠ 0 by positivity]; ring
  rw [show Real.arcsin (Real.tanh x) = 2 * θ - Real.pi / 2 by
    rw [← hsin]; exact Real.arcsin_sin (by linarith) (by linarith)]; ring

/-- Pointwise convergence `lim_{j → ∞} θ_j(t) = 4 arctan(e^{t / √R_∞})` of the `j`-th Landen
circulatory motion to the ascending-vertical separatrix motion (`0 < R`, `0 < k < 1`). -/
theorem tendsto_circulatoryAscAngle_landenIter {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (t : ℝ) :
    Tendsto (fun j ↦ circulatoryAscAngle (landenIterRadius R k j) (landenIterModulus k j) t)
      atTop (𝓝 (4 * Real.arctan (Real.exp (t / √(landenLimitRadius R k))))) := by
  set R_inf := landenLimitRadius R k
  have hR_inf_sqrt : √R_inf ≠ 0 := (Real.sqrt_pos.2 (landenLimitRadius_pos hR hk0 hk1)).ne'
  set u_inf := t / √R_inf
  let u : ℕ → ℝ := fun j ↦ t / (landenIterModulus k j * √(landenIterRadius R k j))
  have hk_tend : Tendsto (landenIterModulus k) atTop (𝓝 1) := tendsto_landenIterModulus hk0 hk1
  have hk_lt1 : Tendsto (landenIterModulus k) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_tend
      (Eventually.of_forall fun j ↦ landenIterModulus_lt_one hk0 hk1 j)
  have hu_tend : Tendsto u atTop (𝓝 u_inf) := by
    have hdenom := hk_tend.mul (tendsto_landenIterRadius hR hk0 hk1).sqrt
    rw [one_mul] at hdenom; exact tendsto_const_nhds.div hdenom hR_inf_sqrt
  have ham_fixed : Tendsto (fun j ↦ jacobiAm (landenIterModulus k j) u_inf) atTop
      (𝓝 (Real.arcsin (Real.tanh u_inf))) := (tendsto_jacobiAm_nhdsLT_one u_inf).comp hk_lt1
  have ham_tend : Tendsto (fun j ↦ jacobiAm (landenIterModulus k j) (u j)) atTop
      (𝓝 (Real.arcsin (Real.tanh u_inf))) := by
    have hbound (j : ℕ) : dist (jacobiAm (landenIterModulus k j) (u j))
        (Real.arcsin (Real.tanh u_inf)) ≤ dist (u j) u_inf +
          dist (jacobiAm (landenIterModulus k j) u_inf) (Real.arcsin (Real.tanh u_inf)) :=
      (dist_triangle _ (jacobiAm (landenIterModulus k j) u_inf) _).trans <| add_le_add_left
        (by simpa using (lipschitzWith_jacobiAm (landenIterModulus k j)).dist_le_mul (u j) u_inf) _
    have hsum0 : Tendsto (fun j ↦ dist (u j) u_inf +
        dist (jacobiAm (landenIterModulus k j) u_inf) (Real.arcsin (Real.tanh u_inf)))
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 hu_tend).add
        (tendsto_iff_dist_tendsto_zero.1 ham_fixed)
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hbound hsum0)
  have hθ := (ham_tend.const_mul 2).const_add Real.pi
  rw [pi_add_two_mul_arcsin_tanh u_inf] at hθ
  exact hθ.congr fun j ↦ by rw [circulatoryAscAngle_def, circulatoryMotion_def]

/-- Algebraic rewrite `(R_∞ / R) * s / √R_∞ = π / (2 k K'(k) √R) * s` (`0 < R`, `0 < k < 1`). -/
theorem separatrix_limit_exponent_eq {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) (s : ℝ) :
    (landenLimitRadius R k / R) * s / √(landenLimitRadius R k) =
      Real.pi / (2 * k * legendreK √(1 - k ^ 2) * √R) * s := by
  have hK' : 0 < legendreK √(1 - k ^ 2) := legendreK_compl_pos hk0 hk1
  have hR_sqrt : 0 < √R := Real.sqrt_pos.2 hR
  have hc_pos : 0 < Real.pi / (2 * k * legendreK √(1 - k ^ 2)) := by positivity
  rw [landenLimitRadius_def, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
  field_simp [hR.ne', hR_sqrt.ne', hk0.ne', hK'.ne', Real.pi_ne_zero]

/-- Non-summability (divergence) of the unregularized formal bilateral series
`∑_{n ∈ ℤ} 4 arctan(exp(π / (2 k K'(k) √R) * (t + n T)))` (`0 < R`, `0 < k < 1`). -/
theorem not_summable_formal_separatrix_series {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (t : ℝ) :
    ¬ Summable (fun n : ℤ ↦ 4 * Real.arctan
        (Real.exp (Real.pi / (2 * k * legendreK √(1 - k ^ 2) * √R) *
          (t + n * circulatoryPeriod R k)))) := by
  intro hsum
  have htend0 := (hsum.comp_injective Nat.cast_injective).tendsto_atTop_zero
  have hK' : 0 < legendreK √(1 - k ^ 2) := legendreK_compl_pos hk0 hk1
  have hc : 0 < Real.pi / (2 * k * legendreK √(1 - k ^ 2) * √R) := by positivity
  have hlin : Tendsto (fun n : ℕ ↦ t + (n : ℝ) * circulatoryPeriod R k) atTop atTop :=
    tendsto_atTop_add_const_left atTop t
      (tendsto_natCast_atTop_atTop.atTop_mul_const (circulatoryPeriod_pos hR hk0 hk1))
  have hev_ge : ∀ᶠ n : ℕ in atTop, Real.pi ≤ 4 * Real.arctan
      (Real.exp (Real.pi / (2 * k * legendreK √(1 - k ^ 2) * √R) *
        (t + (n : ℤ) * circulatoryPeriod R k))) := by
    filter_upwards [hlin.eventually_ge_atTop 0] with n hn
    simp only [Int.cast_natCast]
    have hatan_ge : Real.pi / 4 ≤ Real.arctan
        (Real.exp (Real.pi / (2 * k * legendreK √(1 - k ^ 2) * √R) *
          (t + (n : ℝ) * circulatoryPeriod R k))) := by
      rw [← Real.arctan_one]
      exact Real.arctan_le_arctan_iff.2 (Real.one_le_exp (mul_nonneg hc.le hn))
    linarith
  linarith [ge_of_tendsto htend0 hev_ge, Real.pi_pos]

/-- Complementary-angle identity `4 arctan(1 / x) = 2 π - 4 arctan x` for `0 < x`. -/
theorem four_mul_arctan_one_div {x : ℝ} (hx : 0 < x) :
    4 * Real.arctan (1 / x) = 2 * Real.pi - 4 * Real.arctan x := by
  rw [one_div, Real.arctan_inv_of_pos hx]; ring

private lemma ellipticNome_compl_rpow_eq_exp {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (r : ℝ) :
    ellipticNome (complementaryModulus k) ^ r =
      Real.exp (-r * Real.pi * legendreK k / legendreK √(1 - k ^ 2)) := by
  rw [Real.rpow_def_of_pos (ellipticNome_pos _), ellipticNome_def,
    complementaryModulus_complementaryModulus hk0.le hk1.le, Real.log_exp, complementaryModulus_def]
  congr 1; ring

/-- At `t - T / 2`, the nonpositive-index term `-(n : ℤ)` (`n : ℕ`) of the formal bilateral
separatrix series equals `4 arctan(q' ^ (n + 1 / 2) * exp(π t / (2 k K'(k) √R)))` (`0 < R`,
`0 < k < 1`). -/
theorem formal_separatrix_term_neg_nat {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (t : ℝ) (n : ℕ) :
    4 * Real.arctan (Real.exp (Real.pi / (2 * k * legendreK √(1 - k ^ 2) * √R) *
        (t - circulatoryPeriod R k / 2 + (-(n : ℤ)) * circulatoryPeriod R k))) =
      4 * Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
        Real.exp (Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))) := by
  rw [ellipticNome_compl_rpow_eq_exp hk0 hk1, ← Real.exp_add, circulatoryPeriod_def]
  congr 3; push_cast
  field_simp [hk0.ne', (legendreK_compl_pos hk0 hk1).ne', (Real.sqrt_pos.2 hR).ne']; ring

/-- At `t - T / 2`, the positive-index term `(n : ℤ) + 1` (`n : ℕ`) of the formal bilateral
separatrix series equals `4 arctan(q' ^ (-(n + 1 / 2)) * exp(π t / (2 k K'(k) √R)))` (`0 < R`,
`0 < k < 1`). -/
theorem formal_separatrix_term_pos_nat {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (t : ℝ) (n : ℕ) :
    4 * Real.arctan (Real.exp (Real.pi / (2 * k * legendreK √(1 - k ^ 2) * √R) *
        (t - circulatoryPeriod R k / 2 + ((n : ℤ) + 1) * circulatoryPeriod R k))) =
      4 * Real.arctan (ellipticNome (complementaryModulus k) ^ (-((n : ℝ) + 1 / 2)) *
        Real.exp (Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))) := by
  rw [ellipticNome_compl_rpow_eq_exp hk0 hk1, ← Real.exp_add, circulatoryPeriod_def]
  congr 3; push_cast
  field_simp [hk0.ne', (legendreK_compl_pos hk0 hk1).ne', (Real.sqrt_pos.2 hR).ne']; ring

/-- Exact `2 π`-shift identity recomputing `4 arctan(q' ^ (-(n + 1 / 2)) * e^u)` as
`2 π - 4 arctan(q' ^ (n + 1 / 2) * e^{-u})`. -/
theorem arctan_nome_inv_term_eq_two_pi_sub (R k t : ℝ) (n : ℕ) :
    4 * Real.arctan (ellipticNome (complementaryModulus k) ^ (-((n : ℝ) + 1 / 2)) *
        Real.exp (Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))) =
      2 * Real.pi - 4 * Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
        Real.exp (-Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))) := by
  set q' := ellipticNome (complementaryModulus k)
  set u := Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R)
  have hq' : 0 < q' := ellipticNome_pos _
  have hx : 0 < q' ^ ((n : ℝ) + 1 / 2) * Real.exp (-u) :=
    mul_pos (Real.rpow_pos_of_pos hq' _) (Real.exp_pos _)
  have hinv : q' ^ (-((n : ℝ) + 1 / 2)) * Real.exp u =
      1 / (q' ^ ((n : ℝ) + 1 / 2) * Real.exp (-u)) := by
    rw [Real.rpow_neg hq'.le, Real.exp_neg]
    field_simp [(Real.rpow_pos_of_pos hq' _).ne', (Real.exp_pos u).ne']
  rw [show -Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R) = -u by simp only [u]; ring,
    hinv, four_mul_arctan_one_div hx]

/-- Modulo `2 π` (`Real.Angle`), each positive-index term coincides with
`-4 arctan(q' ^ (n + 1 / 2) * exp(-π t / (2 k K'(k) √R)))`. -/
theorem arctan_nome_inv_term_angle_eq (R k t : ℝ) (n : ℕ) :
    ((4 * Real.arctan (ellipticNome (complementaryModulus k) ^ (-((n : ℝ) + 1 / 2)) *
        Real.exp (Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))) : ℝ) : Real.Angle) =
      -((4 * Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))) : ℝ) : Real.Angle) := by
  rw [arctan_nome_inv_term_eq_two_pi_sub, Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub]

private lemma summable_arctan_rpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℝ}
    (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℕ ↦ Real.arctan (q ^ (a * (n : ℝ) + b) * c)) := by
  have hqa0 : 0 < q ^ a := Real.rpow_pos_of_pos hq0 a
  have hqa1 : q ^ a < 1 := Real.rpow_lt_one hq0.le hq1 ha
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hqa0.le hqa1).mul_left (q ^ b * |c|)) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  calc |Real.arctan (q ^ (a * (n : ℝ) + b) * c)|
      ≤ |q ^ (a * (n : ℝ) + b) * c| := Real.abs_arctan_le_abs
    _ = (q ^ b * |c|) * (q ^ a) ^ n := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq0 _), Real.rpow_add hq0,
        Real.rpow_mul hq0.le, Real.rpow_natCast]; ring

/-- Summability of the regularized circulatory arctangent series over `ℕ` for `0 < k < 1`. -/
theorem summable_circulatory_arctan_series {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (R t : ℝ) :
    Summable (fun n : ℕ ↦ 4 *
      (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
          Real.exp (Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))) -
        Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R))))) := by
  have hq0 : 0 < ellipticNome (complementaryModulus k) := ellipticNome_pos _
  have hq1 : ellipticNome (complementaryModulus k) < 1 :=
    ellipticNome_lt_one (complementaryModulus_pos (by nlinarith))
      (complementaryModulus_lt_one hk0.ne')
  have hs1 := summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2)
    (Real.exp (Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R)))
  have hs2 := summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2)
    (Real.exp (-Real.pi * t / (2 * k * legendreK √(1 - k ^ 2) * √R)))
  simpa only [one_mul] using (hs1.sub hs2).mul_left 4

/-! ### 5. Step 4: Opposite-direction circulatory difference yielding oscillatory motion -/

/-- Exact real identity expressing `oscillatoryAscAngle (k * R₁) k t` (`k = landenDescModulus k₁`)
as the difference of two opposite-direction circulatory motions shifted by half a period
(`0 < R₁`, `0 < k₁ < 1`). -/
theorem circulatoryAscAngle_sub_half_period_eq_oscillatoryAscAngle {R₁ k₁ : ℝ} (hR₁ : 0 < R₁)
    (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1) (t : ℝ) :
    circulatoryAscAngle R₁ k₁ t - circulatoryAscAngle R₁ k₁ (t - k₁ * legendreK k₁ * √R₁) =
      oscillatoryAscAngle (landenDescModulus k₁ * R₁) (landenDescModulus k₁) t := by
  have hk₁_sq : k₁ ^ 2 < 1 := by nlinarith
  have hR₁0 : √R₁ ≠ 0 := (Real.sqrt_pos.2 hR₁).ne'
  have hp : 0 < 1 + complementaryModulus k₁ := by linarith [complementaryModulus_nonneg k₁]
  set u := t / (k₁ * √R₁)
  have hshift : (t - k₁ * legendreK k₁ * √R₁) / (k₁ * √R₁) = u - legendreK k₁ := by
    simp only [u]; field_simp [hk₁0.ne', hR₁0]
  have harg : t / √(landenDescModulus k₁ * R₁) = (1 + complementaryModulus k₁) * u := by
    rw [Real.sqrt_mul (landenDescModulus_nonneg k₁), sqrt_landenDescModulus hk₁0.le hk₁_sq.le]
    simp only [u]; field_simp [hk₁0.ne', hR₁0, hp.ne']
  rw [circulatoryAscAngle_def, circulatoryAscAngle_def, oscillatoryAscAngle_def,
    circulatoryMotion_def, circulatoryMotion_def, oscillatoryMotion_def, hshift, harg,
    arcsin_landenDescModulus_mul_jacobiSn hk₁_sq u]; ring

/-- Unexpanded Landen half-angle cosine formula for `θ₁(t) - θ₁(t - k₁ K(k₁) √R₁)` (`0 < R₁`,
`0 < k₁ < 1`). -/
theorem cos_half_circulatoryAscAngle_sub_eq_neg_div_mul_jacobiSn {R₁ k₁ : ℝ} (hR₁ : 0 < R₁)
    (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1) (t : ℝ) :
    Real.cos ((circulatoryAscAngle R₁ k₁ t -
        circulatoryAscAngle R₁ k₁ (t - k₁ * legendreK k₁ * √R₁)) / 2) =
      -((1 - complementaryModulus k₁) / (1 + complementaryModulus k₁)) *
        jacobiSn ((1 - complementaryModulus k₁) / (1 + complementaryModulus k₁))
          ((1 + complementaryModulus k₁) * t / (k₁ * √R₁)) := by
  have hk₁_sq : k₁ ^ 2 < 1 := by nlinarith
  have hp : 0 < 1 + complementaryModulus k₁ := by linarith [complementaryModulus_nonneg k₁]
  have hk_abs : |landenDescModulus k₁| ≤ 1 :=
    (abs_of_nonneg (landenDescModulus_nonneg k₁)).trans_le (landenDescModulus_le_one k₁)
  have harg : t / √(landenDescModulus k₁ * R₁) =
      (1 + complementaryModulus k₁) * t / (k₁ * √R₁) := by
    rw [Real.sqrt_mul (landenDescModulus_nonneg k₁), sqrt_landenDescModulus hk₁0.le hk₁_sq.le]
    field_simp [hk₁0.ne', (Real.sqrt_pos.2 hR₁).ne', hp.ne']
  rw [circulatoryAscAngle_sub_half_period_eq_oscillatoryAscAngle hR₁ hk₁0 hk₁1 t,
    cos_half_oscillatoryAscAngle hk_abs, harg, ← landenDescModulus_def]

/-- Half-angle cosine formula `cos((θ₁(t) - θ₁(t - k₁ K(k₁) √R₁)) / 2) = -k sn(t / √R, k)` with
`k = landenDescModulus k₁` and `R = k R₁` (`0 < R₁`, `0 < k₁ < 1`). -/
theorem cos_half_circulatoryAscAngle_sub_eq_neg_jacobiSn {R₁ k₁ : ℝ} (hR₁ : 0 < R₁)
    (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1) (t : ℝ) :
    Real.cos ((circulatoryAscAngle R₁ k₁ t -
        circulatoryAscAngle R₁ k₁ (t - k₁ * legendreK k₁ * √R₁)) / 2) =
      -landenDescModulus k₁ *
        jacobiSn (landenDescModulus k₁) (t / √(landenDescModulus k₁ * R₁)) := by
  have hk_abs : |landenDescModulus k₁| ≤ 1 :=
    (abs_of_nonneg (landenDescModulus_nonneg k₁)).trans_le (landenDescModulus_le_one k₁)
  rw [circulatoryAscAngle_sub_half_period_eq_oscillatoryAscAngle hR₁ hk₁0 hk₁1 t,
    cos_half_oscillatoryAscAngle hk_abs]

/-- Equality of periods `T₁ = T` between `circulatoryPeriod R₁ k₁` and
`oscillatoryPeriod (k * R₁) k` for `k = landenDescModulus k₁` (`0 < k₁ < 1`). -/
theorem circulatoryPeriod_eq_oscillatoryPeriod_landenDesc {k₁ : ℝ} (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1)
    (R₁ : ℝ) :
    circulatoryPeriod R₁ k₁ =
      oscillatoryPeriod (landenDescModulus k₁ * R₁) (landenDescModulus k₁) := by
  have hk₁_sq : k₁ ^ 2 < 1 := by nlinarith
  have hp : 1 + complementaryModulus k₁ ≠ 0 := by linarith [complementaryModulus_nonneg k₁]
  rw [circulatoryPeriod_def, oscillatoryPeriod_def, legendreK_landenDescModulus hk₁_sq,
    Real.sqrt_mul (landenDescModulus_nonneg k₁), sqrt_landenDescModulus hk₁0.le hk₁_sq.le]
  field_simp [hp]; ring

/-- Complementary quarter-period Landen relation `K'(k) = (1 + k'₁) K'(k₁)` for
`k = landenDescModulus k₁` (`k₁ ≠ 0`). -/
theorem legendreK_compl_landenDescModulus {k₁ : ℝ} (hk₁0 : k₁ ≠ 0) :
    legendreK (complementaryModulus (landenDescModulus k₁)) =
      (1 + complementaryModulus k₁) * legendreK (complementaryModulus k₁) :=
  legendreK_complementaryModulus_landenDescModulus hk₁0

/-- Complementary period scaling `2 k₁ K'(k₁) √R₁ = 2 K'(k) √(k R₁)` for
`k = landenDescModulus k₁` (`0 < k₁ < 1`). -/
theorem two_mul_legendreK_compl_sqrt_landenDesc {k₁ : ℝ} (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1)
    (R₁ : ℝ) :
    2 * k₁ * legendreK (complementaryModulus k₁) * √R₁ =
      2 * legendreK (complementaryModulus (landenDescModulus k₁)) *
        √(landenDescModulus k₁ * R₁) := by
  have hk₁_sq : k₁ ^ 2 < 1 := by nlinarith
  have hp : 1 + complementaryModulus k₁ ≠ 0 := by linarith [complementaryModulus_nonneg k₁]
  rw [legendreK_complementaryModulus_landenDescModulus hk₁0.ne',
    Real.sqrt_mul (landenDescModulus_nonneg k₁), sqrt_landenDescModulus hk₁0.le hk₁_sq.le]
  field_simp [hp]

/-- Complementary nome squaring `q'₁ = q' ^ 2` for `k = landenDescModulus k₁` (`0 < k₁ < 1`). -/
theorem ellipticNome_compl_eq_sq_landenDesc {k₁ : ℝ} (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1) :
    ellipticNome (complementaryModulus k₁) =
      ellipticNome (complementaryModulus (landenDescModulus k₁)) ^ 2 :=
  ellipticNome_complementaryModulus_eq_sq hk₁0 hk₁1

/-- Quarter-period shifted oscillatory angle expressed as a difference of two half-period shifted
circulatory angles at `t ± T₁ / 4` (`0 < R₁`, `0 < k₁ < 1`). -/
theorem oscillatoryAscAngle_sub_quarter_period_eq_sub_circulatoryAscAngle {R₁ k₁ : ℝ}
    (hR₁ : 0 < R₁) (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1) (t : ℝ) :
    let k := landenDescModulus k₁
    let R := k * R₁
    let T₁ := circulatoryPeriod R₁ k₁
    oscillatoryAscAngle R k (t - oscillatoryPeriod R k / 4) =
      circulatoryAscAngle R₁ k₁ (t + T₁ / 4 - T₁ / 2) -
        circulatoryAscAngle R₁ k₁ (t - T₁ / 4 - T₁ / 2) := by
  intro k R T₁
  have hT : oscillatoryPeriod R k = T₁ :=
    (circulatoryPeriod_eq_oscillatoryPeriod_landenDesc hk₁0 hk₁1 R₁).symm
  have hdiff := circulatoryAscAngle_sub_half_period_eq_oscillatoryAscAngle hR₁ hk₁0 hk₁1
    (t + T₁ / 4 - T₁ / 2)
  change circulatoryAscAngle R₁ k₁ (t + T₁ / 4 - T₁ / 2) -
    circulatoryAscAngle R₁ k₁ (t + T₁ / 4 - T₁ / 2 - k₁ * legendreK k₁ * √R₁) =
    oscillatoryAscAngle R k (t + T₁ / 4 - T₁ / 2) at hdiff
  rw [show t - oscillatoryPeriod R k / 4 = t + T₁ / 4 - T₁ / 2 by rw [hT]; ring, ← hdiff,
    show t + T₁ / 4 - T₁ / 2 - k₁ * legendreK k₁ * √R₁ = t - T₁ / 4 - T₁ / 2 by
      rw [← circulatoryPeriod_div_two R₁ k₁]; ring]

private lemma rpow_sq_mul_exp_shift {q : ℝ} (hq0 : 0 < q) (a u δ s : ℝ)
    (hδ : Real.exp δ = q ^ s) :
    (q ^ 2) ^ a * Real.exp (u + δ) = q ^ (2 * a + s) * Real.exp u := by
  rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq0.le, Nat.cast_ofNat, Real.exp_add, hδ,
    mul_comm (Real.exp u), ← mul_assoc, ← Real.rpow_add hq0]

/-- Infinite-series Step 4 rearrangement (`0 < R₁`, `0 < k₁ < 1`): subtracting the circulatory
arctangent `q'₁`-series at `t - T₁ / 4` from that at `t + T₁ / 4` yields the alternating `q'`-series
of Lemaître's generalized elegantissima for `k = landenDescModulus k₁` and `R = k * R₁`. -/
theorem tsum_circulatory_sub_eq_tsum_oscillatory_landenDesc {R₁ k₁ : ℝ} (hR₁ : 0 < R₁)
    (hk₁0 : 0 < k₁) (hk₁1 : k₁ < 1) (t : ℝ) :
    let k := landenDescModulus k₁
    let R := k * R₁
    let T₁ := circulatoryPeriod R₁ k₁
    let q'₁ := ellipticNome (complementaryModulus k₁)
    let q' := ellipticNome (complementaryModulus k)
    let K'₁ := legendreK (complementaryModulus k₁)
    let K' := legendreK (complementaryModulus k)
    (∑' n : ℕ, 4 * (Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * (t + T₁ / 4) / (2 * k₁ * K'₁ * √R₁))) -
          Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * (t + T₁ / 4) / (2 * k₁ * K'₁ * √R₁))))) -
      (∑' n : ℕ, 4 * (Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * (t - T₁ / 4) / (2 * k₁ * K'₁ * √R₁))) -
          Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * (t - T₁ / 4) / (2 * k₁ * K'₁ * √R₁))))) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
        (Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp (Real.pi * t / (2 * K' * √R))) +
          Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp (-Real.pi * t / (2 * K' * √R)))) := by
  intro k R T₁ q'₁ q' K'₁ K'
  have hk_mem := landenDescModulus_mem_Ioo hk₁0 hk₁1
  have hR_sqrt : √R ≠ 0 := (Real.sqrt_pos.2 (mul_pos hk_mem.1 hR₁)).ne'
  have hc_pos : 0 < complementaryModulus k :=
    complementaryModulus_pos (landenDescModulus_sq_lt_one (by nlinarith))
  have hq'0 : 0 < q' := ellipticNome_pos _
  have hq'1 : q' < 1 := ellipticNome_lt_one hc_pos (complementaryModulus_lt_one hk_mem.1.ne')
  have hK' : K' ≠ 0 := (legendreK_pos (complementaryModulus_sq_lt_one hk_mem.1.ne')).ne'
  have hdenom : 2 * k₁ * K'₁ * √R₁ = 2 * K' * √R :=
    two_mul_legendreK_compl_sqrt_landenDesc hk₁0 hk₁1 R₁
  have hT₁_eq : T₁ / 4 = legendreK k * √R := by
    have h := circulatoryPeriod_eq_oscillatoryPeriod_landenDesc hk₁0 hk₁1 R₁
    change T₁ = oscillatoryPeriod R k at h; rw [h, oscillatoryPeriod_def]; ring
  have hq'₁_eq : q'₁ = q' ^ 2 := ellipticNome_compl_eq_sq_landenDesc hk₁0 hk₁1
  set δ := Real.pi * legendreK k / (2 * K')
  have hδ_eq : Real.pi * (T₁ / 4) / (2 * K' * √R) = δ := by
    simp only [δ]; rw [hT₁_eq]; field_simp [hK', hR_sqrt]
  have hexp_neg : Real.exp (-δ) = q' ^ (1 / 2 : ℝ) := by
    have h := ellipticNome_compl_rpow_eq_exp hk_mem.1 hk_mem.2 (1 / 2)
    rw [← complementaryModulus_def] at h; rw [h]; congr 1; simp only [δ]; ring
  have hexp_pos : Real.exp δ = q' ^ (-(1 / 2 : ℝ)) := by
    have h := ellipticNome_compl_rpow_eq_exp hk_mem.1 hk_mem.2 (-(1 / 2))
    rw [← complementaryModulus_def] at h; rw [h]; congr 1; simp only [δ]; ring
  set u := Real.pi * t / (2 * K' * √R)
  have hu_neg : -Real.pi * t / (2 * K' * √R) = -u := by simp only [u]; ring
  let g : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * 4 *
    (Real.arctan (q' ^ ((m : ℝ) + 1 / 2) * Real.exp u) +
      Real.arctan (q' ^ ((m : ℝ) + 1 / 2) * Real.exp (-u)))
  have h_even (n : ℕ) : g (2 * n) = 4 *
      (Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
          Real.exp (Real.pi * (t + T₁ / 4) / (2 * k₁ * K'₁ * √R₁))) +
        Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * (t - T₁ / 4) / (2 * k₁ * K'₁ * √R₁)))) := by
    have he1 : q'₁ ^ ((n : ℝ) + 1 / 2) * Real.exp (Real.pi * (t + T₁ / 4) / (2 * k₁ * K'₁ * √R₁)) =
        q' ^ (((2 * n : ℕ) : ℝ) + 1 / 2) * Real.exp u := by
      rw [hq'₁_eq, hdenom, show Real.pi * (t + T₁ / 4) / (2 * K' * √R) = u + δ by
        rw [← hδ_eq]; simp only [u]; ring, rpow_sq_mul_exp_shift hq'0 _ _ _ _ hexp_pos]
      congr 2; push_cast; ring
    have he2 : q'₁ ^ ((n : ℝ) + 1 / 2) * Real.exp (-Real.pi * (t - T₁ / 4) / (2 * k₁ * K'₁ * √R₁)) =
        q' ^ (((2 * n : ℕ) : ℝ) + 1 / 2) * Real.exp (-u) := by
      rw [hq'₁_eq, hdenom, show -Real.pi * (t - T₁ / 4) / (2 * K' * √R) = -u + δ by
        rw [← hδ_eq]; simp only [u]; ring, rpow_sq_mul_exp_shift hq'0 _ _ _ _ hexp_pos]
      congr 2; push_cast; ring
    have hp1 : (-1 : ℝ) ^ (2 * n) = 1 := Even.neg_one_pow ⟨n, by ring⟩
    simp only [g, hp1, one_mul, he1, he2]
  have h_odd (n : ℕ) : g (2 * n + 1) = -4 *
      (Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * (t + T₁ / 4) / (2 * k₁ * K'₁ * √R₁))) +
        Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) *
          Real.exp (Real.pi * (t - T₁ / 4) / (2 * k₁ * K'₁ * √R₁)))) := by
    have ho1 : q'₁ ^ ((n : ℝ) + 1 / 2) * Real.exp (Real.pi * (t - T₁ / 4) / (2 * k₁ * K'₁ * √R₁)) =
        q' ^ (((2 * n + 1 : ℕ) : ℝ) + 1 / 2) * Real.exp u := by
      rw [hq'₁_eq, hdenom, show Real.pi * (t - T₁ / 4) / (2 * K' * √R) = u + (-δ) by
        rw [← hδ_eq]; simp only [u]; ring, rpow_sq_mul_exp_shift hq'0 _ _ _ _ hexp_neg]
      congr 2; push_cast; ring
    have ho2 : q'₁ ^ ((n : ℝ) + 1 / 2) * Real.exp (-Real.pi * (t + T₁ / 4) / (2 * k₁ * K'₁ * √R₁)) =
        q' ^ (((2 * n + 1 : ℕ) : ℝ) + 1 / 2) * Real.exp (-u) := by
      rw [hq'₁_eq, hdenom, show -Real.pi * (t + T₁ / 4) / (2 * K' * √R) = -u + (-δ) by
        rw [← hδ_eq]; simp only [u]; ring, rpow_sq_mul_exp_shift hq'0 _ _ _ _ hexp_neg]
      congr 2; push_cast; ring
    have hp1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    simp only [g, hp1, ho1, ho2]; ring
  have hsum_q1 (s : ℝ) : Summable (fun n : ℕ ↦ 4 *
      (Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) * Real.exp (Real.pi * s / (2 * k₁ * K'₁ * √R₁))) -
        Real.arctan (q'₁ ^ ((n : ℝ) + 1 / 2) * Real.exp (-Real.pi * s / (2 * k₁ * K'₁ * √R₁))))) :=
    by simpa only [q'₁, K'₁, complementaryModulus_def] using
      summable_circulatory_arctan_series hk₁0 hk₁1 R₁ s
  have hs_even : Summable (fun n : ℕ ↦ g (2 * n)) := by
    have h1 := summable_arctan_rpow_mul hq'0 hq'1 two_pos (b := 1 / 2) (Real.exp u)
    have h2 := summable_arctan_rpow_mul hq'0 hq'1 two_pos (b := 1 / 2) (Real.exp (-u))
    refine ((h1.add h2).mul_left 4).congr fun n ↦ ?_
    have hp1 : (-1 : ℝ) ^ (2 * n) = 1 := Even.neg_one_pow ⟨n, by ring⟩
    simp only [g, hp1, one_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hs_odd : Summable (fun n : ℕ ↦ g (2 * n + 1)) := by
    have h1 := summable_arctan_rpow_mul hq'0 hq'1 two_pos (b := 3 / 2) (Real.exp u)
    have h2 := summable_arctan_rpow_mul hq'0 hq'1 two_pos (b := 3 / 2) (Real.exp (-u))
    refine ((h1.add h2).mul_left (-4)).congr fun n ↦ ?_
    have hp1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    have hexp : q' ^ (((2 * n + 1 : ℕ) : ℝ) + 1 / 2) = q' ^ (2 * (n : ℝ) + 3 / 2) := by
      congr 1; push_cast; ring
    simp only [g, hp1, hexp]; ring
  rw [← (hsum_q1 (t + T₁ / 4)).tsum_sub (hsum_q1 (t - T₁ / 4))]
  simp_rw [hu_neg]
  change _ = ∑' m : ℕ, g m
  rw [(hs_even.hasSum.even_add_odd hs_odd.hasSum).tsum_eq, ← hs_even.tsum_add hs_odd]
  exact tsum_congr fun n ↦ by rw [h_even n, h_odd n]; ring

end Pendulum

end Papers.arxiv_2305_06717
