module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04069.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Base Definitions and Fixed-Frequency Limit for `P(N, i)` and `Q(N, i)`

This module defines the single-ancestral-resistant contributions `P(N, i)` (`resistantSingleTerm`)
and `Q(N, i)` (`sensitiveSingleTerm`) to the expected resistant- and sensitive-origin site
frequency spectra (`arXiv:2303.04069v2`, `2023-03-07`), and proves their fixed-frequency,
large-point, and large-interval asymptotic limits as `N → ∞` via Fubini exchange, geometric-tail
summation, and dominated convergence under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_04069.resistantSingleTerm`,
  `Papers.arxiv_2303_04069.resistantSingleTerm_nonneg`,
  `Papers.arxiv_2303_04069.resistantSingleTerm_eq_exp_integral`: exact formula,
  nonnegativity, and exponential density representation of `P(N, i)`.
* `Papers.arxiv_2303_04069.sensitiveSingleTerm`,
  `Papers.arxiv_2303_04069.sensitiveSingleTerm_nonneg`: exact formula and
  nonnegativity of `Q(N, i)`.
* `Papers.arxiv_2303_04069.tendsto_resistantSingleTerm_fixed`: fixed-frequency DCT limit.
* `Papers.arxiv_2303_04069.resistantSingleTerm_eq_integral_exchange`: Fubini integral-exchange
  representation.
* `Papers.arxiv_2303_04069.tendsto_resistantSingleTerm_largePoint`: large-frequency point limit
  for `i_N = ⌈x N^{λ₁ t}⌉ + 1`.
* `Papers.arxiv_2303_04069.summable_resistantSingleTerm_of_range`,
  `Papers.arxiv_2303_04069.tendsto_resistantSingleTerm_largeInterval`: range summability and
  large-family interval limit for `x₁ < x₂` in `(0, ∞]`.
* `Papers.arxiv_2303_04069.isBigO_sensitiveSingleTerm_fixed`: fixed-frequency `O(N^{1 - α})`
  upper bound.
* `Papers.arxiv_2303_04069.summable_sensitiveSingleTerm_of_range`,
  `Papers.arxiv_2303_04069.tendsto_sensitiveSingleTerm_largeInterval`: range summability and
  large-family interval limit for `Q(N, i)`.

## Source correspondence

* Section 4.1 (`main.tex:470-648`): `\label{eq:PNi}`, `\label{eq:limtoshow3}`. Note that in the
  proof of `\label{eq:limtoshow}`
  (`main.tex:614`), the printed denominator `(1 - (d₁/b₁) e^{λ₁ u})²` is actually
  `e^{-2 λ₁ u} (1 - (d₁/b₁) e^{-λ₁(t_N - u)})² ≥ e^{-2 λ₁ u} (1 - d₁/b₁)²`, giving the
  globally integrable dominator `(1 - d₁/b₁)⁻² e^{2 λ₁ u} exp(-x (λ₁/b₁) e^{λ₁ u})`.
* Section 4.2 (`main.tex:668-812`): `\label{eq:QNi}`,
  `\label{eq:intersumQNi}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Asymptotics Set Finset
open scoped Topology NNReal ENNReal

/-! ### Definitions and basic properties of `P(N, i)` and `Q(N, i)` -/

/-- Single-ancestral-resistant contribution `P(N, i)` to the expected resistant-origin site
frequency spectrum `𝔼[S̄_i^N(t_N)]`. -/
def resistantSingleTerm (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (N i : ℕ) : ℝ :=
  (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) *
    (delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω / (1 - gammaSeq γ α N)) *
    ∫ s in (0 : ℝ)..timeScale t N,
      sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) *
        Real.exp (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * s)

theorem resistantSingleTerm_def :
    resistantSingleTerm = fun (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (N i : ℕ) ↦
      (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) *
        (delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω / (1 - gammaSeq γ α N)) *
        ∫ s in (0 : ℝ)..timeScale t N,
          sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) *
            Real.exp
              (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * s) := by
  rfl

@[simp, grind =]
theorem resistantSingleTerm_apply (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (N i : ℕ) :
    resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i =
      (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) *
        (delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω / (1 - gammaSeq γ α N)) *
        ∫ s in (0 : ℝ)..timeScale t N,
          sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) *
            Real.exp
              (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * s) := by
  rfl

/-- Single-ancestral-resistant contribution `Q(N, i)` to the expected sensitive-origin site
frequency spectrum `𝔼[S̲_i^N(t_N)]`. -/
def sensitiveSingleTerm (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (N i : ℕ) : ℝ :=
  ((N : ℝ) * gammaSeq γ α N * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * delta0 b₀ d₀ * ω /
      (2 * (1 - gammaSeq γ α N))) *
    ∫ s in (0 : ℝ)..timeScale t N,
      bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) *
        (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
        Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N))

theorem sensitiveSingleTerm_def :
    sensitiveSingleTerm = fun (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (N i : ℕ) ↦
      ((N : ℝ) * gammaSeq γ α N * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * delta0 b₀ d₀ * ω /
          (2 * (1 - gammaSeq γ α N))) *
        ∫ s in (0 : ℝ)..timeScale t N,
          bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) *
            (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
            Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)) := by
  rfl

@[simp, grind =]
theorem sensitiveSingleTerm_apply (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (N i : ℕ) :
    sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i =
      ((N : ℝ) * gammaSeq γ α N * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * delta0 b₀ d₀ * ω /
          (2 * (1 - gammaSeq γ α N))) *
        ∫ s in (0 : ℝ)..timeScale t N,
          bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) *
            (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
            Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)) := by
  rfl

/-! ### Private parameter, exponential-power, and DCT helpers -/

section Helpers

private lemma rpow_mul_rpow_neg {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    (N : ℝ) ^ c * (N : ℝ) ^ (-c) = 1 := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr hN), add_neg_cancel, Real.rpow_zero]

lemma one_sub_db_mul_pos {b₁ d₁ y : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hy1 : y ≤ 1) :
    0 < 1 - (d₁ / b₁) * y := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hdb : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁
  linarith [mul_le_of_le_one_right (div_nonneg hd₁ hb₁pos.le) hy1]

private lemma exp_neg_sub_le_one {lam1 a b : ℝ} (hlam1 : 0 ≤ lam1) (hab : a ≤ b) :
    Real.exp (-lam1 * (b - a)) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam1) (sub_nonneg.mpr hab))

lemma exp_neg_sub_eq_rpow (lam1 t u : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-lam1 * (timeScale t N - u)) = Real.exp (lam1 * u) * (N : ℝ) ^ (-(lam1 * t)) := by
  rw [show -lam1 * (timeScale t N - u) = lam1 * u + (-lam1) * timeScale t N by ring,
    Real.exp_add, exp_mul_timeScale (-lam1) t hN]; congr 2; ring

lemma natCast_mul_gammaSeq (γ α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * gammaSeq γ α N = γ * (N : ℝ) ^ (1 - α) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gammaSeq_apply, Real.rpow_sub hNpos, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hNpos α).ne']

lemma genParam_nonneg (b₀ d₀ γ_N : ℝ) : 0 ≤ genParam b₀ d₀ γ_N := by
  rw [genParam_apply]; exact Real.sqrt_nonneg _

private lemma genParam_bounds_of_Icc {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (h0 : 0 ≤ γ_N) (h1 : γ_N ≤ 1) :
    0 ≤ genParam b₀ d₀ γ_N ∧ genParam b₀ d₀ γ_N ≤ 1 := by
  refine ⟨genParam_nonneg b₀ d₀ γ_N, ?_⟩; rw [genParam_apply]
  have hsum : 0 < b₀ + d₀ := by linarith
  have hp0 : 0 ≤ divProb b₀ d₀ γ_N := by
    rw [divProb_apply]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr h1) hb₀.le) hsum.le
  have hp1 : divProb b₀ d₀ γ_N ≤ 1 := by rw [divProb_apply, div_le_one hsum]; nlinarith
  have hβ_den : 0 < d₀ + b₀ * γ_N := by nlinarith
  have hβ1 : 0 ≤ 1 - leafMarkProb b₀ d₀ γ_N := by
    rw [leafMarkProb_apply, one_sub_div hβ_den.ne',
      show d₀ + b₀ * γ_N - (b₀ + d₀) * γ_N = d₀ * (1 - γ_N) by ring]
    exact div_nonneg (mul_nonneg (lt_trans hb₀ hd₀).le (sub_nonneg.mpr h1)) hβ_den.le
  have h4p : 0 ≤ 4 * divProb b₀ d₀ γ_N := by positivity
  have hmul := mul_nonneg h4p (mul_nonneg (sub_nonneg.mpr hp1) hβ1)
  exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one

lemma timeScale_nonneg {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) : 0 ≤ timeScale t N := by
  rw [timeScale_apply]; exact mul_nonneg ht (Real.log_nonneg (by exact_mod_cast hN))

private lemma tendsto_timeScale_atTop {t : ℝ} (ht : 0 < t) : Tendsto (timeScale t) atTop atTop := by
  simp only [timeScale_def]
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ht

lemma tendsto_prefactor_ratio {b₀ d₀ γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun N : ℕ ↦ delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N)) /
      (1 - gammaSeq γ α N)) atTop (𝓝 (2 * b₀)) := by
  have hδne := (delta0_pos hb₀ hd₀).ne'
  rw [← show delta0 b₀ d₀ * (1 - lambda0 b₀ d₀ / delta0 b₀ d₀) / (1 - (0 : ℝ)) = 2 * b₀ by
    simp only [delta0_apply, lambda0_apply] at hδne ⊢; field_simp; ring]
  exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_genParam hb₀ hd₀ hα hγ))).div
    (tendsto_const_nhds.sub (tendsto_gammaSeq_zero γ hα)) (by norm_num)

lemma tendsto_genParam_mul_delta0 {b₀ d₀ γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun N : ℕ ↦ genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀)
      atTop (𝓝 (lambda0 b₀ d₀)) := by
  have h := (tendsto_genParam hb₀ hd₀ hα hγ).mul_const (delta0 b₀ d₀)
  rwa [div_mul_cancel₀ _ (delta0_pos hb₀ hd₀).ne'] at h

lemma tendsto_one_sub_genParam_mul_delta0 {b₀ d₀ γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun N : ℕ ↦ (1 - genParam b₀ d₀ (gammaSeq γ α N)) * delta0 b₀ d₀)
      atTop (𝓝 (2 * b₀)) := by
  have h := (tendsto_const_nhds (x := delta0 b₀ d₀)).sub (tendsto_genParam_mul_delta0 hb₀ hd₀ hα hγ)
  rw [show delta0 b₀ d₀ - lambda0 b₀ d₀ = 2 * b₀ by simp [delta0_apply, lambda0_apply]; ring] at h
  exact h.congr fun _ ↦ by ring

lemma tendsto_rpow_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-c)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  simp only [one_div, Function.comp_apply] at h
  exact h.congr' (eventually_ge_atTop 1 |>.mono fun _ _ ↦
    (Real.rpow_neg (Nat.cast_nonneg _) c).symm)

private lemma one_sub_pow_bounds {a : ℝ} (ha1 : a < 1) (m : ℕ) :
    Real.exp (-(m : ℝ) * a / (1 - a)) ≤ (1 - a) ^ m ∧ (1 - a) ^ m ≤ Real.exp (-(m : ℝ) * a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hlow_inv : (1 - a)⁻¹ ≤ Real.exp (a / (1 - a)) := by
    rw [show (1 - a)⁻¹ = 1 + a / (1 - a) by field_simp [h1a.ne']; ring]
    linarith [Real.add_one_le_exp (a / (1 - a))]
  have hlow : Real.exp (-a / (1 - a)) ≤ 1 - a := by
    simpa [neg_div, Real.exp_neg] using inv_anti₀ (inv_pos.mpr h1a) hlow_inv
  refine ⟨?_, ?_⟩
  · convert (Real.exp_nat_mul (-a / (1 - a)) m).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le hlow m) using 2; ring
  · convert (pow_le_pow_left₀ h1a.le (show 1 - a ≤ Real.exp (-a) by
      linarith [Real.add_one_le_exp (-a)]) m).trans_eq (Real.exp_nat_mul (-a) m).symm using 2; ring

private lemma tendsto_one_sub_pow_of_mul_tendsto {a : ℕ → ℝ} {m : ℕ → ℕ} {L : ℝ}
    (ha0 : Tendsto a atTop (𝓝 0)) (hma : Tendsto (fun N ↦ (m N : ℝ) * a N) atTop (𝓝 L)) :
    Tendsto (fun N ↦ (1 - a N) ^ m N) atTop (𝓝 (Real.exp (-L))) := by
  have hlt1 := ha0.eventually (gt_mem_nhds zero_lt_one)
  have harg := hma.neg.div (tendsto_const_nhds.sub ha0) (by norm_num : (1 - (0 : ℝ)) ≠ 0)
  simp only [sub_zero, div_one] at harg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((Real.continuous_exp.tendsto _).comp (harg.congr fun _ ↦ by dsimp only [Pi.div_apply]; ring))
    ((Real.continuous_exp.tendsto _).comp (hma.neg.congr fun _ ↦ by ring))
    (hlt1.mono fun N h ↦ (one_sub_pow_bounds h (m N)).1)
    (hlt1.mono fun N h ↦ (one_sub_pow_bounds h (m N)).2)

private lemma exp_neg_mul_exp_le {c lam k : ℝ} (hc : 0 < c) (hk : 0 < k) (s : ℝ) :
    Real.exp (-c * Real.exp (lam * s)) ≤
      Real.exp (k * Real.log (k / c) - k) * Real.exp (-(k * lam) * s) := by
  have hM : 0 < k / c := div_pos hk hc
  have hmul : (k / c) * (lam * s - Real.log (k / c) + 1) ≤ Real.exp (lam * s) :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hM.le).trans_eq (by
      nth_rw 1 [← Real.exp_log hM]; rw [← Real.exp_add]; congr 1; ring)
  have hcmul := mul_le_mul_of_nonneg_left hmul hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hcmul
  exact (Real.exp_le_exp.mpr (show -c * Real.exp (lam * s) ≤
    -(k * (lam * s - Real.log (k / c) + 1)) by linarith)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

lemma integrableOn_exp_mul_exp_neg_mul_exp {m lam c : ℝ}
    (hm : 0 ≤ m) (hlam : 0 < lam) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (m * lam * u) * Real.exp (-c * Real.exp (lam * u)))
      (Set.Ioi 0) := by
  let C := Real.exp ((m + 1) * Real.log ((m + 1) / c) - (m + 1))
  refine ((exp_neg_integrableOn_Ioi 0 hlam).const_mul C).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ Real.exp (m * lam * u) * (C * Real.exp (-((m + 1) * lam) * u)) :=
        mul_le_mul_of_nonneg_left (exp_neg_mul_exp_le (lam := lam) hc (by linarith) u)
          (Real.exp_pos _).le
    _ = C * Real.exp (-lam * u) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma integrableOn_one_add_mul_exp_neg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ (1 + a * s) * Real.exp (-c * s)) (Set.Ioi 0) := by
  let C : ℝ := 1 + 2 * a / c
  refine ((exp_neg_integrableOn_Ioi 0 (half_pos hc)).const_mul C).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := hs.le; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hlin : 1 + a * s ≤ C * (1 + (c / 2) * s) := by
    have : C * (1 + (c / 2) * s) - (1 + a * s) = 2 * a / c + (c / 2) * s := by
      simp only [C]; field_simp [hc.ne']; ring
    linarith [show 0 ≤ 2 * a / c + (c / 2) * s by positivity]
  calc _ ≤ (C * Real.exp ((c / 2) * s)) * Real.exp (-c * s) := mul_le_mul_of_nonneg_right
        (hlin.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((c / 2) * s)])
          (by positivity))) (Real.exp_pos _).le
    _ = C * Real.exp (-(c / 2) * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_natCast_mul_rpow_neg {c r : ℝ} (hc : 0 < c) {m : ℕ → ℕ}
    (hlo : ∀ N : ℕ, 1 ≤ N → r * (N : ℝ) ^ c - 1 ≤ (m N : ℝ))
    (hhi : ∀ N : ℕ, 1 ≤ N → (m N : ℝ) ≤ r * (N : ℝ) ^ c + 1) :
    Tendsto (fun N : ℕ ↦ (m N : ℝ) * (N : ℝ) ^ (-c)) atTop (𝓝 r) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := r)).sub (tendsto_rpow_neg_atTop hc))
    (by simpa using (tendsto_const_nhds (x := r)).add (tendsto_rpow_neg_atTop hc)) ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with N hN <;>
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  · have h := mul_le_mul_of_nonneg_right (hlo N hN) (Real.rpow_pos_of_pos hNpos (-c)).le
    rwa [sub_mul, mul_assoc, rpow_mul_rpow_neg hN, mul_one, one_mul] at h
  · have h := mul_le_mul_of_nonneg_right (hhi N hN) (Real.rpow_pos_of_pos hNpos (-c)).le
    rwa [add_mul, mul_assoc, rpow_mul_rpow_neg hN, mul_one, one_mul] at h

private lemma tendsto_floor_mul_rpow_neg {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ (Nat.floor (r * (N : ℝ) ^ c) : ℝ) * (N : ℝ) ^ (-c)) atTop (𝓝 r) :=
  tendsto_natCast_mul_rpow_neg hc (fun _ _ ↦ (Nat.sub_one_lt_floor _).le) fun _ _ ↦
    (Nat.floor_le (by positivity)).trans (by linarith)

lemma tendsto_ceil_mul_rpow_neg {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ (Nat.ceil (r * (N : ℝ) ^ c) : ℝ) * (N : ℝ) ^ (-c)) atTop (𝓝 r) :=
  tendsto_natCast_mul_rpow_neg hc (fun _ _ ↦ (Nat.le_ceil _).trans' (by linarith)) fun _ _ ↦
    (Nat.ceil_lt_add_one (by positivity)).le

private lemma tendsto_ceil_sub_one_mul_rpow_neg {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ ((Nat.ceil (r * (N : ℝ) ^ c) - 1 : ℕ) : ℝ) * (N : ℝ) ^ (-c))
      atTop (𝓝 r) := by
  have hsub := (tendsto_ceil_mul_rpow_neg hc hr).sub (tendsto_rpow_neg_atTop hc)
  rw [sub_zero] at hsub; refine hsub.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  have hge1 := Nat.ceil_pos.mpr (mul_pos hr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) c))
  dsimp only; rw [Nat.cast_sub hge1, Nat.cast_one, sub_mul, one_mul]

lemma tendsto_intervalIntegral_timeScale_of_dom
    {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ → ℝ} {bound g : ℝ → ℝ}
    (hf_cont : ∀ᶠ N in atTop, ContinuousOn (f N) (Set.Ioc 0 (timeScale t N)))
    (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (hbound : ∀ᶠ N in atTop, ∀ s ∈ Set.Ioc 0 (timeScale t N), ‖f N s‖ ≤ bound s)
    (hbound_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ bound s)
    (hlim : ∀ s ∈ Set.Ioi (0 : ℝ), Tendsto (fun N ↦ f N s) atTop (𝓝 (g s))) :
    Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..timeScale t N, f N s) atTop
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), g s)) := by
  let F : ℕ → ℝ → ℝ := fun N ↦ (Set.Ioc 0 (timeScale t N)).indicator (f N)
  have hF : Tendsto (fun N : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), F N s) atTop
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), g s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (bound := bound) ?_ ?_
      hbound_int ?_
    · filter_upwards [hf_cont] with N hN
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict
        measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
      exact hN.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hbound] with N hN
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      by_cases hm : s ∈ Set.Ioc 0 (timeScale t N)
      · simp only [F, Set.indicator_of_mem hm]; exact hN s hm
      · simp only [F, Set.indicator_of_notMem hm, norm_zero]; exact hbound_nn s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      refine (hlim s hs).congr'
        (((tendsto_timeScale_atTop ht).eventually (eventually_ge_atTop s)).mono fun N hN ↦ ?_)
      simp only [F, Set.indicator_of_mem (show s ∈ Set.Ioc 0 (timeScale t N) from ⟨hs, hN⟩)]
  refine hF.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only [F]; rw [intervalIntegral.integral_of_le (timeScale_nonneg ht.le hN),
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]

lemma yN_bounds {lam1 tN u : ℝ} (hlam1 : 0 < lam1) (hu0 : 0 ≤ u) (hu : u ≤ tN) :
    Real.exp (-lam1 * tN) ≤ Real.exp (-lam1 * (tN - u)) ∧ Real.exp (-lam1 * (tN - u)) ≤ 1 :=
  ⟨Real.exp_le_exp.mpr (by nlinarith), exp_neg_sub_le_one hlam1.le hu⟩

private lemma qN_eq_one_sub {b₁ d₁ y : ℝ} (hb₁pos : 0 < b₁) (hden : 1 - (d₁ / b₁) * y ≠ 0) :
    (1 - y) / (1 - (d₁ / b₁) * y) = 1 - (lambda1 b₁ d₁ / b₁) * y / (1 - (d₁ / b₁) * y) := by
  have h1 : 1 - y = (1 - (d₁ / b₁) * y) - (lambda1 b₁ d₁ / b₁) * y := by
    rw [lambda1_apply]; field_simp [hb₁pos.ne']; ring
  rw [h1, sub_div, div_self hden]

lemma qN_bounds {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ (1 - y) / (1 - (d₁ / b₁) * y) ∧
      (1 - y) / (1 - (d₁ / b₁) * y) ≤ 1 - (lambda1 b₁ d₁ / b₁) * y ∧
      (1 - y) / (1 - (d₁ / b₁) * y) ≤ Real.exp (-(lambda1 b₁ d₁ / b₁) * y) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hden := one_sub_db_mul_pos hd₁ hb₁ hy1
  have hden_le1 : 1 - (d₁ / b₁) * y ≤ 1 := by nlinarith [div_nonneg hd₁ hb₁pos.le]
  have hfrac : (lambda1 b₁ d₁ / b₁) * y ≤ (lambda1 b₁ d₁ / b₁) * y / (1 - (d₁ / b₁) * y) :=
    le_div_self (mul_nonneg (div_pos (lambda1_pos hb₁) hb₁pos).le hy0) hden hden_le1
  have hle1 : (1 - y) / (1 - (d₁ / b₁) * y) ≤ 1 - (lambda1 b₁ d₁ / b₁) * y := by
    rw [qN_eq_one_sub hb₁pos hden.ne']; linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hy1) hden.le, hle1,
    hle1.trans (by linarith [Real.add_one_le_exp (-(lambda1 b₁ d₁ / b₁) * y)])⟩

lemma qN_lt_one_of_pos {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) : (1 - y) / (1 - (d₁ / b₁) * y) < 1 := by
  have hdb : d₁ / b₁ < 1 := (div_lt_one (lt_of_le_of_lt hd₁ hb₁)).mpr hb₁
  rw [div_lt_one (one_sub_db_mul_pos hd₁ hb₁ hy1)]; linarith [mul_lt_of_lt_one_left hy0 hdb]

lemma qmax_bounds {b₁ d₁ tN : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (htN : 0 ≤ tN) :
    0 ≤ (1 - Real.exp (-lambda1 b₁ d₁ * tN)) / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) ∧
      (1 - Real.exp (-lambda1 b₁ d₁ * tN)) /
        (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) < 1 := by
  have hy := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lambda1_pos hb₁).le) htN)
  exact ⟨(qN_bounds hd₁ hb₁ (Real.exp_pos _).le hy).1, qN_lt_one_of_pos hd₁ hb₁ (Real.exp_pos _) hy⟩

lemma tendsto_qN_pow {b₁ d₁ t r : ℝ} (u : ℝ)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ht : 0 < t) {m : ℕ → ℕ}
    (hm : Tendsto (fun N : ℕ ↦ (m N : ℝ) * (N : ℝ) ^ (-(lambda1 b₁ d₁ * t))) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ ↦
        ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))) /
          (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)))) ^ m N)
      atTop (𝓝 (Real.exp (-r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  let y : ℕ → ℝ := fun N ↦ Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))
  have hy_eq : ∀ᶠ N in atTop,
      y N = Real.exp (lambda1 b₁ d₁ * u) * (N : ℝ) ^ (-(lambda1 b₁ d₁ * t)) :=
    eventually_ge_atTop 1 |>.mono fun N hN ↦ exp_neg_sub_eq_rpow (lambda1 b₁ d₁) t u hN
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (mul_pos hlam1 ht)).const_mul (Real.exp (lambda1 b₁ d₁ * u))
    rw [mul_zero] at h0; exact h0.congr' (hy_eq.mono fun _ h ↦ h.symm)
  have hden : Tendsto (fun N ↦ 1 - (d₁ / b₁) * y N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hy0.const_mul (d₁ / b₁))
  have ha0 : Tendsto (fun N ↦ (lambda1 b₁ d₁ / b₁) * y N / (1 - (d₁ / b₁) * y N)) atTop (𝓝 0) := by
    have h := (hy0.const_mul (lambda1 b₁ d₁ / b₁)).div hden one_ne_zero
    rwa [mul_zero, zero_div] at h
  have hma : Tendsto (fun N ↦ (m N : ℝ) * ((lambda1 b₁ d₁ / b₁) * y N / (1 - (d₁ / b₁) * y N)))
      atTop (𝓝 (r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := by
    have hprod := (hm.mul_const ((lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))).div
      hden one_ne_zero
    rw [div_one, show r * ((lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) =
      r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u) by ring] at hprod
    exact hprod.congr' (hy_eq.mono fun N hN ↦ by simp only [Pi.div_apply, hN]; ring)
  have hpow := tendsto_one_sub_pow_of_mul_tendsto ha0 hma
  rw [show -(r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) =
    -r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u) by ring] at hpow
  refine hpow.congr' (hy0.eventually (gt_mem_nhds zero_lt_one) |>.mono fun N hy1 ↦ ?_)
  dsimp only; rw [← qN_eq_one_sub hb₁pos (one_sub_db_mul_pos hd₁ hb₁ hy1.le).ne']

private lemma bdTransitionKernel_le_q_pow {b₁ d₁ : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bdTransitionKernel b₁ d₁ i x ≤ ((1 - x) / (1 - (d₁ / b₁) * x)) ^ (i - 1) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hden := one_sub_db_mul_pos hd₁ hb₁ hx1
  have hdx : (d₁ / b₁) * x ≤ d₁ / b₁ := mul_le_of_le_one_right (div_nonneg hd₁ hb₁pos.le) hx1
  have hfac1 : (lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x) ≤ 1 := by
    rw [div_le_one hden, lambda1_apply, sub_div, div_self hb₁pos.ne']
    nlinarith [div_nonneg hd₁ hb₁pos.le]
  have hfac2 : (lambda1 b₁ d₁ / b₁) / (1 - (d₁ / b₁) * x) ≤ 1 := by
    rw [div_le_one hden, lambda1_apply, sub_div, div_self hb₁pos.ne']; linarith
  have hid : bdTransitionKernel b₁ d₁ i x = ((lambda1 b₁ d₁ / b₁) / (1 - (d₁ / b₁) * x)) *
      ((lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x)) *
      ((1 - x) / (1 - (d₁ / b₁) * x)) ^ (i - 1) := by
    rw [bdTransitionKernel_apply, show i + 1 = 2 + (i - 1) by omega,
      pow_add (1 - (d₁ / b₁) * x) 2 (i - 1), div_pow]; field_simp [hb₁pos.ne', hden.ne']
  have h01 : 0 ≤ (lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x) := by
    have := lambda1_pos hb₁; positivity
  rw [hid]; exact (mul_le_mul_of_nonneg_right ((mul_le_mul hfac2 hfac1 h01 zero_le_one).trans_eq
    (one_mul 1)) (pow_nonneg (div_nonneg (sub_nonneg.mpr hx1) hden.le) _)).trans_eq (one_mul _)

lemma exp_neg_sub_den_pos_and_inv_le {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {tN u : ℝ} (hu : u ≤ tN) :
    0 < Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN) ∧
      1 / (Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) ≤
        (b₁ / lambda1 b₁ d₁) * Real.exp (lambda1 b₁ d₁ * u) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hden_eq : Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN) =
      Real.exp (-lambda1 b₁ d₁ * u) * (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (tN - u))) := by
    rw [mul_sub, mul_one, mul_left_comm (Real.exp _), ← Real.exp_add]; congr 3; ring
  have hdy := mul_le_of_le_one_right (div_nonneg hd₁ hb₁pos.le) (exp_neg_sub_le_one hlam1.le hu)
  rw [lambda1_apply] at hdy
  have hlow : (lambda1 b₁ d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * u) ≤
      Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN) := by
    rw [hden_eq, mul_comm (lambda1 b₁ d₁ / b₁)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [lambda1_apply, sub_div, div_self hb₁pos.ne']; linarith
  have hpos := lt_of_lt_of_le (mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)) hlow
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  rw [show (1 : ℝ) = ((b₁ / lambda1 b₁ d₁) * Real.exp (lambda1 b₁ d₁ * u)) *
      ((lambda1 b₁ d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * u)) by
    field_simp [hb₁pos.ne', hlam1.ne']; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

lemma inv_den_pow_le {b₁ d₁ tN u : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hu : u ≤ tN) (k : ℕ) :
    1 / (Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) ^ k ≤
      (b₁ / lambda1 b₁ d₁) ^ k * Real.exp ((k : ℝ) * lambda1 b₁ d₁ * u) := by
  have hden := exp_neg_sub_den_pos_and_inv_le hd₁ hb₁ hu
  have h := pow_le_pow_left₀ (one_div_pos.mpr hden.1).le hden.2 k
  rw [div_pow, one_pow, mul_pow, ← Real.exp_nat_mul] at h; convert h using 3; ring

lemma qN_pow_le_exp_of_le {b₁ d₁ t u r : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {N m : ℕ} (hN : 1 ≤ N) (hu : u ≤ timeScale t N)
    (hm : r * (N : ℝ) ^ (lambda1 b₁ d₁ * t) ≤ (m : ℝ)) :
    ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))) /
      (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)))) ^ m ≤
      Real.exp (-(r * (lambda1 b₁ d₁ / b₁)) * Real.exp (lambda1 b₁ d₁ * u)) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hq := qN_bounds hd₁ hb₁ (Real.exp_pos _).le (exp_neg_sub_le_one hlam1.le hu)
  refine ((pow_le_pow_left₀ hq.1 hq.2.2 m).trans_eq (Real.exp_nat_mul _ m).symm).trans
    (Real.exp_le_exp.mpr ?_)
  have hineq : r * Real.exp (lambda1 b₁ d₁ * u) ≤
      (m : ℝ) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)) := by
    rw [exp_neg_sub_eq_rpow (lambda1 b₁ d₁) t u hN, show r * Real.exp (lambda1 b₁ d₁ * u) =
      (r * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) * (Real.exp (lambda1 b₁ d₁ * u) *
        (N : ℝ) ^ (-(lambda1 b₁ d₁ * t))) by
      rw [mul_assoc, mul_left_comm ((N : ℝ) ^ _), rpow_mul_rpow_neg hN, mul_one]]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  linarith [mul_le_mul_of_nonneg_left hineq (div_pos hlam1 hb₁pos).le]

lemma qN_le_qmax {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {y₀ y : ℝ}
    (hy0y : y₀ ≤ y) (hy1 : y ≤ 1) :
    (1 - y) / (1 - (d₁ / b₁) * y) ≤ (1 - y₀) / (1 - (d₁ / b₁) * y₀) := by
  have hdb : d₁ / b₁ < 1 := (div_lt_one (lt_of_le_of_lt hd₁ hb₁)).mpr hb₁
  rw [div_le_div_iff₀ (one_sub_db_mul_pos hd₁ hb₁ hy1)
    (one_sub_db_mul_pos hd₁ hb₁ (hy0y.trans hy1))]
  linarith [mul_le_mul_of_nonneg_left hy0y (sub_nonneg.mpr hdb.le)]

lemma bdTransitionKernel_exp_le_qmax {b₁ d₁ tN s : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {i : ℕ} (hi : 1 ≤ i) (hs0 : 0 ≤ s) (hs1 : s ≤ tN) :
    0 ≤ bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (tN - s))) ∧
      bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (tN - s))) ≤
        ((1 - Real.exp (-lambda1 b₁ d₁ * tN)) /
          (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN))) ^ (i - 1) := by
  have hy := yN_bounds (lambda1_pos hb₁) hs0 hs1
  exact ⟨(bdTransitionKernel_bounds hd₁ hb₁ (i := i) hi ⟨(Real.exp_pos _).le, hy.2⟩).1,
    (bdTransitionKernel_le_q_pow hd₁ hb₁ (i := i) hi (Real.exp_pos _).le hy.2).trans
      (pow_le_pow_left₀ (qN_bounds hd₁ hb₁ (Real.exp_pos _).le hy.2).1
        (qN_le_qmax hd₁ hb₁ (by simpa only [sub_zero] using hy.1) hy.2) (i - 1))⟩

lemma tendsto_exp_sub_den {b₁ d₁ t : ℝ} (hb₁ : d₁ < b₁) (ht : 0 < t) (u : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.exp (-lambda1 b₁ d₁ * u) -
        (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N))
      atTop (𝓝 (Real.exp (-lambda1 b₁ d₁ * u))) := by
  have htN := Real.tendsto_exp_atBot.comp
    ((tendsto_timeScale_atTop ht).const_mul_atTop_of_neg (neg_neg_iff_pos.mpr (lambda1_pos hb₁)))
  simpa using (tendsto_const_nhds (x := Real.exp (-lambda1 b₁ d₁ * u))).sub
    (htN.const_mul (d₁ / b₁))

lemma sensitiveWeight_le {b₀ d₀ γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    {N : ℕ} (hγN : gammaSeq γ α N ∈ Set.Ioo 0 1) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
        Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)) ∧
      (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
        Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)) ≤
        (1 + delta0 b₀ d₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) := by
  have hδ := delta0_pos hb₀ hd₀; have hxN := genParam_bounds hb₀ hd₀ hγN
  have hlam : lambda0 b₀ d₀ ≤ delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N) := by
    rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp (lambda0_div_delta0_lt_genParam hb₀ hd₀ hγN)).le
  have h1x : 0 ≤ 1 - genParam b₀ d₀ (gammaSeq γ α N) := sub_nonneg.mpr hxN.2.le
  refine ⟨by positivity, mul_le_mul (by nlinarith [mul_nonneg hs hδ.le, hxN.1])
    (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hlam hs]))
    (Real.exp_pos _).le (by positivity)⟩

lemma hasSum_pow_sub_one_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    HasSum (fun i : ℕ ↦ if m + 1 ≤ i then q ^ (i - 1) else 0) (q ^ m / (1 - q)) := by
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ m); rw [← div_eq_mul_inv] at hg
  have hzero : ∑ i ∈ Finset.range (m + 1), (if m + 1 ≤ i then q ^ (i - 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hi; omega
  rw [← hasSum_nat_add_iff' (m + 1), hzero, sub_zero]
  exact hg.congr_fun fun k ↦ by simp [show k + (m + 1) - 1 = m + k by omega, pow_add]

private lemma tsum_Ico_of_tail {f : ℕ → ℝ} {a b : ℝ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h1 : HasSum (fun i : ℕ ↦ if m₁ + 1 ≤ i then f i else 0) a)
    (h2 : HasSum (fun i : ℕ ↦ if m₂ + 1 ≤ i then f i else 0) b) :
    ∑' i : ℕ, (if m₁ + 1 ≤ i ∧ i < m₂ + 1 then f i else 0) = a - b := by
  refine ((h1.sub h2).congr_fun fun i ↦ ?_).tsum_eq
  by_cases h1i : m₁ + 1 ≤ i <;> by_cases h2i : i < m₂ + 1
  · simp [h1i, h2i, show ¬(m₂ + 1 ≤ i) by omega]
  · simp [h1i, h2i, show m₂ + 1 ≤ i by omega]
  · simp [h1i, h2i, show ¬(m₂ + 1 ≤ i) by omega]
  · exfalso; omega

lemma tsum_pow_sub_one_Ico {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∑' i : ℕ, (if m₁ + 1 ≤ i ∧ i < m₂ + 1 then q ^ (i - 1) else 0) = (q ^ m₁ - q ^ m₂) / (1 - q) :=
  (tsum_Ico_of_tail hm (hasSum_pow_sub_one_tail hq0 hq1 m₁)
    (hasSum_pow_sub_one_tail hq0 hq1 m₂)).trans (sub_div _ _ _).symm

private lemma hasSum_bdTransitionKernel_tail {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasSum (fun i : ℕ ↦ if m + 1 ≤ i then bdTransitionKernel b₁ d₁ i x else 0)
      ((lambda1 b₁ d₁ / b₁) * (1 / (1 - (d₁ / b₁) * x)) * ((1 - x) / (1 - (d₁ / b₁) * x)) ^ m) := by
  have hsum : Summable fun i : ℕ ↦ if m + 1 ≤ i then bdTransitionKernel b₁ d₁ i x else 0 :=
    Summable.of_nonneg_of_le
      (fun i ↦ by split_ifs <;>
        [exact (bdTransitionKernel_bounds hd₁ hb₁ (by omega) ⟨hx.1.le, hx.2.le⟩).1; exact le_rfl])
      (fun i ↦ by split_ifs <;>
        [exact bdTransitionKernel_le_q_pow hd₁ hb₁ (by omega) hx.1.le hx.2.le; exact le_rfl])
      (hasSum_pow_sub_one_tail (qN_bounds hd₁ hb₁ hx.1.le hx.2.le).1
        (qN_lt_one_of_pos hd₁ hb₁ hx.1 hx.2.le) m).summable
  rw [← tsum_bdTransitionKernel_tail hd₁ hb₁ m hx]; exact hsum.hasSum

lemma tsum_bdTransitionKernel_Ico {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    ∑' i : ℕ, (if m₁ + 1 ≤ i ∧ i < m₂ + 1 then bdTransitionKernel b₁ d₁ i x else 0) =
      (lambda1 b₁ d₁ / b₁) * (1 / (1 - (d₁ / b₁) * x)) *
        (((1 - x) / (1 - (d₁ / b₁) * x)) ^ m₁ - ((1 - x) / (1 - (d₁ / b₁) * x)) ^ m₂) := by
  rw [tsum_Ico_of_tail hm (hasSum_bdTransitionKernel_tail hd₁ hb₁ m₁ hx)
    (hasSum_bdTransitionKernel_tail hd₁ hb₁ m₂ hx), mul_sub]

private lemma inLargeFamilyRange_top_floor_iff {lam1 tN r₁ : ℝ} (hr₁ : 0 < r₁) (i : ℕ) :
    inLargeFamilyRange lam1 tN (ENNReal.ofReal r₁) ⊤ i ↔
      Nat.floor (r₁ * Real.exp (lam1 * tN)) + 1 ≤ i := by
  rw [inLargeFamilyRange_top_iff hr₁ i, ← Nat.lt_iff_add_one_le,
    Nat.floor_lt (mul_pos hr₁ (Real.exp_pos _)).le]

private lemma inLargeFamilyRange_ofReal_bounds_iff {lam1 tN r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (i : ℕ) :
    inLargeFamilyRange lam1 tN (ENNReal.ofReal r₁) (ENNReal.ofReal r₂) i ↔
      Nat.floor (r₁ * Real.exp (lam1 * tN)) + 1 ≤ i ∧
        i < (Nat.ceil (r₂ * Real.exp (lam1 * tN)) - 1) + 1 := by
  rw [inLargeFamilyRange_ofReal_iff hr₁ hr₂.le i, ← Nat.lt_iff_add_one_le,
    Nat.floor_lt (mul_pos hr₁ (Real.exp_pos _)).le,
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos hr₂ (Real.exp_pos _))), Nat.lt_ceil]

private lemma floor_le_ceil_sub_one {r₁ r₂ A : ℝ} (hA : 0 < A) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) :
    Nat.floor (r₁ * A) ≤ Nat.ceil (r₂ * A) - 1 := by
  have : Nat.floor (r₁ * A) < Nat.ceil (r₂ * A) := by
    exact_mod_cast lt_of_le_of_lt (Nat.floor_le (mul_nonneg hr₁ hA.le))
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hr₁₂ hA) (Nat.le_ceil _))
  omega

lemma tsum_ite_mul_intervalIntegral {tN C B q : ℝ} (htN : 0 ≤ tN) (hB : 0 ≤ B)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (m₁ : ℕ) {T : ℕ → ℝ} {K : ℕ → ℝ → ℝ}
    (hT : ∀ {i : ℕ}, m₁ + 1 ≤ i → T i = C * ∫ u in (0 : ℝ)..tN, K i u)
    (hK_cont : ∀ i : ℕ, ContinuousOn (K i) (Set.Icc 0 tN))
    (hK_bd : ∀ {i : ℕ}, m₁ + 1 ≤ i → ∀ u ∈ Set.Ioo 0 tN, ‖K i u‖ ≤ B * q ^ (i - 1)) :
    ∑' i : ℕ, (if m₁ + 1 ≤ i then T i else 0) =
      C * ∫ u in Set.Ioo 0 tN, ∑' i : ℕ, (if m₁ + 1 ≤ i then K i u else 0) := by
  let F : ℕ → ℝ → ℝ := fun i u ↦ if m₁ + 1 ≤ i then K i u else 0
  have hF_int : ∀ i : ℕ, IntegrableOn (F i) (Set.Ioo 0 tN) := fun i ↦ by
    by_cases hi : m₁ + 1 ≤ i
    · exact ((hK_cont i).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun u _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm) measurableSet_Ioo
    · exact integrableOn_zero.congr_fun
        (fun u _ ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hi).symm) measurableSet_Ioo
  have hterm : ∀ i : ℕ,
      (if m₁ + 1 ≤ i then T i else 0) = C * ∫ u in Set.Ioo 0 tN, F i u := fun i ↦ by
    by_cases hi : m₁ + 1 ≤ i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hT hi, intervalIntegral.integral_of_le htN,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm
    · have hF0 : (fun u ↦ F i u) = fun _ ↦ 0 := funext fun _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hi
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hF0, integral_zero, mul_zero]
  have hnorm_sum : Summable fun i : ℕ ↦ ∫ u in Set.Ioo 0 tN, ‖F i u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) ((hasSum_pow_sub_one_tail hq0 hq1 0).summable.mul_left
        (B * volume.real (Set.Ioo 0 tN)))
    calc ∫ u in Set.Ioo 0 tN, ‖F i u‖
        ≤ ∫ _ in Set.Ioo 0 tN, B * (if 1 ≤ i then q ^ (i - 1) else 0) :=
          MeasureTheory.setIntegral_mono_on (hF_int i).norm
            (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo fun u hu ↦ by
              dsimp only [F]; split_ifs with hi hi1
              · exact hK_bd hi u hu
              · omega
              · rw [norm_zero]; exact mul_nonneg hB (pow_nonneg hq0 _)
              · rw [norm_zero, mul_zero]
      _ = B * volume.real (Set.Ioo 0 tN) * (if 1 ≤ i then q ^ (i - 1) else 0) := by
          rw [setIntegral_const, smul_eq_mul]; ring
  rw [tsum_congr hterm, tsum_mul_left,
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hnorm_sum]

lemma tsum_ite_Ico (f : ℕ → ℝ) (a b : ℕ) :
    ∑' i : ℕ, (if a ≤ i ∧ i < b then f i else 0) = ∑ i ∈ Finset.Ico a b, f i := by
  rw [tsum_eq_sum (s := Finset.Ico a b) fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr h) hi]
  exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hi) h

lemma continuousOn_bdTransitionKernel_exp {b₁ d₁ tN : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (i : ℕ) :
    ContinuousOn (fun s ↦ bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (tN - s))))
      (Set.Icc 0 tN) := by
  simp only [bdTransitionKernel_def]
  exact ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop)
    (ContinuousOn.pow (by fun_prop) _) fun s hs ↦ pow_ne_zero _
      (one_sub_db_mul_pos hd₁ hb₁ (exp_neg_sub_le_one (lambda1_pos hb₁).le hs.2)).ne')

lemma continuousOn_sensitiveTail {b₀ d₀ b₁ d₁ γ α t : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (N m : ℕ) :
    ContinuousOn (fun s : ℝ ↦
      (1 / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) *
        ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) /
          (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) ^ m *
        ((1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
          Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N))))
      (Set.Icc 0 (timeScale t N)) := by
  have hden : ∀ s ∈ Set.Icc 0 (timeScale t N),
      1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)) ≠ 0 := fun _ hs ↦
    (one_sub_db_mul_pos hd₁ hb₁ (exp_neg_sub_le_one (lambda1_pos hb₁).le hs.2)).ne'
  exact ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop) hden)
    (ContinuousOn.pow (ContinuousOn.div (by fun_prop) (by fun_prop) hden) _))
    (Continuous.continuousOn (by fun_prop))

lemma continuousOn_resistant_pow {c b₁ d₁ tN : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (k m : ℕ) :
    ContinuousOn (fun u : ℝ ↦
      (1 - Real.exp (-c * u)) /
        (Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) ^ k *
        ((1 - Real.exp (-lambda1 b₁ d₁ * (tN - u))) /
          (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (tN - u)))) ^ m) (Set.Icc 0 tN) :=
  ContinuousOn.mul (ContinuousOn.div (by fun_prop) (ContinuousOn.pow (by fun_prop) k)
    fun _ hu ↦ pow_ne_zero k (exp_neg_sub_den_pos_and_inv_le hd₁ hb₁ hu.2).1.ne')
    (ContinuousOn.pow (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ (hu : _ ∈ Set.Icc 0 tN) ↦
      (one_sub_db_mul_pos hd₁ hb₁ (exp_neg_sub_le_one (lambda1_pos hb₁).le hu.2)).ne') m)

lemma resistantIntegrand_div_one_sub_qN {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {tN u a num : ℝ} (hu : u ≤ tN) :
    (a / (Real.exp (-lambda1 b₁ d₁ * u) -
        (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) ^ 2 *
      (num / (1 - (1 - Real.exp (-lambda1 b₁ d₁ * (tN - u))) /
        (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (tN - u)))))) *
      Real.exp (-2 * lambda1 b₁ d₁ * tN) =
    (b₁ / lambda1 b₁ d₁) * Real.exp (-lambda1 b₁ d₁ * tN) *
      (a / (Real.exp (-lambda1 b₁ d₁ * u) -
        (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) * num) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hden := one_sub_db_mul_pos hd₁ hb₁ (exp_neg_sub_le_one hlam1.le hu)
  have hD := (exp_neg_sub_den_pos_and_inv_le hd₁ hb₁ hu).1
  have he23 : Real.exp (-lambda1 b₁ d₁ * u) * Real.exp (-lambda1 b₁ d₁ * (tN - u)) =
      Real.exp (-lambda1 b₁ d₁ * tN) := by rw [← Real.exp_add]; congr 1; ring
  have h1q : 1 - (1 - Real.exp (-lambda1 b₁ d₁ * (tN - u))) /
      (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (tN - u))) =
      (lambda1 b₁ d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN) /
        (Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) := by
    rw [qN_eq_one_sub hb₁pos hden.ne', sub_sub_cancel,
      ← mul_div_mul_left _ _ (Real.exp_pos (-lambda1 b₁ d₁ * u)).ne']
    congr 1; · rw [mul_left_comm, he23]
    · linear_combination -(d₁ / b₁) * he23
  rw [h1q, show Real.exp (-2 * lambda1 b₁ d₁ * tN) = Real.exp (-lambda1 b₁ d₁ * tN) ^ 2 by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  field_simp [hb₁pos.ne', hlam1.ne', hD.ne', (Real.exp_pos (-lambda1 b₁ d₁ * tN)).ne']

lemma tendsto_resistant_prefactor {b₀ d₀ b₁ d₁ : ℝ} (ω : ℝ) {γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hb₁ : d₁ < b₁) (hγ : 0 < γ) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω /
        ((1 - gammaSeq γ α N) *
          (lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀)))
      atTop (𝓝 (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀))) := by
  have hlim := (((tendsto_prefactor_ratio hb₀ hd₀ hα hγ).mul_const γ).mul_const ω).div
    (tendsto_const_nhds.add (tendsto_genParam_mul_delta0 hb₀ hd₀ hα hγ))
    (add_pos (lambda1_pos hb₁) (lambda0_pos hd₀)).ne'
  exact hlim.congr fun _ ↦ by simp only [Pi.div_apply, div_eq_mul_inv, mul_inv]; ring

lemma tendsto_largeInterval_of_repr
    {b₁ d₁ α t C_out LG : ℝ} (hb₁ : d₁ < b₁) (ht : 0 < t) (hLG : LG ≠ 0)
    {term : ℕ → ℕ → ℝ} {K : ℝ → ℝ} {KENN : ℝ≥0∞ → ℝ}
    (hKENN_top : KENN ⊤ = 0) (hKENN_coe : ∀ r : ℝ≥0, KENN (r : ℝ≥0∞) = K (r : ℝ))
    {pref : ℕ → ℝ} {G : ℕ → ℕ → ℝ} (hpref : Tendsto pref atTop (𝓝 (C_out / LG)))
    (hG : ∀ {r : ℝ}, 0 < r → ∀ {m : ℕ → ℕ},
      Tendsto (fun N : ℕ ↦ (m N : ℝ) * (N : ℝ) ^ (-(lambda1 b₁ d₁ * t))) atTop (𝓝 r) →
      Tendsto (fun N : ℕ ↦ G N (m N)) atTop (𝓝 (LG * K r)))
    (htop : ∀ {N : ℕ}, 2 ≤ N → ∀ m₁ : ℕ,
      (∑' i : ℕ, if m₁ + 1 ≤ i then term N i else 0) / (N : ℝ) ^ (1 - α) = pref N * G N m₁)
    (hIco : ∀ {N : ℕ}, 2 ≤ N → ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      (∑ i ∈ Finset.Ico (m₁ + 1) (m₂ + 1), term N i) / (N : ℝ) ^ (1 - α) =
        pref N * (G N m₁ - G N m₂))
    {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) : by
    classical
    exact Tendsto (fun N : ℕ ↦ (∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N)
        x₁ x₂ i then term N i else 0) / (N : ℝ) ^ (1 - α))
      atTop (𝓝 (C_out * (KENN x₁ - KENN x₂))) := by
  classical
  have hlam1 := lambda1_pos hb₁
  induction x₁ using ENNReal.recTopCoe with
  | top => exact absurd rfl hx₁₂.ne_top
  | coe r₁ =>
    have hr₁ : (0 : ℝ) < (r₁ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx₁)
    have hfl : ∀ {N : ℕ}, 1 ≤ N → ∀ r : ℝ,
        r * Real.exp (lambda1 b₁ d₁ * timeScale t N) = r * (N : ℝ) ^ (lambda1 b₁ d₁ * t) :=
      fun hN r ↦ by rw [exp_mul_timeScale (lambda1 b₁ d₁) t hN]
    induction x₂ using ENNReal.recTopCoe with
    | top =>
      rw [hKENN_coe, hKENN_top, sub_zero]
      have hlim := hpref.mul (hG hr₁ (tendsto_floor_mul_rpow_neg (mul_pos hlam1 ht) hr₁))
      rw [show (C_out / LG) * (LG * K r₁) = C_out * K r₁ by field_simp [hLG]] at hlim
      refine hlim.congr' (eventually_ge_atTop 2 |>.mono fun N hN2 ↦ ?_)
      have hsum_eq : (∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N)
            (r₁ : ℝ≥0∞) ⊤ i then term N i else 0) =
          ∑' i : ℕ, if Nat.floor ((r₁ : ℝ) * Real.exp (lambda1 b₁ d₁ * timeScale t N)) + 1 ≤ i then
            term N i else 0 := tsum_congr fun _ ↦ ite_congr
          (by rw [← ENNReal.ofReal_coe_nnreal, inLargeFamilyRange_top_floor_iff hr₁])
          (fun _ ↦ rfl) fun _ ↦ rfl
      dsimp only; rw [hsum_eq, htop hN2 _, hfl (by omega) _]
    | coe r₂ =>
      have hr₂ : (0 : ℝ) < (r₂ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (hx₁.trans hx₁₂))
      have hr₁₂ : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hx₁₂
      rw [hKENN_coe, hKENN_coe]
      have hlim := hpref.mul ((hG hr₁ (tendsto_floor_mul_rpow_neg (mul_pos hlam1 ht) hr₁)).sub
        (hG hr₂ (tendsto_ceil_sub_one_mul_rpow_neg (mul_pos hlam1 ht) hr₂)))
      rw [show (C_out / LG) * (LG * K r₁ - LG * K r₂) = C_out * (K r₁ - K r₂) by
        field_simp [hLG]] at hlim
      refine hlim.congr' (eventually_ge_atTop 2 |>.mono fun N hN2 ↦ ?_)
      have hsum_eq : (∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N)
            (r₁ : ℝ≥0∞) (r₂ : ℝ≥0∞) i then term N i else 0) =
          ∑ i ∈ Finset.Ico (Nat.floor ((r₁ : ℝ) * Real.exp (lambda1 b₁ d₁ * timeScale t N)) + 1)
              (Nat.ceil ((r₂ : ℝ) * Real.exp (lambda1 b₁ d₁ * timeScale t N)) - 1 + 1),
            term N i := by
        rw [← tsum_ite_Ico]; exact tsum_congr fun _ ↦ ite_congr
          (by rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            inLargeFamilyRange_ofReal_bounds_iff hr₁ hr₂]) (fun _ ↦ rfl) fun _ ↦ rfl
      dsimp only; rw [hsum_eq, hIco hN2 (floor_le_ceil_sub_one (Real.exp_pos _) hr₁.le hr₁₂),
        hfl (by omega) _, hfl (by omega) _]

end Helpers

/-! ### Nonnegativity and exponential-density form of `P(N, i)` and `Q(N, i)` -/

/-- Nonnegativity of `resistantSingleTerm` for `0 < b₀ < d₀`, `0 ≤ d₁ < b₁`, `0 ≤ ω, γ, t`,
and `gammaSeq γ α N ≤ 1`. -/
theorem resistantSingleTerm_nonneg
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 ≤ ω) (hγ : 0 ≤ γ) (ht : 0 ≤ t) {N : ℕ}
    (hγN : gammaSeq γ α N ≤ 1) (i : ℕ) :
    0 ≤ resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i := by
  by_cases hN0 : N = 0
  · subst hN0; simp [resistantSingleTerm_apply, timeScale_apply]
  · have hN := Nat.pos_of_ne_zero hN0
    have hx := genParam_bounds_of_Icc hb₀ hd₀
      (by rw [gammaSeq_apply]; exact div_nonneg hγ (Real.rpow_nonneg (Nat.cast_nonneg N) α)) hγN
    have hδ := delta0_pos hb₀ hd₀; have hlam1 := lambda1_pos hb₁
    have : 0 ≤ 1 - genParam b₀ d₀ (gammaSeq γ α N) := sub_nonneg.mpr hx.2
    have : 0 ≤ 1 - gammaSeq γ α N := sub_nonneg.mpr hγN
    rw [resistantSingleTerm_apply]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (timeScale_nonneg ht hN)
      fun s hs ↦ mul_nonneg (sfsPartialIntegral_bounds hd₁ hb₁ i
        (Real.one_le_exp (mul_nonneg hlam1.le (sub_nonneg.mpr hs.2)))).1 (Real.exp_pos _).le)

/-- Rewriting `resistantSingleTerm` for `N ≥ 1` and `γ_N ∈ (0, 1)` as `N * ℙ(A₁^N)` times the
integral against the exponential density `δ₀ x_N e^{-δ₀ x_N s}`. -/
theorem resistantSingleTerm_eq_exp_integral
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) {N : ℕ} (hN : 1 ≤ N)
    (hγN : gammaSeq γ α N ∈ Set.Ioo 0 1) (i : ℕ) :
    resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i =
      (N : ℝ) *
        ((1 - genParam b₀ d₀ (gammaSeq γ α N)) * gammaSeq γ α N /
          (genParam b₀ d₀ (gammaSeq γ α N) * (1 - gammaSeq γ α N))) *
        ∫ s in (0 : ℝ)..timeScale t N,
          ω * Real.exp (lambda1 b₁ d₁ * (timeScale t N - s)) *
            sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) *
            (delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N) *
              Real.exp (-(delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N) * s))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx_ne := (genParam_bounds hb₀ hd₀ hγN).1.ne'; have h1g_ne := (sub_pos.mpr hγN.2).ne'
  have hfactor : ∀ s : ℝ,
      ω * Real.exp (lambda1 b₁ d₁ * (timeScale t N - s)) *
          sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) *
          (delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N) *
            Real.exp (-(delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N) * s))) =
        (ω * Real.exp (lambda1 b₁ d₁ * timeScale t N) *
            (delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N))) *
          (sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) *
            Real.exp (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * s)) := by
    intro s
    have hprod : Real.exp (lambda1 b₁ d₁ * (timeScale t N - s)) *
          Real.exp (-(delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N) * s)) =
        Real.exp (lambda1 b₁ d₁ * timeScale t N) *
          Real.exp (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination ω * (delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)) *
      sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) * hprod
  have hrpow : (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) =
      (N : ℝ) * (N : ℝ) ^ (-α) * (N : ℝ) ^ (lambda1 b₁ d₁ * t) := by
    rw [show 1 + lambda1 b₁ d₁ * t - α = 1 + -α + lambda1 b₁ d₁ * t by ring,
      Real.rpow_add hNpos, Real.rpow_add hNpos, Real.rpow_one]
  simp_rw [hfactor, intervalIntegral.integral_const_mul]
  rw [resistantSingleTerm_apply, exp_mul_timeScale (lambda1 b₁ d₁) t hN, hrpow,
    Real.rpow_neg hNpos.le α, gammaSeq_apply]
  rw [gammaSeq_apply] at h1g_ne hx_ne
  field_simp [hx_ne, h1g_ne, (Real.rpow_pos_of_pos hNpos α).ne']; ring

/-- Nonnegativity of `sensitiveSingleTerm` for `0 < b₀ < d₀`, `0 ≤ d₁ < b₁`, `0 ≤ ω, γ, t`,
and `gammaSeq γ α N ≤ 1`. -/
theorem sensitiveSingleTerm_nonneg
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 ≤ ω) (hγ : 0 ≤ γ) (ht : 0 ≤ t) {N : ℕ}
    (hγN : gammaSeq γ α N ≤ 1) (i : ℕ) :
    0 ≤ sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i := by
  by_cases hN0 : N = 0
  · subst hN0; simp [sensitiveSingleTerm_apply, timeScale_apply]
  · have hN := Nat.pos_of_ne_zero hN0
    have hγ0 : 0 ≤ gammaSeq γ α N := by
      rw [gammaSeq_apply]; exact div_nonneg hγ (Real.rpow_nonneg (Nat.cast_nonneg N) α)
    have hx := genParam_bounds_of_Icc hb₀ hd₀ hγ0 hγN
    have hδ := delta0_pos hb₀ hd₀; have hb₁pos := lt_of_le_of_lt hd₁ hb₁
    have h1x : 0 ≤ 1 - genParam b₀ d₀ (gammaSeq γ α N) := sub_nonneg.mpr hx.2
    have h1g : 0 ≤ 1 - gammaSeq γ α N := sub_nonneg.mpr hγN
    rw [sensitiveSingleTerm_apply]
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (timeScale_nonneg ht hN) fun s hs ↦ ?_)
    have hy1 := exp_neg_sub_le_one (lambda1_pos hb₁).le hs.2
    have hκ : 0 ≤ bdTransitionKernel b₁ d₁ i
        (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) := by
      rw [bdTransitionKernel_apply]; have hden := one_sub_db_mul_pos hd₁ hb₁ hy1
      have h1y := sub_nonneg.mpr hy1; positivity
    have : 0 ≤ s := hs.1; positivity

/-! ### Fixed-frequency limit for `P(N, i)` (Eq. `conv:delta`) -/

private lemma continuousOn_sfsPartialIntegral {b₁ d₁ : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (i : ℕ) :
    ContinuousOn (sfsPartialIntegral b₁ d₁ i) (Set.Ici 1) := by
  have hdb : d₁ / b₁ < 1 := (div_lt_one (lt_of_le_of_lt hd₁ hb₁)).mpr hb₁
  let g : ℝ → ℝ := fun y ↦ (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := ContinuousOn.mul (ContinuousOn.div (by fun_prop)
    (by fun_prop) fun _ hy ↦ (one_sub_db_mul_pos hd₁ hb₁ hy.2).ne')
    (continuous_pow (i - 1)).continuousOn
  have hg_int : IntegrableOn g (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]; exact hg_cont.integrableOn_Icc
  have hprim : ContinuousOn (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, g y) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hg_int
  rw [show sfsPartialIntegral b₁ d₁ i =
    (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, g y) ∘ (fun x : ℝ ↦ (x - 1) / (x - d₁ / b₁)) from
    funext fun x ↦ sfsPartialIntegral_apply b₁ d₁ i x]
  exact hprim.comp (ContinuousOn.div (by fun_prop) (by fun_prop) fun x (hx : 1 ≤ x) ↦ by linarith)
    fun x (hx : 1 ≤ x) ↦ have hd : 0 < x - d₁ / b₁ := by linarith
      ⟨div_nonneg (sub_nonneg.mpr hx) hd.le, (div_le_one hd).mpr (by linarith)⟩

/-- Fixed-frequency asymptotic limit for `P(N, i)` (`\label{conv:delta}`, `main.tex:553`):
for `1 ≤ i` and `0 < t`,
`P(N, i) / N^{1 + λ₁ t - α} → 2 b₀ ω γ I(i) / (λ₀ + λ₁)`. -/
theorem tendsto_resistantSingleTerm_fixed
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hγ : 0 < γ) (hα : 0 < α) (ht : 0 < t) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto
      (fun N : ℕ ↦
        resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i / (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α))
      atTop
      (𝓝 (2 * b₀ * ω * γ * sfsShapeIntegral b₁ d₁ i / (lambda0 b₀ d₀ + lambda1 b₁ d₁))) := by
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  have hI_pos := sfsShapeIntegral_pos hd₁ hb₁ hi
  let f : ℕ → ℝ → ℝ := fun N s ↦
    sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) *
      Real.exp (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * s)
  let g : ℝ → ℝ := fun s ↦
    sfsShapeIntegral b₁ d₁ i * Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)
  have hf_cont : ∀ᶠ N in atTop, ContinuousOn (f N) (Set.Ioc 0 (timeScale t N)) :=
    eventually_ge_atTop 1 |>.mono fun _ _ ↦
      ContinuousOn.mul ((continuousOn_sfsPartialIntegral hd₁ hb₁ i).comp (by fun_prop)
        fun _ hs ↦ Real.one_le_exp (mul_nonneg hlam1.le (sub_nonneg.mpr hs.2)))
        (Continuous.continuousOn (by fun_prop))
  have hbound : ∀ᶠ N in atTop, ∀ s ∈ Set.Ioc 0 (timeScale t N),
      ‖f N s‖ ≤ sfsShapeIntegral b₁ d₁ i * Real.exp (-lambda1 b₁ d₁ * s) := by
    filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hγN s hs
    have hx := (genParam_bounds hb₀ hd₀ hγN).1; have hδ := delta0_pos hb₀ hd₀
    have hh := sfsPartialIntegral_bounds hd₁ hb₁ i
      (Real.one_le_exp (mul_nonneg hlam1.le (sub_nonneg.mpr hs.2)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh.1 (Real.exp_pos _).le)]
    exact mul_le_mul hh.2 (Real.exp_le_exp.mpr (by nlinarith [hs.1, mul_pos hx hδ]))
      (Real.exp_pos _).le hI_pos.le
  have hlim : ∀ s ∈ Set.Ioi (0 : ℝ), Tendsto (fun N ↦ f N s) atTop (𝓝 (g s)) := fun s _ ↦
    ((tendsto_sfsPartialIntegral hd₁ hb₁ i).comp (Real.tendsto_exp_atTop.comp
      (((tendsto_timeScale_atTop ht).atTop_add tendsto_const_nhds).const_mul_atTop hlam1))).mul
      ((Real.continuous_exp.tendsto _).comp (((tendsto_const_nhds.add
        (tendsto_genParam_mul_delta0 hb₀ hd₀ hα hγ)).neg).mul_const s))
  have hint_lim := tendsto_intervalIntegral_timeScale_of_dom ht hf_cont
    ((exp_neg_integrableOn_Ioi 0 hlam1).const_mul (sfsShapeIntegral b₁ d₁ i)) hbound
    (fun s _ ↦ mul_nonneg hI_pos.le (Real.exp_pos _).le) hlim
  have hg_eval : ∫ s in Set.Ioi (0 : ℝ), g s =
      sfsShapeIntegral b₁ d₁ i / (lambda0 b₀ d₀ + lambda1 b₁ d₁) := by
    have hIoi := integral_exp_mul_Ioi (a := -(lambda1 b₁ d₁ + lambda0 b₀ d₀)) (by linarith) 0
    simp only [mul_zero, Real.exp_zero] at hIoi
    rw [show (∫ s in Set.Ioi (0 : ℝ), g s) = sfsShapeIntegral b₁ d₁ i *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s) from
      integral_const_mul _ _, hIoi]; field_simp [(add_pos hlam0 hlam1).ne']; ring
  rw [hg_eval] at hint_lim
  have hpref : Tendsto (fun N : ℕ ↦ delta0 b₀ d₀ *
        (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω / (1 - gammaSeq γ α N))
      atTop (𝓝 (2 * b₀ * γ * ω)) :=
    (((tendsto_prefactor_ratio hb₀ hd₀ hα hγ).mul_const γ).mul_const ω).congr fun _ ↦ by ring
  have hprod := hpref.mul hint_lim
  rw [show 2 * b₀ * γ * ω * (sfsShapeIntegral b₁ d₁ i / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) =
    2 * b₀ * ω * γ * sfsShapeIntegral b₁ d₁ i / (lambda0 b₀ d₀ + lambda1 b₁ d₁) by ring] at hprod
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  have hrpow := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) (1 + lambda1 b₁ d₁ * t - α)).ne'
  dsimp only [f]; rw [resistantSingleTerm_apply, mul_assoc (_ ^ _), mul_div_cancel_left₀ _ hrpow]


end Papers.arxiv_2303_04069
