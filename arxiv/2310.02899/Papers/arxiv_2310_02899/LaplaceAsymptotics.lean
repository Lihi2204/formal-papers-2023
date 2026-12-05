module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02899.BesselPartition
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.TiltingTaylor

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Multivariate Laplace Asymptotics for Local Gibbs Weights

Normalization prefactors (`besselPrefactor`), local weights (`localWeightN`), limiting weights
(`limitingWeightIntegral`), canonical weight constants (`canonicalWeightConst`), the repaired exact
multivariate Laplace asymptotics theorem (`tendsto_localWeightN`), and the literal `main.tex:594`
counterexample (`exact_asymptotics_literal_594_counterexample`) for `arXiv:2310.02899v1`, proved
under standard Lean axioms.

## Main declarations

- Weights and prefactors: `besselPrefactor`, `besselPrefactor_pos`, `localWeightN`,
  `limitingWeightIntegral`, `limitingWeightIntegral_eq_triple_integral`,
  `limitingWeightIntegral_pos`, `canonicalWeightConst`, `canonicalWeightConst_pos`,
  `limitingWeightIntegral_eq_div_rpow`.
- Exact asymptotics: `tendsto_localWeightN`.
- Literal `main.tex:594` counterexample: `exact_asymptotics_literal_594_counterexample`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `thm:exact asymptotics` (`main.tex:589-596`, `1438-1530`): `besselPrefactor`, `localWeightN`,
  `limitingWeightIntegral`, `tendsto_localWeightN`.
- Canonical weight factorization (`main.tex:603-609`, `634-643`): `canonicalWeightConst`,
  `limitingWeightIntegral_pos`, `canonicalWeightConst_pos`, `limitingWeightIntegral_eq_div_rpow`.

## Formalization Notes

- At `main.tex:594` and `603`, the prefactor retains the spurious `n^2` from `main.tex:529`,
  causing the literal LHS to diverge to `+∞`.
- At `main.tex:1448`, folding `[0, π]²` into `[-π/2, π/2]²` drops the exact factor `1 / 2` (two
  positive quadrants `[0, π/2]² ∪ [π/2, π]²` equal half of the four-quadrant integral over
  `[-π/2, π/2]²`), making the literal `main.tex:594` RHS twice the true limit; both discrepancies
  are refuted in `exact_asymptotics_literal_594_counterexample`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2310_02899

/-! ### Normalization Prefactors and Limiting Weights -/

section PrefactorsAndWeights

/-- Repaired Bessel normalization prefactor (without the spurious `n^2` factor from
`main.tex:529, 594`). -/
noncomputable def besselPrefactor (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (2 * n - 1) * (n : ℝ) ^ (n - 2) * (n.factorial : ℝ) *
      ((2 * n).choose 2 : ℝ) * Real.exp (-(n - 1 : ℝ))) /
    (((2 * n).factorial : ℝ) * Real.pi ^ 2)

/-- Definitional expansion of `besselPrefactor`. -/
theorem besselPrefactor_def (n : ℕ) :
    besselPrefactor n =
      ((2 : ℝ) ^ (2 * n - 1) * (n : ℝ) ^ (n - 2) * (n.factorial : ℝ) *
          ((2 * n).choose 2 : ℝ) * Real.exp (-(n - 1 : ℝ))) /
        (((2 * n).factorial : ℝ) * Real.pi ^ 2) := by rfl

/-- Strict positivity of `besselPrefactor n` for `2 ≤ n`. -/
theorem besselPrefactor_pos {n : ℕ} (hn : 2 ≤ n) : 0 < besselPrefactor n := by
  rw [besselPrefactor_def]
  have hch : 0 < ((2 * n).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfac1 : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < (2 * n).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpi : (0 : ℝ) < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  positivity

/-- Repaired finite-volume local weight `W_n^g(m*, δ)` (`main.tex:603`, without the spurious
`n^2` factor). -/
noncomputable def localWeightN (g : ℝ → ℝ) (mStar : ℝ) (k : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
      ∫ m in (mStar - δ)..(mStar + δ),
        Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n) /
    (Real.exp ((n : ℝ) * tiltingFn g mStar) * besselPrefactor n)

/-- Definitional expansion of `localWeightN`. -/
theorem localWeightN_def (g : ℝ → ℝ) (mStar : ℝ) (k : ℕ) (δ : ℝ) (n : ℕ) :
    localWeightN g mStar k δ n =
      ((n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
          ∫ m in (mStar - δ)..(mStar + δ),
            Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n) /
        (Real.exp ((n : ℝ) * tiltingFn g mStar) * besselPrefactor n) := by rfl

/-- Repaired limiting local weight `W^g(m*)` with the exact `1 / 2` folding factor
(`main.tex:594, 608`). -/
noncomputable def limitingWeightIntegral (g : ℝ → ℝ) (mStar : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.exp (g mStar) / (Real.exp (tiltingFn g mStar) * Real.sqrt (1 - mStar ^ 2))) *
    (∫ θ₁ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2)) *
    (∫ θ₂ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2)) *
    (∫ u : ℝ, Real.exp ((1 / ((2 * k).factorial : ℝ)) *
      iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k)))

/-- Definitional expansion of `limitingWeightIntegral`. -/
theorem limitingWeightIntegral_def (g : ℝ → ℝ) (mStar : ℝ) (k : ℕ) :
    limitingWeightIntegral g mStar k =
      (1 / 2 : ℝ) *
        (Real.exp (g mStar) / (Real.exp (tiltingFn g mStar) * Real.sqrt (1 - mStar ^ 2))) *
        (∫ θ₁ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2)) *
        (∫ θ₂ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2)) *
        (∫ u : ℝ, Real.exp ((1 / ((2 * k).factorial : ℝ)) *
          iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k))) := by rfl

/-- Canonical `g`-independent weight constant `C^k(m*)` with the exact `1 / 2` folding factor
(`main.tex:638`). -/
noncomputable def canonicalWeightConst (k : ℕ) (mStar : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (1 / (Real.exp (tiltingFn (fun _ ↦ 0) mStar) * Real.sqrt (1 - mStar ^ 2))) *
    (∫ θ₁ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2)) *
    (∫ θ₂ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2)) *
    (∫ u : ℝ, Real.exp (-(u ^ (2 * k) / ((2 * k).factorial : ℝ))))

/-- Definitional expansion of `canonicalWeightConst`. -/
theorem canonicalWeightConst_def (k : ℕ) (mStar : ℝ) :
    canonicalWeightConst k mStar =
      (1 / 2 : ℝ) *
        (1 / (Real.exp (tiltingFn (fun _ ↦ 0) mStar) * Real.sqrt (1 - mStar ^ 2))) *
        (∫ θ₁ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2)) *
        (∫ θ₂ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2)) *
        (∫ u : ℝ, Real.exp (-(u ^ (2 * k) / ((2 * k).factorial : ℝ)))) := by rfl

/-- Representation of `limitingWeightIntegral` as an iterated triple integral over `ℝ³`. -/
theorem limitingWeightIntegral_eq_triple_integral (g : ℝ → ℝ) (mStar : ℝ) (k : ℕ) :
    limitingWeightIntegral g mStar k =
      (1 / 2 : ℝ) *
        (Real.exp (g mStar) / (Real.exp (tiltingFn g mStar) * Real.sqrt (1 - mStar ^ 2))) *
        ∫ u : ℝ, ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
          Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
            (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
            (1 / ((2 * k).factorial : ℝ)) *
              iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k)) := by
  let f₁ : ℝ → ℝ := fun θ₁ ↦ Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2)
  let f₂ : ℝ → ℝ := fun θ₂ ↦ Real.exp ((1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2)
  let f₃ : ℝ → ℝ := fun u ↦ Real.exp ((1 / ((2 * k).factorial : ℝ)) *
    iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k))
  have hsplit : ∀ u θ₁ : ℝ,
      (∫ θ₂ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
        (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
        (1 / ((2 * k).factorial : ℝ)) *
          iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k))) =
      (f₃ u * f₁ θ₁) * (∫ θ₂ : ℝ, f₂ θ₂) := fun u θ₁ ↦ by
    rw [show (fun θ₂ : ℝ ↦ Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
          (1 / ((2 * k).factorial : ℝ)) *
            iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k))) =
        fun θ₂ ↦ (f₃ u * f₁ θ₁) * f₂ θ₂ by
      funext θ₂; simp only [f₁, f₂, f₃, ← Real.exp_add]; congr 1; ring,
      integral_const_mul]
  rw [limitingWeightIntegral_def]
  simp_rw [hsplit, integral_mul_const, integral_const_mul, integral_mul_const]
  ring

private lemma integrable_exp_neg_mul_pow_even {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * u ^ (2 * k))) := by
  refine ((integrable_exp_neg_mul_sq hc).const_mul (Real.exp c)).mono'
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow (2 * k)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpow_nn : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k
  have hsq : u ^ 2 ≤ 1 + u ^ (2 * k) := by
    by_cases hu : |u| ≤ 1
    · have : u ^ 2 ≤ 1 := by
        rw [← sq_abs u]; exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq (one_pow 2)
      linarith
    · push Not at hu
      have h2 : |u| ^ 2 ≤ |u| ^ (2 * k) := pow_le_pow_right₀ hu.le (by omega)
      rw [sq_abs, show |u| ^ (2 * k) = u ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs]] at h2
      linarith
  nlinarith

private lemma integral_exp_neg_mul_pow_even_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∫ u : ℝ, Real.exp (-c * u ^ (2 * k)) :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow (2 * k))))
    (integrable_exp_neg_mul_pow_even hc hk) (fun _ ↦ (Real.exp_pos _).le) (by simp)

private lemma integral_exp_mul_sq_pos {a : ℝ} (ha : a < 0) :
    0 < ∫ x : ℝ, Real.exp (a * x ^ 2) := by
  simpa using integral_exp_neg_mul_pow_even_pos (neg_pos.mpr ha) (k := 1) le_rfl

/-- Strict positivity of `limitingWeightIntegral g mStar k` at a maximum of type `k`. -/
theorem limitingWeightIntegral_pos {g : ℝ → ℝ} {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) :
    0 < limitingWeightIntegral g mStar k := by
  rcases isMaxOfType_iff.mp hmax with ⟨hk, hm, hD_neg, _⟩
  rw [limitingWeightIntegral_def]
  have h1m : 0 < 1 - mStar ^ 2 := by nlinarith [hm.1, hm.2]
  have hpref : 0 < Real.exp (g mStar) /
      (Real.exp (tiltingFn g mStar) * Real.sqrt (1 - mStar ^ 2)) :=
    div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr h1m))
  have hI1 : 0 < ∫ θ₁ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2) :=
    integral_exp_mul_sq_pos (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial22_neg hm))
  have hI2 : 0 < ∫ θ₂ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2) :=
    integral_exp_mul_sq_pos (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial33_neg hm))
  have hI3 : 0 < ∫ u : ℝ, Real.exp ((1 / ((2 * k).factorial : ℝ)) *
      iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k)) := by
    have hcoeff_neg : (1 / ((2 * k).factorial : ℝ)) *
        iteratedDeriv (2 * k) (tiltingFn g) mStar < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hD_neg
    simpa using integral_exp_neg_mul_pow_even_pos (neg_pos.mpr hcoeff_neg) hk
  positivity

/-- Strict positivity of `canonicalWeightConst k mStar` for `1 ≤ k` and `mStar ∈ (-1, 1)`. -/
theorem canonicalWeightConst_pos {k : ℕ} (hk : 1 ≤ k) {mStar : ℝ}
    (hm : mStar ∈ Ioo (-1 : ℝ) 1) :
    0 < canonicalWeightConst k mStar := by
  rw [canonicalWeightConst_def]
  have h1m : 0 < 1 - mStar ^ 2 := by nlinarith [hm.1, hm.2]
  have hpref : 0 < 1 / (Real.exp (tiltingFn (fun _ ↦ 0) mStar) * Real.sqrt (1 - mStar ^ 2)) :=
    div_pos one_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr h1m))
  have hI1 : 0 < ∫ θ₁ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2) :=
    integral_exp_mul_sq_pos (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial22_neg hm))
  have hI2 : 0 < ∫ θ₂ : ℝ, Real.exp ((1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2) :=
    integral_exp_mul_sq_pos (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial33_neg hm))
  have hI3 : 0 < ∫ u : ℝ, Real.exp (-(u ^ (2 * k) / ((2 * k).factorial : ℝ))) := by
    have heq : (fun u : ℝ ↦ Real.exp (-(u ^ (2 * k) / ((2 * k).factorial : ℝ)))) =
        fun u ↦ Real.exp (-(1 / ((2 * k).factorial : ℝ)) * u ^ (2 * k)) := by
      funext u; congr 1; ring
    rw [heq]; exact integral_exp_neg_mul_pow_even_pos (by positivity) hk
  positivity

/-- Factorization `W^g(m*) = C^k(m*) / |∂^{2k} ψ^g(m*)|^{1/(2k)}` (`main.tex:634, 642`). -/
theorem limitingWeightIntegral_eq_div_rpow {g : ℝ → ℝ} {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) :
    limitingWeightIntegral g mStar k =
      canonicalWeightConst k mStar /
        |iteratedDeriv (2 * k) (tiltingFn g) mStar| ^ ((1 : ℝ) / (2 * k)) := by
  rcases isMaxOfType_iff.mp hmax with ⟨hk, _, hD_neg, _⟩
  let D : ℝ := iteratedDeriv (2 * k) (tiltingFn g) mStar
  have habs_D_pos : 0 < |D| := abs_pos.mpr hD_neg.ne
  let s : ℝ := |D| ^ ((1 : ℝ) / (2 * k))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos habs_D_pos _
  have hs_pow : s ^ (2 * k) = -D := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show s = |D| ^ ((1 : ℝ) / (2 * k)) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul habs_D_pos.le,
      show (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 by push_cast; field_simp [hk_ne],
      Real.rpow_one, abs_of_neg hD_neg]
  have hchange :
      (∫ u : ℝ, Real.exp ((1 / ((2 * k).factorial : ℝ)) * D * u ^ (2 * k))) =
        (∫ u : ℝ, Real.exp (-(u ^ (2 * k) / ((2 * k).factorial : ℝ)))) / s := by
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ Real.exp (-(x ^ (2 * k) / ((2 * k).factorial : ℝ)))) s
    rw [show (fun u : ℝ ↦ Real.exp (-((s * u) ^ (2 * k) / ((2 * k).factorial : ℝ)))) =
        fun u ↦ Real.exp ((1 / ((2 * k).factorial : ℝ)) * D * u ^ (2 * k)) by
          funext u; rw [mul_pow, hs_pow]; congr 1; ring,
      abs_inv, abs_of_pos hs_pos, smul_eq_mul, inv_mul_eq_div] at hcomp
    exact hcomp
  have hexp_ratio :
      Real.exp (g mStar) / (Real.exp (tiltingFn g mStar) * Real.sqrt (1 - mStar ^ 2)) =
        1 / (Real.exp (tiltingFn (fun _ ↦ 0) mStar) * Real.sqrt (1 - mStar ^ 2)) := by
    rw [show tiltingFn g mStar = g mStar + tiltingFn (fun _ ↦ 0) mStar by
      rw [tiltingFn_def, tiltingFn_def]; ring, Real.exp_add]
    field_simp [Real.exp_ne_zero _]
  rw [limitingWeightIntegral_def, canonicalWeightConst_def, hexp_ratio, hchange]
  change _ = _ / s
  ring

end PrefactorsAndWeights

/-! ### Quadrant Folding and Exponential Dominance -/

section QuadrantAndDominance

private lemma intervalIntegral_even_symm {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ x, f (-x) = f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 2 * ∫ x in (0 : ℝ)..a, f x := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-a) 0)
    (hf.intervalIntegrable (μ := volume) 0 a)).symm
  have hneg : ∫ x in (-a)..0, f x = ∫ x in (0 : ℝ)..a, f x := by
    have h := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := a)
    simp only [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ ↦ heven x
  rw [hsplit, hneg]; ring

private lemma bessel_quadrant_folding {n : ℕ} (hn : 2 ≤ n) (m : ℝ) :
    (∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
        Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m 1 θ₁ θ₂) ^ (2 * n - 2)) =
      (1 / 2 : ℝ) *
        (∫ θ₁ in (-(Real.pi / 2))..(Real.pi / 2), ∫ θ₂ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m 1 θ₁ θ₂) ^ (2 * n - 2)) -
        (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ₁ * Real.cos θ₂ * (angularAmplitude m 1 (θ₁ + Real.pi / 2) θ₂) ^ (2 * n - 2)) -
        (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
          Real.cos θ₁ * Real.sin θ₂ *
            (angularAmplitude m 1 θ₁ (θ₂ + Real.pi / 2)) ^ (2 * n - 2)) := by
  let F : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦
    Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m 1 θ₁ θ₂) ^ (2 * n - 2)
  have hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2 :=
    ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).mul
      ((continuous_angularAmplitude m 1).pow (2 * n - 2))
  have hF_inner : ∀ a b : ℝ, Continuous fun θ₁ : ℝ ↦ ∫ θ₂ in a..b, F θ₁ θ₂ := fun a b ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont a b
  have hF_pi : ∀ θ₁ θ₂ : ℝ, F (Real.pi - θ₁) (Real.pi - θ₂) = F θ₁ θ₂ := fun θ₁ θ₂ ↦ by
    have hev : Even (2 * n - 2) := ⟨n - 1, by omega⟩
    have hamp : angularAmplitude m 1 (Real.pi - θ₁) (Real.pi - θ₂) =
        -angularAmplitude m 1 θ₁ θ₂ := by
      rw [angularAmplitude_def, angularAmplitude_def, Real.cos_pi_sub, Real.cos_pi_sub]; ring
    simp only [F, Real.cos_pi_sub, hamp, hev.neg_pow]; ring
  have hsplit_inner : ∀ θ₁ : ℝ, (∫ θ₂ in (0 : ℝ)..Real.pi, F θ₁ θ₂) =
      (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂) +
        ∫ θ₂ in (Real.pi / 2)..Real.pi, F θ₁ θ₂ := fun θ₁ ↦
    (intervalIntegral.integral_add_adjacent_intervals
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (μ := volume) _ _)).symm
  have hsplit_all :
      (∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi, F θ₁ θ₂) =
        (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂) +
        (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (Real.pi / 2)..Real.pi, F θ₁ θ₂) +
        (∫ θ₁ in (Real.pi / 2)..Real.pi, ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂) +
        (∫ θ₁ in (Real.pi / 2)..Real.pi, ∫ θ₂ in (Real.pi / 2)..Real.pi, F θ₁ θ₂) := by
    rw [(intervalIntegral.integral_add_adjacent_intervals
      ((hF_inner 0 Real.pi).intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      ((hF_inner 0 Real.pi).intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm]
    simp_rw [hsplit_inner]
    rw [intervalIntegral.integral_add ((hF_inner _ _).intervalIntegrable (μ := volume) _ _)
        ((hF_inner _ _).intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_add ((hF_inner _ _).intervalIntegrable (μ := volume) _ _)
        ((hF_inner _ _).intervalIntegrable (μ := volume) _ _)]
    ring
  have hQ11 :
      (∫ θ₁ in (Real.pi / 2)..Real.pi, ∫ θ₂ in (Real.pi / 2)..Real.pi, F θ₁ θ₂) =
        ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂ := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun θ₁ ↦ ∫ θ₂ in (Real.pi / 2)..Real.pi, F θ₁ θ₂) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    have h2 := intervalIntegral.integral_comp_sub_left (fun θ₂ ↦ F (Real.pi - θ₁) θ₂) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h2
    rw [← h2]; exact intervalIntegral.integral_congr fun θ₂ _ ↦ hF_pi θ₁ θ₂
  have hsymm :
      (∫ θ₁ in (-(Real.pi / 2))..(Real.pi / 2), ∫ θ₂ in (-(Real.pi / 2))..(Real.pi / 2), F θ₁ θ₂) =
        4 * ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂ := by
    have h1 : ∀ θ₁ : ℝ, (∫ θ₂ in (-(Real.pi / 2))..(Real.pi / 2), F θ₁ θ₂) =
        2 * ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂ := fun θ₁ ↦
      intervalIntegral_even_symm (hF_cont.comp (continuous_const.prodMk continuous_id))
        (fun θ₂ ↦ by simp [F, angularAmplitude_def]) (Real.pi / 2)
    simp_rw [h1, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_even_symm (hF_inner 0 (Real.pi / 2))
      (fun θ₁ ↦ intervalIntegral.integral_congr fun θ₂ _ ↦ by simp [F, angularAmplitude_def])
      (Real.pi / 2)]
    ring
  have hQ10 :
      (∫ θ₁ in (Real.pi / 2)..Real.pi, ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂) =
        -∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ₁ * Real.cos θ₂ *
            (angularAmplitude m 1 (θ₁ + Real.pi / 2) θ₂) ^ (2 * n - 2) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (fun θ₁ ↦ ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), F θ₁ θ₂) (Real.pi / 2)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [zero_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h1
    rw [← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ₂ _ ↦ by simp only [F, Real.cos_add_pi_div_two]; ring
  have hQ01 :
      (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (Real.pi / 2)..Real.pi, F θ₁ θ₂) =
        -∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
          Real.cos θ₁ * Real.sin θ₂ *
            (angularAmplitude m 1 θ₁ (θ₂ + Real.pi / 2)) ^ (2 * n - 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    have h1 := intervalIntegral.integral_comp_add_right
      (fun θ₂ ↦ F θ₁ θ₂) (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [zero_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h1
    rw [← h1, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ₂ _ ↦ by simp only [F, Real.cos_add_pi_div_two]; ring
  change (∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi, F θ₁ θ₂) = _
  rw [hsplit_all, hQ11, hQ10, hQ01, hsymm]; ring

private noncomputable def prefFactor (g : ℝ → ℝ) (mStar m : ℝ) : ℝ :=
  Real.exp (g m) / (Real.exp (tiltingFn g mStar) * Real.sqrt (1 - m ^ 2))

private noncomputable def kernelRatio (g : ℝ → ℝ) (mStar m θ₁ θ₂ : ℝ) : ℝ :=
  Real.exp (g m + 1) * (angularAmplitude m 1 θ₁ θ₂) ^ 2 / Real.exp (tiltingFn g mStar)

private lemma kernelRatio_nonneg (g : ℝ → ℝ) (mStar m θ₁ θ₂ : ℝ) :
    0 ≤ kernelRatio g mStar m θ₁ θ₂ := by
  unfold kernelRatio; positivity

private lemma continuousOn_prefFactor {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s)
    (hs : s ⊆ Ioo (-1 : ℝ) 1) (mStar : ℝ) :
    ContinuousOn (prefFactor g mStar) s := by
  unfold prefFactor
  refine (Real.continuous_exp.comp_continuousOn hg).div
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_id.pow 2)))) fun m hm ↦ ?_
  have h1m : 0 < 1 - m ^ 2 := by have := hs hm; nlinarith [this.1, this.2]
  exact mul_ne_zero (Real.exp_ne_zero _) (Real.sqrt_pos.mpr h1m).ne'

private lemma continuous_angularAmplitude_triple :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ angularAmplitude p.1 1 p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × (ℝ × ℝ) ↦ angularAmplitude p.1 1 p.2.1 p.2.2) =
      fun p ↦ Real.sqrt ((1 + p.1) / 2) * Real.cos p.2.1 +
        Real.sqrt ((1 - p.1) / 2) * Real.cos p.2.2 from funext fun p ↦ angularAmplitude_def _ _ _ _]
  exact ((Real.continuous_sqrt.comp ((continuous_const.add continuous_fst).div_const 2)).mul
      (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))).add
    ((Real.continuous_sqrt.comp ((continuous_const.sub continuous_fst).div_const 2)).mul
      (Real.continuous_cos.comp (continuous_snd.comp continuous_snd)))

private lemma continuousOn_kernelRatio {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s)
    (mStar : ℝ) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ kernelRatio g mStar p.1 p.2.1 p.2.2)
      (s ×ˢ (univ ×ˢ univ)) := by
  unfold kernelRatio
  refine ((Real.continuous_exp.comp_continuousOn
      ((hg.comp continuousOn_fst fun (_ : ℝ × (ℝ × ℝ)) hp ↦ (mem_prod.mp hp).1).add
        continuousOn_const)).mul
    (continuous_angularAmplitude_triple.continuousOn.pow 2)).div_const _

private lemma kernelRatio_eq_exp {g : ℝ → ℝ} {mStar m θ₁ θ₂ : ℝ}
    (hamp : angularAmplitude m 1 θ₁ θ₂ ≠ 0) :
    kernelRatio g mStar m θ₁ θ₂ =
      Real.exp (overloadedTilting g m θ₁ θ₂ - tiltingFn g mStar) := by
  unfold kernelRatio
  rw [overloadedTilting_def, overloadedEntropyReal_def, Real.exp_sub,
    show g m + (1 + Real.log ((angularAmplitude m 1 θ₁ θ₂) ^ 2)) =
      (g m + 1) + Real.log ((angularAmplitude m 1 θ₁ θ₂) ^ 2) by ring,
    Real.exp_add (g m + 1), Real.exp_log (sq_pos_of_ne_zero hamp)]

private lemma kernelRatio_lt_one_of_abs_lt {g : ℝ → ℝ} {mStar m θ₁ θ₂ : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) (hle : tiltingFn g m ≤ tiltingFn g mStar)
    (hlt : |angularAmplitude m 1 θ₁ θ₂| < angularAmplitude m 1 0 0) :
    kernelRatio g mStar m θ₁ θ₂ < 1 := by
  have hamp0 : 0 < angularAmplitude m 1 0 0 :=
    angularAmplitude_pos_zero_zero (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩)
  have hsq : (angularAmplitude m 1 θ₁ θ₂) ^ 2 < (angularAmplitude m 1 0 0) ^ 2 := by
    rw [← sq_abs (angularAmplitude m 1 θ₁ θ₂)]
    exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
  have htop : Real.exp (tiltingFn g m - tiltingFn g mStar) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hker : kernelRatio g mStar m θ₁ θ₂ < Real.exp (tiltingFn g m - tiltingFn g mStar) := by
    rw [← overloadedTilting_zero_zero g m, ← kernelRatio_eq_exp hamp0.ne', kernelRatio, kernelRatio]
    gcongr
  exact hker.trans_le htop

private lemma kernelRatio_lt_one_shift1 {g : ℝ → ℝ} {mStar m θ₁ θ₂ : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) (hle : tiltingFn g m ≤ tiltingFn g mStar)
    (hθ₁ : θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2)) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    kernelRatio g mStar m (θ₁ + Real.pi / 2) θ₂ < 1 := by
  refine kernelRatio_lt_one_of_abs_lt hm hle ?_
  let a := Real.sqrt ((1 + m) / 2)
  let b := Real.sqrt ((1 - m) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [hm.1])
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith [hm.2])
  have h1 : 0 ≤ a * Real.sin θ₁ ∧ a * Real.sin θ₁ ≤ a :=
    ⟨mul_nonneg ha.le (Real.sin_nonneg_of_mem_Icc ⟨hθ₁.1, hθ₁.2.trans (by linarith [Real.pi_pos])⟩),
      mul_le_of_le_one_right ha.le (Real.sin_le_one θ₁)⟩
  have h2 : 0 ≤ b * Real.cos θ₂ ∧ b * Real.cos θ₂ ≤ b :=
    ⟨mul_nonneg hb.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩),
      mul_le_of_le_one_right hb.le (Real.cos_le_one θ₂)⟩
  rw [angularAmplitude_def, angularAmplitude_zero_zero, Real.cos_add_pi_div_two, abs_lt]
  change -(a + b) < a * -Real.sin θ₁ + b * Real.cos θ₂ ∧ a * -Real.sin θ₁ + b * Real.cos θ₂ < a + b
  exact ⟨by linarith, by linarith⟩

private lemma kernelRatio_lt_one_shift2 {g : ℝ → ℝ} {mStar m θ₁ θ₂ : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) (hle : tiltingFn g m ≤ tiltingFn g mStar)
    (hθ₁ : θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2)) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    kernelRatio g mStar m θ₁ (θ₂ + Real.pi / 2) < 1 := by
  refine kernelRatio_lt_one_of_abs_lt hm hle ?_
  let a := Real.sqrt ((1 + m) / 2)
  let b := Real.sqrt ((1 - m) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [hm.1])
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith [hm.2])
  have h1 : 0 ≤ a * Real.cos θ₁ ∧ a * Real.cos θ₁ ≤ a :=
    ⟨mul_nonneg ha.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩),
      mul_le_of_le_one_right ha.le (Real.cos_le_one θ₁)⟩
  have h2 : 0 ≤ b * Real.sin θ₂ ∧ b * Real.sin θ₂ ≤ b :=
    ⟨mul_nonneg hb.le (Real.sin_nonneg_of_mem_Icc ⟨hθ₂.1, hθ₂.2.trans (by linarith [Real.pi_pos])⟩),
      mul_le_of_le_one_right hb.le (Real.sin_le_one θ₂)⟩
  rw [angularAmplitude_def, angularAmplitude_zero_zero, Real.cos_add_pi_div_two, abs_lt]
  change -(a + b) < a * Real.cos θ₁ + b * -Real.sin θ₂ ∧ a * Real.cos θ₁ + b * -Real.sin θ₂ < a + b
  exact ⟨by linarith, by linarith⟩

private lemma kernelRatio_lt_one_outer {g : ℝ → ℝ} {mStar δ η m θ₁ θ₂ : ℝ} (hη : 0 < η)
    (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1)
    (huniq : ∀ x ∈ Icc (mStar - δ) (mStar + δ), x ≠ mStar → tiltingFn g x < tiltingFn g mStar)
    (hm : m ∈ Icc (mStar - δ) (mStar + δ))
    (hθ₁ : θ₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hout : ¬ (m ∈ Ioo (mStar - η) (mStar + η) ∧ θ₁ ∈ Ioo (-η) η ∧ θ₂ ∈ Ioo (-η) η)) :
    kernelRatio g mStar m θ₁ θ₂ < 1 := by
  have hm_ioo : m ∈ Ioo (-1 : ℝ) 1 := hsub hm
  by_cases hmeq : m = mStar
  · subst hmeq
    refine kernelRatio_lt_one_of_abs_lt hm_ioo le_rfl ?_
    have hθ_out : ¬ (θ₁ ∈ Ioo (-η) η ∧ θ₂ ∈ Ioo (-η) η) :=
      fun h ↦ hout ⟨⟨by linarith, by linarith⟩, h.1, h.2⟩
    let a := Real.sqrt ((1 + m) / 2)
    let b := Real.sqrt ((1 - m) / 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [hm_ioo.1])
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith [hm_ioo.2])
    have hamp_nn : 0 ≤ angularAmplitude m 1 θ₁ θ₂ := by
      rw [angularAmplitude_def]
      exact add_nonneg (mul_nonneg ha.le (Real.cos_nonneg_of_mem_Icc hθ₁))
        (mul_nonneg hb.le (Real.cos_nonneg_of_mem_Icc hθ₂))
    rw [abs_of_nonneg hamp_nn, angularAmplitude_def, angularAmplitude_zero_zero]
    have hcos_lt : ∀ {θ : ℝ}, θ ∉ Ioo (-η) η → θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) →
        Real.cos θ < 1 := fun {θ} hnot hmem ↦ by
      have hpos : 0 < |θ| := by
        have : η ≤ |θ| := by by_contra h; push Not at h; exact hnot (abs_lt.mp h)
        linarith
      rw [← Real.cos_abs, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hpos.le, (abs_le.mpr hmem).trans (by linarith [Real.pi_pos])⟩ hpos
    change a * Real.cos θ₁ + b * Real.cos θ₂ < a + b
    by_cases h1 : θ₁ ∈ Ioo (-η) η
    · have hc2 := hcos_lt (fun h2 ↦ hθ_out ⟨h1, h2⟩) hθ₂
      have hle1 : a * Real.cos θ₁ ≤ a := mul_le_of_le_one_right ha.le (Real.cos_le_one θ₁)
      nlinarith
    · have hc1 := hcos_lt h1 hθ₁
      have hle2 : b * Real.cos θ₂ ≤ b := mul_le_of_le_one_right hb.le (Real.cos_le_one θ₂)
      nlinarith
  · have hamp0 : 0 < angularAmplitude m 1 0 0 :=
      angularAmplitude_pos_zero_zero (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm_ioo⟩)
    have hbd : (angularAmplitude m 1 θ₁ θ₂) ^ 2 ≤ (angularAmplitude m 1 0 0) ^ 2 := by
      rw [← sq_abs (angularAmplitude m 1 θ₁ θ₂)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [angularAmplitude_zero_zero] using abs_angularAmplitude_le m 1 θ₁ θ₂) 2
    have hker : kernelRatio g mStar m θ₁ θ₂ ≤ Real.exp (tiltingFn g m - tiltingFn g mStar) := by
      rw [← overloadedTilting_zero_zero g m, ← kernelRatio_eq_exp hamp0.ne',
        kernelRatio, kernelRatio]
      gcongr
    exact hker.trans_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr (huniq m hm hmeq)))

private lemma tendsto_rpow_mul_pow_sub_one_zero (α : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * r ^ (n - 1)) atTop (𝓝 0) := by
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [zero_pow (show n - 1 ≠ 0 by omega)]
  · have hbase := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α (-Real.log r)
      (neg_pos.mpr (Real.log_neg hr_pos hr.2))).comp tendsto_natCast_atTop_atTop).const_mul r⁻¹
    rw [mul_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply]
    have hpow : r ^ (n - 1) = r⁻¹ * Real.exp (-(-Real.log r) * (n : ℝ)) := by
      rw [neg_neg, mul_comm (Real.log r), ← Real.log_pow, Real.exp_log (pow_pos hr_pos n)]
      have hsucc : r ^ n = r * r ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ']
      rw [hsucc, inv_mul_cancel_left₀ hr_pos.ne']
    rw [hpow]; ring

private lemma triple_intervalIntegral_eq_setIntegral_Icc {a b c d e f : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ (Icc c d ×ˢ Icc e f))) :
    (∫ m in a..b, ∫ θ₁ in c..d, ∫ θ₂ in e..f, F (m, θ₁, θ₂)) =
      ∫ p in Icc a b ×ˢ (Icc c d ×ˢ Icc e f), F p := by
  have hint : IntegrableOn F (Icc a b ×ˢ (Icc c d ×ˢ Icc e f)) volume :=
    hF.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hvol1 : (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume := Measure.volume_eq_prod _ _
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
  rw [hvol1, setIntegral_prod _ (by simpa [hvol1] using hint),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun m hm ↦ ?_
  rw [uIcc_of_le hab] at hm
  have hint_m : IntegrableOn (fun q : ℝ × ℝ ↦ F (m, q)) (Icc c d ×ˢ Icc e f) volume :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hq ↦ ⟨hm, hq⟩)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hvol2, setIntegral_prod _ (by simpa [hvol2] using hint_m),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hcd]
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hef]

private lemma intervalIntegrable_double_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ (Icc c d ×ˢ Icc c d))) :
    IntervalIntegrable (fun m ↦ ∫ θ₁ in c..d, ∫ θ₂ in c..d, F (m, θ₁, θ₂)) volume a b := by
  have hint : IntegrableOn F (Icc a b ×ˢ (Icc c d ×ˢ Icc c d)) volume :=
    hF.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hvol1 : (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume := Measure.volume_eq_prod _ _
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
  have hleft : IntegrableOn (fun m ↦ ∫ q in Icc c d ×ˢ Icc c d, F (m, q)) (Icc a b) volume := by
    rw [IntegrableOn, hvol1, ← Measure.prod_restrict] at hint
    exact hint.integral_prod_left
  have heq : EqOn (fun m ↦ ∫ q in Icc c d ×ˢ Icc c d, F (m, q))
      (fun m ↦ ∫ θ₁ in c..d, ∫ θ₂ in c..d, F (m, θ₁, θ₂)) (Icc a b) := fun m hm ↦ by
    dsimp only
    have hint_m : IntegrableOn (fun q : ℝ × ℝ ↦ F (m, q)) (Icc c d ×ˢ Icc c d) volume :=
      (hF.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hq ↦ ⟨hm, hq⟩)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [hvol2, setIntegral_prod _ (by simpa [hvol2] using hint_m),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hcd]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hcd]
  exact ⟨(hleft.congr_fun heq measurableSet_Icc).mono_set Ioc_subset_Icc_self,
    by rw [Ioc_eq_empty_of_le hab]; exact integrableOn_empty⟩

private lemma intervalIntegral_shift_scale {s : ℝ} (hs : 0 < s) (m₀ η : ℝ) (f : ℝ → ℝ) :
    s * ∫ x in (m₀ - η)..(m₀ + η), f x =
      ∫ u in (-(η * s))..(η * s), f (m₀ + u / s) := by
  have hne : s ≠ 0 := hs.ne'
  have h1 := intervalIntegral.integral_comp_mul_left (fun y ↦ f (m₀ + y)) (a := -(η * s))
    (b := η * s) (inv_ne_zero hne)
  rw [show s⁻¹ * -(η * s) = -η by field_simp [hne],
    show s⁻¹ * (η * s) = η by field_simp [hne], inv_inv, smul_eq_mul] at h1
  have h2 := intervalIntegral.integral_comp_add_left f m₀ (a := -η) (b := η)
  rw [show m₀ + -η = m₀ - η by ring] at h2
  rw [h2] at h1
  rw [← h1]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [inv_mul_eq_div]

private lemma abs_div_le_of_mem_Icc {x η s : ℝ} (hs : 0 < s)
    (hx : x ∈ Icc (-(η * s)) (η * s)) : |x / s| ≤ η := by
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact abs_le.mpr hx

private lemma integrable_triple_prod {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) :
    Integrable (fun p : ℝ × (ℝ × ℝ) ↦ f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2)) volume := by
  have h23 : Integrable (fun q : ℝ × ℝ ↦ f₂ q.1 * f₃ q.2) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact h₂.mul_prod h₃
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  exact h₁.mul_prod h23

private lemma tendsto_localWeightN_scaled_decay {g : ℝ → ℝ} {mStar δ : ℝ} {k : ℕ}
    (hg : ContinuousOn g (Icc (mStar - δ) (mStar + δ)))
    (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1)
    {K : Set (ℝ × (ℝ × ℝ))} (hK : IsCompact K) (hK_sub : K ⊆ Icc (mStar - δ) (mStar + δ) ×ˢ univ)
    {w : ℝ × (ℝ × ℝ) → ℝ} (hw : ContinuousOn w K) (hw_bd : ∀ p ∈ K, |w p| ≤ 1)
    {ψ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)} (hψ_cont : Continuous ψ)
    (hψ_lt : ∀ p ∈ K, kernelRatio g mStar p.1 (ψ p).2.1 (ψ p).2.2 < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
      ∫ p in K, prefFactor g mStar p.1 * w p *
        (kernelRatio g mStar p.1 (ψ p).2.1 (ψ p).2.2) ^ (n - 1)) atTop (𝓝 0) := by
  have hpref_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ prefFactor g mStar p.1) K :=
    (continuousOn_prefFactor hg hsub mStar).comp continuousOn_fst fun p hp ↦ (hK_sub hp).1
  have hker_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      kernelRatio g mStar p.1 (ψ p).2.1 (ψ p).2.2) K :=
    (continuousOn_kernelRatio hg mStar).comp (continuousOn_fst.prodMk
      ((continuous_fst.comp (continuous_snd.comp hψ_cont)).continuousOn.prodMk
        (continuous_snd.comp (continuous_snd.comp hψ_cont)).continuousOn))
      fun p hp ↦ ⟨(hK_sub hp).1, trivial, trivial⟩
  have hr_ex : ∃ r ∈ Ico (0 : ℝ) 1,
      ∀ p ∈ K, kernelRatio g mStar p.1 (ψ p).2.1 (ψ p).2.2 ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, fun _ hp ↦ hp.elim⟩
    · rcases hK.exists_isMaxOn hne hker_cont with ⟨p₀, hp₀, hmax⟩
      exact ⟨_, ⟨kernelRatio_nonneg _ _ _ _ _, hψ_lt p₀ hp₀⟩, fun p hp ↦ hmax hp⟩
  rcases hr_ex with ⟨r, hr, hkr⟩
  have hM : ∃ M ≥ 0, ∀ p ∈ K, |prefFactor g mStar p.1| ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩
    · rcases hK.exists_isMaxOn hne hpref_cont.abs with ⟨p₀, _, hp₀⟩
      exact ⟨|prefFactor g mStar p₀.1|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩
  rcases hM with ⟨M, hM_nn, hM_bd⟩
  have hlim := (tendsto_rpow_mul_pow_sub_one_zero ((1 : ℝ) / (2 * k) + 1) hr).const_mul
    (M * (volume K).toReal)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hn_nn]
  have hint_le : ‖∫ p in K, prefFactor g mStar p.1 * w p *
      (kernelRatio g mStar p.1 (ψ p).2.1 (ψ p).2.2) ^ (n - 1)‖ ≤
      (M * r ^ (n - 1)) * (volume K).toReal := by
    refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun p hp ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (kernelRatio_nonneg g mStar _ _ _)]
    have h1 : |prefFactor g mStar p.1| * |w p| ≤ M :=
      (mul_le_mul (hM_bd p hp) (hw_bd p hp) (abs_nonneg _) hM_nn).trans_eq (mul_one M)
    exact mul_le_mul h1 (pow_le_pow_left₀ (kernelRatio_nonneg _ _ _ _ _) (hkr p hp) (n - 1))
      (pow_nonneg (kernelRatio_nonneg _ _ _ _ _) _) hM_nn
  calc (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
        ‖∫ p in K, prefFactor g mStar p.1 * w p *
          (kernelRatio g mStar p.1 (ψ p).2.1 (ψ p).2.2) ^ (n - 1)‖
      ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) * ((M * r ^ (n - 1)) * (volume K).toReal) := by gcongr
    _ = M * (volume K).toReal * ((n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) * r ^ (n - 1)) := by ring

end QuadrantAndDominance

/-! ### Exact Multivariate Laplace Asymptotics -/

section ExactAsymptotics

private lemma continuousOn_box_integrand {g : ℝ → ℝ} {mStar δ c d : ℝ} {n : ℕ}
    (hg : ContinuousOn g (Icc (mStar - δ) (mStar + δ)))
    (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : Continuous ψ₁)
    (hψ₂ : Continuous ψ₂) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      prefFactor g mStar p.1 * w p.2 * (kernelRatio g mStar p.1 (ψ₁ p.2.1) (ψ₂ p.2.2)) ^ (n - 1))
      (Icc (mStar - δ) (mStar + δ) ×ˢ (Icc c d ×ˢ Icc c d)) := by
  refine (((continuousOn_prefFactor hg hsub mStar).comp continuousOn_fst
      fun (_ : ℝ × (ℝ × ℝ)) hp ↦ (mem_prod.mp hp).1).mul
    (hw.comp continuous_snd).continuousOn).mul ?_
  refine ((continuousOn_kernelRatio hg mStar).comp (continuousOn_fst.prodMk
    ((hψ₁.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
      (hψ₂.comp (continuous_snd.comp continuous_snd)).continuousOn))
    fun (_ : ℝ × (ℝ × ℝ)) hp ↦ ⟨(mem_prod.mp hp).1, trivial, trivial⟩).pow (n - 1)

private lemma localWeightN_decomp {g : ℝ → ℝ} {mStar δ : ℝ} {k n : ℕ} (hn : 2 ≤ n)
    (hg : ContinuousOn g (Icc (mStar - δ) (mStar + δ)))
    (hδ : 0 < δ) (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1) :
    localWeightN g mStar k δ n =
      (1 / 2 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
        ∫ m in (mStar - δ)..(mStar + δ),
          ∫ θ₁ in (-(Real.pi / 2))..(Real.pi / 2),
            ∫ θ₂ in (-(Real.pi / 2))..(Real.pi / 2),
              prefFactor g mStar m * (Real.cos θ₁ * Real.cos θ₂) *
                (kernelRatio g mStar m θ₁ θ₂) ^ (n - 1)) -
      ((n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
        ∫ m in (mStar - δ)..(mStar + δ),
          ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
            ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
              prefFactor g mStar m * (Real.sin θ₁ * Real.cos θ₂) *
                (kernelRatio g mStar m (θ₁ + Real.pi / 2) θ₂) ^ (n - 1)) -
      ((n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
        ∫ m in (mStar - δ)..(mStar + δ),
          ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
            ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
              prefFactor g mStar m * (Real.cos θ₁ * Real.sin θ₂) *
                (kernelRatio g mStar m θ₁ (θ₂ + Real.pi / 2)) ^ (n - 1)) := by
  have hab : mStar - δ ≤ mStar + δ := by linarith
  have hpoint : ∀ m ∈ uIcc (mStar - δ) (mStar + δ),
      Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n /
          (Real.exp ((n : ℝ) * tiltingFn g mStar) * besselPrefactor n) =
        (1 / 2 : ℝ) *
          (∫ θ₁ in (-(Real.pi / 2))..(Real.pi / 2),
            ∫ θ₂ in (-(Real.pi / 2))..(Real.pi / 2),
              prefFactor g mStar m * (Real.cos θ₁ * Real.cos θ₂) *
                (kernelRatio g mStar m θ₁ θ₂) ^ (n - 1)) -
        (∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
          ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
            prefFactor g mStar m * (Real.sin θ₁ * Real.cos θ₂) *
              (kernelRatio g mStar m (θ₁ + Real.pi / 2) θ₂) ^ (n - 1)) -
        (∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
          ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
            prefFactor g mStar m * (Real.cos θ₁ * Real.sin θ₂) *
              (kernelRatio g mStar m θ₁ (θ₂ + Real.pi / 2)) ^ (n - 1)) := by
    intro m hm
    rw [uIcc_of_le hab] at hm
    have hm_ioo : m ∈ Ioo (-1 : ℝ) 1 := hsub hm
    have hrep := microPartitionFn_eq_bessel_integral_exp hn
      (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm_ioo⟩)
    rw [one_mul, one_pow] at hrep
    have h1m : 0 < 1 - m ^ 2 := by nlinarith [hm_ioo.1, hm_ioo.2]
    have hZ : microPartitionFn n (m * n) n / besselPrefactor n =
        (1 / Real.sqrt (1 - m ^ 2)) * Real.exp ((n - 1 : ℝ)) *
          ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m 1 θ₁ θ₂) ^ (2 * n - 2) := by
      have hE :
          (∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
              Real.cos θ₁ * Real.cos θ₂ *
                erealExp (((n - 1 : ℝ) : EReal) * overloadedEntropy m 1 θ₁ θ₂)) =
            Real.exp ((n - 1 : ℝ)) *
              ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
                Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m 1 θ₁ θ₂) ^ (2 * n - 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
        have he := erealExp_mul_overloadedEntropy hn m 1 θ₁ θ₂
        have he' : erealExp (((n - 1 : ℝ) : EReal) * overloadedEntropy m 1 θ₁ θ₂) =
            Real.exp ((n - 1 : ℝ)) * (angularAmplitude m 1 θ₁ θ₂) ^ (2 * n - 2) := by
          rw [← he, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        rw [he']; ring
      rw [hrep, hE, besselPrefactor_def]
      have hfac2 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch : ((2 * n).choose 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hfac1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hn_pow : (n : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      field_simp [(Real.sqrt_pos.mpr h1m).ne', hfac2, pow_ne_zero 2 Real.pi_ne_zero, hch, hfac1,
        h2, hn_pow, Real.exp_ne_zero _]
    have hscal :
        Real.exp ((n : ℝ) * g m) * ((1 / Real.sqrt (1 - m ^ 2)) * Real.exp ((n - 1 : ℝ))) /
            Real.exp ((n : ℝ) * tiltingFn g mStar) =
          prefFactor g mStar m *
            (Real.exp (g m + 1) / Real.exp (tiltingFn g mStar)) ^ (n - 1) := by
      unfold prefFactor
      rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h1 : Real.exp ((n : ℝ) * g m) * Real.exp ((n - 1 : ℝ)) =
          Real.exp (g m) * Real.exp (((n : ℝ) - 1) * (g m + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp ((n : ℝ) * tiltingFn g mStar) =
          Real.exp (tiltingFn g mStar) * Real.exp (((n : ℝ) - 1) * tiltingFn g mStar) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show Real.exp ((n : ℝ) * g m) * ((1 / Real.sqrt (1 - m ^ 2)) * Real.exp ((n - 1 : ℝ))) =
          (Real.exp ((n : ℝ) * g m) * Real.exp ((n - 1 : ℝ))) / Real.sqrt (1 - m ^ 2) by ring,
        h1, h2]
      field_simp [Real.exp_ne_zero _, (Real.sqrt_pos.mpr h1m).ne']
    have hpush : ∀ (a b : ℝ) (w : ℝ → ℝ → ℝ) (ψ₁ ψ₂ : ℝ → ℝ),
        prefFactor g mStar m * (Real.exp (g m + 1) / Real.exp (tiltingFn g mStar)) ^ (n - 1) *
            (∫ θ₁ in a..b, ∫ θ₂ in a..b,
              w θ₁ θ₂ * (angularAmplitude m 1 (ψ₁ θ₁) (ψ₂ θ₂)) ^ (2 * n - 2)) =
          ∫ θ₁ in a..b, ∫ θ₂ in a..b,
            prefFactor g mStar m * w θ₁ θ₂ *
              (kernelRatio g mStar m (ψ₁ θ₁) (ψ₂ θ₂)) ^ (n - 1) := fun a b w ψ₁ ψ₂ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
      have hpow : (Real.exp (g m + 1) / Real.exp (tiltingFn g mStar)) ^ (n - 1) *
            (angularAmplitude m 1 (ψ₁ θ₁) (ψ₂ θ₂)) ^ (2 * n - 2) =
          (kernelRatio g mStar m (ψ₁ θ₁) (ψ₂ θ₂)) ^ (n - 1) := by
        unfold kernelRatio
        rw [show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul, ← mul_pow, div_mul_eq_mul_div]
      rw [← hpow]; ring
    calc Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n /
            (Real.exp ((n : ℝ) * tiltingFn g mStar) * besselPrefactor n)
        = (Real.exp ((n : ℝ) * g m) * ((1 / Real.sqrt (1 - m ^ 2)) * Real.exp ((n - 1 : ℝ))) /
            Real.exp ((n : ℝ) * tiltingFn g mStar)) *
            ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
              Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m 1 θ₁ θ₂) ^ (2 * n - 2) := by
          rw [show Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n /
              (Real.exp ((n : ℝ) * tiltingFn g mStar) * besselPrefactor n) =
              Real.exp ((n : ℝ) * g m) / Real.exp ((n : ℝ) * tiltingFn g mStar) *
              (microPartitionFn n (m * n) n / besselPrefactor n) by ring, hZ]; ring
      _ = _ := by
          rw [hscal, bessel_quadrant_folding hn m, mul_sub, mul_sub,
            show ∀ A B : ℝ, A * ((1 / 2 : ℝ) * B) = (1 / 2 : ℝ) * (A * B) by intros; ring,
            hpush (-(Real.pi / 2)) (Real.pi / 2) (fun θ₁ θ₂ ↦ Real.cos θ₁ * Real.cos θ₂)
              (fun θ ↦ θ) (fun θ ↦ θ),
            hpush 0 (Real.pi / 2) (fun θ₁ θ₂ ↦ Real.sin θ₁ * Real.cos θ₂)
              (fun θ ↦ θ + Real.pi / 2) (fun θ ↦ θ),
            hpush 0 (Real.pi / 2) (fun θ₁ θ₂ ↦ Real.cos θ₁ * Real.sin θ₂)
              (fun θ ↦ θ) (fun θ ↦ θ + Real.pi / 2)]
  have hi1 : IntervalIntegrable (fun m ↦
      ∫ θ₁ in (-(Real.pi / 2))..(Real.pi / 2), ∫ θ₂ in (-(Real.pi / 2))..(Real.pi / 2),
        prefFactor g mStar m * (Real.cos θ₁ * Real.cos θ₂) *
          (kernelRatio g mStar m θ₁ θ₂) ^ (n - 1)) volume (mStar - δ) (mStar + δ) := by
    simpa only [Function.comp_apply, Pi.mul_apply, id_eq] using
      intervalIntegrable_double_of_continuousOn hab
        (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
        (continuousOn_box_integrand (n := n) hg hsub
          ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))
          continuous_id continuous_id)
  have hi2 : IntervalIntegrable (fun m ↦
      ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
        prefFactor g mStar m * (Real.sin θ₁ * Real.cos θ₂) *
          (kernelRatio g mStar m (θ₁ + Real.pi / 2) θ₂) ^ (n - 1))
      volume (mStar - δ) (mStar + δ) := by
    simpa only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, id_eq] using
      intervalIntegrable_double_of_continuousOn hab Real.pi_div_two_pos.le
        (continuousOn_box_integrand (n := n) hg hsub
          ((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))
          (continuous_id.add continuous_const) continuous_id)
  have hi3 : IntervalIntegrable (fun m ↦
      ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
        prefFactor g mStar m * (Real.cos θ₁ * Real.sin θ₂) *
          (kernelRatio g mStar m θ₁ (θ₂ + Real.pi / 2)) ^ (n - 1))
      volume (mStar - δ) (mStar + δ) := by
    simpa only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, id_eq] using
      intervalIntegrable_double_of_continuousOn hab Real.pi_div_two_pos.le
        (continuousOn_box_integrand (n := n) hg hsub
          ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))
          continuous_id (continuous_id.add continuous_const))
  rw [localWeightN_def, mul_div_assoc, ← intervalIntegral.integral_div,
    intervalIntegral.integral_congr hpoint,
    intervalIntegral.integral_sub ((hi1.const_mul (1 / 2 : ℝ)).sub hi2) hi3,
    intervalIntegral.integral_sub (hi1.const_mul (1 / 2 : ℝ)) hi2,
    intervalIntegral.integral_const_mul]
  ring

private lemma tendsto_inner_rescaled_integral {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 1)) {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) {δ η : ℝ} (hδ : 0 < δ)
    (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1)
    (hη_pos : 0 < η) (hη_δ : η ≤ δ) (hη_pi4 : η ≤ Real.pi / 4)
    (hquad : ∀ u θ₁ θ₂, |u| ≤ η → |θ₁| ≤ η → |θ₂| ≤ η →
      overloadedTilting g (mStar + u) θ₁ θ₂ - tiltingFn g mStar ≤
        -(-((1 / 2 : ℝ) * tiltingPartial22 mStar) / 2) * θ₁ ^ 2 -
        (-((1 / 2 : ℝ) * tiltingPartial33 mStar) / 2) * θ₂ ^ 2 -
        (-((1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar) / 2) *
          u ^ (2 * k)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
      ∫ p in Ioo (mStar - η) (mStar + η) ×ˢ (Ioo (-η) η ×ˢ Ioo (-η) η),
        prefFactor g mStar p.1 * (Real.cos p.2.1 * Real.cos p.2.2) *
          (kernelRatio g mStar p.1 p.2.1 p.2.2) ^ (n - 1))
      atTop (𝓝 (2 * limitingWeightIntegral g mStar k)) := by
  rcases isMaxOfType_iff.mp hmax with ⟨hk, hm_ioo, hD_neg, _⟩
  have hg_cont : ContinuousOn g (Icc (mStar - δ) (mStar + δ)) := hg.continuousOn.mono hsub
  have hab : mStar - δ ≤ mStar + δ := by linarith
  let a₁ : ℝ := -((1 / 2 : ℝ) * tiltingPartial22 mStar)
  let a₂ : ℝ := -((1 / 2 : ℝ) * tiltingPartial33 mStar)
  let a₃ : ℝ := -((1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar)
  have ha₁ : 0 < a₁ :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial22_neg hm_ioo))
  have ha₂ : 0 < a₂ :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial33_neg hm_ioo))
  have ha₃ : 0 < a₃ := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hD_neg)
  let B : Set (ℝ × (ℝ × ℝ)) :=
    Icc (mStar - δ) (mStar + δ) ×ˢ
      (Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2))
  let U : Set (ℝ × (ℝ × ℝ)) := Ioo (mStar - η) (mStar + η) ×ˢ (Ioo (-η) η ×ˢ Ioo (-η) η)
  let U_bar : Set (ℝ × (ℝ × ℝ)) := Icc (mStar - η) (mStar + η) ×ˢ (Icc (-η) η ×ˢ Icc (-η) η)
  have hη_pi2 : η ≤ Real.pi / 2 := hη_pi4.trans (by linarith [Real.pi_pos])
  have hU_bar_sub : U_bar ⊆ B := fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
      ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
  let H : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun n p ↦
    prefFactor g mStar p.1 * (Real.cos p.2.1 * Real.cos p.2.2) *
      (kernelRatio g mStar p.1 p.2.1 p.2.2) ^ (n - 1)
  have hH_cont : ∀ n : ℕ, ContinuousOn (H n) U_bar := fun n ↦
    (continuousOn_box_integrand (n := n) hg_cont hsub
      ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))
      continuous_id continuous_id).mono hU_bar_sub
  let s₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((1 : ℝ) / (2 * k))
  let s₂ : ℕ → ℝ := fun n ↦ Real.sqrt n
  let box : ℕ → Set (ℝ × (ℝ × ℝ)) := fun n ↦
    Icc (-(η * s₁ n)) (η * s₁ n) ×ˢ
      (Icc (-(η * s₂ n)) (η * s₂ n) ×ˢ Icc (-(η * s₂ n)) (η * s₂ n))
  let scaleMap : ℕ → ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun n q ↦
    (mStar + q.1 / s₁ n, q.2.1 / s₂ n, q.2.2 / s₂ n)
  let R : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun n p ↦ (box n).indicator (fun q ↦ H n (scaleMap n q)) p
  have hmap_cont : ∀ n : ℕ, 1 ≤ n → ContinuousOn (fun q ↦ H n (scaleMap n q)) (box n) :=
    fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hs₁_pos : 0 < s₁ n := Real.rpow_pos_of_pos hn_pos _
    have hs₂_pos : 0 < s₂ n := Real.sqrt_pos.mpr hn_pos
    refine (hH_cont n).comp
      ((continuous_const.add (continuous_fst.div_const (s₁ n))).prodMk
        (((continuous_fst.comp continuous_snd).div_const (s₂ n)).prodMk
          ((continuous_snd.comp continuous_snd).div_const (s₂ n)))).continuousOn fun q hq ↦ ?_
    have h1 := abs_div_le_of_mem_Icc hs₁_pos hq.1
    exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
      abs_le.mp (abs_div_le_of_mem_Icc hs₂_pos hq.2.1),
      abs_le.mp (abs_div_le_of_mem_Icc hs₂_pos hq.2.2)⟩
  have hInner_eq : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) * (∫ p in U, H n p) = ∫ p, R n p := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hs₁_pos : 0 < s₁ n := Real.rpow_pos_of_pos hn_pos _
    have hs₂_pos : 0 < s₂ n := Real.sqrt_pos.mpr hn_pos
    have hU_restrict : (volume : Measure (ℝ × (ℝ × ℝ))).restrict U = volume.restrict U_bar := by
      simp only [U, U_bar, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hscale_prod : (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) = s₂ n * s₂ n * s₁ n := by
      rw [Real.rpow_add hn_pos, Real.rpow_one, Real.mul_self_sqrt hn_pos.le, mul_comm]
    rw [hU_restrict,
      ← triple_intervalIntegral_eq_setIntegral_Icc (by linarith : mStar - η ≤ mStar + η)
        (by linarith : -η ≤ η) (by linarith : -η ≤ η) (hH_cont n),
      hscale_prod, mul_assoc, intervalIntegral_shift_scale hs₁_pos mStar η,
      ← intervalIntegral.integral_const_mul]
    have hstep2 :
        (∫ u in (-(η * s₁ n))..(η * s₁ n),
          s₂ n * s₂ n * (∫ θ₁ in (-η)..η, ∫ θ₂ in (-η)..η, H n (mStar + u / s₁ n, θ₁, θ₂))) =
        ∫ u in (-(η * s₁ n))..(η * s₁ n), ∫ v₁ in (-(η * s₂ n))..(η * s₂ n),
          ∫ v₂ in (-(η * s₂ n))..(η * s₂ n), H n (scaleMap n (u, v₁, v₂)) := by
      have hsc : ∀ F : ℝ → ℝ, s₂ n * (∫ θ in (-η)..η, F θ) =
          ∫ v in (-(η * s₂ n))..(η * s₂ n), F (v / s₂ n) := fun F ↦ by
        simpa only [zero_sub, zero_add] using intervalIntegral_shift_scale hs₂_pos 0 η F
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [mul_assoc, hsc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v₁ _ ↦
        hsc (fun θ₂ ↦ H n (mStar + u / s₁ n, v₁ / s₂ n, θ₂))
    rw [hstep2, triple_intervalIntegral_eq_setIntegral_Icc
      (by nlinarith : -(η * s₁ n) ≤ η * s₁ n)
      (by nlinarith : -(η * s₂ n) ≤ η * s₂ n)
      (by nlinarith : -(η * s₂ n) ≤ η * s₂ n) (hmap_cont n (by omega)),
      ← integral_indicator (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))]
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (continuousOn_prefFactor hg_cont hsub mStar).abs with ⟨m₀, _, hm₀⟩
  let M_f : ℝ := |prefFactor g mStar m₀|
  have hM_f_nn : 0 ≤ M_f := abs_nonneg _
  let bound : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    (M_f * Real.exp (-(a₃ / 4) * p.1 ^ (2 * k))) *
      (Real.exp (-(a₁ / 4) * p.2.1 ^ 2) * Real.exp (-(a₂ / 4) * p.2.2 ^ 2))
  have hbound_int : Integrable bound volume :=
    integrable_triple_prod
      ((integrable_exp_neg_mul_pow_even (by positivity : 0 < a₃ / 4) hk).const_mul M_f)
      (integrable_exp_neg_mul_sq (by positivity : 0 < a₁ / 4))
      (integrable_exp_neg_mul_sq (by positivity : 0 < a₂ / 4))
  let limFn : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    prefFactor g mStar mStar *
      Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * p.2.1 ^ 2 +
        (1 / 2 : ℝ) * tiltingPartial33 mStar * p.2.2 ^ 2 +
        (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
          p.1 ^ (2 * k))
  have hR_meas : ∀ n : ℕ, 1 ≤ n → AEStronglyMeasurable (R n) volume := fun n hn ↦ by
    have hbm : MeasurableSet (box n) :=
      measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    have hbc : IsCompact (box n) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    exact (((hmap_cont n hn).integrableOn_compact hbc).integrable_indicator
      hbm).aestronglyMeasurable
  have hH_exp : ∀ {n : ℕ} {p : ℝ × (ℝ × ℝ)}, 1 ≤ n → p ∈ box n →
      (kernelRatio g mStar (mStar + p.1 / s₁ n) (p.2.1 / s₂ n) (p.2.2 / s₂ n)) ^ (n - 1) =
        Real.exp (((n - 1 : ℕ) : ℝ) *
          (overloadedTilting g (mStar + p.1 / s₁ n) (p.2.1 / s₂ n) (p.2.2 / s₂ n) -
            tiltingFn g mStar)) := fun {n p} hn hp ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 := abs_div_le_of_mem_Icc (Real.rpow_pos_of_pos hn_pos _) hp.1
    have h2 := abs_div_le_of_mem_Icc (Real.sqrt_pos.mpr hn_pos) hp.2.1
    have h3 := abs_div_le_of_mem_Icc (Real.sqrt_pos.mpr hn_pos) hp.2.2
    have hm' : mStar + p.1 / s₁ n ∈ Ioo (-1 : ℝ) 1 :=
      hsub ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    have hamp_pos : 0 < angularAmplitude (mStar + p.1 / s₁ n) 1 (p.2.1 / s₂ n) (p.2.2 / s₂ n) := by
      rw [angularAmplitude_def]
      exact add_pos
        (mul_pos (Real.sqrt_pos.mpr (by linarith [hm'.1]))
          (Real.cos_pos_of_mem_Ioo (abs_lt.mp (h2.trans_lt (by linarith [Real.pi_pos])))))
        (mul_pos (Real.sqrt_pos.mpr (by linarith [hm'.2]))
          (Real.cos_pos_of_mem_Ioo (abs_lt.mp (h3.trans_lt (by linarith [Real.pi_pos])))))
    rw [kernelRatio_eq_exp hamp_pos.ne', ← Real.exp_nat_mul]
  have hR_bound : ∀ n : ℕ, 2 ≤ n → ∀ᵐ p ∂volume, ‖R n p‖ ≤ bound p := fun n hn ↦ by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    by_cases hp : p ∈ box n
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1 := abs_div_le_of_mem_Icc (Real.rpow_pos_of_pos hn_pos _) hp.1
      have h2 := abs_div_le_of_mem_Icc (Real.sqrt_pos.mpr hn_pos) hp.2.1
      have h3 := abs_div_le_of_mem_Icc (Real.sqrt_pos.mpr hn_pos) hp.2.2
      have hm_mem : mStar + p.1 / s₁ n ∈ Icc (mStar - δ) (mStar + δ) :=
        ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      have hdiff_le : overloadedTilting g (mStar + p.1 / s₁ n) (p.2.1 / s₂ n) (p.2.2 / s₂ n) -
            tiltingFn g mStar ≤
          -(a₁ / 2) * (p.2.1 / s₂ n) ^ 2 - (a₂ / 2) * (p.2.2 / s₂ n) ^ 2 -
            (a₃ / 2) * (p.1 / s₁ n) ^ (2 * k) :=
        hquad (p.1 / s₁ n) (p.2.1 / s₂ n) (p.2.2 / s₂ n) h1 h2 h3
      have hpow_n : (n : ℝ) * (p.1 / s₁ n) ^ (2 * k) = p.1 ^ (2 * k) := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrpow : (s₁ n) ^ (2 * k) = (n : ℝ) := by
          rw [show s₁ n = (n : ℝ) ^ ((1 : ℝ) / (2 * k)) from rfl, ← Real.rpow_natCast,
            ← Real.rpow_mul hn_pos.le,
            show (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 by push_cast; field_simp [hk_ne],
            Real.rpow_one]
        rw [div_pow, hrpow]; field_simp [hn_pos.ne']
      have hsq1_n : (n : ℝ) * (p.2.1 / s₂ n) ^ 2 = p.2.1 ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      have hsq2_n : (n : ℝ) * (p.2.2 / s₂ n) ^ 2 = p.2.2 ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
      have hneg_rhs : -(a₁ / 2) * (p.2.1 / s₂ n) ^ 2 - (a₂ / 2) * (p.2.2 / s₂ n) ^ 2 -
          (a₃ / 2) * (p.1 / s₁ n) ^ (2 * k) ≤ 0 := by
        have : 0 ≤ (p.1 / s₁ n) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
        nlinarith [sq_nonneg (p.2.1 / s₂ n), sq_nonneg (p.2.2 / s₂ n)]
      have hexp_arg : ((n - 1 : ℕ) : ℝ) *
            (overloadedTilting g (mStar + p.1 / s₁ n) (p.2.1 / s₂ n) (p.2.2 / s₂ n) -
              tiltingFn g mStar) ≤
          -(a₃ / 4) * p.1 ^ (2 * k) + (-(a₁ / 4) * p.2.1 ^ 2 + -(a₂ / 4) * p.2.2 ^ 2) := calc
        _ ≤ ((n - 1 : ℕ) : ℝ) * (-(a₁ / 2) * (p.2.1 / s₂ n) ^ 2 -
              (a₂ / 2) * (p.2.2 / s₂ n) ^ 2 - (a₃ / 2) * (p.1 / s₁ n) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)
        _ ≤ ((n : ℝ) / 2) * (-(a₁ / 2) * (p.2.1 / s₂ n) ^ 2 -
              (a₂ / 2) * (p.2.2 / s₂ n) ^ 2 - (a₃ / 2) * (p.1 / s₁ n) ^ (2 * k)) :=
            mul_le_mul_of_nonpos_right hn1_ge hneg_rhs
        _ = -(a₃ / 4) * ((n : ℝ) * (p.1 / s₁ n) ^ (2 * k)) +
              (-(a₁ / 4) * ((n : ℝ) * (p.2.1 / s₂ n) ^ 2) +
                -(a₂ / 4) * ((n : ℝ) * (p.2.2 / s₂ n) ^ 2)) := by ring
        _ = _ := by rw [hpow_n, hsq1_n, hsq2_n]
      simp only [R, indicator_of_mem hp, H, scaleMap, hH_exp (by omega) hp,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hpf : |prefFactor g mStar (mStar + p.1 / s₁ n)| *
          (|Real.cos (p.2.1 / s₂ n)| * |Real.cos (p.2.2 / s₂ n)|) ≤ M_f :=
        (mul_le_mul (hm₀ hm_mem) ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) (by positivity) hM_f_nn).trans_eq
          (mul_one M_f)
      calc _ ≤ M_f * Real.exp (-(a₃ / 4) * p.1 ^ (2 * k) +
              (-(a₁ / 4) * p.2.1 ^ 2 + -(a₂ / 4) * p.2.2 ^ 2)) :=
            mul_le_mul hpf (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le hM_f_nn
        _ = bound p := by simp only [bound, Real.exp_add]; ring
    · simp only [R, indicator_of_notMem hp, norm_zero]; dsimp only [bound]; positivity
  have hR_lim : ∀ᵐ p ∂volume, Tendsto (fun n ↦ R n p) atTop (𝓝 (limFn p)) := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hs₁_top : Tendsto s₁ atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / (2 * k))).comp
        tendsto_natCast_atTop_atTop
    have hs₂_top : Tendsto s₂ atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hmem_ev : ∀ᶠ n : ℕ in atTop, p ∈ box n := by
      filter_upwards [(Tendsto.const_mul_atTop hη_pos hs₁_top).eventually_ge_atTop |p.1|,
        (Tendsto.const_mul_atTop hη_pos hs₂_top).eventually_ge_atTop |p.2.1|,
        (Tendsto.const_mul_atTop hη_pos hs₂_top).eventually_ge_atTop |p.2.2|] with n h1 h2 h3
      exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
    have hpf_lim : Tendsto (fun n ↦ prefFactor g mStar (mStar + p.1 / s₁ n)) atTop
        (𝓝 (prefFactor g mStar mStar)) := by
      have hcont_at : ContinuousAt (prefFactor g mStar) mStar :=
        (continuousOn_prefFactor hg_cont hsub mStar).continuousAt
          (Icc_mem_nhds (by linarith) (by linarith))
      have harg : Tendsto (fun n ↦ mStar + p.1 / s₁ n) atTop (𝓝 mStar) := by
        simpa using (tendsto_const_nhds (x := mStar)).add
          ((tendsto_const_nhds (x := p.1)).div_atTop hs₁_top)
      exact hcont_at.tendsto.comp harg
    have hcos1_lim : Tendsto (fun n ↦ Real.cos (p.2.1 / s₂ n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ p.2.1 / s₂ n) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := p.2.1)).div_atTop hs₂_top
      simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp h1
    have hcos2_lim : Tendsto (fun n ↦ Real.cos (p.2.2 / s₂ n)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n ↦ p.2.2 / s₂ n) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := p.2.2)).div_atTop hs₂_top
      simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp h2
    have hratio_one : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_ne]
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (((n - 1 : ℕ) : ℝ) *
          (overloadedTilting g (mStar + p.1 / s₁ n) (p.2.1 / s₂ n) (p.2.2 / s₂ n) -
            tiltingFn g mStar))) atTop
        (𝓝 (Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * p.2.1 ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 mStar * p.2.2 ^ 2 +
          (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
            p.1 ^ (2 * k)))) := by
      refine (Real.continuous_exp.tendsto _).comp ?_
      have hprod := hratio_one.mul (tendsto_rescaled_overloadedTilting hg hmax p.1 p.2.1 p.2.2)
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [s₁, s₂]; field_simp [hn_ne]
    have hfull := (hpf_lim.mul (hcos1_lim.mul hcos2_lim)).mul hexp_lim
    simp only [mul_one] at hfull
    refine hfull.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hmem_ev] with n hn hp
    simp only [R, indicator_of_mem hp, H, scaleMap, hH_exp hn hp]
  have hDCT : Tendsto (fun n ↦ ∫ p, R n p) atTop (𝓝 (∫ p, limFn p)) :=
    (tendsto_add_atTop_iff_nat 2).mp (tendsto_integral_of_dominated_convergence bound
      (fun n ↦ hR_meas (n + 2) (by omega)) hbound_int (fun n ↦ hR_bound (n + 2) (by omega))
      (hR_lim.mono fun p hp ↦ hp.comp (tendsto_add_atTop_nat 2)))
  have hlim_val : ∫ p, limFn p = 2 * limitingWeightIntegral g mStar k := by
    have hlim_int : Integrable limFn volume := by
      have heq : limFn = fun p : ℝ × (ℝ × ℝ) ↦
          (prefFactor g mStar mStar * Real.exp (-a₃ * p.1 ^ (2 * k))) *
            (Real.exp (-a₁ * p.2.1 ^ 2) * Real.exp (-a₂ * p.2.2 ^ 2)) := by
        funext p
        dsimp only [limFn, a₁, a₂, a₃]
        rw [mul_assoc (prefFactor g mStar mStar), ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      rw [heq]
      exact integrable_triple_prod
        ((integrable_exp_neg_mul_pow_even ha₃ hk).const_mul (prefFactor g mStar mStar))
        (integrable_exp_neg_mul_sq ha₁) (integrable_exp_neg_mul_sq ha₂)
    have hvol1 : (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume := Measure.volume_eq_prod _ _
    have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
    have hfub : ∫ p, limFn p =
        prefFactor g mStar mStar * ∫ u : ℝ, ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
          Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
            (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
            (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
              u ^ (2 * k)) := by
      rw [hvol1, integral_prod _ (by simpa [hvol1] using hlim_int)]
      have hinner : ∀ u : ℝ, (∫ q : ℝ × ℝ, limFn (u, q)) =
          prefFactor g mStar mStar * ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
            Real.exp ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
              (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
              (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
                u ^ (2 * k)) := fun u ↦ by
        have hint_q : Integrable (fun q : ℝ × ℝ ↦ limFn (u, q)) (volume.prod volume) := by
          have heq : (fun q : ℝ × ℝ ↦ limFn (u, q)) = fun q ↦
              ((prefFactor g mStar mStar * Real.exp (-a₃ * u ^ (2 * k))) *
                Real.exp (-a₁ * q.1 ^ 2)) * Real.exp (-a₂ * q.2 ^ 2) := by
            funext q
            dsimp only [limFn, a₁, a₂, a₃]
            rw [mul_assoc (prefFactor g mStar mStar), mul_assoc (prefFactor g mStar mStar),
              ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
          rw [heq]
          exact Integrable.mul_prod ((integrable_exp_neg_mul_sq ha₁).const_mul _)
            (integrable_exp_neg_mul_sq ha₂)
        rw [hvol2, integral_prod _ hint_q]
        simp_rw [limFn, integral_const_mul]
      simp_rw [hinner, integral_const_mul]
    rw [hfub, limitingWeightIntegral_eq_triple_integral]; unfold prefFactor; ring
  rw [hlim_val] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (hInner_eq n hn).symm

/-- **Repaired Lemma `thm:exact asymptotics`** (`main.tex:589-596`, `1438-1530`): exact
multivariate Laplace asymptotics for the local weights `localWeightN` (without the spurious `n^2`
prefactor and with the exact `1 / 2` quadrant-folding factor). -/
theorem tendsto_localWeightN {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 1))
    {mStar : ℝ} {k : ℕ} (hmax : IsMaxOfType g mStar k) {δ : ℝ} (hδ : 0 < δ)
    (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1)
    (huniq : ∀ m ∈ Icc (mStar - δ) (mStar + δ), m ≠ mStar → tiltingFn g m < tiltingFn g mStar) :
    Tendsto (localWeightN g mStar k δ) atTop (𝓝 (limitingWeightIntegral g mStar k)) := by
  rcases isMaxOfType_iff.mp hmax with ⟨hk, hm_ioo, hD_neg, _⟩
  have hg_cont : ContinuousOn g (Icc (mStar - δ) (mStar + δ)) := hg.continuousOn.mono hsub
  have hab : mStar - δ ≤ mStar + δ := by linarith
  have hle_max : ∀ m ∈ Icc (mStar - δ) (mStar + δ), tiltingFn g m ≤ tiltingFn g mStar := fun m hm ↦
    if h : m = mStar then h ▸ le_rfl else (huniq m hm h).le
  rcases overloadedTilting_taylor_bound hg hmax with
    ⟨δ₀, hδ₀_pos, C₁, hC₁_nn, C₂, hC₂_nn, _, htaylor⟩
  let a₁ : ℝ := -((1 / 2 : ℝ) * tiltingPartial22 mStar)
  let a₂ : ℝ := -((1 / 2 : ℝ) * tiltingPartial33 mStar)
  let a₃ : ℝ := -((1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar)
  have ha₁ : 0 < a₁ :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial22_neg hm_ioo))
  have ha₂ : 0 < a₂ :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (tiltingPartial33_neg hm_ioo))
  have ha₃ : 0 < a₃ := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hD_neg)
  let η : ℝ := min δ (min δ₀ (min (Real.pi / 4)
    (min (a₁ / (2 * (C₁ + 1))) (min (a₂ / (2 * (C₁ + 1))) (a₃ / (2 * (C₂ + 1)))))))
  have hη_pos : 0 < η := lt_min hδ (lt_min hδ₀_pos (lt_min (by positivity)
    (lt_min (div_pos ha₁ (by positivity))
      (lt_min (div_pos ha₂ (by positivity)) (div_pos ha₃ (by positivity))))))
  have hη_δ : η ≤ δ := min_le_left _ _
  have hη_δ₀ : η ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_pi4 : η ≤ Real.pi / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_pi2 : η ≤ Real.pi / 2 := hη_pi4.trans (by linarith [Real.pi_pos])
  have hquad : ∀ u θ₁ θ₂, |u| ≤ η → |θ₁| ≤ η → |θ₂| ≤ η →
      overloadedTilting g (mStar + u) θ₁ θ₂ - tiltingFn g mStar ≤
        -(a₁ / 2) * θ₁ ^ 2 - (a₂ / 2) * θ₂ ^ 2 - (a₃ / 2) * u ^ (2 * k) := by
    intro u θ₁ θ₂ hu hθ₁ hθ₂
    have hC₁_a₁ : C₁ * η ≤ a₁ / 2 := by
      have h1 : η ≤ a₁ / (2 * (C₁ + 1)) :=
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
          (min_le_left _ _)
      calc C₁ * η ≤ (C₁ + 1) * (a₁ / (2 * (C₁ + 1))) := by gcongr; linarith
        _ = a₁ / 2 := by field_simp [show C₁ + 1 ≠ 0 by linarith]
    have hC₁_a₂ : C₁ * η ≤ a₂ / 2 := by
      have h1 : η ≤ a₂ / (2 * (C₁ + 1)) :=
        ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
          (min_le_right _ _)).trans (min_le_left _ _)
      calc C₁ * η ≤ (C₁ + 1) * (a₂ / (2 * (C₁ + 1))) := by gcongr; linarith
        _ = a₂ / 2 := by field_simp [show C₁ + 1 ≠ 0 by linarith]
    have hC₂_a₃ : C₂ * η ≤ a₃ / 2 := by
      have h1 : η ≤ a₃ / (2 * (C₂ + 1)) :=
        ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
          (min_le_right _ _)).trans (min_le_right _ _)
      calc C₂ * η ≤ (C₂ + 1) * (a₃ / (2 * (C₂ + 1))) := by gcongr; linarith
        _ = a₃ / 2 := by field_simp [show C₂ + 1 ≠ 0 by linarith]
    have hup := (abs_le.mp (htaylor η hη_pos hη_δ₀ u θ₁ θ₂ hu hθ₁ hθ₂)).2
    have hpow_nn : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    have he1 : C₁ * η * θ₁ ^ 2 ≤ (a₁ / 2) * θ₁ ^ 2 := by gcongr
    have he2 : C₁ * η * θ₂ ^ 2 ≤ (a₂ / 2) * θ₂ ^ 2 := by gcongr
    have he3 : C₂ * η * u ^ (2 * k) ≤ (a₃ / 2) * u ^ (2 * k) := by gcongr
    dsimp only [a₁, a₂, a₃] at he1 he2 he3 ⊢; linarith
  let B₂ : Set (ℝ × (ℝ × ℝ)) :=
    Icc (mStar - δ) (mStar + δ) ×ˢ (Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 2))
  have hB₂_comp : IsCompact B₂ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hJ2_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
      ∫ m in (mStar - δ)..(mStar + δ), ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
          prefFactor g mStar m * (Real.sin θ₁ * Real.cos θ₂) *
            (kernelRatio g mStar m (θ₁ + Real.pi / 2) θ₂) ^ (n - 1)) atTop (𝓝 0) := by
    have hdec := tendsto_localWeightN_scaled_decay (k := k) hg_cont hsub hB₂_comp
      (fun p hp ↦ ⟨hp.1, trivial⟩) (w := fun p ↦ Real.sin p.2.1 * Real.cos p.2.2)
      ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).mul
        (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))).continuousOn
      (fun p _ ↦ by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (ψ := fun p ↦ (p.1, p.2.1 + Real.pi / 2, p.2.2))
      (continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
        (continuous_snd.comp continuous_snd)))
      (fun p hp ↦ kernelRatio_lt_one_shift1 (hsub hp.1) (hle_max p.1 hp.1) hp.2.1 hp.2.2)
    refine hdec.congr fun n ↦ congrArg _ (triple_intervalIntegral_eq_setIntegral_Icc hab
      Real.pi_div_two_pos.le Real.pi_div_two_pos.le (continuousOn_box_integrand (n := n) hg_cont
        hsub (w := fun q : ℝ × ℝ ↦ Real.sin q.1 * Real.cos q.2)
        ((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))
        (ψ₁ := fun θ ↦ θ + Real.pi / 2) (ψ₂ := fun θ ↦ θ)
        (continuous_id.add continuous_const) continuous_id)).symm
  have hJ3_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
      ∫ m in (mStar - δ)..(mStar + δ), ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
          prefFactor g mStar m * (Real.cos θ₁ * Real.sin θ₂) *
            (kernelRatio g mStar m θ₁ (θ₂ + Real.pi / 2)) ^ (n - 1)) atTop (𝓝 0) := by
    have hdec := tendsto_localWeightN_scaled_decay (k := k) hg_cont hsub hB₂_comp
      (fun p hp ↦ ⟨hp.1, trivial⟩) (w := fun p ↦ Real.cos p.2.1 * Real.sin p.2.2)
      ((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).mul
        (Real.continuous_sin.comp (continuous_snd.comp continuous_snd))).continuousOn
      (fun p _ ↦ by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (ψ := fun p ↦ (p.1, p.2.1, p.2.2 + Real.pi / 2))
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add continuous_const)))
      (fun p hp ↦ kernelRatio_lt_one_shift2 (hsub hp.1) (hle_max p.1 hp.1) hp.2.1 hp.2.2)
    refine hdec.congr fun n ↦ congrArg _ (triple_intervalIntegral_eq_setIntegral_Icc hab
      Real.pi_div_two_pos.le Real.pi_div_two_pos.le (continuousOn_box_integrand (n := n) hg_cont
        hsub (w := fun q : ℝ × ℝ ↦ Real.cos q.1 * Real.sin q.2)
        ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))
        (ψ₁ := fun θ ↦ θ) (ψ₂ := fun θ ↦ θ + Real.pi / 2)
        continuous_id (continuous_id.add continuous_const))).symm
  let B : Set (ℝ × (ℝ × ℝ)) :=
    Icc (mStar - δ) (mStar + δ) ×ˢ
      (Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2))
  let U : Set (ℝ × (ℝ × ℝ)) := Ioo (mStar - η) (mStar + η) ×ˢ (Ioo (-η) η ×ˢ Ioo (-η) η)
  have hB_comp : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hU_sub : U ⊆ B := fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
      ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
  let H : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun n p ↦
    prefFactor g mStar p.1 * (Real.cos p.2.1 * Real.cos p.2.2) *
      (kernelRatio g mStar p.1 p.2.1 p.2.2) ^ (n - 1)
  have hH_cont : ∀ n : ℕ, ContinuousOn (H n) B := fun n ↦
    continuousOn_box_integrand (n := n) hg_cont hsub
      (w := fun q : ℝ × ℝ ↦ Real.cos q.1 * Real.cos q.2)
      ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))
      (ψ₁ := fun θ ↦ θ) (ψ₂ := fun θ ↦ θ) continuous_id continuous_id
  have hOut_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
      ∫ p in B \ U, H n p) atTop (𝓝 0) :=
    tendsto_localWeightN_scaled_decay (k := k) hg_cont hsub (hB_comp.diff hU_open)
      (fun p hp ↦ ⟨hp.1.1, trivial⟩) (w := fun p ↦ Real.cos p.2.1 * Real.cos p.2.2)
      ((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).mul
        (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))).continuousOn
      (fun p _ ↦ by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (ψ := id) continuous_id
      (fun p hp ↦ kernelRatio_lt_one_outer hη_pos hsub huniq hp.1.1 hp.1.2.1 hp.1.2.2 hp.2)
  have hInner_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) *
      ∫ p in U, H n p) atTop (𝓝 (2 * limitingWeightIntegral g mStar k)) :=
    tendsto_inner_rescaled_integral hg hmax hδ hsub hη_pos hη_δ hη_pi4 hquad
  have hcomb := (((hInner_tendsto.const_mul (1 / 2 : ℝ)).add
    (hOut_tendsto.const_mul (1 / 2 : ℝ))).sub hJ2_tendsto).sub hJ3_tendsto
  rw [show (1 / 2 : ℝ) * (2 * limitingWeightIntegral g mStar k) + (1 / 2 : ℝ) * 0 - 0 - 0 =
    limitingWeightIntegral g mStar k by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [localWeightN_decomp hn hg_cont hδ hsub]
  have hI1_split :
      (∫ m in (mStar - δ)..(mStar + δ), ∫ θ₁ in (-(Real.pi / 2))..(Real.pi / 2),
          ∫ θ₂ in (-(Real.pi / 2))..(Real.pi / 2),
            prefFactor g mStar m * (Real.cos θ₁ * Real.cos θ₂) *
              (kernelRatio g mStar m θ₁ θ₂) ^ (n - 1)) =
        (∫ p in U, H n p) + ∫ p in B \ U, H n p := by
    have h1 := triple_intervalIntegral_eq_setIntegral_Icc hab
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2) (hH_cont n)
    have hintB : IntegrableOn (H n) B volume := (hH_cont n).integrableOn_compact hB_comp
    have h2 : ∫ p in B, H n p = (∫ p in U, H n p) + ∫ p in B \ U, H n p := by
      conv_lhs => rw [← union_sdiff_cancel hU_sub]
      rw [setIntegral_union disjoint_sdiff_self_right
        (hB_comp.measurableSet.diff hU_open.measurableSet)
        (hintB.mono_set hU_sub) (hintB.mono_set sdiff_subset)]
    exact h1.trans h2
  rw [hI1_split, mul_add]; ring

end ExactAsymptotics

/-! ### Literal Counterexample for `main.tex:594` -/

section LiteralCounterexample594

private lemma tiltingFn_zero_eq {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    tiltingFn (fun _ ↦ 0) m = 1 + Real.log (1 + Real.sqrt (1 - m ^ 2)) := by
  rw [tiltingFn_def, zero_add]
  have h1 : 0 ≤ (1 + m) / 2 := by linarith [hm.1]
  have h2 : 0 ≤ (1 - m) / 2 := by linarith [hm.2]
  have hmul : Real.sqrt ((1 + m) / 2) * Real.sqrt ((1 - m) / 2) = Real.sqrt (1 - m ^ 2) / 2 := by
    rw [← Real.sqrt_mul h1, show (1 + m) / 2 * ((1 - m) / 2) = (1 - m ^ 2) / 4 by ring,
      Real.sqrt_div (by nlinarith [hm.1, hm.2]), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  rw [show (Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)) ^ 2 = 1 + Real.sqrt (1 - m ^ 2) by
    calc _ = Real.sqrt ((1 + m) / 2) ^ 2 + Real.sqrt ((1 - m) / 2) ^ 2 +
            2 * (Real.sqrt ((1 + m) / 2) * Real.sqrt ((1 - m) / 2)) := by ring
      _ = (1 + m) / 2 + (1 - m) / 2 + 2 * (Real.sqrt (1 - m ^ 2) / 2) := by
          rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hmul]
      _ = 1 + Real.sqrt (1 - m ^ 2) := by ring]

private lemma isMaxOfType_zero_zero_one : IsMaxOfType (fun _ ↦ 0) 0 1 := by
  rw [isMaxOfType_iff]
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let psi : ℝ → ℝ := fun m ↦ 1 + Real.log (1 + Real.sqrt (1 - m ^ 2))
  let psi' : ℝ → ℝ := fun m ↦ (-m) / (Real.sqrt (1 - m ^ 2) * (1 + Real.sqrt (1 - m ^ 2)))
  have hev_eq : tiltingFn (fun _ ↦ 0) =ᶠ[𝓝 (0 : ℝ)] psi := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with m hm using tiltingFn_zero_eq hm
  have hderiv : ∀ m ∈ Ioo (-1 : ℝ) 1, HasDerivAt psi (psi' m) m := fun m hm ↦ by
    have h1m : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
    have hsq_pos : 0 < Real.sqrt (1 - m ^ 2) := Real.sqrt_pos.mpr h1m
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * m) m := by
      convert (hasDerivAt_pow 2 m).const_sub (1 : ℝ) using 1; ring
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        ((-m) / Real.sqrt (1 - m ^ 2)) m := by
      convert hinner.sqrt h1m.ne' using 1; field_simp [hsq_pos.ne']
    convert ((hsqrt.const_add (1 : ℝ)).log
      (by linarith : 1 + Real.sqrt (1 - m ^ 2) ≠ 0)).const_add (1 : ℝ) using 1
    dsimp only [psi']
    field_simp [hsq_pos.ne', show (1 : ℝ) + Real.sqrt (1 - m ^ 2) ≠ 0 by linarith]
  have hev_deriv : deriv (tiltingFn (fun _ ↦ 0)) =ᶠ[𝓝 (0 : ℝ)] psi' :=
    hev_eq.deriv.trans (by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with m hm using (hderiv m hm).deriv)
  have hd1 : deriv (tiltingFn (fun _ ↦ 0)) 0 = 0 := by
    rw [hev_deriv.eq_of_nhds]; simp [psi']
  have hd2 : iteratedDeriv 2 (tiltingFn (fun _ ↦ 0)) 0 = -(1 / 2 : ℝ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq]
    have hnum : HasDerivAt (fun x : ℝ ↦ -x) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hsqrt0 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) 0 0 := by
      have hinner0 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) 0 0 := by
        convert (hasDerivAt_pow 2 (0 : ℝ)).const_sub (1 : ℝ) using 1; norm_num
      convert hinner0.sqrt (by norm_num : (1 : ℝ) - 0 ^ 2 ≠ 0) using 1; norm_num
    have hden : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))
        0 0 := by
      convert hsqrt0.fun_mul (hsqrt0.const_add (1 : ℝ)) using 1; norm_num
    have hdiv := hnum.fun_div hden (by norm_num :
      Real.sqrt (1 - (0 : ℝ) ^ 2) * (1 + Real.sqrt (1 - (0 : ℝ) ^ 2)) ≠ 0)
    rw [show psi' = fun x : ℝ ↦ (-x) /
      (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2))) from rfl, hdiv.deriv]
    norm_num
  refine ⟨le_rfl, h0_mem, by rw [hd2]; norm_num, fun j hj1 hj2 ↦ ?_⟩
  have hj : j = 1 := by omega
  subst hj; rw [iteratedDeriv_one, hd1]

/-- Counterexample refuting both literal discrepancies in `main.tex:594` at `g ≡ 0`, `m* = 0`,
`k = 1`, `δ = 1 / 2`:
1. The literal `main.tex:594` LHS (`n^2 * localWeightN ...`) diverges to `+∞` and hence does not
   converge to the literal `main.tex:594` RHS `2 * limitingWeightIntegral (fun _ ↦ 0) 0 1`.
2. Even after removing the spurious `n^2`, `localWeightN (fun _ ↦ 0) 0 1 (1 / 2)` converges to
   `limitingWeightIntegral (fun _ ↦ 0) 0 1 > 0`, which is strictly half of (hence unequal to) the
   literal `main.tex:594` RHS `2 * limitingWeightIntegral (fun _ ↦ 0) 0 1`. -/
theorem exact_asymptotics_literal_594_counterexample :
    IsMaxOfType (fun _ ↦ 0) 0 1 ∧
      (∀ m ∈ Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2), m ≠ 0 →
        tiltingFn (fun _ ↦ 0) m < tiltingFn (fun _ ↦ 0) 0) ∧
      0 < limitingWeightIntegral (fun _ ↦ 0) 0 1 ∧
      Tendsto (localWeightN (fun _ ↦ 0) 0 1 (1 / 2)) atTop
        (𝓝 (limitingWeightIntegral (fun _ ↦ 0) 0 1)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * localWeightN (fun _ ↦ 0) 0 1 (1 / 2) n) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * localWeightN (fun _ ↦ 0) 0 1 (1 / 2) n) atTop
        (𝓝 (2 * limitingWeightIntegral (fun _ ↦ 0) 0 1)) ∧
      ¬ Tendsto (localWeightN (fun _ ↦ 0) 0 1 (1 / 2)) atTop
        (𝓝 (2 * limitingWeightIntegral (fun _ ↦ 0) 0 1)) := by
  have hmax : IsMaxOfType (fun _ ↦ 0) 0 1 := isMaxOfType_zero_zero_one
  have hsub : Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2) ⊆ Ioo (-1 : ℝ) 1 := fun m hm ↦
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have huniq : ∀ m ∈ Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2), m ≠ 0 →
      tiltingFn (fun _ ↦ 0) m < tiltingFn (fun _ ↦ 0) 0 := fun m hm hne ↦ by
    rw [tiltingFn_zero_eq (hsub hm), tiltingFn_zero_eq ⟨by norm_num, by norm_num⟩]
    have hsqrt_lt : Real.sqrt (1 - m ^ 2) < 1 := by
      simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by nlinarith [hm.1, hm.2])
        (by linarith [sq_pos_of_ne_zero hne] : 1 - m ^ 2 < 1)
    have hlog : Real.log (1 + Real.sqrt (1 - m ^ 2)) <
        Real.log (1 + Real.sqrt (1 - (0 : ℝ) ^ 2)) :=
      Real.log_lt_log (by positivity) (by norm_num; linarith)
    linarith
  have hL_pos : 0 < limitingWeightIntegral (fun _ ↦ 0) 0 1 := limitingWeightIntegral_pos hmax
  have htend : Tendsto (localWeightN (fun _ ↦ 0) 0 1 (1 / 2)) atTop
      (𝓝 (limitingWeightIntegral (fun _ ↦ 0) 0 1)) :=
    tendsto_localWeightN contDiffOn_const hmax (by norm_num) hsub huniq
  have hsq_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop := by
    have h1 := tendsto_natCast_atTop_atTop (R := ℝ)
    simpa [sq] using h1.atTop_mul_atTop₀ h1
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * localWeightN (fun _ ↦ 0) 0 1 (1 / 2) n)
      atTop atTop :=
    Tendsto.atTop_mul_pos hL_pos hsq_top htend
  exact ⟨hmax, huniq, hL_pos, htend, hdiv, not_tendsto_nhds_of_tendsto_atTop hdiv _, fun h ↦ by
    linarith [tendsto_nhds_unique htend h]⟩

end LiteralCounterexample594

end Papers.arxiv_2310_02899
