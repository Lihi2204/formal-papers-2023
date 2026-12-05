module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Yaremko, Andrey Yachmenev, "Fractional
   integration and differentiation", arXiv:2309.03207 (v1), https://arxiv.org/abs/2309.03207.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03207.Defs
public import Papers.arxiv_2309_03207.FractionalSeries

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Operator Scope, Algebraic Properties, and Binomial Representation for `arXiv:2309.03207`

Formalizes Sections 4, 5 (`\eqref{1.14}`–`\eqref{1.17}`), and 7 of Yaremko and Yachmenev
(`arXiv:2309.03207v1`):

1. **Section 4 (Operator scope)**: positive convergence criteria for the fractional derivative
   series `\eqref{1.13}` under geometric coefficient decay, linear growth exponents in
   `growthExponentSet`, analyticity (`HasFPowerSeriesOnBall`), and natural-number orders.
2. **Section 5, Eq. `\eqref{1.14}`**: algebraic identities for the falling factorial
   `(x)^{\underline{n}}` and its Gamma-quotient representation.
3. **Section 5, Eq. `\eqref{1.15}`**: termwise and infinite-series linearity (`f + g`) of
   `rlDerivSeriesTerm` and `rlDerivPiecewise`.
4. **Section 5, Eq. `\eqref{1.16}`**: termwise and infinite-series Leibniz product formula for
   `f * g`, both in falling-factorial form and via Euler's reflection formula for the Gamma
   function.
5. **Section 5, Eq. `\eqref{1.17}`**: linear combination `a • D_0^α f + b • D_0^β f` of two
   fractional derivatives of different orders of the same function.
6. **Section 7 (Discussion)**: Newton-binomial form
   `D^α f(x) = ∑ \binom{α}{k} I^{k - α}(1) D^k f(x)` expressed via both
   `MeasureTheory.riemannLiouvilleIntegral` (for `α < k`) and the unified piecewise operator
   `rlDerivPiecewise (α - k) 0 (fun _ ↦ 1)` (for all `α - k ∉ ℕ`).

## Main declarations

- `Papers.«arxiv-2309.03207».summable_rlDerivSeriesTerm_of_geom_bound`,
  `Papers.«arxiv-2309.03207».summable_rlDerivSeriesTerm_of_linear_growthExponent`,
  `Papers.«arxiv-2309.03207».summable_rlDerivSeriesTerm_of_hasFPowerSeriesOnBall`
- `Papers.«arxiv-2309.03207».fallingFactorial_real_eq_gamma_div`
- `Papers.«arxiv-2309.03207».rlDerivSeriesTerm_add`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm_add`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm_add_piecewise`
- `Papers.«arxiv-2309.03207».rlDerivSeriesTerm_mul_eq_leibniz`,
  `Papers.«arxiv-2309.03207».rlDerivSeriesTerm_mul_eq_fallingFactorial`,
  `Papers.«arxiv-2309.03207».fallingFactorial_div_gamma_eq_sin_reflection`,
  `Papers.«arxiv-2309.03207».rlDerivSeriesTerm_mul_eq_sin_reflection`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm_mul_sin_reflection`
- `Papers.«arxiv-2309.03207».linear_comb_rlDerivSeriesTerm_eq`,
  `Papers.«arxiv-2309.03207».hasSum_linear_comb_rlDerivSeriesTerm`
- `Papers.«arxiv-2309.03207».rlDerivSeriesTerm_eq_choose_mul_riemannLiouvilleIntegral_one`,
  `Papers.«arxiv-2309.03207».rlDerivSeriesTerm_eq_choose_mul_rlDerivPiecewise_one`

## Source correspondence

* `main.tex` (`arXiv:2309.03207v1`):
  - Section 4 (lines 148–156): `summable_rlDerivSeriesTerm_of_geom_bound`,
    `mem_growthExponentSet_of_abs_le`, `summable_rlDerivSeriesTerm_of_linear_growthExponent`,
    `summable_rlDerivSeriesTerm_of_hasFPowerSeriesOnBall`, `summable_rlDerivSeriesTerm_natCast`.
  - `\eqref{1.14}`: `fallingFactorial_one`, `fallingFactorial_two`,
    `fallingFactorial_natCast_self`, `fallingFactorial_natCast_of_lt`,
    `fallingFactorial_real_eq_gamma_div`.
  - `\eqref{1.15}`: `rlDerivSeriesTerm_add`, `hasSum_rlDerivSeriesTerm_add`,
    `hasSum_rlDerivSeriesTerm_add_piecewise`, `rlDerivPiecewise_add_of_hasFPowerSeriesOnBall`.
  - `\eqref{1.16}`: `rlDerivSeriesTerm_mul_eq_leibniz`,
    `rlDerivSeriesTerm_mul_eq_fallingFactorial`, `fallingFactorial_div_gamma_eq_sin_reflection`,
    `rlDerivSeriesTerm_mul_eq_sin_reflection`, `hasSum_rlDerivSeriesTerm_mul_sin_reflection`.
  - `\eqref{1.17}`: `linear_comb_rlDerivSeriesTerm_eq`, `hasSum_linear_comb_rlDerivSeriesTerm`.
  - Section 7 (line 271): `rlDerivSeriesTerm_eq_choose_mul_riemannLiouvilleIntegral_one`,
    `rlDerivSeriesTerm_eq_choose_mul_rlDerivPiecewise_one`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2309_03207

/-! ### Section 4: Positive Convergence Criteria (`main.tex` lines 148–156) -/

section OperatorScope

/-- If the normalized coefficients `\binom{α}{n} f^{(n)}(x) / Γ(n + 1 - α)` satisfy a geometric
bound `C * r^n` with `r * x < 1` at `x > 0`, then `rlDerivSeriesTerm α f x` is summable. -/
theorem summable_rlDerivSeriesTerm_of_geom_bound {α x C r : ℝ} {f : ℝ → ℝ}
    (hx : 0 < x) (hr : 0 ≤ r) (hrx : r * x < 1)
    (hbound : ∀ n : ℕ,
      |Ring.choose α n * iteratedDeriv n f x / Real.Gamma ((n : ℝ) + 1 - α)| ≤ C * r ^ n) :
    Summable (rlDerivSeriesTerm α f x) := by
  have hgeom : Summable (fun n : ℕ ↦ (C * x ^ (-α)) * (r * x) ^ n) :=
    (summable_geometric_of_lt_one (mul_nonneg hr hx.le) hrx).mul_left (C * x ^ (-α))
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, rlDerivSeriesTerm_def]
  have hpow : x ^ ((n : ℝ) - α) = x ^ n * x ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_natCast]
  have hpow_nn : 0 ≤ x ^ n * x ^ (-α) :=
    mul_nonneg (pow_nonneg hx.le n) (Real.rpow_nonneg hx.le (-α))
  have hgam : (n : ℝ) - α + 1 = (n : ℝ) + 1 - α := by ring
  have hrew : Ring.choose α n * (x ^ ((n : ℝ) - α) / Real.Gamma ((n : ℝ) - α + 1)) *
      iteratedDeriv n f x =
      (Ring.choose α n * iteratedDeriv n f x / Real.Gamma ((n : ℝ) + 1 - α)) *
        (x ^ n * x ^ (-α)) := by
    rw [hpow, hgam]; ring
  rw [hrew, abs_mul, abs_of_nonneg hpow_nn]
  calc |Ring.choose α n * iteratedDeriv n f x / Real.Gamma ((n : ℝ) + 1 - α)| *
        (x ^ n * x ^ (-α))
      ≤ (C * r ^ n) * (x ^ n * x ^ (-α)) :=
        mul_le_mul_of_nonneg_right (hbound n) hpow_nn
    _ = (C * x ^ (-α)) * (r * x) ^ n := by
        rw [mul_pow]; ring

/-- Any exponent `ω` witnessing a two-sided upper bound on the `n`-th normalized coefficient
belongs to `growthExponentSet α f x n`. -/
theorem mem_growthExponentSet_of_abs_le {α x h ω : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (habs : |Ring.choose α n * iteratedDeriv n f x / Real.Gamma ((n : ℝ) + 1 - α)| ≤ h * x ^ ω) :
    ω ∈ growthExponentSet α f x n :=
  mem_growthExponentSet_iff.mpr ⟨h, (le_abs_self _).trans habs⟩

/-- **Section 4 growth-exponent criterion**: for `0 < x < 1`, if each normalized coefficient
`\binom{α}{n} f^{(n)}(x) / Γ(n + 1 - α)` is bounded in absolute value by `h * x^ω` with
`c * n + d ≤ ω` (`c > 0`, `h ≥ 0`), then `rlDerivSeriesTerm α f x` is summable. -/
theorem summable_rlDerivSeriesTerm_of_linear_growthExponent {α x h c d : ℝ} {f : ℝ → ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hh : 0 ≤ h) (hc : 0 < c)
    (hgrowth : ∀ n : ℕ, ∃ ω : ℝ,
      c * (n : ℝ) + d ≤ ω ∧
      |Ring.choose α n * iteratedDeriv n f x / Real.Gamma ((n : ℝ) + 1 - α)| ≤ h * x ^ ω) :
    Summable (rlDerivSeriesTerm α f x) := by
  have hrx : x ^ c * x < 1 := by
    calc x ^ c * x = x ^ c * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (c + 1) := (Real.rpow_add hx0 c 1).symm
      _ < 1 := Real.rpow_lt_one hx0.le hx1 (by linarith)
  refine summable_rlDerivSeriesTerm_of_geom_bound (C := h * x ^ d) hx0
    (Real.rpow_nonneg hx0.le c) hrx fun n ↦ ?_
  obtain ⟨ω, hω_lin, hω_abs⟩ := hgrowth n
  have hpow_le : x ^ ω ≤ x ^ (c * (n : ℝ) + d) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hω_lin
  have hpow_eq : x ^ (c * (n : ℝ) + d) = x ^ d * (x ^ c) ^ n := by
    rw [Real.rpow_add hx0, Real.rpow_mul hx0.le, Real.rpow_natCast, mul_comm]
  calc |Ring.choose α n * iteratedDeriv n f x / Real.Gamma ((n : ℝ) + 1 - α)|
      ≤ h * x ^ ω := hω_abs
    _ ≤ h * (x ^ d * (x ^ c) ^ n) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left hpow_le hh
    _ = (h * x ^ d) * (x ^ c) ^ n := by ring

/-- Summability of `rlDerivSeriesTerm α f x` for any function `f` represented by a power series
centered at `x > 0` with `‖x‖ₑ < r`. -/
theorem summable_rlDerivSeriesTerm_of_hasFPowerSeriesOnBall {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {α x : ℝ} {r : ℝ≥0∞} (hx : 0 < x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    Summable (rlDerivSeriesTerm α f x) :=
  (hasSum_rlDerivSeriesTerm hx hf hxr).summable

/-- For natural-number orders `α = m : ℕ`, `rlDerivSeriesTerm (m : ℝ) f x` is summable for
every function `f : ℝ → ℝ` and point `x : ℝ` without analyticity assumptions. -/
theorem summable_rlDerivSeriesTerm_natCast (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    Summable (rlDerivSeriesTerm (m : ℝ) f x) :=
  (hasSum_rlDerivSeriesTerm_natCast m f x).summable

end OperatorScope

/-! ### Section 5, Eq. `(1.14)`: Falling Factorial Identities (`main.tex` lines 160–163) -/

section FallingFactorial

theorem fallingFactorial_one {R : Type*} [CommRing R] (x : R) :
    fallingFactorial x 1 = x := by
  simp [fallingFactorial_succ]

theorem fallingFactorial_two {R : Type*} [CommRing R] (x : R) :
    fallingFactorial x 2 = x * (x - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, fallingFactorial_succ, fallingFactorial_one, Nat.cast_one]

@[simp]
theorem fallingFactorial_natCast_self {R : Type*} [CommRing R] (n : ℕ) :
    fallingFactorial (n : R) n = (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fallingFactorial_def, Finset.prod_range_succ']
    have hprod : ∏ k ∈ Finset.range n, (((n + 1 : ℕ) : R) - ((k + 1 : ℕ) : R)) =
        fallingFactorial (n : R) n := by
      rw [fallingFactorial_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hprod, ih, Nat.cast_zero, sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_comm]

theorem fallingFactorial_natCast_of_lt {R : Type*} [CommRing R] {m n : ℕ} (hmn : m < n) :
    fallingFactorial (m : R) n = 0 := by
  rw [fallingFactorial_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hmn) (sub_self (m : R))

/-- **Eq. `\eqref{1.14}` Gamma-quotient identity**: whenever `Real.Gamma (α + 1) ≠ 0`
(i.e., `α + 1 ∉ -ℕ`), `(α)^{\underline{k}} = Γ(α + 1) / Γ(α - k + 1)` for every `k : ℕ`. -/
theorem fallingFactorial_real_eq_gamma_div {α : ℝ} (hGamma : Real.Gamma (α + 1) ≠ 0) (k : ℕ) :
    fallingFactorial α k = Real.Gamma (α + 1) / Real.Gamma (α - (k : ℝ) + 1) := by
  induction k with
  | zero =>
    simp [div_self hGamma]
  | succ k ih =>
    rw [fallingFactorial_succ, ih]
    by_cases hk : α - (k : ℝ) = 0
    · have hk1 : α - ((k + 1 : ℕ) : ℝ) + 1 = 0 := by push_cast; linarith
      rw [hk, mul_zero, hk1, Real.Gamma_zero, div_zero]
    · have hstep : Real.Gamma (α - (k : ℝ) + 1) =
          (α - (k : ℝ)) * Real.Gamma (α - (k : ℝ)) :=
        Real.Gamma_add_one hk
      have harg : α - ((k + 1 : ℕ) : ℝ) + 1 = α - (k : ℝ) := by push_cast; ring
      rw [hstep, harg, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hk]

/-- Convenience form of `fallingFactorial_real_eq_gamma_div` under `∀ m : ℕ, α + 1 ≠ -(m : ℝ)`. -/
theorem fallingFactorial_real_eq_gamma_div_of_not_neg_int {α : ℝ}
    (hα : ∀ m : ℕ, α + 1 ≠ -(m : ℝ)) (k : ℕ) :
    fallingFactorial α k = Real.Gamma (α + 1) / Real.Gamma (α - (k : ℝ) + 1) :=
  fallingFactorial_real_eq_gamma_div (Real.Gamma_ne_zero hα) k

end FallingFactorial

/-! ### Section 5, Eq. `(1.15)`: Linearity / Derivative of Sum (`main.tex` lines 166–169) -/

section SumRule

/-- Termwise additivity of `rlDerivSeriesTerm` (`\eqref{1.15}`). -/
theorem rlDerivSeriesTerm_add (α x : ℝ) {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    rlDerivSeriesTerm α (f + g) x k =
      rlDerivSeriesTerm α f x k + rlDerivSeriesTerm α g x k := by
  simp only [rlDerivSeriesTerm_def, iteratedDeriv_add hf hg]
  ring

/-- **Eq. `\eqref{1.15}` (infinite-series linearity)**: if `rlDerivSeriesTerm α f x` sums to `L₁`
and `rlDerivSeriesTerm α g x` sums to `L₂` for smooth `f, g`, then `rlDerivSeriesTerm α (f + g) x`
sums to `L₁ + L₂`. -/
theorem hasSum_rlDerivSeriesTerm_add {α x L₁ L₂ : ℝ} {f g : ℝ → ℝ}
    (hf : HasSum (rlDerivSeriesTerm α f x) L₁)
    (hg : HasSum (rlDerivSeriesTerm α g x) L₂)
    (hcd : ∀ k : ℕ, ContDiffAt ℝ k f x ∧ ContDiffAt ℝ k g x) :
    HasSum (rlDerivSeriesTerm α (f + g) x) (L₁ + L₂) :=
  (hf.add hg).congr_fun fun k ↦ rlDerivSeriesTerm_add α x (hcd k).1 (hcd k).2

/-- **Eq. `\eqref{1.15}` (analytic sum evaluation)**: for `0 < x` and functions `f, g` represented
by power series centered at `x` with `‖x‖ₑ < r₁, r₂`, `rlDerivSeriesTerm α (f + g) x` sums to
`rlDerivPiecewise α 0 f x + rlDerivPiecewise α 0 g x`. -/
theorem hasSum_rlDerivSeriesTerm_add_piecewise
    {f g : ℝ → ℝ} {p₁ p₂ : FormalMultilinearSeries ℝ ℝ ℝ} {α x : ℝ} {r₁ r₂ : ℝ≥0∞}
    (hx : 0 < x) (hf : HasFPowerSeriesOnBall f p₁ x r₁) (hxr₁ : ‖x‖ₑ < r₁)
    (hg : HasFPowerSeriesOnBall g p₂ x r₂) (hxr₂ : ‖x‖ₑ < r₂) :
    HasSum (rlDerivSeriesTerm α (f + g) x)
      (rlDerivPiecewise α 0 f x + rlDerivPiecewise α 0 g x) :=
  hasSum_rlDerivSeriesTerm_add
    (hasSum_rlDerivSeriesTerm hx hf hxr₁)
    (hasSum_rlDerivSeriesTerm hx hg hxr₂)
    fun _ ↦ ⟨hf.analyticAt.contDiffAt.of_le le_top, hg.analyticAt.contDiffAt.of_le le_top⟩

/-- Additivity of `rlDerivPiecewise α 0` on analytic functions (`\eqref{1.15}`). -/
theorem rlDerivPiecewise_add_of_hasFPowerSeriesOnBall
    {f g : ℝ → ℝ} {p₁ p₂ : FormalMultilinearSeries ℝ ℝ ℝ} {α x : ℝ} {r₁ r₂ : ℝ≥0∞}
    (hx : 0 < x) (hf : HasFPowerSeriesOnBall f p₁ x r₁) (hxr₁ : ‖x‖ₑ < r₁)
    (hg : HasFPowerSeriesOnBall g p₂ x r₂) (hxr₂ : ‖x‖ₑ < r₂) :
    rlDerivPiecewise α 0 (f + g) x =
      rlDerivPiecewise α 0 f x + rlDerivPiecewise α 0 g x := by
  have hr_pos : 0 < min r₁ r₂ := (eNorm_pos.mpr hx.ne').trans (lt_min hxr₁ hxr₂)
  have hfg : HasFPowerSeriesOnBall (f + g) (p₁ + p₂) x (min r₁ r₂) :=
    (hf.mono hr_pos (min_le_left r₁ r₂)).add (hg.mono hr_pos (min_le_right r₁ r₂))
  exact (hasSum_rlDerivSeriesTerm hx hfg (lt_min hxr₁ hxr₂)).unique
    (hasSum_rlDerivSeriesTerm_add_piecewise hx hf hxr₁ hg hxr₂)

end SumRule

/-! ### Section 5, Eq. `(1.16)`: Product / Leibniz Rule & Euler Reflection
(`main.tex` lines 172–175) -/

section ProductRule

private lemma hasFPowerSeriesOnBall_mul
    {f g : ℝ → ℝ} {p₁ p₂ : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r₁ r₂ : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p₁ x r₁) (hg : HasFPowerSeriesOnBall g p₂ x r₂) :
    ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f * g) p x (min r₁ r₂) := by
  let cf : ℕ → ℝ := fun n ↦ p₁ n fun _ ↦ 1
  let cg : ℕ → ℝ := fun n ↦ p₂ n fun _ ↦ 1
  let cfg : ℕ → ℝ := fun n ↦ ∑ kl ∈ Finset.antidiagonal n, cf kl.1 * cg kl.2
  refine ⟨FormalMultilinearSeries.ofScalars ℝ cfg, ?_⟩
  have hcf_norm : ∀ n, ‖cf n‖ ≤ ‖p₁ n‖ := fun n ↦ by
    calc ‖p₁ n fun _ ↦ 1‖ ≤ ‖p₁ n‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ := (p₁ n).le_opNorm _
      _ = ‖p₁ n‖ := by simp
  have hcg_norm : ∀ n, ‖cg n‖ ≤ ‖p₂ n‖ := fun n ↦ by
    calc ‖p₂ n fun _ ↦ 1‖ ≤ ‖p₂ n‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ := (p₂ n).le_opNorm _
      _ = ‖p₂ n‖ := by simp
  have hp₁_eval : ∀ (n : ℕ) (y : ℝ), p₁ n (fun _ ↦ y) = cf n * y ^ n := fun n y ↦ by
    have hsmul : (fun _ : Fin n ↦ y) = fun i : Fin n ↦ y • (1 : ℝ) := by ext; simp
    rw [hsmul, (p₁ n).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hp₂_eval : ∀ (n : ℕ) (y : ℝ), p₂ n (fun _ ↦ y) = cg n * y ^ n := fun n y ↦ by
    have hsmul : (fun _ : Fin n ↦ y) = fun i : Fin n ↦ y • (1 : ℝ) := by ext; simp
    rw [hsmul, (p₂ n).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hsumm_norm : ∀ r' : ℝ≥0, (r' : ℝ≥0∞) < min r₁ r₂ →
      Summable (fun n ↦ ‖cf n * (r' : ℝ) ^ n‖) ∧
        Summable (fun n ↦ ‖cg n * (r' : ℝ) ^ n‖) := by
    intro r' hr'
    have hr₁ : (r' : ℝ≥0∞) < p₁.radius := (lt_min_iff.mp hr').1.trans_le hf.r_le
    have hr₂ : (r' : ℝ≥0∞) < p₂.radius := (lt_min_iff.mp hr').2.trans_le hg.r_le
    refine ⟨?_, ?_⟩
    · refine (p₁.summable_norm_mul_pow hr₁).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg r'.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (hcf_norm n) (pow_nonneg r'.coe_nonneg n)
    · refine (p₂.summable_norm_mul_pow hr₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg r'.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (hcg_norm n) (pow_nonneg r'.coe_nonneg n)
  refine
    { r_le := ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦
        FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      r_pos := lt_min hf.r_pos hg.r_pos
      hasSum := fun {y} hy ↦ ?_ }
  · obtain ⟨hs₁, hs₂⟩ := hsumm_norm r' hr'
    have hanti := summable_norm_sum_mul_antidiagonal_of_summable_norm hs₁ hs₂
    refine hanti.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm,
      ← Real.norm_of_nonneg (pow_nonneg r'.coe_nonneg n), ← norm_mul]
    congr 1
    dsimp only [cfg]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum_eq : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [← hsum_eq, pow_add]
    ring
  · have hy_nn : (‖y‖₊ : ℝ≥0∞) < min r₁ r₂ := by
      simpa [edist_zero_right, eNorm_eq_nnNorm] using hy
    obtain ⟨hs₁, hs₂⟩ := hsumm_norm ‖y‖₊ hy_nn
    have hs₁' : Summable (fun n ↦ ‖cf n * y ^ n‖) := by simpa [norm_mul, norm_pow] using hs₁
    have hs₂' : Summable (fun n ↦ ‖cg n * y ^ n‖) := by simpa [norm_mul, norm_pow] using hs₂
    have hy₁ : y ∈ Metric.eball (0 : ℝ) r₁ :=
      Metric.eball_subset_eball (min_le_left r₁ r₂) hy
    have hy₂ : y ∈ Metric.eball (0 : ℝ) r₂ :=
      Metric.eball_subset_eball (min_le_right r₁ r₂) hy
    have hsum₁ : HasSum (fun n ↦ cf n * y ^ n) (f (x + y)) := by
      simpa only [hp₁_eval] using hf.hasSum hy₁
    have hsum₂ : HasSum (fun n ↦ cg n * y ^ n) (g (x + y)) := by
      simpa only [hp₂_eval] using hg.hasSum hy₂
    have hprod_sum : HasSum
        (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, (cf kl.1 * y ^ kl.1) * (cg kl.2 * y ^ kl.2))
        (f (x + y) * g (x + y)) := by
      rw [← hsum₁.tsum_eq, ← hsum₂.tsum_eq,
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs₁' hs₂']
      exact (summable_sum_mul_antidiagonal_of_summable_norm' hs₁' hs₁'.of_norm
        hs₂' hs₂'.of_norm).hasSum
    refine hprod_sum.congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp only [cfg]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum_eq : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [← hsum_eq, pow_add]
    ring

/-- **Eq. `\eqref{1.16}` (step 1, binomial Leibniz expansion)** of
`rlDerivSeriesTerm α (f * g) x k`. -/
theorem rlDerivSeriesTerm_mul_eq_leibniz (α x : ℝ) {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    rlDerivSeriesTerm α (f * g) x k =
      Ring.choose α k * (x ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) - α + 1)) *
        ∑ h ∈ Finset.range (k + 1),
          (k.choose h : ℝ) * iteratedDeriv h f x * iteratedDeriv (k - h) g x := by
  rw [rlDerivSeriesTerm_def, iteratedDeriv_mul hf hg]

/-- **Eq. `\eqref{1.16}` (step 2, falling-factorial Leibniz expansion)** of
`rlDerivSeriesTerm α (f * g) x k`. -/
theorem rlDerivSeriesTerm_mul_eq_fallingFactorial (α x : ℝ) {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    rlDerivSeriesTerm α (f * g) x k =
      fallingFactorial α k * x ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) - α + 1) *
        ∑ h ∈ Finset.range (k + 1),
          ((1 / (h.factorial : ℝ)) * iteratedDeriv h f x) *
            ((1 / ((k - h).factorial : ℝ)) * iteratedDeriv (k - h) g x) := by
  rw [rlDerivSeriesTerm_mul_eq_leibniz α x hf hg, fallingFactorial_eq_factorial_mul_choose α k]
  have hsum : (∑ h ∈ Finset.range (k + 1),
      (k.choose h : ℝ) * iteratedDeriv h f x * iteratedDeriv (k - h) g x) =
      (k.factorial : ℝ) * ∑ h ∈ Finset.range (k + 1),
        ((1 / (h.factorial : ℝ)) * iteratedDeriv h f x) *
          ((1 / ((k - h).factorial : ℝ)) * iteratedDeriv (k - h) g x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hle : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hch : (k.choose h : ℝ) * (h.factorial : ℝ) * ((k - h).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hh_ne : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
    have hkh_ne : ((k - h).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - h))
    rw [← hch]
    field_simp [hh_ne, hkh_ne]
  rw [hsum]
  ring

/-- **Eq. `\eqref{1.16}` (Euler reflection identity)**: for any non-integer `α : ℝ` and `k : ℕ`,
`(α)^{\underline{k}} / Γ(k - α + 1) = (Γ(α + 1) / π) * (sin(π α - π k) / (α - k))`. -/
theorem fallingFactorial_div_gamma_eq_sin_reflection {α : ℝ}
    (hα : ∀ m : ℤ, α ≠ (m : ℝ)) (k : ℕ) :
    fallingFactorial α k / Real.Gamma ((k : ℝ) - α + 1) =
      (Real.Gamma (α + 1) / Real.pi) *
        (Real.sin (Real.pi * α - Real.pi * (k : ℝ)) / (α - (k : ℝ))) := by
  have hα_pos : Real.Gamma (α + 1) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m hm ↦ hα (-(m + 1 : ℤ)) ?_
    push_cast
    linarith
  have hα_sub_ne : α - (k : ℝ) ≠ 0 := fun h ↦ hα (k : ℤ) (by push_cast; linarith)
  have hs_ne : Real.Gamma (α - (k : ℝ) + 1) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m hm ↦ hα ((k : ℤ) - (m : ℤ) - 1) ?_
    push_cast
    linarith
  have hsin_ne : Real.sin (Real.pi * α - Real.pi * (k : ℝ)) ≠ 0 := by
    rw [ne_eq, Real.sin_eq_zero_iff]
    rintro ⟨n, hn⟩
    apply hα (n + (k : ℤ))
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : Real.pi * α = Real.pi * ((n + (k : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact mul_left_cancel₀ hpi heq
  have hrefl : Real.Gamma (α - (k : ℝ) + 1) * Real.Gamma ((k : ℝ) - α) =
      Real.pi / (-Real.sin (Real.pi * α - Real.pi * (k : ℝ))) := by
    have h1 : 1 - (α - (k : ℝ) + 1) = (k : ℝ) - α := by ring
    have h2 : Real.pi * (α - (k : ℝ) + 1) = (Real.pi * α - Real.pi * (k : ℝ)) + Real.pi := by
      ring
    have hr := Real.Gamma_mul_Gamma_one_sub (α - (k : ℝ) + 1)
    rw [h1, h2, Real.sin_add_pi] at hr
    exact hr
  have hk_sub_ne : (k : ℝ) - α ≠ 0 := fun h ↦ hα_sub_ne (by linarith)
  have hgam_k : Real.Gamma ((k : ℝ) - α + 1) =
      ((k : ℝ) - α) * Real.Gamma ((k : ℝ) - α) :=
    Real.Gamma_add_one hk_sub_ne
  have hgam_sub : Real.Gamma ((k : ℝ) - α) =
      (Real.pi / (-Real.sin (Real.pi * α - Real.pi * (k : ℝ)))) /
        Real.Gamma (α - (k : ℝ) + 1) :=
    eq_div_of_mul_eq hs_ne (mul_comm (Real.Gamma (α - (k : ℝ) + 1)) _ ▸ hrefl)
  rw [fallingFactorial_real_eq_gamma_div hα_pos k, hgam_k, hgam_sub]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hs_ne, hα_sub_ne, hsin_ne, hpi]
  ring

/-- **Eq. `\eqref{1.16}` (step 3, Euler-reflection Leibniz term)** of
`rlDerivSeriesTerm α (f * g) x k` for non-integer `α : ℝ`. -/
theorem rlDerivSeriesTerm_mul_eq_sin_reflection {α : ℝ}
    (hα : ∀ m : ℤ, α ≠ (m : ℝ)) (x : ℝ) {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    rlDerivSeriesTerm α (f * g) x k =
      (Real.Gamma (α + 1) / Real.pi) *
        (Real.sin (Real.pi * α - Real.pi * (k : ℝ)) * x ^ ((k : ℝ) - α) / (α - (k : ℝ))) *
        ∑ h ∈ Finset.range (k + 1),
          ((1 / (h.factorial : ℝ)) * iteratedDeriv h f x) *
            ((1 / ((k - h).factorial : ℝ)) * iteratedDeriv (k - h) g x) := by
  rw [rlDerivSeriesTerm_mul_eq_fallingFactorial α x hf hg]
  have hsplit : fallingFactorial α k * x ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) - α + 1) =
      (fallingFactorial α k / Real.Gamma ((k : ℝ) - α + 1)) * x ^ ((k : ℝ) - α) := by ring
  rw [hsplit, fallingFactorial_div_gamma_eq_sin_reflection hα k]
  ring

/-- **Eq. `\eqref{1.16}` (infinite-series Euler-reflection Leibniz rule)**: for `0 < x`,
non-integer `α : ℝ`, and analytic `f, g` at `x`, the Euler-reflection Leibniz series sums to
`rlDerivPiecewise α 0 (f * g) x`. -/
theorem hasSum_rlDerivSeriesTerm_mul_sin_reflection
    {f g : ℝ → ℝ} {p₁ p₂ : FormalMultilinearSeries ℝ ℝ ℝ} {α x : ℝ} {r₁ r₂ : ℝ≥0∞}
    (hx : 0 < x) (hα : ∀ m : ℤ, α ≠ (m : ℝ))
    (hf : HasFPowerSeriesOnBall f p₁ x r₁) (hxr₁ : ‖x‖ₑ < r₁)
    (hg : HasFPowerSeriesOnBall g p₂ x r₂) (hxr₂ : ‖x‖ₑ < r₂) :
    HasSum
      (fun k : ℕ ↦
        (Real.Gamma (α + 1) / Real.pi) *
          (Real.sin (Real.pi * α - Real.pi * (k : ℝ)) * x ^ ((k : ℝ) - α) / (α - (k : ℝ))) *
          ∑ h ∈ Finset.range (k + 1),
            ((1 / (h.factorial : ℝ)) * iteratedDeriv h f x) *
              ((1 / ((k - h).factorial : ℝ)) * iteratedDeriv (k - h) g x))
      (rlDerivPiecewise α 0 (f * g) x) := by
  obtain ⟨pfg, hfg⟩ := hasFPowerSeriesOnBall_mul hf hg
  exact (hasSum_rlDerivSeriesTerm hx hfg (lt_min hxr₁ hxr₂)).congr_fun fun _ ↦
    (rlDerivSeriesTerm_mul_eq_sin_reflection hα x
      (hf.analyticAt.contDiffAt.of_le le_top)
      (hg.analyticAt.contDiffAt.of_le le_top)).symm

end ProductRule

/-! ### Section 5, Eq. `(1.17)`: Linear Combination of Different Orders
(`main.tex` lines 178–181) -/

section LinearCombOrders

/-- **Eq. `\eqref{1.17}` (termwise identity)**: linear combination `a * D^α + b * D^β` of two
fractional-derivative series terms of different orders at `0 < x`. -/
theorem linear_comb_rlDerivSeriesTerm_eq {a b α β x : ℝ} (hx : 0 < x)
    (f : ℝ → ℝ) (k : ℕ) :
    a * rlDerivSeriesTerm α f x k + b * rlDerivSeriesTerm β f x k =
      (x ^ k / (k.factorial : ℝ)) *
        (a * (fallingFactorial α k * x ^ (-α) / Real.Gamma ((k : ℝ) - α + 1)) +
          b * (fallingFactorial β k * x ^ (-β) / Real.Gamma ((k : ℝ) - β + 1))) *
        iteratedDeriv k f x := by
  have hterm : ∀ γ : ℝ, rlDerivSeriesTerm γ f x k =
      (x ^ k / (k.factorial : ℝ)) *
        (fallingFactorial γ k * x ^ (-γ) / Real.Gamma ((k : ℝ) - γ + 1)) *
        iteratedDeriv k f x := by
    intro γ
    rw [rlDerivSeriesTerm_def, fallingFactorial_eq_factorial_mul_choose γ k]
    have hpow : x ^ ((k : ℝ) - γ) = x ^ k * x ^ (-γ) := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_natCast]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hpow]
    field_simp [hk_ne]
  rw [hterm α, hterm β]
  ring

/-- **Eq. `\eqref{1.17}` (infinite-series identity)**: for `0 < x` and analytic `f` at `x`, the
combined series sums to `a * rlDerivPiecewise α 0 f x + b * rlDerivPiecewise β 0 f x`. -/
theorem hasSum_linear_comb_rlDerivSeriesTerm
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a b α β x : ℝ} {r : ℝ≥0∞}
    (hx : 0 < x) (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    HasSum
      (fun k : ℕ ↦
        (x ^ k / (k.factorial : ℝ)) *
          (a * (fallingFactorial α k * x ^ (-α) / Real.Gamma ((k : ℝ) - α + 1)) +
            b * (fallingFactorial β k * x ^ (-β) / Real.Gamma ((k : ℝ) - β + 1))) *
          iteratedDeriv k f x)
      (a * rlDerivPiecewise α 0 f x + b * rlDerivPiecewise β 0 f x) :=
  (((hasSum_rlDerivSeriesTerm (α := α) hx hf hxr).mul_left a).add
    ((hasSum_rlDerivSeriesTerm (α := β) hx hf hxr).mul_left b)).congr_fun fun k ↦
      (linear_comb_rlDerivSeriesTerm_eq hx f k).symm

end LinearCombOrders

/-! ### Section 7: Newton Binomial Representation (`main.tex` line 271) -/

section BinomialRemark

/-- **Section 7 binomial remark (integral regime `α < k`)**: for `0 < x` and `α < k`,
`rlDerivSeriesTerm α f x k = Ring.choose α k * I_{0^+}^{k - α}(1)(x) * f^{(k)}(x)`. -/
theorem rlDerivSeriesTerm_eq_choose_mul_riemannLiouvilleIntegral_one
    {α x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) {k : ℕ} (hαk : α < (k : ℝ)) :
    rlDerivSeriesTerm α f x k =
      Ring.choose α k *
        riemannLiouvilleIntegral ((k : ℝ) - α) 0 (fun _ ↦ (1 : ℝ)) x *
        iteratedDeriv k f x := by
  rw [rlDerivSeriesTerm_def, riemannLiouvilleIntegral_const (sub_pos.mpr hαk) hx.le (1 : ℝ),
    sub_zero, smul_eq_mul, mul_one]

/-- **Section 7 binomial remark (all orders `α - k ∉ ℕ`)**: for `0 < x` and `α - k ∉ ℕ`,
`rlDerivSeriesTerm α f x k = Ring.choose α k * D_{0^+}^{α - k}(1)(x) * f^{(k)}(x)` using the
piecewise Riemann–Liouville operator `rlDerivPiecewise`. -/
theorem rlDerivSeriesTerm_eq_choose_mul_rlDerivPiecewise_one
    {α x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) {k : ℕ}
    (hnotnat : ∀ m : ℕ, α - (k : ℝ) ≠ (m : ℝ)) :
    rlDerivSeriesTerm α f x k =
      Ring.choose α k *
        rlDerivPiecewise (α - (k : ℝ)) 0 (fun _ ↦ (1 : ℝ)) x *
        iteratedDeriv k f x := by
  rcases lt_trichotomy (α - (k : ℝ)) 0 with hneg | hzero | hpos
  · rw [rlDerivPiecewise_of_neg hneg, neg_sub]
    exact rlDerivSeriesTerm_eq_choose_mul_riemannLiouvilleIntegral_one hx f (by linarith)
  · exact absurd hzero (by simpa using hnotnat 0)
  · rw [rlDerivPiecewise_of_pos_not_nat hpos hnotnat]
    have hcongr : riemannLiouvilleDerivOrder (Nat.ceil (α - (k : ℝ))) (α - (k : ℝ)) 0
        (fun _ ↦ (1 : ℝ)) x =
        riemannLiouvilleDerivOrder (Nat.ceil (α - (k : ℝ))) (α - (k : ℝ)) 0
          (fun t : ℝ ↦ (t - 0) ^ (0 : ℝ)) x := by
      refine riemannLiouvilleDerivOrder_congr (b := x + 1) ⟨hx, by linarith⟩ fun t _ ↦ ?_
      simp
    have hlt : α - (k : ℝ) < (Nat.ceil (α - (k : ℝ)) : ℝ) :=
      lt_of_le_of_ne (Nat.le_ceil _) (hnotnat _)
    have hGam : ∀ j : ℕ, (0 : ℝ) + 1 - (α - (k : ℝ)) ≠ -(j : ℝ) := by
      intro j hj
      apply hnotnat (j + 1)
      push_cast
      linarith
    rw [hcongr, riemannLiouvilleDerivOrder_sub_rpow hx (by norm_num) hlt hGam,
      zero_add, Real.Gamma_one, sub_zero, rlDerivSeriesTerm_def,
      show 1 - (α - (k : ℝ)) = (k : ℝ) - α + 1 by ring,
      show 0 - (α - (k : ℝ)) = (k : ℝ) - α by ring]
    ring

/-- Convenience form of `rlDerivSeriesTerm_eq_choose_mul_rlDerivPiecewise_one` for non-integer
`α : ℝ`. -/
theorem rlDerivSeriesTerm_eq_choose_mul_rlDerivPiecewise_one_of_not_int
    {α x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) (k : ℕ) (hα : ∀ m : ℤ, α ≠ (m : ℝ)) :
    rlDerivSeriesTerm α f x k =
      Ring.choose α k *
        rlDerivPiecewise (α - (k : ℝ)) 0 (fun _ ↦ (1 : ℝ)) x *
        iteratedDeriv k f x :=
  rlDerivSeriesTerm_eq_choose_mul_rlDerivPiecewise_one hx f fun m hm ↦
    hα ((m : ℤ) + (k : ℤ)) (by push_cast; linarith)

end BinomialRemark

end Papers.arxiv_2309_03207
