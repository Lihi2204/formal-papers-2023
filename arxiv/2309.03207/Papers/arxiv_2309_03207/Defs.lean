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

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for `arXiv:2309.03207`

Defines the piecewise Riemann–Liouville fractional derivative operator, complex-order
Riemann–Liouville integral and derivative operators, Grünwald–Letnikov left- and right-sided
fractional difference quotients, integration-by-parts and fractional-calculus series terms,
falling factorials, truncated fractional differential operators, and Section 4 growth exponent
sets on top of `PaperLib.Analysis.SpecialFunctions.RiemannLiouville`,
`PaperLib.Analysis.SpecialFunctions.FractionalDerivative`, and `Mathlib.RingTheory.Binomial`.

## Main declarations

- `Papers.«arxiv-2309.03207».rlDerivPiecewise`: piecewise Riemann–Liouville fractional derivative
  for positive non-integer, natural, zero, and negative orders.
- `Papers.«arxiv-2309.03207».rlIntegralC`, `Papers.«arxiv-2309.03207».rlDerivOrderC`:
  complex-order left-sided Riemann–Liouville fractional integral and derivative anchored at `a`.
- `Papers.«arxiv-2309.03207».grunwaldLetnikovLeftApprox`,
  `Papers.«arxiv-2309.03207».HasGrunwaldLetnikovLeftDeriv`,
  `Papers.«arxiv-2309.03207».grunwaldLetnikovRightApprox`,
  `Papers.«arxiv-2309.03207».HasGrunwaldLetnikovRightDeriv`: Grünwald–Letnikov finite-difference
  approximants and limits.
- `Papers.«arxiv-2309.03207».ibpIntTerm`, `Papers.«arxiv-2309.03207».iteratedIntSeriesTerm`,
  `Papers.«arxiv-2309.03207».rlIntegralSeriesTerm`, `Papers.«arxiv-2309.03207».rlDerivSeriesTerm`,
  `Papers.«arxiv-2309.03207».rlDerivSeriesTermC`, `Papers.«arxiv-2309.03207».fractDiffTrunc`:
  series terms and truncations for repeated integration, fractional integration, and fractional
  differentiation.
- `Papers.«arxiv-2309.03207».fallingFactorial`,
  `Papers.«arxiv-2309.03207».growthExponentSet`: falling factorial and Section 4 growth-exponent
  set.

## Source correspondence

* `main.tex` (`arXiv:2309.03207v1`):
  - `\eqref{1.1}`: `MeasureTheory.riemannLiouvilleIntegral` (from `PaperLib`).
  - `\eqref{1.2}`: `rlDerivPiecewise`.
  - `\eqref{1.3}`–`\eqref{1.4}`: `grunwaldLetnikovLeftApprox`, `HasGrunwaldLetnikovLeftDeriv`,
    `grunwaldLetnikovRightApprox`, `HasGrunwaldLetnikovRightDeriv`.
  - `\eqref{1.7}`, `\eqref{1.10}`, `\eqref{1.11}`, `\eqref{1.13}`: `ibpIntTerm`,
    `iteratedIntSeriesTerm`, `rlIntegralSeriesTerm`, `rlDerivSeriesTerm`, `rlDerivSeriesTermC`.
  - Section 4 (line 152): `growthExponentSet`.
  - `\eqref{1.14}`: `fallingFactorial`.
  - Section 6 (`FractDiff`, `\eqref{1.19}`): `fractDiffTrunc`.
-/

public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2309_03207

/-! ### Piecewise Real and Complex Riemann–Liouville Operators -/

/-- Piecewise Riemann–Liouville fractional derivative of order `α : ℝ` anchored at `a : ℝ`.
For positive non-integer `α`, uses `MeasureTheory.riemannLiouvilleDerivOrder ⌈α⌉₊ α a f x`;
for natural `m`, uses `iteratedDeriv m f x`; for `α = 0`, returns `f x`; for `α < 0`, uses
`MeasureTheory.riemannLiouvilleIntegral (-α) a f x`. -/
noncomputable def rlDerivPiecewise (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact
    if α < 0 then riemannLiouvilleIntegral (-α) a f x
    else if α = 0 then f x
    else if ∃ m : ℕ, α = (m : ℝ) then iteratedDeriv (Nat.ceil α) f x
    else riemannLiouvilleDerivOrder (Nat.ceil α) α a f x

/-- Definitional unfolding of `rlDerivPiecewise`. -/
lemma rlDerivPiecewise_def (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlDerivPiecewise α a f x =
      let := Classical.propDecidable
      if α < 0 then riemannLiouvilleIntegral (-α) a f x
      else if α = 0 then f x
      else if ∃ m : ℕ, α = (m : ℝ) then iteratedDeriv (Nat.ceil α) f x
      else riemannLiouvilleDerivOrder (Nat.ceil α) α a f x := by
  classical
  rw [rlDerivPiecewise]

/-- For `α < 0`, `rlDerivPiecewise` equals the Riemann–Liouville integral of order `-α`. -/
@[simp]
theorem rlDerivPiecewise_of_neg {α : ℝ} (hα : α < 0) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlDerivPiecewise α a f x = riemannLiouvilleIntegral (-α) a f x := by
  classical
  rw [rlDerivPiecewise_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- For `α = 0`, `rlDerivPiecewise` equals `f x`. -/
@[simp]
theorem rlDerivPiecewise_zero (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlDerivPiecewise 0 a f x = f x := by
  classical
  rw [rlDerivPiecewise_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For a natural number order `m : ℕ`, `rlDerivPiecewise (m : ℝ) a f x = iteratedDeriv m f x`. -/
@[simp]
theorem rlDerivPiecewise_natCast (m : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlDerivPiecewise (m : ℝ) a f x = iteratedDeriv m f x := by
  classical
  rw [rlDerivPiecewise_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr m.cast_nonneg)]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h, Nat.ceil_natCast]

/-- For `α > 0` not equal to any natural number, `rlDerivPiecewise` equals
`MeasureTheory.riemannLiouvilleDerivOrder (Nat.ceil α) α a f x`. -/
theorem rlDerivPiecewise_of_pos_not_nat {α : ℝ} (hα : 0 < α) (hnat : ∀ m : ℕ, α ≠ (m : ℝ))
    (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlDerivPiecewise α a f x = riemannLiouvilleDerivOrder (Nat.ceil α) α a f x := by
  classical
  rw [rlDerivPiecewise_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_exists.mpr hnat)]

/-- For `0 < α < 1`, `rlDerivPiecewise α a f x = MeasureTheory.riemannLiouvilleDeriv α a f x`. -/
theorem rlDerivPiecewise_of_zero_lt_lt_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlDerivPiecewise α a f x = riemannLiouvilleDeriv α a f x := by
  have hnat : ∀ m : ℕ, α ≠ (m : ℝ) := fun m hm ↦ by
    rcases m with _ | m
    · simp only [Nat.cast_zero] at hm; linarith
    · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have hceil : Nat.ceil α = 1 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using h0, by simpa using h1.le⟩
  rw [rlDerivPiecewise_of_pos_not_nat h0 hnat, hceil, riemannLiouvilleDerivOrder_one]

/-- Complex-order left-sided Riemann–Liouville fractional integral anchored at `a : ℝ`:
`(1 / Γ(α)) * ∫ t in (a, x), (x - t : ℂ)^(α - 1) * f t`. -/
noncomputable def rlIntegralC (α : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioo a x, ((x - t : ℂ) ^ (α - 1) / Complex.Gamma α) * f t

/-- Definitional unfolding of `rlIntegralC`. -/
lemma rlIntegralC_def (α : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rlIntegralC α a f x = ∫ t in Ioo a x, ((x - t : ℂ) ^ (α - 1) / Complex.Gamma α) * f t := by
  rw [rlIntegralC]

/-- When `x ≤ a`, `rlIntegralC α a f x = 0`. -/
@[simp]
theorem rlIntegralC_of_le (α : ℂ) {a x : ℝ} (hxa : x ≤ a) (f : ℝ → ℂ) :
    rlIntegralC α a f x = 0 := by
  rw [rlIntegralC_def, Ioo_eq_empty_of_le hxa, setIntegral_empty]

/-- Arbitrary-order complex left-sided Riemann–Liouville derivative:
`(d^n / dx^n) (rlIntegralC (n - α) a f) x`. -/
noncomputable def rlDerivOrderC (n : ℕ) (α : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  iteratedDeriv n (rlIntegralC ((n : ℂ) - α) a f) x

/-- Definitional unfolding of `rlDerivOrderC`. -/
lemma rlDerivOrderC_def (n : ℕ) (α : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rlDerivOrderC n α a f x = iteratedDeriv n (rlIntegralC ((n : ℂ) - α) a f) x := by
  rw [rlDerivOrderC]

/-! ### Grünwald–Letnikov Fractional Difference Quotients -/

/-- General term in the Grünwald–Letnikov left-sided fractional difference sum. -/
noncomputable def grunwaldLetnikovTerm (α : ℝ) (f : ℝ → ℝ) (x : ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (Real.Gamma (α + 1) * f (x + (k : ℝ) * s)) /
    (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (α - (k : ℝ) + 1))

/-- Definitional unfolding of `grunwaldLetnikovTerm`. -/
lemma grunwaldLetnikovTerm_def (α : ℝ) (f : ℝ → ℝ) (x s : ℝ) (k : ℕ) :
    grunwaldLetnikovTerm α f x s k =
      (-1 : ℝ) ^ k * (Real.Gamma (α + 1) * f (x + (k : ℝ) * s)) /
        (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (α - (k : ℝ) + 1)) := by
  rw [grunwaldLetnikovTerm]

/-- Left-sided Grünwald–Letnikov finite-difference approximant at step `h > 0`:
`h^(-α) * ∑_{k=0}^{⌊(x - a)/h⌋} (-1)^k Γ(α + 1) f(x - k h) / (Γ(k + 1) Γ(α - k + 1))`. -/
noncomputable def grunwaldLetnikovLeftApprox (α a : ℝ) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  h ^ (-α) * ∑ k ∈ Finset.range (Nat.floor ((x - a) / h) + 1),
    grunwaldLetnikovTerm α f x (-h) k

/-- Definitional unfolding of `grunwaldLetnikovLeftApprox`. -/
lemma grunwaldLetnikovLeftApprox_def (α a : ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    grunwaldLetnikovLeftApprox α a f x h =
      h ^ (-α) * ∑ k ∈ Finset.range (Nat.floor ((x - a) / h) + 1),
        grunwaldLetnikovTerm α f x (-h) k := by
  rw [grunwaldLetnikovLeftApprox]

/-- Left-sided Grünwald–Letnikov fractional derivative limit `L` of order `α` at `(a, x)`. -/
def HasGrunwaldLetnikovLeftDeriv (α a : ℝ) (f : ℝ → ℝ) (x L : ℝ) : Prop :=
  Tendsto (fun h ↦ grunwaldLetnikovLeftApprox α a f x h) (𝓝[>] 0) (𝓝 L)

/-- Unfolding equivalence for `HasGrunwaldLetnikovLeftDeriv`. -/
@[simp]
theorem hasGrunwaldLetnikovLeftDeriv_iff (α a : ℝ) (f : ℝ → ℝ) (x L : ℝ) :
    HasGrunwaldLetnikovLeftDeriv α a f x L ↔
      Tendsto (fun h ↦ grunwaldLetnikovLeftApprox α a f x h) (𝓝[>] 0) (𝓝 L) := by
  rw [HasGrunwaldLetnikovLeftDeriv]

/-- Right-sided Grünwald–Letnikov finite-difference approximant at step `h > 0`:
`h^(-α) * ∑_{k=0}^{⌊(b - x)/h⌋} (-1)^k Γ(α + 1) f(x + k h) / (Γ(k + 1) Γ(α - k + 1))`. -/
noncomputable def grunwaldLetnikovRightApprox (α b : ℝ) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  h ^ (-α) * ∑ k ∈ Finset.range (Nat.floor ((b - x) / h) + 1),
    grunwaldLetnikovTerm α f x h k

/-- Definitional unfolding of `grunwaldLetnikovRightApprox`. -/
lemma grunwaldLetnikovRightApprox_def (α b : ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    grunwaldLetnikovRightApprox α b f x h =
      h ^ (-α) * ∑ k ∈ Finset.range (Nat.floor ((b - x) / h) + 1),
        grunwaldLetnikovTerm α f x h k := by
  rw [grunwaldLetnikovRightApprox]

/-- Right-sided Grünwald–Letnikov fractional derivative limit `L` of order `α` at `(b, x)`. -/
def HasGrunwaldLetnikovRightDeriv (α b : ℝ) (f : ℝ → ℝ) (x L : ℝ) : Prop :=
  Tendsto (fun h ↦ grunwaldLetnikovRightApprox α b f x h) (𝓝[>] 0) (𝓝 L)

/-- Unfolding equivalence for `HasGrunwaldLetnikovRightDeriv`. -/
@[simp]
theorem hasGrunwaldLetnikovRightDeriv_iff (α b : ℝ) (f : ℝ → ℝ) (x L : ℝ) :
    HasGrunwaldLetnikovRightDeriv α b f x L ↔
      Tendsto (fun h ↦ grunwaldLetnikovRightApprox α b f x h) (𝓝[>] 0) (𝓝 L) := by
  rw [HasGrunwaldLetnikovRightDeriv]

/-! ### Series Terms, Falling Factorials, Truncation, and Growth Exponent Set -/

/-- `k`-th term of the repeated integration-by-parts series for `∫₀ˣ f(t) dt`:
`(-1)^k f^(k)(x) x^(k + 1) / (k + 1)!`. -/
noncomputable def ibpIntTerm (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * iteratedDeriv k f x * x ^ (k + 1) / ((k + 1).factorial : ℝ)

/-- Definitional unfolding of `ibpIntTerm`. -/
lemma ibpIntTerm_def (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    ibpIntTerm f x k =
      (-1 : ℝ) ^ k * iteratedDeriv k f x * x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [ibpIntTerm]

/-- `k`-th term of the `n`-fold repeated integral series (`1 ≤ n`):
`(1 / (n - 1)!) * ((-1)^k x^(k + n) / (k! (k + n))) * f^(k)(x)`. -/
noncomputable def iteratedIntSeriesTerm (n : ℕ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  (((n - 1).factorial : ℝ))⁻¹ *
    ((-1 : ℝ) ^ k * x ^ (k + n) / ((k.factorial : ℝ) * ((k + n : ℕ) : ℝ)) *
      iteratedDeriv k f x)

/-- Definitional unfolding of `iteratedIntSeriesTerm`. -/
lemma iteratedIntSeriesTerm_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    iteratedIntSeriesTerm n f x k =
      (((n - 1).factorial : ℝ))⁻¹ *
        ((-1 : ℝ) ^ k * x ^ (k + n) / ((k.factorial : ℝ) * ((k + n : ℕ) : ℝ)) *
          iteratedDeriv k f x) := by
  rw [iteratedIntSeriesTerm]

/-- At `n = 1`, `iteratedIntSeriesTerm 1 f x k` reduces to `ibpIntTerm f x k`. -/
@[simp]
theorem iteratedIntSeriesTerm_one (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    iteratedIntSeriesTerm 1 f x k = ibpIntTerm f x k := by
  rw [iteratedIntSeriesTerm_def, ibpIntTerm_def, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- `k`-th term of the series representation for the Riemann–Liouville fractional integral:
`(1 / Γ(α)) * ((-1)^k x^(k + α) / (k! (k + α))) * f^(k)(x)`. -/
noncomputable def rlIntegralSeriesTerm (α : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  (Real.Gamma α)⁻¹ *
    ((-1 : ℝ) ^ k * x ^ (k + α) / ((k.factorial : ℝ) * ((k : ℝ) + α)) *
      iteratedDeriv k f x)

/-- Definitional unfolding of `rlIntegralSeriesTerm`. -/
lemma rlIntegralSeriesTerm_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    rlIntegralSeriesTerm α f x k =
      (Real.Gamma α)⁻¹ *
        ((-1 : ℝ) ^ k * x ^ (k + α) / ((k.factorial : ℝ) * ((k : ℝ) + α)) *
          iteratedDeriv k f x) := by
  rw [rlIntegralSeriesTerm]

/-- Complex-order `k`-th term of the series representation for the Riemann–Liouville fractional
integral. -/
noncomputable def rlIntegralSeriesTermC (α : ℂ) (f : ℝ → ℂ) (x : ℝ) (k : ℕ) : ℂ :=
  (Complex.Gamma α)⁻¹ *
    ((-1 : ℂ) ^ k * (x : ℂ) ^ ((k : ℂ) + α) / ((k.factorial : ℂ) * ((k : ℂ) + α)) *
      iteratedDeriv k f x)

/-- Definitional unfolding of `rlIntegralSeriesTermC`. -/
lemma rlIntegralSeriesTermC_def (α : ℂ) (f : ℝ → ℂ) (x : ℝ) (k : ℕ) :
    rlIntegralSeriesTermC α f x k =
      (Complex.Gamma α)⁻¹ *
        ((-1 : ℂ) ^ k * (x : ℂ) ^ ((k : ℂ) + α) / ((k.factorial : ℂ) * ((k : ℂ) + α)) *
          iteratedDeriv k f x) := by
  rw [rlIntegralSeriesTermC]

/-- For `n ≥ 1`, `rlIntegralSeriesTerm (n : ℝ) f x k = iteratedIntSeriesTerm n f x k`. -/
theorem rlIntegralSeriesTerm_natCast {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    rlIntegralSeriesTerm (n : ℝ) f x k = iteratedIntSeriesTerm n f x k := by
  rw [rlIntegralSeriesTerm_def, iteratedIntSeriesTerm_def]
  have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    exact_mod_cast this
  rw [hn_eq, Real.Gamma_nat_eq_factorial, ← hn_eq]
  have hpow : x ^ ((k : ℝ) + (n : ℝ)) = x ^ (k + n) := by
    rw [← Nat.cast_add, Real.rpow_natCast]
  rw [hpow, ← Nat.cast_add]

/-- `k`-th term of the real fractional-derivative series `\eqref{1.13}`:
`Ring.choose α k * (x^(k - α) / Γ(k - α + 1)) * f^(k)(x)`. -/
noncomputable def rlDerivSeriesTerm (α : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  Ring.choose α k * (x ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) - α + 1)) * iteratedDeriv k f x

/-- Definitional unfolding of `rlDerivSeriesTerm`. -/
lemma rlDerivSeriesTerm_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    rlDerivSeriesTerm α f x k =
      Ring.choose α k * (x ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) - α + 1)) *
        iteratedDeriv k f x := by
  rw [rlDerivSeriesTerm]

/-- `k`-th term of the complex fractional-derivative series `\eqref{1.13}`:
`Ring.choose α k * ((x : ℂ)^(k - α) / Γ(k - α + 1)) * f^(k)(x)`. -/
noncomputable def rlDerivSeriesTermC (α : ℂ) (f : ℝ → ℂ) (x : ℝ) (k : ℕ) : ℂ :=
  Ring.choose α k * ((x : ℂ) ^ ((k : ℂ) - α) / Complex.Gamma ((k : ℂ) - α + 1)) *
    iteratedDeriv k f x

/-- Definitional unfolding of `rlDerivSeriesTermC`. -/
lemma rlDerivSeriesTermC_def (α : ℂ) (f : ℝ → ℂ) (x : ℝ) (k : ℕ) :
    rlDerivSeriesTermC α f x k =
      Ring.choose α k * ((x : ℂ) ^ ((k : ℂ) - α) / Complex.Gamma ((k : ℂ) - α + 1)) *
        iteratedDeriv k f x := by
  rw [rlDerivSeriesTermC]

/-- Finite `n`-term truncation of the fractional derivative series `\eqref{1.13}` (for `k = 0..n`):
`∑_{k=0}^n \binom{α}{k} (x^(k - α) / Γ(k - α + 1)) f^(k)(x)`. -/
noncomputable def fractDiffTrunc (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), rlDerivSeriesTerm α f x k

/-- Definitional unfolding of `fractDiffTrunc`. -/
lemma fractDiffTrunc_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fractDiffTrunc n α f x = ∑ k ∈ Finset.range (n + 1), rlDerivSeriesTerm α f x k := by
  rw [fractDiffTrunc]

/-- Falling factorial `(x)^{\underline{n}} = \prod_{k=0}^{n-1} (x - k) =
\prod_{k=1}^n (x - (k - 1))`. -/
def fallingFactorial {R : Type*} [CommRing R] (x : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (x - (k : R))

/-- Definitional unfolding of `fallingFactorial`. -/
lemma fallingFactorial_def {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    fallingFactorial x n = ∏ k ∈ Finset.range n, (x - (k : R)) := by
  rw [fallingFactorial]

@[simp]
theorem fallingFactorial_zero {R : Type*} [CommRing R] (x : R) :
    fallingFactorial x 0 = 1 := by
  simp [fallingFactorial_def]

@[simp]
theorem fallingFactorial_succ {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    fallingFactorial x (n + 1) = fallingFactorial x n * (x - (n : R)) := by
  simp [fallingFactorial_def, Finset.prod_range_succ]

/-- Indexing equivalence with `\eqref{1.14}`:
`fallingFactorial x n = ∏ k ∈ Finset.Icc 1 n, (x - ((k - 1 : ℕ) : R))`. -/
theorem fallingFactorial_eq_prod_Icc {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    fallingFactorial x n = ∏ k ∈ Finset.Icc 1 n, (x - ((k - 1 : ℕ) : R)) := by
  rw [fallingFactorial_def]
  refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    simp

/-- Relation between `fallingFactorial`, `descPochhammer`, and `Ring.choose`. -/
theorem fallingFactorial_eq_descPochhammer {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    fallingFactorial x n = (descPochhammer R n).eval x := by
  rw [fallingFactorial_def, descPochhammer_eval_eq_prod_range]

/-- Relation between `fallingFactorial` and `Ring.choose` over a characteristic-zero field. -/
theorem fallingFactorial_eq_factorial_mul_choose {K : Type*} [Field K] [CharZero K]
    (x : K) (n : ℕ) :
    fallingFactorial x n = (n.factorial : K) * Ring.choose x n := by
  rw [Ring.choose_eq_smul, smul_eq_mul,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fallingFactorial_succ, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

/-- Section 4 growth-exponent set `N_n` for `f` at `(α, z)`:
`{ω : ℝ | ∃ h : ℝ, Ring.choose α n * iteratedDeriv n f z / Real.Gamma (n + 1 - α) ≤ h * z ^ ω}`. -/
def growthExponentSet (α : ℝ) (f : ℝ → ℝ) (z : ℝ) (n : ℕ) : Set ℝ :=
  {ω : ℝ | ∃ h : ℝ,
    Ring.choose α n * iteratedDeriv n f z / Real.Gamma ((n : ℝ) + 1 - α) ≤ h * z ^ ω}

/-- Membership characterization of `growthExponentSet`. -/
@[simp]
theorem mem_growthExponentSet_iff {α : ℝ} {f : ℝ → ℝ} {z : ℝ} {n : ℕ} {ω : ℝ} :
    ω ∈ growthExponentSet α f z n ↔
      ∃ h : ℝ, Ring.choose α n * iteratedDeriv n f z / Real.Gamma ((n : ℝ) + 1 - α) ≤
        h * z ^ ω := by
  rw [growthExponentSet]
  rfl

end Papers.arxiv_2309_03207
