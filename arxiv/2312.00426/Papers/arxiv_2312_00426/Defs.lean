module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426,
   https://arxiv.org/abs/2312.00426v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Core Definitions and Lommel Differential Equation (`arXiv:2312.00426`)

Core objects, parameter admissibility, Taylor-series representations, growth-order bounds,
and the inhomogeneous Bessel differential equation for Federico Zullo's *Integral representations
and zeros of the Lommel function and the hypergeometric $_1F_2$ function* (`arXiv:2312.00426`).

## Main declarations

* `Papers.arxiv_2312_00426.LommelAdmissible`: non-odd-negative-integer parameter condition on
  `μ ± ν`.
* `Papers.arxiv_2312_00426.lommelSReduced`, `Papers.arxiv_2312_00426.lommelS`: the entire
  reduced Lommel series `z ^ (-μ - 1) * s_{μ,ν}(z)` and the Lommel function `s_{μ,ν}(z)`
  (`Lommel.tex:184`, `188`).
* `Papers.arxiv_2312_00426.hasSum_lommelSReduced`, `Papers.arxiv_2312_00426.lommelS_ode`:
  explicit Taylor series `(\ref{sser})` and inhomogeneous Bessel differential equation
  `(\ref{Lom})`.
* `Papers.arxiv_2312_00426.orderLE_hypergeometric1F2`,
  `Papers.arxiv_2312_00426.orderLE_lommelSReduced`: finite growth-order bounds `1 / 2` for
  `₁F₂` and `1` for `z ↦ z ^ (-μ - 1) * s_{μ,ν}(z)` (`Lommel.tex:190`, `533`).
* `Papers.arxiv_2312_00426.lommelKernel`, `Papers.arxiv_2312_00426.lommelAConst`,
  `Papers.arxiv_2312_00426.lommelVAlt`, `Papers.arxiv_2312_00426.lommelUAlt`: integral
  kernel `f_{μ,ν}(t)`, constant `a_{μ,ν}`, and shifted functions `V_{μ,ν}`, `U_{μ,ν}`.
* `Papers.arxiv_2312_00426.SteadyGrowth`, `Papers.arxiv_2312_00426.LaguerrePolyaPlus`:
  Pólya's steady-growth condition (`Lommel.tex:207`) and the Laguerre--Pólya class `LP⁺`
  (`Lommel.tex:521`).

## Source correspondence

* `Lommel.tex:179-190`: `lommelS`,
  `lommelSReduced`, `hasSum_lommelSReduced`, `lommelS_ode`, `orderLE_lommelSReduced`.
* `Lommel.tex:207` (steady growth), `Lommel.tex:268`, `300`, `329`, `415`, `485`, `521`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Polynomial Topology Bornology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Parameter Admissibility and Lommel Functions -/

/-- Admissibility condition for the Lommel function `s_{μ,ν}`: neither `μ + ν` nor `μ - ν`
is an odd negative integer (`Lommel.tex:182`, `268`). -/
def LommelAdmissible (μ ν : ℝ) : Prop :=
  (∀ n : ℕ, μ + ν ≠ -((2 * n + 1 : ℕ) : ℝ)) ∧
    (∀ n : ℕ, μ - ν ≠ -((2 * n + 1 : ℕ) : ℝ))

/-- Definitional characterization of `LommelAdmissible`. -/
@[simp]
theorem lommelAdmissible_iff (μ ν : ℝ) :
    LommelAdmissible μ ν ↔
      (∀ n : ℕ, μ + ν ≠ -((2 * n + 1 : ℕ) : ℝ)) ∧
        (∀ n : ℕ, μ - ν ≠ -((2 * n + 1 : ℕ) : ℝ)) :=
  Iff.rfl

/-- Symmetry of `LommelAdmissible` under `ν ↦ -ν`. -/
theorem LommelAdmissible.symm_nu {μ ν : ℝ} (h : LommelAdmissible μ ν) :
    LommelAdmissible μ (-ν) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa [sub_eq_add_neg] using h.2 n
  · simpa [sub_neg_eq_add] using h.1 n

/-- Admissibility shifts upwards by `2` in `μ`. -/
theorem LommelAdmissible.add_two {μ ν : ℝ} (h : LommelAdmissible μ ν) :
    LommelAdmissible (μ + 2) ν := by
  refine ⟨fun n hn ↦ h.1 (n + 1) ?_, fun n hn ↦ h.2 (n + 1) ?_⟩
  · push_cast at hn ⊢; linarith
  · push_cast at hn ⊢; linarith

/-- Automatic admissibility when `μ + ν > -1` and `μ - ν > -1`. -/
theorem lommelAdmissible_of_gt_neg_one {μ ν : ℝ} (h1 : -1 < μ + ν) (h2 : -1 < μ - ν) :
    LommelAdmissible μ ν := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
    · have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hn
      linarith

/-- Under `LommelAdmissible μ ν`, `(μ + 2 * n + 1) ^ 2 - ν ^ 2 ≠ 0` for every `n : ℕ`. -/
theorem LommelAdmissible.add_odd_sq_sub_sq_ne_zero {μ ν : ℝ} (h : LommelAdmissible μ ν)
    (n : ℕ) : (μ + (2 * n + 1 : ℕ)) ^ 2 - ν ^ 2 ≠ 0 := by
  have hfac :
      (μ + (2 * n + 1 : ℕ)) ^ 2 - ν ^ 2 =
        (μ + ν + (2 * n + 1 : ℕ)) * (μ - ν + (2 * n + 1 : ℕ)) := by
    ring
  rw [hfac]
  exact mul_ne_zero (fun heq ↦ h.1 n (by linarith)) (fun heq ↦ h.2 n (by linarith))

/-- Under `LommelAdmissible μ ν`, `(μ + 1) ^ 2 - ν ^ 2 ≠ 0`. -/
theorem LommelAdmissible.one_add_sq_sub_sq_ne_zero {μ ν : ℝ} (h : LommelAdmissible μ ν) :
    (μ + 1) ^ 2 - ν ^ 2 ≠ 0 := by
  simpa using h.add_odd_sq_sub_sq_ne_zero 0

/-- Under `LommelAdmissible μ ν`, the first lower parameter of `₁F₂` in `(\ref{iper12})` never hits
a nonpositive integer. -/
theorem LommelAdmissible.b1_add_nat_ne_zero {μ ν : ℝ} (h : LommelAdmissible μ ν) (n : ℕ) :
    (((μ : ℂ) - ν + 3) / 2) + n ≠ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [add_re, div_ofNat_re, sub_re, ofReal_re, re_ofNat, natCast_re, zero_re] at hre
  exact h.2 (n + 1) (by push_cast; linarith)

/-- Under `LommelAdmissible μ ν`, the second lower parameter of `₁F₂` in `(\ref{iper12})` never
hits a nonpositive integer. -/
theorem LommelAdmissible.b2_add_nat_ne_zero {μ ν : ℝ} (h : LommelAdmissible μ ν) (n : ℕ) :
    (((μ : ℂ) + ν + 3) / 2) + n ≠ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [add_re, div_ofNat_re, ofReal_re, re_ofNat, natCast_re, zero_re] at hre
  exact h.1 (n + 1) (by push_cast; linarith)

/-- Real `b1` non-nonpositive-integer property from `LommelAdmissible`. -/
theorem LommelAdmissible.b1_real_add_nat_ne_zero {μ ν : ℝ} (h : LommelAdmissible μ ν) (n : ℕ) :
    (μ - ν + 3) / 2 + n ≠ 0 := by
  intro heq
  exact h.2 (n + 1) (by push_cast; linarith)

/-- Real `b2` non-nonpositive-integer property from `LommelAdmissible`. -/
theorem LommelAdmissible.b2_real_add_nat_ne_zero {μ ν : ℝ} (h : LommelAdmissible μ ν) (n : ℕ) :
    (μ + ν + 3) / 2 + n ≠ 0 := by
  intro heq
  exact h.1 (n + 1) (by push_cast; linarith)

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ascPochhammer_eval_one_eq_factorial (R : Type*) [CommSemiring R] (n : ℕ) :
    (ascPochhammer R n).eval 1 = (n ! : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

private lemma ascPochhammer_eval_ne_zero {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval b ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (hb m)

/-- Schwarz reflection for `Complex.hypergeometric1F2` with real parameters. -/
theorem hypergeometric1F2_conj {a b₁ b₂ : ℝ} (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0)
    (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    Complex.hypergeometric1F2 a b₁ b₂ (starRingEnd ℂ z) =
      starRingEnd ℂ (Complex.hypergeometric1F2 a b₁ b₂ z) := by
  have hb₁c : ∀ n : ℕ, (b₁ : ℂ) + n ≠ 0 := fun n h ↦
    hb₁ n (by simpa using congrArg Complex.re h)
  have hb₂c : ∀ n : ℕ, (b₂ : ℂ) + n ≠ 0 := fun n h ↦
    hb₂ n (by simpa using congrArg Complex.re h)
  have hsum := (Complex.hasSum_hypergeometric1F2 (a : ℂ) hb₁c hb₂c z).map
    (starRingEnd ℂ) Complex.continuous_conj
  have hsum' := Complex.hasSum_hypergeometric1F2 (a : ℂ) hb₁c hb₂c (starRingEnd ℂ z)
  refine hsum'.unique (hsum.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, map_mul, map_div₀, map_pow, map_natCast]
  rw [← ofReal_ascPochhammer_eval a n, ← ofReal_ascPochhammer_eval b₁ n,
    ← ofReal_ascPochhammer_eval b₂ n, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal]

/-- Entire normalized Lommel function `z ^ (-μ - 1) * s_{μ,ν}(z)` (`Lommel.tex:188, 190`):
`((μ + 1)^2 - ν^2)⁻¹ * ₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; -z^2 / 4)`. -/
def lommelSReduced (μ ν : ℝ) (z : ℂ) : ℂ :=
  ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹) *
    Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
      (-(z ^ 2) / 4)

/-- Definitional unfolding of `lommelSReduced`. -/
theorem lommelSReduced_def (μ ν : ℝ) (z : ℂ) :
    lommelSReduced μ ν z =
      ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹) *
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(z ^ 2) / 4) := by
  rfl

/-- Origin value `lommelSReduced μ ν 0 = ((μ + 1) ^ 2 - ν ^ 2)⁻¹`. -/
@[simp]
theorem lommelSReduced_zero (μ ν : ℝ) :
    lommelSReduced μ ν 0 = ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹) := by
  simp [lommelSReduced_def]

/-- Evenness `lommelSReduced μ ν (-z) = lommelSReduced μ ν z`. -/
@[simp]
theorem lommelSReduced_neg (μ ν : ℝ) (z : ℂ) :
    lommelSReduced μ ν (-z) = lommelSReduced μ ν z := by
  simp [lommelSReduced_def]

/-- Symmetry in `ν`: `lommelSReduced μ (-ν) z = lommelSReduced μ ν z`. -/
@[simp]
theorem lommelSReduced_neg_nu (μ ν : ℝ) (z : ℂ) :
    lommelSReduced μ (-ν) z = lommelSReduced μ ν z := by
  rw [lommelSReduced_def, lommelSReduced_def, Complex.hypergeometric1F2_symm_lower]
  congr 2 <;> push_cast <;> ring

/-- Schwarz reflection `lommelSReduced μ ν (starRingEnd ℂ z) = starRingEnd ℂ (lommelSReduced μ ν z)`
for admissible real parameters `μ, ν`. -/
theorem lommelSReduced_conj {μ ν : ℝ} (h : LommelAdmissible μ ν) (z : ℂ) :
    lommelSReduced μ ν (starRingEnd ℂ z) = starRingEnd ℂ (lommelSReduced μ ν z) := by
  rw [lommelSReduced_def, lommelSReduced_def, map_mul]
  have hc :
      starRingEnd ℂ ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹) =
        ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹) := by
    have hr : ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹) =
        (((((μ + 1) ^ 2 - ν ^ 2 : ℝ)⁻¹ : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hr, Complex.conj_ofReal]
  have h1 := @hypergeometric1F2_conj 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2)
    h.b1_real_add_nat_ne_zero h.b2_real_add_nat_ne_zero (-(z ^ 2) / 4)
  have harg : starRingEnd ℂ (-(z ^ 2) / 4) = -(starRingEnd ℂ z ^ 2) / 4 := by
    simp [map_div₀, map_neg, map_pow, map_ofNat]
  have ha1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have hb1 : (((μ - ν + 3) / 2 : ℝ) : ℂ) = ((μ : ℂ) - ν + 3) / 2 := by push_cast; rfl
  have hb2 : (((μ + ν + 3) / 2 : ℝ) : ℂ) = ((μ : ℂ) + ν + 3) / 2 := by push_cast; rfl
  rw [ha1, hb1, hb2, harg] at h1
  rw [hc, ← h1]

/-- Lommel function of the first kind `s_{μ,ν}(z)` (`Lommel.tex:188`), defined via the principal
branch `z ^ (μ + 1)` and `Complex.hypergeometric1F2`. -/
def lommelS (μ ν : ℝ) (z : ℂ) : ℂ :=
  z ^ ((μ : ℂ) + 1) * lommelSReduced μ ν z

/-- Definitional unfolding of `lommelS`. -/
theorem lommelS_def (μ ν : ℝ) (z : ℂ) :
    lommelS μ ν z = z ^ ((μ : ℂ) + 1) * lommelSReduced μ ν z := by
  rfl

/-- Symmetry in `ν`: `lommelS μ (-ν) z = lommelS μ ν z`. -/
@[simp]
theorem lommelS_neg_nu (μ ν : ℝ) (z : ℂ) :
    lommelS μ (-ν) z = lommelS μ ν z := by
  simp [lommelS_def]

/-- Hypergeometric `(\ref{iper12})` formula for `lommelS`. -/
theorem lommelS_eq_hypergeometric1F2 (μ ν : ℝ) (z : ℂ) :
    lommelS μ ν z =
      z ^ ((μ : ℂ) + 1) / (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) *
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(z ^ 2) / 4) := by
  rw [lommelS_def, lommelSReduced_def]
  ring

/-- Factorization `lommelS μ ν z = z ^ (μ : ℂ) * (z * lommelSReduced μ ν z)` away from `0`. -/
theorem lommelS_eq_cpow_mul (μ ν : ℝ) {z : ℂ} (hz : z ≠ 0) :
    lommelS μ ν z = z ^ (μ : ℂ) * (z * lommelSReduced μ ν z) := by
  rw [lommelS_def, Complex.cpow_add _ _ hz, Complex.cpow_one]
  ring

/-- Zero-locus equivalence `lommelS μ ν z = 0 ↔ lommelSReduced μ ν z = 0` for `z ≠ 0`. -/
@[simp]
theorem lommelS_eq_zero_iff {μ ν : ℝ} {z : ℂ} (hz : z ≠ 0) :
    lommelS μ ν z = 0 ↔ lommelSReduced μ ν z = 0 := by
  rw [lommelS_def, mul_eq_zero]
  have hc : z ^ ((μ : ℂ) + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  exact or_iff_right hc

/-- The function `lommelSReduced μ ν` is entire on `ℂ` whenever `LommelAdmissible μ ν`. -/
theorem analyticOnNhd_lommelSReduced {μ ν : ℝ} (h : LommelAdmissible μ ν) :
    AnalyticOnNhd ℂ (lommelSReduced μ ν) Set.univ := by
  rw [funext (lommelSReduced_def μ ν)]
  have h1F2 :=
    Complex.analyticOnNhd_hypergeometric1F2 1 h.b1_add_nat_ne_zero h.b2_add_nat_ne_zero
  have hquad : AnalyticOnNhd ℂ (fun z : ℂ ↦ -(z ^ 2) / 4) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    exact (differentiable_pow 2).neg.div_const 4
  exact analyticOnNhd_const.mul (h1F2.comp hquad (Set.mapsTo_univ _ _))

/-- Differentiability of `lommelSReduced μ ν` on `ℂ`. -/
theorem differentiable_lommelSReduced {μ ν : ℝ} (h : LommelAdmissible μ ν) :
    Differentiable ℂ (lommelSReduced μ ν) :=
  analyticOnNhd_univ_iff_differentiable.mp (analyticOnNhd_lommelSReduced h)

/-- Analyticity of `lommelS μ ν` on `Complex.slitPlane = ℂ \ (-∞, 0]`. -/
theorem analyticOnNhd_lommelS {μ ν : ℝ} (h : LommelAdmissible μ ν) :
    AnalyticOnNhd ℂ (lommelS μ ν) Complex.slitPlane := by
  rw [funext (lommelS_def μ ν)]
  have hcpow : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ ((μ : ℂ) + 1)) Complex.slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Complex.isOpen_slitPlane
    exact ((hasDerivAt_id z).cpow_const hz).differentiableAt.differentiableWithinAt
  exact hcpow.mul ((analyticOnNhd_lommelSReduced h).mono (Set.subset_univ _))

/-- Real value of `lommelSReduced μ ν x` for real `x : ℝ`. -/
theorem lommelSReduced_ofReal (μ ν x : ℝ) :
    lommelSReduced μ ν x =
      ((((μ + 1) ^ 2 - ν ^ 2)⁻¹ *
        Real.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(x ^ 2) / 4) : ℝ) :
        ℂ) := by
  rw [lommelSReduced_def]
  have h1 := Real.complex_hypergeometric1F2_ofReal 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2)
    (-(x ^ 2) / 4)
  push_cast at h1 ⊢
  rw [h1]

/-- Real value of `lommelS μ ν x` on `(0, ∞)`. -/
theorem lommelS_ofReal_of_pos (μ ν : ℝ) {x : ℝ} (hx : 0 < x) :
    lommelS μ ν x =
      ((x ^ (μ + 1) / ((μ + 1) ^ 2 - ν ^ 2) *
        Real.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(x ^ 2) / 4) : ℝ) :
        ℂ) := by
  rw [lommelS_def, lommelSReduced_ofReal]
  have hcp : (x : ℂ) ^ (((μ + 1 : ℝ) : ℂ)) = ((x ^ (μ + 1) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hx.le (μ + 1)).symm
  push_cast at hcp
  rw [hcp]
  push_cast
  ring

/-- Taylor term of the reduced Lommel series `(\ref{sser})`. -/
def lommelSSeriesTerm (μ ν : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n /
    ∏ k ∈ Finset.range (n + 1), (((μ : ℂ) + (2 * k + 1 : ℕ)) ^ 2 - (ν : ℂ) ^ 2)

/-- Definitional unfolding of `lommelSSeriesTerm`. -/
theorem lommelSSeriesTerm_def (μ ν : ℝ) (n : ℕ) :
    lommelSSeriesTerm μ ν n =
      (-1 : ℂ) ^ n /
        ∏ k ∈ Finset.range (n + 1), (((μ : ℂ) + (2 * k + 1 : ℕ)) ^ 2 - (ν : ℂ) ^ 2) := by
  rfl

private lemma prod_add_odd_sq_sub_sq_eq (μ ν : ℝ) (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), (((μ : ℂ) + (2 * k + 1 : ℕ)) ^ 2 - (ν : ℂ) ^ 2) =
      (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) * (4 : ℂ) ^ n *
        ((ascPochhammer ℂ n).eval (((μ : ℂ) - ν + 3) / 2) *
          (ascPochhammer ℂ n).eval (((μ : ℂ) + ν + 3) / 2)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hlast :
        ((μ : ℂ) + ((2 * (m + 1) + 1 : ℕ) : ℂ)) ^ 2 - (ν : ℂ) ^ 2 =
          4 * ((((μ : ℂ) - ν + 3) / 2 + m) * (((μ : ℂ) + ν + 3) / 2 + m)) := by
      push_cast
      ring
    rw [hlast, pow_succ]
    ring

/-- Explicit Taylor series `(\ref{sser})` for `lommelSReduced μ ν` (`Lommel.tex:184`). -/
theorem hasSum_lommelSReduced {μ ν : ℝ} (h : LommelAdmissible μ ν) (z : ℂ) :
    HasSum (fun n : ℕ ↦ lommelSSeriesTerm μ ν n * z ^ (2 * n)) (lommelSReduced μ ν z) := by
  have h1F2 :=
    (Complex.hasSum_hypergeometric1F2 1 h.b1_add_nat_ne_zero h.b2_add_nat_ne_zero
      (-(z ^ 2) / 4)).mul_left ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹)
  rw [← lommelSReduced_def] at h1F2
  refine h1F2.congr_fun fun n ↦ ?_
  rw [lommelSSeriesTerm_def, prod_add_odd_sq_sub_sq_eq, ascPochhammer_eval_one_eq_factorial]
  have hne0 : (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast h.one_add_sq_sub_sq_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hb1 : (ascPochhammer ℂ n).eval (((μ : ℂ) - ν + 3) / 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero h.b1_add_nat_ne_zero n
  have hb2 : (ascPochhammer ℂ n).eval (((μ : ℂ) + ν + 3) / 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero h.b2_add_nat_ne_zero n
  have hpow : (-(z ^ 2) / 4) ^ n = (-1 : ℂ) ^ n * z ^ (2 * n) / (4 : ℂ) ^ n := by
    rw [div_pow, show -(z ^ 2) = (-1 : ℂ) * z ^ 2 by ring, mul_pow, ← pow_mul, mul_comm 2 n]
  rw [hpow]
  field_simp [hne0, hn_ne, hb1, hb2]

/-! ### 2. Inhomogeneous Bessel ODE `(\ref{Lom})` and Growth Order -/

private lemma ascPochhammer_eval_two_eq (n : ℕ) :
    (ascPochhammer ℂ n).eval 2 = ((n + 1)! : ℂ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (m + 1), Nat.cast_mul]
    push_cast
    ring

private lemma ascPochhammer_eval_three_eq (n : ℕ) :
    (ascPochhammer ℂ n).eval 3 = ((n + 2)! : ℂ) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (m + 2), Nat.cast_mul]
    push_cast
    ring

private lemma ascPochhammer_succ_left_eval (b : ℂ) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval b = b * (ascPochhammer ℂ n).eval (b + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma hasSum_hypergeometric1F2_one_ode {b₁ b₂ : ℂ} (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0)
    (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (w : ℂ) :
    let H := Complex.hypergeometric1F2 1 b₁ b₂
    w ^ 2 * deriv (deriv H) w + (b₁ + b₂ - 1) * w * deriv H w +
      (b₁ - 1) * (b₂ - 1) * H w = (b₁ - 1) * (b₂ - 1) + w * H w := by
  intro H
  let d : ℕ → ℂ := fun n ↦ ((ascPochhammer ℂ n).eval b₁ * (ascPochhammer ℂ n).eval b₂)⁻¹
  have hH_sum : ∀ ζ : ℂ, HasSum (fun n : ℕ ↦ d n * ζ ^ n) (H ζ) := by
    intro ζ
    refine (Complex.hasSum_hypergeometric1F2 1 hb₁ hb₂ ζ).congr_fun fun n ↦ ?_
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [ascPochhammer_eval_one_eq_factorial]
    dsimp [d]
    field_simp [hn]
  have hb₁1 : ∀ n : ℕ, b₁ + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb₁ (n + 1)
  have hb₂1 : ∀ n : ℕ, b₂ + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb₂ (n + 1)
  have hb₁2 : ∀ n : ℕ, b₁ + 2 + n ≠ 0 := fun n ↦ by
    convert hb₁ (n + 2) using 1; push_cast; ring
  have hb₂2 : ∀ n : ℕ, b₂ + 2 + n ≠ 0 := fun n ↦ by
    convert hb₂ (n + 2) using 1; push_cast; ring
  have hd1 : deriv H w = 1 / (b₁ * b₂) * Complex.hypergeometric1F2 2 (b₁ + 1) (b₂ + 1) w := by
    simpa [one_add_one_eq_two] using Complex.deriv_hypergeometric1F2 1 hb₁ hb₂ w
  have hH1_sum : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * d (n + 1) * w ^ n) (deriv H w) := by
    rw [hd1]
    have hraw := (Complex.hasSum_hypergeometric1F2 2 hb₁1 hb₂1 w).mul_left (1 / (b₁ * b₂))
    refine hraw.congr_fun fun n ↦ ?_
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [ascPochhammer_eval_two_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    dsimp [d]
    rw [ascPochhammer_succ_left_eval b₁ n, ascPochhammer_succ_left_eval b₂ n]
    field_simp [hn]
  have hd2 : deriv (deriv H) w =
      2 / (b₁ * (b₁ + 1) * (b₂ * (b₂ + 1))) *
        Complex.hypergeometric1F2 3 (b₁ + 2) (b₂ + 2) w := by
    have heq : deriv H =
        fun ζ ↦ 1 / (b₁ * b₂) * Complex.hypergeometric1F2 2 (b₁ + 1) (b₂ + 1) ζ := by
      funext ζ
      simpa [one_add_one_eq_two] using Complex.deriv_hypergeometric1F2 1 hb₁ hb₂ ζ
    rw [heq, deriv_const_mul _
      ((Complex.analyticOnNhd_hypergeometric1F2 2 hb₁1 hb₂1 w (Set.mem_univ _)).differentiableAt),
      Complex.deriv_hypergeometric1F2 2 hb₁1 hb₂1 w]
    have hb12' : b₁ + 1 + 1 = b₁ + 2 := by ring
    have hb22' : b₂ + 1 + 1 = b₂ + 2 := by ring
    rw [show (2 : ℂ) + 1 = 3 by norm_num, hb12', hb22']
    have hb1_ne : b₁ ≠ 0 := by simpa using hb₁ 0
    have hb2_ne : b₂ ≠ 0 := by simpa using hb₂ 0
    have hb11_ne : b₁ + 1 ≠ 0 := by simpa using hb₁ 1
    have hb21_ne : b₂ + 1 ≠ 0 := by simpa using hb₂ 1
    field_simp [hb1_ne, hb2_ne, hb11_ne, hb21_ne]
  have hH2_sum :
      HasSum (fun n : ℕ ↦ ((n : ℂ) + 2) * ((n : ℂ) + 1) * d (n + 2) * w ^ n)
        (deriv (deriv H) w) := by
    rw [hd2]
    have hraw := (Complex.hasSum_hypergeometric1F2 3 hb₁2 hb₂2 w).mul_left
      (2 / (b₁ * (b₁ + 1) * (b₂ * (b₂ + 1))))
    refine hraw.congr_fun fun n ↦ ?_
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hp1a : (ascPochhammer ℂ (n + 2)).eval b₁ =
        b₁ * (b₁ + 1) * (ascPochhammer ℂ n).eval (b₁ + 2) := by
      rw [ascPochhammer_succ_left_eval b₁ (n + 1), ascPochhammer_succ_left_eval (b₁ + 1) n,
        show b₁ + 1 + 1 = b₁ + 2 by ring, mul_assoc]
    have hp2a : (ascPochhammer ℂ (n + 2)).eval b₂ =
        b₂ * (b₂ + 1) * (ascPochhammer ℂ n).eval (b₂ + 2) := by
      rw [ascPochhammer_succ_left_eval b₂ (n + 1), ascPochhammer_succ_left_eval (b₂ + 1) n,
        show b₂ + 1 + 1 = b₂ + 2 by ring, mul_assoc]
    rw [ascPochhammer_eval_three_eq, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
      Nat.cast_mul, Nat.cast_mul]
    dsimp [d]
    rw [hp1a, hp2a]
    push_cast
    field_simp [hn]
    ring
  have hs0 := (hasSum_nat_add_iff' 1).mpr (hH_sum w)
  have hd0 : d 0 = 1 := by simp [d]
  simp only [Finset.range_one, Finset.sum_singleton, hd0, pow_zero, mul_one] at hs0
  have hs1 := hH1_sum.mul_left ((b₁ + b₂ - 1) * w)
  have hs2 :
      HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * (n : ℂ) * d (n + 1) * w ^ (n + 1))
        (w ^ 2 * deriv (deriv H) w) := by
    have hmul := hH2_sum.mul_left (w ^ 2)
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    refine hmul.congr_fun fun n ↦ ?_
    push_cast
    ring
  have hsR : HasSum (fun n : ℕ ↦ d n * w ^ (n + 1)) (w * H w) := by
    refine (hH_sum w).mul_left w |>.congr_fun fun n ↦ ?_
    rw [pow_succ]; ring
  have hs1' :
      HasSum (fun n : ℕ ↦ (b₁ + b₂ - 1) * ((n : ℂ) + 1) * d (n + 1) * w ^ (n + 1))
        ((b₁ + b₂ - 1) * w * deriv H w) := by
    refine hs1.congr_fun fun n ↦ ?_
    rw [pow_succ]
    ring
  have hcomb := ((hs2.add hs1').add (hs0.mul_left ((b₁ - 1) * (b₂ - 1)))).unique
    (hsR.congr_fun fun n ↦ ?_)
  · linear_combination hcomb
  · have hd_rec : d (n + 1) * ((b₁ + n) * (b₂ + n)) = d n := by
      have hp1 : (ascPochhammer ℂ (n + 1)).eval b₁ = (ascPochhammer ℂ n).eval b₁ * (b₁ + n) :=
        ascPochhammer_succ_eval n b₁
      have hp2 : (ascPochhammer ℂ (n + 1)).eval b₂ = (ascPochhammer ℂ n).eval b₂ * (b₂ + n) :=
        ascPochhammer_succ_eval n b₂
      dsimp [d]
      rw [hp1, hp2]
      have ha : (ascPochhammer ℂ n).eval b₁ ≠ 0 := ascPochhammer_eval_ne_zero hb₁ n
      have hb : (ascPochhammer ℂ n).eval b₂ ≠ 0 := ascPochhammer_eval_ne_zero hb₂ n
      have h1 : b₁ + n ≠ 0 := hb₁ n
      have h2 : b₂ + n ≠ 0 := hb₂ n
      field_simp [ha, hb, h1, h2]
    have halg :
        ((n : ℂ) + 1) * (n : ℂ) * d (n + 1) * w ^ (n + 1) +
            (b₁ + b₂ - 1) * ((n : ℂ) + 1) * d (n + 1) * w ^ (n + 1) +
            (b₁ - 1) * (b₂ - 1) * (d (n + 1) * w ^ (n + 1)) =
          d (n + 1) * ((b₁ + n) * (b₂ + n)) * w ^ (n + 1) := by
      ring
    change ((n : ℂ) + 1) * (n : ℂ) * d (n + 1) * w ^ (n + 1) +
        (b₁ + b₂ - 1) * ((n : ℂ) + 1) * d (n + 1) * w ^ (n + 1) +
        (b₁ - 1) * (b₂ - 1) * (d (n + 1) * w ^ (n + 1)) =
      d n * w ^ (n + 1)
    rw [halg, hd_rec]

/-- **Inhomogeneous Bessel ODE** `(\ref{Lom})` for `lommelS μ ν` on `Complex.slitPlane`
(`Lommel.tex:180`): `z^2 s''(z) + z s'(z) + (z^2 - ν^2) s(z) = z^(μ + 1)`. -/
theorem lommelS_ode {μ ν : ℝ} (h : LommelAdmissible μ ν) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv (lommelS μ ν)) z + z * deriv (lommelS μ ν) z +
        (z ^ 2 - (ν : ℂ) ^ 2) * lommelS μ ν z =
      z ^ ((μ : ℂ) + 1) := by
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  let b₁ : ℂ := ((μ : ℂ) - ν + 3) / 2
  let b₂ : ℂ := ((μ : ℂ) + ν + 3) / 2
  let H : ℂ → ℂ := Complex.hypergeometric1F2 1 b₁ b₂
  let C : ℂ := (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹
  let g : ℂ → ℂ := lommelSReduced μ ν
  let p : ℂ → ℂ := fun ζ ↦ ζ ^ ((μ : ℂ) + 1)
  have hH_an : AnalyticOnNhd ℂ H Set.univ :=
    Complex.analyticOnNhd_hypergeometric1F2 1 h.b1_add_nat_ne_zero h.b2_add_nat_ne_zero
  have hq : ∀ ζ : ℂ, g ζ = C * H (-(ζ ^ 2) / 4) := fun _ ↦ rfl
  have hg_an : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_lommelSReduced h
  have hp_an : AnalyticOnNhd ℂ p Complex.slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun ζ hζ ↦ ?_) Complex.isOpen_slitPlane
    exact ((hasDerivAt_id ζ).cpow_const hζ).differentiableAt.differentiableWithinAt
  have hp_d1 : ∀ ζ ∈ Complex.slitPlane,
      HasDerivAt p (((μ : ℂ) + 1) * ζ ^ (μ : ℂ)) ζ := by
    intro ζ hζ
    simpa [add_sub_cancel_right] using (hasDerivAt_id ζ).cpow_const (c := (μ : ℂ) + 1) hζ
  have hp_d1' : ∀ ζ ∈ Complex.slitPlane,
      HasDerivAt p (((μ : ℂ) + 1) * p ζ / ζ) ζ := by
    intro ζ hζ
    refine (hp_d1 ζ hζ).congr_deriv ?_
    have hζ_ne := Complex.slitPlane_ne_zero hζ
    dsimp [p]
    rw [Complex.cpow_add _ _ hζ_ne, Complex.cpow_one]
    field_simp [hζ_ne]
  have hp_d2 : HasDerivAt (deriv p) (((μ : ℂ) + 1) * (μ : ℂ) * p z / z ^ 2) z := by
    have hev : deriv p =ᶠ[𝓝 z] fun ζ ↦ ((μ : ℂ) + 1) * ζ ^ (μ : ℂ) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with ζ hζ
      exact (hp_d1 ζ hζ).deriv
    have hpow : HasDerivAt (fun ζ : ℂ ↦ ((μ : ℂ) + 1) * ζ ^ (μ : ℂ))
        (((μ : ℂ) + 1) * ((μ : ℂ) * z ^ ((μ : ℂ) - 1) * 1)) z :=
      ((hasDerivAt_id z).cpow_const (c := (μ : ℂ)) hz).const_mul _
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp [p]
    have hz1 : z ^ ((μ : ℂ) + 1) = z ^ ((μ : ℂ) - 1) * z ^ 2 := by
      rw [← Complex.cpow_natCast z 2, ← Complex.cpow_add _ _ hz_ne]
      congr 1; push_cast; ring
    rw [hz1]
    field_simp [hz_ne]
  have h1 : ∀ ζ ∈ Complex.slitPlane,
      HasDerivAt (lommelS μ ν) (deriv p ζ * g ζ + p ζ * deriv g ζ) ζ := by
    intro ζ hζ
    have hpd := (hp_an ζ hζ).differentiableAt.hasDerivAt
    have hgd := (hg_an ζ (Set.mem_univ _)).differentiableAt.hasDerivAt
    exact hpd.mul hgd
  have hev1 : deriv (lommelS μ ν) =ᶠ[𝓝 z] fun ζ ↦ deriv p ζ * g ζ + p ζ * deriv g ζ := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with ζ hζ
    exact (h1 ζ hζ).deriv
  have h2 : HasDerivAt (deriv (lommelS μ ν))
      (deriv (deriv p) z * g z + 2 * (deriv p z * deriv g z) + p z * deriv (deriv g) z) z := by
    have hp1d : HasDerivAt (deriv p) (deriv (deriv p) z) z := by
      rw [hp_d2.deriv]; exact hp_d2
    have hg1d : HasDerivAt (deriv g) (deriv (deriv g) z) z :=
      (hg_an.deriv z (Set.mem_univ _)).differentiableAt.hasDerivAt
    have hd := ((hp1d.mul (hg_an z (Set.mem_univ _)).differentiableAt.hasDerivAt).add
      ((hp_an z hz).differentiableAt.hasDerivAt.mul hg1d)).congr_of_eventuallyEq hev1
    refine hd.congr_deriv ?_
    ring
  have hg1 : ∀ ζ : ℂ, deriv g ζ = C * (-(ζ / 2)) * deriv H (-(ζ ^ 2) / 4) := by
    intro ζ
    have hc1 : HasDerivAt (fun t : ℂ ↦ -(t ^ 2) / 4) (-(ζ / 2)) ζ := by
      have hs : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * ζ) ζ := by simpa using hasDerivAt_pow 2 ζ
      exact ((hs.neg).div_const 4).congr_deriv (by ring)
    have hdH := (hH_an (-(ζ ^ 2) / 4) (Set.mem_univ _)).differentiableAt.hasDerivAt
    have hd := (hdH.comp ζ hc1).const_mul C
    exact hd.deriv.trans (by ring)
  have hg2 :
      deriv (deriv g) z =
        C * (z ^ 2 / 4) * deriv (deriv H) (-(z ^ 2) / 4) - (C / 2) * deriv H (-(z ^ 2) / 4) := by
    have hev : deriv g =ᶠ[𝓝 z] fun ζ ↦ C * (-(ζ / 2)) * deriv H (-(ζ ^ 2) / 4) :=
      Eventually.of_forall hg1
    have hL : HasDerivAt (fun ζ : ℂ ↦ C * (-(ζ / 2))) (-C / 2) z := by
      have h' := (((hasDerivAt_id z).div_const 2).neg.const_mul C)
      exact h'.congr_deriv (by ring)
    have hR : HasDerivAt (fun ζ : ℂ ↦ deriv H (-(ζ ^ 2) / 4))
        (deriv (deriv H) (-(z ^ 2) / 4) * (-(z / 2))) z := by
      have hc1 : HasDerivAt (fun t : ℂ ↦ -(t ^ 2) / 4) (-(z / 2)) z := by
        have hs : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
        exact ((hs.neg).div_const 4).congr_deriv (by ring)
      exact (hH_an.deriv (-(z ^ 2) / 4) (Set.mem_univ _)).differentiableAt.hasDerivAt.comp z hc1
    refine (((hL.mul hR).congr_of_eventuallyEq hev).deriv).trans ?_
    ring
  have hode_H := hasSum_hypergeometric1F2_one_ode h.b1_add_nat_ne_zero h.b2_add_nat_ne_zero
    (-(z ^ 2) / 4)
  dsimp only at hode_H
  have hC_ne : ((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast h.one_add_sq_sub_sq_ne_zero
  have hprod_b : (b₁ - 1) * (b₂ - 1) = (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) / 4 := by
    dsimp [b₁, b₂]; ring
  have hsum_b : b₁ + b₂ - 1 = (μ : ℂ) + 2 := by
    dsimp [b₁, b₂]; ring
  rw [hprod_b, hsum_b] at hode_H
  have hC_rel4 : 4 * C * ((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) / 4) = 1 := by
    dsimp [C]; field_simp [hC_ne]
  rw [(h1 z hz).deriv, h2.deriv, (hp_d1' z hz).deriv, hp_d2.deriv, hg2, hg1 z, lommelS_def, hq z]
  have halg :
      z ^ 2 *
          ((((μ : ℂ) + 1) * (μ : ℂ) * p z / z ^ 2) * (C * H (-(z ^ 2) / 4)) +
            2 * ((((μ : ℂ) + 1) * p z / z) * (C * -(z / 2) * deriv H (-(z ^ 2) / 4))) +
            p z * (C * (z ^ 2 / 4) * deriv (deriv H) (-(z ^ 2) / 4) -
              C / 2 * deriv H (-(z ^ 2) / 4))) +
        z * (((μ : ℂ) + 1) * p z / z * (C * H (-(z ^ 2) / 4)) +
          p z * (C * -(z / 2) * deriv H (-(z ^ 2) / 4))) +
        (z ^ 2 - (ν : ℂ) ^ 2) * (p z * (C * H (-(z ^ 2) / 4))) =
      p z * (4 * C *
        ((-(z ^ 2) / 4) ^ 2 * deriv (deriv H) (-(z ^ 2) / 4) +
          ((μ : ℂ) + 2) * (-(z ^ 2) / 4) * deriv H (-(z ^ 2) / 4) +
          (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) / 4 * H (-(z ^ 2) / 4) -
          (-(z ^ 2) / 4) * H (-(z ^ 2) / 4))) := by
    field_simp [hz_ne]
    ring
  change z ^ 2 *
        ((((μ : ℂ) + 1) * (μ : ℂ) * p z / z ^ 2) * (C * H (-(z ^ 2) / 4)) +
          2 * ((((μ : ℂ) + 1) * p z / z) * (C * -(z / 2) * deriv H (-(z ^ 2) / 4))) +
          p z * (C * (z ^ 2 / 4) * deriv (deriv H) (-(z ^ 2) / 4) -
            C / 2 * deriv H (-(z ^ 2) / 4))) +
      z * (((μ : ℂ) + 1) * p z / z * (C * H (-(z ^ 2) / 4)) +
        p z * (C * -(z / 2) * deriv H (-(z ^ 2) / 4))) +
      (z ^ 2 - (ν : ℂ) ^ 2) * (p z * (C * H (-(z ^ 2) / 4))) =
    z ^ ((μ : ℂ) + 1)
  rw [halg]
  have hode' :
      (-(z ^ 2) / 4) ^ 2 * deriv (deriv H) (-(z ^ 2) / 4) +
        ((μ : ℂ) + 2) * (-(z ^ 2) / 4) * deriv H (-(z ^ 2) / 4) +
        (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) / 4 * H (-(z ^ 2) / 4) -
        (-(z ^ 2) / 4) * H (-(z ^ 2) / 4) =
      (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) / 4 := by
    linear_combination hode_H
  rw [hode', hC_rel4, mul_one]

/-! ### 3. Growth Order `1 / 2` for `₁F₂` and `1` for `lommelSReduced` -/

/-- Any entire `Complex.hypergeometric1F2 1 b₁ b₂` (with non-nonpositive-integer lower
parameters `b₁, b₂`) has growth order at most `1 / 2` (`Lommel.tex:533`). -/
theorem orderLE_hypergeometric1F2 {b₁ b₂ : ℂ} (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0)
    (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) :
    TauCeti.OrderLE (Complex.hypergeometric1F2 1 b₁ b₂) (1 / 2) := by
  have hb_step : ∀ (b : ℂ) (k : ℕ), 2 * ‖b‖ + 1 ≤ k → ((k : ℝ) + 1) / 2 ≤ ‖b + k‖ := by
    intro b k hk
    have htri : (k : ℝ) - ‖b‖ ≤ ‖b + k‖ := by
      simpa [sub_neg_eq_add, add_comm] using norm_sub_norm_le (k : ℂ) (-b)
    linarith
  have hc_exists : ∀ b : ℂ, (∀ k : ℕ, b + k ≠ 0) →
      ∃ c > 0, ∀ m : ℕ, c * ((m ! : ℝ) / (2 : ℝ) ^ m) ≤ ‖(ascPochhammer ℂ m).eval b‖ := by
    intro b hb
    let K_b : ℕ := Nat.ceil (2 * ‖b‖ + 1)
    let g : ℕ → ℝ := fun m ↦ ∏ k ∈ Finset.range m, (‖b + k‖ / (((k : ℝ) + 1) / 2))
    let cmin : ℝ := (Finset.range (K_b + 1)).inf'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) g
    have hcmin_pos : 0 < cmin := by
      rw [Finset.lt_inf'_iff]
      intro m _
      exact Finset.prod_pos fun k _ ↦ div_pos (norm_pos_iff.mpr (hb k)) (by positivity)
    refine ⟨cmin, hcmin_pos, fun m ↦ ?_⟩
    have hgm : cmin ≤ g m := by
      have hg_mono : ∀ k ≥ K_b, g k ≤ g (k + 1) := by
        intro k hk
        have hr1 : 1 ≤ ‖b + k‖ / (((k : ℝ) + 1) / 2) := by
          rw [one_le_div (by positivity)]
          exact hb_step b k (Nat.le_of_ceil_le hk)
        dsimp [g]
        rw [Finset.prod_range_succ]
        exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity) hr1
      have hge : ∀ m ≥ K_b, g K_b ≤ g m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => rfl
        | succ m' hm' ih => exact ih.trans (hg_mono m' hm')
      rcases le_or_gt m K_b with hm | hm
      · exact Finset.inf'_le g (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      · exact (Finset.inf'_le g (Finset.mem_range.mpr (Nat.lt_succ_self K_b))).trans (hge m hm.le)
    have hprod_eq : ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval b‖ = g n * ((n ! : ℝ) / (2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp [g]
      | succ k ih =>
        rw [ascPochhammer_succ_eval, norm_mul, ih]
        have hg : g (k + 1) = g k * (‖b + k‖ / (((k : ℝ) + 1) / 2)) :=
          Finset.prod_range_succ _ k
        rw [hg, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        have hk2 : ((k : ℝ) + 1) / 2 ≠ 0 := by positivity
        field_simp [hk2]
    rw [hprod_eq m]
    exact mul_le_mul_of_nonneg_right hgm (by positivity)
  obtain ⟨c₁, hc₁, hP₁⟩ := hc_exists b₁ hb₁
  obtain ⟨c₂, hc₂, hP₂⟩ := hc_exists b₂ hb₂
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hpoint : ∀ z : ℂ, ‖Complex.hypergeometric1F2 1 b₁ b₂ z‖ ≤
      (c₁ * c₂)⁻¹ * Real.exp (4 * Real.sqrt ‖z‖) := by
    intro z
    have hsum := Complex.hasSum_hypergeometric1F2 1 hb₁ hb₂ z
    have hnorm :
        ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval 1 /
            ((ascPochhammer ℂ n).eval b₁ * (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n‖ ≤
          (c₁ * c₂)⁻¹ * (((2 * Real.sqrt ‖z‖) ^ n / (n ! : ℝ)) ^ 2) := by
      intro n
      have h1 : (ascPochhammer ℂ n).eval 1 = (n ! : ℂ) := ascPochhammer_eval_one_eq_factorial ℂ n
      have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [h1, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hden : c₁ * c₂ * ((n ! : ℝ) / (2 : ℝ) ^ n) ^ 2 * (n ! : ℝ) ≤
          ‖(ascPochhammer ℂ n).eval b₁‖ * ‖(ascPochhammer ℂ n).eval b₂‖ * (n ! : ℝ) := by
        have h12 := mul_le_mul (hP₁ n) (hP₂ n) (by positivity) (by positivity)
        nlinarith [show 0 ≤ (n ! : ℝ) from by positivity]
      have hden_pos : 0 < c₁ * c₂ * ((n ! : ℝ) / (2 : ℝ) ^ n) ^ 2 * (n ! : ℝ) := by positivity
      calc (n ! : ℝ) / (‖(ascPochhammer ℂ n).eval b₁‖ * ‖(ascPochhammer ℂ n).eval b₂‖ * (n ! : ℝ)) *
              ‖z‖ ^ n
          ≤ (n ! : ℝ) / (c₁ * c₂ * ((n ! : ℝ) / (2 : ℝ) ^ n) ^ 2 * (n ! : ℝ)) * ‖z‖ ^ n := by
            gcongr
        _ = (c₁ * c₂)⁻¹ * (((2 * Real.sqrt ‖z‖) ^ n / (n ! : ℝ)) ^ 2) := by
            have hpow_rt : (Real.sqrt ‖z‖ ^ n) ^ 2 = ‖z‖ ^ n := by
              rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (norm_nonneg z)]
            have hpow_2 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
              rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
            rw [div_pow, mul_pow, div_pow, mul_pow, hpow_rt, hpow_2]
            field_simp [hc₁.ne', hc₂.ne', hn_ne]
    set x : ℝ := 2 * Real.sqrt ‖z‖
    have hx_nn : 0 ≤ x := by positivity
    have hsq_le :
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (x ^ n / (n ! : ℝ)) ^ 2 ≤ Real.exp (2 * x) := by
      intro N
      have h1 : ∑ n ∈ Finset.range N, (x ^ n / (n ! : ℝ)) ^ 2 ≤
          (∑ n ∈ Finset.range N, x ^ n / (n ! : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_pos : 0 ≤ x ^ n / (n ! : ℝ) := by positivity
        simpa only [sq] using Finset.single_le_sum
          (f := fun m ↦ (x ^ n / (n ! : ℝ)) * (x ^ m / (m ! : ℝ)))
          (fun m _ ↦ mul_nonneg hn_pos (by positivity)) hn
      have h2 : ∑ n ∈ Finset.range N, x ^ n / (n ! : ℝ) ≤ Real.exp x :=
        Real.sum_le_exp_of_nonneg hx_nn N
      refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_)
      rw [← Real.exp_nat_mul]; ring_nf
    have hsum_sq : Summable (fun n : ℕ ↦ (c₁ * c₂)⁻¹ * (x ^ n / (n ! : ℝ)) ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsq_le N) (by positivity)
    have hnorm_sum :
        ‖Complex.hypergeometric1F2 1 b₁ b₂ z‖ ≤
          ∑' n : ℕ, (c₁ * c₂)⁻¹ * (x ^ n / (n ! : ℝ)) ^ 2 := by
      rw [← hsum.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsum.summable.norm).trans
        (hsum.summable.norm.tsum_le_tsum hnorm hsum_sq)
    refine hnorm_sum.trans ?_
    rw [tsum_mul_left]
    have hsum_sq0 : Summable (fun n : ℕ ↦ (x ^ n / (n ! : ℝ)) ^ 2) :=
      (hsum_sq.mul_left (c₁ * c₂)).congr fun n ↦ by field_simp [hc₁.ne', hc₂.ne']
    refine mul_le_mul_of_nonneg_left
      (Summable.tsum_le_of_sum_range_le hsum_sq0 ?_) (by positivity)
    intro N
    exact (hsq_le N).trans_eq (by dsimp [x]; ring_nf)
  refine Asymptotics.IsBigO.of_bound (c₁ * c₂)⁻¹ ?_
  have hlim : Tendsto (fun r : ℝ ↦ 4 * r ^ (1 / 2 : ℝ) - r ^ A') atTop atBot := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ A' * (1 - 4 * r ^ (1 / 2 - A'))) atTop atTop := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ A') atTop atTop :=
        tendsto_rpow_atTop (by linarith)
      have hneg : -(A' - 1 / 2) = 2⁻¹ - A' := by ring
      have h2' : Tendsto (fun r : ℝ ↦ 1 - 4 * r ^ (2⁻¹ - A')) atTop (𝓝 (1 - 4 * (0 : ℝ))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (hneg ▸ tendsto_rpow_neg_atTop (by linarith)))
      have h2 : Tendsto (fun r : ℝ ↦ 1 - 4 * r ^ (2⁻¹ - A')) atTop (𝓝 1) := by
        simpa only [mul_zero, sub_zero] using h2'
      simpa using h1.atTop_mul_pos zero_lt_one h2
    have hev : ∀ᶠ r : ℝ in atTop, -(r ^ A' * (1 - 4 * r ^ (1 / 2 - A'))) =
        4 * r ^ (1 / 2 : ℝ) - r ^ A' := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (r ^ A') 4, mul_assoc, ← Real.rpow_add hr]
      ring_nf
    exact (tendsto_neg_atTop_atBot.comp hpow).congr' hev
  obtain ⟨R, hR⟩ := eventually_atTop.mp (Filter.tendsto_atBot.mp hlim 0)
  have hev_cob : ∀ᶠ s : ℂ in cobounded ℂ, max R 1 ≤ ‖s‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop (max R 1)
  filter_upwards [hev_cob] with s hs
  have hsR : R ≤ ‖s‖ := (le_max_left R 1).trans hs
  have hle : 4 * Real.sqrt ‖s‖ ≤ ‖s‖ ^ A' := by
    rw [Real.sqrt_eq_rpow]
    linarith [hR ‖s‖ hsR]
  have hp := (hpoint s).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity))
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hp

/-- The entire normalized Lommel function `lommelSReduced μ ν` has growth order at most `1`
(`Lommel.tex:190`). -/
theorem orderLE_lommelSReduced {μ ν : ℝ} (h : LommelAdmissible μ ν) :
    TauCeti.OrderLE (lommelSReduced μ ν) 1 := by
  have h1F2 := orderLE_hypergeometric1F2 h.b1_add_nat_ne_zero h.b2_add_nat_ne_zero
  rw [TauCeti.orderLE_def] at h1F2 ⊢
  intro A' hA'
  have hhalf : 1 / 2 < A' / 2 := by linarith
  obtain ⟨C, hC⟩ := (h1F2 (A' / 2) hhalf).bound
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hC
  refine Asymptotics.IsBigO.of_bound (‖((((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹)‖ * max C 0) ?_
  have hev_cob : ∀ᶠ z : ℂ in cobounded ℂ, max (2 * Real.sqrt (max R 0)) 1 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop (max (2 * Real.sqrt (max R 0)) 1)
  filter_upwards [hev_cob] with z hz
  have hzR : R ≤ ‖-(z ^ 2) / 4‖ := by
    rw [norm_div, norm_neg, norm_pow, norm_ofNat]
    have hzr : 2 * Real.sqrt (max R 0) ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hsq : 4 * max R 0 ≤ ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hzr 2
      rw [mul_pow, Real.sq_sqrt (le_max_right R 0)] at this
      nlinarith
    linarith [le_max_left R 0]
  have hb := hR hzR
  have hnorm_w : ‖-(z ^ 2) / 4‖ ^ (A' / 2) ≤ ‖z‖ ^ A' := by
    rw [norm_div, norm_neg, norm_pow, norm_ofNat]
    have hdiv : ‖z‖ ^ 2 / 4 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hA2 : 0 ≤ A' / 2 := by linarith
    have hpow := Real.rpow_le_rpow (by positivity) hdiv hA2
    refine hpow.trans_eq ?_
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    ring_nf
  have hexp_pos : 0 < Real.exp (‖-(z ^ 2) / 4‖ ^ (A' / 2)) := Real.exp_pos _
  have hb' : ‖Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
      (-(z ^ 2) / 4)‖ ≤ max C 0 * Real.exp (‖z‖ ^ A') := by
    refine hb.trans ?_
    rw [Real.norm_of_nonneg hexp_pos.le]
    exact mul_le_mul (le_max_left C 0) (Real.exp_le_exp.mpr hnorm_w) hexp_pos.le (le_max_right C 0)
  rw [lommelSReduced_def, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)

/-! ### 4. Integral Kernel `lommelKernel`, Constant `lommelAConst`, and Auxiliary Functions -/

/-- Constant `a_{μ,ν}` (`Lommel.tex:329`):
`2 * Γ((μ + 1 + ν) / 2) * Γ((μ + 1 - ν) / 2) / (Γ((μ + ν) / 2) * Γ((μ - ν) / 2))`. -/
def lommelAConst (μ ν : ℝ) : ℝ :=
  2 * (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) /
    (Real.Gamma ((μ + ν) / 2) * Real.Gamma ((μ - ν) / 2))

/-- Definitional unfolding of `lommelAConst`. -/
theorem lommelAConst_def (μ ν : ℝ) :
    lommelAConst μ ν =
      2 * (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) /
        (Real.Gamma ((μ + ν) / 2) * Real.Gamma ((μ - ν) / 2)) := by
  rfl

/-- Symmetry in `ν`: `lommelAConst μ (-ν) = lommelAConst μ ν`. -/
@[simp]
theorem lommelAConst_neg_nu (μ ν : ℝ) : lommelAConst μ (-ν) = lommelAConst μ ν := by
  rw [lommelAConst_def, lommelAConst_def]
  ring_nf

/-- Recurrence `a_{μ,ν} * a_{μ+1,ν} = μ ^ 2 - ν ^ 2` (`Lommel.tex:439`) when `μ ± ν ∉ -2ℕ`. -/
theorem lommelAConst_mul_add_one {μ ν : ℝ}
    (h1 : ∀ n : ℕ, μ + ν ≠ -((2 * n : ℕ) : ℝ))
    (h2 : ∀ n : ℕ, μ - ν ≠ -((2 * n : ℕ) : ℝ))
    (h3 : ∀ n : ℕ, μ + 1 + ν ≠ -((2 * n : ℕ) : ℝ))
    (h4 : ∀ n : ℕ, μ + 1 - ν ≠ -((2 * n : ℕ) : ℝ)) :
    lommelAConst μ ν * lommelAConst (μ + 1) ν = μ ^ 2 - ν ^ 2 := by
  rw [lommelAConst_def, lommelAConst_def]
  have hx1 : ∀ n : ℕ, (μ + ν) / 2 ≠ -(n : ℝ) := fun n hn ↦ h1 n (by push_cast; linarith)
  have hx2 : ∀ n : ℕ, (μ - ν) / 2 ≠ -(n : ℝ) := fun n hn ↦ h2 n (by push_cast; linarith)
  have hx3 : ∀ n : ℕ, (μ + 1 + ν) / 2 ≠ -(n : ℝ) := fun n hn ↦ h3 n (by push_cast; linarith)
  have hx4 : ∀ n : ℕ, (μ + 1 - ν) / 2 ≠ -(n : ℝ) := fun n hn ↦ h4 n (by push_cast; linarith)
  have hg1 := Real.Gamma_ne_zero hx1
  have hg2 := Real.Gamma_ne_zero hx2
  have hg3 := Real.Gamma_ne_zero hx3
  have hg4 := Real.Gamma_ne_zero hx4
  have hrec1 : Real.Gamma ((μ + 2 + ν) / 2) = (μ + ν) / 2 * Real.Gamma ((μ + ν) / 2) := by
    have heq : (μ + 2 + ν) / 2 = (μ + ν) / 2 + 1 := by ring
    rw [heq, Real.Gamma_add_one (by simpa using hx1 0)]
  have hrec2 : Real.Gamma ((μ + 2 - ν) / 2) = (μ - ν) / 2 * Real.Gamma ((μ - ν) / 2) := by
    have heq : (μ + 2 - ν) / 2 = (μ - ν) / 2 + 1 := by ring
    rw [heq, Real.Gamma_add_one (by simpa using hx2 0)]
  rw [show μ + 1 + 1 + ν = μ + 2 + ν by ring, show μ + 1 + 1 - ν = μ + 2 - ν by ring,
    hrec1, hrec2]
  field_simp [hg1, hg2, hg3, hg4]
  ring

/-- Integral representation kernel `f_{μ,ν}(t)` (`Lommel.tex:300`):
`(1 - t) ^ (μ - 1 / 2) * ₂F₁(1 / 2 + ν, 1 / 2 - ν; μ + 1 / 2; (1 - t) / 2) /`
`₂F₁(1 / 2 + ν, 1 / 2 - ν; μ + 1 / 2; 1 / 2)`. -/
def lommelKernel (μ ν t : ℝ) : ℝ :=
  (1 - t) ^ (μ - 1 / 2) *
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) /
    ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2)

/-- Definitional unfolding of `lommelKernel`. -/
theorem lommelKernel_def (μ ν t : ℝ) :
    lommelKernel μ ν t =
      (1 - t) ^ (μ - 1 / 2) *
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) /
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2) := by
  rfl

/-- Symmetry in `ν`: `lommelKernel μ (-ν) t = lommelKernel μ ν t`. -/
@[simp]
theorem lommelKernel_neg_nu (μ ν t : ℝ) : lommelKernel μ (-ν) t = lommelKernel μ ν t := by
  rw [lommelKernel_def, lommelKernel_def]
  have hs1 : (1 / 2 + (-ν) : ℝ) = 1 / 2 - ν := by ring
  have hs2 : (1 / 2 - (-ν) : ℝ) = 1 / 2 + ν := by ring
  rw [hs1, hs2,
    ordinaryHypergeometric_symm (1 / 2 - ν) (1 / 2 + ν) (μ + 1 / 2) ((1 - t) / 2),
    ordinaryHypergeometric_symm (1 / 2 - ν) (1 / 2 + ν) (μ + 1 / 2) ((1 : ℝ) / 2)]

/-- Boundary normalization `f_{μ,ν}(0) = 1` (`Lommel.tex:278`) when the denominator is nonzero. -/
theorem lommelKernel_zero {μ ν : ℝ}
    (hden : ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0) :
    lommelKernel μ ν 0 = 1 := by
  rw [lommelKernel_def, sub_zero, Real.one_rpow, one_mul, div_self hden]

/-- Shifted sine-type Lommel combination `V_{μ,ν}(z) = c * z ^ (μ - 1) * (1 - cos z) - s_{μ,ν}(z)`
(`Lommel.tex:415`, `419`). -/
def lommelVAlt (c μ ν : ℝ) (z : ℂ) : ℂ :=
  (c : ℂ) * z ^ ((μ : ℂ) - 1) * (1 - Complex.cos z) - lommelS μ ν z

/-- Definitional unfolding of `lommelVAlt`. -/
theorem lommelVAlt_def (c μ ν : ℝ) (z : ℂ) :
    lommelVAlt c μ ν z = (c : ℂ) * z ^ ((μ : ℂ) - 1) * (1 - Complex.cos z) - lommelS μ ν z := by
  rfl

/-- Shifted cosine-type Lommel combination
`U_{μ,ν}(z) = z ^ μ * (c + 1 / a_{μ+1,ν}) * sin z - s_{μ,ν}(z)` (`Lommel.tex:485`). -/
def lommelUAlt (c μ ν : ℝ) (z : ℂ) : ℂ :=
  z ^ (μ : ℂ) * ((c : ℂ) + ((lommelAConst (μ + 1) ν : ℝ)⁻¹ : ℂ)) * Complex.sin z -
    lommelS μ ν z

/-- Definitional unfolding of `lommelUAlt`. -/
theorem lommelUAlt_def (c μ ν : ℝ) (z : ℂ) :
    lommelUAlt c μ ν z =
      z ^ (μ : ℂ) * ((c : ℂ) + ((lommelAConst (μ + 1) ν : ℝ)⁻¹ : ℂ)) * Complex.sin z -
        lommelS μ ν z := by
  rfl

/-! ### 5. Steady Growth and the Laguerre--Pólya Class `LP⁺` -/

/-- Pólya's steady-growth condition (`Lommel.tex:207`): `f` is not piecewise constant with a
finite number of rational points of discontinuity on `(0, 1)`. -/
def SteadyGrowth (f : ℝ → ℝ) : Prop :=
  ¬ ∃ S : Finset ℚ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    (∀ q ∈ S, ¬ (a < (q : ℝ) ∧ (q : ℝ) < b)) → ∃ c : ℝ, ∀ t ∈ Set.Ioo a b, f t = c

/-- Definitional unfolding of `SteadyGrowth`. -/
theorem steadyGrowth_def (f : ℝ → ℝ) :
    SteadyGrowth f ↔
      ¬ ∃ S : Finset ℚ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        (∀ q ∈ S, ¬ (a < (q : ℝ) ∧ (q : ℝ) < b)) → ∃ c : ℝ, ∀ t ∈ Set.Ioo a b, f t = c := by
  rfl

private lemma exists_subinterval_disjoint_finset (S : Finset ℚ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ q ∈ S, ¬ (a < (q : ℝ) ∧ (q : ℝ) < b) := by
  classical
  let R : Finset ℝ := (S.image (fun q : ℚ ↦ (q : ℝ))).filter (fun x ↦ 0 < x ∧ x < 1)
  have h1_pos : (0 : ℝ) < 1 := zero_lt_one
  by_cases hR : R.Nonempty
  · let a : ℝ := R.max' hR
    have ha_mem := R.max'_mem hR
    have ha_lt : a < 1 := (Finset.mem_filter.mp ha_mem).2.2
    have ha_pos : 0 < a := (Finset.mem_filter.mp ha_mem).2.1
    refine ⟨a, 1, ha_pos.le, ha_lt, le_rfl, fun q hq hlt ↦ ?_⟩
    have hq_mem : (q : ℝ) ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hq, ha_pos.trans hlt.1, hlt.2⟩
    have hle := R.le_max' (q : ℝ) hq_mem
    linarith [hlt.1]
  · refine ⟨0, 1, le_rfl, h1_pos, le_rfl, fun q hq hlt ↦ hR ?_⟩
    exact ⟨(q : ℝ), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq, hlt.1, hlt.2⟩⟩

/-- Any function strictly monotone on `(0, 1)` grows steadily in Pólya's sense. -/
theorem steadyGrowth_of_strictMonoOn {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioo 0 1)) :
    SteadyGrowth f := by
  rintro ⟨S, hS⟩
  obtain ⟨a, b, ha0, hab, hb1, hdisj⟩ := exists_subinterval_disjoint_finset S
  obtain ⟨c, hc⟩ := hS a b ha0 hab hb1 hdisj
  let x₁ := (2 * a + b) / 3
  let x₂ := (a + 2 * b) / 3
  have hx₁ : x₁ ∈ Set.Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Set.Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hx₁₀ : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂₀ : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have hlt := hf hx₁₀ hx₂₀ (by dsimp [x₁, x₂]; linarith)
  linarith [hc x₁ hx₁, hc x₂ hx₂]

/-- Any function strictly antitone on `(0, 1)` grows steadily in Pólya's sense. -/
theorem steadyGrowth_of_strictAntiOn {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ioo 0 1)) :
    SteadyGrowth f := by
  rintro ⟨S, hS⟩
  obtain ⟨a, b, ha0, hab, hb1, hdisj⟩ := exists_subinterval_disjoint_finset S
  obtain ⟨c, hc⟩ := hS a b ha0 hab hb1 hdisj
  let x₁ := (2 * a + b) / 3
  let x₂ := (a + 2 * b) / 3
  have hx₁ : x₁ ∈ Set.Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Set.Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hx₁₀ : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂₀ : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have hlt := hf hx₁₀ hx₂₀ (by dsimp [x₁, x₂]; linarith)
  linarith [hc x₁ hx₁, hc x₂ hx₂]

/-- The Laguerre--Pólya class `LP⁺` (`Lommel.tex:521`): entire limits, uniformly on compact
subsets of `ℂ`, of sequences of nonzero real-coefficient polynomials having only real nonpositive
roots. -/
def LaguerrePolyaPlus (f : ℂ → ℂ) : Prop :=
  ∃ P : ℕ → ℝ[X], (∀ n, P n ≠ 0) ∧
    (∀ n (z : ℂ), Polynomial.aeval z (P n) = 0 → z.im = 0 ∧ z.re ≤ 0) ∧
    TendstoLocallyUniformly (fun n (z : ℂ) ↦ Polynomial.aeval z (P n)) f atTop

/-- Definitional characterization of `LaguerrePolyaPlus` via uniform convergence on compact
subsets of `ℂ`. -/
theorem laguerrePolyaPlus_iff_compact (f : ℂ → ℂ) :
    LaguerrePolyaPlus f ↔
      ∃ P : ℕ → ℝ[X], (∀ n, P n ≠ 0) ∧
        (∀ n (z : ℂ), Polynomial.aeval z (P n) = 0 → z.im = 0 ∧ z.re ≤ 0) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun n (z : ℂ) ↦ Polynomial.aeval z (P n)) f atTop K := by
  simp only [LaguerrePolyaPlus, tendstoLocallyUniformly_iff_forall_isCompact]

end Papers.arxiv_2312_00426

end
