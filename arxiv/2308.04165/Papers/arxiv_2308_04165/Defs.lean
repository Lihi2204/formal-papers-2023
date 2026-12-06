module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran,
   "Univalent Functions involving Generalized Hypergeometric Series", arXiv:2308.04165 (v1),
   https://arxiv.org/abs/2308.04165. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Multiplication
public import PaperLib.Analysis.UnivalentFunctions.DixitPal
public import PaperLib.Analysis.UnivalentFunctions.UpperStarlike
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Definitions, Power-Series Analyticity, and Convolution Operators for `arxiv-2308.04165`

Core definitions and API lemmas for the generalized hypergeometric series `F(z)` (`₄F₃`) and
`G(z)` (`₅F₄`), the normalized functions `z * F(z)` and `z * G(z)`, the Hadamard convolution
operators `generalizedConvOp`, `convOpFourThree`, and `convOpFiveFour`, the Euler Beta integral
representations, the Driver–Johnston and Coffey–Johnston summation terms, power-series analyticity
and Taylor coefficients on `Metric.ball (0 : ℂ) 1`, and bridges to the Murugusundaramoorthy and
Dixit–Pal preliminary lemmas.

## Main declarations

* `seriesFourThree`, `seriesFiveFour`, `zSeriesFourThree`, `zSeriesFiveFour`.
* `generalizedConvOp`, `convOpFourThree`, `convOpFiveFour`.
* `eulerIntegral4F3`, `eulerIntegral5F4`, `driverJohnstonPrefactor`, `driverJohnstonTerm`,
  `coffeyJohnstonPrefactor`, `coffeyJohnstonTerm`, `coffeyJohnstonTermCut`.
* `hasFPowerSeriesOnBall_seriesFourThree`, `hasFPowerSeriesOnBall_seriesFiveFour`,
  `isNormalizedAnalytic_zSeriesFourThree`, `isNormalizedAnalytic_zSeriesFiveFour`,
  `isNormalizedAnalytic_convOpFourThree`, `isNormalizedAnalytic_convOpFiveFour`.
* `isNonnegativeTaylor_zSeriesFourThree`, `isNonnegativeTaylor_zSeriesFiveFour`,
  `isNonnegativeTaylor_convOpFourThree`, `isNonnegativeTaylor_convOpFiveFour`.
* `murugu_starlikePos_iff`, `murugu_convexPos_iff`, `dixitPal_coeff_bound`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`):
  - Section 1 (`L73-L177`, `L102-L164`, Definition 1.3 `dp01`, Definition 1.4 Eq. (7) `chp1eqn1`),
  - Section 2.1 (`L256-L326`, Definition 2.6 `inteq5`, `inteq7`),
  - Section 3.1 (`L739-L814`, Definition 3.5 `chp5dp01`, Definition 3.6 Eq. (16) `chp5eqn1`,
    Definition 3.7 `chp5inteq5`, `chp5inteq7`),
  - Preliminaries (`chp1lem1eqn1`, `chp1lem2eqn1`, `lem1eqn1`, `lem2eqn1`, `lem4eqn1`,
    `chp5lem1eqn1`, `chp5lem2eqn1`, `chp5lem4eqn1`).

## Formalization notes

See `Papers/arxiv-2308.04165/README.md#formalization-notes` for compiled statement discrepancies on
`chp1lem1eqn1`/`chp1lem2eqn1` (omitted `(2α - 1)(1 + λ) ≤ 2`) and `dp01`/`chp5dp01` (`B ≤ A`).
-/

public section

noncomputable section

open Complex Filter Finset Metric Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2308_04165

/-! ### 1. Hypergeometric Series `F(z)`, `G(z)` and Convolution Operators -/

section SeriesDefinitions

/-- The `₄F₃` hypergeometric series
`F(z) = ₄F₃(a, b/3, (b+1)/3, (b+2)/3; c/3, (c+1)/3, (c+2)/3; z)`. -/
def seriesFourThree (a b c z : ℂ) : ℂ :=
  Hypergeometric.generalized ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
    ![c / 3, (c + 1) / 3, (c + 2) / 3] z

/-- Definitional expansion of `seriesFourThree`. -/
theorem seriesFourThree_def :
    seriesFourThree = fun a b c z ↦
      Hypergeometric.generalized ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] z := by rfl

/-- Evaluation formula for `seriesFourThree`. -/
theorem seriesFourThree_eq (a b c z : ℂ) :
    seriesFourThree a b c z =
      Hypergeometric.generalized ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] z := by rfl

/-- Series expansion of `seriesFourThree` via Pochhammer `3`-multiplication. -/
theorem seriesFourThree_eq_tsum (a b c z : ℂ) :
    seriesFourThree a b c z =
      ∑' n : ℕ, ((ascPochhammer ℂ n).eval a *
          (ascPochhammer ℂ (3 * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (3 * n)).eval c) * z ^ n := by
  rw [seriesFourThree_eq, Hypergeometric.generalized_def]
  exact tsum_congr fun n ↦ Hypergeometric.generalizedCoeff_four_three_mul_three a b c z n

/-- Value of `seriesFourThree` at the origin `z = 0`. -/
@[simp, grind =] theorem seriesFourThree_zero (a b c : ℂ) : seriesFourThree a b c 0 = 1 := by
  rw [seriesFourThree_eq, Hypergeometric.generalized_zero]

/-- The `₅F₄` hypergeometric series
`G(z) = ₅F₄(a, b/4, (b+1)/4, (b+2)/4, (b+3)/4; c/4, (c+1)/4, (c+2)/4, (c+3)/4; z)`. -/
def seriesFiveFour (a b c z : ℂ) : ℂ :=
  Hypergeometric.generalized ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
    ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] z

/-- Definitional expansion of `seriesFiveFour`. -/
theorem seriesFiveFour_def :
    seriesFiveFour = fun a b c z ↦
      Hypergeometric.generalized ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] z := by rfl

/-- Evaluation formula for `seriesFiveFour`. -/
theorem seriesFiveFour_eq (a b c z : ℂ) :
    seriesFiveFour a b c z =
      Hypergeometric.generalized ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] z := by rfl

/-- Series expansion of `seriesFiveFour` via Pochhammer `4`-multiplication. -/
theorem seriesFiveFour_eq_tsum (a b c z : ℂ) :
    seriesFiveFour a b c z =
      ∑' n : ℕ, ((ascPochhammer ℂ n).eval a *
          (ascPochhammer ℂ (4 * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (4 * n)).eval c) * z ^ n := by
  rw [seriesFiveFour_eq, Hypergeometric.generalized_def]
  exact tsum_congr fun n ↦ Hypergeometric.generalizedCoeff_five_four_mul_four a b c z n

/-- Value of `seriesFiveFour` at the origin `z = 0`. -/
@[simp, grind =] theorem seriesFiveFour_zero (a b c : ℂ) : seriesFiveFour a b c 0 = 1 := by
  rw [seriesFiveFour_eq, Hypergeometric.generalized_zero]

/-- Normalized function `z ↦ z * seriesFourThree a b c z`. -/
def zSeriesFourThree (a b c z : ℂ) : ℂ := z * seriesFourThree a b c z

/-- Definitional expansion of `zSeriesFourThree`. -/
theorem zSeriesFourThree_def (a b c : ℂ) :
    zSeriesFourThree a b c = fun z ↦ z * seriesFourThree a b c z := by rfl

/-- Pointwise evaluation formula for `zSeriesFourThree`. -/
@[simp, grind =] theorem zSeriesFourThree_apply (a b c z : ℂ) :
    zSeriesFourThree a b c z = z * seriesFourThree a b c z := by rfl

/-- Normalized function `z ↦ z * seriesFiveFour a b c z`. -/
def zSeriesFiveFour (a b c z : ℂ) : ℂ := z * seriesFiveFour a b c z

/-- Definitional expansion of `zSeriesFiveFour`. -/
theorem zSeriesFiveFour_def (a b c : ℂ) :
    zSeriesFiveFour a b c = fun z ↦ z * seriesFiveFour a b c z := by rfl

/-- Pointwise evaluation formula for `zSeriesFiveFour`. -/
@[simp, grind =] theorem zSeriesFiveFour_apply (a b c z : ℂ) :
    zSeriesFiveFour a b c z = z * seriesFiveFour a b c z := by rfl

/-- The general hypergeometric Hadamard convolution operator `I^p_q(f)(z) = (z * ₚF_q(z)) * f(z)`.
-/
def generalizedConvOp {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  hadamardProd (fun w ↦ w * Hypergeometric.generalized a b w) f z

/-- Definitional expansion of `generalizedConvOp`. -/
theorem generalizedConvOp_def {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (f : ℂ → ℂ) :
    generalizedConvOp a b f =
      hadamardProd (fun w ↦ w * Hypergeometric.generalized a b w) f := by rfl

/-- Pointwise evaluation formula for `generalizedConvOp`. -/
@[simp, grind =] theorem generalizedConvOp_apply {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    generalizedConvOp a b f z =
      hadamardProd (fun w ↦ w * Hypergeometric.generalized a b w) f z := by rfl

/-- The `₄F₃` convolution operator `I_3(f)(z) = (z * F(z)) * f(z)`. -/
def convOpFourThree (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  hadamardProd (zSeriesFourThree a b c) f z

/-- Definitional expansion of `convOpFourThree`. -/
theorem convOpFourThree_def (a b c : ℂ) (f : ℂ → ℂ) :
    convOpFourThree a b c f = hadamardProd (zSeriesFourThree a b c) f := by rfl

/-- Pointwise evaluation formula for `convOpFourThree`. -/
@[simp, grind =] theorem convOpFourThree_apply (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    convOpFourThree a b c f z = hadamardProd (zSeriesFourThree a b c) f z := by rfl

/-- Compatibility between `convOpFourThree` and `generalizedConvOp`. -/
theorem convOpFourThree_eq_generalizedConvOp (a b c : ℂ) (f : ℂ → ℂ) :
    convOpFourThree a b c f =
      generalizedConvOp ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] f := by rfl

/-- The `₅F₄` convolution operator `I_4(f)(z) = (z * G(z)) * f(z)`. -/
def convOpFiveFour (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  hadamardProd (zSeriesFiveFour a b c) f z

/-- Definitional expansion of `convOpFiveFour`. -/
theorem convOpFiveFour_def (a b c : ℂ) (f : ℂ → ℂ) :
    convOpFiveFour a b c f = hadamardProd (zSeriesFiveFour a b c) f := by rfl

/-- Pointwise evaluation formula for `convOpFiveFour`. -/
@[simp, grind =] theorem convOpFiveFour_apply (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    convOpFiveFour a b c f z = hadamardProd (zSeriesFiveFour a b c) f z := by rfl

/-- Compatibility between `convOpFiveFour` and `generalizedConvOp`. -/
theorem convOpFiveFour_eq_generalizedConvOp (a b c : ℂ) (f : ℂ → ℂ) :
    convOpFiveFour a b c f =
      generalizedConvOp ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] f := by rfl

end SeriesDefinitions

/-! ### 2. Euler Beta Integrals and Driver–Johnston / Coffey–Johnston Terms -/

section SummationTerms

/-- Euler Beta integral formula for `seriesFourThree a b c 1`:
`Γ(c) / (Γ(b) * Γ(c - b)) * ∫ t in Ioo 0 1, t^(b-1) * (1-t)^(c-a-b-1) * (1+t+t^2)^(-a)`. -/
def eulerIntegral4F3 (a b c : ℂ) : ℂ :=
  (Gamma c / (Gamma b * Gamma (c - b))) *
    ∫ t in Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
        (1 + (t : ℂ) + (t : ℂ) ^ 2) ^ (-a)

/-- Evaluation formula for `eulerIntegral4F3`. -/
theorem eulerIntegral4F3_eq (a b c : ℂ) :
    eulerIntegral4F3 a b c =
      (Gamma c / (Gamma b * Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ) + (t : ℂ) ^ 2) ^ (-a) := by rfl

/-- Euler Beta integral formula for `seriesFiveFour a b c 1`:
`Γ(c) / (Γ(b) * Γ(c - b)) * ∫ t in Ioo 0 1, t^(b-1) * (1-t)^(c-a-b-1) * (1+t)^(-a) * (1+t^2)^(-a)`.
-/
def eulerIntegral5F4 (a b c : ℂ) : ℂ :=
  (Gamma c / (Gamma b * Gamma (c - b))) *
    ∫ t in Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
        (1 + (t : ℂ)) ^ (-a) * (1 + (t : ℂ) ^ 2) ^ (-a)

/-- Evaluation formula for `eulerIntegral5F4`. -/
theorem eulerIntegral5F4_eq (a b c : ℂ) :
    eulerIntegral5F4 a b c =
      (Gamma c / (Gamma b * Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ)) ^ (-a) * (1 + (t : ℂ) ^ 2) ^ (-a) := by rfl

/-- Driver–Johnston Gamma prefactor `Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))`. -/
def driverJohnstonPrefactor (a b c : ℂ) : ℂ :=
  Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))

/-- Evaluation formula for `driverJohnstonPrefactor`. -/
theorem driverJohnstonPrefactor_eq (a b c : ℂ) :
    driverJohnstonPrefactor a b c =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by rfl

/-- `n`-th Driver–Johnston summation term
`((a)_n * (-1)^n * (b)_n / (n! * (c - a)_n)) * ₂F₁(-n, b + n; c - a + n; -1)`. -/
def driverJohnstonTerm (a b c : ℂ) (n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval a * (-1 : ℂ) ^ n *
      (ascPochhammer ℂ n).eval b /
    ((n ! : ℂ) * (ascPochhammer ℂ n).eval (c - a))) *
    ordinaryHypergeometric (-(n : ℂ)) (b + (n : ℂ)) (c - a + (n : ℂ)) (-1)

/-- Evaluation formula for `driverJohnstonTerm`. -/
theorem driverJohnstonTerm_eq (a b c : ℂ) (n : ℕ) :
    driverJohnstonTerm a b c n =
      ((ascPochhammer ℂ n).eval a * (-1 : ℂ) ^ n *
          (ascPochhammer ℂ n).eval b /
        ((n ! : ℂ) * (ascPochhammer ℂ n).eval (c - a))) *
        ordinaryHypergeometric (-(n : ℂ)) (b + (n : ℂ)) (c - a + (n : ℂ)) (-1) := by rfl

/-- Coffey–Johnston Gamma prefactor `Γ(c) * Γ(c - a - b) / (Γ(b) * Γ(c - b))`. -/
def coffeyJohnstonPrefactor (a b c : ℂ) : ℂ :=
  Gamma c * Gamma (c - a - b) / (Gamma b * Gamma (c - b))

/-- Evaluation formula for `coffeyJohnstonPrefactor`. -/
theorem coffeyJohnstonPrefactor_eq (a b c : ℂ) :
    coffeyJohnstonPrefactor a b c =
      Gamma c * Gamma (c - a - b) / (Gamma b * Gamma (c - b)) := by rfl

/-- `n`-th Coffey–Johnston summation term
`Ring.choose (-a) n * (Γ(b + 2n) / Γ(c - a + 2n)) * ₂F₁(a, b + 2n; c - a + 2n; -1)`. -/
def coffeyJohnstonTerm (a b c : ℂ) (n : ℕ) : ℂ :=
  Ring.choose (-a) n * (Gamma (b + 2 * (n : ℂ)) / Gamma (c - a + 2 * (n : ℂ))) *
    ordinaryHypergeometric a (b + 2 * (n : ℂ)) (c - a + 2 * (n : ℂ)) (-1)

/-- Evaluation formula for `coffeyJohnstonTerm`. -/
theorem coffeyJohnstonTerm_eq (a b c : ℂ) (n : ℕ) :
    coffeyJohnstonTerm a b c n =
      Ring.choose (-a) n * (Gamma (b + 2 * (n : ℂ)) / Gamma (c - a + 2 * (n : ℂ))) *
        ordinaryHypergeometric a (b + 2 * (n : ℂ)) (c - a + 2 * (n : ℂ)) (-1) := by rfl

/-- Analytic-continuation `n`-th Coffey–Johnston summation term using
`PaperLib.Complex.ordinaryHypergeometricCut`, which coincides with `coffeyJohnstonTerm` for
`0 < (c - 2 * a - b).re` and equals the conditional partial-sum limit of `₂F₁(..., -1)` on the
strip `-1 < (c - 2 * a - b).re ≤ 0`. -/
def coffeyJohnstonTermCut (a b c : ℂ) (n : ℕ) : ℂ :=
  Ring.choose (-a) n * (Gamma (b + 2 * (n : ℂ)) / Gamma (c - a + 2 * (n : ℂ))) *
    PaperLib.Complex.ordinaryHypergeometricCut a
      (b + 2 * (n : ℂ)) (c - a + 2 * (n : ℂ)) (-1)

/-- Evaluation formula for `coffeyJohnstonTermCut`. -/
theorem coffeyJohnstonTermCut_eq (a b c : ℂ) (n : ℕ) :
    coffeyJohnstonTermCut a b c n =
      Ring.choose (-a) n * (Gamma (b + 2 * (n : ℂ)) / Gamma (c - a + 2 * (n : ℂ))) *
        PaperLib.Complex.ordinaryHypergeometricCut a
          (b + 2 * (n : ℂ)) (c - a + 2 * (n : ℂ)) (-1) := by rfl

end SummationTerms

/-! ### 3. Power-Series Analyticity and Taylor Coefficients on the Unit Disc -/

section Analyticity

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma le_radius_ascPochhammer_mul_div {k : ℕ} (hk : 1 ≤ k) (a b c : ℂ)
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    (1 : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
          ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)).radius := by
  let coeff : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
      ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  have hbound : ∃ C : ℝ, ∀ n : ℕ, ‖coeff n‖ * (ρ : ℝ) ^ n ≤ C := by
    by_cases hab : (∃ m : ℕ, a = -(m : ℂ)) ∨ ∃ m : ℕ, b = -(m : ℂ)
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n : ℕ, M < n → coeff n = 0 := by
        rcases hab with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m, fun n hmn ↦ by
            simp [coeff, ascPochhammer_eval_neg_natCast_of_lt hmn]⟩
        · exact ⟨m, fun n hmn ↦ by
            have hkmn : m < k * n := lt_of_lt_of_le hmn (Nat.le_mul_of_pos_left n hk)
            simp [coeff, ascPochhammer_eval_neg_natCast_of_lt hkmn]⟩
      let S : Finset ℝ := (Finset.range (M + 1)).image fun n ↦ ‖coeff n‖ * (ρ : ℝ) ^ n
      have hS_ne : S.Nonempty := Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (by omega)⟩
      refine ⟨max (S.sup' hS_ne id) 0, fun n ↦ ?_⟩
      by_cases hn : n ≤ M
      · have hmem : ‖coeff n‖ * (ρ : ℝ) ^ n ∈ S :=
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
        exact (Finset.le_sup' id hmem).trans (le_max_left _ _)
      · rw [hM n (Nat.lt_of_not_ge hn), norm_zero, zero_mul]
        exact le_max_right _ _
    · push Not at hab
      let C₀ : ℂ := (Gamma c / (Gamma a * Gamma b)) * (k : ℂ) ^ (b - c)
      obtain ⟨N, hN⟩ := exists_nat_gt (a + b - c - 1).re
      have hequiv := isEquivalent_ascPochhammer_mul_div hk hab.1 hab.2 hc
      have hO : (fun n : ℕ ↦ ‖coeff n‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ N := by
        refine hequiv.isBigO.norm_left.trans (Asymptotics.IsBigO.of_bound ‖C₀‖ ?_)
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hpow : (n : ℝ) ^ (a + b - c - 1).re ≤ (n : ℝ) ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hN.le
        change ‖C₀ * (n : ℂ) ^ (a + b - c - 1)‖ ≤ ‖C₀‖ * ‖(n : ℝ) ^ N‖
        rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hn_pos.le N), ← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left hpow (norm_nonneg C₀)
      obtain ⟨M, hM_pos, hM⟩ := hO.exists_pos
      have hzero : Tendsto (fun n : ℕ ↦ M * ((n : ℝ) ^ N * (ρ : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_abs_lt_one N
          (by rw [abs_of_nonneg ρ.coe_nonneg]; exact hρ1)).const_mul M
      have hprod_lim : Tendsto (fun n : ℕ ↦ ‖coeff n‖ * (ρ : ℝ) ^ n) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hzero
        filter_upwards [hM.bound] with n hn
        rw [Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) N)] at hn
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))]
        calc ‖coeff n‖ * (ρ : ℝ) ^ n ≤ (M * (n : ℝ) ^ N) * (ρ : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hn (pow_nonneg ρ.coe_nonneg n)
          _ = M * ((n : ℝ) ^ N * (ρ : ℝ) ^ n) := by ring
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hprod_lim).subset_closedBall 0
      exact ⟨C, fun n ↦ by
        have hm := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
        rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))] at hm⟩
  obtain ⟨C, hC⟩ := hbound
  exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
    simpa [coeff, FormalMultilinearSeries.ofScalars_norm] using hC n

private lemma hasFPowerSeriesOnBall_mul_pow_coeff {k : ℕ} (hk : 1 ≤ k) (a b c : ℂ)
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, f z = ∑' n : ℕ,
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c) * z ^ n) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
          ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c))
      0 1 := by
  let coef : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
      ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)
  have hrad := le_radius_ascPochhammer_mul_div hk a b c hc
  refine (((FormalMultilinearSeries.ofScalars ℂ coef).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) coef z = f z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, hf z]
  rfl

/-- Formal power series representation of `seriesFourThree a b c` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasFPowerSeriesOnBall_seriesFourThree (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    HasFPowerSeriesOnBall (seriesFourThree a b c)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (3 * n)).eval b) /
          ((n ! : ℂ) * (ascPochhammer ℂ (3 * n)).eval c))
      0 1 :=
  hasFPowerSeriesOnBall_mul_pow_coeff (by norm_num) a b c hc (seriesFourThree a b c)
    (seriesFourThree_eq_tsum a b c)

/-- Formal power series representation of `seriesFiveFour a b c` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasFPowerSeriesOnBall_seriesFiveFour (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    HasFPowerSeriesOnBall (seriesFiveFour a b c)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (4 * n)).eval b) /
          ((n ! : ℂ) * (ascPochhammer ℂ (4 * n)).eval c))
      0 1 :=
  hasFPowerSeriesOnBall_mul_pow_coeff (by norm_num) a b c hc (seriesFiveFour a b c)
    (seriesFiveFour_eq_tsum a b c)

/-- `seriesFourThree a b c` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_seriesFourThree (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    DifferentiableOn ℂ (seriesFourThree a b c) (Metric.ball 0 1) := by
  rw [← eball_zero_one_eq_ball]
  exact (hasFPowerSeriesOnBall_seriesFourThree a b c hc).analyticOnNhd.differentiableOn

/-- `seriesFiveFour a b c` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_seriesFiveFour (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    DifferentiableOn ℂ (seriesFiveFour a b c) (Metric.ball 0 1) := by
  rw [← eball_zero_one_eq_ball]
  exact (hasFPowerSeriesOnBall_seriesFiveFour a b c hc).analyticOnNhd.differentiableOn

private lemma hasSum_mul_series_of_hasFPowerSeriesOnBall {f : ℂ → ℂ} {coef : ℕ → ℂ}
    (hfps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ coef) 0 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ coef n * z ^ (n + 1)) (z * f z) := by
  rw [← eball_zero_one_eq_ball] at hz
  have hs := (hfps.hasSum hz).mul_left z
  rw [zero_add] at hs
  exact hs.congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, pow_succ]; ring

private lemma taylorCoeffZero_succ_of_hasSum_shift {f : ℂ → ℂ} {coef : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ coef n * z ^ (n + 1)) (f z))
    (n : ℕ) :
    taylorCoeffZero f (n + 1) = coef n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => coef m
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦
    (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by simpa [a] using hsum z hz)) (n + 1)

private lemma isNormalizedAnalytic_mul_of_hasFPowerSeriesOnBall {f : ℂ → ℂ} {coef : ℕ → ℂ}
    (hfps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ coef) 0 1)
    (hf0 : f 0 = 1) :
    IsNormalizedAnalytic (fun z ↦ z * f z) := by
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rw [← eball_zero_one_eq_ball]; exact hfps.analyticOnNhd.differentiableOn
  have hd : HasDerivAt (fun z ↦ z * f z) (1 * f 0 + 0 * deriv f 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).fun_mul
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  refine isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hf_diff, zero_mul _, ?_⟩
  simpa [hf0] using hd.deriv

/-- `zSeriesFourThree a b c` belongs to `Complex.IsNormalizedAnalytic` when `∀ m, c + m ≠ 0`. -/
theorem isNormalizedAnalytic_zSeriesFourThree (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    IsNormalizedAnalytic (zSeriesFourThree a b c) :=
  (isNormalizedAnalytic_mul_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_seriesFourThree a b c hc) (seriesFourThree_zero a b c)).congr
    fun _ _ ↦ rfl

/-- `zSeriesFiveFour a b c` belongs to `Complex.IsNormalizedAnalytic` when `∀ m, c + m ≠ 0`. -/
theorem isNormalizedAnalytic_zSeriesFiveFour (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    IsNormalizedAnalytic (zSeriesFiveFour a b c) :=
  (isNormalizedAnalytic_mul_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_seriesFiveFour a b c hc) (seriesFiveFour_zero a b c)).congr
    fun _ _ ↦ rfl

/-- `(n + 1)`-th Taylor coefficient at `0` of `zSeriesFourThree a b c`. -/
theorem taylorCoeffZero_zSeriesFourThree_succ (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0)
    (n : ℕ) :
    taylorCoeffZero (zSeriesFourThree a b c) (n + 1) =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (3 * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (3 * n)).eval c) :=
  taylorCoeffZero_succ_of_hasSum_shift
    (fun _ hz ↦ hasSum_mul_series_of_hasFPowerSeriesOnBall
      (hasFPowerSeriesOnBall_seriesFourThree a b c hc) hz) n

/-- `(n + 1)`-th Taylor coefficient at `0` of `zSeriesFiveFour a b c`. -/
theorem taylorCoeffZero_zSeriesFiveFour_succ (a b c : ℂ) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0)
    (n : ℕ) :
    taylorCoeffZero (zSeriesFiveFour a b c) (n + 1) =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (4 * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (4 * n)).eval c) :=
  taylorCoeffZero_succ_of_hasSum_shift
    (fun _ hz ↦ hasSum_mul_series_of_hasFPowerSeriesOnBall
      (hasFPowerSeriesOnBall_seriesFiveFour a b c hc) hz) n

/-- `(n + 1)`-th Taylor coefficient of `zSeriesFourThree` as a `generalizedCoeff` at `z = 1`. -/
theorem taylorCoeffZero_zSeriesFourThree_succ_eq_generalizedCoeff (a b c : ℂ)
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (n : ℕ) :
    taylorCoeffZero (zSeriesFourThree a b c) (n + 1) =
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n := by
  rw [taylorCoeffZero_zSeriesFourThree_succ a b c hc n,
    Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one]

/-- `(n + 1)`-th Taylor coefficient of `zSeriesFiveFour` as a `generalizedCoeff` at `z = 1`. -/
theorem taylorCoeffZero_zSeriesFiveFour_succ_eq_generalizedCoeff (a b c : ℂ)
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (n : ℕ) :
    taylorCoeffZero (zSeriesFiveFour a b c) (n + 1) =
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n := by
  rw [taylorCoeffZero_zSeriesFiveFour_succ a b c hc n,
    Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one]

/-- `convOpFourThree a b c f` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_convOpFourThree {a b c : ℂ} (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (convOpFourThree a b c f) :=
  isNormalizedHolomorphicOn_ball_iff.mp
    ((isNormalizedHolomorphicOn_ball_iff.mpr
      (isNormalizedAnalytic_zSeriesFourThree a b c hc)).hadamardProd
      (isNormalizedHolomorphicOn_ball_iff.mpr hf))

/-- `convOpFiveFour a b c f` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_convOpFiveFour {a b c : ℂ} (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (convOpFiveFour a b c f) :=
  isNormalizedHolomorphicOn_ball_iff.mp
    ((isNormalizedHolomorphicOn_ball_iff.mpr
      (isNormalizedAnalytic_zSeriesFiveFour a b c hc)).hadamardProd
      (isNormalizedHolomorphicOn_ball_iff.mpr hf))

/-- `(n + 1)`-th Taylor coefficient of `convOpFourThree a b c f`. -/
theorem taylorCoeffZero_convOpFourThree_succ {a b c : ℂ} (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero (convOpFourThree a b c f) (n + 1) =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (3 * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (3 * n)).eval c) *
        taylorCoeffZero f (n + 1) := by
  rw [convOpFourThree_def, taylorCoeffZero_hadamardProd
      (isNormalizedAnalytic_zSeriesFourThree a b c hc).differentiableOn hf.differentiableOn,
    taylorCoeffZero_zSeriesFourThree_succ a b c hc n]

/-- `(n + 1)`-th Taylor coefficient of `convOpFiveFour a b c f`. -/
theorem taylorCoeffZero_convOpFiveFour_succ {a b c : ℂ} (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero (convOpFiveFour a b c f) (n + 1) =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (4 * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (4 * n)).eval c) *
        taylorCoeffZero f (n + 1) := by
  rw [convOpFiveFour_def, taylorCoeffZero_hadamardProd
      (isNormalizedAnalytic_zSeriesFiveFour a b c hc).differentiableOn hf.differentiableOn,
    taylorCoeffZero_zSeriesFiveFour_succ a b c hc n]

private lemma ofReal_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_add_natCast_ne_zero_of_pos {c : ℝ} (hc : 0 < c) (m : ℕ) :
    (c : ℂ) + (m : ℂ) ≠ 0 := by
  intro h; have hr : c + (m : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma real_pochhammer_ratio_ofReal {k : ℕ} {a b c : ℝ} (n : ℕ) :
    ((ascPochhammer ℂ n).eval (a : ℂ) *
        (ascPochhammer ℂ (k * n)).eval (b : ℂ)) /
      ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval (c : ℂ)) =
      (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (k * n)).eval b) /
        ((n ! : ℝ) * (ascPochhammer ℝ (k * n)).eval c) : ℝ) := by
  rw [← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval]
  push_cast; rfl

/-- When `a, b ≥ 0` and `c > 0` are real, `zSeriesFourThree a b c ∈ Complex.IsNonnegativeTaylor`.
-/
theorem isNonnegativeTaylor_zSeriesFourThree {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    IsNonnegativeTaylor (zSeriesFourThree a b c) := by
  have hc' := ofReal_add_natCast_ne_zero_of_pos hc
  refine isNonnegativeTaylor_iff.mpr
    ⟨isNormalizedAnalytic_zSeriesFourThree a b c hc', fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega, taylorCoeffZero_zSeriesFourThree_succ _ _ _ hc',
    real_pochhammer_ratio_ofReal, ofReal_re, ofReal_im]
  exact ⟨div_nonneg (mul_nonneg (ascPochhammer_eval_nonneg_of_nonneg _ ha)
      (ascPochhammer_eval_nonneg_of_nonneg _ hb))
    (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_eval_pos_of_pos _ hc).le), rfl⟩

/-- When `a, b ≥ 0` and `c > 0` are real, `zSeriesFiveFour a b c ∈ Complex.IsNonnegativeTaylor`.
-/
theorem isNonnegativeTaylor_zSeriesFiveFour {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    IsNonnegativeTaylor (zSeriesFiveFour a b c) := by
  have hc' := ofReal_add_natCast_ne_zero_of_pos hc
  refine isNonnegativeTaylor_iff.mpr
    ⟨isNormalizedAnalytic_zSeriesFiveFour a b c hc', fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega, taylorCoeffZero_zSeriesFiveFour_succ _ _ _ hc',
    real_pochhammer_ratio_ofReal, ofReal_re, ofReal_im]
  exact ⟨div_nonneg (mul_nonneg (ascPochhammer_eval_nonneg_of_nonneg _ ha)
      (ascPochhammer_eval_nonneg_of_nonneg _ hb))
    (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_eval_pos_of_pos _ hc).le), rfl⟩

/-- When `a, b ≥ 0`, `c > 0`, and `f ∈ Complex.IsNonnegativeTaylor`,
`convOpFourThree a b c f ∈ Complex.IsNonnegativeTaylor`. -/
theorem isNonnegativeTaylor_convOpFourThree {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f) :
    IsNonnegativeTaylor (convOpFourThree a b c f) := by
  have hc' := ofReal_add_natCast_ne_zero_of_pos hc
  refine isNonnegativeTaylor_iff.mpr
    ⟨isNormalizedAnalytic_convOpFourThree hc' hf.isNormalizedAnalytic, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega,
    taylorCoeffZero_convOpFourThree_succ hc' hf.isNormalizedAnalytic,
    real_pochhammer_ratio_ofReal, hf.taylorCoeffZero_eq_ofReal (m + 2), ← ofReal_mul,
    ofReal_re, ofReal_im]
  exact ⟨mul_nonneg (div_nonneg (mul_nonneg (ascPochhammer_eval_nonneg_of_nonneg _ ha)
      (ascPochhammer_eval_nonneg_of_nonneg _ hb))
    (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_eval_pos_of_pos _ hc).le))
    (hf.taylorCoeffZero_re_nonneg (m + 2)), rfl⟩

/-- When `a, b ≥ 0`, `c > 0`, and `f ∈ Complex.IsNonnegativeTaylor`,
`convOpFiveFour a b c f ∈ Complex.IsNonnegativeTaylor`. -/
theorem isNonnegativeTaylor_convOpFiveFour {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f) :
    IsNonnegativeTaylor (convOpFiveFour a b c f) := by
  have hc' := ofReal_add_natCast_ne_zero_of_pos hc
  refine isNonnegativeTaylor_iff.mpr
    ⟨isNormalizedAnalytic_convOpFiveFour hc' hf.isNormalizedAnalytic, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega,
    taylorCoeffZero_convOpFiveFour_succ hc' hf.isNormalizedAnalytic,
    real_pochhammer_ratio_ofReal, hf.taylorCoeffZero_eq_ofReal (m + 2), ← ofReal_mul,
    ofReal_re, ofReal_im]
  exact ⟨mul_nonneg (div_nonneg (mul_nonneg (ascPochhammer_eval_nonneg_of_nonneg _ ha)
      (ascPochhammer_eval_nonneg_of_nonneg _ hb))
    (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_eval_pos_of_pos _ hc).le))
    (hf.taylorCoeffZero_re_nonneg (m + 2)), rfl⟩

/-- Real coefficient modulus formula for `zSeriesFourThree (a b c : ℝ)` (`a, b ≥ 0, c > 0`). -/
theorem norm_taylorCoeffZero_zSeriesFourThree_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (n : ℕ) :
    ‖taylorCoeffZero (zSeriesFourThree a b c) (n + 1)‖ =
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (3 * n)).eval b) /
        ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval c) := by
  have hc' := ofReal_add_natCast_ne_zero_of_pos hc
  rw [taylorCoeffZero_zSeriesFourThree_succ _ _ _ hc' n, real_pochhammer_ratio_ofReal,
    norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg
      (ascPochhammer_eval_nonneg_of_nonneg _ ha) (ascPochhammer_eval_nonneg_of_nonneg _ hb))
      (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_eval_pos_of_pos _ hc).le))]

/-- Real coefficient modulus formula for `zSeriesFiveFour (a b c : ℝ)` (`a, b ≥ 0, c > 0`). -/
theorem norm_taylorCoeffZero_zSeriesFiveFour_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (n : ℕ) :
    ‖taylorCoeffZero (zSeriesFiveFour a b c) (n + 1)‖ =
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
        ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c) := by
  have hc' := ofReal_add_natCast_ne_zero_of_pos hc
  rw [taylorCoeffZero_zSeriesFiveFour_succ _ _ _ hc' n, real_pochhammer_ratio_ofReal,
    norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg
      (ascPochhammer_eval_nonneg_of_nonneg _ ha) (ascPochhammer_eval_nonneg_of_nonneg _ hb))
      (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_eval_pos_of_pos _ hc).le))]

/-- General complex norm majorization for `taylorCoeffZero (zSeriesFourThree a b c) (n + 1)` when
`0 < c`. -/
theorem norm_taylorCoeffZero_zSeriesFourThree_le (a b : ℂ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ‖taylorCoeffZero (zSeriesFourThree a b c) (n + 1)‖ ≤
      ((ascPochhammer ℝ n).eval ‖a‖ * (ascPochhammer ℝ (3 * n)).eval ‖b‖) /
        ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval c) := by
  rw [taylorCoeffZero_zSeriesFourThree_succ_eq_generalizedCoeff a b (c : ℂ)
    (ofReal_add_natCast_ne_zero_of_pos hc) n]
  simpa [Hypergeometric.generalizedCoeff_four_three_mul_three] using
    norm_generalizedCoeff_four_three_le a b hc 1 n

/-- General complex norm majorization for `taylorCoeffZero (zSeriesFiveFour a b c) (n + 1)` when
`0 < c`. -/
theorem norm_taylorCoeffZero_zSeriesFiveFour_le (a b : ℂ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ‖taylorCoeffZero (zSeriesFiveFour a b c) (n + 1)‖ ≤
      ((ascPochhammer ℝ n).eval ‖a‖ * (ascPochhammer ℝ (4 * n)).eval ‖b‖) /
        ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c) := by
  rw [taylorCoeffZero_zSeriesFiveFour_succ_eq_generalizedCoeff a b (c : ℂ)
    (ofReal_add_natCast_ne_zero_of_pos hc) n]
  simpa [Hypergeometric.generalizedCoeff_five_four_mul_four] using
    norm_generalizedCoeff_five_four_le a b hc 1 n

end Analyticity

/-! ### 4. Preliminary Coefficient Characterizations (Murugusundaramoorthy and Dixit–Pal) -/

section Preliminaries

/-- Repaired Murugusundaramoorthy characterization for `IsLambdaUpperStarlikePos`: requires the
sharp constraint `(2 * α - 1) * (1 + lam) ≤ 2` alongside `0 ≤ lam < 1` and `1 < α`. -/
theorem murugu_starlikePos_iff {lam α : ℝ} {f : ℂ → ℂ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperStarlikePos lam α f ↔
      IsNonnegativeTaylor f ∧
        Summable (fun n : ℕ ↦
          ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (taylorCoeffZero f (n + 2)).re) ∧
        ∑' n : ℕ,
          ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (taylorCoeffZero f (n + 2)).re ≤
            α - 1 :=
  isLambdaUpperStarlikePos_iff_tsum_le hlam0 hlam1 hα1 hcond

/-- Repaired Murugusundaramoorthy characterization for `IsLambdaUpperConvexPos`: requires the
sharp constraint `(2 * α - 1) * (1 + lam) ≤ 2` alongside `0 ≤ lam < 1` and `1 < α`. -/
theorem murugu_convexPos_iff {lam α : ℝ} {f : ℂ → ℂ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperConvexPos lam α f ↔
      IsNonnegativeTaylor f ∧
        Summable (fun n : ℕ ↦
          (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (taylorCoeffZero f (n + 2)).re) ∧
        ∑' n : ℕ,
          (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (taylorCoeffZero f (n + 2)).re ≤ α - 1 :=
  isLambdaUpperConvexPos_iff_tsum_le hlam0 hlam1 hα1 hcond

/-- Clunie–Dixit–Pal sharp coefficient bound for `f ∈ IsDixitPalClass τ A B`. -/
theorem dixitPal_coeff_bound {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} (hf : IsDixitPalClass τ A B f)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ (A - B) * ‖τ‖ / (n : ℝ) :=
  norm_taylorCoeffZero_le_of_isDixitPalClass hf hn

end Preliminaries

end Papers.arxiv_2308_04165

end
