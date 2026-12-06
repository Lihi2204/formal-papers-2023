module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On a
   conjecture of Levesque and Waldschmidt", arXiv:2306.11331, https://arxiv.org/abs/2306.11331v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
public import PaperLib.NumberTheory.NumberField.SimplestCubic.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twisted Thue Equations on Shanks's Simplest Cubic Fields: Core Setup

Foundational definitions, root approximations, logarithmic bounds, Baker–Wüstholz linear-form
interface, Siegel's identity, and intended-domain non-vacuity witnesses for Tobias Hilgart and
Volker Ziegler, *On a conjecture of Levesque and Waldschmidt* (`arXiv:2306.11331`).

## Main declarations

* `Papers.arxiv_2306_11331.fPoly`, `fPoly_def`, `fPoly_eval`: Shanks's simplest cubic
  polynomial $f_n(X) = X^3 - (n - 1)X^2 - (n + 2)X - 1 \in \mathbb{Z}[X]$.
* `Papers.arxiv_2306_11331.root₀`, `root₀_def`, `root₁`, `root₁_def`, `root₂`,
  `root₂_def`, `root₀_pos`, `root₁_neg`, `root₂_lt_neg_one`, `root_prod_eq_one`,
  `log_abs_root_sum_eq_zero`: the ordered real roots $\lambda_2 < \lambda_1 < \lambda_0$ of
  $f_n$ for $n \ge 2$ and their sign, product, and logarithmic norm relations.
* `Papers.arxiv_2306_11331.twistedThueForm`, `alpha`, `beta`, `twistedThueForm_eq_prod_beta`,
  `twistedThueForm_eq_mul_beta`, `log_abs_alpha_zero`, `log_abs_alpha_one`,
  `log_abs_alpha_two`: the twisted cubic Thue form
  $F(X, Y; n, s, t) = \prod_{i=0}^2 (X - \alpha_i Y)$, its twisted unit factors $\alpha_i$,
  and its linear forms $\beta_i$.
* `Papers.arxiv_2306_11331.tau`, `cast_tau_eq_max`, `MainCondition`,
  `min_linear_le_max_abs`, `eps_lt_one_of_mainCondition`, `three_le_tau_of_mainCondition`,
  `eps_mul_tau_ge_one_add_delta`: exponent size $\tau = \max(|s|, |t|)$ and the main condition
  $2 < \varepsilon \tau < \min(|2s - t|, |2t - s|, |s + t|)$.
* `Papers.arxiv_2306_11331.lem_root_approx`,
  `Papers.arxiv_2306_11331.cor_root_logs_repaired`,
  `Papers.arxiv_2306_11331.erratum_cor_root_logs_counterexample`: root enclosures for $n \ge 3$,
  repaired logarithmic bounds ($\log \lambda_0 < \log n + 2/n^2$), and a compiling
  counterexample at $n = 3$ to the literal $1/n^2$ upper bound.
* `Papers.arxiv_2306_11331.prop_baWh`, `Papers.arxiv_2306_11331.prop_baWh_complex`,
  `Papers.arxiv_2306_11331.lem_prodbymax`, `Papers.arxiv_2306_11331.eq_logalphaquotient`,
  `Papers.arxiv_2306_11331.eq_siegel`: Baker–Wüstholz linear-form bounds (real and complex
  embeddings, using the standard $1/D$ modified-height floor), product lower bound by the maximum
  root, logarithmic quotient formulas, and Siegel's identity.
* `Papers.arxiv_2306_11331.witness_thue_solution`,
  `Papers.arxiv_2306_11331.witness_mainCondition`: concrete intended-domain witnesses.

## Source correspondence

* Section 1: `MainCondition`, `mainCondition_def`,
  `min_linear_le_max_abs`, `eps_lt_one_of_mainCondition`, `three_le_tau_of_mainCondition`,
  `eps_mul_tau_ge_one_add_delta`, `witness_mainCondition`.
* Section 2: `fPoly`, `root₀`, `root₁`, `root₂`, `twistedThueForm`,
  `alpha`, `beta`, `twistedThueForm_eq_prod_beta`, `eq_siegel`, `witness_thue_solution`.
* Section 3, Proposition 1: `prop_baWh` (real embeddings) and
  `prop_baWh_complex` (general complex embeddings `σ : K →+* ℂ`), both stated with Baker–Wüstholz's
  standard $1/D$ modified-height floor.
* Section 3, Lemma 1: `lem_root_approx`.
* Section 3, Corollary 1: `cor_root_logs_repaired` and
  `erratum_cor_root_logs_counterexample`.
* Section 3 & Lemma 3:
  `eq_logalphaquotient`, `lem_prodbymax`.

## Formalization notes

Two statement discrepancies in `arXiv:2306.11331v1` are addressed here:
1. Corollary 1 states $\log \lambda_0 < \log n + 1/n^2$, which is false
   at $n = 3$ (`erratum_cor_root_logs_counterexample`) and is repaired to $\log n + 2/n^2$ in
   `cor_root_logs_repaired`.
2. Siegel's identity (`\eqref{eq: Siegel}`) prints $\alpha_l$ in place of $\beta_l$ in its middle
   term; `eq_siegel` formalizes the standard identity with $\beta_l$.
-/

public section

namespace Papers.arxiv_2306_11331

open Polynomial

/-! ### 1. Core Definitions: Shanks's Simplest Cubic and Twisted Thue Forms -/

/-- Shanks's simplest cubic polynomial `X ^ 3 - (n - 1) * X ^ 2 - (n + 2) * X - 1` over `ℤ`. -/
noncomputable def fPoly (n : ℤ) : ℤ[X] :=
  PaperLib.Polynomial.simplestCubic n

/-- Defining formula for `fPoly`. -/
theorem fPoly_def (n : ℤ) : fPoly n = PaperLib.Polynomial.simplestCubic n := by
  rfl

/-- Evaluation of `fPoly n` mapped into any commutative ring `R`. -/
theorem fPoly_eval (n : ℤ) {R : Type*} [CommRing R] (x : R) :
    ((fPoly n).map (Int.castRingHom R)).eval x =
      x ^ 3 - (n - 1 : R) * x ^ 2 - (n + 2 : R) * x - 1 :=
  PaperLib.Polynomial.simplestCubic_eval n x

/-- Largest real root `λ₀(n)` of `fPoly n` for `n ≥ 2`. -/
noncomputable def root₀ (n : ℤ) : ℝ :=
  PaperLib.NumberField.simplestCubicRoot₀ n

/-- Defining formula for `root₀`. -/
theorem root₀_def (n : ℤ) : root₀ n = PaperLib.NumberField.simplestCubicRoot₀ n := by
  rfl

/-- Middle real root `λ₁(n) = -1 / (λ₀(n) + 1)` of `fPoly n` for `n ≥ 2`. -/
noncomputable def root₁ (n : ℤ) : ℝ :=
  PaperLib.NumberField.simplestCubicRoot₁ n

/-- Defining formula for `root₁`. -/
theorem root₁_def (n : ℤ) : root₁ n = PaperLib.NumberField.simplestCubicRoot₁ n := by
  rfl

/-- Smallest real root `λ₂(n) = -(λ₀(n) + 1) / λ₀(n)` of `fPoly n` for `n ≥ 2`. -/
noncomputable def root₂ (n : ℤ) : ℝ :=
  PaperLib.NumberField.simplestCubicRoot₂ n

/-- Defining formula for `root₂`. -/
theorem root₂_def (n : ℤ) : root₂ n = PaperLib.NumberField.simplestCubicRoot₂ n := by
  rfl

/-- Positivity of the largest root `root₀ n` for `n ≥ 2`. -/
theorem root₀_pos {n : ℤ} (hn : 2 ≤ n) : 0 < root₀ n := by
  rw [root₀_def]
  exact PaperLib.NumberField.simplestCubicRoot₀_pos hn

/-- Negativity of the middle root `root₁ n` for `n ≥ 2`. -/
theorem root₁_neg {n : ℤ} (hn : 2 ≤ n) : root₁ n < 0 := by
  rw [root₁_def]
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := PaperLib.NumberField.simplestCubicRoot₁_lt hn
  have h2 : -1 / ((n : ℝ) + 2) < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos (one_div_pos.mpr hn0)
  exact h1.trans h2

/-- Strict upper bound `root₂ n < -1` on the smallest root for `n ≥ 2`. -/
theorem root₂_lt_neg_one {n : ℤ} (hn : 2 ≤ n) : root₂ n < -1 := by
  rw [root₂_def]
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := PaperLib.NumberField.simplestCubicRoot₂_lt hn
  have h2 : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hn0
  linarith

/-- Vieta product `root₀ n * root₁ n * root₂ n = 1` for `n ≥ 2`. -/
theorem root_prod_eq_one {n : ℤ} (hn : 2 ≤ n) :
    root₀ n * root₁ n * root₂ n = 1 := by
  rw [root₀_def, root₁_def, root₂_def]
  exact PaperLib.NumberField.simplestCubicRoot_prod_eq_one hn

/-- Logarithmic norm relation `log (root₀ n) + log |root₁ n| + log |root₂ n| = 0` for `n ≥ 2`. -/
theorem log_abs_root_sum_eq_zero {n : ℤ} (hn : 2 ≤ n) :
    Real.log (root₀ n) + Real.log |root₁ n| + Real.log |root₂ n| = 0 := by
  rw [root₀_def, root₁_def, root₂_def]
  exact PaperLib.NumberField.log_abs_simplestCubicRoot_sum_eq_zero hn

/-- The twisted cubic Thue form
`F(X, Y; n, s, t) = (X - λ₀^s λ₁^t Y)(X - λ₁^s λ₂^t Y)(X - λ₂^s λ₀^t Y)` over `ℝ`. -/
noncomputable def twistedThueForm (n s t x y : ℤ) : ℝ :=
  ((x : ℝ) - (root₀ n) ^ s * (root₁ n) ^ t * (y : ℝ)) *
    ((x : ℝ) - (root₁ n) ^ s * (root₂ n) ^ t * (y : ℝ)) *
    ((x : ℝ) - (root₂ n) ^ s * (root₀ n) ^ t * (y : ℝ))

/-- Defining formula for `twistedThueForm`. -/
theorem twistedThueForm_def (n s t x y : ℤ) :
    twistedThueForm n s t x y =
      ((x : ℝ) - (root₀ n) ^ s * (root₁ n) ^ t * (y : ℝ)) *
        ((x : ℝ) - (root₁ n) ^ s * (root₂ n) ^ t * (y : ℝ)) *
        ((x : ℝ) - (root₂ n) ^ s * (root₀ n) ^ t * (y : ℝ)) := by
  rfl

/-- Conjugate twisted algebraic numbers `α₀ = λ₀^s λ₁^t`, `α₁ = λ₁^s λ₂^t`,
`α₂ = λ₂^s λ₀^t`. -/
noncomputable def alpha (n s t : ℤ) (i : Fin 3) : ℝ :=
  ![(root₀ n) ^ s * (root₁ n) ^ t,
    (root₁ n) ^ s * (root₂ n) ^ t,
    (root₂ n) ^ s * (root₀ n) ^ t] i

@[simp]
theorem alpha_zero (n s t : ℤ) :
    alpha n s t 0 = (root₀ n) ^ s * (root₁ n) ^ t := by
  rfl

@[simp]
theorem alpha_one (n s t : ℤ) :
    alpha n s t 1 = (root₁ n) ^ s * (root₂ n) ^ t := by
  rfl

@[simp]
theorem alpha_two (n s t : ℤ) :
    alpha n s t 2 = (root₂ n) ^ s * (root₀ n) ^ t := by
  rfl

private lemma root₀_ne_zero {n : ℤ} (hn : 2 ≤ n) : root₀ n ≠ 0 :=
  (root₀_pos hn).ne'

private lemma root₁_ne_zero {n : ℤ} (hn : 2 ≤ n) : root₁ n ≠ 0 :=
  (root₁_neg hn).ne

private lemma root₂_ne_zero {n : ℤ} (hn : 2 ≤ n) : root₂ n ≠ 0 :=
  ((root₂_lt_neg_one hn).trans (by norm_num)).ne

@[simp]
theorem alpha_ne_zero {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) (i : Fin 3) :
    alpha n s t i ≠ 0 := by
  fin_cases i
  · exact mul_ne_zero (zpow_ne_zero _ (root₀_ne_zero hn)) (zpow_ne_zero _ (root₁_ne_zero hn))
  · exact mul_ne_zero (zpow_ne_zero _ (root₁_ne_zero hn)) (zpow_ne_zero _ (root₂_ne_zero hn))
  · exact mul_ne_zero (zpow_ne_zero _ (root₂_ne_zero hn)) (zpow_ne_zero _ (root₀_ne_zero hn))

@[simp]
theorem alpha_prod_eq_one {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) :
    ∏ i : Fin 3, alpha n s t i = 1 := by
  rw [Fin.prod_univ_three]
  simp only [alpha_zero, alpha_one, alpha_two, root₀_def, root₁_def, root₂_def]
  set r₀ := PaperLib.NumberField.simplestCubicRoot₀ n
  set r₁ := PaperLib.NumberField.simplestCubicRoot₁ n
  set r₂ := PaperLib.NumberField.simplestCubicRoot₂ n
  have hprod : r₀ * r₁ * r₂ = 1 := PaperLib.NumberField.simplestCubicRoot_prod_eq_one hn
  calc
    (r₀ ^ s * r₁ ^ t) * (r₁ ^ s * r₂ ^ t) * (r₂ ^ s * r₀ ^ t)
      = (r₀ ^ s * r₁ ^ s * r₂ ^ s) * (r₀ ^ t * r₁ ^ t * r₂ ^ t) := by ring
    _ = (r₀ * r₁ * r₂) ^ s * (r₀ * r₁ * r₂) ^ t := by
        rw [← mul_zpow, ← mul_zpow, ← mul_zpow, ← mul_zpow]
    _ = (1 : ℝ) ^ s * (1 : ℝ) ^ t := by rw [hprod]
    _ = 1 := by simp

/-- Linear forms `β_i = x - α_i y` for `i ∈ {0, 1, 2}`. -/
noncomputable def beta (n s t x y : ℤ) (i : Fin 3) : ℝ :=
  (x : ℝ) - alpha n s t i * (y : ℝ)

/-- Defining formula for `beta`. -/
theorem beta_def (n s t x y : ℤ) (i : Fin 3) :
    beta n s t x y i = (x : ℝ) - alpha n s t i * (y : ℝ) := by
  rfl

/-- Factorization of `twistedThueForm` as the product `∏ i : Fin 3, beta n s t x y i`. -/
theorem twistedThueForm_eq_prod_beta (n s t x y : ℤ) :
    twistedThueForm n s t x y = ∏ i : Fin 3, beta n s t x y i := by
  rw [Fin.prod_univ_three, twistedThueForm_def, beta_def, beta_def, beta_def,
    alpha_zero, alpha_one, alpha_two]

/-! ### 2. Exponent Height `τ` and the Main Condition -/

/-- Exponent height `τ(s, t) = max(|s|, |t|)`. -/
def tau (s t : ℤ) : ℕ :=
  max s.natAbs t.natAbs

/-- Defining formula for `tau`. -/
theorem tau_def (s t : ℤ) : tau s t = max s.natAbs t.natAbs := by
  rfl

/-- Real cast identity `(tau s t : ℝ) = max |(s : ℝ)| |(t : ℝ)|`. -/
theorem cast_tau_eq_max (s t : ℤ) :
    (tau s t : ℝ) = max |(s : ℝ)| |(t : ℝ)| := by
  rw [tau_def, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/-- Main condition on `(ε, s, t)`:
`2 < ε * max |s| |t|` and `ε * max |s| |t| < min |2s - t| (min |2t - s| |s + t|)`. -/
def MainCondition (ε : ℝ) (s t : ℤ) : Prop :=
  (2 : ℝ) < ε * max |(s : ℝ)| |(t : ℝ)| ∧
    ε * max |(s : ℝ)| |(t : ℝ)| <
      min |(2 * s - t : ℝ)| (min |(2 * t - s : ℝ)| |(s + t : ℝ)|)

/-- Defining equivalence for `MainCondition`. -/
theorem mainCondition_def (ε : ℝ) (s t : ℤ) :
    MainCondition ε s t ↔
      (2 : ℝ) < ε * max |(s : ℝ)| |(t : ℝ)| ∧
        ε * max |(s : ℝ)| |(t : ℝ)| <
          min |(2 * s - t : ℝ)| (min |(2 * t - s : ℝ)| |(s + t : ℝ)|) := by
  rfl

/-- For all real `s, t`, `min |2s - t| (min |2t - s| |s + t|) ≤ max |s| |t|`. -/
theorem min_linear_le_max_abs (s t : ℝ) :
    min |2 * s - t| (min |2 * t - s| |s + t|) ≤ max |s| |t| := by
  rw [min_le_iff, min_le_iff]
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rcases le_total t s with hts | hst
    · have hle : |2 * t - s| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inr (Or.inl (hle.trans ((le_abs_self s).trans (le_max_left _ _))))
    · have hle : |2 * s - t| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inl (hle.trans ((le_abs_self t).trans (le_max_right _ _)))
  · rcases le_total (-t) s with hts | hst
    · have hle : |s + t| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inr (Or.inr (hle.trans ((le_abs_self s).trans (le_max_left _ _))))
    · have hle : |s + t| ≤ -t := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inr (Or.inr (hle.trans ((neg_le_abs t).trans (le_max_right _ _))))
  · rcases le_total t (-s) with hts | hst
    · have hle : |s + t| ≤ -s := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inr (Or.inr (hle.trans ((neg_le_abs s).trans (le_max_left _ _))))
    · have hle : |s + t| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inr (Or.inr (hle.trans ((le_abs_self t).trans (le_max_right _ _))))
  · rcases le_total s t with hst | hts
    · have hle : |2 * t - s| ≤ -s := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inr (Or.inl (hle.trans ((neg_le_abs s).trans (le_max_left _ _))))
    · have hle : |2 * s - t| ≤ -t := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Or.inl (hle.trans ((neg_le_abs t).trans (le_max_right _ _)))

/-- Any `(ε, s, t)` satisfying `MainCondition ε s t` has `ε < 1`. -/
theorem eps_lt_one_of_mainCondition {ε : ℝ} {s t : ℤ} (h : MainCondition ε s t) :
    ε < 1 := by
  rw [mainCondition_def] at h
  obtain ⟨h1, h2⟩ := h
  set M : ℝ := max |(s : ℝ)| |(t : ℝ)|
  have hmin : min |(2 * s - t : ℝ)| (min |(2 * t - s : ℝ)| |(s + t : ℝ)|) ≤ M :=
    min_linear_le_max_abs (s : ℝ) (t : ℝ)
  have hM_gt : 2 < M := by linarith
  have hM_pos : 0 < M := by linarith
  have hεM : ε * M < 1 * M := by linarith
  exact lt_of_mul_lt_mul_right hεM hM_pos.le

/-- If `0 < ε` and `MainCondition ε s t`, then `3 ≤ tau s t`. -/
theorem three_le_tau_of_mainCondition {ε : ℝ} (hε : 0 < ε) {s t : ℤ}
    (h : MainCondition ε s t) :
    3 ≤ tau s t := by
  have hε1 : ε < 1 := eps_lt_one_of_mainCondition h
  rw [mainCondition_def, ← cast_tau_eq_max] at h
  have h2 : (2 : ℝ) < ε * (tau s t : ℝ) := h.1
  have hτ_pos : (0 : ℝ) < (tau s t : ℝ) := by
    by_contra hle
    push Not at hle
    have : ε * (tau s t : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le hle
    linarith
  have hlt : (2 : ℝ) < (tau s t : ℝ) := by nlinarith
  have hnat : 2 < tau s t := by exact_mod_cast hlt
  omega

/-- For any `ε > 0`, there exists `δ > 0` such that `1 + δ ≤ (ε / 2) * tau s t` whenever
`MainCondition ε s t` holds. -/
theorem eps_mul_tau_ge_one_add_delta {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s t : ℤ}, MainCondition ε s t → 1 + δ ≤ (ε / 2) * (tau s t : ℝ) := by
  set N : ℕ := Nat.floor (2 / ε) + 1
  have h2ε_pos : 0 < 2 / ε := div_pos zero_lt_two hε
  have hN_gt : 2 / ε < (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (2 / ε)
  refine ⟨(ε / 2) * (N : ℝ) - 1, ?_, fun {s t} h ↦ ?_⟩
  · have hmul : 2 < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN_gt]
    linarith
  · rw [mainCondition_def, ← cast_tau_eq_max] at h
    have hτ_gt : 2 / ε < (tau s t : ℝ) := (div_lt_iff₀ hε).mpr (by linarith [h.1])
    have hfloor_lt : Nat.floor (2 / ε) < tau s t :=
      (Nat.floor_lt h2ε_pos.le).mpr hτ_gt
    have hN_le : (N : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast hfloor_lt
    have hle : (ε / 2) * (N : ℝ) ≤ (ε / 2) * (tau s t : ℝ) :=
      mul_le_mul_of_nonneg_left hN_le (by positivity)
    linarith

/-! ### 3. Root Enclosures, Logarithmic Bounds, and Counterexample -/

/-- Rational enclosures and cyclic Möbius identities for the roots `λ₀, λ₁, λ₂` of `fPoly n`
when `n ≥ 3`. -/
theorem lem_root_approx {n : ℤ} (hn : 3 ≤ n) :
    ((n : ℝ) + 1 / (n : ℝ) < root₀ n ∧ root₀ n < (n : ℝ) + 2 / (n : ℝ)) ∧
    (-1 / ((n : ℝ) + 1) < root₁ n ∧ root₁ n = -1 / (root₀ n + 1) ∧
      root₁ n < -1 / ((n : ℝ) + 2)) ∧
    (-1 - 1 / (n : ℝ) < root₂ n ∧ root₂ n = -(root₀ n + 1) / root₀ n ∧
      root₂ n < -1 - 1 / ((n : ℝ) + 1)) := by
  have hn2 : 2 ≤ n := by omega
  rw [root₀_def, root₁_def, root₂_def]
  exact ⟨⟨PaperLib.NumberField.simplestCubicRoot₀_gt hn2,
      PaperLib.NumberField.simplestCubicRoot₀_lt hn2⟩,
    ⟨PaperLib.NumberField.simplestCubicRoot₁_gt hn2, PaperLib.NumberField.simplestCubicRoot₁_def n,
      PaperLib.NumberField.simplestCubicRoot₁_lt hn2⟩,
    ⟨PaperLib.NumberField.simplestCubicRoot₂_gt hn2, PaperLib.NumberField.simplestCubicRoot₂_def n,
      PaperLib.NumberField.simplestCubicRoot₂_lt hn2⟩⟩

/-- Repaired logarithmic bounds for the roots `λ₀, λ₁, λ₂` of `fPoly n` when `n ≥ 3` (replacing
the invalid `1 / n^2` upper bound on `log λ₀` with `2 / n^2`). -/
theorem cor_root_logs_repaired {n : ℤ} (hn : 3 ≤ n) :
    (Real.log (n : ℝ) < Real.log (root₀ n) ∧
      Real.log (root₀ n) < Real.log (n : ℝ) + 2 / (n : ℝ) ^ 2) ∧
    (-Real.log (n : ℝ) - 2 / (n : ℝ) < Real.log |root₁ n| ∧
      Real.log |root₁ n| < -Real.log (n : ℝ) - 1 / (2 * (n : ℝ))) ∧
    (1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 < Real.log |root₂ n| ∧
      Real.log |root₂ n| < 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  rw [root₀_def, root₁_def, root₂_def]
  exact ⟨⟨PaperLib.NumberField.log_simplestCubicRoot₀_gt hn2,
      PaperLib.NumberField.log_simplestCubicRoot₀_lt hn2⟩,
    ⟨PaperLib.NumberField.log_abs_simplestCubicRoot₁_gt hn2,
      PaperLib.NumberField.log_abs_simplestCubicRoot₁_lt hn2⟩,
    ⟨PaperLib.NumberField.log_abs_simplestCubicRoot₂_gt hn2,
      PaperLib.NumberField.log_abs_simplestCubicRoot₂_lt hn2⟩⟩

/-- Counterexample at `n = 3` disproving the literal upper bound
`Real.log n + 1 / (n : ℝ) ^ 2` on `Real.log (root₀ n)`. -/
theorem erratum_cor_root_logs_counterexample :
    Real.log (3 : ℝ) + 1 / (3 : ℝ) ^ 2 < Real.log (root₀ 3) := by
  have hn3 : (2 : ℤ) ≤ 3 := by omega
  have hfactor := PaperLib.NumberField.simplestCubic_map_eq_prod hn3
  have hev_prod :
      ((fPoly 3).map (Int.castRingHom ℝ)).eval (17 / 5 : ℝ) =
        ((17 / 5 : ℝ) - root₀ 3) * ((17 / 5 : ℝ) - root₁ 3) * ((17 / 5 : ℝ) - root₂ 3) := by
    rw [fPoly_def, hfactor, root₀_def, root₁_def, root₂_def]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hev_val :
      ((fPoly 3).map (Int.castRingHom ℝ)).eval (17 / 5 : ℝ) = -227 / 125 := by
    rw [fPoly_eval]
    norm_num
  have hr1_lt : root₁ 3 < -1 / 5 := by
    rw [root₁_def]
    have h := PaperLib.NumberField.simplestCubicRoot₁_lt hn3
    norm_num at h ⊢
    exact h
  have hr2_lt : root₂ 3 < -5 / 4 := by
    rw [root₂_def]
    have h := PaperLib.NumberField.simplestCubicRoot₂_lt hn3
    norm_num at h ⊢
    exact h
  have h17_5_lt : (17 / 5 : ℝ) < root₀ 3 := by
    have hpos1 : 0 < (17 / 5 : ℝ) - root₁ 3 := by linarith
    have hpos2 : 0 < (17 / 5 : ℝ) - root₂ 3 := by linarith
    have hneg : ((17 / 5 : ℝ) - root₀ 3) * ((17 / 5 : ℝ) - root₁ 3) *
        ((17 / 5 : ℝ) - root₂ 3) < 0 := by
      linarith
    have hpos12 : 0 < ((17 / 5 : ℝ) - root₁ 3) * ((17 / 5 : ℝ) - root₂ 3) :=
      mul_pos hpos1 hpos2
    have hmul_eq : ((17 / 5 : ℝ) - root₀ 3) * ((17 / 5 : ℝ) - root₁ 3) *
        ((17 / 5 : ℝ) - root₂ 3) =
        ((17 / 5 : ℝ) - root₀ 3) * (((17 / 5 : ℝ) - root₁ 3) * ((17 / 5 : ℝ) - root₂ 3)) := by
      ring
    rw [hmul_eq] at hneg
    have hlt0 : (17 / 5 : ℝ) - root₀ 3 < 0 := neg_of_mul_neg_left hneg hpos12.le
    linarith
  have hexp_bound : Real.exp (1 / 9 : ℝ) ≤ 1 + 1 / 9 + 1 / 108 := by
    have hb := Real.exp_bound (x := (1 / 9 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have habs : |(1 / 9 : ℝ)| = 1 / 9 := by norm_num
    rw [habs] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    linarith
  have hexp_lt : Real.exp (Real.log (3 : ℝ) + 1 / (3 : ℝ) ^ 2) < root₀ 3 := by
    have hpow : (1 / (3 : ℝ) ^ 2) = 1 / 9 := by norm_num
    rw [Real.exp_add, Real.exp_log (by norm_num), hpow]
    linarith
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp_lt

/-!
### 4. Baker–Wüstholz Linear Forms, Product Bound, Logarithmic Quotients, and Siegel's Identity
-/

/-- Quantitative Baker–Wüstholz lower bound for nonvanishing linear forms in real logarithms of
positive algebraic numbers, using the Baker–Wüstholz modified height with `1 / D` floor. -/
theorem prop_baWh {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    {t : ℕ} (ht : 1 ≤ t) (γ : Fin t → K) (hγ : ∀ i, 0 < σ (γ i)) (b : Fin t → ℤ)
    (hΛ : (∑ i, (b i : ℝ) * Real.log (σ (γ i))) ≠ 0)
    (B : ℝ) (hB : max (3 : ℝ) ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ B)
    (h : Fin t → ℝ)
    (hh : ∀ i, max (NumberField.absLogHeight₁ (γ i))
      (max (|Real.log (σ (γ i))| / (Module.finrank ℚ K : ℝ))
        (1 / (Module.finrank ℚ K : ℝ))) ≤ h i) :
    -(NumberField.bakerWustholzConst t (Module.finrank ℚ K) *
        (∏ i, h i) * Real.log B) ≤
      Real.log |∑ i, (b i : ℝ) * Real.log (σ (γ i))| := by
  have hBW := Real.bakerWustholz_linearForm_log σ ht γ hγ b hΛ
  set σ' : K →+* ℂ := Complex.ofRealHom.comp σ
  have hH_le : ∀ i, NumberField.bakerModifiedHeight σ' (γ i) ≤ h i := by
    intro i
    rw [NumberField.bakerModifiedHeight_def]
    have hlog_eq : Complex.log (σ' (γ i)) = (Real.log (σ (γ i)) : ℂ) := by
      change Complex.log ((σ (γ i) : ℝ) : ℂ) = _
      exact (Complex.ofReal_log (hγ i).le).symm
    rw [hlog_eq, Complex.norm_real, Real.norm_eq_abs]
    exact hh i
  have hprod_le :
      ∏ i, NumberField.bakerModifiedHeight σ' (γ i) ≤ ∏ i, h i :=
    Finset.prod_le_prod₀
      (fun i _ ↦ NumberField.bakerModifiedHeight_nonneg σ' (γ i))
      (fun i _ ↦ hH_le i)
  have hprod_nonneg : 0 ≤ ∏ i, NumberField.bakerModifiedHeight σ' (γ i) :=
    Finset.prod_nonneg fun i _ ↦ NumberField.bakerModifiedHeight_nonneg σ' (γ i)
  have hB_le : NumberField.bakerCoeffBound b ≤ B := by
    rw [NumberField.bakerCoeffBound_def]
    have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (max_le_max hexp3 le_rfl).trans hB
  have hlogB_le : Real.log (NumberField.bakerCoeffBound b) ≤ Real.log B :=
    Real.log_le_log (NumberField.bakerCoeffBound_pos b) hB_le
  have hlogB_nonneg : 0 ≤ Real.log (NumberField.bakerCoeffBound b) :=
    zero_le_one.trans (NumberField.one_le_log_bakerCoeffBound b)
  have hC_nonneg : 0 ≤ NumberField.bakerWustholzConst t (Module.finrank ℚ K) :=
    NumberField.bakerWustholzConst_nonneg t (Module.finrank ℚ K)
  have hmul1 :
      NumberField.bakerWustholzConst t (Module.finrank ℚ K) *
          (∏ i, NumberField.bakerModifiedHeight σ' (γ i)) ≤
        NumberField.bakerWustholzConst t (Module.finrank ℚ K) * (∏ i, h i) :=
    mul_le_mul_of_nonneg_left hprod_le hC_nonneg
  have hmul2 :
      NumberField.bakerWustholzConst t (Module.finrank ℚ K) *
          (∏ i, NumberField.bakerModifiedHeight σ' (γ i)) *
          Real.log (NumberField.bakerCoeffBound b) ≤
        NumberField.bakerWustholzConst t (Module.finrank ℚ K) * (∏ i, h i) * Real.log B :=
    mul_le_mul hmul1 hlogB_le hlogB_nonneg (mul_nonneg hC_nonneg (hprod_nonneg.trans hprod_le))
  linarith

/-- Quantitative Baker–Wüstholz lower bound for nonvanishing linear forms in complex logarithms of
nonzero algebraic numbers under a complex embedding `σ : K →+* ℂ`, using the Baker–Wüstholz
modified height with `1 / D` floor. -/
theorem prop_baWh_complex {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {t : ℕ} (ht : 1 ≤ t) (γ : Fin t → K) (hγ : ∀ i, γ i ≠ 0) (b : Fin t → ℤ)
    (hΛ : NumberField.linearFormLog σ γ b ≠ 0)
    (B : ℝ) (hB : max (3 : ℝ) ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ B)
    (h : Fin t → ℝ)
    (hh : ∀ i, max (NumberField.absLogHeight₁ (γ i))
      (max (‖Complex.log (σ (γ i))‖ / (Module.finrank ℚ K : ℝ))
        (1 / (Module.finrank ℚ K : ℝ))) ≤ h i) :
    -(NumberField.bakerWustholzConst t (Module.finrank ℚ K) *
        (∏ i, h i) * Real.log B) ≤
      Real.log ‖NumberField.linearFormLog σ γ b‖ := by
  have hBW := NumberField.bakerWustholz_linearForm_log σ ht γ hγ b hΛ
  have hH_le : ∀ i, NumberField.bakerModifiedHeight σ (γ i) ≤ h i := by
    intro i
    rw [NumberField.bakerModifiedHeight_def]
    exact hh i
  have hprod_le :
      ∏ i, NumberField.bakerModifiedHeight σ (γ i) ≤ ∏ i, h i :=
    Finset.prod_le_prod₀
      (fun i _ ↦ NumberField.bakerModifiedHeight_nonneg σ (γ i))
      (fun i _ ↦ hH_le i)
  have hprod_nonneg : 0 ≤ ∏ i, NumberField.bakerModifiedHeight σ (γ i) :=
    Finset.prod_nonneg fun i _ ↦ NumberField.bakerModifiedHeight_nonneg σ (γ i)
  have hB_le : NumberField.bakerCoeffBound b ≤ B := by
    rw [NumberField.bakerCoeffBound_def]
    have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (max_le_max hexp3 le_rfl).trans hB
  have hlogB_le : Real.log (NumberField.bakerCoeffBound b) ≤ Real.log B :=
    Real.log_le_log (NumberField.bakerCoeffBound_pos b) hB_le
  have hlogB_nonneg : 0 ≤ Real.log (NumberField.bakerCoeffBound b) :=
    zero_le_one.trans (NumberField.one_le_log_bakerCoeffBound b)
  have hC_nonneg : 0 ≤ NumberField.bakerWustholzConst t (Module.finrank ℚ K) :=
    NumberField.bakerWustholzConst_nonneg t (Module.finrank ℚ K)
  have hmul1 :
      NumberField.bakerWustholzConst t (Module.finrank ℚ K) *
          (∏ i, NumberField.bakerModifiedHeight σ (γ i)) ≤
        NumberField.bakerWustholzConst t (Module.finrank ℚ K) * (∏ i, h i) :=
    mul_le_mul_of_nonneg_left hprod_le hC_nonneg
  have hmul2 :
      NumberField.bakerWustholzConst t (Module.finrank ℚ K) *
          (∏ i, NumberField.bakerModifiedHeight σ (γ i)) *
          Real.log (NumberField.bakerCoeffBound b) ≤
        NumberField.bakerWustholzConst t (Module.finrank ℚ K) * (∏ i, h i) * Real.log B :=
    mul_le_mul hmul1 hlogB_le hlogB_nonneg (mul_nonneg hC_nonneg (hprod_nonneg.trans hprod_le))
  linarith

/-- For positive reals `a, b, c` with `a * b * c = 1`, `max a b * max a c ≥ √(max a (max b c))`. -/
theorem lem_prodbymax {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a * b * c = 1) :
    Real.sqrt (max a (max b c)) ≤ max a b * max a c := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hab : a * b ≤ max a b * max a c := by
    rw [mul_comm (max a b)]
    exact mul_le_mul (le_max_left a c) (le_max_right a b) hb.le
      (ha.le.trans (le_max_left a c))
  have hac : a * c ≤ max a b * max a c :=
    mul_le_mul (le_max_left a b) (le_max_right a c) hc.le (by positivity)
  have hbc : b * c ≤ max a b * max a c :=
    mul_le_mul (le_max_right a b) (le_max_right a c) hc.le (by positivity)
  have ha_le : a ≤ (max a b * max a c) ^ 2 := by
    calc
      a = a * (a * b * c) := by rw [habc, mul_one]
      _ = (a * b) * (a * c) := by ring
      _ ≤ (max a b * max a c) * (max a b * max a c) :=
        mul_le_mul hab hac (by positivity) (by positivity)
      _ = (max a b * max a c) ^ 2 := (sq _).symm
  have hb_le : b ≤ (max a b * max a c) ^ 2 := by
    calc
      b = b * (a * b * c) := by rw [habc, mul_one]
      _ = (a * b) * (b * c) := by ring
      _ ≤ (max a b * max a c) * (max a b * max a c) :=
        mul_le_mul hab hbc (by positivity) (by positivity)
      _ = (max a b * max a c) ^ 2 := (sq _).symm
  have hc_le : c ≤ (max a b * max a c) ^ 2 := by
    calc
      c = c * (a * b * c) := by rw [habc, mul_one]
      _ = (a * c) * (b * c) := by ring
      _ ≤ (max a b * max a c) * (max a b * max a c) :=
        mul_le_mul hac hbc (by positivity) (by positivity)
      _ = (max a b * max a c) ^ 2 := (sq _).symm
  exact max_le ha_le (max_le hb_le hc_le)

private lemma log_abs_alpha_components {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) :
    Real.log |alpha n s t 0| =
      ((s : ℝ) - (t : ℝ)) * Real.log (root₀ n) - (t : ℝ) * Real.log |root₂ n| ∧
    Real.log |alpha n s t 1| =
      -(s : ℝ) * Real.log (root₀ n) + ((t : ℝ) - (s : ℝ)) * Real.log |root₂ n| ∧
    Real.log |alpha n s t 2| =
      (t : ℝ) * Real.log (root₀ n) + (s : ℝ) * Real.log |root₂ n| := by
  have hr0_pos : 0 < root₀ n := root₀_pos hn
  have hr0_ne : root₀ n ≠ 0 := hr0_pos.ne'
  have hr1_ne : root₁ n ≠ 0 := root₁_ne_zero hn
  have hr2_ne : root₂ n ≠ 0 := root₂_ne_zero hn
  have hsum : Real.log (root₀ n) + Real.log |root₁ n| + Real.log |root₂ n| = 0 :=
    log_abs_root_sum_eq_zero hn
  have hlog0 : Real.log |root₀ n| = Real.log (root₀ n) := by
    rw [abs_of_pos hr0_pos]
  have hlog1 : Real.log |root₁ n| = -Real.log (root₀ n) - Real.log |root₂ n| := by
    linarith
  have hpow_log : ∀ (x : ℝ) (k : ℤ), Real.log |x ^ k| = (k : ℝ) * Real.log |x| :=
    fun x k ↦ by rw [abs_zpow, Real.log_zpow]
  refine ⟨?_, ?_, ?_⟩
  · rw [alpha_zero, abs_mul,
      Real.log_mul (abs_ne_zero.mpr (zpow_ne_zero _ hr0_ne))
        (abs_ne_zero.mpr (zpow_ne_zero _ hr1_ne)),
      hpow_log _ s, hpow_log _ t, hlog0, hlog1]
    ring
  · rw [alpha_one, abs_mul,
      Real.log_mul (abs_ne_zero.mpr (zpow_ne_zero _ hr1_ne))
        (abs_ne_zero.mpr (zpow_ne_zero _ hr2_ne)),
      hpow_log _ s, hpow_log _ t, hlog1]
    ring
  · rw [alpha_two, abs_mul,
      Real.log_mul (abs_ne_zero.mpr (zpow_ne_zero _ hr2_ne))
        (abs_ne_zero.mpr (zpow_ne_zero _ hr0_ne)),
      hpow_log _ s, hpow_log _ t, hlog0]
    ring

/-- Logarithmic magnitude of `alpha n s t 0` in terms of `log (root₀ n)` and `log |root₂ n|`. -/
theorem log_abs_alpha_zero {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) :
    Real.log |alpha n s t 0| =
      ((s : ℝ) - (t : ℝ)) * Real.log (root₀ n) - (t : ℝ) * Real.log |root₂ n| :=
  (log_abs_alpha_components hn s t).1

/-- Logarithmic magnitude of `alpha n s t 1` in terms of `log (root₀ n)` and `log |root₂ n|`. -/
theorem log_abs_alpha_one {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) :
    Real.log |alpha n s t 1| =
      -(s : ℝ) * Real.log (root₀ n) + ((t : ℝ) - (s : ℝ)) * Real.log |root₂ n| :=
  (log_abs_alpha_components hn s t).2.1

/-- Logarithmic magnitude of `alpha n s t 2` in terms of `log (root₀ n)` and `log |root₂ n|`. -/
theorem log_abs_alpha_two {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) :
    Real.log |alpha n s t 2| =
      (t : ℝ) * Real.log (root₀ n) + (s : ℝ) * Real.log |root₂ n| :=
  (log_abs_alpha_components hn s t).2.2

/-- Exact logarithmic quotient identities for `|α₀ / α₁|`, `|α₀ / α₂|`, and `|α₂ / α₁|`. -/
theorem eq_logalphaquotient {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) :
    Real.log |alpha n s t 0 / alpha n s t 1| =
      (2 * (s : ℝ) - (t : ℝ)) * Real.log (root₀ n) -
        (2 * (t : ℝ) - (s : ℝ)) * Real.log |root₂ n| ∧
    Real.log |alpha n s t 0 / alpha n s t 2| =
      ((s : ℝ) - 2 * (t : ℝ)) * Real.log (root₀ n) -
        ((s : ℝ) + (t : ℝ)) * Real.log |root₂ n| ∧
    Real.log |alpha n s t 2 / alpha n s t 1| =
      ((s : ℝ) + (t : ℝ)) * Real.log (root₀ n) -
        ((t : ℝ) - 2 * (s : ℝ)) * Real.log |root₂ n| := by
  have h0 := log_abs_alpha_zero hn s t
  have h1 := log_abs_alpha_one hn s t
  have h2 := log_abs_alpha_two hn s t
  have ha0 : |alpha n s t 0| ≠ 0 := abs_ne_zero.mpr (alpha_ne_zero hn s t 0)
  have ha1 : |alpha n s t 1| ≠ 0 := abs_ne_zero.mpr (alpha_ne_zero hn s t 1)
  have ha2 : |alpha n s t 2| ≠ 0 := abs_ne_zero.mpr (alpha_ne_zero hn s t 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, Real.log_div ha0 ha1, h0, h1]
    ring
  · rw [abs_div, Real.log_div ha0 ha2, h0, h2]
    ring
  · rw [abs_div, Real.log_div ha2 ha1, h2, h1]
    ring

/-- Siegel's identity relating the three linear forms `β_j, β_k, β_l` and roots `α_j, α_k, α_l`. -/
theorem eq_siegel (n s t x y : ℤ) (j k l : Fin 3) :
    beta n s t x y j * (alpha n s t k - alpha n s t l) +
      beta n s t x y l * (alpha n s t j - alpha n s t k) +
      beta n s t x y k * (alpha n s t l - alpha n s t j) = 0 := by
  simp only [beta_def]
  ring

/-- Expanded product factorization `twistedThueForm n s t x y = β₀ * β₁ * β₂`. -/
theorem twistedThueForm_eq_mul_beta (n s t x y : ℤ) :
    twistedThueForm n s t x y =
      beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2 := by
  rw [twistedThueForm_eq_prod_beta, Fin.prod_univ_three]

/-! ### 5. Concrete Intended-Domain Witnesses -/

/-- Intended-domain witness showing that `|twistedThueForm n s t x y| = 1` is inhabited at
`(n, s, t, x, y) = (3, 1, 1, 1, 0)`. -/
theorem witness_thue_solution :
    |twistedThueForm 3 1 1 1 0| = 1 := by
  rw [twistedThueForm_def]
  norm_num

/-- Intended-domain witness showing that `n ≥ 3`, `s ≠ 0`, `t ≠ 0`, and `MainCondition ε s t`
are jointly inhabited at `(ε, n, s, t) = (1 / 5, 3, 7, 11)`. -/
theorem witness_mainCondition :
    (3 : ℤ) ≤ 3 ∧ (7 : ℤ) ≠ 0 ∧ (11 : ℤ) ≠ 0 ∧ MainCondition (1 / 5 : ℝ) 7 11 := by
  rw [mainCondition_def]
  norm_num

end Papers.arxiv_2306_11331

end
