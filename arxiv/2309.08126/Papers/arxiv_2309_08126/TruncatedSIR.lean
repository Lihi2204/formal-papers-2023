module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.PathwiseCalculus
public import PaperLib.Probability.StochasticCalculus.LipschitzSDE

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Globally Lipschitz Truncations, Generator Bounds, and Gronwall Estimate

This module provides the analytical building blocks for Section 2.1 of Li and Xiao
(`arXiv:2309.08126v1`, Theorem 2.1):
1. Globally Lipschitz, uniformly bounded box truncations `truncDrift` and `truncDiff` of the
   stochastic SIR drift and diffusion coefficients, agreeing with `sirDrift` and `sirDiff` on the
   expanding boxes `Γ_k = (1/k, k)³` (`gammaBox3 k`).
2. The generator `lyapunovGenerator` of the reciprocal Lyapunov function
   `V(S, I, R) = 1 / S + 1 / I + 1 / R` and its linear upper bound `LV ≤ C V` on `(0, B₀]³`.
3. The integral Gronwall inequality `gronwall_integral_le` used to bound the stopped expectation
   `𝔼[V(S(T ∧ τ_k), I(T ∧ τ_k), R(T ∧ τ_k))] ≤ V(S₀, I₀, R₀) e^{C T}`.

## Main declarations

* `Papers.arxiv_2309_08126.truncDrift`, `Papers.arxiv_2309_08126.truncDiff`,
  `Papers.arxiv_2309_08126.isLipschitzBoundSDECoeff_trunc`.
* `Papers.arxiv_2309_08126.sirDrift`, `Papers.arxiv_2309_08126.sirDiff`,
  `Papers.arxiv_2309_08126.gammaBox3`, `Papers.arxiv_2309_08126.trunc_eqOn_gammaBox3`.
* `Papers.arxiv_2309_08126.lyapunovGenerator`, `Papers.arxiv_2309_08126.lyapunovGenerator_le`,
  `Papers.arxiv_2309_08126.gronwall_integral_le`.

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`):
  * Section 2.1, Theorem 2.1, equations `\label{EV}` and
    `\label{gronwall}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2309_08126

/-! ### 1. Globally Lipschitz Bounded Truncations on Expanding Boxes -/

section TruncatedSIR

/-- Symmetric interval clamping `max (-R) (min R x)`. -/
def clampBox (R x : ℝ) : ℝ :=
  max (-R) (min R x)

theorem clampBox_apply (R x : ℝ) : clampBox R x = max (-R) (min R x) := rfl

theorem abs_clampBox_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampBox R x| ≤ R := by
  dsimp [clampBox]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clampBox_sub_le (R x y : ℝ) :
    |clampBox R x - clampBox R y| ≤ |x - y| := by
  dsimp [clampBox]
  have h1 : |min R x - min R y| ≤ |x - y| := by
    rcases le_total R x with hx | hx <;> rcases le_total R y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy, abs_nonneg]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  have h2 : |max (-R) (min R x) - max (-R) (min R y)| ≤ |min R x - min R y| := by
    rcases le_total (-R) (min R x) with hx | hx <;> rcases le_total (-R) (min R y) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hy),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hx, max_eq_left hy, abs_nonneg]
  exact h2.trans h1

theorem clampBox_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampBox R x = x := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  dsimp [clampBox]
  rw [min_eq_right hx2, max_eq_right hx1]

private lemma exp_neg_mul_clampBox_le (p : StochasticSIRParams) {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    Real.exp (-p.α * clampBox R y) ≤ Real.exp (p.α * R) := by
  apply Real.exp_le_exp.mpr
  have hy := (abs_le.mp (abs_clampBox_le hR y)).1
  nlinarith [p.hα]

private lemma exp_sub_exp_le_of_le {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have h1 : ∀ u v : ℝ, u ≤ v → v ≤ M → Real.exp v - Real.exp u ≤ Real.exp M * (v - u) := by
    intro u v huv hvM
    have hlin : (u - v) + 1 ≤ Real.exp (u - v) := Real.add_one_le_exp (u - v)
    have hmul : Real.exp v * ((u - v) + 1) ≤ Real.exp v * Real.exp (u - v) :=
      mul_le_mul_of_nonneg_left hlin (Real.exp_pos v).le
    rw [← Real.exp_add, add_sub_cancel] at hmul
    have hstep : Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hvM) (sub_nonneg.mpr huv))
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h1 a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1 b a hba ha

private lemma abs_exp_neg_mul_clampBox_sub_le (p : StochasticSIRParams) {R : ℝ} (hR : 0 ≤ R)
    (y₁ y₂ : ℝ) :
    |Real.exp (-p.α * clampBox R y₁) - Real.exp (-p.α * clampBox R y₂)| ≤
      p.α * Real.exp (p.α * R) * |y₁ - y₂| := by
  have ha1 : -p.α * clampBox R y₁ ≤ p.α * R := by
    have := (abs_le.mp (abs_clampBox_le hR y₁)).1; nlinarith [p.hα]
  have ha2 : -p.α * clampBox R y₂ ≤ p.α * R := by
    have := (abs_le.mp (abs_clampBox_le hR y₂)).1; nlinarith [p.hα]
  have hstep := exp_sub_exp_le_of_le ha1 ha2
  have habs_eq : |-p.α * clampBox R y₁ - -p.α * clampBox R y₂| =
      p.α * |clampBox R y₁ - clampBox R y₂| := by
    rw [show -p.α * clampBox R y₁ - -p.α * clampBox R y₂ =
      (-p.α) * (clampBox R y₁ - clampBox R y₂) by ring, abs_mul, abs_neg, abs_of_pos p.hα]
  rw [habs_eq] at hstep
  calc
    |Real.exp (-p.α * clampBox R y₁) - Real.exp (-p.α * clampBox R y₂)|
      ≤ Real.exp (p.α * R) * (p.α * |clampBox R y₁ - clampBox R y₂|) := hstep
    _ ≤ Real.exp (p.α * R) * (p.α * |y₁ - y₂|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_clampBox_sub_le R y₁ y₂) p.hα.le) (Real.exp_pos _).le
    _ = p.α * Real.exp (p.α * R) * |y₁ - y₂| := by ring

/-- Clamped nonlinear media-effect incidence term `e^{-α clamp(y)} clamp(x) clamp(y)`. -/
def truncIncidence (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (-p.α * clampBox R (x 1)) * clampBox R (x 0) * clampBox R (x 1)

theorem truncIncidence_apply (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) :
    truncIncidence p R x =
      Real.exp (-p.α * clampBox R (x 1)) * clampBox R (x 0) * clampBox R (x 1) := rfl

/-- Globally Lipschitz, uniformly bounded truncated drift vector field for the SIR system. -/
def truncDrift (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => p.Λ - p.β * truncIncidence p R x - p.μ * clampBox R (x 0)
  | 1 => p.β * truncIncidence p R x - (p.μ + p.γ) * clampBox R (x 1)
  | 2 => p.γ * clampBox R (x 1) - p.μ * clampBox R (x 2)

@[simp, grind =]
theorem truncDrift_zero (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) :
    truncDrift p R x 0 = p.Λ - p.β * truncIncidence p R x - p.μ * clampBox R (x 0) := rfl

@[simp, grind =]
theorem truncDrift_one (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) :
    truncDrift p R x 1 = p.β * truncIncidence p R x - (p.μ + p.γ) * clampBox R (x 1) := rfl

@[simp, grind =]
theorem truncDrift_two (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) :
    truncDrift p R x 2 = p.γ * clampBox R (x 1) - p.μ * clampBox R (x 2) := rfl

/-- Globally Lipschitz, uniformly bounded truncated diffusion vector field for the SIR system. -/
def truncDiff (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -p.σ * truncIncidence p R x
  | 1 => p.σ * truncIncidence p R x
  | 2 => 0

@[simp, grind =]
theorem truncDiff_zero (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) :
    truncDiff p R x 0 = -p.σ * truncIncidence p R x := rfl

@[simp, grind =]
theorem truncDiff_one (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) :
    truncDiff p R x 1 = p.σ * truncIncidence p R x := rfl

@[simp, grind =]
theorem truncDiff_two (p : StochasticSIRParams) (R : ℝ) (x : Fin 3 → ℝ) :
    truncDiff p R x 2 = 0 := rfl

private lemma abs_truncIncidence_le (p : StochasticSIRParams) {R : ℝ} (hR : 0 ≤ R)
    (x : Fin 3 → ℝ) :
    |truncIncidence p R x| ≤ Real.exp (p.α * R) * R ^ 2 := by
  dsimp [truncIncidence]
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := exp_neg_mul_clampBox_le p hR (x 1)
  have h2 := abs_clampBox_le hR (x 0)
  have h3 := abs_clampBox_le hR (x 1)
  calc
    Real.exp (-p.α * clampBox R (x 1)) * |clampBox R (x 0)| * |clampBox R (x 1)|
      ≤ (Real.exp (p.α * R) * R) * R :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le) h3
          (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hR)
    _ = Real.exp (p.α * R) * R ^ 2 := by ring

private lemma abs_truncIncidence_sub_le (p : StochasticSIRParams) {R : ℝ} (hR : 0 ≤ R)
    (x y : Fin 3 → ℝ) :
    |truncIncidence p R x - truncIncidence p R y| ≤
      (p.α * R ^ 2 + 2 * R) * Real.exp (p.α * R) * ∑ j : Fin 3, |x j - y j| := by
  let e1 := Real.exp (-p.α * clampBox R (x 1))
  let e2 := Real.exp (-p.α * clampBox R (y 1))
  let s1 := clampBox R (x 0)
  let s2 := clampBox R (y 0)
  let i1 := clampBox R (x 1)
  let i2 := clampBox R (y 1)
  have he2_le : e2 ≤ Real.exp (p.α * R) := exp_neg_mul_clampBox_le p hR (y 1)
  have hs1_le : |s1| ≤ R := abs_clampBox_le hR (x 0)
  have hs2_le : |s2| ≤ R := abs_clampBox_le hR (y 0)
  have hi1_le : |i1| ≤ R := abs_clampBox_le hR (x 1)
  have hdecomp : truncIncidence p R x - truncIncidence p R y =
      (e1 - e2) * s1 * i1 + e2 * (s1 - s2) * i1 + e2 * s2 * (i1 - i2) := by
    dsimp [truncIncidence, e1, e2, s1, s2, i1, i2]; ring
  rw [hdecomp]
  have hα_nn : 0 ≤ p.α := p.hα.le
  have t1 : |(e1 - e2) * s1 * i1| ≤ p.α * R ^ 2 * Real.exp (p.α * R) * |x 1 - y 1| := by
    rw [abs_mul, abs_mul]
    have h12 : |e1 - e2| * |s1| ≤ p.α * Real.exp (p.α * R) * |x 1 - y 1| * R :=
      mul_le_mul (abs_exp_neg_mul_clampBox_sub_le p hR (x 1) (y 1)) (abs_clampBox_le hR (x 0))
        (abs_nonneg _) (by positivity)
    calc
      |e1 - e2| * |s1| * |i1|
        ≤ (p.α * Real.exp (p.α * R) * |x 1 - y 1| * R) * R :=
          mul_le_mul h12 (abs_clampBox_le hR (x 1)) (abs_nonneg _) (by positivity)
      _ = p.α * R ^ 2 * Real.exp (p.α * R) * |x 1 - y 1| := by ring
  have t2 : |e2 * (s1 - s2) * i1| ≤ R * Real.exp (p.α * R) * |x 0 - y 0| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h12 : e2 * |s1 - s2| ≤ Real.exp (p.α * R) * |x 0 - y 0| :=
      mul_le_mul (exp_neg_mul_clampBox_le p hR (y 1)) (abs_clampBox_sub_le R (x 0) (y 0))
        (abs_nonneg _) (Real.exp_pos _).le
    calc
      e2 * |s1 - s2| * |i1|
        ≤ (Real.exp (p.α * R) * |x 0 - y 0|) * R :=
          mul_le_mul h12 (abs_clampBox_le hR (x 1)) (abs_nonneg _) (by positivity)
      _ = R * Real.exp (p.α * R) * |x 0 - y 0| := by ring
  have t3 : |e2 * s2 * (i1 - i2)| ≤ R * Real.exp (p.α * R) * |x 1 - y 1| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h12 : e2 * |s2| ≤ Real.exp (p.α * R) * R :=
      mul_le_mul (exp_neg_mul_clampBox_le p hR (y 1)) (abs_clampBox_le hR (y 0))
        (abs_nonneg _) (Real.exp_pos _).le
    calc
      e2 * |s2| * |i1 - i2|
        ≤ (Real.exp (p.α * R) * R) * |x 1 - y 1| :=
          mul_le_mul h12 (abs_clampBox_sub_le R (x 1) (y 1)) (abs_nonneg _) (by positivity)
      _ = R * Real.exp (p.α * R) * |x 1 - y 1| := by ring
  have hsum3 : ∑ j : Fin 3, |x j - y j| = |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| :=
    Fin.sum_univ_three _
  have hextra0 : 0 ≤ p.α * R ^ 2 * Real.exp (p.α * R) * |x 0 - y 0| := by positivity
  have hextra1 : 0 ≤ R * Real.exp (p.α * R) * |x 0 - y 0| := by positivity
  have hextra1' : 0 ≤ R * Real.exp (p.α * R) * |x 1 - y 1| := by positivity
  have hextra2 : 0 ≤ (p.α * R ^ 2 + 2 * R) * Real.exp (p.α * R) * |x 2 - y 2| := by positivity
  have hrhs_eq :
      (p.α * R ^ 2 + 2 * R) * Real.exp (p.α * R) * (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2|) =
      (p.α * R ^ 2 * Real.exp (p.α * R) * |x 1 - y 1| +
       R * Real.exp (p.α * R) * |x 0 - y 0| +
       R * Real.exp (p.α * R) * |x 1 - y 1|) +
      (p.α * R ^ 2 * Real.exp (p.α * R) * |x 0 - y 0| +
       R * Real.exp (p.α * R) * |x 0 - y 0| +
       R * Real.exp (p.α * R) * |x 1 - y 1| +
       (p.α * R ^ 2 + 2 * R) * Real.exp (p.α * R) * |x 2 - y 2|) := by ring
  calc
    |(e1 - e2) * s1 * i1 + e2 * (s1 - s2) * i1 + e2 * s2 * (i1 - i2)|
      ≤ |(e1 - e2) * s1 * i1 + e2 * (s1 - s2) * i1| + |e2 * s2 * (i1 - i2)| := abs_add_le _ _
    _ ≤ |(e1 - e2) * s1 * i1| + |e2 * (s1 - s2) * i1| + |e2 * s2 * (i1 - i2)| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ p.α * R ^ 2 * Real.exp (p.α * R) * |x 1 - y 1| +
          R * Real.exp (p.α * R) * |x 0 - y 0| +
          R * Real.exp (p.α * R) * |x 1 - y 1| := by linarith
    _ ≤ (p.α * R ^ 2 + 2 * R) * Real.exp (p.α * R) * (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2|) := by
          rw [hrhs_eq]; linarith
    _ = (p.α * R ^ 2 + 2 * R) * Real.exp (p.α * R) * ∑ j : Fin 3, |x j - y j| := by
          rw [hsum3]

/-- Existence of Lipschitz and uniform bound constants for `(truncDrift p R, truncDiff p R)`. -/
theorem isLipschitzBoundSDECoeff_trunc (p : StochasticSIRParams) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L M : ℝ, IsLipschitzBoundSDECoeff L M (truncDrift p R) (truncDiff p R) := by
  have hΛ := p.hΛ
  have hα := p.hα
  have hβ := p.hβ
  have hμ := p.hμ
  have hγ := p.hγ
  have hσ := p.hσ
  let K_inc := (p.α * R ^ 2 + 2 * R) * Real.exp (p.α * R)
  let B_inc := Real.exp (p.α * R) * R ^ 2
  have hK_nn : 0 ≤ K_inc := by dsimp [K_inc]; positivity
  have hB_nn : 0 ≤ B_inc := by dsimp [B_inc]; positivity
  let L := max p.β p.σ * K_inc + (p.μ + p.γ)
  let M := p.Λ + max p.β p.σ * B_inc + (p.μ + p.γ) * R
  refine ⟨L, M, isLipschitzBoundSDECoeff_iff.mpr
    ⟨by dsimp [L]; positivity, by dsimp [M]; positivity, ?_, ?_, ?_, ?_⟩⟩
  · intro x y i
    have hsum_nn : 0 ≤ ∑ j : Fin 3, |x j - y j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hKS_nn : 0 ≤ K_inc * ∑ j : Fin 3, |x j - y j| := mul_nonneg hK_nn hsum_nn
    have hsum_ge (j : Fin 3) : |x j - y j| ≤ ∑ m : Fin 3, |x m - y m| :=
      Finset.single_le_sum (f := fun m : Fin 3 ↦ |x m - y m|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp [L]
    fin_cases i
    · dsimp [truncDrift]
      have hid : (p.Λ - p.β * truncIncidence p R x - p.μ * clampBox R (x 0)) -
          (p.Λ - p.β * truncIncidence p R y - p.μ * clampBox R (y 0)) =
          (-p.β) * (truncIncidence p R x - truncIncidence p R y) +
            (-p.μ) * (clampBox R (x 0) - clampBox R (y 0)) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_pos p.hβ, abs_mul, abs_neg, abs_of_pos p.hμ]
      have h1 : p.β * |truncIncidence p R x - truncIncidence p R y| ≤
          max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) :=
        (mul_le_mul_of_nonneg_left (abs_truncIncidence_sub_le p hR x y) p.hβ.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hKS_nn)
      have h2 : p.μ * |clampBox R (x 0) - clampBox R (y 0)| ≤
          p.μ * ∑ j : Fin 3, |x j - y j| :=
        mul_le_mul_of_nonneg_left
          ((abs_clampBox_sub_le R (x 0) (y 0)).trans (hsum_ge 0)) p.hμ.le
      have h3 : 0 ≤ p.γ * ∑ j : Fin 3, |x j - y j| := mul_nonneg p.hγ.le hsum_nn
      calc
        p.β * |truncIncidence p R x - truncIncidence p R y| +
            p.μ * |clampBox R (x 0) - clampBox R (y 0)|
          ≤ max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) +
              p.μ * ∑ j : Fin 3, |x j - y j| + p.γ * ∑ j : Fin 3, |x j - y j| := by linarith
        _ = (max p.β p.σ * K_inc + (p.μ + p.γ)) * ∑ j : Fin 3, |x j - y j| := by ring
    · dsimp [truncDrift]
      have hid : (p.β * truncIncidence p R x - (p.μ + p.γ) * clampBox R (x 1)) -
          (p.β * truncIncidence p R y - (p.μ + p.γ) * clampBox R (y 1)) =
          p.β * (truncIncidence p R x - truncIncidence p R y) +
            (-(p.μ + p.γ)) * (clampBox R (x 1) - clampBox R (y 1)) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos p.hβ, abs_mul, abs_neg, abs_of_pos p.add_pos_rates]
      have h1 : p.β * |truncIncidence p R x - truncIncidence p R y| ≤
          max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) :=
        (mul_le_mul_of_nonneg_left (abs_truncIncidence_sub_le p hR x y) p.hβ.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hKS_nn)
      have h2 : (p.μ + p.γ) * |clampBox R (x 1) - clampBox R (y 1)| ≤
          (p.μ + p.γ) * ∑ j : Fin 3, |x j - y j| :=
        mul_le_mul_of_nonneg_left
          ((abs_clampBox_sub_le R (x 1) (y 1)).trans (hsum_ge 1)) p.add_pos_rates.le
      calc
        p.β * |truncIncidence p R x - truncIncidence p R y| +
            (p.μ + p.γ) * |clampBox R (x 1) - clampBox R (y 1)|
          ≤ max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) +
              (p.μ + p.γ) * ∑ j : Fin 3, |x j - y j| := add_le_add h1 h2
        _ = (max p.β p.σ * K_inc + (p.μ + p.γ)) * ∑ j : Fin 3, |x j - y j| := by ring
    · dsimp [truncDrift]
      have hid : (p.γ * clampBox R (x 1) - p.μ * clampBox R (x 2)) -
          (p.γ * clampBox R (y 1) - p.μ * clampBox R (y 2)) =
          p.γ * (clampBox R (x 1) - clampBox R (y 1)) +
            (-p.μ) * (clampBox R (x 2) - clampBox R (y 2)) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos p.hγ, abs_mul, abs_neg, abs_of_pos p.hμ]
      have h1 : p.γ * |clampBox R (x 1) - clampBox R (y 1)| ≤
          p.γ * ∑ j : Fin 3, |x j - y j| :=
        mul_le_mul_of_nonneg_left
          ((abs_clampBox_sub_le R (x 1) (y 1)).trans (hsum_ge 1)) p.hγ.le
      have h2 : p.μ * |clampBox R (x 2) - clampBox R (y 2)| ≤
          p.μ * ∑ j : Fin 3, |x j - y j| :=
        mul_le_mul_of_nonneg_left
          ((abs_clampBox_sub_le R (x 2) (y 2)).trans (hsum_ge 2)) p.hμ.le
      have h3 : 0 ≤ max p.β p.σ * K_inc * ∑ j : Fin 3, |x j - y j| :=
        mul_nonneg (by positivity) hsum_nn
      calc
        p.γ * |clampBox R (x 1) - clampBox R (y 1)| +
            p.μ * |clampBox R (x 2) - clampBox R (y 2)|
          ≤ max p.β p.σ * K_inc * ∑ j : Fin 3, |x j - y j| +
              p.γ * ∑ j : Fin 3, |x j - y j| + p.μ * ∑ j : Fin 3, |x j - y j| := by linarith
        _ = (max p.β p.σ * K_inc + (p.μ + p.γ)) * ∑ j : Fin 3, |x j - y j| := by ring
  · intro x y i
    have hsum_nn : 0 ≤ ∑ j : Fin 3, |x j - y j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hKS_nn : 0 ≤ K_inc * ∑ j : Fin 3, |x j - y j| := mul_nonneg hK_nn hsum_nn
    dsimp [L]
    fin_cases i
    · dsimp [truncDiff]
      rw [show -p.σ * truncIncidence p R x - -p.σ * truncIncidence p R y =
        (-p.σ) * (truncIncidence p R x - truncIncidence p R y) by ring,
        abs_mul, abs_neg, abs_of_pos p.hσ]
      have h1 : p.σ * |truncIncidence p R x - truncIncidence p R y| ≤
          max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) :=
        (mul_le_mul_of_nonneg_left (abs_truncIncidence_sub_le p hR x y) p.hσ.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hKS_nn)
      have h2 : 0 ≤ (p.μ + p.γ) * ∑ j : Fin 3, |x j - y j| := mul_nonneg (by positivity) hsum_nn
      calc
        p.σ * |truncIncidence p R x - truncIncidence p R y|
          ≤ max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) +
              (p.μ + p.γ) * ∑ j : Fin 3, |x j - y j| := by linarith
        _ = (max p.β p.σ * K_inc + (p.μ + p.γ)) * ∑ j : Fin 3, |x j - y j| := by ring
    · dsimp [truncDiff]
      rw [show p.σ * truncIncidence p R x - p.σ * truncIncidence p R y =
        p.σ * (truncIncidence p R x - truncIncidence p R y) by ring,
        abs_mul, abs_of_pos p.hσ]
      have h1 : p.σ * |truncIncidence p R x - truncIncidence p R y| ≤
          max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) :=
        (mul_le_mul_of_nonneg_left (abs_truncIncidence_sub_le p hR x y) p.hσ.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hKS_nn)
      have h2 : 0 ≤ (p.μ + p.γ) * ∑ j : Fin 3, |x j - y j| := mul_nonneg (by positivity) hsum_nn
      calc
        p.σ * |truncIncidence p R x - truncIncidence p R y|
          ≤ max p.β p.σ * (K_inc * ∑ j : Fin 3, |x j - y j|) +
              (p.μ + p.γ) * ∑ j : Fin 3, |x j - y j| := by linarith
        _ = (max p.β p.σ * K_inc + (p.μ + p.γ)) * ∑ j : Fin 3, |x j - y j| := by ring
    · dsimp [truncDiff]
      rw [sub_self, abs_zero]
      positivity
  · intro x i
    dsimp [M]
    fin_cases i
    · dsimp [truncDrift]
      refine (abs_sub _ _).trans ?_
      refine add_le_add ((abs_sub _ _).trans ?_) ?_
      · rw [abs_of_pos p.hΛ, abs_mul, abs_of_pos p.hβ]
        have h1 := mul_le_mul_of_nonneg_left (abs_truncIncidence_le p hR x) p.hβ.le
        have hβ_le : p.β ≤ max p.β p.σ := le_max_left _ _
        nlinarith
      · rw [abs_mul, abs_of_pos p.hμ]
        have := mul_le_mul_of_nonneg_left (abs_clampBox_le hR (x 0)) p.hμ.le
        nlinarith
    · dsimp [truncDrift]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos p.hβ, abs_mul, abs_of_pos p.add_pos_rates]
      have h1 := mul_le_mul_of_nonneg_left (abs_truncIncidence_le p hR x) p.hβ.le
      have h2 := mul_le_mul_of_nonneg_left (abs_clampBox_le hR (x 1)) p.add_pos_rates.le
      have hβ_le : p.β ≤ max p.β p.σ := le_max_left _ _
      nlinarith
    · dsimp [truncDrift]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos p.hγ, abs_mul, abs_of_pos p.hμ]
      have h1 := mul_le_mul_of_nonneg_left (abs_clampBox_le hR (x 1)) p.hγ.le
      have h2 := mul_le_mul_of_nonneg_left (abs_clampBox_le hR (x 2)) p.hμ.le
      nlinarith [show 0 ≤ max p.β p.σ * B_inc by positivity]
  · intro x i
    fin_cases i
    · dsimp [truncDiff]
      rw [abs_mul, abs_neg, abs_of_pos p.hσ]
      have h1 := mul_le_mul_of_nonneg_left (abs_truncIncidence_le p hR x) p.hσ.le
      have hσ_le : p.σ ≤ max p.β p.σ := le_max_right _ _
      dsimp [M]; nlinarith
    · dsimp [truncDiff]
      rw [abs_mul, abs_of_pos p.hσ]
      have h1 := mul_le_mul_of_nonneg_left (abs_truncIncidence_le p hR x) p.hσ.le
      have hσ_le : p.σ ≤ max p.β p.σ := le_max_right _ _
      dsimp [M]; nlinarith
    · dsimp [truncDiff]
      rw [abs_zero]
      dsimp [M]; positivity

/-- Untruncated drift vector field of the stochastic SIR model on `Fin 3 → ℝ`. -/
def sirDrift (p : StochasticSIRParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => p.Λ - p.β * Real.exp (-p.α * x 1) * x 0 * x 1 - p.μ * x 0
  | 1 => p.β * Real.exp (-p.α * x 1) * x 0 * x 1 - (p.μ + p.γ) * x 1
  | 2 => p.γ * x 1 - p.μ * x 2

@[simp, grind =]
theorem sirDrift_zero (p : StochasticSIRParams) (x : Fin 3 → ℝ) :
    sirDrift p x 0 = p.Λ - p.β * Real.exp (-p.α * x 1) * x 0 * x 1 - p.μ * x 0 := rfl

@[simp, grind =]
theorem sirDrift_one (p : StochasticSIRParams) (x : Fin 3 → ℝ) :
    sirDrift p x 1 = p.β * Real.exp (-p.α * x 1) * x 0 * x 1 - (p.μ + p.γ) * x 1 := rfl

@[simp, grind =]
theorem sirDrift_two (p : StochasticSIRParams) (x : Fin 3 → ℝ) :
    sirDrift p x 2 = p.γ * x 1 - p.μ * x 2 := rfl

/-- Untruncated diffusion vector field of the stochastic SIR model on `Fin 3 → ℝ`. -/
def sirDiff (p : StochasticSIRParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -p.σ * Real.exp (-p.α * x 1) * x 0 * x 1
  | 1 => p.σ * Real.exp (-p.α * x 1) * x 0 * x 1
  | 2 => 0

@[simp, grind =]
theorem sirDiff_zero (p : StochasticSIRParams) (x : Fin 3 → ℝ) :
    sirDiff p x 0 = -p.σ * Real.exp (-p.α * x 1) * x 0 * x 1 := rfl

@[simp, grind =]
theorem sirDiff_one (p : StochasticSIRParams) (x : Fin 3 → ℝ) :
    sirDiff p x 1 = p.σ * Real.exp (-p.α * x 1) * x 0 * x 1 := rfl

@[simp, grind =]
theorem sirDiff_two (p : StochasticSIRParams) (x : Fin 3 → ℝ) :
    sirDiff p x 2 = 0 := rfl

/-- The open box `Γ_k = (1/k, k)³` viewed as a subset of `Fin 3 → ℝ`. -/
def gammaBox3 (k : ℕ) : Set (Fin 3 → ℝ) :=
  {x | (x 0, x 1, x 2) ∈ gammaBox k}

@[simp, grind =]
theorem mem_gammaBox3_iff {k : ℕ} {x : Fin 3 → ℝ} :
    x ∈ gammaBox3 k ↔ (x 0, x 1, x 2) ∈ gammaBox k :=
  Iff.rfl

theorem isOpen_gammaBox3 (k : ℕ) : IsOpen (gammaBox3 k) := by
  have h1 : IsOpen {x : Fin 3 → ℝ | (1 : ℝ) / k < x 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {x : Fin 3 → ℝ | x 0 < k} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have h3 : IsOpen {x : Fin 3 → ℝ | (1 : ℝ) / k < x 1} :=
    isOpen_lt continuous_const (continuous_apply 1)
  have h4 : IsOpen {x : Fin 3 → ℝ | x 1 < k} :=
    isOpen_lt (continuous_apply 1) continuous_const
  have h5 : IsOpen {x : Fin 3 → ℝ | (1 : ℝ) / k < x 2} :=
    isOpen_lt continuous_const (continuous_apply 2)
  have h6 : IsOpen {x : Fin 3 → ℝ | x 2 < k} :=
    isOpen_lt (continuous_apply 2) continuous_const
  convert h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6)))) using 1
  ext x
  simp [gammaBox3, mem_gammaBox_iff]

theorem gammaBox3_mono {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    gammaBox3 k ⊆ gammaBox3 m := by
  intro x hx
  simp only [gammaBox3, mem_ofPred_eq, mem_gammaBox_iff] at hx ⊢
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hkm' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  have hinv : (1 : ℝ) / m ≤ (1 : ℝ) / k := one_div_le_one_div_of_le hkpos hkm'
  exact ⟨lt_of_le_of_lt hinv hx.1, lt_of_lt_of_le hx.2.1 hkm',
    lt_of_le_of_lt hinv hx.2.2.1, lt_of_lt_of_le hx.2.2.2.1 hkm',
    lt_of_le_of_lt hinv hx.2.2.2.2.1, lt_of_lt_of_le hx.2.2.2.2.2 hkm'⟩

theorem closure_gammaBox3_subset {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    closure (gammaBox3 k) ⊆ gammaBox3 m := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hkm' : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
  have hinv : (1 : ℝ) / m < (1 : ℝ) / k := one_div_lt_one_div_of_lt hkpos hkm'
  let B : Set (Fin 3 → ℝ) :=
    {x | (1 : ℝ) / k ≤ x 0 ∧ x 0 ≤ k ∧
         (1 : ℝ) / k ≤ x 1 ∧ x 1 ≤ k ∧
         (1 : ℝ) / k ≤ x 2 ∧ x 2 ≤ k}
  have hB_closed : IsClosed B := by
    have c1 : IsClosed {x : Fin 3 → ℝ | (1 : ℝ) / k ≤ x 0} :=
      isClosed_le continuous_const (continuous_apply 0)
    have c2 : IsClosed {x : Fin 3 → ℝ | x 0 ≤ k} :=
      isClosed_le (continuous_apply 0) continuous_const
    have c3 : IsClosed {x : Fin 3 → ℝ | (1 : ℝ) / k ≤ x 1} :=
      isClosed_le continuous_const (continuous_apply 1)
    have c4 : IsClosed {x : Fin 3 → ℝ | x 1 ≤ k} :=
      isClosed_le (continuous_apply 1) continuous_const
    have c5 : IsClosed {x : Fin 3 → ℝ | (1 : ℝ) / k ≤ x 2} :=
      isClosed_le continuous_const (continuous_apply 2)
    have c6 : IsClosed {x : Fin 3 → ℝ | x 2 ≤ k} :=
      isClosed_le (continuous_apply 2) continuous_const
    convert c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6)))) using 1
    ext x; simp [B]
  have hsub1 : gammaBox3 k ⊆ B := fun x hx ↦ by
    simp only [gammaBox3, mem_ofPred_eq, mem_gammaBox_iff] at hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.1.le, hx.2.2.2.2.1.le, hx.2.2.2.2.2.le⟩
  refine (hB_closed.closure_subset_iff.mpr hsub1).trans fun x hx ↦ ?_
  simp only [gammaBox3, mem_ofPred_eq, mem_gammaBox_iff]
  exact ⟨lt_of_lt_of_le hinv hx.1, lt_of_le_of_lt hx.2.1 hkm',
    lt_of_lt_of_le hinv hx.2.2.1, lt_of_le_of_lt hx.2.2.2.1 hkm',
    lt_of_lt_of_le hinv hx.2.2.2.2.1, lt_of_le_of_lt hx.2.2.2.2.2 hkm'⟩

theorem trunc_eqOn_gammaBox3 (p : StochasticSIRParams) {k : ℕ} (hk : 1 ≤ k) :
    Set.EqOn (truncDrift p ((k : ℝ) + 1)) (sirDrift p) (gammaBox3 k) ∧
    Set.EqOn (truncDiff p ((k : ℝ) + 1)) (sirDiff p) (gammaBox3 k) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hcl : ∀ x ∈ gammaBox3 k, ∀ i : Fin 3, clampBox ((k : ℝ) + 1) (x i) = x i := by
    intro x hx i
    simp only [gammaBox3, mem_ofPred_eq, mem_gammaBox_iff] at hx
    apply clampBox_eq_self
    rw [abs_le]
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · have h0 : (0 : ℝ) < x 0 := lt_trans (div_pos one_pos hkpos) hx.1
      have hidx : x ⟨0, hi⟩ = x 0 := rfl
      rw [hidx]
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.1]⟩
    · have h1 : (0 : ℝ) < x 1 := lt_trans (div_pos one_pos hkpos) hx.2.2.1
      have hidx : x ⟨0 + 1, hi⟩ = x 1 := rfl
      rw [hidx]
      exact ⟨by linarith [hx.2.2.2.1], by linarith [hx.2.2.2.1]⟩
    · have h2 : (0 : ℝ) < x 2 := lt_trans (div_pos one_pos hkpos) hx.2.2.2.2.1
      have hidx : x ⟨0 + 1 + 1, hi⟩ = x 2 := rfl
      rw [hidx]
      exact ⟨by linarith [hx.2.2.2.2.2], by linarith [hx.2.2.2.2.2]⟩
    · omega
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · ext i
    fin_cases i <;>
      simp [truncIncidence_apply, hcl x hx 0, hcl x hx 1, hcl x hx 2, mul_assoc]
  · ext i
    fin_cases i <;>
      simp [truncIncidence_apply, hcl x hx 0, hcl x hx 1, mul_assoc]

theorem exists_k0_mem_gammaBox3 {S₀ I₀ R₀ : ℝ} (h0 : (S₀, I₀, R₀) ∈ positiveOctant) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ (![S₀, I₀, R₀] : Fin 3 → ℝ) ∈ gammaBox3 k₀ := by
  obtain ⟨hS, hI, hR⟩ := h0
  let B := max (max S₀ I₀) (max R₀ (max (1 / S₀) (max (1 / I₀) (1 / R₀))))
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 1)
  refine ⟨n, ?_, ?_⟩
  · have : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    exact_mod_cast this.le
  · have hnB : B < n := lt_of_le_of_lt (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hn
    have hS_lt : S₀ < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hnB
    have hI_lt : I₀ < n := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hnB
    have hR_lt : R₀ < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hnB
    have hinvS : (1 : ℝ) / n < S₀ := by
      have h1 : 1 / S₀ < n := lt_of_le_of_lt
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hnB
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hS] at h1; linarith
    have hinvI : (1 : ℝ) / n < I₀ := by
      have h1 : 1 / I₀ < n := lt_of_le_of_lt
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))) hnB
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hI] at h1; linarith
    have hinvR : (1 : ℝ) / n < R₀ := by
      have h1 : 1 / R₀ < n := lt_of_le_of_lt
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))) hnB
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hR] at h1; linarith
    simp only [gammaBox3, mem_ofPred_eq, mem_gammaBox_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, one_div]
    rw [one_div] at hinvS hinvI hinvR
    exact ⟨hinvS, hS_lt, hinvI, hI_lt, hinvR, hR_lt⟩

end TruncatedSIR

/-! ### 2. Reciprocal Lyapunov Generator Bound and Gronwall Inequality -/

section LyapunovAndGronwall

/-- Infinitesimal generator `LV(s, i, r)` of `V(s, i, r) = 1 / s + 1 / i + 1 / r` along the
stochastic SIR system. -/
def lyapunovGenerator (p : StochasticSIRParams) (s i r : ℝ) : ℝ :=
  (-(s ^ 2)⁻¹) * (p.Λ - p.β * Real.exp (-p.α * i) * s * i - p.μ * s) +
    (1 / 2) * (2 * (s ^ 3)⁻¹) * (-p.σ * Real.exp (-p.α * i) * s * i) ^ 2 +
  ((-(i ^ 2)⁻¹) * (p.β * Real.exp (-p.α * i) * s * i - (p.μ + p.γ) * i) +
    (1 / 2) * (2 * (i ^ 3)⁻¹) * (p.σ * Real.exp (-p.α * i) * s * i) ^ 2) +
  (-(r ^ 2)⁻¹) * (p.γ * i - p.μ * r)

@[simp, grind =]
theorem lyapunovGenerator_apply (p : StochasticSIRParams) (s i r : ℝ) :
    lyapunovGenerator p s i r =
      (-(s ^ 2)⁻¹) * (p.Λ - p.β * Real.exp (-p.α * i) * s * i - p.μ * s) +
        (1 / 2) * (2 * (s ^ 3)⁻¹) * (-p.σ * Real.exp (-p.α * i) * s * i) ^ 2 +
      ((-(i ^ 2)⁻¹) * (p.β * Real.exp (-p.α * i) * s * i - (p.μ + p.γ) * i) +
        (1 / 2) * (2 * (i ^ 3)⁻¹) * (p.σ * Real.exp (-p.α * i) * s * i) ^ 2) +
      (-(r ^ 2)⁻¹) * (p.γ * i - p.μ * r) :=
  rfl

/-- Linear Lyapunov generator bound `LV(s, i, r) ≤ C V(s, i, r)` on `(0, B₀]³`. -/
theorem lyapunovGenerator_le (p : StochasticSIRParams) {B₀ s i r : ℝ} (hB₀ : 0 < B₀)
    (hs0 : 0 < s) (hi0 : 0 < i) (hr0 : 0 < r) (hsB : s ≤ B₀) (hiB : i ≤ B₀) (_hrB : r ≤ B₀) :
    lyapunovGenerator p s i r ≤
      (p.β * B₀ + 2 * p.μ + p.γ + p.σ ^ 2 * B₀ ^ 2) * lyapunovV s i r := by
  have hsne : s ≠ 0 := hs0.ne'
  have hine : i ≠ 0 := hi0.ne'
  have hrne : r ≠ 0 := hr0.ne'
  have hid : lyapunovGenerator p s i r =
      p.β * Real.exp (-p.α * i) * i / s + p.μ / s + (p.μ + p.γ) / i + p.μ / r +
        p.σ ^ 2 * Real.exp (-2 * p.α * i) * i ^ 2 / s +
        p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2 / i -
        (p.Λ / s ^ 2 + p.β * Real.exp (-p.α * i) * s / i + p.γ * i / r ^ 2) := by
    dsimp [lyapunovGenerator]
    have hexp : Real.exp (-2 * p.α * i) = (Real.exp (-p.α * i)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp]
    field_simp
    ring
  have hneg_nn : 0 ≤ p.Λ / s ^ 2 + p.β * Real.exp (-p.α * i) * s / i + p.γ * i / r ^ 2 := by
    have h1 : 0 ≤ p.Λ / s ^ 2 := div_nonneg p.hΛ.le (sq_nonneg s)
    have h2 : 0 ≤ p.β * Real.exp (-p.α * i) * s / i :=
      div_nonneg (mul_nonneg (mul_nonneg p.hβ.le (Real.exp_pos _).le) hs0.le) hi0.le
    have h3 : 0 ≤ p.γ * i / r ^ 2 := div_nonneg (mul_nonneg p.hγ.le hi0.le) (sq_nonneg r)
    linarith
  have hexp1 : Real.exp (-p.α * i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hα])
  have hexp2 : Real.exp (-2 * p.α * i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hα])
  have h1 : p.β * Real.exp (-p.α * i) * i / s ≤ (p.β * B₀) * (1 / s) := by
    have hnum : p.β * Real.exp (-p.α * i) * i ≤ p.β * B₀ := by
      have ha : p.β * Real.exp (-p.α * i) ≤ p.β := mul_le_of_le_one_right p.hβ.le hexp1
      exact mul_le_mul ha hiB hi0.le p.hβ.le
    calc
      p.β * Real.exp (-p.α * i) * i / s ≤ (p.β * B₀) / s := div_le_div_of_nonneg_right hnum hs0.le
      _ = (p.β * B₀) * (1 / s) := by ring
  have h2 : p.σ ^ 2 * Real.exp (-2 * p.α * i) * i ^ 2 / s ≤ (p.σ ^ 2 * B₀ ^ 2) * (1 / s) := by
    have hi2 : i ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ hi0.le hiB 2
    have hnum : p.σ ^ 2 * Real.exp (-2 * p.α * i) * i ^ 2 ≤ p.σ ^ 2 * B₀ ^ 2 := by
      have ha : p.σ ^ 2 * Real.exp (-2 * p.α * i) ≤ p.σ ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg p.σ) hexp2
      exact mul_le_mul ha hi2 (sq_nonneg i) (sq_nonneg p.σ)
    calc
      p.σ ^ 2 * Real.exp (-2 * p.α * i) * i ^ 2 / s ≤ (p.σ ^ 2 * B₀ ^ 2) / s :=
        div_le_div_of_nonneg_right hnum hs0.le
      _ = (p.σ ^ 2 * B₀ ^ 2) * (1 / s) := by ring
  have h3 : p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2 / i ≤ (p.σ ^ 2 * B₀ ^ 2) * (1 / i) := by
    have hs2 : s ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ hs0.le hsB 2
    have hnum : p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2 ≤ p.σ ^ 2 * B₀ ^ 2 := by
      have ha : p.σ ^ 2 * Real.exp (-2 * p.α * i) ≤ p.σ ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg p.σ) hexp2
      exact mul_le_mul ha hs2 (sq_nonneg s) (sq_nonneg p.σ)
    calc
      p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2 / i ≤ (p.σ ^ 2 * B₀ ^ 2) / i :=
        div_le_div_of_nonneg_right hnum hi0.le
      _ = (p.σ ^ 2 * B₀ ^ 2) * (1 / i) := by ring
  rw [hid, lyapunovV_apply]
  have hrhs : (p.β * B₀ + 2 * p.μ + p.γ + p.σ ^ 2 * B₀ ^ 2) * (1 / s + 1 / i + 1 / r) =
      (p.β * B₀) * (1 / s) + p.μ / s + (p.μ + p.γ) / i + p.μ / r +
        (p.σ ^ 2 * B₀ ^ 2) * (1 / s) + (p.σ ^ 2 * B₀ ^ 2) * (1 / i) +
        ((p.μ + p.γ) / s + (p.β * B₀ + p.μ) / i +
          (p.β * B₀ + p.μ + p.γ + p.σ ^ 2 * B₀ ^ 2) / r) := by
    ring
  have hextra_nn : 0 ≤ (p.μ + p.γ) / s + (p.β * B₀ + p.μ) / i +
      (p.β * B₀ + p.μ + p.γ + p.σ ^ 2 * B₀ ^ 2) / r := by
    have e1 : 0 ≤ (p.μ + p.γ) / s := div_nonneg p.add_pos_rates.le hs0.le
    have e2 : 0 ≤ (p.β * B₀ + p.μ) / i := div_nonneg (by nlinarith [p.hβ, p.hμ]) hi0.le
    have e3 : 0 ≤ (p.β * B₀ + p.μ + p.γ + p.σ ^ 2 * B₀ ^ 2) / r :=
      div_nonneg (by nlinarith [p.hβ, p.hμ, p.hγ, sq_nonneg p.σ]) hr0.le
    linarith
  linarith

private lemma iterated_gronwall_bound {C V₀ B_f : ℝ} (hC : 0 ≤ C) (_hV₀ : 0 ≤ V₀) (_hB : 0 ≤ B_f)
    {f : ℝ → ℝ} (hf_bdd : ∀ t, 0 ≤ t → f t ≤ B_f)
    (hf_int : ∀ t, 0 ≤ t → IntegrableOn f (Set.Ioc 0 t))
    (hf_le : ∀ t, 0 ≤ t → f t ≤ V₀ + C * ∫ s in Set.Ioc 0 t, f s) :
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      f t ≤ V₀ * (∑ k ∈ Finset.range n, (C * t) ^ k / (k.factorial : ℝ)) +
        B_f * ((C * t) ^ n / (n.factorial : ℝ)) := by
  intro n
  induction n with
  | zero =>
      intro t ht
      simpa using hf_bdd t ht
  | succ n ih =>
      intro t ht
      have hconst : ∀ k : ℕ,
          ∫ s in Set.Ioc 0 t, (C * s) ^ k / (k.factorial : ℝ) =
            ((C * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) / C ∨ C = 0 := by
        intro k
        by_cases hC0 : C = 0
        · exact Or.inr hC0
        · left
          rw [← intervalIntegral.integral_of_le ht]
          have hderiv : ∀ x ∈ Set.uIcc 0 t,
              HasDerivAt (fun u ↦ (C * u) ^ (k + 1) / (C * ((k + 1).factorial : ℝ)))
                ((C * x) ^ k / (k.factorial : ℝ)) x := by
            intro x _
            have h1 : HasDerivAt (fun u ↦ C * u) C x := by
              simpa using (hasDerivAt_id x).const_mul C
            have h2 := h1.pow (k + 1)
            have h3 := h2.div_const (C * ((k + 1).factorial : ℝ))
            convert h3 using 1
            rw [Nat.factorial_succ]
            push_cast
            have hk_ne : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
            field_simp
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (Continuous.intervalIntegrable (by fun_prop) 0 t)]
          simp only [mul_zero, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
          field_simp
      by_cases hC0 : C = 0
      · subst hC0
        have hle0 := hf_le t ht
        simp only [zero_mul, add_zero] at hle0
        have hsum0 : ∑ k ∈ Finset.range (n + 1), (0 * t) ^ k / (k.factorial : ℝ) = 1 := by
          rw [Finset.sum_range_succ']
          simp
        rw [hsum0, mul_one, zero_mul, zero_pow (Nat.succ_ne_zero n), zero_div, mul_zero,
          add_zero]
        exact hle0
      · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        let g : ℝ → ℝ := fun s ↦
          V₀ * (∑ k ∈ Finset.range n, (C * s) ^ k / (k.factorial : ℝ)) +
            B_f * ((C * s) ^ n / (n.factorial : ℝ))
        have hg_int : IntegrableOn g (Set.Ioc 0 t) :=
          (Continuous.continuousOn (by unfold g; fun_prop)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hint_le : ∫ s in Set.Ioc 0 t, f s ≤ ∫ s in Set.Ioc 0 t, g s :=
          setIntegral_mono_on (hf_int t ht) hg_int measurableSet_Ioc fun s hs ↦ ih s hs.1.le
        have hint_g : ∫ s in Set.Ioc 0 t, g s =
            V₀ * (∑ k ∈ Finset.range n, ((C * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) / C) +
              B_f * (((C * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) / C) := by
          have hsum_int : IntegrableOn
              (fun s ↦ ∑ k ∈ Finset.range n, (C * s) ^ k / (k.factorial : ℝ)) (Set.Ioc 0 t) :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          have hn_int : IntegrableOn
              (fun s ↦ (C * s) ^ n / (n.factorial : ℝ)) (Set.Ioc 0 t) :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          have hadd := integral_add (hsum_int.const_mul V₀) (hn_int.const_mul B_f)
          have hfin_int : ∫ s in Set.Ioc 0 t,
              ∑ k ∈ Finset.range n, (C * s) ^ k / (k.factorial : ℝ) =
              ∑ k ∈ Finset.range n, ∫ s in Set.Ioc 0 t, (C * s) ^ k / (k.factorial : ℝ) := by
            clear hadd hsum_int hn_int hint_le hg_int g ih
            induction n with
            | zero => simp
            | succ m ihm =>
                simp_rw [Finset.sum_range_succ]
                rw [integral_add
                  ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
                    Set.Ioc_subset_Icc_self)
                  ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
                    Set.Ioc_subset_Icc_self), ihm]
          change ∫ s in Set.Ioc 0 t,
            (V₀ * (∑ k ∈ Finset.range n, (C * s) ^ k / (k.factorial : ℝ)) +
              B_f * ((C * s) ^ n / (n.factorial : ℝ))) = _
          rw [hadd, integral_const_mul, integral_const_mul, hfin_int]
          congr 2
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact (hconst k).resolve_right hC0
          · exact (hconst n).resolve_right hC0
        have hstep := (hf_le t ht).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le hC))
        rw [hint_g] at hstep
        have hsum_shift : V₀ + C * (V₀ * (∑ k ∈ Finset.range n,
              ((C * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) / C) +
              B_f * (((C * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) / C)) =
            V₀ * (∑ k ∈ Finset.range (n + 1), (C * t) ^ k / (k.factorial : ℝ)) +
              B_f * ((C * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
          rw [mul_add, ← mul_assoc C V₀, mul_comm C V₀, mul_assoc V₀ C, Finset.mul_sum,
            ← mul_assoc C B_f, mul_comm C B_f, mul_assoc B_f C]
          have hc1 : ∀ k ∈ Finset.range n,
              C * (((C * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) / C) =
                (C * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k _ ↦
            mul_div_cancel₀ _ hC0
          rw [Finset.sum_congr rfl hc1, mul_div_cancel₀ _ hC0]
          ring
        rwa [hsum_shift] at hstep

/-- Integral Gronwall inequality for bounded measurable functions `f : ℝ → ℝ` on `[0, ∞)`. -/
theorem gronwall_integral_le {C V₀ B_f T : ℝ} (hC : 0 ≤ C) (_hV₀ : 0 ≤ V₀) (_hB : 0 ≤ B_f)
    (hT : 0 ≤ T) {f : ℝ → ℝ} (hf_bdd : ∀ t, 0 ≤ t → f t ≤ B_f)
    (hf_int : ∀ t, 0 ≤ t → IntegrableOn f (Set.Ioc 0 t))
    (hf_le : ∀ t, 0 ≤ t → f t ≤ V₀ + C * ∫ s in Set.Ioc 0 t, f s) :
    f T ≤ V₀ * Real.exp (C * T) := by
  have hsum := NormedSpace.expSeries_div_hasSum_exp (C * T)
  have hlim_sum : Tendsto
      (fun n ↦ V₀ * (∑ k ∈ Finset.range n, (C * T) ^ k / (k.factorial : ℝ)) +
        B_f * ((C * T) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 (V₀ * Real.exp (C * T) + B_f * 0)) := by
    have hexp : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (C * T) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (Real.exp (C * T))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact hsum.tendsto_sum_nat
    have hrem : Tendsto (fun n ↦ (C * T) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
      hsum.summable.tendsto_atTop_zero
    exact (hexp.const_mul V₀).add (hrem.const_mul B_f)
  rw [mul_zero, add_zero] at hlim_sum
  exact ge_of_tendsto' hlim_sum fun n ↦
    iterated_gronwall_bound hC _hV₀ _hB hf_bdd hf_int hf_le n T hT

end LyapunovAndGronwall

end Papers.arxiv_2309_08126

end
end
