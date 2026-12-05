module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exponential Expansions and Horizontal Monotonicity Near $\alpha = 1$

This module formalizes the Jacobi-theta exponential expansions of the reduced lattice functional
$\mathcal{W}_b(\alpha; z)$ and its horizontal derivative
$\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; z)$, together with the off-diagonal dominance estimates
and strict horizontal monotonicity $\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; z) < 0$ on
$\mathcal{D}_{\mathcal{G}}$ for $\alpha \in (1, 11/10]$, proved under standard Lean axioms.

## Main declarations

- `lemma34_int`, `lemma34_nat`: bilateral and unilateral Montgomery--Jacobi theta expansions of
  `Real.latticeTheta`.
- `lemma32`, `lemma32_borderline`: exponential expansions of `W b α z` and
  `W (1 / (2 * Real.pi)) α z`.
- `lemma36`, `lemma37_repaired`: Jacobi-theta series and quotient factorizations of
  $-\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; x + i y)$.
- `horizCoeffA`, `lemma38`: double sine-series expansion of
  $-\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; x + i y)$.
- `offDiagConstB`, `offDiagConstB_lt_one_tenth`, `offDiagConstB_lt_one_sixth`,
  `offDiagConstB_lt_nine_hundredths`, `lemma310_repaired`, `lemma311_repaired`: repaired
  off-diagonal tail dominance bounds.
- `lemma39_lower_bound`, `lemma39`, `prop32b`: quantitative positivity of the double sine series
  and strict horizontal decrease $\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; z) < 0$ on
  $\mathcal{D}_{\mathcal{G}}$ for $\alpha \in (1, 11/10]$.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 3.1: `\label{Lemma34}` (`lemma34_int`, `lemma34_nat`), `\label{Lemma32}` /
    `\eqref{Wpi}` (`lemma32`, `lemma32_borderline`), `\label{Lemma36}` (`lemma36`),
    `\label{Lemma37}` / `\eqref{Tp100}` (`lemma37_repaired`), `\label{Lemma38}` / `\eqref{A1}`
    (`horizCoeffA`, `lemma38`), `\label{Lemma310}` / `\eqref{B100}` (`offDiagConstB`,
    `lemma310_repaired`), `\label{Lemma311}` (`lemma311_repaired`), `\label{Lemma39}`
    (`lemma39_lower_bound`, `lemma39`), and `\label{Th32b}` (`prop32b`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Montgomery--Jacobi Theta Expansions -/

/-- Bilateral Jacobi-theta expansion of the lattice theta function:
$\theta(\alpha; z) = \sqrt{\frac{y}{\alpha}} \sum_{n \in \mathbb{Z}}
e^{-\alpha \pi y n^2}\,\vartheta\!\left(\frac{y}{\alpha}; n x\right)$. -/
theorem lemma34_int {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Real.latticeTheta α z =
      Real.sqrt (z.im / α) *
        ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) :=
  Real.latticeTheta_eq_tsum_jacobiTheta₂Cos hα z

/-- Unilateral Jacobi-theta expansion of the lattice theta function:
$\theta(\alpha; z) = \sqrt{\frac{y}{\alpha}}\,\vartheta\!\left(\frac{y}{\alpha}; 0\right) +
2\sqrt{\frac{y}{\alpha}} \sum_{n = 0}^{\infty}
e^{-\alpha \pi y (n + 1)^2}\,\vartheta\!\left(\frac{y}{\alpha}; (n + 1) x\right)$. -/
theorem lemma34_nat {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Real.latticeTheta α z =
      Real.sqrt (z.im / α) * Real.jacobiTheta₂Cos (z.im / α) 0 +
        2 * Real.sqrt (z.im / α) *
          ∑' n : ℕ, Real.exp (-α * Real.pi * z.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (z.im / α) (((n + 1 : ℕ) : ℝ) * z.re) :=
  Real.latticeTheta_eq_add_tsum_nat hα z

/-! ### 2. Exponential Expansion of $\mathcal{W}_b(\alpha; z)$ -/

private lemma abs_jacobiTheta₂Cos_le_tsum_nat {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |Real.jacobiTheta₂Cos X Y| ≤
      1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
  rw [abs_of_pos (Real.jacobiTheta₂Cos_pos hX Y), Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX Y]
  have hcos : Summable fun k : ℕ ↦ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y) := by
    simpa [pow_zero] using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat 0 hX Y
  have hexp : Summable fun k : ℕ ↦ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
    simpa [pow_zero] using Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 0 hX
  linarith [hcos.tsum_le_tsum
    (fun k ↦ mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hexp]

private lemma abs_tsum_nat_pow_exp_trig_le (k : ℕ) {X : ℝ} (hX : 0 < X) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, |f n| ≤ 1)
    (hs : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) * f n) :
    |∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) * f n| ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun n ↦ ?_) (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat k hX))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hf n)

private lemma abs_deriv_fst_jacobiTheta₂Cos_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t Y) X| ≤ 2 * Real.pi *
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
  rw [Real.deriv_jacobiTheta₂Cos_left hX Y, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (abs_tsum_nat_pow_exp_trig_le 2 hX _
    (fun _ ↦ Real.abs_cos_le_one _) (Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat 2 hX Y))
    (by positivity)

private lemma abs_deriv_snd_jacobiTheta₂Cos_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (Real.jacobiTheta₂Cos X) Y| ≤ 4 * Real.pi *
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
  rw [Real.deriv_jacobiTheta₂Cos_right hX Y, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos Real.pi_pos]
  simpa only [pow_one] using mul_le_mul_of_nonneg_left (abs_tsum_nat_pow_exp_trig_le 1 hX _
    (fun _ ↦ Real.abs_sin_le_one _)
    (by simpa [pow_one] using Real.summable_pow_mul_exp_neg_pi_mul_sq_sin_nat 1 hX Y))
    (by positivity)

private lemma abs_deriv_fst_deriv_snd_jacobiTheta₂Cos_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X| ≤ 4 * Real.pi ^ 2 *
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
  rw [Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat hX Y, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
  exact mul_le_mul_of_nonneg_left (abs_tsum_nat_pow_exp_trig_le 3 hX _
    (fun _ ↦ Real.abs_sin_le_one _) (Real.summable_pow_mul_exp_neg_pi_mul_sq_sin_nat 3 hX Y))
    (by positivity)

private lemma tsum_nat_pow_exp_anti (m : ℕ) {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (hle : X₁ ≤ X₂) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X₂)) ≤
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X₁) :=
  (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat m (lt_of_lt_of_le hX₁ hle)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hc : 0 ≤ Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hle hc])) (by positivity))
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat m hX₁)

private lemma summable_int_pow_exp_mul_of_abs_le (k : ℕ) {α y C : ℝ} (hα : 0 < α) (hy : 0 < y)
    {h : ℤ → ℝ} (hh : ∀ n : ℤ, |h n| ≤ C) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * h n := by
  have hdom : Summable fun n : ℤ ↦
      |(n : ℝ)| ^ k * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * C :=
    ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int k (mul_pos hα hy)).mul_right C).congr
      fun n ↦ by
        rw [show -Real.pi * (n : ℝ) ^ 2 * (α * y) = -α * Real.pi * y * (n : ℝ) ^ 2 by ring]
  refine hdom.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hh n) (by positivity)

private lemma hasDerivAt_tsum_jacobiTheta₂Cos_fst {α : ℝ} (hα : 0 < α) (z : ℍ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℤ, Real.exp (-t * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / t) ((n : ℝ) * z.re))
      ((-Real.pi * z.im) *
          (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re)) +
        (-z.im / α ^ 2) *
          (∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * z.re)) (z.im / α))) α := by
  let a : ℝ := α / 2; let b : ℝ := 2 * α
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hα_mem : α ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hXlo : 0 < z.im / b := div_pos z.im_pos hb
  let C₀ : ℝ := 1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (z.im / b))
  let C₁ : ℝ := 2 * Real.pi *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (z.im / b))
  let g : ℤ → ℝ → ℝ := fun n t ↦
    Real.exp (-t * Real.pi * z.im * (n : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (z.im / t) ((n : ℝ) * z.re)
  let g' : ℤ → ℝ → ℝ := fun n t ↦
    (-Real.pi * z.im * (n : ℝ) ^ 2) * Real.exp (-t * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / t) ((n : ℝ) * z.re) +
      Real.exp (-t * Real.pi * z.im * (n : ℝ) ^ 2) *
        (deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * z.re)) (z.im / t) * (-z.im / t ^ 2))
  let u : ℤ → ℝ := fun n ↦
    (Real.pi * z.im * C₀) * (|(n : ℝ)| ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * (a * z.im))) +
      (C₁ * (z.im / a ^ 2)) * (|(n : ℝ)| ^ 0 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * (a * z.im)))
  have hu : Summable u :=
    ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 2 (mul_pos ha z.im_pos)).mul_left _).add
      ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 0 (mul_pos ha z.im_pos)).mul_left _)
  have hg : ∀ n t, t ∈ Ioo a b → HasDerivAt (g n) (g' n t) t := fun n t ht ↦ by
    have ht_pos : 0 < t := lt_trans ha ht.1
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * Real.pi * z.im * (n : ℝ) ^ 2))
        ((-Real.pi * z.im * (n : ℝ) ^ 2) * Real.exp (-t * Real.pi * z.im * (n : ℝ) ^ 2)) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ -s * Real.pi * z.im * (n : ℝ) ^ 2)
          (-Real.pi * z.im * (n : ℝ) ^ 2) t :=
        ((hasDerivAt_id t).const_mul (-Real.pi * z.im * (n : ℝ) ^ 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp only [id_eq]; ring) |>.congr_deriv (by ring)
      simpa [mul_comm] using hl.exp
    have hθ_base := Real.hasDerivAt_jacobiTheta₂Cos_left (div_pos z.im_pos ht_pos) ((n : ℝ) * z.re)
    rw [← hθ_base.deriv] at hθ_base
    have hdiv : HasDerivAt (fun s : ℝ ↦ z.im / s) (-z.im / t ^ 2) t := by
      simpa [div_eq_mul_inv, mul_neg, neg_div] using (hasDerivAt_inv ht_pos.ne').const_mul z.im
    exact (h1.mul (hθ_base.comp t hdiv)).congr_deriv (by dsimp [g'])
  have hg' : ∀ n t, t ∈ Ioo a b → ‖g' n t‖ ≤ u n := fun n t ht ↦ by
    have ht_pos : 0 < t := lt_trans ha ht.1
    have hyt : 0 < z.im / t := div_pos z.im_pos ht_pos
    have hXle : z.im / b ≤ z.im / t := div_le_div_of_nonneg_left z.im_pos.le ht_pos ht.2.le
    have hexp_le : Real.exp (-t * Real.pi * z.im * (n : ℝ) ^ 2) ≤
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * (a * z.im)) := by
      have hc : 0 ≤ Real.pi * z.im * (n : ℝ) ^ 2 := by positivity
      exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have hθ_le : |Real.jacobiTheta₂Cos (z.im / t) ((n : ℝ) * z.re)| ≤ C₀ := by
      have hs0 := tsum_nat_pow_exp_anti 0 hXlo hXle; simp only [pow_zero, one_mul] at hs0
      linarith [abs_jacobiTheta₂Cos_le_tsum_nat hyt ((n : ℝ) * z.re)]
    have hdθ_le :
        |deriv (fun s : ℝ ↦ Real.jacobiTheta₂Cos s ((n : ℝ) * z.re)) (z.im / t)| ≤ C₁ :=
      (abs_deriv_fst_jacobiTheta₂Cos_le hyt _).trans
        (mul_le_mul_of_nonneg_left (tsum_nat_pow_exp_anti 2 hXlo hXle) (by positivity))
    have hdiv_le : |-z.im / t ^ 2| ≤ z.im / a ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos z.im_pos, abs_of_pos (sq_pos_of_pos ht_pos)]
      exact div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos ha) (by nlinarith [ht.1])
    rw [Real.norm_eq_abs]; dsimp only [g', u]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_pos z.im_pos, abs_pow, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg |(n : ℝ)|)) hθ_le
        (abs_nonneg _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi * z.im)]
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
      have h1 : |deriv (fun s : ℝ ↦ Real.jacobiTheta₂Cos s ((n : ℝ) * z.re)) (z.im / t)| *
          |-z.im / t ^ 2| ≤ C₁ * (z.im / a ^ 2) :=
        mul_le_mul hdθ_le hdiv_le (abs_nonneg _)
          (mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by positivity))
      linarith [mul_le_mul hexp_le h1 (by positivity) (Real.exp_pos _).le]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hα_mem
    (Real.summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos hα z) hα_mem
  have hs1 : Summable fun n : ℤ ↦
      (-Real.pi * z.im * (n : ℝ) ^ 2) * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) :=
    ((summable_int_pow_exp_mul_of_abs_le 2 hα z.im_pos fun n ↦
      abs_jacobiTheta₂Cos_le_tsum_nat (div_pos z.im_pos hα) _).mul_left
      (-Real.pi * z.im)).congr fun n ↦ by ring
  have hs2 : Summable fun n : ℤ ↦ Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
      (deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * z.re)) (z.im / α) *
        (-z.im / α ^ 2)) :=
    ((summable_int_pow_exp_mul_of_abs_le 0 hα z.im_pos fun n ↦
      abs_deriv_fst_jacobiTheta₂Cos_le (div_pos z.im_pos hα) _).mul_left
      (-z.im / α ^ 2)).congr fun n ↦ by simp only [pow_zero, one_mul]; ring
  refine htsum.congr_deriv ?_; dsimp only [g']; rw [hs1.tsum_add hs2]
  congr 1 <;> rw [← tsum_mul_left] <;> exact tsum_congr fun n ↦ by ring

/-- Exponential Jacobi-theta expansion of the reduced lattice functional `W b α z` for
$\alpha > 0$, $b \in \mathbb{R}$, and $z \in \mathbb{H}$. -/
theorem lemma32 {α : ℝ} (hα : 0 < α) (b : ℝ) (z : ℍ) :
    W b α z = (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * z.im ^ (3 / 2 : ℝ) *
      ((1 / 2) * (1 - 2 * Real.pi * b) * (α / z.im) *
          ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) +
        Real.pi * α ^ 2 *
          ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) +
        ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
          deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) (z.im / α)) := by
  let S : ℝ → ℝ := fun t ↦ ∑' n : ℤ, Real.exp (-t * Real.pi * z.im * (n : ℝ) ^ 2) *
    Real.jacobiTheta₂Cos (z.im / t) ((n : ℝ) * z.re)
  let S₀ : ℝ := ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
    Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re)
  let S₂ : ℝ := ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
    Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re)
  let Sx : ℝ := ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
    deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) (z.im / α)
  have hdiv : HasDerivAt (fun t : ℝ ↦ z.im / t) (-z.im / α ^ 2) α := by
    simpa [div_eq_mul_inv, mul_neg, neg_div] using (hasDerivAt_inv hα.ne').const_mul z.im
  have hprod := ((Real.hasDerivAt_sqrt (div_pos z.im_pos hα).ne').comp α hdiv).mul
    (hasDerivAt_tsum_jacobiTheta₂Cos_fst hα z)
  have hev : (fun t : ℝ ↦ Real.latticeTheta t z) =ᶠ[𝓝 α] fun t ↦ Real.sqrt (z.im / t) * S t := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with t ht
    exact Real.latticeTheta_eq_tsum_jacobiTheta₂Cos ht z
  have hderiv : deriv (fun t : ℝ ↦ Real.latticeTheta t z) α =
      ((1 / (2 * Real.sqrt (z.im / α))) * (-z.im / α ^ 2)) * S₀ +
        Real.sqrt (z.im / α) * ((-Real.pi * z.im) * S₂ + (-z.im / α ^ 2) * Sx) :=
    (hprod.congr_of_eventuallyEq hev).deriv
  have hα_rpow : α ^ (-(5 / 2 : ℝ)) = (Real.sqrt α)⁻¹ * α⁻¹ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le,
      show α⁻¹ ^ 2 = α ^ (-2 : ℝ) by rw [Real.rpow_neg hα.le, Real.rpow_two, inv_pow],
      ← Real.rpow_add hα]; congr 1; norm_num
  have hy_rpow : z.im ^ (3 / 2 : ℝ) = Real.sqrt z.im * z.im := by
    have h1 := Real.rpow_add z.im_pos (1 / 2) 1
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.rpow_one, ← Real.sqrt_eq_rpow] at h1
    exact h1
  rw [W_eq_neg_one_div_pi_mul_deriv_sub hα b z, hderiv,
    Real.latticeTheta_eq_tsum_jacobiTheta₂Cos hα z, hα_rpow, hy_rpow, Real.sqrt_div z.im_pos.le α]
  change -(1 / Real.pi) *
      (((1 / (2 * (Real.sqrt z.im / Real.sqrt α))) * (-z.im / α ^ 2)) * S₀ +
        (Real.sqrt z.im / Real.sqrt α) * ((-Real.pi * z.im) * S₂ + (-z.im / α ^ 2) * Sx)) -
      b / α * (Real.sqrt z.im / Real.sqrt α * S₀) =
    1 / Real.pi * ((Real.sqrt α)⁻¹ * α⁻¹ ^ 2) * (Real.sqrt z.im * z.im) *
      ((1 / 2) * (1 - 2 * Real.pi * b) * (α / z.im) * S₀ + Real.pi * α ^ 2 * S₂ + Sx)
  field_simp [Real.pi_ne_zero, hα.ne', z.im_pos.ne', (Real.sqrt_pos.mpr hα).ne',
    (Real.sqrt_pos.mpr z.im_pos).ne']
  rw [Real.sq_sqrt z.im_pos.le, Real.sq_sqrt hα.le]; ring

/-- Borderline exponential expansion of $\mathcal{W}_{1/(2\pi)}(\alpha; z)$ for $\alpha > 0$
and $z \in \mathbb{H}$. -/
theorem lemma32_borderline {α : ℝ} (hα : 0 < α) (z : ℍ) :
    W (1 / (2 * Real.pi)) α z = (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * z.im ^ (3 / 2 : ℝ) *
      (Real.pi * α ^ 2 *
          ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) +
        ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
          deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) (z.im / α)) := by
  rw [lemma32 hα (1 / (2 * Real.pi)) z,
    show 1 - 2 * Real.pi * (1 / (2 * Real.pi)) = 0 by field_simp [Real.pi_ne_zero]; ring,
    mul_zero, zero_mul, zero_mul, zero_add]

/-! ### 3. Horizontal Derivative Expansion and Repaired Quotient Factorization -/

private lemma hasDerivAt_tsum_n_sq_jacobiTheta₂Cos_re {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * t))
      (∑' n : ℤ, (n : ℝ) ^ 3 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * x)) x := by
  have hyα : 0 < y / α := div_pos hy hα
  let C : ℝ := 4 * Real.pi * ∑' k : ℕ,
    ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))
  let g : ℤ → ℝ → ℝ := fun n t ↦
    (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * t)
  let g' : ℤ → ℝ → ℝ := fun n t ↦
    (n : ℝ) ^ 3 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * t)
  let u : ℤ → ℝ := fun n ↦ |(n : ℝ)| ^ 3 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * C
  have hg : ∀ n t, t ∈ univ → HasDerivAt (g n) (g' n t) t := fun n t _ ↦ by
    have ho := Real.hasDerivAt_jacobiTheta₂Cos_right hyα ((n : ℝ) * t); rw [← ho.deriv] at ho
    exact ((ho.comp t (by simpa using (hasDerivAt_id t).const_mul (n : ℝ))).const_mul
      _).congr_deriv (by dsimp [g']; ring)
  have hg' : ∀ n t, t ∈ univ → ‖g' n t‖ ≤ u n := fun n t _ ↦ by
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_deriv_snd_jacobiTheta₂Cos_le hyα _) (by positivity)
  have hu : Summable u :=
    ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 3 (mul_pos hα hy)).mul_right C).congr
      fun n ↦ by simp only [u, show -Real.pi * (n : ℝ) ^ 2 * (α * y) =
        -α * Real.pi * y * (n : ℝ) ^ 2 by ring]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hg hg' (mem_univ x)
    (summable_int_pow_exp_mul_of_abs_le 2 hα hy fun n ↦ abs_jacobiTheta₂Cos_le_tsum_nat hyα _)
    (mem_univ x)

private lemma hasDerivAt_tsum_deriv_fst_jacobiTheta₂Cos_re {α y : ℝ} (hα : 0 < α) (hy : 0 < y)
    (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun s : ℝ ↦ Real.jacobiTheta₂Cos s ((n : ℝ) * t)) (y / α))
      (∑' n : ℤ, (n : ℝ) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun s : ℝ ↦ deriv (Real.jacobiTheta₂Cos s) ((n : ℝ) * x)) (y / α)) x := by
  have hyα : 0 < y / α := div_pos hy hα
  let C : ℝ := 4 * Real.pi ^ 2 * ∑' k : ℕ,
    ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))
  let g : ℤ → ℝ → ℝ := fun n t ↦
    Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      deriv (fun s : ℝ ↦ Real.jacobiTheta₂Cos s ((n : ℝ) * t)) (y / α)
  let g' : ℤ → ℝ → ℝ := fun n t ↦
    (n : ℝ) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      deriv (fun s : ℝ ↦ deriv (Real.jacobiTheta₂Cos s) ((n : ℝ) * t)) (y / α)
  let u : ℤ → ℝ := fun n ↦ |(n : ℝ)| * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * C
  have hg : ∀ n t, t ∈ univ → HasDerivAt (g n) (g' n t) t := fun n t _ ↦ by
    have ho := Real.hasDerivAt_deriv_jacobiTheta₂Cos_left_right hyα ((n : ℝ) * t)
    rw [← ho.deriv, Real.deriv_right_deriv_jacobiTheta₂Cos_left_eq_deriv_left_deriv_right hyα] at ho
    exact ((ho.comp t (by simpa using (hasDerivAt_id t).const_mul (n : ℝ))).const_mul
      _).congr_deriv (by dsimp [g']; ring)
  have hg' : ∀ n t, t ∈ univ → ‖g' n t‖ ≤ u n := fun n t _ ↦ by
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_deriv_fst_deriv_snd_jacobiTheta₂Cos_le hyα _)
      (by positivity)
  have hu : Summable u :=
    ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 1 (mul_pos hα hy)).mul_right C).congr
      fun n ↦ by simp only [u, pow_one, show -Real.pi * (n : ℝ) ^ 2 * (α * y) =
        -α * Real.pi * y * (n : ℝ) ^ 2 by ring]
  have hs0 : Summable fun n : ℤ ↦ g n x :=
    (summable_int_pow_exp_mul_of_abs_le 0 hα hy fun n ↦
      abs_deriv_fst_jacobiTheta₂Cos_le hyα _).congr fun n ↦ by
      dsimp only [g]; rw [pow_zero, one_mul]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hg hg' (mem_univ x)
    hs0 (mem_univ x)

/-- Jacobi-theta expansion of the negated horizontal derivative
$-\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; x + i y)$ for $\alpha > 0$, $y > 0$, and
$x \in \mathbb{R}$. -/
theorem lemma36 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (x : ℝ) :
    -deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I))) x =
      (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) *
        (Real.pi * α ^ 2 *
            ∑' n : ℤ, (n : ℝ) ^ 3 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
              (-deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * x)) +
          ∑' n : ℤ, (n : ℝ) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
            (-deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) ((n : ℝ) * x)) (y / α))) := by
  have hcomb := (((hasDerivAt_tsum_n_sq_jacobiTheta₂Cos_re hα hy x).const_mul
    (Real.pi * α ^ 2)).fun_add (hasDerivAt_tsum_deriv_fst_jacobiTheta₂Cos_re hα hy x)).const_mul
    ((1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ))
  have hfun : (fun t : ℝ ↦ (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) *
        (Real.pi * α ^ 2 *
            ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
              Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * t) +
          ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
            deriv (fun s : ℝ ↦ Real.jacobiTheta₂Cos s ((n : ℝ) * t)) (y / α))) =
      fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I)) := by
    ext t
    have him : 0 < ((t : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    rw [lemma32_borderline hα (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I)),
      show (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I)).re = t by
        rw [← UpperHalfPlane.coe_re, UpperHalfPlane.ofComplex_apply_of_im_pos him]; simp,
      show (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I)).im = y by
        rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos him]; simp]
  rw [hfun] at hcomb; rw [hcomb.deriv]
  simp only [mul_neg, tsum_neg]; ring

private lemma summable_int_pow_mul_exp_mul_deriv_snd (k : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y)
    (x : ℝ) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      (-deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * x)) :=
  summable_int_pow_exp_mul_of_abs_le k hα hy fun n ↦ by
    rw [abs_neg]; exact abs_deriv_snd_jacobiTheta₂Cos_le (div_pos hy hα) _

private lemma summable_int_pow_mul_exp_mul_deriv_fst_deriv_snd (k : ℕ) {α y : ℝ} (hα : 0 < α)
    (hy : 0 < y) (x : ℝ) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      (-deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) ((n : ℝ) * x)) (y / α)) :=
  summable_int_pow_exp_mul_of_abs_le k hα hy fun n ↦ by
    rw [abs_neg]; exact abs_deriv_fst_deriv_snd_jacobiTheta₂Cos_le (div_pos hy hα) _

private lemma deriv_fst_deriv_jacobiTheta₂Cos_right_neg_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) (-Y)) X =
      -deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X := by
  rw [Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat hX (-Y),
    Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat hX Y, ← mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (-Y) = -(2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y) by
    ring, Real.sin_neg]; ring

private lemma tsum_int_even_zero_eq_two_mul_tsum_nat_succ {f : ℤ → ℝ}
    (hf_even : ∀ n : ℤ, f (-n) = f n) (hf_zero : f 0 = 0) (hs : Summable f) :
    (∑' n : ℤ, f n) = 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hs, hf_zero, zero_add, two_smul, ← two_mul]
  congr 1; exact tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ f (k : ℤ))

private lemma tsum_lemma36_unfold (k : ℕ) {α y x : ℝ}
    {φ : ℝ → ℝ} (hodd : ∀ Y, φ (-Y) = -φ Y)
    (hs : Summable fun n : ℤ ↦ (n : ℝ) ^ (2 * k + 1) *
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * (-φ ((n : ℝ) * x))) :
    (∑' n : ℤ, (n : ℝ) ^ (2 * k + 1) *
        Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * (-φ ((n : ℝ) * x))) =
      2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1) *
        Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
        (-φ (((n + 1 : ℕ) : ℝ) * x)) := by
  simpa only [Int.cast_natCast] using
    tsum_int_even_zero_eq_two_mul_tsum_nat_succ (fun n ↦ by
      rw [Int.cast_neg, Odd.neg_pow ⟨k, rfl⟩]; simp only [neg_sq, neg_mul, hodd, neg_neg]; ring)
      (by simp) hs

/-- Repaired quotient expansion of $-\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; x + i y)$ for
$\alpha > 0$, $y > 0$, and $x \in (0, 1/2)$, establishing both strict positivity of
$-\vartheta_Y(y/\alpha; x)$ and the exact factorization with prefactor $e^{-\alpha \pi y}$. -/
theorem lemma37_repaired {α y x : ℝ} (hα : 0 < α) (hy : 0 < y) (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    0 < -deriv (Real.jacobiTheta₂Cos (y / α)) x ∧
    -deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I))) x =
      (2 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) *
        (-deriv (Real.jacobiTheta₂Cos (y / α)) x) * Real.exp (-α * Real.pi * y) *
        (Real.pi * α ^ 2 *
            (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
              Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
              (deriv (Real.jacobiTheta₂Cos (y / α)) (((n + 2 : ℕ) : ℝ) * x) /
                deriv (Real.jacobiTheta₂Cos (y / α)) x)) +
          deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) (y / α) /
            deriv (Real.jacobiTheta₂Cos (y / α)) x +
          ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
            Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
            (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) (y / α) /
              deriv (Real.jacobiTheta₂Cos (y / α)) x)) := by
  have hyα : 0 < y / α := div_pos hy hα
  have hsin : 0 < Real.sin (2 * Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hθneg : deriv (Real.jacobiTheta₂Cos (y / α)) x < 0 :=
    Real.deriv_jacobiTheta₂Cos_right_neg_of_pos_of_sin_pos hyα hsin
  have hθne : deriv (Real.jacobiTheta₂Cos (y / α)) x ≠ 0 := hθneg.ne
  refine ⟨neg_pos.mpr hθneg, ?_⟩
  rw [lemma36 hα hy x]
  have hs1 := summable_int_pow_mul_exp_mul_deriv_snd 3 hα hy x
  have hs2 : Summable fun n : ℤ ↦ (n : ℝ) ^ 1 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      (-deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) ((n : ℝ) * x)) (y / α)) :=
    summable_int_pow_mul_exp_mul_deriv_fst_deriv_snd 1 hα hy x
  have hts1 := tsum_lemma36_unfold 1 (φ := deriv (Real.jacobiTheta₂Cos (y / α)))
    (fun Y ↦ Real.deriv_jacobiTheta₂Cos_right_neg_right hyα Y) hs1
  have hts2 := tsum_lemma36_unfold 0
    (φ := fun Y ↦ deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) Y) (y / α))
    (fun Y ↦ deriv_fst_deriv_jacobiTheta₂Cos_right_neg_right hyα Y) hs2
  simp only [Nat.mul_one, Nat.mul_zero, zero_add, Nat.reduceAdd, pow_one] at hts1 hts2
  have hs1_nat : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3 *
      Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
      (-deriv (Real.jacobiTheta₂Cos (y / α)) (((n + 1 : ℕ) : ℝ) * x)) := by
    simpa only [Function.comp_def, Int.cast_natCast] using
      hs1.comp_injective (fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦ by omega)
  have hs2_nat : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
      (-deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 1 : ℕ) : ℝ) * x)) (y / α)) := by
    simpa only [Function.comp_def, Int.cast_natCast, pow_one] using
      hs2.comp_injective (fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦ by omega)
  have hfac : ∀ (p : ℕ) (φ : ℝ → ℝ),
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ p *
        Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) * (-φ (((n + 2 : ℕ) : ℝ) * x))) =
      (-deriv (Real.jacobiTheta₂Cos (y / α)) x) * Real.exp (-α * Real.pi * y) *
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ p *
          Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
          (φ (((n + 2 : ℕ) : ℝ) * x) / deriv (Real.jacobiTheta₂Cos (y / α)) x) := by
    intro p φ; rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hexp : Real.exp (-α * Real.pi * y) *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) =
        Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; field_simp [hθne]
  have hfac1 := hfac 3 (deriv (Real.jacobiTheta₂Cos (y / α)))
  have hfac2 := hfac 1 (fun Y ↦ deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) Y) (y / α))
  simp only [pow_one] at hfac2
  rw [hts1, hts2, hs1_nat.tsum_eq_zero_add, hs2_nat.tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, one_pow, one_mul, mul_one]
  rw [hfac1, hfac2, show -deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) (y / α) =
      (-deriv (Real.jacobiTheta₂Cos (y / α)) x) *
        (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) (y / α) /
          deriv (Real.jacobiTheta₂Cos (y / α)) x) by field_simp [hθne]]
  ring

/-! ### 4. Double Sine-Series Expansion -/

/-- Double-series coefficient
$\mathcal{A}_{n, m}(\alpha; y) = n^3 m \left(\alpha^2 e^{-\pi y (\alpha n^2 + m^2 / \alpha)}
- e^{-\pi y (\alpha m^2 + n^2 / \alpha)}\right)$. -/
def horizCoeffA (n m : ℕ) (α y : ℝ) : ℝ :=
  ((n : ℝ) ^ 3 * (m : ℝ)) *
    (α ^ 2 * Real.exp (-Real.pi * y * (α * (n : ℝ) ^ 2 + (m : ℝ) ^ 2 / α)) -
      Real.exp (-Real.pi * y * (α * (m : ℝ) ^ 2 + (n : ℝ) ^ 2 / α)))

/-- Unapplied definitional unfolding of `horizCoeffA`. -/
lemma horizCoeffA_def (n m : ℕ) :
    horizCoeffA n m = fun α y ↦
      ((n : ℝ) ^ 3 * (m : ℝ)) *
        (α ^ 2 * Real.exp (-Real.pi * y * (α * (n : ℝ) ^ 2 + (m : ℝ) ^ 2 / α)) -
          Real.exp (-Real.pi * y * (α * (m : ℝ) ^ 2 + (n : ℝ) ^ 2 / α))) := by rfl

@[simp]
theorem horizCoeffA_apply (n m : ℕ) (α y : ℝ) :
    horizCoeffA n m α y =
      ((n : ℝ) ^ 3 * (m : ℝ)) *
        (α ^ 2 * Real.exp (-Real.pi * y * (α * (n : ℝ) ^ 2 + (m : ℝ) ^ 2 / α)) -
          Real.exp (-Real.pi * y * (α * (m : ℝ) ^ 2 + (n : ℝ) ^ 2 / α))) := by rfl

/-- Diagonal simplification
$\mathcal{A}_{m, m}(\alpha; y) = (\alpha^2 - 1) m^4 e^{-\pi y m^2 (\alpha + \alpha^{-1})}$. -/
theorem horizCoeffA_diag (m : ℕ) (α y : ℝ) :
    horizCoeffA m m α y =
      (α ^ 2 - 1) * (m : ℝ) ^ 4 * Real.exp (-Real.pi * y * (m : ℝ) ^ 2 * (α + α⁻¹)) := by
  rw [horizCoeffA_apply, show -Real.pi * y * (α * (m : ℝ) ^ 2 + (m : ℝ) ^ 2 / α) =
    -Real.pi * y * (m : ℝ) ^ 2 * (α + α⁻¹) by rw [div_eq_mul_inv]; ring]
  ring

private lemma summable_prod_pow_exp_sin (a b : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (x : ℝ) :
    Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℕ) : ℝ) ^ a * ((p.2 + 1 : ℕ) : ℝ) ^ b *
        Real.exp (-Real.pi * y * (α * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((p.2 + 1 : ℕ) : ℝ) ^ 2 / α)) *
        Real.sin (2 * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by
  have hprod := (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat a (mul_pos hα hy)).mul_of_nonneg
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat b (div_pos hy hα))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hprod.of_norm_bounded fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-Real.pi * y * (α * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
        ((p.2 + 1 : ℕ) : ℝ) ^ 2 / α)) =
      Real.exp (-Real.pi * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * (α * y)) *
        Real.exp (-Real.pi * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * (y / α)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_eq (by ring)

private lemma summable_prod_horizCoeffA_sin {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (x : ℝ) :
    Summable fun p : ℕ × ℕ ↦
      horizCoeffA (p.1 + 1) (p.2 + 1) α y *
        Real.sin (2 * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by
  have hA := (summable_prod_pow_exp_sin 3 1 hα hy x).mul_left (α ^ 2)
  have hB : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * y * (α * ((p.2 + 1 : ℕ) : ℝ) ^ 2 +
          ((p.1 + 1 : ℕ) : ℝ) ^ 2 / α)) *
        Real.sin (2 * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by
    refine ((summable_prod_pow_exp_sin 1 3 hα hy x).comp_injective Prod.swap_injective).congr
      fun ⟨n, m⟩ ↦ ?_
    simp only [Function.comp_def, Prod.swap_prod_mk, pow_one]; congr 1 <;> [ring; (congr 1; ring)]
  refine (hA.sub hB).congr fun p ↦ ?_; rw [horizCoeffA_apply, pow_one]; ring

/-- Double sine-series expansion of $-\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; x + i y)$
for $\alpha > 0$, $y > 0$, and $x \in \mathbb{R}$. -/
theorem lemma38 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (x : ℝ) :
    -deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I))) x =
      8 * Real.pi * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) *
        ∑' n : ℕ, ∑' m : ℕ,
          horizCoeffA (n + 1) (m + 1) α y *
            Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
  have hyα : 0 < y / α := div_pos hy hα
  rw [lemma36 hα hy x]
  have hs2 : Summable fun n : ℤ ↦ (n : ℝ) ^ 1 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      (-deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) ((n : ℝ) * x)) (y / α)) :=
    summable_int_pow_mul_exp_mul_deriv_fst_deriv_snd 1 hα hy x
  have hts1 := tsum_lemma36_unfold 1 (φ := deriv (Real.jacobiTheta₂Cos (y / α)))
    (fun Y ↦ Real.deriv_jacobiTheta₂Cos_right_neg_right hyα Y)
    (summable_int_pow_mul_exp_mul_deriv_snd 3 hα hy x)
  have hts2 := tsum_lemma36_unfold 0
    (φ := fun Y ↦ deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) Y) (y / α))
    (fun Y ↦ deriv_fst_deriv_jacobiTheta₂Cos_right_neg_right hyα Y) hs2
  simp only [Nat.mul_one, Nat.mul_zero, zero_add, Nat.reduceAdd, pow_one] at hts1 hts2
  let f₁ : ℕ × ℕ → ℝ := fun p ↦
    α ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * y * (α * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + ((p.2 + 1 : ℕ) : ℝ) ^ 2 / α)) *
      Real.sin (2 * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * Real.pi * x)
  let f₂ : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * y * (α * ((p.2 + 1 : ℕ) : ℝ) ^ 2 + ((p.1 + 1 : ℕ) : ℝ) ^ 2 / α)) *
      Real.sin (2 * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * Real.pi * x)
  have hf₁ : Summable f₁ :=
    ((summable_prod_pow_exp_sin 3 1 hα hy x).mul_left (α ^ 2)).congr fun p ↦ by
      dsimp [f₁]; rw [pow_one]; ring
  have hf₂_swap : Summable fun p : ℕ × ℕ ↦ f₂ p.swap :=
    (summable_prod_pow_exp_sin 1 3 hα hy x).congr fun ⟨m, n⟩ ↦ by
      dsimp [f₂]; rw [pow_one]; congr 1 <;> [ring; (congr 1; ring)]
  have hf₂ : Summable f₂ := by
    simpa only [Function.comp_def, Prod.swap_swap] using
      hf₂_swap.comp_injective Prod.swap_injective
  have hf₁_in : ∀ n : ℕ, Summable fun m : ℕ ↦ f₁ (n, m) := fun n ↦ hf₁.prod_factor n
  have hf₂_in : ∀ n : ℕ, Summable fun m : ℕ ↦ f₂ (n, m) := fun n ↦ hf₂.prod_factor n
  have hS1 : Real.pi * α ^ 2 *
      (∑' n : ℤ, (n : ℝ) ^ 3 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        (-deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * x))) =
      8 * Real.pi ^ 2 * ∑' n : ℕ, ∑' m : ℕ, f₁ (n, m) := by
    rw [hts1, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [Real.deriv_jacobiTheta₂Cos_right hyα (((n + 1 : ℕ) : ℝ) * x),
      ← tsum_mul_left, ← tsum_neg, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hexp : Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / α)) =
        Real.exp (-Real.pi * y * (α * ((n + 1 : ℕ) : ℝ) ^ 2 +
          ((m + 1 : ℕ) : ℝ) ^ 2 / α)) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [f₁]
    rw [← hexp, show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * x) =
      2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * x by ring]; ring
  have hS2 : (∑' n : ℤ, (n : ℝ) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        (-deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) ((n : ℝ) * x)) (y / α))) =
      -(8 * Real.pi ^ 2 * ∑' n : ℕ, ∑' m : ℕ, f₂ (n, m)) := by
    have hcomm : (∑' n : ℕ, ∑' m : ℕ, f₂ (n, m)) = ∑' m : ℕ, ∑' n : ℕ, f₂ (n, m) := by
      rw [← hf₂.tsum_prod' hf₂_in, ← (Equiv.prodComm ℕ ℕ).tsum_eq f₂]
      change (∑' p : ℕ × ℕ, f₂ p.swap) = _
      exact hf₂_swap.tsum_prod' fun m ↦ hf₂_swap.prod_factor m
    rw [hcomm, hts2, ← neg_mul, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat hyα (((m + 1 : ℕ) : ℝ) * x),
      ← tsum_mul_left, ← tsum_neg, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : Real.exp (-α * Real.pi * y * ((m + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (y / α)) =
        Real.exp (-Real.pi * y * (α * ((m + 1 : ℕ) : ℝ) ^ 2 +
          ((n + 1 : ℕ) : ℝ) ^ 2 / α)) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [f₂]
    rw [← hexp, show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * x) =
      2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * x by ring]; ring
  have hsub : (∑' n : ℕ, ∑' m : ℕ, f₁ (n, m)) - (∑' n : ℕ, ∑' m : ℕ, f₂ (n, m)) =
      ∑' n : ℕ, ∑' m : ℕ, horizCoeffA (n + 1) (m + 1) α y *
        Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
    rw [← hf₁.tsum_prod' hf₁_in, ← hf₂.tsum_prod' hf₂_in, ← hf₁.tsum_sub hf₂,
      (hf₁.sub hf₂).tsum_prod' fun n ↦ (hf₁_in n).sub (hf₂_in n)]
    refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
    dsimp only [f₁, f₂]; rw [horizCoeffA_apply]; ring
  rw [hS1, hS2, show 8 * Real.pi ^ 2 * (∑' n : ℕ, ∑' m : ℕ, f₁ (n, m)) +
      -(8 * Real.pi ^ 2 * ∑' n : ℕ, ∑' m : ℕ, f₂ (n, m)) =
      8 * Real.pi ^ 2 * ((∑' n : ℕ, ∑' m : ℕ, f₁ (n, m)) -
        ∑' n : ℕ, ∑' m : ℕ, f₂ (n, m)) by ring, hsub, ← mul_assoc]
  congr 1; field_simp [Real.pi_ne_zero]

/-! ### 5. Off-Diagonal Dominance Bounds and Horizontal Monotonicity -/

/-- Off-diagonal tail dominance constant
$B(\alpha_0, y) = \frac{2^6 \alpha_0 \pi y e^{-3 \pi y \alpha_0}}
{1 - 2^6 e^{-5 \pi y \alpha_0}}$. -/
def offDiagConstB (α₀ y : ℝ) : ℝ :=
  2 ^ 6 * α₀ * Real.pi * y * Real.exp (-3 * Real.pi * y * α₀) /
    (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀))

/-- Unapplied definitional unfolding of `offDiagConstB`. -/
lemma offDiagConstB_def :
    offDiagConstB = fun α₀ y ↦
      2 ^ 6 * α₀ * Real.pi * y * Real.exp (-3 * Real.pi * y * α₀) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀)) := by rfl

@[simp]
theorem offDiagConstB_apply (α₀ y : ℝ) :
    offDiagConstB α₀ y =
      2 ^ 6 * α₀ * Real.pi * y * Real.exp (-3 * Real.pi * y * α₀) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀)) := by rfl

private lemma sqrt_three_div_two_gt : (433 / 500 : ℝ) < Real.sqrt 3 / 2 := by
  have h : (433 / 250 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma exp_neg_five_pi_mul_lt_inv_sixty_four {u : ℝ} (hu : (433 / 600 : ℝ) ≤ u) :
    2 ^ 6 * Real.exp (-5 * Real.pi * u) < 1 / 100 := by
  have hexp : Real.exp (-Real.pi * (5 * (433 / 600 : ℝ))) < 1 / 6400 :=
    Real.exp_neg_pi_mul_lt_of_bound (5 * (433 / 600 : ℝ)) (1 / 6400) 4 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hle : Real.exp (-5 * Real.pi * u) ≤ Real.exp (-Real.pi * (5 * (433 / 600 : ℝ))) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  linarith

private lemma mul_exp_neg_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * Real.exp (-b) ≤ a * Real.exp (-a) := by
  have hb : b ≤ a * Real.exp (b - a) :=
    calc b = a + (b - a) := by ring
      _ ≤ a * (1 + (b - a)) := by nlinarith
      _ ≤ a * Real.exp (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - a)]) (by linarith)
  calc b * Real.exp (-b) ≤ a * Real.exp (b - a) * Real.exp (-b) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = a * (Real.exp (b - a) * Real.exp (-b)) := by ring
    _ = a * Real.exp (-a) := by rw [← Real.exp_add]; congr 2; ring

private lemma add_one_mul_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 + b) * Real.exp (-b) ≤ (1 + a) * Real.exp (-a) := by
  have hb : 1 + b ≤ (1 + a) * Real.exp (b - a) :=
    calc 1 + b ≤ (1 + a) * (1 + (b - a)) := by nlinarith
      _ ≤ (1 + a) * Real.exp (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - a)]) (by linarith)
  calc (1 + b) * Real.exp (-b) ≤ (1 + a) * Real.exp (b - a) * Real.exp (-b) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = (1 + a) * (Real.exp (b - a) * Real.exp (-b)) := by ring
    _ = (1 + a) * Real.exp (-a) := by rw [← Real.exp_add]; congr 2; ring

private lemma offDiagConstB_anti_prod {u₁ u₂ : ℝ} (hu₁ : (433 / 600 : ℝ) ≤ u₁) (hle : u₁ ≤ u₂) :
    2 ^ 6 * Real.pi * u₂ * Real.exp (-3 * Real.pi * u₂) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * u₂)) ≤
      2 ^ 6 * Real.pi * u₁ * Real.exp (-3 * Real.pi * u₁) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * u₁)) := by
  have hden1_pos : 0 < 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * u₁) := by
    linarith [exp_neg_five_pi_mul_lt_inv_sixty_four hu₁]
  have hden2_ge : 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * u₁) ≤
      1 - 2 ^ 6 * Real.exp (-5 * Real.pi * u₂) := by
    have h5 : Real.exp (-5 * Real.pi * u₂) ≤ Real.exp (-5 * Real.pi * u₁) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have h3u : (3 * Real.pi * u₂) * Real.exp (-(3 * Real.pi * u₂)) ≤
      (3 * Real.pi * u₁) * Real.exp (-(3 * Real.pi * u₁)) :=
    mul_exp_neg_le_of_one_le (by nlinarith [Real.pi_gt_d4]) (by nlinarith [Real.pi_pos])
  have hnum_scaled : 2 ^ 6 * Real.pi * u₂ * Real.exp (-3 * Real.pi * u₂) ≤
      2 ^ 6 * Real.pi * u₁ * Real.exp (-3 * Real.pi * u₁) := by
    have hmul := mul_le_mul_of_nonneg_left h3u (by positivity : (0 : ℝ) ≤ 2 ^ 6 / 3)
    rw [show -(3 * Real.pi * u₂) = -3 * Real.pi * u₂ by ring,
      show -(3 * Real.pi * u₁) = -3 * Real.pi * u₁ by ring] at hmul; linarith
  exact div_le_div₀ (by positivity) hnum_scaled hden1_pos hden2_ge

private lemma offDiagConstB_eq_of_prod (α₀ y : ℝ) :
    offDiagConstB α₀ y =
      2 ^ 6 * Real.pi * (α₀ * y) * Real.exp (-3 * Real.pi * (α₀ * y)) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * (α₀ * y))) := by
  rw [offDiagConstB_apply]; congr 1 <;> ring_nf

private lemma offDiagConstB_lt_of_bound {α₀ y u₀ c₃ c₅ B : ℝ}
    (hu₀ : (433 / 600 : ℝ) ≤ u₀) (hu : u₀ ≤ α₀ * y)
    (he3 : Real.exp (-Real.pi * (3 * u₀)) < c₃)
    (he5 : Real.exp (-Real.pi * (5 * u₀)) < c₅)
    (hB0 : 0 < B) (hc5 : 2 ^ 6 * c₅ < 1)
    (hB : 2 ^ 6 * (3.1416 : ℝ) * u₀ * c₃ < B * (1 - 2 ^ 6 * c₅)) :
    offDiagConstB α₀ y < B := by
  rw [offDiagConstB_eq_of_prod]; refine (offDiagConstB_anti_prod hu₀ hu).trans_lt ?_
  rw [show -3 * Real.pi * u₀ = -Real.pi * (3 * u₀) by ring,
    show -5 * Real.pi * u₀ = -Real.pi * (5 * u₀) by ring]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [div_lt_iff₀ (by linarith [exp_neg_five_pi_mul_lt_inv_sixty_four hu₀])]
  have hnum : 2 ^ 6 * Real.pi * u₀ * Real.exp (-Real.pi * (3 * u₀)) <
      2 ^ 6 * (3.1416 : ℝ) * u₀ * c₃ :=
    mul_lt_mul'' (by nlinarith) he3 (by positivity) (Real.exp_pos _).le
  have hden_ge : B * (1 - 2 ^ 6 * c₅) ≤ B * (1 - 2 ^ 6 * Real.exp (-Real.pi * (5 * u₀))) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0.le
  linarith

private lemma inv_le_of_le {α r : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ r) : r⁻¹ ≤ α⁻¹ :=
  inv_anti₀ (by linarith) hα₂

/-- Explicit uniform upper bound $B(\alpha_0, y) < 1 / 10$ for $\alpha \in (1, 11/10]$,
$\alpha_0 \in (\alpha^{-1}, \alpha)$, and $y \ge \sqrt{3} / 2$. -/
theorem offDiagConstB_lt_one_tenth {α α₀ y : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 11 / 10)
    (hα₀ : α₀ ∈ Ioo α⁻¹ α) (hy : Real.sqrt 3 / 2 ≤ y) :
    offDiagConstB α₀ y < 1 / 10 := by
  have hα₀_ge : (10 / 11 : ℝ) ≤ α₀ :=
    (show (10 / 11 : ℝ) = (11 / 10 : ℝ)⁻¹ by norm_num).symm ▸
      (inv_le_of_le hα₁ hα₂).trans hα₀.1.le
  have hy' : (433 / 500 : ℝ) ≤ y := sqrt_three_div_two_gt.le.trans hy
  exact offDiagConstB_lt_of_bound (by norm_num) (by nlinarith)
    (Real.exp_neg_pi_mul_lt_of_bound (3 * (433 / 550 : ℝ)) (613 / 1000000) 5
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (Real.exp_neg_pi_mul_lt_of_bound (5 * (433 / 550 : ℝ)) (7 / 1000000) 4
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)

/-- Explicit uniform upper bound $B(\alpha_0, y) < 1 / 6$ for $\alpha \in (1, 6/5]$,
$\alpha_0 \in (\alpha^{-1}, \alpha)$, and $y \ge \sqrt{3} / 2$. -/
theorem offDiagConstB_lt_one_sixth {α α₀ y : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5)
    (hα₀ : α₀ ∈ Ioo α⁻¹ α) (hy : Real.sqrt 3 / 2 ≤ y) :
    offDiagConstB α₀ y < 1 / 6 := by
  have hα₀_ge : (5 / 6 : ℝ) ≤ α₀ :=
    (show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num).symm ▸ (inv_le_of_le hα₁ hα₂).trans hα₀.1.le
  have hy' : (433 / 500 : ℝ) ≤ y := sqrt_three_div_two_gt.le.trans hy
  exact offDiagConstB_lt_of_bound le_rfl (by nlinarith)
    (Real.exp_neg_pi_mul_lt_of_bound (3 * (433 / 600 : ℝ)) (1128 / 1000000) 5
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (Real.exp_neg_pi_mul_lt_of_bound (5 * (433 / 600 : ℝ)) (16 / 1000000) 4
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)

/-- Explicit uniform upper bound $B(\alpha_0, y) < 9 / 100$ for $\alpha \in (1, 6/5]$,
$\alpha_0 \in (\alpha^{-1}, \alpha)$, and $y \ge 1$. -/
theorem offDiagConstB_lt_nine_hundredths {α α₀ y : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5)
    (hα₀ : α₀ ∈ Ioo α⁻¹ α) (hy : 1 ≤ y) :
    offDiagConstB α₀ y < 9 / 100 := by
  have hα₀_ge : (5 / 6 : ℝ) ≤ α₀ :=
    (show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num).symm ▸ (inv_le_of_le hα₁ hα₂).trans hα₀.1.le
  exact offDiagConstB_lt_of_bound (by norm_num) (by nlinarith)
    (Real.exp_neg_pi_mul_lt_of_bound (3 * (5 / 6 : ℝ)) (1 / 2000) 5
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (Real.exp_neg_pi_mul_lt_of_bound (5 * (5 / 6 : ℝ)) (7 / 1000000) 5
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)

/-- Uniform positivity of `offDiagConstB α₀ y` when $\alpha_0 y \ge 433 / 600$. -/
theorem offDiagConstB_pos {α₀ y : ℝ} (hα₀ : 0 < α₀) (hy : 0 < y)
    (hu : (433 / 600 : ℝ) ≤ α₀ * y) : 0 < offDiagConstB α₀ y := by
  rw [offDiagConstB_eq_of_prod]
  have hden : 0 < 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * (α₀ * y)) := by
    linarith [exp_neg_five_pi_mul_lt_inv_sixty_four hu]
  positivity

private lemma mvt_upper_ratio_bound {α y c : ℝ} (hα : 1 < α) (hc : 0 < c) (hy : 0 < y)
    (hprod : 1 ≤ α⁻¹ * Real.pi * y * c) :
    |α * (α * Real.exp (-Real.pi * y * α * c) - α⁻¹ * Real.exp (-Real.pi * y * α⁻¹ * c)) /
        (α ^ 2 - 1)| ≤
      (α⁻¹ * Real.pi * y * c) * Real.exp (-Real.pi * y * α⁻¹ * c) := by
  have hα_pos : 0 < α := by linarith
  have hinv_lt : α⁻¹ < α := lt_trans (inv_lt_one_of_one_lt₀ hα) hα
  let f : ℝ → ℝ := fun t ↦ t * Real.exp (-Real.pi * y * c * t)
  have hf : ∀ t ∈ Ioo α⁻¹ α,
      HasDerivAt f ((1 - Real.pi * y * c * t) * Real.exp (-Real.pi * y * c * t)) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.pi * y * c * s))
        ((-Real.pi * y * c) * Real.exp (-Real.pi * y * c * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-Real.pi * y * c)).exp
    exact ((hasDerivAt_id t).mul h2).congr_deriv (by simp only [id_eq]; ring)
  obtain ⟨α₀, hα₀, hslope⟩ :=
    exists_hasDerivAt_eq_slope f _ hinv_lt (by dsimp only [f]; fun_prop) hf
  have hquot : α * (α * Real.exp (-Real.pi * y * α * c) -
        α⁻¹ * Real.exp (-Real.pi * y * α⁻¹ * c)) / (α ^ 2 - 1) = (f α - f α⁻¹) / (α - α⁻¹) := by
    dsimp only [f]
    rw [show -Real.pi * y * α * c = -Real.pi * y * c * α by ring,
      show -Real.pi * y * α⁻¹ * c = -Real.pi * y * c * α⁻¹ by ring]
    field_simp [hα_pos.ne', (by nlinarith : α ^ 2 - 1 ≠ 0), sub_ne_zero.mpr hinv_lt.ne']
  rw [hquot, ← hslope]
  have hle_prod : Real.pi * y * c * α⁻¹ ≤ Real.pi * y * c * α₀ :=
    mul_le_mul_of_nonneg_left hα₀.1.le (by positivity)
  rw [abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonpos (by linarith : 1 - Real.pi * y * c * α₀ ≤ 0)]
  have h2 := mul_exp_neg_le_of_one_le (a := Real.pi * y * c * α⁻¹) (b := Real.pi * y * c * α₀)
    (by linarith) hle_prod
  rw [show -(Real.pi * y * c * α₀) = -Real.pi * y * c * α₀ by ring,
    show -(Real.pi * y * c * α⁻¹) = -Real.pi * y * c * α⁻¹ by ring] at h2
  calc -(1 - Real.pi * y * c * α₀) * Real.exp (-Real.pi * y * c * α₀)
      ≤ (Real.pi * y * c * α₀) * Real.exp (-Real.pi * y * c * α₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ (Real.pi * y * c * α⁻¹) * Real.exp (-Real.pi * y * c * α⁻¹) := h2
    _ = (α⁻¹ * Real.pi * y * c) * Real.exp (-Real.pi * y * α⁻¹ * c) := by ring_nf

private lemma mvt_lower_ratio_bound {α y c : ℝ} (hα : 1 < α) (hc : 0 < c) (hy : 0 < y) :
    |α * (α * Real.exp (-Real.pi * y * α⁻¹ * c) - α⁻¹ * Real.exp (-Real.pi * y * α * c)) /
        (α ^ 2 - 1)| ≤
      (α⁻¹ * Real.pi * y * c + 1) * Real.exp (-Real.pi * y * α⁻¹ * c) := by
  have hα_pos : 0 < α := by linarith
  have hinv_lt : α⁻¹ < α := lt_trans (inv_lt_one_of_one_lt₀ hα) hα
  let h : ℝ → ℝ := fun t ↦ t * Real.exp (-Real.pi * y * c / t)
  have hh : ∀ t ∈ Ioo α⁻¹ α,
      HasDerivAt h ((1 + Real.pi * y * c * t⁻¹) * Real.exp (-Real.pi * y * c / t)) t := by
    intro t ht; have ht_pos : 0 < t := lt_trans (inv_pos.mpr hα_pos) ht.1
    have hdiv : HasDerivAt (fun s : ℝ ↦ -Real.pi * y * c / s) (Real.pi * y * c / t ^ 2) t :=
      ((hasDerivAt_inv ht_pos.ne').const_mul (-Real.pi * y * c)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.pi * y * c / s))
        ((Real.pi * y * c / t ^ 2) * Real.exp (-Real.pi * y * c / t)) t := by
      simpa [mul_comm] using hdiv.exp
    exact ((hasDerivAt_id t).mul h2).congr_deriv (by simp only [id_eq]; field_simp [ht_pos.ne'])
  have hh_cont : ContinuousOn h (Icc α⁻¹ α) := fun t ht ↦
    (continuousAt_id.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id
        (lt_of_lt_of_le (inv_pos.mpr hα_pos) ht.1).ne'))).continuousWithinAt
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope h _ hinv_lt hh_cont hh
  have ht₀_pos : 0 < t₀ := lt_trans (inv_pos.mpr hα_pos) ht₀.1
  have hquot : α * (α * Real.exp (-Real.pi * y * α⁻¹ * c) -
        α⁻¹ * Real.exp (-Real.pi * y * α * c)) / (α ^ 2 - 1) = (h α - h α⁻¹) / (α - α⁻¹) := by
    dsimp only [h]
    rw [show -Real.pi * y * c / α = -Real.pi * y * α⁻¹ * c by rw [div_eq_mul_inv]; ring,
      show -Real.pi * y * c / α⁻¹ = -Real.pi * y * α * c by rw [div_inv_eq_mul]; ring]
    field_simp [hα_pos.ne', (by nlinarith : α ^ 2 - 1 ≠ 0), sub_ne_zero.mpr hinv_lt.ne']
  rw [hquot, ← hslope]
  have hα₀_ge : α⁻¹ ≤ t₀⁻¹ := inv_anti₀ ht₀_pos ht₀.2.le
  rw [show -Real.pi * y * c / t₀ = -(Real.pi * y * c * t₀⁻¹) by rw [div_eq_mul_inv]; ring,
    abs_mul, abs_of_pos (by positivity : 0 < 1 + Real.pi * y * c * t₀⁻¹),
    abs_of_pos (Real.exp_pos _)]
  refine (add_one_mul_exp_neg_le (a := Real.pi * y * c * α⁻¹) (b := Real.pi * y * c * t₀⁻¹)
    (by positivity) (mul_le_mul_of_nonneg_left hα₀_ge (by positivity))).trans_eq ?_
  rw [show -(Real.pi * y * c * α⁻¹) = -Real.pi * y * α⁻¹ * c by ring]; ring_nf

private lemma geom_tail_offDiag_bound {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : (433 / 600 : ℝ) ≤ u) :
    Summable (fun k : ℕ ↦
      ((((m + k + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 * ((m + k + 1 : ℕ) : ℝ) ^ 2 * (u * Real.pi) *
        Real.exp (-u * Real.pi * ((2 * m + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)))) ∧
    (∑' k : ℕ,
      ((((m + k + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 * ((m + k + 1 : ℕ) : ℝ) ^ 2 * (u * Real.pi) *
        Real.exp (-u * Real.pi * ((2 * m + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)))) ≤
      2 ^ 6 * Real.pi * u * Real.exp (-3 * Real.pi * u) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * u)) := by
  let a : ℕ → ℝ := fun k ↦
    (((m + k + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 * ((m + k + 1 : ℕ) : ℝ) ^ 2 * (u * Real.pi) *
      Real.exp (-u * Real.pi * ((2 * m + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
  let r : ℝ := 2 ^ 6 * Real.exp (-5 * Real.pi * u)
  have hu_pos : 0 < u := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr₁ : r < 1 := by linarith [exp_neg_five_pi_mul_lt_inv_sixty_four hu]
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by dsimp only [a]; positivity
  have hstep : ∀ k : ℕ, a (k + 1) ≤ r * a k := fun k ↦ by
    have hmk_pos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := by positivity
    have hpow6 : (((m + (k + 1) + 1 : ℕ) : ℝ) / ((m + k + 1 : ℕ) : ℝ)) ^ 6 ≤ 2 ^ 6 := by
      refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hmk_pos).mpr ?_) 6
      exact_mod_cast (by omega : m + (k + 1) + 1 ≤ 2 * (m + k + 1))
    have hexp_diff :
        Real.exp (-u * Real.pi * ((2 * m + (k + 1) + 1 : ℕ) : ℝ) * (((k + 1) + 1 : ℕ) : ℝ)) =
        Real.exp (-u * Real.pi * ((2 * m + 2 * k + 3 : ℕ) : ℝ)) *
          Real.exp (-u * Real.pi * ((2 * m + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_le : Real.exp (-u * Real.pi * ((2 * m + 2 * k + 3 : ℕ) : ℝ)) ≤
        Real.exp (-5 * Real.pi * u) := by
      rw [Real.exp_le_exp]
      have h5 : (5 : ℝ) ≤ ((2 * m + 2 * k + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 5 ≤ 2 * m + 2 * k + 3)
      nlinarith [mul_nonneg hu_pos.le Real.pi_pos.le]
    have hfac : a (k + 1) =
        ((((m + (k + 1) + 1 : ℕ) : ℝ) / ((m + k + 1 : ℕ) : ℝ)) ^ 6 *
          Real.exp (-u * Real.pi * ((2 * m + 2 * k + 3 : ℕ) : ℝ))) * a k := by
      dsimp only [a]; rw [hexp_diff]; field_simp [hm_pos.ne', hmk_pos.ne']
    rw [hfac]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hpow6 hexp_le (Real.exp_pos _).le (by positivity)) (ha_nonneg k)
  obtain ⟨hsum, htsum⟩ := Real.summable_and_tsum_le_geom ha_nonneg (by positivity) hr₁ hstep
  refine ⟨hsum, htsum.trans (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr₁).le)⟩
  have h1 : (((m + 0 + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 ≤ 2 ^ 4 :=
    pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ hm_pos).mpr (by exact_mod_cast (by omega : m + 0 + 1 ≤ 2 * m))) 4
  have h2 : ((m + 0 + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-u * Real.pi * ((2 * m + 0 + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ)) ≤
      2 ^ 2 * Real.exp (-3 * Real.pi * u) := by
    let t : ℝ := (m : ℝ) - 1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have ht : 0 ≤ t := by dsimp only [t]; linarith
    have ht_exp : (1 + t / 2) ^ 2 ≤ Real.exp (2 * u * Real.pi * t) := by
      have h2u : 1 ≤ 2 * u * Real.pi := by nlinarith [Real.pi_gt_d4]
      calc (1 + t / 2) ^ 2 ≤ Real.exp (t / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t / 2)]) 2
        _ = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (2 * u * Real.pi * t) := Real.exp_le_exp.mpr (by nlinarith)
    have hdiff : ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(2 * u * Real.pi * t)) ≤ 4 := by
      rw [show ((m + 1 : ℕ) : ℝ) ^ 2 = 4 * (1 + t / 2) ^ 2 by dsimp only [t]; push_cast; ring,
        mul_assoc]
      calc 4 * ((1 + t / 2) ^ 2 * Real.exp (-(2 * u * Real.pi * t)))
          ≤ 4 * (Real.exp (2 * u * Real.pi * t) * Real.exp (-(2 * u * Real.pi * t))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ht_exp (Real.exp_pos _).le) (by positivity)
        _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp_split :
        Real.exp (-u * Real.pi * ((2 * m + 0 + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ)) =
        Real.exp (-(2 * u * Real.pi * t)) * Real.exp (-3 * Real.pi * u) := by
      rw [← Real.exp_add]; congr 1; dsimp only [t]; push_cast; ring
    rw [hexp_split, show ((m + 0 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) by norm_num, ← mul_assoc]
    calc ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(2 * u * Real.pi * t)) * Real.exp (-3 * Real.pi * u)
        ≤ 4 * Real.exp (-3 * Real.pi * u) := mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le
      _ = 2 ^ 2 * Real.exp (-3 * Real.pi * u) := by norm_num
  dsimp only [a]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ u * Real.pi)]

private lemma exists_Ioo_offDiagConstB_ge {α y R : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5)
    (hy : Real.sqrt 3 / 2 ≤ y) (hR : R < offDiagConstB α⁻¹ y) :
    ∃ α₀ ∈ Ioo α⁻¹ α, R ≤ offDiagConstB α₀ y := by
  have hinv_lt : α⁻¹ < α := lt_trans (inv_lt_one_of_one_lt₀ hα₁) hα₁
  have hinv : (5 / 6 : ℝ) ≤ α⁻¹ :=
    (show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num).symm ▸ inv_le_of_le hα₁ hα₂
  have hu : (433 / 600 : ℝ) ≤ α⁻¹ * y := by
    have hy' : (433 / 500 : ℝ) ≤ y := sqrt_three_div_two_gt.le.trans hy; nlinarith
  have hden : 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α⁻¹) ≠ 0 := by
    have hlt := exp_neg_five_pi_mul_lt_inv_sixty_four hu
    rw [show -5 * Real.pi * (α⁻¹ * y) = -5 * Real.pi * y * α⁻¹ by ring] at hlt; linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ offDiagConstB t y) α⁻¹ := by
    rw [offDiagConstB_def]; exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
  obtain ⟨ε, hε, hball⟩ :=
    Metric.continuousAt_iff.mp hcont (offDiagConstB α⁻¹ y - R) (sub_pos.mpr hR)
  let δ : ℝ := min (ε / 2) ((α - α⁻¹) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hinv_lt))
  refine ⟨α⁻¹ + δ, ⟨by linarith, by linarith [min_le_right (ε / 2) ((α - α⁻¹) / 2)]⟩, ?_⟩
  have hdist : dist (α⁻¹ + δ) α⁻¹ < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    linarith [min_le_left (ε / 2) ((α - α⁻¹) / 2)]
  have hlt := hball hdist; rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]

private lemma abs_tsum_lt_tsum_mul_of_lt_zero {g a : ℕ → ℝ} {P : ℝ}
    (ha : Summable a) (hle : ∀ k : ℕ, |g k| ≤ a k * P) (hlt0 : |g 0| < a 0 * P) :
    |∑' k : ℕ, g k| < (∑' k : ℕ, a k) * P := by
  have hg_abs : Summable fun k : ℕ ↦ |g k| :=
    (ha.mul_right P).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
  have hg_norm : Summable fun k : ℕ ↦ ‖g k‖ := by simpa only [Real.norm_eq_abs] using hg_abs
  calc |∑' k : ℕ, g k|
      ≤ ∑' k : ℕ, |g k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg_norm
    _ = |g 0| + ∑' k : ℕ, |g (k + 1)| := hg_abs.tsum_eq_zero_add
    _ < a 0 * P + ∑' k : ℕ, (a (k + 1) * P) := add_lt_add_of_lt_of_le hlt0
        ((hg_abs.comp_injective (add_left_injective 1)).tsum_le_tsum
          (fun k ↦ hle (k + 1)) ((ha.mul_right P).comp_injective (add_left_injective 1)))
    _ = ∑' k : ℕ, (a k * P) := (ha.mul_right P).tsum_eq_zero_add.symm
    _ = (∑' k : ℕ, a k) * P := tsum_mul_right

private lemma abs_sin_two_mul_mul_pi_le (a b : ℕ) {x : ℝ}
    (hsin : 0 < Real.sin (2 * Real.pi * x)) :
    |Real.sin (2 * (a : ℝ) * (b : ℝ) * Real.pi * x)| ≤
      (a : ℝ) * (b : ℝ) * Real.sin (2 * Real.pi * x) := by
  rw [show 2 * (a : ℝ) * (b : ℝ) * Real.pi * x = ((a * b : ℕ) : ℝ) * (2 * Real.pi * x) by
    push_cast; ring]
  refine (Real.abs_sin_nat_mul_le (a * b) (2 * Real.pi * x)).trans_eq ?_
  rw [abs_of_pos hsin]; push_cast; ring

private lemma offDiag_tail_finish {α y P : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5)
    (hy : Real.sqrt 3 / 2 ≤ y) (hP_pos : 0 < P) {g a : ℕ → ℝ}
    (ha_sum : Summable a) (ha_le : ∑' k : ℕ, a k ≤
      2 ^ 6 * Real.pi * (α⁻¹ * y) * Real.exp (-3 * Real.pi * (α⁻¹ * y)) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * (α⁻¹ * y))))
    (hterm_lt : ∀ k : ℕ, |g k| < a k * P) :
    ∃ α₀ ∈ Ioo α⁻¹ α, |∑' k : ℕ, g k| ≤ offDiagConstB α₀ y * P := by
  have hsum_lt : |∑' k : ℕ, g k| < offDiagConstB α⁻¹ y * P := by
    refine (abs_tsum_lt_tsum_mul_of_lt_zero ha_sum (fun k ↦ (hterm_lt k).le)
      (hterm_lt 0)).trans_le ?_
    rw [offDiagConstB_eq_of_prod]; exact mul_le_mul_of_nonneg_right ha_le hP_pos.le
  obtain ⟨α₀, hα₀, hB⟩ :=
    exists_Ioo_offDiagConstB_ge hα₁ hα₂ hy ((div_lt_iff₀ hP_pos).mpr hsum_lt)
  refine ⟨α₀, hα₀, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hB hP_pos.le
  rw [div_mul_cancel₀ _ hP_pos.ne'] at hmul; exact hmul

/-- Repaired upper-triangular off-diagonal dominance bound for
$\sum_{n > m} \mathcal{A}_{n, m}(\alpha; y) \sin(2 m n \pi x)$ when $\alpha \in (1, 6/5]$,
$y \ge \sqrt{3}/2$, $x \in (0, 1/2)$, and $m \ge 1$. -/
theorem lemma310_repaired {α y x : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5)
    (hy : Real.sqrt 3 / 2 ≤ y) (hx0 : 0 < x) (hx1 : x < 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ α₀ ∈ Ioo α⁻¹ α,
      |∑' k : ℕ, horizCoeffA (m + k + 1) m α y *
          Real.sin (2 * (m : ℝ) * ((m + k + 1 : ℕ) : ℝ) * Real.pi * x)| ≤
        offDiagConstB α₀ y * horizCoeffA m m α y *
          ((m : ℝ) ^ 2 * Real.sin (2 * Real.pi * x)) := by
  have hα_pos : 0 < α := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by linarith [sqrt_three_div_two_gt]) hy
  have hu : (433 / 600 : ℝ) ≤ α⁻¹ * y := by
    have hinv : (5 / 6 : ℝ) ≤ α⁻¹ :=
      (show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num).symm ▸ inv_le_of_le hα₁ hα₂
    have hy' : (433 / 500 : ℝ) ≤ y := sqrt_three_div_two_gt.le.trans hy; nlinarith
  have hsin : 0 < Real.sin (2 * Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdiag_pos : 0 < horizCoeffA m m α y := by
    rw [horizCoeffA_diag]; have hαsq : 0 < α ^ 2 - 1 := by nlinarith
    positivity
  let P : ℝ := horizCoeffA m m α y * ((m : ℝ) ^ 2 * Real.sin (2 * Real.pi * x))
  have hP_pos : 0 < P := by positivity
  let a : ℕ → ℝ := fun k ↦
    (((m + k + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 * ((m + k + 1 : ℕ) : ℝ) ^ 2 *
      ((α⁻¹ * y) * Real.pi) *
      Real.exp (-(α⁻¹ * y) * Real.pi * ((2 * m + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
  let g : ℕ → ℝ := fun k ↦
    horizCoeffA (m + k + 1) m α y *
      Real.sin (2 * (m : ℝ) * ((m + k + 1 : ℕ) : ℝ) * Real.pi * x)
  have hterm_lt : ∀ k : ℕ, |g k| < a k * P := fun k ↦ by
    let c : ℝ := ((2 * m + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
    have hc_eq : c = ((m + k + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2 := by dsimp only [c]; push_cast; ring
    have hc_ge : 3 ≤ c := by
      dsimp only [c]
      have h1 : (3 : ℝ) ≤ ((2 * m + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ 2 * m + k + 1)
      have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      nlinarith
    have hc_lt : c < ((m + k + 1 : ℕ) : ℝ) ^ 2 := by rw [hc_eq]; nlinarith [sq_pos_of_pos hm_pos]
    have hfac : horizCoeffA (m + k + 1) m α y =
        horizCoeffA m m α y * (((m + k + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) *
          (α * (α * Real.exp (-Real.pi * y * α * c) -
            α⁻¹ * Real.exp (-Real.pi * y * α⁻¹ * c)) / (α ^ 2 - 1)) := by
      rw [horizCoeffA_apply, horizCoeffA_diag]
      have he1 : Real.exp (-Real.pi * y * (α * ((m + k + 1 : ℕ) : ℝ) ^ 2 + (m : ℝ) ^ 2 / α)) =
          Real.exp (-Real.pi * y * (m : ℝ) ^ 2 * (α + α⁻¹)) *
            Real.exp (-Real.pi * y * α * c) := by
        rw [← Real.exp_add, hc_eq]; congr 1; rw [div_eq_mul_inv]; ring
      have he2 : Real.exp (-Real.pi * y * (α * (m : ℝ) ^ 2 + ((m + k + 1 : ℕ) : ℝ) ^ 2 / α)) =
          Real.exp (-Real.pi * y * (m : ℝ) ^ 2 * (α + α⁻¹)) *
            Real.exp (-Real.pi * y * α⁻¹ * c) := by
        rw [← Real.exp_add, hc_eq]; congr 1; rw [div_eq_mul_inv]; ring
      rw [he1, he2]; field_simp [hα_pos.ne', hm_pos.ne', (by nlinarith : α ^ 2 - 1 ≠ 0)]
    have hprod : 1 ≤ α⁻¹ * Real.pi * y * c := by
      have hupi : 2 < α⁻¹ * y * Real.pi := by nlinarith [Real.pi_gt_d4]
      nlinarith
    have hmvt := mvt_upper_ratio_bound hα₁ (by linarith : 0 < c) hy_pos hprod
    have hsin_k := abs_sin_two_mul_mul_pi_le m (m + k + 1) hsin
    dsimp only [g]
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_pos hdiag_pos,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3)]
    have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul hmvt hsin_k (abs_nonneg _) (by positivity))
      (by positivity : 0 ≤ horizCoeffA m m α y * (((m + k + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3))
    have hle1 : horizCoeffA m m α y * (((m + k + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) *
        |α * (α * Real.exp (-Real.pi * y * α * c) -
          α⁻¹ * Real.exp (-Real.pi * y * α⁻¹ * c)) / (α ^ 2 - 1)| *
        |Real.sin (2 * (m : ℝ) * ((m + k + 1 : ℕ) : ℝ) * Real.pi * x)| ≤
        ((((m + k + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 * c * ((α⁻¹ * y) * Real.pi) *
          Real.exp (-Real.pi * y * α⁻¹ * c)) * P := by
      refine (le_of_eq_of_le (by ring) hm2).trans_eq ?_
      dsimp only [P]; field_simp [hm_pos.ne']
    refine hle1.trans_lt ?_; dsimp only [a]
    rw [show -(α⁻¹ * y) * Real.pi * ((2 * m + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      -Real.pi * y * α⁻¹ * c by dsimp only [c]; ring]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hc_lt (by positivity)) (by positivity)) (Real.exp_pos _)) hP_pos
  obtain ⟨ha_sum, ha_le⟩ := geom_tail_offDiag_bound hm hu
  obtain ⟨α₀, hα₀, hB⟩ := offDiag_tail_finish hα₁ hα₂ hy hP_pos ha_sum ha_le hterm_lt
  dsimp only [g, P] at hB
  exact ⟨α₀, hα₀, by simpa only [mul_assoc] using hB⟩

/-- Repaired lower-triangular off-diagonal dominance bound for
$\sum_{m > n} \mathcal{A}_{n, m}(\alpha; y) \sin(2 m n \pi x)$ when $\alpha \in (1, 6/5]$,
$y \ge \sqrt{3}/2$, $x \in (0, 1/2)$, and $n \ge 1$. -/
theorem lemma311_repaired {α y x : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5)
    (hy : Real.sqrt 3 / 2 ≤ y) (hx0 : 0 < x) (hx1 : x < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α₀ ∈ Ioo α⁻¹ α,
      |∑' k : ℕ, horizCoeffA n (n + k + 1) α y *
          Real.sin (2 * ((n + k + 1 : ℕ) : ℝ) * (n : ℝ) * Real.pi * x)| ≤
        offDiagConstB α₀ y * horizCoeffA n n α y *
          ((n : ℝ) ^ 2 * Real.sin (2 * Real.pi * x)) := by
  have hα_pos : 0 < α := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by linarith [sqrt_three_div_two_gt]) hy
  have hu : (433 / 600 : ℝ) ≤ α⁻¹ * y := by
    have hinv : (5 / 6 : ℝ) ≤ α⁻¹ :=
      (show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num).symm ▸ inv_le_of_le hα₁ hα₂
    have hy' : (433 / 500 : ℝ) ≤ y := sqrt_three_div_two_gt.le.trans hy; nlinarith
  have hsin : 0 < Real.sin (2 * Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiag_pos : 0 < horizCoeffA n n α y := by
    rw [horizCoeffA_diag]; have hαsq : 0 < α ^ 2 - 1 := by nlinarith
    positivity
  let P : ℝ := horizCoeffA n n α y * ((n : ℝ) ^ 2 * Real.sin (2 * Real.pi * x))
  have hP_pos : 0 < P := by positivity
  let a : ℕ → ℝ := fun k ↦
    (((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4 * ((n + k + 1 : ℕ) : ℝ) ^ 2 *
      ((α⁻¹ * y) * Real.pi) *
      Real.exp (-(α⁻¹ * y) * Real.pi * ((2 * n + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
  let g : ℕ → ℝ := fun k ↦
    horizCoeffA n (n + k + 1) α y *
      Real.sin (2 * ((n + k + 1 : ℕ) : ℝ) * (n : ℝ) * Real.pi * x)
  have hterm_lt : ∀ k : ℕ, |g k| < a k * P := fun k ↦ by
    let c : ℝ := ((2 * n + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
    have hc_eq : c = ((n + k + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 := by dsimp only [c]; push_cast; ring
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hfac : horizCoeffA n (n + k + 1) α y =
        horizCoeffA n n α y * (((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) *
          (α * (α * Real.exp (-Real.pi * y * α⁻¹ * c) -
            α⁻¹ * Real.exp (-Real.pi * y * α * c)) / (α ^ 2 - 1)) := by
      rw [horizCoeffA_apply, horizCoeffA_diag]
      have he1 : Real.exp (-Real.pi * y * (α * (n : ℝ) ^ 2 + ((n + k + 1 : ℕ) : ℝ) ^ 2 / α)) =
          Real.exp (-Real.pi * y * (n : ℝ) ^ 2 * (α + α⁻¹)) *
            Real.exp (-Real.pi * y * α⁻¹ * c) := by
        rw [← Real.exp_add, hc_eq]; congr 1; rw [div_eq_mul_inv]; ring
      have he2 : Real.exp (-Real.pi * y * (α * ((n + k + 1 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2 / α)) =
          Real.exp (-Real.pi * y * (n : ℝ) ^ 2 * (α + α⁻¹)) *
            Real.exp (-Real.pi * y * α * c) := by
        rw [← Real.exp_add, hc_eq]; congr 1; rw [div_eq_mul_inv]; ring
      rw [he1, he2]; field_simp [hα_pos.ne', hn_pos.ne', (by nlinarith : α ^ 2 - 1 ≠ 0)]
    have hmvt := mvt_lower_ratio_bound hα₁ hc_pos hy_pos
    have hsin_k := abs_sin_two_mul_mul_pi_le (n + k + 1) n hsin
    dsimp only [g]
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_pos hdiag_pos,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + k + 1 : ℕ) : ℝ) / (n : ℝ))]
    have hpow_le : (((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 ≤
        (((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4 := by
      have hge1 : 1 ≤ ((n + k + 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [one_le_div hn_pos]; exact_mod_cast (by omega : n ≤ n + k + 1)
      nlinarith [sq_nonneg (((n + k + 1 : ℕ) : ℝ) / (n : ℝ) - 1)]
    have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul hmvt hsin_k (abs_nonneg _) (by positivity))
      (by positivity : 0 ≤ horizCoeffA n n α y * (((n + k + 1 : ℕ) : ℝ) / (n : ℝ)))
    have hle1 : horizCoeffA n n α y * (((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) *
        |α * (α * Real.exp (-Real.pi * y * α⁻¹ * c) -
          α⁻¹ * Real.exp (-Real.pi * y * α * c)) / (α ^ 2 - 1)| *
        |Real.sin (2 * ((n + k + 1 : ℕ) : ℝ) * (n : ℝ) * Real.pi * x)| ≤
        ((((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4 * (α⁻¹ * Real.pi * y * c + 1) *
          Real.exp (-Real.pi * y * α⁻¹ * c)) * P := by
      refine (le_of_eq_of_le (by ring) hm2).trans ?_
      rw [show horizCoeffA n n α y * (((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) *
          ((α⁻¹ * Real.pi * y * c + 1) * Real.exp (-Real.pi * y * α⁻¹ * c) *
            (((n + k + 1 : ℕ) : ℝ) * (n : ℝ) * Real.sin (2 * Real.pi * x))) =
          ((((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 * (α⁻¹ * Real.pi * y * c + 1) *
            Real.exp (-Real.pi * y * α⁻¹ * c)) * P by dsimp only [P]; field_simp [hn_pos.ne']]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          (Real.exp_pos _).le) hP_pos.le
    refine hle1.trans_lt ?_; dsimp only [a]
    rw [show -(α⁻¹ * y) * Real.pi * ((2 * n + k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      -Real.pi * y * α⁻¹ * c by dsimp only [c]; ring]
    have hc_strict : α⁻¹ * Real.pi * y * c + 1 <
        ((n + k + 1 : ℕ) : ℝ) ^ 2 * ((α⁻¹ * y) * Real.pi) := by
      rw [hc_eq]
      have h1 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : 2 < (α⁻¹ * y) * Real.pi := by nlinarith [Real.pi_gt_d4]
      nlinarith
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)) hP_pos
    rw [mul_assoc ((((n + k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4)]
    exact mul_lt_mul_of_pos_left hc_strict (by positivity)
  obtain ⟨ha_sum, ha_le⟩ := geom_tail_offDiag_bound hn hu
  obtain ⟨α₀, hα₀, hB⟩ := offDiag_tail_finish hα₁ hα₂ hy hP_pos ha_sum ha_le hterm_lt
  dsimp only [g, P] at hB
  exact ⟨α₀, hα₀, by simpa only [mul_assoc] using hB⟩

private def natProdSplitEquiv : ℕ ⊕ (ℕ × ℕ ⊕ ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | Sum.inl d => (d, d)
    | Sum.inr (Sum.inl (m, k)) => (m + k + 1, m)
    | Sum.inr (Sum.inr (n, k)) => (n, n + k + 1)
  invFun p :=
    if h1 : p.1 = p.2 then Sum.inl p.1
    else if h2 : p.2 < p.1 then Sum.inr (Sum.inl (p.2, p.1 - p.2 - 1))
    else Sum.inr (Sum.inr (p.1, p.2 - p.1 - 1))
  left_inv x := by
    rcases x with d | ⟨m, k⟩ | ⟨n, k⟩
    · simp
    · simp [show m + k + 1 ≠ m by omega, show m < m + k + 1 by omega]; omega
    · simp [show n ≠ n + k + 1 by omega, show ¬ n + k + 1 < n by omega]; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    by_cases h1 : a = b
    · simp [h1]
    · by_cases h2 : b < a
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

private lemma tsum_prod_split_diag_offDiag {F : ℕ × ℕ → ℝ} (hF : Summable F) :
    (∑' n : ℕ, ∑' m : ℕ, F (n, m)) =
      (∑' d : ℕ, F (d, d)) +
        (∑' m : ℕ, ∑' k : ℕ, F (m + k + 1, m)) +
        (∑' n : ℕ, ∑' k : ℕ, F (n, n + k + 1)) := by
  have hS : Summable (F ∘ natProdSplitEquiv) := natProdSplitEquiv.summable_iff.mpr hF
  have hL : Summable ((F ∘ natProdSplitEquiv) ∘ Sum.inl) := hS.comp_injective Sum.inl_injective
  have hR : Summable ((F ∘ natProdSplitEquiv) ∘ Sum.inr) := hS.comp_injective Sum.inr_injective
  have hR1 : Summable (((F ∘ natProdSplitEquiv) ∘ Sum.inr) ∘ Sum.inl) :=
    hR.comp_injective Sum.inl_injective
  have hR2 : Summable (((F ∘ natProdSplitEquiv) ∘ Sum.inr) ∘ Sum.inr) :=
    hR.comp_injective Sum.inr_injective
  rw [← hF.tsum_prod' fun n ↦ hF.prod_factor n, ← natProdSplitEquiv.tsum_eq F]
  change ∑' c, (F ∘ natProdSplitEquiv) c = _
  rw [hL.tsum_sum hR]
  change (∑' x, ((F ∘ natProdSplitEquiv) ∘ Sum.inl) x) +
      (∑' y, ((F ∘ natProdSplitEquiv) ∘ Sum.inr) y) = _
  rw [hR1.tsum_sum hR2]
  change _ + ((∑' p, (((F ∘ natProdSplitEquiv) ∘ Sum.inr) ∘ Sum.inl) p) +
      (∑' p, (((F ∘ natProdSplitEquiv) ∘ Sum.inr) ∘ Sum.inr) p)) = _
  rw [hR1.tsum_prod' fun m ↦ hR1.prod_factor m, hR2.tsum_prod' fun n ↦ hR2.prod_factor n]
  simp only [Function.comp_def, natProdSplitEquiv, Equiv.coe_fn_mk]; ring

private lemma diag_tail_pow6_bound {w : ℝ} (hw : (433 / 250 : ℝ) ≤ w) :
    Summable (fun j : ℕ ↦
      ((j + 2 : ℕ) : ℝ) ^ 6 * Real.exp (-Real.pi * w * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) ∧
    (∑' j : ℕ,
      ((j + 2 : ℕ) : ℝ) ^ 6 * Real.exp (-Real.pi * w * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) <
      1 / 100 := by
  let b : ℕ → ℝ := fun j ↦
    ((j + 2 : ℕ) : ℝ) ^ 6 * Real.exp (-Real.pi * w * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))
  let r : ℝ := 12 * Real.exp (-5 * Real.pi * (433 / 250 : ℝ))
  have hw_pos : 0 < w := by linarith
  have he5 : Real.exp (-Real.pi * (5 * (433 / 250 : ℝ))) < 1 / 1200 :=
    Real.exp_neg_pi_mul_lt_of_bound (5 * (433 / 250 : ℝ)) (1 / 1200) 5
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr₁ : r < 1 / 100 := by
    dsimp only [r]
    rw [show -5 * Real.pi * (433 / 250 : ℝ) = -Real.pi * (5 * (433 / 250 : ℝ)) by ring]; linarith
  have hb_nonneg : ∀ j : ℕ, 0 ≤ b j := fun j ↦ by dsimp only [b]; positivity
  have hstep : ∀ j : ℕ, b (j + 1) ≤ r * b j := fun j ↦ by
    have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hpow : (((j + 1 + 2 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) ^ 6 ≤ 12 := by
      have hle : ((j + 1 + 2 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ 3 / 2 := by
        rw [div_le_iff₀ hj2]; push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) hle 6).trans (by norm_num)
    have hexp_diff :
        Real.exp (-Real.pi * w * (((j + 1 + 2 : ℕ) : ℝ) ^ 2 - 1)) =
        Real.exp (-Real.pi * w * ((2 * j + 5 : ℕ) : ℝ)) *
          Real.exp (-Real.pi * w * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_le : Real.exp (-Real.pi * w * ((2 * j + 5 : ℕ) : ℝ)) ≤
        Real.exp (-5 * Real.pi * (433 / 250 : ℝ)) := by
      rw [Real.exp_le_exp]
      have h5 : (5 : ℝ) ≤ ((2 * j + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * j + 5)
      have h1 : (433 / 250 : ℝ) * 5 ≤ w * ((2 * j + 5 : ℕ) : ℝ) :=
        mul_le_mul hw h5 (by norm_num) (by linarith)
      nlinarith [Real.pi_pos]
    have hfac : b (j + 1) =
        ((((j + 1 + 2 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) ^ 6 *
          Real.exp (-Real.pi * w * ((2 * j + 5 : ℕ) : ℝ))) * b j := by
      dsimp only [b]; rw [hexp_diff]; field_simp [hj2.ne']
    rw [hfac]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hpow hexp_le (Real.exp_pos _).le (by positivity)) (hb_nonneg j)
  obtain ⟨hsum, htsum⟩ :=
    Real.summable_and_tsum_le_geom hb_nonneg (by positivity) (by linarith : r < 1) hstep
  refine ⟨hsum, htsum.trans_lt ?_⟩; rw [div_lt_iff₀ (by linarith)]
  have hb0 : b 0 < 64 * (1 / 10000 : ℝ) := by
    dsimp only [b]
    have he3 : Real.exp (-Real.pi * (3 * (433 / 250 : ℝ))) < 1 / 10000 :=
      Real.exp_neg_pi_mul_lt_of_bound (3 * (433 / 250 : ℝ)) (1 / 10000) 5
        (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hle : Real.exp (-Real.pi * w * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
        Real.exp (-Real.pi * (3 * (433 / 250 : ℝ))) := by
      rw [Real.exp_le_exp]; push_cast; nlinarith [Real.pi_pos]
    rw [show ((0 + 2 : ℕ) : ℝ) ^ 6 = 64 by norm_num]; linarith [hle.trans_lt he3]
  linarith

private lemma abs_tsum_le_tsum_of_abs_le {g h : ℕ → ℝ} (hh : Summable h)
    (hle : ∀ k : ℕ, |g k| ≤ h k) : |∑' k : ℕ, g k| ≤ ∑' k : ℕ, h k := by
  have hs : Summable fun k : ℕ ↦ ‖g k‖ := hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ by simpa only [Real.norm_eq_abs] using hle k
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs).trans ?_
  exact hs.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hle k) hh

/-- Quantitative lower bound on the double sine series of $-\partial_x \mathcal{W}_{1/(2\pi)}$
for $\alpha \in (1, 11/10]$ and $z \in \mathcal{D}_{\mathcal{G}}$. -/
theorem lemma39_lower_bound {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 11 / 10) {z : ℍ} (hz : z ∈ fdG) :
    (1 / 2) * (α ^ 2 - 1) * Real.exp (-Real.pi * z.im * (α + α⁻¹)) *
        Real.sin (2 * Real.pi * z.re) ≤
      ∑' n : ℕ, ∑' m : ℕ,
        horizCoeffA (n + 1) (m + 1) α z.im *
          Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * z.re) := by
  let x : ℝ := z.re; let y : ℝ := z.im
  have hα_pos : 0 < α := by linarith
  have hx0 : 0 < x := (mem_fdG_iff z).mp hz |>.2.1
  have hx1 : x < 1 / 2 := (mem_fdG_iff z).mp hz |>.2.2
  have hy_gt : Real.sqrt 3 / 2 < y := im_gt_sqrt_three_div_two_of_mem_fdG hz
  have hy_ge : Real.sqrt 3 / 2 ≤ y := hy_gt.le
  have hsin : 0 < Real.sin (2 * Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hαsq : 0 < α ^ 2 - 1 := by nlinarith
  let P₀ : ℝ := (α ^ 2 - 1) * Real.exp (-Real.pi * y * (α + α⁻¹)) * Real.sin (2 * Real.pi * x)
  have hP₀_pos : 0 < P₀ := by positivity
  let F : ℕ × ℕ → ℝ := fun p ↦
    horizCoeffA (p.1 + 1) (p.2 + 1) α y *
      Real.sin (2 * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * Real.pi * x)
  have hF : Summable F := summable_prod_horizCoeffA_sin hα_pos z.im_pos x
  rw [show (∑' n : ℕ, ∑' m : ℕ, horizCoeffA (n + 1) (m + 1) α y *
      Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * x)) =
      ∑' n : ℕ, ∑' m : ℕ, F (n, m) from rfl, tsum_prod_split_diag_offDiag hF]
  let D : ℕ → ℝ := fun d ↦
    horizCoeffA (d + 1) (d + 1) α y * (((d + 1 : ℕ) : ℝ) ^ 2 * Real.sin (2 * Real.pi * x))
  let b : ℕ → ℝ := fun j ↦
    ((j + 2 : ℕ) : ℝ) ^ 6 * Real.exp (-Real.pi * (y * (α + α⁻¹)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))
  have hw_ge : (433 / 250 : ℝ) ≤ y * (α + α⁻¹) := by
    have hmul : 2 * α ≤ α * (α + α⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ hα_pos.ne']; nlinarith [sq_nonneg (α - 1)]
    have hy' : (433 / 500 : ℝ) < y := sqrt_three_div_two_gt.trans hy_gt; nlinarith
  obtain ⟨hb_sum, hb_lt⟩ := diag_tail_pow6_bound hw_ge
  have hD_succ : ∀ j : ℕ, D (j + 1) = P₀ * b j := fun j ↦ by
    dsimp only [D, P₀, b]; rw [horizCoeffA_diag]
    have hexp : Real.exp (-Real.pi * y * ((j + 1 + 1 : ℕ) : ℝ) ^ 2 * (α + α⁻¹)) =
        Real.exp (-Real.pi * y * (α + α⁻¹)) *
          Real.exp (-Real.pi * (y * (α + α⁻¹)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]; push_cast; ring
  have hD0 : D 0 = P₀ := by dsimp only [D, P₀]; rw [horizCoeffA_diag]; simp
  have hD_sum : Summable D := by
    rw [← summable_nat_add_iff 1]; exact (hb_sum.mul_left P₀).congr fun j ↦ (hD_succ j).symm
  have hD_tsum : (∑' d : ℕ, D d) = P₀ + P₀ * ∑' j : ℕ, b j := by
    rw [hD_sum.tsum_eq_zero_add, hD0]; congr 1; rw [← tsum_mul_left]; exact tsum_congr hD_succ
  have hD_nonneg : ∀ d : ℕ, 0 ≤ D d := fun d ↦ by
    dsimp only [D]; rw [horizCoeffA_diag]; positivity
  have hup_row : ∀ m : ℕ, |∑' k : ℕ, F (m + k + 1, m)| ≤ (1 / 10) * D m := fun m ↦ by
    obtain ⟨α₀, hα₀, h310⟩ :=
      lemma310_repaired hα₁ (by linarith) hy_ge hx0 hx1 (by omega : 1 ≤ m + 1)
    have hB := (offDiagConstB_lt_one_tenth hα₁ hα₂ hα₀ hy_ge).le
    have heq : (∑' k : ℕ, F (m + k + 1, m)) =
        ∑' k : ℕ, horizCoeffA ((m + 1) + k + 1) (m + 1) α y *
          Real.sin (2 * ((m + 1 : ℕ) : ℝ) * (((m + 1) + k + 1 : ℕ) : ℝ) * Real.pi * x) :=
      tsum_congr fun k ↦ by dsimp only [F]; rw [Nat.add_right_comm m k 1]
    rw [heq]; refine h310.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (hD_nonneg m)
  have hlo_row : ∀ n : ℕ, |∑' k : ℕ, F (n, n + k + 1)| ≤ (1 / 10) * D n := fun n ↦ by
    obtain ⟨α₀, hα₀, h311⟩ :=
      lemma311_repaired hα₁ (by linarith) hy_ge hx0 hx1 (by omega : 1 ≤ n + 1)
    have hB := (offDiagConstB_lt_one_tenth hα₁ hα₂ hα₀ hy_ge).le
    have heq : (∑' k : ℕ, F (n, n + k + 1)) =
        ∑' k : ℕ, horizCoeffA (n + 1) ((n + 1) + k + 1) α y *
          Real.sin (2 * (((n + 1) + k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * x) :=
      tsum_congr fun k ↦ by dsimp only [F]; rw [Nat.add_right_comm n k 1]
    rw [heq]; refine h311.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (hD_nonneg n)
  have hup_abs : |∑' m : ℕ, ∑' k : ℕ, F (m + k + 1, m)| ≤ (1 / 10) * ∑' d : ℕ, D d :=
    (abs_tsum_le_tsum_of_abs_le (hD_sum.mul_left (1 / 10)) hup_row).trans_eq tsum_mul_left
  have hlo_abs : |∑' n : ℕ, ∑' k : ℕ, F (n, n + k + 1)| ≤ (1 / 10) * ∑' d : ℕ, D d :=
    (abs_tsum_le_tsum_of_abs_le (hD_sum.mul_left (1 / 10)) hlo_row).trans_eq tsum_mul_left
  have hdiag_sum : Summable fun d : ℕ ↦ F (d, d) := hF.comp_injective fun a b h ↦ by simpa using h
  have hF0 : F (0, 0) = P₀ := by dsimp only [F, P₀]; rw [horizCoeffA_diag]; simp
  have hdiag_tail : |∑' j : ℕ, F (j + 1, j + 1)| ≤ P₀ * ∑' j : ℕ, b j := by
    refine (abs_tsum_le_tsum_of_abs_le (hb_sum.mul_left P₀) fun j ↦ ?_).trans_eq tsum_mul_left
    rw [← hD_succ j]; dsimp only [F, D]
    have hpos : 0 ≤ horizCoeffA (j + 1 + 1) (j + 1 + 1) α y := by
      rw [horizCoeffA_diag]; positivity
    rw [abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left
      ((abs_sin_two_mul_mul_pi_le (j + 1 + 1) (j + 1 + 1) hsin).trans_eq (by ring)) hpos
  rw [hdiag_sum.tsum_eq_zero_add, hF0]; rw [hD_tsum] at hup_abs hlo_abs
  have h1 := neg_le_of_abs_le hdiag_tail
  have h2 := neg_le_of_abs_le hup_abs
  have h3 := neg_le_of_abs_le hlo_abs
  have hpb : P₀ * (∑' j : ℕ, b j) < (1 / 100) * P₀ := by nlinarith
  have hres : (1 / 2) * P₀ ≤ P₀ + ∑' j : ℕ, F (j + 1, j + 1) +
      (∑' m : ℕ, ∑' k : ℕ, F (m + k + 1, m)) +
      (∑' n : ℕ, ∑' k : ℕ, F (n, n + k + 1)) := by linarith
  simpa only [P₀, x, y, mul_assoc] using hres

/-- Strict positivity of the double sine series of $-\partial_x \mathcal{W}_{1/(2\pi)}$
for $\alpha \in (1, 11/10]$ and $z \in \mathcal{D}_{\mathcal{G}}$. -/
theorem lemma39 {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 11 / 10) {z : ℍ} (hz : z ∈ fdG) :
    0 < ∑' n : ℕ, ∑' m : ℕ,
      horizCoeffA (n + 1) (m + 1) α z.im *
        Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.pi * z.re) := by
  refine lt_of_lt_of_le ?_ (lemma39_lower_bound hα₁ hα₂ hz)
  have hx0 : 0 < z.re := (mem_fdG_iff z).mp hz |>.2.1
  have hx1 : z.re < 1 / 2 := (mem_fdG_iff z).mp hz |>.2.2
  have hsin : 0 < Real.sin (2 * Real.pi * z.re) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hα2 : 0 < α ^ 2 - 1 := by nlinarith
  positivity

/-- Strict horizontal decrease $\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; z) < 0$ for
$\alpha \in (1, 11/10]$ and $z \in \mathcal{D}_{\mathcal{G}}$. -/
theorem prop32b {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 11 / 10) {z : ℍ} (hz : z ∈ fdG) :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      z.re < 0 := by
  have hα_pos : 0 < α := by linarith
  have hpos : 0 < -deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      z.re := by
    rw [lemma38 hα_pos z.im_pos z.re]; exact mul_pos (by positivity) (lemma39 hα₁ hα₂ hz)
  linarith

end Papers.arxiv_2302_05042

end
