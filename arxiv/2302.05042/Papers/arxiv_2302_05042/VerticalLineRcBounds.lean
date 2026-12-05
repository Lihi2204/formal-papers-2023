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

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Error Ratios and Exponential Tail Bounds on Region $\mathcal{R}_c$

This module defines the Section 4.2 error ratios $\epsilon_{c,1}, \dots, \epsilon_{c,4}$ (both
literal and repaired with the factor of $2$ in $1 \pm 2 \sum_{k=1}^\infty e^{-\pi k^2 y/\alpha}$),
establishes helper exponential bounds (`exp_neg_pi_five_sixths_lt`,
`exp_neg_pi_three_fifths_lt`, `summable_exp_neg_pi_sq_mul`), proves explicit uniform upper bounds
throughout $\mathcal{R}_c = \{(\alpha, y) \in \mathbb{R}^2 : \alpha \ge \frac{6}{5},\;
y \ge \frac{5}{6}\alpha\}$ under standard Lean axioms, and records the tight lower-bound witness
`epsC4_at_six_fifths_one_gt` at $(6/5, 1) \in \mathcal{R}_c$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Error Ratios $\epsilon_{c,1}, \dots, \epsilon_{c,4}$ on $\mathcal{R}_c$ -/

/-- Literal error ratio $\epsilon_{c,1}(\alpha, y)$ from the second-moment theta estimate. -/
def epsC1 (α y : ℝ) : ℝ :=
  (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
      (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
    ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `epsC1`. -/
lemma epsC1_def :
    epsC1 = fun α y ↦
      (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Applied unfolding of `epsC1`. -/
@[simp]
theorem epsC1_apply (α y : ℝ) :
    epsC1 α y =
      (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Repaired error ratio $\epsilon_{c,1}^{\mathrm{rep}}(\alpha, y)$ with the factor of $2$ in the
Fourier bound $1 \pm 2 \sum_{k=1}^\infty e^{-\pi k^2 y / \alpha}$ restored. -/
def epsC1_repaired (α y : ℝ) : ℝ :=
  (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
      (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
    ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `epsC1_repaired`. -/
lemma epsC1_repaired_def :
    epsC1_repaired = fun α y ↦
      (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Applied unfolding of `epsC1_repaired`. -/
@[simp]
theorem epsC1_repaired_apply (α y : ℝ) :
    epsC1_repaired α y =
      (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Error ratio $\epsilon_{c,2}(\alpha, y)$ from the first-derivative theta estimate. -/
def epsC2 (α y : ℝ) : ℝ :=
  (∑' k : ℕ,
      ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
      (1 - 4 * Real.exp (-3 * Real.pi * (y / α))) *
    ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `epsC2`. -/
lemma epsC2_def :
    epsC2 = fun α y ↦
      (∑' k : ℕ,
          ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
          (1 - 4 * Real.exp (-3 * Real.pi * (y / α))) *
        ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Applied unfolding of `epsC2`. -/
@[simp]
theorem epsC2_apply (α y : ℝ) :
    epsC2 α y =
      (∑' k : ℕ,
          ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
          (1 - 4 * Real.exp (-3 * Real.pi * (y / α))) *
        ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Literal error ratio $\epsilon_{c,3}(\alpha, y)$ from the fourth-moment theta estimate. -/
def epsC3 (α y : ℝ) : ℝ :=
  (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
      (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
    ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `epsC3`. -/
lemma epsC3_def :
    epsC3 = fun α y ↦
      (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Applied unfolding of `epsC3`. -/
@[simp]
theorem epsC3_apply (α y : ℝ) :
    epsC3 α y =
      (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Repaired error ratio $\epsilon_{c,3}^{\mathrm{rep}}(\alpha, y)$ with the factor of $2$ in the
Fourier bound $1 \pm 2 \sum_{k=1}^\infty e^{-\pi k^2 y / \alpha}$ restored. -/
def epsC3_repaired (α y : ℝ) : ℝ :=
  (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
      (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
    ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `epsC3_repaired`. -/
lemma epsC3_repaired_def :
    epsC3_repaired = fun α y ↦
      (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Applied unfolding of `epsC3_repaired`. -/
@[simp]
theorem epsC3_repaired_apply (α y : ℝ) :
    epsC3_repaired α y =
      (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
          (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
        ∑' n : ℕ,
          ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Error ratio $\epsilon_{c,4}(\alpha, y)$ from the second-derivative theta estimate. -/
def epsC4 (α y : ℝ) : ℝ :=
  (∑' k : ℕ,
      ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
      (1 - 16 * Real.exp (-3 * Real.pi * (y / α))) *
    ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `epsC4`. -/
lemma epsC4_def :
    epsC4 = fun α y ↦
      (∑' k : ℕ,
          ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
          (1 - 16 * Real.exp (-3 * Real.pi * (y / α))) *
        ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-- Applied unfolding of `epsC4`. -/
@[simp]
theorem epsC4_apply (α y : ℝ) :
    epsC4 α y =
      (∑' k : ℕ,
          ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
          (1 - 16 * Real.exp (-3 * Real.pi * (y / α))) *
        ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rfl

/-! ### 2. Numerical Exponential and Tail Estimates for $\mathcal{R}_c$ -/

/-- Taylor-polynomial lower bound $B < e^{-\pi c}$. -/
lemma exp_neg_pi_mul_gt_of_bound (c B : ℝ) (k : ℕ) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hx : (3.1416 : ℝ) * c / k ≤ 1)
    (hpoly : B < (((∑ m ∈ Finset.range 6, ((3.1416 : ℝ) * c / k) ^ m / (m.factorial : ℝ)) +
      ((3.1416 : ℝ) * c / k) ^ 6 * 7 / ((Nat.factorial 6 : ℝ) * 6))⁻¹) ^ k) :
    B < Real.exp (-Real.pi * c) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hx0 : 0 ≤ (3.1416 : ℝ) * c / k := by positivity
  have hexp_le : Real.exp ((3.1416 : ℝ) * c / k) ≤
      (∑ m ∈ Finset.range 6, ((3.1416 : ℝ) * c / k) ^ m / (m.factorial : ℝ)) +
        ((3.1416 : ℝ) * c / k) ^ 6 * 7 / ((Nat.factorial 6 : ℝ) * 6) := by
    have h0 := Real.exp_bound' hx0 hx (n := 6) (by norm_num)
    norm_num at h0 ⊢; exact h0
  have hinv : ((∑ m ∈ Finset.range 6, ((3.1416 : ℝ) * c / k) ^ m / (m.factorial : ℝ)) +
      ((3.1416 : ℝ) * c / k) ^ 6 * 7 / ((Nat.factorial 6 : ℝ) * 6))⁻¹ ≤
      Real.exp (-((3.1416 : ℝ) * c / k)) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hexp_le
  have hpow : Real.exp (-((3.1416 : ℝ) * c)) = (Real.exp (-((3.1416 : ℝ) * c / k))) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hk0]
  have hpi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  calc B < _ := hpoly
    _ ≤ (Real.exp (-((3.1416 : ℝ) * c / k))) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    _ = Real.exp (-((3.1416 : ℝ) * c)) := hpow.symm
    _ ≤ Real.exp (-Real.pi * c) := Real.exp_le_exp.mpr (by nlinarith)

/-- Upper bound $e^{-5\pi/6} < 0.07296$. -/
lemma exp_neg_pi_five_sixths_lt : Real.exp (-Real.pi * (5 / 6 : ℝ)) < 0.07296 :=
  Real.exp_neg_pi_mul_lt_of_bound (5 / 6) 0.07296 6 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Lower bound $0.07294 < e^{-5\pi/6}$. -/
lemma exp_neg_pi_five_sixths_gt : (0.07294 : ℝ) < Real.exp (-Real.pi * (5 / 6 : ℝ)) :=
  exp_neg_pi_mul_gt_of_bound (5 / 6) 0.07294 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Upper bound $e^{-3\pi/5} < 0.151851$. -/
lemma exp_neg_pi_three_fifths_lt : Real.exp (-Real.pi * (3 / 5 : ℝ)) < 0.151851 :=
  Real.exp_neg_pi_mul_lt_of_bound (3 / 5) 0.151851 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Lower bound $0.15183 < e^{-3\pi/5}$. -/
lemma exp_neg_pi_three_fifths_gt : (0.15183 : ℝ) < Real.exp (-Real.pi * (3 / 5 : ℝ)) :=
  exp_neg_pi_mul_gt_of_bound (3 / 5) 0.15183 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Upper bound $e^{-5\pi/2} < 0.0003884$. -/
lemma exp_neg_five_pi_div_two_lt : Real.exp (-Real.pi * (5 / 2 : ℝ)) < 0.0003884 := by
  rw [show Real.exp (-Real.pi * (5 / 2 : ℝ)) = Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 3 by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  exact (pow_lt_pow_left₀ exp_neg_pi_five_sixths_lt (Real.exp_pos _).le (by norm_num)).trans
    (by norm_num)

/-- Upper bound $e^{-18\pi/5} < 1.22605 \times 10^{-5}$. -/
lemma exp_neg_eighteen_pi_div_five_lt : Real.exp (-Real.pi * (18 / 5 : ℝ)) < 1.22605e-5 := by
  rw [show Real.exp (-Real.pi * (18 / 5 : ℝ)) = Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 6 by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  exact (pow_lt_pow_left₀ exp_neg_pi_three_fifths_lt (Real.exp_pos _).le (by norm_num)).trans
    (by norm_num)

/-- Basic inequalities satisfied by points $(\alpha, y) \in \mathcal{R}_c$. -/
lemma regionRc_bounds {α y : ℝ} (h : (α, y) ∈ regionRc) :
    0 < α ∧ 0 < y ∧ 5 / 6 ≤ y / α ∧ 6 / 5 ≤ α * y := by
  rcases (mem_regionRc_iff (α, y)).mp h with ⟨hα, hy⟩
  have hα_pos : 0 < α := by linarith
  have hy_ge_one : 1 ≤ y := by linarith
  exact ⟨hα_pos, by linarith, (le_div_iff₀ hα_pos).mpr (by linarith), by nlinarith⟩

/-- Summability of $k \mapsto e^{-\pi (k+1)^2 X}$ for $X > 0$. -/
lemma summable_exp_neg_pi_sq_mul {X : ℝ} (hX : 0 < X) :
    Summable fun k : ℕ ↦ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
  simpa using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat 0 hX 0

/-- Uniform bound $\sum_{k=0}^\infty e^{-\pi (k+1)^2 X} < 0.07299$ for $X \ge \frac{5}{6}$. -/
lemma exp_sq_sum_lt_of_le {X : ℝ} (hX : 5 / 6 ≤ X) :
    (∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X)) < 0.07299 := by
  have hanti : (∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X)) ≤
      ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (5 / 6 : ℝ)) := by
    refine (summable_exp_neg_pi_sq_mul (by linarith)).tsum_le_tsum (fun k ↦ ?_)
      (summable_exp_neg_pi_sq_mul (by norm_num))
    rw [Real.exp_le_exp]
    have hc : 0 ≤ Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  let a : ℕ → ℝ := fun k ↦ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (5 / 6 : ℝ))
  have hs : Summable a := summable_exp_neg_pi_sq_mul (by norm_num)
  have hstep : ∀ k : ℕ, a (k + 1 + 1) ≤ (1 / 1000 : ℝ) * a (k + 1) := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hdiff : a (k + 1 + 1) ≤ a (k + 1) * Real.exp (-Real.pi * (5 / 2 : ℝ)) := by
      simp only [a, ← Real.exp_add, Real.exp_le_exp]
      have hsub : ((k + 3 : ℕ) : ℝ) ^ 2 - ((k + 2 : ℕ) : ℝ) ^ 2 =
          2 * ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      have h5 : (5 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) + 1 := by linarith
      have hc : 0 ≤ Real.pi * (5 / 6 : ℝ) := by positivity
      nlinarith
    calc a (k + 1 + 1)
      _ ≤ a (k + 1) * Real.exp (-Real.pi * (5 / 2 : ℝ)) := hdiff
      _ ≤ a (k + 1) * (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (exp_neg_five_pi_div_two_lt.le.trans (by norm_num))
            (Real.exp_pos _).le
      _ = (1 / 1000 : ℝ) * a (k + 1) := mul_comm _ _
  have hpeel := Real.tsum_nat_peel_le_geom 1 hs (fun _ ↦ by positivity) (by norm_num)
    (by norm_num) hstep
  have ha0 : a 0 < 0.07296 := by
    rw [show a 0 = Real.exp (-Real.pi * (5 / 6 : ℝ)) by simp only [a]; norm_num]
    exact exp_neg_pi_five_sixths_lt
  have ha1 : a 1 < 0.07296 ^ 4 := by
    rw [show a 1 = Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 4 by
      simp only [a, ← Real.exp_nat_mul]; congr 1; norm_num; ring]
    exact pow_lt_pow_left₀ exp_neg_pi_five_sixths_lt (Real.exp_pos _).le (by norm_num)
  refine hanti.trans_lt (hpeel.trans_lt ?_)
  rw [Finset.sum_range_one]
  exact (add_lt_add ha0 (div_lt_div_of_pos_right ha1 (by norm_num))).trans (by norm_num)

/-- Antitonicity of the shifted power-weighted tail sum in $X > 0$. -/
lemma thetaPowTail_anti (m : ℕ) {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (hX : X₁ ≤ X₂) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X₂)) ≤
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X₁) := by
  refine (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one m
    (lt_of_lt_of_le hX₁ hX)).tsum_le_tsum (fun n ↦ ?_)
    (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one m hX₁)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  have hc : 0 ≤ Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) :=
    mul_nonneg Real.pi_pos.le (by nlinarith)
  nlinarith

/-- Explicit upper bound for the shifted tail at $X = \frac{6}{5}$ when $m \le 4$. -/
lemma thetaPowTail_six_fifths_lt (m : ℕ) (hm : m ≤ 4) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5 : ℝ))) <
      (2 : ℝ) ^ m * 1.22606e-5 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5 : ℝ))
  have hstep : ∀ n : ℕ, a (n + 1) ≤ (1 / 1000000 : ℝ) * a n := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hpow : ((n + 3 : ℕ) : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ m := by
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      have hdiv : ((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) hdiv m).trans (pow_le_pow_right₀ (by norm_num) hm)
    have hexp : Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5 : ℝ)) ≤
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5 : ℝ)) *
          Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 3 : ℕ) : ℝ) ^ 2 - 1) - (((n + 2 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      have h5 : (5 : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ) + 1 := by linarith
      have hc : 0 ≤ Real.pi * (6 / 5 : ℝ) := by positivity
      nlinarith
    have h10 : Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 10 < (0.151851 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ exp_neg_pi_three_fifths_lt (Real.exp_pos _).le (by norm_num)
    calc a (n + 1) ≤ ((3 / 2 : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ m) *
          (Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5 : ℝ)) *
            Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 10) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = ((3 / 2 : ℝ) ^ 4 * Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 10) * a n := by
          simp only [a]; ring
      _ ≤ ((3 / 2 : ℝ) ^ 4 * (0.151851 : ℝ) ^ 10) * a n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10.le (by positivity))
            (by positivity)
      _ ≤ (1 / 1000000 : ℝ) * a n := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hgeom := Real.summable_and_tsum_le_geom (a := a) (fun _ ↦ by positivity)
    (by norm_num) (by norm_num : (1 / 1000000 : ℝ) < 1) hstep
  have ha0 : a 0 < (2 : ℝ) ^ m * 1.22605e-5 := by
    rw [show a 0 = (2 : ℝ) ^ m * Real.exp (-Real.pi * (18 / 5 : ℝ)) by
      simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left exp_neg_eighteen_pi_div_five_lt (by positivity)
  calc (∑' n : ℕ, a n) ≤ a 0 / (1 - (1 / 1000000 : ℝ)) := hgeom.2
    _ < ((2 : ℝ) ^ m * 1.22605e-5) / (1 - (1 / 1000000 : ℝ)) :=
        div_lt_div_of_pos_right ha0 (by norm_num)
    _ = (2 : ℝ) ^ m * (1.22605e-5 / (1 - (1 / 1000000 : ℝ))) := mul_div_assoc _ _ _
    _ < (2 : ℝ) ^ m * 1.22606e-5 := mul_lt_mul_of_pos_left (by norm_num) (by positivity)

/-- Explicit upper bound for the shifted tail at $X = \frac{5}{6}$ when $m \le 4$. -/
lemma thetaPowTail_five_sixths_lt (m : ℕ) (hm : m ≤ 4) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ))) <
      (2 : ℝ) ^ m * 0.0003884 + (3 : ℝ) ^ m * 1e-9 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ))
  have hs : Summable a := Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one m (by norm_num)
  have hstep : ∀ n : ℕ, a (n + 1 + 1) ≤ (1 / 100000 : ℝ) * a (n + 1) := fun n ↦ by
    have hn3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have hpow : ((n + 4 : ℕ) : ℝ) ^ m ≤ (4 / 3 : ℝ) ^ 4 * ((n + 3 : ℕ) : ℝ) ^ m := by
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      have hdiv : ((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) hdiv m).trans (pow_le_pow_right₀ (by norm_num) hm)
    have hexp : Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ)) ≤
        Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ)) *
          Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 4 : ℕ) : ℝ) ^ 2 - 1) - (((n + 3 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      have h7 : (7 : ℝ) ≤ 2 * ((n + 3 : ℕ) : ℝ) + 1 := by linarith
      have hc : 0 ≤ Real.pi * (5 / 6 : ℝ) := by positivity
      nlinarith
    have h7 : Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 7 < (0.07296 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ exp_neg_pi_five_sixths_lt (Real.exp_pos _).le (by norm_num)
    calc a (n + 1 + 1) ≤ ((4 / 3 : ℝ) ^ 4 * ((n + 3 : ℕ) : ℝ) ^ m) *
          (Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ)) *
            Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 7) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = ((4 / 3 : ℝ) ^ 4 * Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 7) * a (n + 1) := by
          simp only [a]; ring
      _ ≤ ((4 / 3 : ℝ) ^ 4 * (0.07296 : ℝ) ^ 7) * a (n + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7.le (by positivity))
            (by positivity)
      _ ≤ (1 / 100000 : ℝ) * a (n + 1) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hpeel := Real.tsum_nat_peel_le_geom 1 hs (fun _ ↦ by positivity) (by norm_num)
    (by norm_num) hstep
  have ha0 : a 0 < (2 : ℝ) ^ m * 0.0003884 := by
    rw [show a 0 = (2 : ℝ) ^ m * Real.exp (-Real.pi * (5 / 2 : ℝ)) by
      simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left exp_neg_five_pi_div_two_lt (by positivity)
  have ha1 : a 1 < (3 : ℝ) ^ m * (0.07296 : ℝ) ^ 8 := by
    rw [show a 1 = (3 : ℝ) ^ m * Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 8 by
      simp only [a, ← Real.exp_nat_mul]; congr 1; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ exp_neg_pi_five_sixths_lt (Real.exp_pos _).le (by norm_num))
      (by positivity)
  have htail1 : a 1 / (1 - (1 / 100000 : ℝ)) < (3 : ℝ) ^ m * 1e-9 := by
    calc a 1 / (1 - (1 / 100000 : ℝ)) <
          ((3 : ℝ) ^ m * (0.07296 : ℝ) ^ 8) / (1 - (1 / 100000 : ℝ)) :=
          div_lt_div_of_pos_right ha1 (by norm_num)
      _ = (3 : ℝ) ^ m * ((0.07296 : ℝ) ^ 8 / (1 - (1 / 100000 : ℝ))) := mul_div_assoc _ _ _
      _ < (3 : ℝ) ^ m * 1e-9 := mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  rw [Finset.sum_range_one] at hpeel
  exact hpeel.trans_lt (add_lt_add ha0 htail1)

private lemma peel_k_sq_tail (m : ℕ) {X : ℝ} (hX : 0 < X) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * X)) =
      1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := by
  have hbase : Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * X) := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one m hX).congr fun n ↦ by
      simp only [Nat.add_assoc]
  rw [← hbase.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0 : ((0 + 1 : ℕ) : ℝ) ^ m *
      Real.exp (-Real.pi * (((0 + 1 : ℕ) : ℝ) ^ 2 - 1) * X) = 1 := by norm_num
  rw [h0]

private lemma epsC_odd_nonneg (m : ℕ) {c α y : ℝ} (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2)
    (hyα : 5 / 6 ≤ y / α) :
    0 ≤ (1 + c * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
        (1 - c * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  have hs0 := exp_sq_sum_lt_of_le hyα
  have hs0_nn : 0 ≤ ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  exact mul_nonneg (div_nonneg (by nlinarith) (by nlinarith)) (tsum_nonneg fun _ ↦ by positivity)

private lemma epsC_odd_le (m : ℕ) (hm : m ≤ 4) {α y : ℝ} (hyα : 5 / 6 ≤ y / α)
    (hαy : 6 / 5 ≤ α * y) :
    (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
        (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) *
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
      (1 + 2 * (0.07299 : ℝ)) / (1 - 2 * (0.07299 : ℝ)) * ((2 : ℝ) ^ m * 1.22606e-5) := by
  have hs0 := exp_sq_sum_lt_of_le hyα
  have hs0_nn : 0 ≤ ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hratio : (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
      (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) ≤
      (1 + 2 * (0.07299 : ℝ)) / (1 - 2 * (0.07299 : ℝ)) :=
    div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith)
  have htail : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
      Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) ≤ (2 : ℝ) ^ m * 1.22606e-5 := by
    rw [show (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
          Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)) from
      tsum_congr fun n ↦ by congr 2; ring]
    exact (thetaPowTail_anti m (by norm_num) hαy).trans (thetaPowTail_six_fifths_lt m hm).le
  exact mul_le_mul hratio htail (tsum_nonneg fun _ ↦ by positivity) (by norm_num)

private lemma epsC_even_nonneg (m : ℕ) {c α y : ℝ} (hc16 : c ≤ 16) (hyα : 5 / 6 ≤ y / α) :
    0 ≤ (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m *
          Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
        (1 - c * Real.exp (-3 * Real.pi * (y / α))) *
      ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  have hexp : Real.exp (-3 * Real.pi * (y / α)) ≤ Real.exp (-Real.pi * (5 / 2 : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hden : 0 < 1 - c * Real.exp (-3 * Real.pi * (y / α)) := by
    have : c * Real.exp (-3 * Real.pi * (y / α)) ≤ 16 * 0.0003884 :=
      mul_le_mul hc16 (hexp.trans exp_neg_five_pi_div_two_lt.le) (Real.exp_pos _).le (by norm_num)
    linarith
  exact mul_nonneg (div_nonneg (tsum_nonneg fun _ ↦ by positivity) hden.le)
    (tsum_nonneg fun _ ↦ by positivity)

private lemma epsC_even_le (m : ℕ) (hm : m ≤ 4) {c α y : ℝ} (hc0 : 0 ≤ c) (hc16 : c ≤ 16)
    (hyα : 5 / 6 ≤ y / α) (hαy : 6 / 5 ≤ α * y) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m *
          Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
        (1 - c * Real.exp (-3 * Real.pi * (y / α))) *
      ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
      (1 + ((2 : ℝ) ^ m * 0.0003884 + (3 : ℝ) ^ m * 1e-9)) / (1 - c * 0.0003884) * 1.22606e-5 := by
  rw [peel_k_sq_tail m (lt_of_lt_of_le (by norm_num) hyα)]
  have hnum : 1 + (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
      Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) ≤
      1 + ((2 : ℝ) ^ m * 0.0003884 + (3 : ℝ) ^ m * 1e-9) := by
    linarith [(thetaPowTail_anti m (by norm_num) hyα).trans (thetaPowTail_five_sixths_lt m hm).le]
  have hexp3 : Real.exp (-3 * Real.pi * (y / α)) ≤ 0.0003884 :=
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans exp_neg_five_pi_div_two_lt.le
  have hratio : (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
      (1 - c * Real.exp (-3 * Real.pi * (y / α))) ≤
      (1 + ((2 : ℝ) ^ m * 0.0003884 + (3 : ℝ) ^ m * 1e-9)) / (1 - c * 0.0003884) :=
    div_le_div₀ (by positivity) hnum (by nlinarith) (by nlinarith)
  have htail : (∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) ≤
      1.22606e-5 := by
    rw [show (∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 0 *
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)) from
      tsum_congr fun n ↦ by simp only [pow_zero, one_mul]; congr 1; ring]
    simpa only [pow_zero, one_mul] using
      (thetaPowTail_anti 0 (by norm_num) hαy).trans (thetaPowTail_six_fifths_lt 0 (by norm_num)).le
  exact mul_le_mul hratio htail (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    (div_nonneg (by positivity) (by nlinarith))

/-- Nonnegativity of `epsC1_repaired α y` whenever `5 / 6 ≤ y / α`. -/
theorem epsC1_repaired_nonneg {α y : ℝ} (hyα : 5 / 6 ≤ y / α) : 0 ≤ epsC1_repaired α y :=
  epsC1_repaired_apply α y ▸ epsC_odd_nonneg 2 zero_le_two le_rfl hyα

/-- Nonnegativity of `epsC1 α y` whenever `5 / 6 ≤ y / α`. -/
theorem epsC1_nonneg {α y : ℝ} (hyα : 5 / 6 ≤ y / α) : 0 ≤ epsC1 α y := by
  simpa only [epsC1_apply, one_mul] using epsC_odd_nonneg 2 zero_le_one one_le_two hyα

/-- Nonnegativity of `epsC3_repaired α y` whenever `5 / 6 ≤ y / α`. -/
theorem epsC3_repaired_nonneg {α y : ℝ} (hyα : 5 / 6 ≤ y / α) : 0 ≤ epsC3_repaired α y :=
  epsC3_repaired_apply α y ▸ epsC_odd_nonneg 4 zero_le_two le_rfl hyα

/-- Nonnegativity of `epsC3 α y` whenever `5 / 6 ≤ y / α`. -/
theorem epsC3_nonneg {α y : ℝ} (hyα : 5 / 6 ≤ y / α) : 0 ≤ epsC3 α y := by
  simpa only [epsC3_apply, one_mul] using epsC_odd_nonneg 4 zero_le_one one_le_two hyα

/-- Nonnegativity of `epsC2 α y` whenever `5 / 6 ≤ y / α`. -/
theorem epsC2_nonneg {α y : ℝ} (hyα : 5 / 6 ≤ y / α) : 0 ≤ epsC2 α y :=
  epsC2_apply α y ▸ epsC_even_nonneg 2 (by norm_num) hyα

/-- Nonnegativity of `epsC4 α y` whenever `5 / 6 ≤ y / α`. -/
theorem epsC4_nonneg {α y : ℝ} (hyα : 5 / 6 ≤ y / α) : 0 ≤ epsC4 α y :=
  epsC4_apply α y ▸ epsC_even_nonneg 4 le_rfl hyα

/-- Explicit upper bound `epsC1_repaired α y ≤ 5.68e-4` on `regionRc`. -/
theorem epsC1_repaired_le {α y : ℝ} (h : (α, y) ∈ regionRc) :
    epsC1_repaired α y ≤ 5.68e-4 := by
  rcases regionRc_bounds h with ⟨_, _, hyα, hαy⟩
  exact (epsC1_repaired_apply α y ▸ epsC_odd_le 2 (by norm_num) hyα hαy).trans (by norm_num)

/-- Explicit upper bound `epsC1 α y ≤ 5.68e-4` on `regionRc`. -/
theorem epsC1_le {α y : ℝ} (h : (α, y) ∈ regionRc) : epsC1 α y ≤ 5.68e-4 := by
  rcases regionRc_bounds h with ⟨_, _, hyα, _⟩
  have hs0 := exp_sq_sum_lt_of_le hyα
  have hs0_nn : 0 ≤ ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hle : epsC1 α y ≤ epsC1_repaired α y := by
    rw [epsC1_apply, epsC1_repaired_apply]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
      (tsum_nonneg fun _ ↦ by positivity)
  exact hle.trans (epsC1_repaired_le h)

/-- Explicit upper bound `epsC3_repaired α y ≤ 2.27e-3` on `regionRc`. -/
theorem epsC3_repaired_le {α y : ℝ} (h : (α, y) ∈ regionRc) :
    epsC3_repaired α y ≤ 2.27e-3 := by
  rcases regionRc_bounds h with ⟨_, _, hyα, hαy⟩
  exact (epsC3_repaired_apply α y ▸ epsC_odd_le 4 (by norm_num) hyα hαy).trans (by norm_num)

/-- Explicit upper bound `epsC3 α y ≤ 2.27e-3` on `regionRc`. -/
theorem epsC3_le {α y : ℝ} (h : (α, y) ∈ regionRc) : epsC3 α y ≤ 2.27e-3 := by
  rcases regionRc_bounds h with ⟨_, _, hyα, _⟩
  have hs0 := exp_sq_sum_lt_of_le hyα
  have hs0_nn : 0 ≤ ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hle : epsC3 α y ≤ epsC3_repaired α y := by
    rw [epsC3_apply, epsC3_repaired_apply]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
      (tsum_nonneg fun _ ↦ by positivity)
  exact hle.trans (epsC3_repaired_le h)

/-- Explicit upper bound `epsC2 α y ≤ 1.23e-5` on `regionRc`. -/
theorem epsC2_le {α y : ℝ} (h : (α, y) ∈ regionRc) : epsC2 α y ≤ 1.23e-5 := by
  rcases regionRc_bounds h with ⟨_, _, hyα, hαy⟩
  exact (epsC2_apply α y ▸ epsC_even_le 2 (by norm_num) (by norm_num) (by norm_num)
    hyα hαy).trans (by norm_num)

/-- Explicit upper bound `epsC4 α y ≤ 1.25e-5` on `regionRc`. -/
theorem epsC4_le {α y : ℝ} (h : (α, y) ∈ regionRc) : epsC4 α y ≤ 1.25e-5 := by
  rcases regionRc_bounds h with ⟨_, _, hyα, hαy⟩
  exact (epsC4_apply α y ▸ epsC_even_le 4 (by norm_num) (by norm_num) le_rfl
    hyα hαy).trans (by norm_num)

/-- Witness at `(6 / 5, 1) ∈ regionRc` showing `1.24e-5 < epsC4 (6 / 5) 1`. -/
theorem epsC4_at_six_fifths_one_gt :
    (6 / 5 : ℝ) / (6 / 5) = 1 ∧ ((6 / 5 : ℝ), (1 : ℝ)) ∈ regionRc ∧
      1.24e-5 < epsC4 (6 / 5) 1 := by
  refine ⟨by norm_num, (mem_regionRc_iff (6 / 5, 1)).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [epsC4_apply, show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num]
  simp only [mul_one]
  have hs_num : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 4 *
      Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 4
      (by norm_num : (0 : ℝ) < 5 / 6)).congr fun n ↦ by simp only [Nat.add_assoc]
  have hnum_ge : 1 + 16 * Real.exp (-Real.pi * (5 / 2 : ℝ)) ≤
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ)) := by
    have h2 := hs_num.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    refine le_trans ?_ h2
    norm_num; ring_nf; rfl
  have h52_gt : (0.07294 : ℝ) ^ 3 < Real.exp (-Real.pi * (5 / 2 : ℝ)) := by
    rw [show Real.exp (-Real.pi * (5 / 2 : ℝ)) = Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 3 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_lt_pow_left₀ exp_neg_pi_five_sixths_gt (by norm_num) (by norm_num)
  have h52_eq : Real.exp (-3 * Real.pi * (5 / 6 : ℝ)) = Real.exp (-Real.pi * (5 / 2 : ℝ)) := by
    congr 1; ring
  have hden_pos : 0 < 1 - 16 * Real.exp (-3 * Real.pi * (5 / 6 : ℝ)) := by
    rw [h52_eq]; linarith [exp_neg_five_pi_div_two_lt]
  have hratio : (1 + 16 * (0.07294 : ℝ) ^ 3) / (1 - 16 * (0.07294 : ℝ) ^ 3) <
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (5 / 6 : ℝ))) /
        (1 - 16 * Real.exp (-3 * Real.pi * (5 / 6 : ℝ))) := by
    have hden_le : 1 - 16 * Real.exp (-3 * Real.pi * (5 / 6 : ℝ)) <
        1 - 16 * (0.07294 : ℝ) ^ 3 := by rw [h52_eq]; linarith
    calc (1 + 16 * (0.07294 : ℝ) ^ 3) / (1 - 16 * (0.07294 : ℝ) ^ 3)
      _ ≤ (1 + 16 * Real.exp (-Real.pi * (5 / 2 : ℝ))) / (1 - 16 * (0.07294 : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right (by linarith) (by norm_num)
      _ < (1 + 16 * Real.exp (-Real.pi * (5 / 2 : ℝ))) /
            (1 - 16 * Real.exp (-3 * Real.pi * (5 / 6 : ℝ))) :=
          div_lt_div_of_pos_left (by positivity) hden_pos hden_le
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hden_pos.le
  have hs_tail : Summable fun n : ℕ ↦
      Real.exp (-Real.pi * (6 / 5 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) :=
    (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 0
      (by norm_num : (0 : ℝ) < 6 / 5)).congr fun n ↦ by
        simp only [pow_zero, one_mul]; congr 1; ring
  have htail_ge : (0.15183 : ℝ) ^ 6 <
      ∑' n : ℕ, Real.exp (-Real.pi * (6 / 5 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
    have h1 := hs_tail.sum_le_tsum (Finset.range 1) (fun _ _ ↦ by positivity)
    rw [Finset.sum_range_one] at h1
    have h18_5 : (0.15183 : ℝ) ^ 6 < Real.exp (-Real.pi * (18 / 5 : ℝ)) := by
      rw [show Real.exp (-Real.pi * (18 / 5 : ℝ)) = Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 6 by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      exact pow_lt_pow_left₀ exp_neg_pi_three_fifths_gt (by norm_num) (by norm_num)
    exact h18_5.trans_le (le_trans (le_of_eq (by norm_num; ring_nf)) h1)
  have hprod := mul_lt_mul' hratio.le htail_ge (by norm_num) (by positivity)
  exact (by norm_num : (1.24e-5 : ℝ) <
    (1 + 16 * (0.07294 : ℝ) ^ 3) / (1 - 16 * (0.07294 : ℝ) ^ 3) * (0.15183 : ℝ) ^ 6).trans hprod

end Papers.arxiv_2302_05042

end
