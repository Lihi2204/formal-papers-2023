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

public import Papers.arxiv_2302_05042.VerticalLineRcMoments
public import Papers.arxiv_2302_05042.VerticalLineZeros

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Vertical-Line Positivity on Region $\mathcal{R}_c$

This module formalizes the Section 4.2 monotonicity estimates showing that
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y) > 0$ throughout the region
$\mathcal{R}_c = \{(\alpha, y) \in \mathbb{R}^2 : \alpha \ge \frac{6}{5},\;
y \ge \frac{5}{6}\alpha\}$ under standard Lean axioms.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 4.2: `\label{Lemma409}` (`lemma409`), `\label{Lemma410}` (`lemma410_repaired`),
    `\label{Lemma411}` (`lemma411_repaired`), `\label{Lemma412}` (`lowerBoundLc`,
    `lemma412_repaired`), together with `lemma413_*`--`lemma416` imported from
    `VerticalLineRcMoments`.
  - `lemma410_repaired`--`lemma412_repaired` retain the positive prefactors $\pi^{-1}\alpha^{-5/2}$
    and $\vartheta(y/\alpha; 1/2)$, the positive $S_1$ contribution, the exponent $-\alpha \pi y$,
    and the sharp constant $1 / 40$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Repaired Lower Bounds on $\partial_y \mathcal{W}_{1/(2\pi)}$ over $\mathcal{R}_c$ -/

/-- Repaired lower bound for $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ on
$\mathcal{R}_c$, retaining $\pi^{-1} \alpha^{-5/2}$, the $S_1$ contribution, and
$\vartheta(y / \alpha; 1 / 2)$. -/
theorem lemma410_repaired {α y : ℝ} (h : (α, y) ∈ regionRc) :
    (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) *
        ((3 / 2) * Real.sqrt y * deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (y / α) +
          y ^ (3 / 2 : ℝ) / α *
            deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u 0) t) (y / α) +
          3 * Real.pi * Real.sqrt y * α ^ 2 * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
            (1 - epsC1_repaired α y) * Real.exp (-α * Real.pi * y) -
          2 * Real.pi ^ 2 * y ^ (3 / 2 : ℝ) * α ^ 3 * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
            (1 + epsC3_repaired α y) * Real.exp (-α * Real.pi * y) +
          2 * y ^ (3 / 2 : ℝ) / α * (1 + epsC4 α y) *
            deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (y / α) *
            Real.exp (-α * Real.pi * y)) ≤
      deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
        y := by
  rcases regionRc_bounds h with ⟨hα_pos, hy_pos, hyα, _⟩
  rw [lemma46_repaired hα_pos hy_pos (1 / 2)]
  have h13 := lemma413_repaired h
  have h14 := lemma414 hα_pos hy_pos hyα
  have h16 := lemma416 hα_pos hy_pos hyα
  have hec2 : 0 ≤ 1 - epsC2 α y := by linarith [epsC2_le h]
  have hS2_drop : deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (y / α) ≤
      deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (y / α) +
        2 * Real.exp (-α * Real.pi * y) *
          deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t (1 / 2)) (y / α) * (1 - epsC2 α y) := by
    have : 0 ≤ 2 * Real.exp (-α * Real.pi * y) *
        deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t (1 / 2)) (y / α) * (1 - epsC2 α y) :=
      mul_nonneg (mul_nonneg (by positivity) h16.2.2.2) hec2
    linarith
  have hS2 : deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (y / α) ≤
      ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * (1 / 2))) (y / α) :=
    hS2_drop.trans (by simpa only [mul_one_div] using h14.1)
  have hS1_mul :
      (3 / 2) * Real.sqrt y * (Real.pi * α ^ 2 *
          (2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
            (1 - epsC1_repaired α y))) ≤
        (3 / 2) * Real.sqrt y * (Real.pi * α ^ 2 *
          ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    simpa only [mul_one_div] using h13.1
  have hS3_mul :
      y ^ (3 / 2 : ℝ) * (-Real.pi ^ 2 * α ^ 3 *
          (2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
            (1 + epsC3_repaired α y))) ≤
        y ^ (3 / 2 : ℝ) * (-Real.pi ^ 2 * α ^ 3 *
          ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2))) := by
    have h13_2 : ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2)) ≤
        2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
          (1 + epsC3_repaired α y) := by
      simpa only [mul_one_div] using h13.2
    have hpos_le := mul_le_mul_of_nonneg_left h13_2 (by positivity : 0 ≤ Real.pi ^ 2 * α ^ 3)
    have hneg_le : -Real.pi ^ 2 * α ^ 3 *
          (2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
            (1 + epsC3_repaired α y)) ≤
        -Real.pi ^ 2 * α ^ 3 *
          ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2)) :=
      (neg_le_neg hpos_le).trans_eq' (by ring) |>.trans_eq (by ring)
    exact mul_le_mul_of_nonneg_left hneg_le (by positivity)
  have hS4_mul :
      y ^ (3 / 2 : ℝ) * ((1 / α) * (deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦
          Real.jacobiTheta₂Cos u 0) t) (y / α) +
            2 * Real.exp (-α * Real.pi * y) *
              deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (y / α) *
              (1 + epsC4 α y))) ≤
        y ^ (3 / 2 : ℝ) * ((1 / α) * ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦
            Real.jacobiTheta₂Cos u ((n : ℝ) * (1 / 2))) t) (y / α)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    simpa only [mul_one_div] using h14.2
  have hS2_mul := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ (3 / 2) * Real.sqrt y)
  have hcomb := add_le_add (add_le_add hS1_mul hS2_mul) (add_le_add hS3_mul hS4_mul)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)))
  refine le_trans (le_of_eq ?_) (hcomb.trans_eq ?_) <;> ring

/-- Repaired lower-bound bracket function $\mathcal{L}_c(\alpha, y)$ for
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ on $\mathcal{R}_c$. -/
def lowerBoundLc (α y : ℝ) : ℝ :=
  (Real.pi * y / α - 3 / 2) +
    ((3 / 2) * α ^ 2 * (1 - epsC1_repaired α y) -
      Real.pi * y * α ^ 3 * (1 + epsC3_repaired α y)) *
      Real.jacobiTheta₂Cos (y / α) (1 / 2) * Real.exp (-Real.pi * y * (α - 1 / α)) -
    2 * (1 + epsC4 α y) * (Real.pi * y / α) * Real.exp (-α * Real.pi * y)

/-- Definitional unfolding of `lowerBoundLc`. -/
lemma lowerBoundLc_def :
    lowerBoundLc = fun α y ↦
      (Real.pi * y / α - 3 / 2) +
        ((3 / 2) * α ^ 2 * (1 - epsC1_repaired α y) -
          Real.pi * y * α ^ 3 * (1 + epsC3_repaired α y)) *
          Real.jacobiTheta₂Cos (y / α) (1 / 2) * Real.exp (-Real.pi * y * (α - 1 / α)) -
        2 * (1 + epsC4 α y) * (Real.pi * y / α) * Real.exp (-α * Real.pi * y) := by
  rfl

/-- Applied unfolding of `lowerBoundLc`. -/
@[simp]
theorem lowerBoundLc_apply (α y : ℝ) :
    lowerBoundLc α y =
      (Real.pi * y / α - 3 / 2) +
        ((3 / 2) * α ^ 2 * (1 - epsC1_repaired α y) -
          Real.pi * y * α ^ 3 * (1 + epsC3_repaired α y)) *
          Real.jacobiTheta₂Cos (y / α) (1 / 2) * Real.exp (-Real.pi * y * (α - 1 / α)) -
        2 * (1 + epsC4 α y) * (Real.pi * y / α) * Real.exp (-α * Real.pi * y) := by
  rfl

/-- Simplified positive-prefactor lower bound for
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ on $\mathcal{R}_c$. -/
theorem lemma411_repaired {α y : ℝ} (h : (α, y) ∈ regionRc) :
    2 * α ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / α) * lowerBoundLc α y ≤
      deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
        y := by
  rcases regionRc_bounds h with ⟨hα_pos, hy_pos, hyα, _⟩
  have hhy : 3 / (2 * Real.pi) < y / α := by
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have : 3 / (2 * Real.pi) < 5 / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact this.trans_le hyα
  have h15 := lemma415 hα_pos hy_pos hhy
  have h16 := lemma416 hα_pos hy_pos hyα
  have h16_lb : -2 * Real.pi ^ 2 * Real.exp (-Real.pi * y / α) ≤
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (y / α) := by
    have := abs_le.mp h16.2.2.1; linarith
  have hec4_nn : 0 ≤ 1 + epsC4 α y := by linarith [epsC4_nonneg hyα]
  have hd2_scaled :
      2 * y ^ (3 / 2 : ℝ) / α * (1 + epsC4 α y) * (-2 * Real.pi ^ 2 * Real.exp (-Real.pi * y / α)) *
          Real.exp (-α * Real.pi * y) ≤
        2 * y ^ (3 / 2 : ℝ) / α * (1 + epsC4 α y) *
          deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (y / α) *
          Real.exp (-α * Real.pi * y) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16_lb (by positivity))
      (Real.exp_pos _).le
  have hy_rpow : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hexp_split : Real.exp (-α * Real.pi * y) =
      Real.exp (-Real.pi * y / α) * Real.exp (-Real.pi * y * (α - 1 / α)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hα_pos.ne']; ring
  have hfirst4 :
      2 * Real.pi * Real.sqrt y * (Real.pi * y / α - 3 / 2) * Real.exp (-Real.pi * y / α) +
        3 * Real.pi * Real.sqrt y * α ^ 2 * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
          (1 - epsC1_repaired α y) * Real.exp (-α * Real.pi * y) -
        2 * Real.pi ^ 2 * y ^ (3 / 2 : ℝ) * α ^ 3 * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
          (1 + epsC3_repaired α y) * Real.exp (-α * Real.pi * y) ≤
      (3 / 2) * Real.sqrt y * deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (y / α) +
        y ^ (3 / 2 : ℝ) / α *
          deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u 0) t) (y / α) +
        3 * Real.pi * Real.sqrt y * α ^ 2 * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
          (1 - epsC1_repaired α y) * Real.exp (-α * Real.pi * y) -
        2 * Real.pi ^ 2 * y ^ (3 / 2 : ℝ) * α ^ 3 * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
          (1 + epsC3_repaired α y) * Real.exp (-α * Real.pi * y) := by linarith [h15]
  have h_scaled := mul_le_mul_of_nonneg_left (add_le_add hfirst4 hd2_scaled)
    (by positivity : 0 ≤ (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)))
  refine le_trans (le_of_eq ?_) (h_scaled.trans (lemma410_repaired h))
  rw [lowerBoundLc_apply, hy_rpow, hexp_split]
  field_simp [Real.pi_ne_zero, hα_pos.ne']
  ring

/-! ### 2. Interval Bounds for $\mathcal{L}_c(\alpha, y) \ge 1 / 40$ on $\mathcal{R}_c$ -/

private lemma mul_exp_antitoneOn {c : ℝ} (hc : 1 < c * (5 / 6 : ℝ)) :
    AntitoneOn (fun u : ℝ ↦ u * Real.exp (-c * u)) (Ici (5 / 6 : ℝ)) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.exp (-c * t))
      ((1 - c * u) * Real.exp (-c * u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (Real.exp (-c * u) * (-c)) u :=
      (((hasDerivAt_id u).const_mul (-c)).congr_deriv (by ring)).exp
    exact (h1.mul h2).congr_deriv (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
  rw [interior_Ici, mem_Ioi] at hu
  rw [(hd u).deriv]
  have hc_pos : 0 < c := by nlinarith only [hc]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hc, hu, hc_pos]) (Real.exp_pos _).le

private lemma exp_neg_pi_mul_11_30_lt : Real.exp (-Real.pi * (11 / 30 : ℝ)) < 0.3164 :=
  Real.exp_neg_pi_mul_lt_of_bound (11 / 30) 0.3164 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_03872_gt : (0.2961 : ℝ) < Real.exp (-Real.pi * (0.3872 : ℝ)) :=
  exp_neg_pi_mul_gt_of_bound 0.3872 0.2961 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_03872_lt : Real.exp (-Real.pi * (0.3872 : ℝ)) < 0.2964 :=
  Real.exp_neg_pi_mul_lt_of_bound 0.3872 0.2964 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_04224_gt : (0.2652 : ℝ) < Real.exp (-Real.pi * (0.4224 : ℝ)) :=
  exp_neg_pi_mul_gt_of_bound 0.4224 0.2652 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_04224_lt : Real.exp (-Real.pi * (0.4224 : ℝ)) < 0.2654 :=
  Real.exp_neg_pi_mul_lt_of_bound 0.4224 0.2654 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_0506_gt : (0.2039 : ℝ) < Real.exp (-Real.pi * (0.506 : ℝ)) :=
  exp_neg_pi_mul_gt_of_bound 0.506 0.2039 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_0506_lt : Real.exp (-Real.pi * (0.506 : ℝ)) < 0.2041 :=
  Real.exp_neg_pi_mul_lt_of_bound 0.506 0.2041 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_088_gt : (0.0629 : ℝ) < Real.exp (-Real.pi * (0.88 : ℝ)) :=
  exp_neg_pi_mul_gt_of_bound 0.88 0.0629 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_096_gt : (0.0489 : ℝ) < Real.exp (-Real.pi * (0.96 : ℝ)) :=
  exp_neg_pi_mul_gt_of_bound 0.96 0.0489 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma lowerBoundLc_six_fifths_interval {u u_lo u_hi e_hi_gt e_lo_lt th_ub : ℝ}
    (hu_lo : 5 / 6 ≤ u_lo) (hlo : u_lo ≤ u) (hhi : u ≤ u_hi)
    (h_gt : e_hi_gt < Real.exp (-Real.pi * (11 / 25 * u_hi)))
    (h_lt : Real.exp (-Real.pi * (11 / 25 * u_lo)) < e_lo_lt)
    (hth_nn : 0 ≤ th_ub) (hth : Real.jacobiTheta₂Cos u (1 / 2) ≤ th_ub)
    (hnum : (1 / 40 : ℝ) ≤ (3.1415 * u_lo - 3 / 2) +
      ((54 / 25 : ℝ) * 0.999 * e_hi_gt -
          3.1416 * 1.003 * (1296 / 625) * u_lo * e_lo_lt) * th_ub -
        2 * 1.001 * 3.1416 * u_lo * (0.151851 : ℝ) ^ 2) :
    (1 / 40 : ℝ) ≤ (Real.pi * u - 3 / 2) +
      ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
        Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (36 / 25 - 1)) -
      2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * (36 / 25)) := by
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hu56 : 5 / 6 ≤ u := hu_lo.trans hlo
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu56
  have hA_nonpos : ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
      Real.exp (-Real.pi * u * (36 / 25 - 1)) ≤ 0 := by
    have hpiu : 3.1415 * (5 / 6) ≤ Real.pi * u :=
      mul_le_mul hpi_lo.le hu56 (by norm_num) (by positivity)
    have hcoeff : (3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2 ≤ 0 := by
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (Real.exp_pos _).le
  have hth_step := mul_le_mul_of_nonpos_left hth hA_nonpos
  have hexp_pos_part : e_hi_gt ≤ Real.exp (-Real.pi * u * (36 / 25 - 1)) := by
    refine h_gt.le.trans (Real.exp_le_exp.mpr ?_)
    have : -Real.pi * (11 / 25 * u_hi) ≤ -Real.pi * (11 / 25 * u) := by
      nlinarith [Real.pi_pos]
    linarith [show -Real.pi * u * (36 / 25 - 1) = -Real.pi * (11 / 25 * u) by ring]
  have hanti1 := mul_exp_antitoneOn (c := Real.pi * (11 / 25)) (by nlinarith [hpi_lo])
    (mem_Ici.mpr hu_lo) (mem_Ici.mpr hu56) hlo
  dsimp only at hanti1
  have hue1 : u * Real.exp (-Real.pi * u * (36 / 25 - 1)) ≤ u_lo * e_lo_lt := by
    have heq : u * Real.exp (-Real.pi * u * (36 / 25 - 1)) =
        u * Real.exp (-(Real.pi * (11 / 25)) * u) := by congr 1; ring_nf
    have heq0 : u_lo * Real.exp (-Real.pi * (11 / 25 * u_lo)) =
        u_lo * Real.exp (-(Real.pi * (11 / 25)) * u_lo) := by congr 1; ring_nf
    rw [heq]; rw [← heq0] at hanti1
    exact hanti1.trans (mul_le_mul_of_nonneg_left h_lt.le (by linarith))
  have hA_lb : (54 / 25 : ℝ) * 0.999 * e_hi_gt -
        3.1416 * 1.003 * (1296 / 625) * u_lo * e_lo_lt ≤
      ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
        Real.exp (-Real.pi * u * (36 / 25 - 1)) := by
    have h1 : (54 / 25 : ℝ) * 0.999 * e_hi_gt ≤
        (3 / 2) * 0.999 * (36 / 25) * Real.exp (-Real.pi * u * (36 / 25 - 1)) := by
      rw [show (3 / 2 : ℝ) * 0.999 * (36 / 25) = (54 / 25 : ℝ) * 0.999 by norm_num]
      exact mul_le_mul_of_nonneg_left hexp_pos_part (by norm_num)
    have h2 : Real.pi * 1.003 * (36 / 25) ^ 2 * (u * Real.exp (-Real.pi * u * (36 / 25 - 1))) ≤
        3.1416 * 1.003 * (1296 / 625) * (u_lo * e_lo_lt) :=
      mul_le_mul (by linarith) hue1 (by positivity) (by positivity)
    linarith
  have hanti2 := mul_exp_antitoneOn (c := Real.pi * (36 / 25)) (by nlinarith [hpi_lo])
    (mem_Ici.mpr hu_lo) (mem_Ici.mpr hu56) hlo
  dsimp only at hanti2
  have ht3_exp : Real.exp (-(Real.pi * (36 / 25)) * u_lo) ≤ (0.151851 : ℝ) ^ 2 := by
    have h1 : Real.exp (-(Real.pi * (36 / 25)) * u_lo) ≤
        Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : (6 / 5 : ℝ) ≤ 36 / 25 * u_lo := by nlinarith
      nlinarith [Real.pi_pos]
    exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_three_fifths_lt.le 2)
  have ht3 : 2 * 1.001 * Real.pi * (u * Real.exp (-Real.pi * u * (36 / 25))) ≤
      2 * 1.001 * 3.1416 * u_lo * (0.151851 : ℝ) ^ 2 := by
    have hu_le : u * Real.exp (-Real.pi * u * (36 / 25)) ≤ u_lo * (0.151851 : ℝ) ^ 2 := by
      rw [show u * Real.exp (-Real.pi * u * (36 / 25)) =
        u * Real.exp (-(Real.pi * (36 / 25)) * u) by congr 1; ring_nf]
      exact hanti2.trans (mul_le_mul_of_nonneg_left ht3_exp (by linarith))
    have hpi_c : 2 * 1.001 * Real.pi ≤ 2 * 1.001 * 3.1416 := by linarith
    calc 2 * 1.001 * Real.pi * (u * Real.exp (-Real.pi * u * (36 / 25)))
      _ ≤ (2 * 1.001 * 3.1416) * (u_lo * (0.151851 : ℝ) ^ 2) :=
          mul_le_mul hpi_c hu_le (by positivity) (by positivity)
      _ = 2 * 1.001 * 3.1416 * u_lo * (0.151851 : ℝ) ^ 2 := by ring
  have ht1 : 3.1415 * u_lo - 3 / 2 ≤ Real.pi * u - 3 / 2 := by
    have : 3.1415 * u_lo ≤ Real.pi * u := mul_le_mul hpi_lo.le hlo (by linarith) (by positivity)
    linarith
  have hmid := mul_le_mul_of_nonneg_right hA_lb hth_nn
  have heq_t2 : ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
        Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (36 / 25 - 1)) =
      ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
        Real.exp (-Real.pi * u * (36 / 25 - 1)) * Real.jacobiTheta₂Cos u (1 / 2) := by ring
  have ht3_eq : 2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * (36 / 25)) =
      2 * 1.001 * Real.pi * (u * Real.exp (-Real.pi * u * (36 / 25))) := by ring
  linarith [hnum, ht1, ht3, hth_step, hmid, heq_t2, ht3_eq]

private lemma lowerBoundLc_six_fifths_tail {u : ℝ} (hu : 1.15 ≤ u)
    (hth1 : Real.jacobiTheta₂Cos u (1 / 2) ≤ 1) :
    (1 / 40 : ℝ) ≤ (Real.pi * u - 3 / 2) +
      ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
        Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (36 / 25 - 1)) -
      2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * (36 / 25)) := by
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h56 : (5 / 6 : ℝ) ≤ 1.15 := by norm_num
  have hanti1 := mul_exp_antitoneOn (c := Real.pi * (11 / 25)) (by nlinarith [hpi_lo])
    (mem_Ici.mpr h56) (mem_Ici.mpr (h56.trans hu)) hu
  dsimp only at hanti1
  have hue1 : u * Real.exp (-Real.pi * u * (36 / 25 - 1)) ≤ 1.15 * 0.2041 := by
    have h0 : Real.exp (-(Real.pi * (11 / 25)) * 1.15) < 0.2041 := by
      simpa only [show (Real.pi * (11 / 25)) * 1.15 = Real.pi * (0.506 : ℝ) by ring, neg_mul]
        using exp_neg_pi_mul_0506_lt
    rw [show u * Real.exp (-Real.pi * u * (36 / 25 - 1)) =
      u * Real.exp (-(Real.pi * (11 / 25)) * u) by congr 1; ring_nf]
    exact hanti1.trans (mul_le_mul_of_nonneg_left h0.le (by norm_num))
  have hanti2 := mul_exp_antitoneOn (c := Real.pi * (36 / 25)) (by nlinarith [hpi_lo])
    (mem_Ici.mpr h56) (mem_Ici.mpr (h56.trans hu)) hu
  dsimp only at hanti2
  have ht3_exp : Real.exp (-(Real.pi * (36 / 25)) * 1.15) ≤ (0.151851 : ℝ) ^ 2 := by
    have h0 : Real.exp (-(Real.pi * (36 / 25)) * 1.15) ≤
        Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]; nlinarith [Real.pi_pos]
    exact h0.trans (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_three_fifths_lt.le 2)
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have ht2_drop : -3.1416 * 1.003 * (36 / 25) ^ 2 * (1.15 * 0.2041) ≤
      ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
        Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (36 / 25 - 1)) := by
    have hth_nn : 0 ≤ Real.jacobiTheta₂Cos u (1 / 2) :=
      Real.jacobiTheta₂Cos_nonneg hu_pos (1 / 2)
    have hpos_drop : 0 ≤ (3 / 2) * 0.999 * (36 / 25) *
        Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (36 / 25 - 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) hth_nn) (Real.exp_pos _).le
    have hneg_part : Real.pi * 1.003 * (36 / 25) ^ 2 *
          (Real.jacobiTheta₂Cos u (1 / 2) * (u * Real.exp (-Real.pi * u * (36 / 25 - 1)))) ≤
        3.1416 * 1.003 * (36 / 25) ^ 2 * (1.15 * 0.2041) :=
      mul_le_mul (by linarith) ((mul_le_of_le_one_left (by positivity) hth1).trans hue1)
        (by positivity) (by positivity)
    linarith only [hpos_drop, hneg_part]
  have ht3 : 2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * (36 / 25)) ≤
      2 * 1.001 * 3.1416 * (1.15 * (0.151851 : ℝ) ^ 2) := by
    have hu_le : u * Real.exp (-Real.pi * u * (36 / 25)) ≤ 1.15 * (0.151851 : ℝ) ^ 2 := by
      rw [show u * Real.exp (-Real.pi * u * (36 / 25)) =
        u * Real.exp (-(Real.pi * (36 / 25)) * u) by congr 1; ring_nf]
      exact hanti2.trans (mul_le_mul_of_nonneg_left ht3_exp (by norm_num))
    have hpi_c : 2 * 1.001 * Real.pi ≤ 2 * 1.001 * 3.1416 := by linarith
    calc 2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * (36 / 25))
      _ = (2 * 1.001 * Real.pi) * (u * Real.exp (-Real.pi * u * (36 / 25))) := by ring
      _ ≤ (2 * 1.001 * 3.1416) * (1.15 * (0.151851 : ℝ) ^ 2) :=
          mul_le_mul hpi_c hu_le (by positivity) (by positivity)
      _ = 2 * 1.001 * 3.1416 * (1.15 * (0.151851 : ℝ) ^ 2) := by ring
  have ht1 : 3.1415 * 1.15 - 3 / 2 ≤ Real.pi * u - 3 / 2 := by
    have : 3.1415 * 1.15 ≤ Real.pi * u := mul_le_mul hpi_lo.le hu (by norm_num) (by positivity)
    linarith only [this]
  have hnum : (1 / 40 : ℝ) ≤ (3.1415 * 1.15 - 3 / 2) -
      3.1416 * 1.003 * (36 / 25) ^ 2 * (1.15 * 0.2041) -
      2 * 1.001 * 3.1416 * (1.15 * (0.151851 : ℝ) ^ 2) := by norm_num
  linarith only [ht1, ht2_drop, ht3, hnum]

/-- Uniform strict lower bound `1 / 40 ≤ lowerBoundLc α y` throughout `regionRc`. -/
theorem lemma412_repaired {α y : ℝ} (h : (α, y) ∈ regionRc) :
    (1 / 40 : ℝ) ≤ lowerBoundLc α y := by
  rcases regionRc_bounds h with ⟨hα_pos, hy_pos, hyα, _⟩
  obtain ⟨hα_ge, _⟩ := (mem_regionRc_iff (α, y)).mp h
  let u : ℝ := y / α
  let s : ℝ := α ^ 2
  have hs_ge : 36 / 25 ≤ s := by dsimp only [s]; nlinarith
  have hy_eq : y = u * α := (div_mul_cancel₀ y hα_pos.ne').symm
  have hc1 : 0.999 ≤ 1 - epsC1_repaired α y := by linarith [epsC1_repaired_le h]
  have hc3 : 1 + epsC3_repaired α y ≤ 1.003 := by linarith [epsC3_repaired_le h]
  have hc4 : 1 + epsC4 α y ≤ 1.001 := by linarith [epsC4_le h]
  have hstep1 : (Real.pi * u - 3 / 2) +
      ((3 / 2) * 0.999 * s - Real.pi * u * 1.003 * s ^ 2) *
        Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (s - 1)) -
      2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * s) ≤ lowerBoundLc α y := by
    rw [lowerBoundLc_apply]
    have hcoeff : (3 / 2) * 0.999 * s - Real.pi * u * 1.003 * s ^ 2 ≤
        (3 / 2) * α ^ 2 * (1 - epsC1_repaired α y) -
          Real.pi * y * α ^ 3 * (1 + epsC3_repaired α y) := by
      have h1 : (3 / 2) * 0.999 * α ^ 2 ≤ (3 / 2) * α ^ 2 * (1 - epsC1_repaired α y) := by
        nlinarith [sq_nonneg α]
      have h2 : Real.pi * y * α ^ 3 * (1 + epsC3_repaired α y) ≤
          Real.pi * u * 1.003 * (α ^ 2) ^ 2 := by
        calc Real.pi * y * α ^ 3 * (1 + epsC3_repaired α y)
          _ = (Real.pi * u * (α ^ 2) ^ 2) * (1 + epsC3_repaired α y) := by rw [hy_eq]; ring
          _ ≤ (Real.pi * u * (α ^ 2) ^ 2) * 1.003 := mul_le_mul_of_nonneg_left hc3 (by positivity)
          _ = Real.pi * u * 1.003 * (α ^ 2) ^ 2 := by ring
      dsimp only [s]; linarith
    have hterm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff
        (Real.jacobiTheta₂Cos_nonneg (div_pos hy_pos hα_pos) (1 / 2)))
      (Real.exp_pos (-Real.pi * y * (α - 1 / α))).le
    have hterm3 : 2 * (1 + epsC4 α y) * (Real.pi * y / α) * Real.exp (-α * Real.pi * y) ≤
        2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * s) := by
      rw [show Real.pi * y / α = Real.pi * u by dsimp only [u]; ring,
        show -α * Real.pi * y = -Real.pi * u * s by dsimp only [u, s]; field_simp [hα_pos.ne']]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc4 zero_le_two) (by positivity)) (Real.exp_pos _).le
    have h_exp_eq : -Real.pi * y * (α - 1 / α) = -Real.pi * u * (s - 1) := by
      dsimp only [u, s]; field_simp [hα_pos.ne']
    have h_pi_eq : Real.pi * y / α = Real.pi * u := by dsimp only [u]; ring
    rw [h_exp_eq, show (y / α) = u from rfl] at hterm2
    rw [h_pi_eq] at hterm3
    rw [h_exp_eq, h_pi_eq, show (y / α) = u from rfl]
    linarith only [hterm2, hterm3]
  let f : ℝ → ℝ := fun t ↦ (Real.pi * u * 1.003 * t ^ 2 - (3 / 2) * 0.999 * t) *
    Real.exp (-Real.pi * u * (t - 1))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      ((Real.pi * u * t * (2 * 1.003 + (3 / 2) * 0.999 - Real.pi * u * 1.003 * t) -
        (3 / 2) * 0.999) * Real.exp (-Real.pi * u * (t - 1))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi * u * 1.003 * x ^ 2 - (3 / 2) * 0.999 * x)
        (Real.pi * u * 1.003 * (2 * t) - (3 / 2) * 0.999) t :=
      ((((hasDerivAt_id t).fun_pow 2).const_mul (Real.pi * u * 1.003)).fun_sub
        ((hasDerivAt_id t).const_mul ((3 / 2) * 0.999))).congr_deriv
        (by simp only [id_eq]; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.pi * u * (x - 1)))
        (Real.exp (-Real.pi * u * (t - 1)) * (-Real.pi * u)) t :=
      (((hasDerivAt_id t).sub_const 1).const_mul (-Real.pi * u) |>.congr_deriv (by ring)).exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hf_anti : AntitoneOn f (Ici (36 / 25 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hf_deriv t).deriv]
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have hprod : 3.1415 * (5 / 6) * (36 / 25) ≤ Real.pi * u * t :=
      mul_le_mul (mul_le_mul hpi.le hyα (by norm_num) (by positivity)) ht.le (by norm_num)
        (by positivity)
    have hneg : 2 * 1.003 + (3 / 2) * 0.999 - Real.pi * u * 1.003 * t ≤ 0 := by nlinarith
    have hlin : Real.pi * u * t * (2 * 1.003 + (3 / 2) * 0.999 - Real.pi * u * 1.003 * t) -
        (3 / 2) * 0.999 ≤ 0 :=
      sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by norm_num))
    exact mul_nonpos_of_nonpos_of_nonneg hlin (Real.exp_pos _).le
  have hfs := hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs_ge) hs_ge
  have hu56 : (5 / 6 : ℝ) ≤ u := hyα
  have hexp_s : Real.exp (-Real.pi * u * s) ≤ Real.exp (-Real.pi * u * (36 / 25)) :=
    Real.exp_le_exp.mpr (by
      have hmul := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ Real.pi * u)
      linarith)
  have hstep2 : (Real.pi * u - 3 / 2) +
      ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
        Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (36 / 25 - 1)) -
      2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * (36 / 25)) ≤
      (Real.pi * u - 3 / 2) +
        ((3 / 2) * 0.999 * s - Real.pi * u * 1.003 * s ^ 2) *
          Real.jacobiTheta₂Cos u (1 / 2) * Real.exp (-Real.pi * u * (s - 1)) -
        2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * s) := by
    have hf_le : ((3 / 2) * 0.999 * (36 / 25) - Real.pi * u * 1.003 * (36 / 25) ^ 2) *
          Real.exp (-Real.pi * u * (36 / 25 - 1)) ≤
        ((3 / 2) * 0.999 * s - Real.pi * u * 1.003 * s ^ 2) *
          Real.exp (-Real.pi * u * (s - 1)) := by
      dsimp only [f] at hfs; linarith
    have hth_mul := mul_le_mul_of_nonneg_right hf_le
      (Real.jacobiTheta₂Cos_nonneg (div_pos hy_pos hα_pos) (1 / 2))
    have ht3_le : 2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * s) ≤
        2 * 1.001 * (Real.pi * u) * Real.exp (-Real.pi * u * (36 / 25)) :=
      mul_le_mul_of_nonneg_left hexp_s (by positivity)
    linarith only [hth_mul, ht3_le]
  refine le_trans ?_ (hstep2.trans hstep1)
  have halt_gen : ∀ {u_lo u_hi e_hi_gt : ℝ}, 5 / 6 ≤ u_lo → u_lo ≤ u → u ≤ u_hi →
      e_hi_gt < Real.exp (-Real.pi * u_hi) →
      Real.jacobiTheta₂Cos u (1 / 2) ≤ 1 - 2 * e_hi_gt + 2 * (0.07296 : ℝ) ^ 4 :=
    fun {u_lo u_hi e_hi_gt} h56 _ huhi he ↦ by
      have h16 := (lemma416 hα_pos hy_pos hyα).2.1
      have he1 : Real.exp (-Real.pi * u_hi) ≤ Real.exp (-Real.pi * u) :=
        Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos, huhi])
      have he4 : Real.exp (-4 * Real.pi * u) ≤ (0.07296 : ℝ) ^ 4 := by
        have : Real.exp (-4 * Real.pi * u) ≤ Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp]; nlinarith only [Real.pi_pos, h56, hu56]
        exact this.trans (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_five_sixths_lt.le 4)
      have heq1 : -Real.pi * u = -Real.pi * y / α := by dsimp only [u]; ring
      have heq4 : -4 * Real.pi * u = -4 * Real.pi * y / α := by dsimp only [u]; ring
      rw [← heq1, ← heq4] at h16
      linarith only [h16, he1, he4, he]
  rcases le_or_gt u 0.88 with h1 | h1
  · refine lowerBoundLc_six_fifths_interval le_rfl hyα h1
      (by simpa only [show (11 / 25 : ℝ) * 0.88 = 0.3872 by norm_num] using exp_neg_pi_mul_03872_gt)
      (by simpa only [show (11 / 25 : ℝ) * (5 / 6) = 11 / 30 by norm_num] using
        exp_neg_pi_mul_11_30_lt)
      (by norm_num) (halt_gen le_rfl hyα h1 exp_neg_pi_mul_088_gt) (by norm_num)
  rcases le_or_gt u 0.96 with h2 | h2
  · refine lowerBoundLc_six_fifths_interval (by norm_num) h1.le h2
      (by simpa only [show (11 / 25 : ℝ) * 0.96 = 0.4224 by norm_num] using exp_neg_pi_mul_04224_gt)
      (by simpa only [show (11 / 25 : ℝ) * 0.88 = 0.3872 by norm_num] using exp_neg_pi_mul_03872_lt)
      (by norm_num) (halt_gen (by norm_num) h1.le h2 exp_neg_pi_mul_096_gt) (by norm_num)
  rcases le_or_gt u 1.15 with h3 | h3
  · refine lowerBoundLc_six_fifths_interval (by norm_num) h2.le h3
      (by simpa only [show (11 / 25 : ℝ) * 1.15 = 0.506 by norm_num] using exp_neg_pi_mul_0506_gt)
      (by simpa only [show (11 / 25 : ℝ) * 0.96 = 0.4224 by norm_num] using exp_neg_pi_mul_04224_lt)
      zero_le_one (lemma416 hα_pos hy_pos hyα).1 (by norm_num)
  · exact lowerBoundLc_six_fifths_tail h3.le (lemma416 hα_pos hy_pos hyα).1

/-- Vertical positivity $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y) > 0$
throughout $\mathcal{R}_c$. -/
theorem lemma409 {α y : ℝ} (h : (α, y) ∈ regionRc) :
    0 < deriv (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      y := by
  rcases regionRc_bounds h with ⟨hα_pos, hy_pos, _, _⟩
  have hpre : 0 < 2 * α ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / α) := by
    positivity
  exact (mul_pos hpre (lt_of_lt_of_le (by norm_num) (lemma412_repaired h))).trans_le
    (lemma411_repaired h)

end Papers.arxiv_2302_05042

end
