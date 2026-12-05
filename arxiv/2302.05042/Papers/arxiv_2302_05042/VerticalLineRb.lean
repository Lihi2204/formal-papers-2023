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
public import Papers.arxiv_2302_05042.VerticalLineZeros

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Vertical-Line Monotonicity on Region $\mathcal{R}_b$

This module formalizes the complete vertical-line monotonicity analysis of
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ on the subregion
$\mathcal{R}_b = \{(\alpha, y) \in \mathbb{R}^2 : 1 \le \alpha \le \frac{6}{5},\; y \ge 1\}$
under standard Lean axioms:

1. The double-sum off-diagonal error ratio `regionRbB` and simultaneous off-diagonal bounds
   `lemma48`, `lemma48_part1`, and `lemma48_part2` on $\alpha \in [1, \frac{6}{5}]$,
   $y \ge \frac{\sqrt{3}}{2}$, together with `regionRbB_nonneg` and the uniform bound
   `regionRbB_le` ($\le 0.07$) on $\mathcal{R}_b$.
2. The repaired lower-bound function `lowerBoundLb` and lower bound `lemma43_repaired` on
   $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ throughout $\mathcal{R}_b$.
3. Polynomial-exponential positivity `lemma44_repaired` ($\mathcal{L}_b \ge 0.316(\alpha^2 - 1)$)
   throughout $\mathcal{R}_b$, yielding `lemma42` ($\partial_y \mathcal{W}_{1/(2\pi)} \ge 0$ on
   $\mathcal{R}_b$) and `lemma42_strict` ($> 0$ for $\alpha > 1$).

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 4: `\label{Lemma48}` (`lemma48`, `lemma48_part1`, `lemma48_part2`),
    `\label{Lemma43}` (`lemma43_repaired`), `\label{Lemma44}` (`lemma44_repaired`),
    and `\label{Lemma42}` (`lemma42`, `lemma42_strict`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Private Summability and Square-Root Helpers -/

private lemma sqrt_three_gt : (1.732 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma summable_nat_pow_mul_exp_neg_pi {k : ℕ} {X : ℝ} (hX : 0 < X) :
    Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X) := by
  simpa using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat k hX 0

private lemma summable_double_nat_pow_exp (k : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℕ × ℕ ↦ ((p.1 + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * y *
        (((p.1 + 1 : ℕ) : ℝ) ^ 2 * α + ((p.2 + 1 : ℕ) : ℝ) ^ 2 / α)) := by
  have h1 : Summable fun n : ℕ ↦
      ‖((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (α * y))‖ :=
    (summable_nat_pow_mul_exp_neg_pi (k := k) (mul_pos hα hy)).congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2_raw : Summable fun m : ℕ ↦ Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / α)) := by
    simpa using summable_nat_pow_mul_exp_neg_pi (k := 0) (div_pos hy hα)
  have h2 : Summable fun m : ℕ ↦ ‖Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / α))‖ :=
    h2_raw.congr fun m ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (summable_mul_of_summable_norm h1 h2).congr fun p ↦ by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma summable_double_nat_sign_pow_exp (k : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ ((p.2 + 1) * (p.1 + 1)) * ((p.1 + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * y *
        (((p.1 + 1 : ℕ) : ℝ) ^ 2 * α + ((p.2 + 1 : ℕ) : ℝ) ^ 2 / α)) := by
  refine Summable.of_norm_bounded (summable_double_nat_pow_exp k hα hy) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]

private lemma summable_double_nat_sign_pow_exp_swap (k : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ ((p.2 + 1) * (p.1 + 1)) * ((p.1 + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * y *
        (((p.2 + 1 : ℕ) : ℝ) ^ 2 * α + ((p.1 + 1 : ℕ) : ℝ) ^ 2 / α)) :=
  (summable_double_nat_sign_pow_exp k (inv_pos.mpr hα) hy).congr fun p ↦ by
    congr 2; field_simp [hα.ne']; ring

private lemma summable_outer_tsum_of_prod {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Summable fun n : ℕ ↦ ∑' m : ℕ, f (n, m) := by
  have hg : Summable (fun x : (Σ _ : ℕ, ℕ) ↦ f (x.1, x.2)) :=
    hf.comp_injective (fun a b h ↦ by cases a; cases b; simp_all)
  exact (hg.hasSum.sigma (fun n ↦ (hf.prod_factor n).hasSum)).summable

/-! ### 2. Double-Sum Off-Diagonal Error Bounds on $\alpha \in [1, \frac{6}{5}]$ -/

/-- Explicit off-diagonal double-sum error ratio
$B(\alpha_0, y) = \frac{2^6 \alpha_0 \pi y e^{-3 \pi y \alpha_0}}{1 - 2^6 e^{-5 \pi y \alpha_0}}$.
-/
def regionRbB (α₀ y : ℝ) : ℝ :=
  2 ^ 6 * α₀ * Real.pi * y * Real.exp (-3 * Real.pi * y * α₀) /
    (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀))

/-- Unapplied definitional unfolding of `regionRbB`. -/
lemma regionRbB_def (α₀ : ℝ) :
    regionRbB α₀ = fun y ↦
      2 ^ 6 * α₀ * Real.pi * y * Real.exp (-3 * Real.pi * y * α₀) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀)) := by
  rfl

@[simp]
theorem regionRbB_apply (α₀ y : ℝ) :
    regionRbB α₀ y =
      2 ^ 6 * α₀ * Real.pi * y * Real.exp (-3 * Real.pi * y * α₀) /
        (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀)) := by
  rfl

private lemma regionRbB_denom_bounds {α₀ y : ℝ} (hα₀ : 5 / 6 ≤ α₀) (hy : Real.sqrt 3 / 2 ≤ y) :
    1 / 2 < 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀) ∧
      1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α₀) < 1 := by
  have hy_gt : 0.866 < y := by linarith [sqrt_three_gt]
  have hpi := Real.pi_gt_d4
  have hyα : 0.866 * (5 / 6) ≤ y * α₀ := mul_le_mul hy_gt.le hα₀ (by positivity) (by positivity)
  have hu : 11 < 5 * Real.pi * y * α₀ := by nlinarith
  have hfac := Real.pow_div_factorial_le_exp (5 * Real.pi * y * α₀) (by positivity) 6
  have hpow : (1771561 : ℝ) ≤ (5 * Real.pi * y * α₀) ^ 6 :=
    (by norm_num : (1771561 : ℝ) = (11 : ℝ) ^ 6) ▸ pow_le_pow_left₀ (by norm_num) hu.le 6
  rw [show ((6 : ℕ).factorial : ℝ) = 720 from
    by exact_mod_cast (by decide : Nat.factorial 6 = 720)] at hfac
  have hexp_lt : (2 : ℝ) ^ 6 * Real.exp (-5 * Real.pi * y * α₀) < 1 / 2 := by
    rw [show -5 * Real.pi * y * α₀ = -(5 * Real.pi * y * α₀) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  exact ⟨by linarith, by linarith [Real.exp_pos (-5 * Real.pi * y * α₀)]⟩

/-- Nonnegativity of `regionRbB` for $\alpha_0 \ge \frac{5}{6}$ and $y \ge \frac{\sqrt{3}}{2}$. -/
theorem regionRbB_nonneg {α₀ y : ℝ} (hα₀ : 5 / 6 ≤ α₀) (hy : Real.sqrt 3 / 2 ≤ y) :
    0 ≤ regionRbB α₀ y := by
  have hden := (regionRbB_denom_bounds hα₀ hy).1
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [regionRbB_apply]
  exact div_nonneg (by positivity) (by linarith)

/-- Uniform upper bound $B(\alpha_0, y) \le 0.07$ for $(\alpha, y) \in \mathcal{R}_b$ and
$\alpha_0 \in [\alpha^{-1}, \alpha]$. -/
theorem regionRbB_le {α y α₀ : ℝ} (h : (α, y) ∈ regionRb) (hα₀ : α₀ ∈ Icc α⁻¹ α) :
    regionRbB α₀ y ≤ 0.07 := by
  obtain ⟨hα₁, hα₂, hy₁⟩ := (mem_regionRb_iff (α, y)).mp h
  have hα_pos : 0 < α := by linarith
  have hinv_ge : 5 / 6 ≤ α⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hα_pos]; linarith
  have hα₀_ge : 5 / 6 ≤ α₀ := hinv_ge.trans hα₀.1
  let t : ℝ := y * α₀
  have ht_ge : 5 / 6 ≤ t := by
    dsimp only [t]; nlinarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let f : ℝ → ℝ := fun s ↦ s * Real.exp (-3 * Real.pi * s)
  have hf_deriv : ∀ s : ℝ,
      HasDerivAt f ((1 - 3 * Real.pi * s) * Real.exp (-3 * Real.pi * s)) s := fun s ↦ by
    have h1 := hasDerivAt_id s
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-3 * Real.pi * u))
        (Real.exp (-3 * Real.pi * s) * (-3 * Real.pi)) s :=
      (((hasDerivAt_id s).const_mul (-3 * Real.pi)).congr_deriv (by ring)).exp
    exact (h1.mul h2).congr_deriv (by dsimp; ring)
  have hf_anti : AntitoneOn f (Ici (5 / 6 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hf_deriv s).deriv]
    have hneg : 1 - 3 * Real.pi * s ≤ 0 := by nlinarith [hs.le, hpi_lo]
    exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
  have hf_le : f t ≤ f (5 / 6) := hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht_ge) ht_ge
  have hexp_1963 : (7.011 : ℝ) ≤ Real.exp 1.963 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.963) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have hexp_52 : (2416 : ℝ) ≤ Real.exp (5 / 2 * Real.pi) := by
    have h1 : (7.011 : ℝ) ^ 4 ≤ (Real.exp 1.963) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp_1963 4
    have hpow : (Real.exp 1.963) ^ 4 = Real.exp (4 * 1.963) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hle : Real.exp (4 * 1.963) ≤ Real.exp (5 / 2 * Real.pi) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [show (2416 : ℝ) ≤ (7.011 : ℝ) ^ 4 by norm_num]
  have hexp_neg_52 : Real.exp (-(5 / 2 * Real.pi)) ≤ 1 / 2416 := by
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    exact hexp_52
  have hnum_le : 64 * Real.pi * t * Real.exp (-3 * Real.pi * t) ≤
      64 * 3.1416 * (5 / 6) * (1 / 2416) := by
    have hmul : 64 * Real.pi * t * Real.exp (-3 * Real.pi * t) =
        64 * Real.pi * f t := by dsimp only [f]; ring
    rw [hmul]
    have hft_le : f t ≤ (5 / 6) * (1 / 2416) := by
      refine hf_le.trans ?_
      dsimp only [f]
      rw [show -3 * Real.pi * (5 / 6 : ℝ) = -(5 / 2 * Real.pi) by ring]
      exact mul_le_mul_of_nonneg_left hexp_neg_52 (by norm_num)
    have hf_nn : 0 ≤ f t := mul_nonneg (by linarith) (Real.exp_pos _).le
    have h1 := mul_le_mul (by linarith : 64 * Real.pi ≤ 64 * 3.1416) hft_le hf_nn (by positivity)
    exact h1.trans_eq (by ring)
  have hexp_1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_13 : (400000 : ℝ) ≤ Real.exp (5 * Real.pi * t) := by
    have h1 : (2.7 : ℝ) ^ 13 ≤ (Real.exp 1) ^ 13 := pow_le_pow_left₀ (by norm_num) hexp_1 13
    have hpow : (Real.exp 1) ^ 13 = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
    have hle : Real.exp 13 ≤ Real.exp (5 * Real.pi * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [show (400000 : ℝ) ≤ (2.7 : ℝ) ^ 13 by norm_num]
  have hden_ge : 5999 / 6000 ≤ 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * t) := by
    have h1 : Real.exp (-5 * Real.pi * t) ≤ 1 / 400000 := by
      rw [show -5 * Real.pi * t = -(5 * Real.pi * t) by ring, Real.exp_neg, ← one_div,
        one_div_le_one_div (Real.exp_pos _) (by norm_num)]
      exact hexp_13
    linarith
  have hden_pos : 0 < 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * t) := by linarith
  rw [regionRbB_apply,
    show -3 * Real.pi * y * α₀ = -3 * Real.pi * t by dsimp only [t]; ring,
    show 2 ^ 6 * α₀ * Real.pi * y = 64 * Real.pi * t by dsimp only [t]; ring,
    show -5 * Real.pi * y * α₀ = -5 * Real.pi * t by dsimp only [t]; ring]
  refine (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge).trans ?_
  norm_num

private lemma abs_exp_diff_mvt (j : ℕ) (hj : 1 ≤ j) {α y N M : ℝ} (hα : 1 < α) :
    ∃ c ∈ Ioo α⁻¹ α,
      |Real.exp (-Real.pi * y * (M ^ 2 * α + N ^ 2 / α)) -
          α ^ (2 * j) * Real.exp (-Real.pi * y * (N ^ 2 * α + M ^ 2 / α))| =
        α ^ (j - 1) * (α ^ 2 - 1) *
          |((j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)) *
            Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c))| := by
  have hα_pos : 0 < α := by linarith
  have hinv_lt : α⁻¹ < α := by rw [inv_eq_one_div, div_lt_iff₀ hα_pos]; nlinarith
  let ψ : ℝ → ℝ := fun t ↦ t ^ j * Real.exp (-Real.pi * y * (N ^ 2 * t + M ^ 2 / t))
  have hψ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt ψ
      (((j : ℝ) * t ^ (j - 1) - t ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / t ^ 2)) *
        Real.exp (-Real.pi * y * (N ^ 2 * t + M ^ 2 / t))) t := fun t ht ↦ by
    have hdiv := (((hasDerivAt_inv ht.ne').const_mul (M ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (div_eq_mul_inv (M ^ 2) s).symm)).congr_deriv
      (by ring : _ = -M ^ 2 / t ^ 2)
    have hlin := ((((hasDerivAt_id t).const_mul (N ^ 2)).add hdiv).const_mul
      (-Real.pi * y)).congr_deriv (by ring : _ = -Real.pi * y * (N ^ 2 - M ^ 2 / t ^ 2))
    exact ((hasDerivAt_pow j t).mul hlin.exp).congr_deriv (by dsimp; ring_nf)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ψ hinv_lt
    (fun t ht ↦
      (hψ_deriv t (lt_of_lt_of_le (inv_pos.mpr hα_pos) ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hψ_deriv t (lt_trans (inv_pos.mpr hα_pos) ht.1)).differentiableAt.differentiableWithinAt)
  refine ⟨c, hc, ?_⟩
  rw [(hψ_deriv c (lt_trans (inv_pos.mpr hα_pos) hc.1)).deriv] at hslope
  have hdiff_eq : ψ α - ψ α⁻¹ =
      ((j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)) *
        Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c)) * (α - α⁻¹) := by
    rw [eq_div_iff (sub_ne_zero.mpr hinv_lt.ne')] at hslope; linarith
  have hj_pow : α ^ j = α ^ (j - 1) * α := by
    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
  have halg : Real.exp (-Real.pi * y * (M ^ 2 * α + N ^ 2 / α)) -
      α ^ (2 * j) * Real.exp (-Real.pi * y * (N ^ 2 * α + M ^ 2 / α)) =
      -α ^ j * (ψ α - ψ α⁻¹) := by
    dsimp only [ψ]
    rw [inv_pow, show N ^ 2 * α⁻¹ + M ^ 2 / α⁻¹ = M ^ 2 * α + N ^ 2 / α by
      field_simp [hα_pos.ne']; ring, mul_comm 2 j, pow_mul]
    field_simp [hα_pos.ne']; ring
  have hfactor :
      -α ^ j * (((j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)) *
        Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c)) * (α - α⁻¹)) =
      -(α ^ (j - 1) * (α ^ 2 - 1) *
        (((j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)) *
          Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c)))) := by
    rw [hj_pow, inv_eq_one_div]; field_simp [hα_pos.ne']
  rw [halg, hdiff_eq, hfactor, abs_neg, abs_mul,
    abs_of_pos (mul_pos (by positivity) (by nlinarith))]

private lemma sum_tail_geom_bounds {u : ℝ} (hu : 2.26 ≤ u) :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 6 *
        Real.exp (-(24 / 25 * u) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) *
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(24 / 25 * u) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) +
      (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 6 *
        Real.exp (-(24 / 25 * u) * (((k + 3 : ℕ) : ℝ) ^ 2 - 1))) +
      (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(24 / 25 * u) * (((k + 3 : ℕ) : ℝ) ^ 2 - 1))) ≤
      (13 / 5) * Real.exp (-3 * u) := by
  let v := 24 / 25 * u
  have hv : 2.16 ≤ v := by dsimp only [v]; linarith
  have hfac5 := Real.pow_div_factorial_le_exp (5 * v) (by positivity) 5
  have hp5 : (100000 : ℝ) ≤ (5 * v) ^ 5 :=
    (by norm_num : (100000 : ℝ) = (10 : ℝ) ^ 5) ▸ pow_le_pow_left₀ (by norm_num) (by linarith) 5
  rw [show ((5 : ℕ).factorial : ℝ) = 120 from
    by exact_mod_cast (by decide : Nat.factorial 5 = 120)] at hfac5
  have hexp5v : (3 / 2 : ℝ) ^ 6 * 2 ≤ Real.exp (5 * v) := by linarith
  have hstep : ∀ (m p : ℕ), 2 ≤ m → p ≤ 6 →
      ∑' k : ℕ, ((k + m : ℕ) : ℝ) ^ p * Real.exp (-v * (((k + m : ℕ) : ℝ) ^ 2 - 1)) ≤
        2 * ((m : ℝ) ^ p * Real.exp (-v * ((m : ℝ) ^ 2 - 1))) := fun m p hm hp ↦ by
    let a : ℕ → ℝ := fun k ↦
      ((k + m : ℕ) : ℝ) ^ p * Real.exp (-v * (((k + m : ℕ) : ℝ) ^ 2 - 1))
    have hgeom := Real.summable_and_tsum_le_geom (a := a) (r := 1 / 2)
      (fun k ↦ by dsimp only [a]; positivity) (by norm_num) (by norm_num) fun k ↦ ?_
    · exact (show a 0 / (1 - 1 / 2 : ℝ) =
        2 * ((m : ℝ) ^ p * Real.exp (-v * ((m : ℝ) ^ 2 - 1)))
        by dsimp only [a]; simp only [Nat.zero_add]; ring) ▸ hgeom.2
    · dsimp only [a]
      have hkm : (2 : ℝ) ≤ (k : ℝ) + (m : ℝ) := by
        exact_mod_cast le_trans hm (Nat.le_add_left m k)
      have hrat : ((k + 1 + m : ℕ) : ℝ) ≤ 3 / 2 * ((k + m : ℕ) : ℝ) := by push_cast; linarith
      have hpow_le : ((k + 1 + m : ℕ) : ℝ) ^ p ≤ (3 / 2 : ℝ) ^ 6 * ((k + m : ℕ) : ℝ) ^ p :=
        (pow_le_pow_left₀ (by positivity) hrat p).trans ((mul_pow _ _ _).le.trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hp) (by positivity)))
      have hexp_diff : -v * (((k + 1 + m : ℕ) : ℝ) ^ 2 - 1) ≤
          -5 * v + (-v * (((k + m : ℕ) : ℝ) ^ 2 - 1)) := by
        push_cast; have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith only [hv, hk_nn, hm_ge]
      have h1 : Real.exp (-5 * v) ≤ 1 / 2 / (3 / 2 : ℝ) ^ 6 := by
        rw [show -5 * v = -(5 * v) by ring, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
        linarith
      have hexp_step : Real.exp (-v * (((k + 1 + m : ℕ) : ℝ) ^ 2 - 1)) ≤
          (1 / 2 / (3 / 2 : ℝ) ^ 6) * Real.exp (-v * (((k + m : ℕ) : ℝ) ^ 2 - 1)) :=
        (Real.exp_le_exp.mpr hexp_diff).trans ((Real.exp_add _ _).le.trans
          (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))
      exact (mul_le_mul hpow_le hexp_step (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hA : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 6 *
      Real.exp (-v * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) ≤ 128 * Real.exp (-(3 * v)) := by
    refine (hstep 2 6 (by omega) (by omega)).trans_eq ?_
    rw [show -v * (((2 : ℕ) : ℝ) ^ 2 - 1) = -(3 * v) by norm_num; ring]
    push_cast; ring
  have hC : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 *
      Real.exp (-v * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) ≤ 8 * Real.exp (-(3 * v)) := by
    refine (hstep 2 2 (by omega) (by omega)).trans_eq ?_
    rw [show -v * (((2 : ℕ) : ℝ) ^ 2 - 1) = -(3 * v) by norm_num; ring]
    push_cast; ring
  have hA3 : (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 6 *
      Real.exp (-v * (((k + 3 : ℕ) : ℝ) ^ 2 - 1))) ≤ 1458 * Real.exp (-(8 * v)) := by
    refine (hstep 3 6 (by omega) (by omega)).trans_eq ?_
    rw [show -v * (((3 : ℕ) : ℝ) ^ 2 - 1) = -(8 * v) by norm_num; ring]
    push_cast; ring
  have hC3 : (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 2 *
      Real.exp (-v * (((k + 3 : ℕ) : ℝ) ^ 2 - 1))) ≤ 18 * Real.exp (-(8 * v)) := by
    refine (hstep 3 2 (by omega) (by omega)).trans_eq ?_
    rw [show -v * (((3 : ℕ) : ℝ) ^ 2 - 1) = -(8 * v) by norm_num; ring]
    push_cast; ring
  have hAC : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 6 * Real.exp (-v * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) *
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-v * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) ≤
      1024 * Real.exp (-6 * v) :=
    (mul_le_mul hA hC (tsum_nonneg fun _ ↦ by positivity) (by positivity)).trans_eq
      (by rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf)
  have hexp62 : (460 : ℝ) ≤ Real.exp 6.2 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6.2) 11
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have hexp105 : (28900 : ℝ) ≤ Real.exp 10.5 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5.25) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    have hsq : Real.exp 10.5 = Real.exp 5.25 * Real.exp 5.25 := by rw [← Real.exp_add]; norm_num
    nlinarith only [hs, hsq]
  have hexp_le62 : Real.exp (-6 * v) ≤ (1 / 460) * Real.exp (-3 * u) := by
    have h1 : Real.exp (-6.2) ≤ 1 / 460 := by
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
      exact hexp62
    exact (Real.exp_le_exp.mpr (by dsimp only [v]; linarith)).trans
      ((Real.exp_add _ _).le.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))
  have hexp_le105 : Real.exp (-(8 * v)) ≤ (1 / 28900) * Real.exp (-3 * u) := by
    have h1 : Real.exp (-10.5) ≤ 1 / 28900 := by
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
      exact hexp105
    exact (Real.exp_le_exp.mpr (by dsimp only [v]; linarith)).trans
      ((Real.exp_add _ _).le.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))
  have hE : 0 ≤ Real.exp (-3 * u) := (Real.exp_pos _).le
  have hb1 : 1024 * Real.exp (-6 * v) ≤ (1024 / 460) * Real.exp (-3 * u) := by linarith
  have hb2 : 1458 * Real.exp (-(8 * v)) ≤ (1458 / 28900) * Real.exp (-3 * u) := by linarith
  have hb3 : 18 * Real.exp (-(8 * v)) ≤ (18 / 28900) * Real.exp (-3 * u) := by linarith
  have hsum_num : (1024 / 460 + 1458 / 28900 + 18 / 28900) * Real.exp (-3 * u) ≤
      (13 / 5) * Real.exp (-3 * u) := mul_le_mul_of_nonneg_right (by norm_num) hE
  dsimp only [v] at hAC hA3 hC3 hb1 hb2 hb3; linarith

private lemma mul_sq_sub_one_le_half {α : ℝ} (hα₁ : 1 ≤ α) :
    α * (α ^ 2 - 1) ≤ 1 / 2 * (α ^ 4 - 1) := by
  have h1 : 0 ≤ (α ^ 2 - 1) * (α - 1) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (by nlinarith only [hα₁])) (sq_nonneg _)
  linarith [show (α ^ 4 - 1) - 2 * (α * (α ^ 2 - 1)) = (α ^ 2 - 1) * (α - 1) ^ 2 by ring]

private lemma pow_sub_one_le_pow_two_mul {j : ℕ} (hj : j = 1 ∨ j = 2) {α : ℝ} (hα₁ : 1 ≤ α) :
    α ^ (j - 1) * (α ^ 2 - 1) ≤ α ^ (2 * j) - 1 := by
  rcases hj with rfl | rfl
  · simp
  · norm_num; linarith only [mul_sq_sub_one_le_half hα₁, one_le_pow₀ hα₁ (n := 4)]

private lemma term_21_12_bounds (j : ℕ) (hj : j = 1 ∨ j = 2) {α y : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5) (hy : Real.sqrt 3 / 2 ≤ y) :
    (2 : ℝ) ^ (2 * j) *
        |Real.exp (-Real.pi * y * (1 ^ 2 * α + 2 ^ 2 / α)) -
          α ^ (2 * j) * Real.exp (-Real.pi * y * (2 ^ 2 * α + 1 ^ 2 / α))| ≤
      47 * (Real.pi * y / α) * Real.exp (-3 * (Real.pi * y / α)) *
        ((α ^ (2 * j) - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) ∧
      |Real.exp (-Real.pi * y * (2 ^ 2 * α + 1 ^ 2 / α)) -
          α ^ (2 * j) * Real.exp (-Real.pi * y * (1 ^ 2 * α + 2 ^ 2 / α))| ≤
        6 * (Real.pi * y / α) * Real.exp (-3 * (Real.pi * y / α)) *
          ((α ^ (2 * j) - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) := by
  have hα_pos : 0 < α := by linarith
  have hy_gt : 0.866 < y := by linarith [sqrt_three_gt]
  let u : ℝ := Real.pi * y / α
  have hu : 2.26 ≤ u := by
    have hpi := Real.pi_gt_d4; dsimp only [u]; rw [le_div_iff₀ hα_pos]; nlinarith
  have hu_pos : 0 < u := by linarith
  have hpy_nn : 0 ≤ Real.pi * y := by positivity
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl <;> omega
  have hinv_lo : 5 / 6 ≤ α⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hα_pos]; linarith
  have hDj_nn : 0 ≤ (α ^ (2 * j) - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hα₁.le)) (Real.exp_pos _).le
  have hpoly_eq : ∀ c : ℝ, 0 < c → c ^ j * Real.pi * y = c ^ (j - 1) * (c * α * u) := by
    intro c _; conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
    dsimp only [u]; field_simp [hα_pos.ne']
  constructor
  · obtain ⟨c, hc, hmvt⟩ := abs_exp_diff_mvt j hj1 hα₁ (N := 2) (M := 1)
    rw [hmvt, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc_lo : 5 / 6 ≤ c := by linarith [hc.1]
    have hc_hi : c ≤ 6 / 5 := le_trans hc.2.le hα₂
    have hc_pos : 0 < c := by linarith
    have hexp_c : Real.exp (-Real.pi * y * (2 ^ 2 * c + 1 ^ 2 / c)) ≤
        Real.exp (-3 * u) * Real.exp (-Real.pi * y * (α + 1 / α)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiff : (4 * c + 1 / c) - ((α + 1 / α) + 3 / α) = (c - α⁻¹) * (4 - α / c) := by
        rw [inv_eq_one_div]; field_simp [hα_pos.ne', hc_pos.ne']; ring
      have h4 : 0 ≤ 4 - α / c := by rw [sub_nonneg, div_le_iff₀ hc_pos]; linarith
      have hmin : (α + 1 / α) + 3 / α ≤ 4 * c + 1 / c := by
        linarith [mul_nonneg (sub_nonneg.mpr hc.1.le) h4]
      have heq : -3 * u + -Real.pi * y * (α + 1 / α) =
          -Real.pi * y * ((α + 1 / α) + 3 / α) := by
        dsimp only [u]; field_simp [hα_pos.ne']; ring
      rw [show -Real.pi * y * (2 ^ 2 * c + 1 ^ 2 / c) = -Real.pi * y * (4 * c + 1 / c) by ring,
        heq]
      linarith [mul_le_mul_of_nonneg_left hmin hpy_nn]
    have hsub_hi : |(j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (2 ^ 2 - 1 ^ 2 / c ^ 2)| ≤
        29 / 5 * u := by
      have hA_le : (j : ℝ) * c ^ (j - 1) ≤ 12 / 5 := by
        rcases hj with rfl | rfl <;> (simp; linarith)
      have hmul : c ^ j * Real.pi * y * (2 ^ 2 - 1 ^ 2 / c ^ 2) =
          α * u * (4 * c ^ j - c ^ j / c ^ 2) := by
        rw [show c ^ j * Real.pi * y * (2 ^ 2 - 1 ^ 2 / c ^ 2) =
          (c ^ j * Real.pi * y) * (4 - 1 / c ^ 2) by ring, hpoly_eq c hc_pos]
        conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
        field_simp [hc_pos.ne']
      have hfac : 0 ≤ 4 * c ^ j - c ^ j / c ^ 2 ∧ 4 * c ^ j - c ^ j / c ^ 2 ≤ 119 / 25 := by
        rcases hj with rfl | rfl
        · have hc1 : 1 / c ≤ 6 / 5 := by rw [div_le_div_iff₀ hc_pos (by positivity)]; linarith
          have hc2 : 5 / 6 ≤ 1 / c := by rw [div_le_div_iff₀ (by positivity) hc_pos]; linarith
          simp only [pow_one, show c / c ^ 2 = 1 / c by field_simp [hc_pos.ne']]
          constructor <;> linarith
        · rw [show c ^ 2 / c ^ 2 = 1 by field_simp [hc_pos.ne']]; constructor <;> nlinarith
      have hB_nn : 0 ≤ c ^ j * Real.pi * y * (2 ^ 2 - 1 ^ 2 / c ^ 2) := by
        rw [hmul]; exact mul_nonneg (by positivity) hfac.1
      have hB_le : c ^ j * Real.pi * y * (2 ^ 2 - 1 ^ 2 / c ^ 2) ≤ 29 / 5 * u := by
        rw [hmul]; exact (mul_le_mul (mul_le_mul_of_nonneg_right hα₂ hu_pos.le) hfac.2 hfac.1
          (by positivity)).trans (by linarith)
      rw [abs_le]; constructor <;> linarith [show 0 ≤ (j : ℝ) * c ^ (j - 1) by positivity]
    have hpre : (2 : ℝ) ^ (2 * j) * (α ^ (j - 1) * (α ^ 2 - 1)) ≤ 8 * (α ^ (2 * j) - 1) := by
      rcases hj with rfl | rfl
      · norm_num; nlinarith only [hα₁]
      · norm_num; linarith only [mul_sq_sub_one_le_half hα₁.le]
    have hmain := mul_le_mul hpre (mul_le_mul hsub_hi hexp_c (Real.exp_pos _).le (by positivity))
      (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ hα₁.le)))
    have hpos_rhs : 0 ≤ u * Real.exp (-3 * u) *
        ((α ^ (2 * j) - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) :=
      mul_nonneg (by positivity) hDj_nn
    linarith
  · obtain ⟨c, hc, hmvt⟩ := abs_exp_diff_mvt j hj1 hα₁ (N := 1) (M := 2)
    rw [hmvt, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc_lo : 5 / 6 ≤ c := by linarith [hc.1]
    have hc_hi : c ≤ 6 / 5 := le_trans hc.2.le hα₂
    have hc_pos : 0 < c := by linarith
    have hexp_c : Real.exp (-Real.pi * y * (1 ^ 2 * c + 2 ^ 2 / c)) ≤
        Real.exp (-3 * u) * Real.exp (-Real.pi * y * (α + 1 / α)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiff : (c + 4 / c) - ((α + 1 / α) + 3 / α) = (α - c) * (4 / (α * c) - 1) := by
        field_simp [hα_pos.ne', hc_pos.ne']; ring
      have h4 : 0 ≤ 4 / (α * c) - 1 := by
        have hac : α * c ≤ (6 / 5) * (6 / 5) := mul_le_mul hα₂ hc_hi hc_pos.le (by norm_num)
        rw [sub_nonneg, le_div_iff₀ (mul_pos hα_pos hc_pos)]; linarith
      have hmin : (α + 1 / α) + 3 / α ≤ c + 4 / c := by
        linarith [mul_nonneg (sub_nonneg.mpr hc.2.le) h4]
      have heq : -3 * u + -Real.pi * y * (α + 1 / α) =
          -Real.pi * y * ((α + 1 / α) + 3 / α) := by
        dsimp only [u]; field_simp [hα_pos.ne']; ring
      rw [show -Real.pi * y * (1 ^ 2 * c + 2 ^ 2 / c) = -Real.pi * y * (c + 4 / c) by ring, heq]
      linarith [mul_le_mul_of_nonneg_left hmin hpy_nn]
    have hsub_hi : |(j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (1 ^ 2 - 2 ^ 2 / c ^ 2)| ≤
        6 * u := by
      have hA_le : (j : ℝ) * c ^ (j - 1) ≤ 12 / 5 := by
        rcases hj with rfl | rfl <;> (simp; linarith)
      have hmul : -c ^ j * Real.pi * y * (1 ^ 2 - 2 ^ 2 / c ^ 2) =
          α * u * (4 * c ^ j / c ^ 2 - c ^ j) := by
        rw [show -c ^ j * Real.pi * y * (1 ^ 2 - 2 ^ 2 / c ^ 2) =
          (c ^ j * Real.pi * y) * (4 / c ^ 2 - 1) by ring, hpoly_eq c hc_pos]
        conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
        field_simp [hc_pos.ne']
      have hfac : 0 ≤ 4 * c ^ j / c ^ 2 - c ^ j ∧ 4 * c ^ j / c ^ 2 - c ^ j ≤ 4 := by
        rcases hj with rfl | rfl
        · have hc1 : 4 / c ≤ 24 / 5 := by rw [div_le_div_iff₀ hc_pos (by positivity)]; linarith
          have hc2 : 10 / 3 ≤ 4 / c := by rw [div_le_div_iff₀ (by positivity) hc_pos]; linarith
          simp only [pow_one, show 4 * c / c ^ 2 = 4 / c by field_simp [hc_pos.ne']]
          constructor <;> linarith
        · rw [show 4 * c ^ 2 / c ^ 2 = 4 by field_simp [hc_pos.ne']]; constructor <;> nlinarith
      have hB_nn : 0 ≤ α * u * (4 * c ^ j / c ^ 2 - c ^ j) := mul_nonneg (by positivity) hfac.1
      have hB_hi : α * u * (4 * c ^ j / c ^ 2 - c ^ j) ≤ 24 / 5 * u :=
        (mul_le_mul (mul_le_mul_of_nonneg_right hα₂ hu_pos.le) hfac.2 hfac.1
          (by positivity)).trans (by linarith)
      rw [show (j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (1 ^ 2 - 2 ^ 2 / c ^ 2) =
        (j : ℝ) * c ^ (j - 1) + α * u * (4 * c ^ j / c ^ 2 - c ^ j) by linear_combination hmul,
        abs_of_nonneg (add_nonneg (by positivity) hB_nn)]
      linarith
    exact (mul_le_mul (pow_sub_one_le_pow_two_mul hj hα₁.le)
      (mul_le_mul hsub_hi hexp_c (Real.exp_pos _).le (by positivity))
      (by positivity) (sub_nonneg.mpr (one_le_pow₀ hα₁.le))).trans_eq (by ring)

private lemma term_gen_bound (j : ℕ) (hj : j = 1 ∨ j = 2) {α y : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5) (hy : Real.sqrt 3 / 2 ≤ y) (n m : ℕ)
    (hD : 6 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2 - 2) :
    ((n + 1 : ℕ) : ℝ) ^ (2 * j) *
        |Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
          α ^ (2 * j) * Real.exp (-Real.pi * y *
            (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α))| ≤
      4 * (Real.pi * y / α) * ((α ^ (2 * j) - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) *
        (((n + 1 : ℕ) : ℝ) ^ 6 *
          Real.exp (-(24 / 25 * (Real.pi * y / α)) * (((n + 1 : ℕ) : ℝ) ^ 2 - 1))) *
        (((m + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(24 / 25 * (Real.pi * y / α)) * (((m + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
  have hα_pos : 0 < α := by linarith
  have hy_gt : 0.866 < y := by linarith [sqrt_three_gt]
  let u : ℝ := Real.pi * y / α; let v : ℝ := 24 / 25 * u
  let N : ℝ := ((n + 1 : ℕ) : ℝ); let M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hu : 2.26 ≤ u := by
    have hpi := Real.pi_gt_d4; dsimp only [u]; rw [le_div_iff₀ hα_pos]; nlinarith
  have hu_pos : 0 < u := by linarith
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.succ_pos n
  have hM : 1 ≤ M := by dsimp only [M]; exact_mod_cast Nat.succ_pos m
  have hN2 : 1 ≤ N ^ 2 := by nlinarith only [hN]
  have hM2 : 1 ≤ M ^ 2 := by nlinarith only [hM]
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl <;> omega
  obtain ⟨c, hc, hmvt⟩ := abs_exp_diff_mvt j hj1 hα₁ (N := N) (M := M)
  rw [hmvt, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc_lo : 5 / 6 ≤ c := by
    have : 5 / 6 ≤ α⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hα_pos]; linarith
    linarith [hc.1]
  have hc_hi : c ≤ 6 / 5 := le_trans hc.2.le hα₂
  have hc_pos : 0 < c := by linarith
  have hexp_c : Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c)) ≤
      Real.exp (-v * (N ^ 2 + M ^ 2 - 2)) * Real.exp (-Real.pi * y * (α + 1 / α)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hct : 2 ≤ c + 1 / c := by
      have : c + 1 / c - 2 = (c - 1) ^ 2 / c := by field_simp [hc_pos.ne']; ring
      linarith [div_nonneg (sq_nonneg (c - 1)) hc_pos.le]
    have hinv_le : 1 / α ≤ c := (one_div α).symm ▸ hc.1.le
    have hN_part := mul_le_mul_of_nonneg_left hinv_le (sub_nonneg.mpr hN2)
    have hM_part := mul_le_mul_of_nonneg_left
      (show 1 / α ≤ 1 / c by rw [one_div, one_div]; exact inv_anti₀ hc_pos hc.2.le)
      (sub_nonneg.mpr hM2)
    have hsum_c : 2 + (N ^ 2 + M ^ 2 - 2) * (1 / α) ≤ N ^ 2 * c + M ^ 2 / c := by
      have h1 : N ^ 2 * c + M ^ 2 / c =
          (c + 1 / c) + (N ^ 2 - 1) * c + (M ^ 2 - 1) * (1 / c) := by ring
      have h2 : (N ^ 2 + M ^ 2 - 2) * (1 / α) =
          (N ^ 2 - 1) * (1 / α) + (M ^ 2 - 1) * (1 / α) := by ring
      linarith
    have hα_gap : (α + 1 / α) - 2 ≤ (1 / 25) * (N ^ 2 + M ^ 2 - 2) * (1 / α) := by
      have h1 : (α + 1 / α) - 2 = (α - 1) ^ 2 / α := by field_simp [hα_pos.ne']; ring
      have hsq : (α - 1) ^ 2 ≤ 1 / 25 := by nlinarith only [hα₁, hα₂]
      have hD' : (6 : ℝ) ≤ N ^ 2 + M ^ 2 - 2 := hD
      rw [h1, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hrhs_eq : -v * (N ^ 2 + M ^ 2 - 2) + -Real.pi * y * (α + 1 / α) =
        -(Real.pi * y * ((α + 1 / α) + 24 / 25 * (N ^ 2 + M ^ 2 - 2) * (1 / α))) := by
      dsimp only [v, u]; field_simp [hα_pos.ne']; ring
    rw [hrhs_eq]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (α + 1 / α) +
      24 / 25 * (N ^ 2 + M ^ 2 - 2) * (1 / α) ≤ N ^ 2 * c + M ^ 2 / c)
      (by positivity : 0 ≤ Real.pi * y)]
  have h8 : 8 ≤ N ^ 2 + M ^ 2 := by have hD' : (6 : ℝ) ≤ N ^ 2 + M ^ 2 - 2 := hD; linarith
  have hsub_hi : |(j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)| ≤
      2 * u * (N ^ 2 + M ^ 2) := by
    have hA_le : |(j : ℝ) * c ^ (j - 1)| ≤ 12 / 5 := by
      rw [abs_of_nonneg (by positivity)]; rcases hj with rfl | rfl <;> (simp; linarith)
    have hc1 : 1 / c ≤ 6 / 5 := by rw [div_le_div_iff₀ hc_pos (by positivity)]; linarith
    have hc2 : c ^ 2 ≤ 36 / 25 := by nlinarith only [hc_lo, hc_hi]
    have hB_eq : c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2) =
        α * u * (c ^ j * N ^ 2 - (c ^ j / c ^ 2) * M ^ 2) := by
      have hp : c ^ j = c ^ (j - 1) * c := by conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      rw [hp, show (c ^ (j - 1) * c) * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2) =
          c ^ (j - 1) * (c * Real.pi * y) * (N ^ 2 - M ^ 2 / c ^ 2) by ring,
        show c * Real.pi * y = c * α * u by dsimp only [u]; field_simp [hα_pos.ne']]
      field_simp [hc_pos.ne']
    have hdiff_le : |c ^ j * N ^ 2 - (c ^ j / c ^ 2) * M ^ 2| ≤ 36 / 25 * (N ^ 2 + M ^ 2) := by
      have hb : c ^ j ≤ 36 / 25 ∧ c ^ j / c ^ 2 ≤ 36 / 25 := by
        rcases hj with rfl | rfl
        · simp only [pow_one, show c / c ^ 2 = 1 / c by field_simp [hc_pos.ne']]
          exact ⟨by linarith, by linarith⟩
        · rw [show c ^ 2 / c ^ 2 = 1 by field_simp [hc_pos.ne']]; exact ⟨hc2, by norm_num⟩
      have hN_le := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg N)
      have hM_le := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg M)
      rw [abs_le]; constructor <;> linarith [show 0 ≤ c ^ j * N ^ 2 by positivity,
        show 0 ≤ (c ^ j / c ^ 2) * M ^ 2 by positivity]
    have htri : |(j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)| ≤
        |(j : ℝ) * c ^ (j - 1)| + α * u * |c ^ j * N ^ 2 - (c ^ j / c ^ 2) * M ^ 2| := by
      rw [hB_eq]; refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul (α * u), abs_of_pos (mul_pos hα_pos hu_pos)]
    have hb1 : (12 / 5 : ℝ) ≤ (3 / 20 : ℝ) * u * (N ^ 2 + M ^ 2) :=
      (by norm_num : (12 / 5 : ℝ) ≤ (3 / 20 : ℝ) * 2.26 * 8).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) h8 (by norm_num) (by positivity))
    have hb2 : α * u * |c ^ j * N ^ 2 - (c ^ j / c ^ 2) * M ^ 2| ≤
        (216 / 125 : ℝ) * u * (N ^ 2 + M ^ 2) :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hα₂ hu_pos.le) hdiff_le (abs_nonneg _)
        (by positivity)).trans (by ring_nf; rfl)
    linarith
  have hNM_sum : N ^ 2 + M ^ 2 ≤ 2 * N ^ 2 * M ^ 2 := by nlinarith only [hN2, hM2]
  have hN_pow : N ^ 4 ≤ N ^ 6 :=
    (by ring : N ^ 4 = N ^ 4 * 1).symm ▸
      (mul_le_mul_of_nonneg_left hN2 (by positivity)).trans_eq (by ring)
  have hαsq : 0 ≤ α ^ 2 - 1 := sub_nonneg.mpr (by nlinarith only [hα₁])
  have hN_poly : N ^ (2 * j) * (α ^ (j - 1) * (α ^ 2 - 1)) * (2 * u * (N ^ 2 + M ^ 2)) ≤
      4 * u * (α ^ (2 * j) - 1) * N ^ 6 * M ^ 2 := by
    rcases hj with rfl | rfl
    · norm_num
      calc N ^ 2 * (α ^ 2 - 1) * (2 * u * (N ^ 2 + M ^ 2))
          ≤ N ^ 2 * (α ^ 2 - 1) * (2 * u * (2 * N ^ 2 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNM_sum (by positivity))
              (mul_nonneg (sq_nonneg N) hαsq)
        _ = 4 * u * (α ^ 2 - 1) * M ^ 2 * N ^ 4 := by ring
        _ ≤ 4 * u * (α ^ 2 - 1) * M ^ 2 * N ^ 6 :=
            mul_le_mul_of_nonneg_left hN_pow (mul_nonneg (mul_nonneg (by positivity) hαsq)
              (sq_nonneg M))
        _ = 4 * u * (α ^ 2 - 1) * N ^ 6 * M ^ 2 := by ring
    · norm_num; have hhalf := mul_sq_sub_one_le_half hα₁.le
      have h4u_nn : 0 ≤ 4 * u * (α ^ 4 - 1) * N ^ 6 * M ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (sub_nonneg.mpr (one_le_pow₀ hα₁.le))) (by positivity)) (by positivity)
      calc N ^ 4 * (α * (α ^ 2 - 1)) * (2 * u * (N ^ 2 + M ^ 2))
          ≤ N ^ 4 * (1 / 2 * (α ^ 4 - 1)) * (2 * u * (2 * N ^ 2 * M ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hhalf (by positivity))
              (mul_le_mul_of_nonneg_left hNM_sum (by positivity)) (by positivity)
              (mul_nonneg (by positivity) (mul_nonneg (by norm_num)
                (sub_nonneg.mpr (one_le_pow₀ hα₁.le))))
        _ = 2 * u * (α ^ 4 - 1) * N ^ 6 * M ^ 2 := by ring
        _ ≤ 4 * u * (α ^ 4 - 1) * N ^ 6 * M ^ 2 := by linarith only [h4u_nn]
  have h1 : N ^ (2 * j) * (α ^ (j - 1) * (α ^ 2 - 1) *
      (|(j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)| *
        Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c)))) ≤
      N ^ (2 * j) * (α ^ (j - 1) * (α ^ 2 - 1)) * (2 * u * (N ^ 2 + M ^ 2)) *
        (Real.exp (-v * (N ^ 2 + M ^ 2 - 2)) * Real.exp (-Real.pi * y * (α + 1 / α))) := by
    calc N ^ (2 * j) * (α ^ (j - 1) * (α ^ 2 - 1) *
          (|(j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)| *
            Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c))))
        = N ^ (2 * j) * (α ^ (j - 1) * (α ^ 2 - 1)) *
            (|(j : ℝ) * c ^ (j - 1) - c ^ j * Real.pi * y * (N ^ 2 - M ^ 2 / c ^ 2)| *
              Real.exp (-Real.pi * y * (N ^ 2 * c + M ^ 2 / c))) := by ring
      _ ≤ N ^ (2 * j) * (α ^ (j - 1) * (α ^ 2 - 1)) *
            (2 * u * (N ^ 2 + M ^ 2) *
              (Real.exp (-v * (N ^ 2 + M ^ 2 - 2)) * Real.exp (-Real.pi * y * (α + 1 / α)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsub_hi hexp_c (Real.exp_pos _).le (by positivity))
            (mul_nonneg (by positivity) (mul_nonneg (by positivity) hαsq))
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right hN_poly (mul_nonneg
    (Real.exp_pos (-v * (N ^ 2 + M ^ 2 - 2))).le (Real.exp_pos (-Real.pi * y * (α + 1 / α))).le)
  have hexp_split : Real.exp (-v * (N ^ 2 + M ^ 2 - 2)) =
      Real.exp (-v * (N ^ 2 - 1)) * Real.exp (-v * (M ^ 2 - 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine (h1.trans h2).trans_eq ?_
  rw [hexp_split]; dsimp only [u, v, N, M]; ring

private lemma double_tsum_peel_error (j : ℕ) (hj : j = 1 ∨ j = 2) {α y : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5) (hy : Real.sqrt 3 / 2 ≤ y) :
    let G : ℕ → ℕ → ℝ := fun n m ↦
      (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ (2 * j) *
        (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
          α ^ (2 * j) * Real.exp (-Real.pi * y *
            (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α)))
    |(∑' n : ℕ, ∑' m : ℕ, G n m) - G 0 0| ≤
      64 * (Real.pi * y / α) * Real.exp (-3 * (Real.pi * y / α)) *
        ((α ^ (2 * j) - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) := by
  intro G
  have hα_pos : 0 < α := by linarith
  have hy_gt : 0.866 < y := by linarith [sqrt_three_gt]
  have hy_pos : 0 < y := by linarith
  let u : ℝ := Real.pi * y / α; let v : ℝ := 24 / 25 * u
  let D_j : ℝ := (α ^ (2 * j) - 1) * Real.exp (-Real.pi * y * (α + 1 / α))
  have hu : 2.26 ≤ u := by
    have hpi := Real.pi_gt_d4; dsimp only [u]; rw [le_div_iff₀ hα_pos]; nlinarith
  have hG_abs : ∀ n m : ℕ, |G n m| = ((n + 1 : ℕ) : ℝ) ^ (2 * j) *
      |Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
        α ^ (2 * j) * Real.exp (-Real.pi * y *
          (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α))| := fun n m ↦ by
    dsimp only [G]; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (2 * j))]
  have h21_12 := term_21_12_bounds j hj hα₁ hα₂ hy
  have hterm_21 : |G 1 0| ≤ 47 * u * Real.exp (-3 * u) * D_j := by
    rw [hG_abs]; simpa [u, D_j] using h21_12.1
  have hterm_12 : |G 0 1| ≤ 6 * u * Real.exp (-3 * u) * D_j := by
    rw [hG_abs]; simpa [u, D_j] using h21_12.2
  have hG_prod : Summable (Function.uncurry G) :=
    ((summable_double_nat_sign_pow_exp_swap (2 * j) hα_pos hy_pos).sub
      ((summable_double_nat_sign_pow_exp (2 * j) hα_pos hy_pos).mul_left (α ^ (2 * j)))).congr
      fun p ↦ by dsimp only [Function.uncurry, G]; ring
  have hrow_sum : ∀ n : ℕ, Summable (G n) := fun n ↦ hG_prod.prod_factor n
  have hout_sum : Summable (fun n : ℕ ↦ ∑' m : ℕ, G n m) := summable_outer_tsum_of_prod hG_prod
  have hpeel_row : ∀ n : ℕ, (∑' m : ℕ, G (n + 1) m) = G (n + 1) 0 + ∑' m : ℕ, G (n + 1) (m + 1) :=
    fun n ↦ (hrow_sum (n + 1)).tsum_eq_zero_add
  have hcol0_sum : Summable fun n : ℕ ↦ G (n + 1) 0 :=
    (hG_prod.prod_symm.prod_factor 0).comp_injective (add_left_injective 1)
  have hrest_sum : Summable fun n : ℕ ↦ ∑' m : ℕ, G (n + 1) (m + 1) :=
    ((hout_sum.comp_injective (add_left_injective 1)).sub hcol0_sum).congr fun n ↦ by
      dsimp [Function.comp_def]; linarith [hpeel_row n]
  have hsplit : (∑' n : ℕ, ∑' m : ℕ, G n m) - G 0 0 =
      G 1 0 + G 0 1 + (∑' m : ℕ, G 0 (m + 2)) + (∑' n : ℕ, G (n + 2) 0) +
        (∑' n : ℕ, ∑' m : ℕ, G (n + 1) (m + 1)) := by
    have hpeel_01 := ((hrow_sum 0).comp_injective (add_left_injective 1)).tsum_eq_zero_add
    simp only [Function.comp_def, Nat.zero_add] at hpeel_01
    have h0_eq : (∑' m : ℕ, G 0 m) = G 0 0 + G 0 1 + ∑' m : ℕ, G 0 (m + 2) := by
      rw [(hrow_sum 0).tsum_eq_zero_add, hpeel_01]; ring
    have h1 : (∑' n : ℕ, ∑' m : ℕ, G (n + 1) m) =
        (∑' n : ℕ, G (n + 1) 0) + ∑' n : ℕ, ∑' m : ℕ, G (n + 1) (m + 1) := by
      simp_rw [hpeel_row]; exact hcol0_sum.tsum_add hrest_sum
    have hc_eq : (∑' n : ℕ, G (n + 1) 0) = G 1 0 + ∑' n : ℕ, G (n + 2) 0 := by
      simpa [Nat.add_assoc] using hcol0_sum.tsum_eq_zero_add
    rw [hout_sum.tsum_eq_zero_add, h0_eq, h1, hc_eq]; ring
  rw [hsplit]
  have hv_pos : 0 < v := by dsimp only [v, u]; positivity
  let a2 : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 6 * Real.exp (-v * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))
  let c2 : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-v * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))
  let a3 : ℕ → ℝ := fun k ↦ ((k + 3 : ℕ) : ℝ) ^ 6 * Real.exp (-v * (((k + 3 : ℕ) : ℝ) ^ 2 - 1))
  let c3 : ℕ → ℝ := fun k ↦ ((k + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-v * (((k + 3 : ℕ) : ℝ) ^ 2 - 1))
  have ha2_sum : Summable a2 :=
    (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 6 (div_pos hv_pos Real.pi_pos)).congr
      fun k ↦ by dsimp only [a2]; congr 2; field_simp [Real.pi_ne_zero]
  have hc2_sum : Summable c2 :=
    (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 2 (div_pos hv_pos Real.pi_pos)).congr
      fun k ↦ by dsimp only [c2]; congr 2; field_simp [Real.pi_ne_zero]
  have ha3_sum : Summable a3 := (ha2_sum.comp_injective (add_left_injective 1)).congr fun k ↦ by
    simp only [Function.comp_def, a2, a3, show k + 1 + 2 = k + 3 by omega]
  have hc3_sum : Summable c3 := (hc2_sum.comp_injective (add_left_injective 1)).congr fun k ↦ by
    simp only [Function.comp_def, c2, c3, show k + 1 + 2 = k + 3 by omega]
  have hb_c3 : |∑' m : ℕ, G 0 (m + 2)| ≤ 4 * u * D_j * ∑' m : ℕ, c3 m := by
    have hs_g := (hrow_sum 0).comp_injective (add_left_injective 2)
    refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs_g.norm).trans ?_
    rw [← tsum_mul_left]; refine hs_g.norm.tsum_le_tsum (fun m ↦ ?_) (hc3_sum.mul_left _)
    dsimp only [Function.comp_def]; rw [Real.norm_eq_abs, hG_abs]
    have hm : 3 ≤ ((m + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
    simpa [u, v, D_j, c3, show m + 2 + 1 = m + 3 by omega] using term_gen_bound j hj hα₁ hα₂ hy 0
      (m + 2) (by simp only [Nat.zero_add, Nat.cast_one]; nlinarith)
  have hb_a3 : |∑' n : ℕ, G (n + 2) 0| ≤ 4 * u * D_j * ∑' n : ℕ, a3 n := by
    have hs_g := hcol0_sum.comp_injective (add_left_injective 1)
    refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs_g.norm).trans ?_
    rw [← tsum_mul_left]; refine hs_g.norm.tsum_le_tsum (fun n ↦ ?_) (ha3_sum.mul_left _)
    dsimp only [Function.comp_def]; rw [Real.norm_eq_abs]; change |G (n + 2) 0| ≤ _; rw [hG_abs]
    have hn : 3 ≤ ((n + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 n
    simpa [u, v, D_j, a3, show n + 2 + 1 = n + 3 by omega] using term_gen_bound j hj hα₁ hα₂ hy
      (n + 2) 0 (by simp only [Nat.zero_add, Nat.cast_one]; nlinarith)
  have hb_ac : |∑' n : ℕ, ∑' m : ℕ, G (n + 1) (m + 1)| ≤
      4 * u * D_j * ((∑' n : ℕ, a2 n) * (∑' m : ℕ, c2 m)) := by
    refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hrest_sum.norm).trans ?_
    have hrow_le : ∀ n : ℕ, ‖∑' m : ℕ, G (n + 1) (m + 1)‖ ≤
        (4 * u * D_j * a2 n) * ∑' m : ℕ, c2 m := fun n ↦ by
      have hs_m := (hrow_sum (n + 1)).comp_injective (add_left_injective 1)
      refine (norm_tsum_le_tsum_norm hs_m.norm).trans ?_
      rw [← tsum_mul_left]; refine hs_m.norm.tsum_le_tsum (fun m ↦ ?_) (hc2_sum.mul_left _)
      dsimp only [Function.comp_def]; rw [Real.norm_eq_abs, hG_abs]
      have hn : 2 ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have hm : 2 ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
      simpa only [u, v, D_j, a2, c2, show n + 1 + 1 = n + 2 by omega,
        show m + 1 + 1 = m + 2 by omega, mul_assoc] using
        term_gen_bound j hj hα₁ hα₂ hy (n + 1) (m + 1) (by nlinarith)
    refine (hrest_sum.norm.tsum_le_tsum hrow_le ((ha2_sum.mul_left _).mul_right _)).trans_eq ?_
    rw [tsum_mul_right, tsum_mul_left, mul_assoc]
  have hD_nn : 0 ≤ D_j := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hα₁.le)) (Real.exp_pos _).le
  have htail_mul := mul_le_mul_of_nonneg_left (sum_tail_geom_bounds hu)
    (by dsimp only [u]; positivity : 0 ≤ 4 * u * D_j)
  have htri5 : |G 1 0 + G 0 1 + (∑' m : ℕ, G 0 (m + 2)) + (∑' n : ℕ, G (n + 2) 0) +
        (∑' n : ℕ, ∑' m : ℕ, G (n + 1) (m + 1))| ≤
      |G 1 0| + |G 0 1| + |∑' m : ℕ, G 0 (m + 2)| + |∑' n : ℕ, G (n + 2) 0| +
        |∑' n : ℕ, ∑' m : ℕ, G (n + 1) (m + 1)| := by
    calc _ ≤ |G 1 0 + G 0 1 + (∑' m : ℕ, G 0 (m + 2)) + (∑' n : ℕ, G (n + 2) 0)| + _ :=
          abs_add_le _ _
      _ ≤ |G 1 0 + G 0 1 + (∑' m : ℕ, G 0 (m + 2))| + _ + _ := by gcongr; exact abs_add_le _ _
      _ ≤ |G 1 0 + G 0 1| + _ + _ + _ := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  have hpos_rhs : 0 ≤ u * Real.exp (-3 * u) * D_j := by dsimp only [u]; positivity
  linarith

private lemma tsum_double_eq_zero_at_one (k : ℕ) (y : ℝ) :
    (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
      (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * 1 + ((n + 1 : ℕ) : ℝ) ^ 2 / 1)) -
        (1 : ℝ) ^ k * Real.exp (-Real.pi * y *
          (((n + 1 : ℕ) : ℝ) ^ 2 * 1 + ((m + 1 : ℕ) : ℝ) ^ 2 / 1)))) = 0 := by
  refine (tsum_congr fun n ↦ (tsum_congr fun m ↦ ?_).trans tsum_zero).trans tsum_zero
  simp only [mul_one, div_one, one_pow, one_mul]
  rw [add_comm (((m + 1 : ℕ) : ℝ) ^ 2), sub_self, mul_zero]

/-- Simultaneous off-diagonal double-sum bounds for $\alpha \in (1, \frac{6}{5}]$ and
$y \ge \frac{\sqrt{3}}{2}$ with a common parameter $\alpha_0 \in (\alpha^{-1}, \alpha)$. -/
theorem lemma48 {α y : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 6 / 5) (hy : Real.sqrt 3 / 2 ≤ y) :
    ∃ α₀ ∈ Ioo α⁻¹ α,
      (1 - regionRbB α₀ y) * (α ^ 4 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) ≤
          (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
            (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
              α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                ((m + 1 : ℕ) : ℝ) ^ 2 / α)))) ∧
        -(1 + regionRbB α₀ y) * (α ^ 2 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) ≤
          (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
            (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
              Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) := by
  have hα_pos : 0 < α := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hinv_ge : 5 / 6 ≤ α⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hα_pos]; linarith
  have hinv_lt : α⁻¹ < α := by rw [inv_eq_one_div, div_lt_iff₀ hα_pos]; nlinarith
  let u : ℝ := Real.pi * y / α
  have hu_pos : 0 < u := by positivity
  have hden := regionRbB_denom_bounds hinv_ge hy
  have hB_inv_gt : 64 * u * Real.exp (-3 * u) < regionRbB α⁻¹ y := by
    have heq : regionRbB α⁻¹ y =
        (64 * u * Real.exp (-3 * u)) / (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * y * α⁻¹)) := by
      rw [regionRbB_apply]; dsimp only [u]; field_simp [hα_pos.ne']; ring
    rw [heq, lt_div_iff₀ (by linarith [hden.1])]
    have hpos : 0 < u * Real.exp (-3 * u) := by positivity
    nlinarith [hden.2]
  have hcont : ContinuousAt (fun t : ℝ ↦ regionRbB t y) α⁻¹ := by
    rw [funext fun t ↦ regionRbB_apply t y]
    refine ContinuousAt.div ?_ ?_ (by linarith [hden.1]) <;> fun_prop
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hB_inv_gt))
  let ε : ℝ := min (δ / 2) ((α - α⁻¹) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  let α₀ : ℝ := α⁻¹ + ε
  have hα₀_mem : α₀ ∈ Ioo α⁻¹ α :=
    ⟨by dsimp [α₀]; linarith, by dsimp [α₀]; linarith [min_le_right (δ / 2) ((α - α⁻¹) / 2)]⟩
  have hB_gt : 64 * u * Real.exp (-3 * u) < regionRbB α₀ y := by
    refine hball (y := α₀) ?_
    rw [Real.dist_eq, show α₀ - α⁻¹ = ε by dsimp [α₀]; ring, abs_of_pos hε_pos]
    linarith [min_le_left (δ / 2) ((α - α⁻¹) / 2)]
  refine ⟨α₀, hα₀_mem, ?_, ?_⟩
  · have herr := double_tsum_peel_error 2 (Or.inr rfl) hα₁ hα₂ hy
    simp only [show 2 * 2 = 4 by rfl] at herr
    have h00 : (-1 : ℝ) ^ ((0 + 1) * (0 + 1)) * ((0 + 1 : ℕ) : ℝ) ^ 4 *
        (Real.exp (-Real.pi * y * (((0 + 1 : ℕ) : ℝ) ^ 2 * α + ((0 + 1 : ℕ) : ℝ) ^ 2 / α)) -
          α ^ 4 * Real.exp (-Real.pi * y *
            (((0 + 1 : ℕ) : ℝ) ^ 2 * α + ((0 + 1 : ℕ) : ℝ) ^ 2 / α))) =
        (α ^ 4 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) := by simp; ring
    rw [h00] at herr
    have hlow := (abs_le.mp herr).1
    have h4 : 1 < α ^ 4 := one_lt_pow₀ hα₁ (by norm_num)
    have hD_pos : 0 < (α ^ 4 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) :=
      mul_pos (by linarith) (Real.exp_pos _)
    nlinarith
  · have herr := double_tsum_peel_error 1 (Or.inl rfl) hα₁ hα₂ hy
    simp only [show 2 * 1 = 2 by rfl] at herr
    have h00 : (-1 : ℝ) ^ ((0 + 1) * (0 + 1)) * ((0 + 1 : ℕ) : ℝ) ^ 2 *
        (Real.exp (-Real.pi * y * (((0 + 1 : ℕ) : ℝ) ^ 2 * α + ((0 + 1 : ℕ) : ℝ) ^ 2 / α)) -
          α ^ 2 * Real.exp (-Real.pi * y *
            (((0 + 1 : ℕ) : ℝ) ^ 2 * α + ((0 + 1 : ℕ) : ℝ) ^ 2 / α))) =
        (α ^ 2 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) := by simp; ring
    rw [h00] at herr
    have hneg_tsum :
        (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
          (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
              ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
            Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
              ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) =
        -(∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
              ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
            α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
              ((m + 1 : ℕ) : ℝ) ^ 2 / α)))) := by
      rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_
      rw [← tsum_neg]; exact tsum_congr fun m ↦ by ring
    rw [hneg_tsum]
    have hhi := (abs_le.mp herr).2
    have hD_pos : 0 < (α ^ 2 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) :=
      mul_pos (by nlinarith) (Real.exp_pos _)
    nlinarith

/-- Fourth-moment off-diagonal double-sum lower bound for $\alpha \in [1, \frac{6}{5}]$ and
$y \ge \frac{\sqrt{3}}{2}$. -/
theorem lemma48_part1 {α y : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 6 / 5) (hy : Real.sqrt 3 / 2 ≤ y) :
    ∃ α₀ ∈ Icc α⁻¹ α, (1 < α → α₀ ∈ Ioo α⁻¹ α) ∧
      (1 - regionRbB α₀ y) * (α ^ 4 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) ≤
        ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
          (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
              ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
            α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
              ((m + 1 : ℕ) : ℝ) ^ 2 / α))) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hlt
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, fun h ↦ absurd h (lt_irrefl 1), ?_⟩
    rw [tsum_double_eq_zero_at_one 4 y]; norm_num
  · obtain ⟨α₀, hmem, h1, _⟩ := lemma48 hlt hα₂ hy
    exact ⟨α₀, Ioo_subset_Icc_self hmem, fun _ ↦ hmem, h1⟩

/-- Second-moment off-diagonal double-sum lower bound for $\alpha \in [1, \frac{6}{5}]$ and
$y \ge \frac{\sqrt{3}}{2}$. -/
theorem lemma48_part2 {α y : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 6 / 5) (hy : Real.sqrt 3 / 2 ≤ y) :
    ∃ α₀ ∈ Icc α⁻¹ α, (1 < α → α₀ ∈ Ioo α⁻¹ α) ∧
      -(1 + regionRbB α₀ y) * (α ^ 2 - 1) * Real.exp (-Real.pi * y * (α + 1 / α)) ≤
        ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
          (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
              ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
            Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
              ((n + 1 : ℕ) : ℝ) ^ 2 / α))) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hlt
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, fun h ↦ absurd h (lt_irrefl 1), ?_⟩
    have h0 : (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
        ((1 : ℝ) ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * 1 +
            ((m + 1 : ℕ) : ℝ) ^ 2 / 1)) -
          Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * 1 +
            ((n + 1 : ℕ) : ℝ) ^ 2 / 1)))) =
        -(∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * 1 + ((n + 1 : ℕ) : ℝ) ^ 2 / 1)) -
            (1 : ℝ) ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * 1 +
              ((m + 1 : ℕ) : ℝ) ^ 2 / 1)))) := by
      rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_
      rw [← tsum_neg]; exact tsum_congr fun m ↦ by ring
    rw [h0, tsum_double_eq_zero_at_one 2 y, neg_zero]; norm_num
  · obtain ⟨α₀, hmem, _, h2⟩ := lemma48 hlt hα₂ hy
    exact ⟨α₀, Ioo_subset_Icc_self hmem, fun _ ↦ hmem, h2⟩

/-! ### 3. Repaired Lower-Bound Function $\mathcal{L}_b$ and Positivity on $\mathcal{R}_b$ -/

/-- Repaired lower-bound function $\mathcal{L}_b(B, \alpha, y)$ on $\mathcal{R}_b$ obtained from
`lemma45_repaired`, `lemma47`, and `lemma48`. -/
def lowerBoundLb (B α y : ℝ) : ℝ :=
  (Real.pi * y / α - 3 / 2) -
    (Real.pi * y * α - 3 / 2) * α ^ 2 * Real.exp (-Real.pi * y * (α - 1 / α)) +
    (2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) - 3 * (1 + B)) *
      (α ^ 2 - 1) * Real.exp (-Real.pi * y * α)

/-- Unapplied definitional unfolding of `lowerBoundLb`. -/
lemma lowerBoundLb_def (B α : ℝ) :
    lowerBoundLb B α = fun y ↦
      (Real.pi * y / α - 3 / 2) -
        (Real.pi * y * α - 3 / 2) * α ^ 2 * Real.exp (-Real.pi * y * (α - 1 / α)) +
        (2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) - 3 * (1 + B)) *
          (α ^ 2 - 1) * Real.exp (-Real.pi * y * α) := by
  rfl

@[simp]
theorem lowerBoundLb_apply (B α y : ℝ) :
    lowerBoundLb B α y =
      (Real.pi * y / α - 3 / 2) -
        (Real.pi * y * α - 3 / 2) * α ^ 2 * Real.exp (-Real.pi * y * (α - 1 / α)) +
        (2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) - 3 * (1 + B)) *
          (α ^ 2 - 1) * Real.exp (-Real.pi * y * α) := by
  rfl

/-- Repaired lower bound on $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$
throughout $\mathcal{R}_b$ with restored positive prefactor $2 \alpha^{-5/2} \sqrt{y}
e^{-\pi y / \alpha}$ and corrected $\mathcal{L}_b$. -/
theorem lemma43_repaired {α y : ℝ} (h : (α, y) ∈ regionRb) :
    ∃ α₀ ∈ Icc α⁻¹ α, (1 < α → α₀ ∈ Ioo α⁻¹ α) ∧ regionRbB α₀ y ≤ 0.07 ∧
      2 * α ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / α) *
          lowerBoundLb (regionRbB α₀ y) α y ≤
        deriv (fun t : ℝ ↦
          W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
          y := by
  obtain ⟨hα₁, hα₂, hy₁⟩ : 1 ≤ α ∧ α ≤ 6 / 5 ∧ 1 ≤ y := (mem_regionRb_iff (α, y)).mp h
  have hα_pos : 0 < α := by linarith
  have hy_pos : 0 < y := by linarith
  have hy_sqrt : Real.sqrt 3 / 2 ≤ y := by
    have hlt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rcases eq_or_lt_of_le hα₁ with rfl | hlt
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, fun h1 ↦ absurd h1 (lt_irrefl 1),
      regionRbB_le h ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [lowerBoundLb_apply, lemma41_zero_alpha_one hy_pos]
    simp
  · obtain ⟨α₀, hmem, h4, h2⟩ := lemma48 hlt hα₂ hy_sqrt
    refine ⟨α₀, Ioo_subset_Icc_self hmem, fun _ ↦ hmem,
      regionRbB_le h (Ioo_subset_Icc_self hmem), ?_⟩
    rw [lemma45_repaired hα_pos hy_pos]
    have hsum_single : ∀ (m : ℕ) (c : ℝ),
        Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m *
          (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
            c * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) := fun m c ↦ by
      have h1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) :=
        (summable_nat_pow_mul_exp_neg_pi (k := m) (div_pos hy_pos hα_pos)).congr
          fun n ↦ by congr 2; ring
      have h2' : Summable fun n : ℕ ↦ c * (((n + 1 : ℕ) : ℝ) ^ m *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) :=
        ((summable_nat_pow_mul_exp_neg_pi (k := m) (mul_pos hy_pos hα_pos)).congr
          fun n ↦ by congr 2; ring).mul_left c
      exact (h1.sub h2').congr fun n ↦ by ring
    have hpeel2 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
        (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
          α ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α))) =
        (Real.exp (-Real.pi * y / α) - α ^ 2 * Real.exp (-Real.pi * y * α)) +
          ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 *
            (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
              α ^ 2 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α)) := by
      rw [(hsum_single 2 (α ^ 2)).tsum_eq_zero_add]
      simp only [Nat.zero_add, Nat.cast_one, one_pow, one_mul, mul_one,
        show ∀ b : ℕ, b + (1 + 1) = b + 2 by omega]
    have hpeel4 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
        (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
          α ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α))) =
        (Real.exp (-Real.pi * y / α) - α ^ 4 * Real.exp (-Real.pi * y * α)) +
          ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 *
            (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
              α ^ 4 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α)) := by
      rw [(hsum_single 4 (α ^ 4)).tsum_eq_zero_add]
      simp only [Nat.zero_add, Nat.cast_one, one_pow, one_mul, mul_one,
        show ∀ b : ℕ, b + (1 + 1) = b + 2 by omega]
    rw [hpeel2, hpeel4]
    have h47 := lemma47 hα₁ (by linarith : α ≤ 7) hy_sqrt
    have hdbl :
        (6 * Real.pi * Real.sqrt y) *
            (-(1 + regionRbB α₀ y) * (α ^ 2 - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) +
          (4 * Real.pi ^ 2 * y ^ (3 / 2 : ℝ) / α) *
            ((1 - regionRbB α₀ y) * (α ^ 4 - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) ≤
        (6 * Real.pi * Real.sqrt y) *
            (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
              (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
                Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) +
          (4 * Real.pi ^ 2 * y ^ (3 / 2 : ℝ) / α) *
            (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
              (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
                α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((m + 1 : ℕ) : ℝ) ^ 2 / α)))) :=
      add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
        (mul_le_mul_of_nonneg_left h4 (by positivity))
    have hpre_nn : 0 ≤ (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) := by positivity
    have hy_rpow : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hexp_sum : Real.exp (-Real.pi * y * (α + 1 / α)) =
        Real.exp (-Real.pi * y / α) * Real.exp (-Real.pi * y * α) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_diff : Real.exp (-Real.pi * y * α) =
        Real.exp (-Real.pi * y / α) * Real.exp (-Real.pi * y * (α - 1 / α)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinner :
        2 * Real.pi * Real.sqrt y * Real.exp (-Real.pi * y / α) *
            lowerBoundLb (regionRbB α₀ y) α y ≤
          (3 / 2) * Real.sqrt y *
              (-2 * Real.pi *
                  ((Real.exp (-Real.pi * y / α) - α ^ 2 * Real.exp (-Real.pi * y * α)) +
                    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 *
                      (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
                        α ^ 2 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α))) +
                4 * Real.pi *
                  ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
                    (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                        ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
                      Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                        ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) +
            y ^ (3 / 2 : ℝ) *
              ((2 * Real.pi ^ 2 / α) *
                  ((Real.exp (-Real.pi * y / α) - α ^ 4 * Real.exp (-Real.pi * y * α)) +
                    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 *
                      (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
                        α ^ 4 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α))) +
                (4 * Real.pi ^ 2 / α) *
                  ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
                    (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                        ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
                      α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                        ((m + 1 : ℕ) : ℝ) ^ 2 / α)))) := by
      have hid :
          2 * Real.pi * Real.sqrt y * Real.exp (-Real.pi * y / α) *
              lowerBoundLb (regionRbB α₀ y) α y =
            (3 / 2) * Real.sqrt y *
                (-2 * Real.pi *
                  (Real.exp (-Real.pi * y / α) - α ^ 2 * Real.exp (-Real.pi * y * α))) +
              y ^ (3 / 2 : ℝ) *
                ((2 * Real.pi ^ 2 / α) *
                  (Real.exp (-Real.pi * y / α) - α ^ 4 * Real.exp (-Real.pi * y * α))) +
              ((6 * Real.pi * Real.sqrt y) *
                  (-(1 + regionRbB α₀ y) * (α ^ 2 - 1) * Real.exp (-Real.pi * y * (α + 1 / α))) +
                (4 * Real.pi ^ 2 * y ^ (3 / 2 : ℝ) / α) *
                  ((1 - regionRbB α₀ y) * (α ^ 4 - 1) *
                    Real.exp (-Real.pi * y * (α + 1 / α)))) := by
        rw [lowerBoundLb_apply, hy_rpow, hexp_sum, hexp_diff]
        field_simp [hα_pos.ne']
        ring
      generalize hT2 : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 *
        (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
          α ^ 2 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α))) = T2
      generalize hT4 : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 *
        (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
          α ^ 4 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α))) = T4
      generalize hD2 : (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) *
        ((n + 1 : ℕ) : ℝ) ^ 2 * (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
          ((m + 1 : ℕ) : ℝ) ^ 2 / α)) - Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
          ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) = D2
      generalize hD4 : (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) *
        ((n + 1 : ℕ) : ℝ) ^ 4 * (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
          ((n + 1 : ℕ) : ℝ) ^ 2 / α)) - α ^ 4 * Real.exp (-Real.pi * y *
          (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α)))) = D4
      rw [hT2] at h47; rw [hT4] at h47; rw [hD2] at hdbl; rw [hD4] at hdbl
      have hrhs_eq :
          (3 / 2) * Real.sqrt y * (-2 * Real.pi *
              ((Real.exp (-Real.pi * y / α) - α ^ 2 * Real.exp (-Real.pi * y * α)) + T2) +
              4 * Real.pi * D2) +
            y ^ (3 / 2 : ℝ) * ((2 * Real.pi ^ 2 / α) *
              ((Real.exp (-Real.pi * y / α) - α ^ 4 * Real.exp (-Real.pi * y * α)) + T4) +
              (4 * Real.pi ^ 2 / α) * D4) =
          ((3 / 2) * Real.sqrt y *
              (-2 * Real.pi *
                (Real.exp (-Real.pi * y / α) - α ^ 2 * Real.exp (-Real.pi * y * α))) +
            y ^ (3 / 2 : ℝ) *
              ((2 * Real.pi ^ 2 / α) *
                (Real.exp (-Real.pi * y / α) - α ^ 4 * Real.exp (-Real.pi * y * α)))) +
            (2 * y ^ (3 / 2 : ℝ) * (Real.pi ^ 2 / α) * T4 - 3 * Real.pi * Real.sqrt y * T2) +
            (6 * Real.pi * Real.sqrt y * D2 + 4 * Real.pi ^ 2 * y ^ (3 / 2 : ℝ) / α * D4) := by
        ring
      rw [hrhs_eq]
      linarith
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hinner hpre_nn)
    field_simp [Real.pi_ne_zero]

private lemma t1_mono_y {α y₁ y₂ : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 6 / 5)
    (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    (Real.pi * y₁ / α - 3 / 2) -
        (Real.pi * y₁ * α - 3 / 2) * α ^ 2 * Real.exp (-Real.pi * y₁ * (α - 1 / α)) ≤
      (Real.pi * y₂ / α - 3 / 2) -
        (Real.pi * y₂ * α - 3 / 2) * α ^ 2 * Real.exp (-Real.pi * y₂ * (α - 1 / α)) := by
  have hα_pos : 0 < α := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hinv_ge : 5 / 6 ≤ α⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hα_pos]; linarith
  have hinv_le : α⁻¹ ≤ α := by rw [inv_eq_one_div, div_le_iff₀ hα_pos]; nlinarith
  let f : ℝ → ℝ := fun y ↦
    (Real.pi * y / α - 3 / 2) -
      (Real.pi * y * α - 3 / 2) * α ^ 2 * Real.exp (-Real.pi * y * (α - 1 / α))
  have hf_deriv : ∀ y : ℝ, HasDerivAt f
      (Real.pi * (1 / α - α ^ 3 * Real.exp (-Real.pi * y * (α - 1 / α))) +
        Real.pi * α * (α ^ 2 - 1) * (Real.pi * y * α - 3 / 2) *
          Real.exp (-Real.pi * y * (α - 1 / α))) y := fun y ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s / α - 3 / 2) (Real.pi / α) y :=
      (((hasDerivAt_id y).const_mul Real.pi).div_const α).sub_const _ |>.congr_deriv
        (by ring)
    have h2a : HasDerivAt (fun s : ℝ ↦ (Real.pi * s * α - 3 / 2) * α ^ 2)
        (Real.pi * α ^ 3) y :=
      ((((((hasDerivAt_id y).const_mul Real.pi).mul_const α).sub_const _).mul_const
        (α ^ 2))).congr_deriv (by ring)
    have h2b : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.pi * s * (α - 1 / α)))
        (Real.exp (-Real.pi * y * (α - 1 / α)) * (-Real.pi * (α - 1 / α))) y :=
      ((((hasDerivAt_id y).const_mul (-Real.pi)).mul_const (α - 1 / α)).congr_deriv
        (by ring)).exp
    refine (h1.sub (h2a.mul h2b)).congr_deriv ?_
    field_simp [hα_pos.ne']; ring
  have hf_mono : MonotoneOn f (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y _ ↦ (hf_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf_deriv y).differentiableAt.differentiableWithinAt) fun y hy_mem ↦ ?_
    rw [interior_Ici, mem_Ioi] at hy_mem
    rw [(hf_deriv y).deriv]
    let g : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-Real.pi * y * t)
    have hg_deriv : ∀ t : ℝ,
        HasDerivAt g (t * (2 - Real.pi * y * t) * Real.exp (-Real.pi * y * t)) t := fun t ↦ by
      have hg1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hg2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.pi * y * s))
          (Real.exp (-Real.pi * y * t) * (-Real.pi * y)) t :=
        (((hasDerivAt_id t).const_mul (-Real.pi * y)).congr_deriv (by ring)).exp
      exact (hg1.mul hg2).congr_deriv (by ring)
    have hg_anti : AntitoneOn g (Ici (5 / 6 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht_mem ↦ ?_
      rw [interior_Ici, mem_Ioi] at ht_mem
      rw [(hg_deriv t).deriv]
      have ht_pos : 0 < t := by linarith
      have hpiy : 3.1415 ≤ Real.pi * y := by nlinarith only [hpi_lo, hy_mem]
      have hneg : 2 - Real.pi * y * t ≤ 0 := by nlinarith only [ht_mem, hpiy]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hneg)
        (Real.exp_pos _).le
    have hg_le : g α ≤ g α⁻¹ := hg_anti (mem_Ici.mpr hinv_ge)
      (mem_Ici.mpr (hinv_ge.trans hinv_le)) hinv_le
    have hterm1 : 0 ≤ 1 / α - α ^ 3 * Real.exp (-Real.pi * y * (α - 1 / α)) := by
      have hexp : Real.exp (-Real.pi * y * (α - 1 / α)) =
          Real.exp (-Real.pi * y * α) * Real.exp (Real.pi * y / α) := by
        rw [← Real.exp_add]; congr 1; ring
      have hg_unfold : α ^ 2 * Real.exp (-Real.pi * y * α) ≤
          (1 / α ^ 2) * Real.exp (-Real.pi * y / α) := by
        rw [show -Real.pi * y / α = -Real.pi * y * α⁻¹ by rw [div_eq_mul_inv]]
        simpa [g, inv_pow, one_div] using hg_le
      have hmul := mul_le_mul_of_nonneg_left hg_unfold
        (mul_pos hα_pos (Real.exp_pos (Real.pi * y / α))).le
      have hcancel : α * Real.exp (Real.pi * y / α) *
          ((1 / α ^ 2) * Real.exp (-Real.pi * y / α)) = 1 / α := by
        rw [mul_assoc, mul_left_comm (Real.exp (Real.pi * y / α)), ← Real.exp_add,
          show Real.pi * y / α + -Real.pi * y / α = 0 by ring, Real.exp_zero, mul_one]
        field_simp [hα_pos.ne']
      have hcancel2 : α * Real.exp (Real.pi * y / α) * (α ^ 2 * Real.exp (-Real.pi * y * α)) =
          α ^ 3 * Real.exp (-Real.pi * y * (α - 1 / α)) := by
        rw [hexp]; ring
      linarith
    have hterm2 : 0 ≤ Real.pi * α * (α ^ 2 - 1) * (Real.pi * y * α - 3 / 2) *
        Real.exp (-Real.pi * y * (α - 1 / α)) := by
      have hαsq : 0 ≤ α ^ 2 - 1 := by nlinarith only [hα₁]
      have h1 : 3.1415 ≤ Real.pi * y := by nlinarith only [hy_mem, hpi_lo]
      have hpiy : 0 ≤ Real.pi * y * α - 3 / 2 := by nlinarith only [h1, hα₁]
      positivity
    exact add_nonneg (mul_nonneg Real.pi_pos.le hterm1) hterm2
  exact hf_mono (mem_Ici.mpr hy₁) (mem_Ici.mpr (hy₁.trans hy)) hy

private def lbQ4 (w C x : ℝ) : ℝ :=
  (-C + w ^ 2 - 7 * w / 2 + 3 / 2) +
  (-5 * C + w ^ 3 + 3 * w ^ 2 / 2 + w * (-2 * C - 16) + 15 / 2) * x +
  (-10 * C + 2 * w ^ 4 / 3 + 3 * w ^ 3 / 2 + w ^ 2 * (-2 * C - 9 / 4) +
    w * (-9 * C - 30) + 15) * x ^ 2 +
  (-10 * C + w ^ 5 / 3 + 5 * w ^ 4 / 6 + w ^ 3 * (-4 * C / 3 - 1) +
    w ^ 2 * (-8 * C - 23 / 4) + w * (-16 * C - 30) + 15) * x ^ 3 +
  (-5 * C + w ^ 5 / 2 + w ^ 4 * (-2 * C / 3 - 5 / 12) + w ^ 3 * (-14 * C / 3 - 11 / 4) +
    w ^ 2 * (-25 * C / 2 - 15 / 4) + w * (-14 * C - 35 / 2) + 15 / 2) * x ^ 4 +
  (-C + w ^ 5 / 4 + w ^ 4 * (-2 * C - 23 / 24) + w ^ 3 * (-19 * C / 3 - 3 / 2) +
    w ^ 2 * (-19 * C / 2 - 3 / 4) + w * (-6 * C - 6) + 3 / 2) * x ^ 5 +
  (-7 * C * w ^ 2 / 2 + w ^ 5 / 24 + w ^ 4 * (-7 * C / 3 - 7 / 16) +
    w ^ 3 * (-25 * C / 6 - 1 / 4) + w * (-C - 1)) * x ^ 6 +
  (-4 * C * w ^ 3 / 3 - C * w ^ 2 / 2 + w ^ 4 * (-4 * C / 3 - 1 / 16)) * x ^ 7 +
  (-3 * C * w ^ 4 / 8 - C * w ^ 3 / 6) * x ^ 8 +
  (-C * w ^ 4 / 24) * x ^ 9

private lemma t1_lower_of_lbQ4 {α y C : ℝ} (hα₁ : 1 ≤ α) (hy : 0 < y)
    (hw : 3 / 2 * α ≤ Real.pi * y) (hQ : 0 ≤ lbQ4 (Real.pi * y) C (α - 1)) :
    C * (α ^ 2 - 1) ≤ (Real.pi * y / α - 3 / 2) -
      (Real.pi * y * α - 3 / 2) * α ^ 2 * Real.exp (-Real.pi * y * (α - 1 / α)) := by
  have hα_pos : 0 < α := by linarith
  let w : ℝ := Real.pi * y
  let d : ℝ := α ^ 2 - 1
  let u : ℝ := w * (α - 1 / α)
  have hd_nn : 0 ≤ d := by dsimp only [d]; nlinarith only [hα₁]
  have hu_nn : 0 ≤ u := by
    have hu_eq : u = w * d / α := by dsimp only [u, d]; field_simp [hα_pos.ne']
    rw [hu_eq]
    exact div_nonneg (mul_nonneg (by positivity) hd_nn) hα_pos.le
  let P4 : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  have hP4_le : P4 ≤ Real.exp u := by
    have hs := Real.sum_le_exp_of_nonneg hu_nn 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    dsimp only [P4]; linarith
  have hP4_pos : 0 < P4 := by
    have : 0 ≤ u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by positivity
    dsimp only [P4]; linarith
  have hexp_inv : Real.exp (-u) ≤ 1 / P4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hP4_pos hP4_le
  have hcoeff_nn : 0 ≤ (w * α - 3 / 2) * α ^ 2 := by
    have : 3 / 2 ≤ w * α := by nlinarith
    exact mul_nonneg (sub_nonneg.mpr this) (sq_nonneg α)
  have hbound1 := mul_le_mul_of_nonneg_left hexp_inv hcoeff_nn
  have hu_eq : u = w * d / α := by dsimp only [u, d]; field_simp [hα_pos.ne']
  have hP4_mul : α ^ 4 * P4 = α ^ 4 + w * d * α ^ 3 + (w * d) ^ 2 * α ^ 2 / 2 +
      (w * d) ^ 3 * α / 6 + (w * d) ^ 4 / 24 := by
    dsimp only [P4]; rw [hu_eq]; field_simp [hα_pos.ne']
  have hnum_eq : ((w / α - 3 / 2) - (w * α - 3 / 2) * α ^ 2 * (1 / P4) - C * d) *
      (α ^ 5 * P4) = d * lbQ4 w C (α - 1) := by
    have h1 : ((w / α - 3 / 2) - (w * α - 3 / 2) * α ^ 2 * (1 / P4) - C * d) *
        (α ^ 5 * P4) = (w - 3 / 2 * α) * (α ^ 4 * P4) -
          (w * α - 3 / 2) * α ^ 7 - C * α * d * (α ^ 4 * P4) := by
      field_simp [hα_pos.ne', hP4_pos.ne']
    rw [h1, hP4_mul]
    dsimp only [d, lbQ4]
    ring
  have hpos_den : 0 < α ^ 5 * P4 := by positivity
  have hdiff_nn : 0 ≤ (w / α - 3 / 2) - (w * α - 3 / 2) * α ^ 2 * (1 / P4) - C * d :=
    nonneg_of_mul_nonneg_left (hnum_eq.symm ▸ mul_nonneg hd_nn hQ) hpos_den
  dsimp only [w, d, u] at hdiff_nn hbound1 ⊢
  rw [show -(Real.pi * y * (α - 1 / α)) = -Real.pi * y * (α - 1 / α) by ring] at hbound1
  linarith

private lemma lbQ4_nonneg_poly {w C x c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℝ}
    (hx_nn : 0 ≤ x) (hx_le : x ≤ 1 / 5)
    (hc0 : c0 ≤ -C + w ^ 2 - 7 * w / 2 + 3 / 2)
    (hc1 : c1 ≤ -5 * C + w ^ 3 + 3 * w ^ 2 / 2 + w * (-2 * C - 16) + 15 / 2)
    (hc2 : c2 ≤ -10 * C + 2 * w ^ 4 / 3 + 3 * w ^ 3 / 2 + w ^ 2 * (-2 * C - 9 / 4) +
      w * (-9 * C - 30) + 15)
    (hc3 : -c3 ≤ -10 * C + w ^ 5 / 3 + 5 * w ^ 4 / 6 + w ^ 3 * (-4 * C / 3 - 1) +
      w ^ 2 * (-8 * C - 23 / 4) + w * (-16 * C - 30) + 15)
    (hc4 : -c4 ≤ -5 * C + w ^ 5 / 2 + w ^ 4 * (-2 * C / 3 - 5 / 12) +
      w ^ 3 * (-14 * C / 3 - 11 / 4) + w ^ 2 * (-25 * C / 2 - 15 / 4) +
      w * (-14 * C - 35 / 2) + 15 / 2)
    (hc5 : -c5 ≤ -C + w ^ 5 / 4 + w ^ 4 * (-2 * C - 23 / 24) + w ^ 3 * (-19 * C / 3 - 3 / 2) +
      w ^ 2 * (-19 * C / 2 - 3 / 4) + w * (-6 * C - 6) + 3 / 2)
    (hc6 : -c6 ≤ -7 * C * w ^ 2 / 2 + w ^ 5 / 24 + w ^ 4 * (-7 * C / 3 - 7 / 16) +
      w ^ 3 * (-25 * C / 6 - 1 / 4) + w * (-C - 1))
    (hc7 : -c7 ≤ -4 * C * w ^ 3 / 3 - C * w ^ 2 / 2 + w ^ 4 * (-4 * C / 3 - 1 / 16))
    (hc8 : -c8 ≤ -3 * C * w ^ 4 / 8 - C * w ^ 3 / 6)
    (hc9 : -c9 ≤ -C * w ^ 4 / 24)
    (hc2_nn : 0 ≤ c2) (hc3_nn : 0 ≤ c3) (hc4_nn : 0 ≤ c4) (hc5_nn : 0 ≤ c5)
    (hc6_nn : 0 ≤ c6) (hc7_nn : 0 ≤ c7) (hc8_nn : 0 ≤ c8) (hc9_nn : 0 ≤ c9)
    (hnet : 0 ≤ c0 + (c1 - c3 * (1 / 5) ^ 2 - c4 * (1 / 5) ^ 3 - c5 * (1 / 5) ^ 4 -
      c6 * (1 / 5) ^ 5 - c7 * (1 / 5) ^ 6 - c8 * (1 / 5) ^ 7 - c9 * (1 / 5) ^ 8) * x) :
    0 ≤ lbQ4 w C x := by
  have hxpow : ∀ k : ℕ, 1 ≤ k → x ^ k ≤ (1 / 5 : ℝ) ^ (k - 1) * x := fun k hk ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_nn hx_le _) hx_nn
  have h1 := mul_le_mul_of_nonneg_right hc1 hx_nn
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg x)
  have h2' : 0 ≤ c2 * x ^ 2 := mul_nonneg hc2_nn (sq_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hx_nn 3)
  have h4 := mul_le_mul_of_nonneg_right hc4 (pow_nonneg hx_nn 4)
  have h5 := mul_le_mul_of_nonneg_right hc5 (pow_nonneg hx_nn 5)
  have h6 := mul_le_mul_of_nonneg_right hc6 (pow_nonneg hx_nn 6)
  have h7 := mul_le_mul_of_nonneg_right hc7 (pow_nonneg hx_nn 7)
  have h8 := mul_le_mul_of_nonneg_right hc8 (pow_nonneg hx_nn 8)
  have h9 := mul_le_mul_of_nonneg_right hc9 (pow_nonneg hx_nn 9)
  have hp3 := mul_le_mul_of_nonneg_left (hxpow 3 (by omega)) hc3_nn
  have hp4 := mul_le_mul_of_nonneg_left (hxpow 4 (by omega)) hc4_nn
  have hp5 := mul_le_mul_of_nonneg_left (hxpow 5 (by omega)) hc5_nn
  have hp6 := mul_le_mul_of_nonneg_left (hxpow 6 (by omega)) hc6_nn
  have hp7 := mul_le_mul_of_nonneg_left (hxpow 7 (by omega)) hc7_nn
  have hp8 := mul_le_mul_of_nonneg_left (hxpow 8 (by omega)) hc8_nn
  have hp9 := mul_le_mul_of_nonneg_left (hxpow 9 (by omega)) hc9_nn
  dsimp only [lbQ4]
  linarith

private lemma lbQ4_nonneg_y1 {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 6 / 5) :
    0 ≤ lbQ4 Real.pi 0.165 (α - 1) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h2l : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
  have h2h : Real.pi ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
  have h3l : (3.1415 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 3
  have h3h : Real.pi ^ 3 ≤ (3.1416 : ℝ) ^ 3 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 3
  have h4l : (3.1415 : ℝ) ^ 4 ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 4
  have h4h : Real.pi ^ 4 ≤ (3.1416 : ℝ) ^ 4 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 4
  have h5l : (3.1415 : ℝ) ^ 5 ≤ Real.pi ^ 5 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 5
  have hx_nn : 0 ≤ α - 1 := sub_nonneg.mpr hα₁
  have hx_le : α - 1 ≤ 1 / 5 := by linarith
  refine lbQ4_nonneg_poly (c0 := 0.208) (c1 := 1.179) (c2 := 0.41) (c3 := 13.65)
    (c4 := 120.4) (c5 := 171.5) (c6 := 105.8) (c7 := 35.2) (c8 := 6.88) (c9 := 0.67)
    hx_nn hx_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  have hlin : (-0.65 : ℝ) ≤ 1.179 - 13.65 * (1 / 5) ^ 2 - 120.4 * (1 / 5) ^ 3 -
      171.5 * (1 / 5) ^ 4 - 105.8 * (1 / 5) ^ 5 - 35.2 * (1 / 5) ^ 6 - 6.88 * (1 / 5) ^ 7 -
      0.67 * (1 / 5) ^ 8 := by norm_num
  nlinarith only [hlin, hx_nn, hx_le]

private lemma lbQ4_nonneg_y105 {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 6 / 5) :
    0 ≤ lbQ4 (Real.pi * 1.05) 0.316 (α - 1) := by
  let w : ℝ := Real.pi * 1.05
  have hw_lo : (3.29857 : ℝ) ≤ w := by dsimp only [w]; linarith [Real.pi_gt_d4]
  have hw_hi : w ≤ (3.29868 : ℝ) := by dsimp only [w]; linarith [Real.pi_lt_d4]
  change 0 ≤ lbQ4 w 0.316 (α - 1)
  have h2l : (3.29857 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hw_lo 2
  have h2h : w ^ 2 ≤ (3.29868 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hw_hi 2
  have h3l : (3.29857 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw_lo 3
  have h3h : w ^ 3 ≤ (3.29868 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hw_hi 3
  have h4l : (3.29857 : ℝ) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by norm_num) hw_lo 4
  have h4h : w ^ 4 ≤ (3.29868 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hw_hi 4
  have h5l : (3.29857 : ℝ) ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ (by norm_num) hw_lo 5
  have hx_nn : 0 ≤ α - 1 := sub_nonneg.mpr hα₁
  have hx_le : α - 1 ≤ 1 / 5 := by linarith
  refine lbQ4_nonneg_poly (c0 := 0.518) (c1 := 3.26) (c2 := 4.88) (c3 := 16.1)
    (c4 := 180.9) (c5 := 282.1) (c6 := 195.5) (c7 := 74.2) (c8 := 15.93) (c9 := 1.56)
    hx_nn hx_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  have hlin : (0 : ℝ) ≤ 3.26 - 16.1 * (1 / 5) ^ 2 - 180.9 * (1 / 5) ^ 3 -
      282.1 * (1 / 5) ^ 4 - 195.5 * (1 / 5) ^ 5 - 74.2 * (1 / 5) ^ 6 - 15.93 * (1 / 5) ^ 7 -
      1.56 * (1 / 5) ^ 8 := by norm_num
  nlinarith only [hlin, hx_nn]

/-- Quantitative positivity of the repaired lower-bound function $\mathcal{L}_b(B, \alpha, y)$
throughout $\mathcal{R}_b$ for all $B \le 0.07$:
$\mathcal{L}_b(B, \alpha, y) \ge 0.316(\alpha^2 - 1)$. -/
theorem lemma44_repaired {B α y : ℝ} (h : (α, y) ∈ regionRb) (hB : B ≤ 0.07) :
    0.316 * (α ^ 2 - 1) ≤ lowerBoundLb B α y := by
  obtain ⟨hα₁, hα₂, hy₁⟩ : 1 ≤ α ∧ α ≤ 6 / 5 ∧ 1 ≤ y := (mem_regionRb_iff (α, y)).mp h
  have hα_pos : 0 < α := by linarith
  have hαsq_nn : 0 ≤ α ^ 2 - 1 := sub_nonneg.mpr (by nlinarith only [hα₁])
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hrec : 2 * α ≤ α ^ 2 + 1 := by nlinarith [sq_nonneg (α - 1)]
  have hBcoef_ge : 8.476 ≤ 2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) - 3 * (1 + B) := by
    have h1 : 2 ≤ (α ^ 2 + 1) / α := (le_div_iff₀ hα_pos).mpr hrec
    have h2 : 2 ≤ y * ((α ^ 2 + 1) / α) := by nlinarith
    have h1B : 0.93 ≤ 1 - B := by linarith
    have h3 : 2 * Real.pi * 0.93 * 2 ≤ 2 * Real.pi * (1 - B) * (y * ((α ^ 2 + 1) / α)) := by
      have h3a : 2 * Real.pi * 0.93 ≤ 2 * Real.pi * (1 - B) :=
        mul_le_mul_of_nonneg_left h1B (by positivity)
      exact (mul_le_mul h3a h2 (by norm_num) (by positivity)).trans_eq (by ring)
    have h4 : 2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) =
        2 * Real.pi * (1 - B) * (y * ((α ^ 2 + 1) / α)) := by ring
    rw [h4]; linarith
  have hBterm_nn : 0 ≤ (2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) - 3 * (1 + B)) *
      (α ^ 2 - 1) * Real.exp (-Real.pi * y * α) :=
    mul_nonneg (mul_nonneg (by linarith) hαsq_nn) (Real.exp_pos _).le
  rw [lowerBoundLb_apply]
  rcases le_or_gt (1.05 : ℝ) y with hy_ge | hy_lt
  · have ht1 := t1_lower_of_lbQ4 hα₁ (by norm_num : (0 : ℝ) < 1.05)
      (by nlinarith only [hpi_lo, hα₂]) (lbQ4_nonneg_y105 hα₁ hα₂)
    have hmono := t1_mono_y hα₁ hα₂ (by norm_num : (1 : ℝ) ≤ 1.05) hy_ge
    linarith
  · have ht1 := t1_lower_of_lbQ4 hα₁ (by norm_num : (0 : ℝ) < 1)
      (by nlinarith only [hpi_lo, hα₂]) (by simpa only [mul_one] using lbQ4_nonneg_y1 hα₁ hα₂)
    have hmono := t1_mono_y hα₁ hα₂ le_rfl hy₁
    have hexp_1 : Real.exp 1 < (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexp_4 : Real.exp 4 ≤ (2.7183 : ℝ) ^ 4 := by
      have h1 : (Real.exp 1) ^ 4 ≤ (2.7183 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_1.le 4
      have hpow : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hexp_le : 1 / (2.7183 : ℝ) ^ 4 ≤ Real.exp (-Real.pi * y * α) := by
      have h1 : 1 / (2.7183 : ℝ) ^ 4 ≤ Real.exp (-4) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 4) hexp_4
      have hpiy : Real.pi * y ≤ 3.1416 * 1.05 :=
        mul_le_mul hpi_hi.le hy_lt.le (by linarith) (by positivity)
      have h2 : Real.exp (-4) ≤ Real.exp (-Real.pi * y * α) :=
        Real.exp_le_exp.mpr (by nlinarith only [hpiy, hα₂, hα₁])
      exact h1.trans h2
    have hBterm_lo : 0.155 * (α ^ 2 - 1) ≤
        (2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) - 3 * (1 + B)) *
          (α ^ 2 - 1) * Real.exp (-Real.pi * y * α) := by
      have h1 := mul_le_mul hBcoef_ge hexp_le (by positivity) (by linarith)
      have h2 : (0.155 : ℝ) ≤ (2 * Real.pi * (y / α) * (1 - B) * (α ^ 2 + 1) - 3 * (1 + B)) *
          Real.exp (-Real.pi * y * α) := by nlinarith only [h1]
      exact (mul_le_mul_of_nonneg_right h2 hαsq_nn).trans_eq (by ring)
    linarith

/-- Nonnegativity of `lowerBoundLb B α y` throughout $\mathcal{R}_b$ for $B \le 0.07$. -/
theorem lemma44_repaired_nonneg {B α y : ℝ} (h : (α, y) ∈ regionRb) (hB : B ≤ 0.07) :
    0 ≤ lowerBoundLb B α y := by
  obtain ⟨hα₁, _, _⟩ : 1 ≤ α ∧ α ≤ 6 / 5 ∧ 1 ≤ y := (mem_regionRb_iff (α, y)).mp h
  have hαsq : 0 ≤ α ^ 2 - 1 := sub_nonneg.mpr (by nlinarith only [hα₁])
  exact (mul_nonneg (by norm_num) hαsq).trans (lemma44_repaired h hB)

/-! ### 4. Vertical Monotonicity $\partial_y \mathcal{W}_{1/(2\pi)} \ge 0$ on $\mathcal{R}_b$ -/

/-- Strict vertical positivity
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y) > 0$ for
$(\alpha, y) \in \mathcal{R}_b$ with $\alpha > 1$. -/
theorem lemma42_strict {α y : ℝ} (h : (α, y) ∈ regionRb) (hα : 1 < α) :
    0 < deriv (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      y := by
  obtain ⟨_, _, hy₁⟩ : 1 ≤ α ∧ α ≤ 6 / 5 ∧ 1 ≤ y := (mem_regionRb_iff (α, y)).mp h
  have hy_pos : 0 < y := by linarith
  obtain ⟨α₀, _, _, hB_le, hbound⟩ := lemma43_repaired h
  have hLb := lemma44_repaired h hB_le
  have hαsq_pos : 0 < α ^ 2 - 1 := by nlinarith only [hα]
  have hLb_pos : 0 < lowerBoundLb (regionRbB α₀ y) α y := lt_of_lt_of_le (by positivity) hLb
  have hpre_pos : 0 < 2 * α ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / α) := by
    have hα_pos : 0 < α := by linarith
    positivity
  exact (mul_pos hpre_pos hLb_pos).trans_le hbound

/-- Vertical monotonicity $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y) \ge 0$
throughout $\mathcal{R}_b$. -/
theorem lemma42 {α y : ℝ} (h : (α, y) ∈ regionRb) :
    0 ≤ deriv (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      y := by
  obtain ⟨hα₁, _, hy₁⟩ := (mem_regionRb_iff (α, y)).mp h
  rcases eq_or_lt_of_le hα₁ with rfl | hlt
  · rw [lemma41_zero_alpha_one (by linarith)]
  · exact (lemma42_strict h hlt).le

end Papers.arxiv_2302_05042

end
