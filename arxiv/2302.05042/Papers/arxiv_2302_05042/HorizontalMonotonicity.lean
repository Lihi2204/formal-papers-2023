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

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeThetaMinimal
public import Papers.arxiv_2302_05042.ThetaQuotients
public import Papers.arxiv_2302_05042.HorizontalExpansions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Horizontal Monotonicity and Reduction to the Vertical Boundary Ray

This module formalizes the comparison principle in $b$, the large-$\alpha$ ($\alpha \ge 11 / 10$)
strict horizontal decrease of $\mathcal{W}_{1/(2\pi)}(\alpha; z)$ on $\mathcal{D}_{\mathcal{G}}$,
the full $\alpha > 1$ horizontal monotonicity on $\overline{\mathcal{D}_{\mathcal{G}}}$, and the
global infimum reduction from $\mathbb{H}$ to the vertical ray $\Gamma$ under standard Lean
axioms.

## Main declarations

- `lemma31_of_pos`, `lemma31`, `lemma31_strict`: comparison principle reducing optimality and
  uniqueness at $b \le b_0$ to optimality at $b_0$ via the linear deformation identity for `W`
  and Montgomery's minimal theta theorem.
- `prop32a`: strict horizontal decrease $\partial_x \mathcal{W}_{1/(2\pi)}(\alpha; z) < 0$ on
  $\mathcal{D}_{\mathcal{G}}$ for all $\alpha \ge 11 / 10$.
- `thm32_repaired`, `thm32_nonpos`: horizontal derivative sign on $\mathcal{D}_{\mathcal{G}}$ for
  all $\alpha > 1$ (strict) and $\alpha \ge 1$ (nonpositive), together with monotonicity along
  horizontal segments in $\overline{\mathcal{D}_{\mathcal{G}}}$.
- `bddBelow_W_borderline_verticalLine`, `bddBelow_W_borderline_univ`, `thm31_pointwise`,
  `thm31_pointwise_strict`, `thm31`: uniform lower boundedness of
  $\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ and equality of infima over $\mathbb{H}$,
  $\overline{\mathcal{D}_{\mathcal{G}}}$, and the vertical ray $\Gamma$ for all $\alpha \ge 1$.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 3: `\label{Lemma1}` (`lemma31`), `\label{Th32a}` (`prop32a`),
    `\label{Th32}` (`thm32_repaired`, `thm32_nonpos`), and `\label{Th31}` (`thm31`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Comparison Principle in the Deformation Parameter $b$ -/

/-- Comparison principle in $b$ for $\alpha > 0$: if $\mathcal{W}_{b_0}(\alpha; \cdot)$ is
minimized on $\mathbb{H}$ at the hexagonal point $z_0 = \frac{1}{2} + i \frac{\sqrt{3}}{2}$, then
so is $\mathcal{W}_b(\alpha; \cdot)$ for every $b \le b_0$. -/
theorem lemma31_of_pos {α b b₀ : ℝ} (hα : 0 < α) (hb : b ≤ b₀)
    (hmin : ∀ z : ℍ, W b₀ α UpperHalfPlane.hexagonalPoint ≤ W b₀ α z) (z : ℍ) :
    W b α UpperHalfPlane.hexagonalPoint ≤ W b α z := by
  rw [W_eq_add_latticeTheta hα b b₀ UpperHalfPlane.hexagonalPoint,
    W_eq_add_latticeTheta hα b b₀ z]
  have hcoef : 0 ≤ (b₀ - b) / α := div_nonneg (sub_nonneg.mpr hb) hα.le
  exact add_le_add (hmin z)
    (mul_le_mul_of_nonneg_left (Real.latticeTheta_hexagonalPoint_le hα z) hcoef)

/-- Comparison principle in $b$ for $\alpha \ge 1$: if $\mathcal{W}_{b_0}(\alpha; \cdot)$ is
minimized on $\mathbb{H}$ at the hexagonal point $z_0 = \frac{1}{2} + i \frac{\sqrt{3}}{2}$, then
so is $\mathcal{W}_b(\alpha; \cdot)$ for every $b \le b_0$. -/
theorem lemma31 {α b b₀ : ℝ} (hα : 1 ≤ α) (hb : b ≤ b₀)
    (hmin : ∀ z : ℍ, W b₀ α UpperHalfPlane.hexagonalPoint ≤ W b₀ α z) (z : ℍ) :
    W b α UpperHalfPlane.hexagonalPoint ≤ W b α z :=
  lemma31_of_pos (zero_lt_one.trans_le hα) hb hmin z

/-- Strict uniqueness under the comparison principle: if $b < b_0$ and
$\mathcal{W}_{b_0}(\alpha; \cdot)$ attains its global minimum on $\mathbb{H}$ at the hexagonal
point $z_0$, then $\mathcal{W}_b(\alpha; z) = \mathcal{W}_b(\alpha; z_0)$ if and only if $z$ lies
in the `groupG`-orbit of $z_0$. -/
theorem lemma31_strict {α b b₀ : ℝ} (hα : 0 < α) (hb : b < b₀)
    (hmin : ∀ z : ℍ, W b₀ α UpperHalfPlane.hexagonalPoint ≤ W b₀ α z) (z : ℍ) :
    W b α z = W b α UpperHalfPlane.hexagonalPoint ↔
      ∃ g ∈ groupG, g • z = UpperHalfPlane.hexagonalPoint := by
  constructor
  · intro heq
    rw [W_eq_add_latticeTheta hα b b₀ z,
      W_eq_add_latticeTheta hα b b₀ UpperHalfPlane.hexagonalPoint] at heq
    have hcoef : 0 < (b₀ - b) / α := div_pos (sub_pos.mpr hb) hα
    have hθ_le := Real.latticeTheta_hexagonalPoint_le hα z
    have hW_le := hmin z
    have hθ_eq : Real.latticeTheta α z = Real.latticeTheta α UpperHalfPlane.hexagonalPoint := by
      have hmul : (b₀ - b) / α * Real.latticeTheta α z =
          (b₀ - b) / α * Real.latticeTheta α UpperHalfPlane.hexagonalPoint := by
        nlinarith
      exact mul_left_cancel₀ hcoef.ne' hmul
    obtain ⟨γ, horb⟩ := (Real.latticeTheta_eq_hexagonalPoint_iff hα z).mp hθ_eq
    rcases horb with h | h
    · refine ⟨(γ : GL (Fin 2) ℝ), sl2_mem_groupG γ, ?_⟩
      rwa [← ModularGroup.sl_moeb]
    · refine ⟨(γ : GL (Fin 2) ℝ) * UpperHalfPlane.J,
        groupG.mul_mem (sl2_mem_groupG γ) J_mem_groupG, ?_⟩
      rwa [mul_smul, ← ModularGroup.sl_moeb]
  · rintro ⟨g, hg, hgz⟩
    rw [← hgz, W_groupG_smul hα b hg z]

/-! ### 2. Horizontal Derivative Bound for $\alpha \ge 11 / 10$ -/

private lemma abs_tsum_le_tsum_of_abs_le {ι : Type*} {g h : ι → ℝ} (hh : Summable h)
    (hle : ∀ i : ι, |g i| ≤ h i) : |∑' i : ι, g i| ≤ ∑' i : ι, h i := by
  have hs : Summable fun i : ι ↦ ‖g i‖ :=
    hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun i ↦ by simpa only [Real.norm_eq_abs] using hle i
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs).trans ?_
  exact hs.tsum_le_tsum (fun i ↦ by simpa only [Real.norm_eq_abs] using hle i) hh

private lemma jacobiThetaNu_nineteen_twentieths_lt : Real.jacobiThetaNu (19 / 20) < 1 / 250 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (19 / 20))
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by dsimp only [a]; positivity
  have hexp2 : Real.exp (-Real.pi * (2 : ℝ)) < 1 / 500 :=
    Real.exp_neg_pi_mul_lt_of_bound 2 (1 / 500) 8 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hexp57 : Real.exp (-Real.pi * (57 / 20 : ℝ)) < 1 / 5000 :=
    Real.exp_neg_pi_mul_lt_of_bound (57 / 20) (1 / 5000) 10 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hstep : ∀ n : ℕ, a (n + 1) ≤ (1 / 20 : ℝ) * a n := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hdiv : ((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith
    have hpow : ((n + 3 : ℕ) : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ 4 := by
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hdiv 4
    have hexp_diff : Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (19 / 20)) ≤
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (19 / 20)) *
          Real.exp (-Real.pi * (2 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 3 : ℕ) : ℝ) ^ 2 - 1) - (((n + 2 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 2 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      have h5 : (5 : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ) + 1 := by linarith
      nlinarith [Real.pi_pos]
    calc a (n + 1)
      _ = ((n + 1 + 2 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * (((n + 1 + 2 : ℕ) : ℝ) ^ 2 - 1) * (19 / 20)) := rfl
      _ ≤ ((3 / 2 : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ 4) *
            (Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (19 / 20)) *
              Real.exp (-Real.pi * (2 : ℝ))) := by
          simpa only [Nat.add_assoc, Nat.add_comm 1 2] using
            mul_le_mul hpow hexp_diff (Real.exp_pos _).le (by positivity)
      _ = ((3 / 2 : ℝ) ^ 4 * Real.exp (-Real.pi * (2 : ℝ))) * a n := by
          dsimp only [a]
          ring
      _ ≤ ((3 / 2 : ℝ) ^ 4 * (1 / 500)) * a n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp2.le (by positivity)) (ha_nn n)
      _ ≤ (1 / 20 : ℝ) * a n := mul_le_mul_of_nonneg_right (by norm_num) (ha_nn n)
  have hgeom := (Real.summable_and_tsum_le_geom ha_nn (by norm_num) (by norm_num) hstep).2
  have ha0 : a 0 < 16 * (1 / 5000 : ℝ) := by
    have h0 : a 0 = 16 * Real.exp (-Real.pi * (57 / 20 : ℝ)) := by
      dsimp only [a]
      norm_num
      ring_nf
    rw [h0]
    exact mul_lt_mul_of_pos_left hexp57 (by norm_num)
  have hnu_eq : Real.jacobiThetaNu (19 / 20) = ∑' n : ℕ, a n := Real.jacobiThetaNu_def (19 / 20)
  calc Real.jacobiThetaNu (19 / 20)
    _ = ∑' n : ℕ, a n := hnu_eq
    _ ≤ a 0 / (1 - 1 / 20 : ℝ) := hgeom
    _ < (16 * (1 / 5000 : ℝ)) / (1 - 1 / 20 : ℝ) :=
        div_lt_div_of_pos_right ha0 (by norm_num)
    _ < 1 / 250 := by norm_num

private lemma exp_sub_one_mul_add_quarter_le {α y : ℝ} (hα : 1 < α) (hy : Real.sqrt 3 / 2 < y)
    (n : ℕ) :
    Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        Real.exp (Real.pi * α / (4 * y)) ≤
      Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) := by
  have hy433 : (433 / 500 : ℝ) < y := by
    have hsqrt : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hy0 : 0 < y := by linarith
  let M : ℝ := ((n + 2 : ℕ) : ℝ) ^ 2 - 1
  have hM : 3 ≤ M := by
    dsimp only [M]
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    nlinarith
  have h14y : 1 / (4 * y) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hMy : M * (1 / 2) ≤ M * y - 1 / (4 * y) := by nlinarith
  have hαM : M * (1 / 2) ≤ α * (M * y - 1 / (4 * y)) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hαM Real.pi_pos.le
  rw [← Real.exp_add, Real.exp_le_exp]
  have hid : -α * Real.pi * y * M + Real.pi * α / (4 * y) =
      -Real.pi * (α * (M * y - 1 / (4 * y))) := by
    field_simp [hy0.ne']
    ring
  change -α * Real.pi * y * M + Real.pi * α / (4 * y) ≤ -Real.pi * M * (1 / 2)
  linarith

private lemma prop32a_case_large {α x y : ℝ} (hα : 11 / 10 ≤ α) (hy : Real.sqrt 3 / 2 < y)
    (hX : 1 / 2 ≤ y / α) :
    0 < Real.pi * α ^ 2 *
        (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
          Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
          (deriv (Real.jacobiTheta₂Cos (y / α)) (((n + 2 : ℕ) : ℝ) * x) /
            deriv (Real.jacobiTheta₂Cos (y / α)) x)) +
      deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) (y / α) /
        deriv (Real.jacobiTheta₂Cos (y / α)) x +
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) (y / α) /
          deriv (Real.jacobiTheta₂Cos (y / α)) x) := by
  let X : ℝ := y / α
  have hα0 : 0 < α := by linarith
  have hy433 : (433 / 500 : ℝ) < y := by
    have hsqrt : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hy0 : 0 < y := by linarith
  have hαy : 19 / 20 ≤ α * y := by nlinarith
  have hX15 : 1 / 5 ≤ X := by dsimp only [X]; linarith
  have hX15_lt : 1 / 5 < X := by dsimp only [X]; linarith
  have hmuX_nn : 0 ≤ Real.jacobiThetaMu X := Real.jacobiThetaMu_nonneg X
  have hmuX_lt : Real.jacobiThetaMu X < 1 / 25 :=
    (Real.jacobiThetaMu_anti (by norm_num) hX).trans_lt Real.jacobiThetaMu_jacobiThetaNu_half_lt.1
  have hnuX_lt : Real.jacobiThetaNu X < 3 / 20 :=
    (Real.jacobiThetaNu_anti (by norm_num) hX).trans_lt Real.jacobiThetaMu_jacobiThetaNu_half_lt.2
  have hnu_ay : Real.jacobiThetaNu (α * y) < 1 / 250 :=
    (Real.jacobiThetaNu_anti (by norm_num) hαy).trans_lt jacobiThetaNu_nineteen_twentieths_lt
  have hmu_ay : Real.jacobiThetaMu (α * y) < 1 / 250 :=
    (Real.jacobiThetaMu_le_jacobiThetaNu (by positivity)).trans_lt hnu_ay
  have hratio_mu : (1 + Real.jacobiThetaMu X) / (1 - Real.jacobiThetaMu X) ≤ 13 / 12 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hratio_nu_mu : (1 + Real.jacobiThetaNu X) / (1 - Real.jacobiThetaMu X) ≤ 6 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hS1_abs : |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
        deriv (Real.jacobiTheta₂Cos X) x)| ≤ 1 / 200 := by
    let H : ℕ → ℝ := fun n ↦ (13 / 12 : ℝ) *
      (((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)))
    have hH : Summable H := (Real.summable_jacobiThetaNu (by positivity)).mul_left _
    have hle := abs_tsum_le_tsum_of_abs_le hH (g := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 3 *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
        deriv (Real.jacobiTheta₂Cos X) x)) fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      have hq := (lemma23_large hX15_lt (by omega : 1 ≤ n + 2) (Y := x)).trans
        (mul_le_mul_of_nonneg_left hratio_mu (by positivity))
      have hexp : Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) =
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)) := by
        congr 1
        ring
      calc ((n + 2 : ℕ) : ℝ) ^ 3 *
            Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
            |deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
              deriv (Real.jacobiTheta₂Cos X) x|
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ 3 *
              Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)) *
              (((n + 2 : ℕ) : ℝ) * (13 / 12)) := by
            rw [hexp]
            exact mul_le_mul_of_nonneg_left hq (by positivity)
        _ = H n := by dsimp only [H]; ring
    have hsum : ∑' n : ℕ, H n = (13 / 12 : ℝ) * Real.jacobiThetaNu (α * y) := by
      dsimp only [H]
      rw [tsum_mul_left, ← Real.jacobiThetaNu_def]
    linarith
  have hT2_abs : |deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) X /
      deriv (Real.jacobiTheta₂Cos X) x| ≤ Real.pi * (23 / 20) := by
    have hq := lemma24_mixed_div_snd_one (Y := x) hX15
    have hdiv_le : (1 + Real.jacobiThetaNu X) / (1 + Real.jacobiThetaMu X) ≤ 23 / 20 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_left hdiv_le Real.pi_pos.le)
  have hS3_abs : |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
        deriv (Real.jacobiTheta₂Cos X) x)| ≤ Real.pi * (1 / 200) := by
    let H : ℕ → ℝ := fun n ↦ (Real.pi * (6 / 5 : ℝ)) *
      (((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)))
    have hH : Summable H := (Real.summable_jacobiThetaMu (by positivity)).mul_left _
    have hle := abs_tsum_le_tsum_of_abs_le hH (g := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
        deriv (Real.jacobiTheta₂Cos X) x)) fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      have hq := (lemma24_mixed_div_snd hX15 (by omega : 1 ≤ n + 2) (Y := x)).trans
        (mul_le_mul_of_nonneg_left hratio_nu_mu (by positivity))
      have hexp : Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) =
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)) := by
        congr 1
        ring
      calc ((n + 2 : ℕ) : ℝ) *
            Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
            |deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
              deriv (Real.jacobiTheta₂Cos X) x|
        _ ≤ ((n + 2 : ℕ) : ℝ) *
              Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (α * y)) *
              (((n + 2 : ℕ) : ℝ) * Real.pi * (6 / 5)) := by
            rw [hexp]
            exact mul_le_mul_of_nonneg_left hq (by positivity)
        _ = H n := by dsimp only [H]; ring
    have hsum : ∑' n : ℕ, H n = Real.pi * (6 / 5 : ℝ) * Real.jacobiThetaMu (α * y) := by
      dsimp only [H]
      rw [tsum_mul_left, ← Real.jacobiThetaMu_def, mul_assoc]
    have hmul : Real.pi * (6 / 5 : ℝ) * Real.jacobiThetaMu (α * y) ≤ Real.pi * (1 / 200) := by
      have hsub : (6 / 5 : ℝ) * Real.jacobiThetaMu (α * y) ≤ 1 / 200 := by linarith
      nlinarith [Real.pi_pos]
    exact hle.trans (hsum ▸ hmul)
  have h1S : (199 / 200 : ℝ) ≤ 1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
        deriv (Real.jacobiTheta₂Cos X) x) := by
    linarith [(abs_le.mp hS1_abs).1]
  have hα2 : (121 / 100 : ℝ) ≤ α ^ 2 := by nlinarith
  have hterm1 : Real.pi * (24079 / 20000 : ℝ) ≤ Real.pi * α ^ 2 *
      (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
          deriv (Real.jacobiTheta₂Cos X) x)) := by
    have hmul : (24079 / 20000 : ℝ) ≤ α ^ 2 * (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
          deriv (Real.jacobiTheta₂Cos X) x)) := by
      nlinarith
    nlinarith [Real.pi_pos]
  have hterm2 : -(Real.pi * (23 / 20)) ≤
      deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) X / deriv (Real.jacobiTheta₂Cos X) x :=
    (abs_le.mp hT2_abs).1
  have hterm3 : -(Real.pi * (1 / 200)) ≤
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
          deriv (Real.jacobiTheta₂Cos X) x) :=
    (abs_le.mp hS3_abs).1
  change 0 < Real.pi * α ^ 2 * _ +
      deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) X / deriv (Real.jacobiTheta₂Cos X) x + _
  nlinarith [Real.pi_pos]

private lemma prop32a_case_small {α x y : ℝ} (hα : 11 / 10 ≤ α) (hy : Real.sqrt 3 / 2 < y)
    (hX : y / α < 1 / 2) :
    0 < Real.pi * α ^ 2 *
        (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
          Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
          (deriv (Real.jacobiTheta₂Cos (y / α)) (((n + 2 : ℕ) : ℝ) * x) /
            deriv (Real.jacobiTheta₂Cos (y / α)) x)) +
      deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) (y / α) /
        deriv (Real.jacobiTheta₂Cos (y / α)) x +
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) (y / α) /
          deriv (Real.jacobiTheta₂Cos (y / α)) x) := by
  let X : ℝ := y / α
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  have hy0 : 0 < y := lt_of_le_of_lt (by positivity) hy
  have hX0 : 0 < X := div_pos hy0 hα0
  have hX_pi : X < Real.pi / (Real.pi + 2) :=
    hX.trans ((div_lt_div_iff₀ (by norm_num) (by linarith [Real.pi_pos])).mpr
      (by linarith [Real.pi_gt_three]))
  have hy_sq : 3 / 4 < y ^ 2 := by
    have hsq : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) < y * y :=
      mul_self_lt_mul_self (by positivity) hy
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h2y_lt_α : 2 * y < α := by
    have h : y / α < 1 / 2 := hX
    rw [div_lt_iff₀ hα0] at h
    linarith
  have hαy : 3 / 2 < α * y := by nlinarith
  have hratio_bd : 3 / (2 * α * y) + Real.pi / (4 * y ^ 2) < 1 + Real.pi / 3 := by
    have h1 : 3 / (2 * α * y) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h2 : Real.pi / (4 * y ^ 2) < Real.pi / 3 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    linarith
  have hX_inv_eq : (3 / 2 : ℝ) * X⁻¹ * (1 + (Real.pi / 6) * X⁻¹) =
      α ^ 2 * (3 / (2 * α * y) + Real.pi / (4 * y ^ 2)) := by
    dsimp only [X]
    field_simp [hα0.ne', hy0.ne']
    ring
  have hS1_abs : |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
        deriv (Real.jacobiTheta₂Cos X) x)| ≤ (1 / Real.pi) * (3 / 20) := by
    let H : ℕ → ℝ := fun n ↦ (1 / Real.pi) *
      (((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)))
    have hH : Summable H := (Real.summable_jacobiThetaNu (by norm_num)).mul_left _
    have hle := abs_tsum_le_tsum_of_abs_le hH (g := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 3 *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
        deriv (Real.jacobiTheta₂Cos X) x)) fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      have hq := lemma23_small hX0 hX_pi (by omega : 1 ≤ n + 2) (Y := x)
      have hexp_eq : Real.exp (Real.pi / (4 * X)) = Real.exp (Real.pi * α / (4 * y)) := by
        congr 1
        dsimp only [X]
        field_simp [hα0.ne', hy0.ne']
      rw [hexp_eq] at hq
      have hexp_le := exp_sub_one_mul_add_quarter_le hα1 hy n
      calc ((n + 2 : ℕ) : ℝ) ^ 3 *
            Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
            |deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
              deriv (Real.jacobiTheta₂Cos X) x|
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ 3 *
              Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
              (((n + 2 : ℕ) : ℝ) * (1 / Real.pi) * Real.exp (Real.pi * α / (4 * y))) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
        _ = (1 / Real.pi) * ((n + 2 : ℕ) : ℝ) ^ 4 *
              (Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
                Real.exp (Real.pi * α / (4 * y))) := by ring
        _ ≤ (1 / Real.pi) * ((n + 2 : ℕ) : ℝ) ^ 4 *
              Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = H n := by dsimp only [H]; ring
    have hsum : ∑' n : ℕ, H n = (1 / Real.pi) * Real.jacobiThetaNu (1 / 2) := by
      dsimp only [H]
      rw [tsum_mul_left, ← Real.jacobiThetaNu_def]
    have hbd : (1 / Real.pi) * Real.jacobiThetaNu (1 / 2) ≤ (1 / Real.pi) * (3 / 20) :=
      mul_le_mul_of_nonneg_left Real.jacobiThetaMu_jacobiThetaNu_half_lt.2.le (by positivity)
    exact hle.trans (hsum ▸ hbd)
  have hT2_abs : |deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) X /
      deriv (Real.jacobiTheta₂Cos X) x| ≤ α ^ 2 * (1 + Real.pi / 3) := by
    have hq := (lemma25_one hX0 hX.le x).trans_eq hX_inv_eq
    exact hq.trans (mul_le_mul_of_nonneg_left hratio_bd.le (sq_nonneg α))
  have hS3_abs : |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
        deriv (Real.jacobiTheta₂Cos X) x)| ≤
      α ^ 2 * ((1 / Real.pi) * (1 + Real.pi / 3) * (1 / 25)) := by
    let C : ℝ := (1 / Real.pi) * α ^ 2 * (3 / (2 * α * y) + Real.pi / (4 * y ^ 2))
    let H : ℕ → ℝ := fun n ↦ C *
      (((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)))
    have hH : Summable H := (Real.summable_jacobiThetaMu (by norm_num)).mul_left C
    have hle := abs_tsum_le_tsum_of_abs_le hH (g := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) *
      Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
      (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
        deriv (Real.jacobiTheta₂Cos X) x)) fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      have hq := lemma25 hX0 hX.le (by omega : 1 ≤ n + 2) (Y := x)
      have hexp_eq : Real.exp (Real.pi / (4 * X)) = Real.exp (Real.pi * α / (4 * y)) := by
        congr 1
        dsimp only [X]
        field_simp [hα0.ne', hy0.ne']
      rw [hexp_eq] at hq
      have hexp_le := exp_sub_one_mul_add_quarter_le hα1 hy n
      have hC_eq' : (3 * ((n + 2 : ℕ) : ℝ) / (2 * Real.pi)) * X⁻¹ * (1 + (Real.pi / 6) * X⁻¹) =
          ((n + 2 : ℕ) : ℝ) * C := by
        dsimp only [C, X]
        field_simp [Real.pi_ne_zero, hα0.ne', hy0.ne']
        ring
      rw [hC_eq'] at hq
      calc ((n + 2 : ℕ) : ℝ) *
            Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
            |deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
              deriv (Real.jacobiTheta₂Cos X) x|
        _ ≤ ((n + 2 : ℕ) : ℝ) *
              Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
              (((n + 2 : ℕ) : ℝ) * C * Real.exp (Real.pi * α / (4 * y))) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
        _ = C * ((n + 2 : ℕ) : ℝ) ^ 2 *
              (Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
                Real.exp (Real.pi * α / (4 * y))) := by ring
        _ ≤ C * ((n + 2 : ℕ) : ℝ) ^ 2 *
              Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by dsimp only [C]; positivity)
        _ = H n := by dsimp only [H]; ring
    have hsum : ∑' n : ℕ, H n = C * Real.jacobiThetaMu (1 / 2) := by
      dsimp only [H]
      rw [tsum_mul_left, ← Real.jacobiThetaMu_def]
    have hC_le : C ≤ α ^ 2 * ((1 / Real.pi) * (1 + Real.pi / 3)) := by
      dsimp only [C]
      have h1 : (1 / Real.pi) * (3 / (2 * α * y) + Real.pi / (4 * y ^ 2)) ≤
          (1 / Real.pi) * (1 + Real.pi / 3) :=
        mul_le_mul_of_nonneg_left hratio_bd.le (by positivity)
      calc (1 / Real.pi) * α ^ 2 * (3 / (2 * α * y) + Real.pi / (4 * y ^ 2))
        _ = α ^ 2 * ((1 / Real.pi) * (3 / (2 * α * y) + Real.pi / (4 * y ^ 2))) := by ring
        _ ≤ α ^ 2 * ((1 / Real.pi) * (1 + Real.pi / 3)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
    have hmu_le : Real.jacobiThetaMu (1 / 2) ≤ 1 / 25 :=
      Real.jacobiThetaMu_jacobiThetaNu_half_lt.1.le
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have hprod := mul_le_mul hC_le hmu_le (Real.jacobiThetaMu_nonneg (1 / 2)) (by positivity)
    exact hle.trans (hsum ▸ hprod.trans_eq (by ring))
  have h1S : 1 - (1 / Real.pi) * (3 / 20) ≤
      1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
          deriv (Real.jacobiTheta₂Cos X) x) := by
    linarith [(abs_le.mp hS1_abs).1]
  have hterm1 : α ^ 2 * (Real.pi - 3 / 20) ≤ Real.pi * α ^ 2 *
      (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (Real.jacobiTheta₂Cos X) (((n + 2 : ℕ) : ℝ) * x) /
          deriv (Real.jacobiTheta₂Cos X) x)) := by
    have hmul := mul_le_mul_of_nonneg_left h1S (by positivity : 0 ≤ Real.pi * α ^ 2)
    refine le_trans (le_of_eq ?_) hmul
    field_simp [Real.pi_ne_zero]
  have hterm2 : -(α ^ 2 * (1 + Real.pi / 3)) ≤
      deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) X / deriv (Real.jacobiTheta₂Cos X) x :=
    (abs_le.mp hT2_abs).1
  have hterm3 : -(α ^ 2 * ((1 / Real.pi) * (1 + Real.pi / 3) * (1 / 25))) ≤
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        Real.exp (-α * Real.pi * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * x)) X /
          deriv (Real.jacobiTheta₂Cos X) x) :=
    (abs_le.mp hS3_abs).1
  have hinv_pi : 1 / Real.pi ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
  have hbracket : 0 < (Real.pi - 3 / 20) - (1 + Real.pi / 3) -
      (1 / Real.pi) * (1 + Real.pi / 3) * (1 / 25) := by
    have hrem : (1 / Real.pi) * (1 + Real.pi / 3) * (1 / 25) ≤ 2 / 75 := by
      have hid : (1 / Real.pi) * (1 + Real.pi / 3) * (1 / 25) =
          (1 / Real.pi) * (1 / 25) + 1 / 75 := by
        field_simp [Real.pi_ne_zero]
        ring
      linarith
    linarith [Real.pi_gt_three]
  have hpos : 0 < α ^ 2 * ((Real.pi - 3 / 20) - (1 + Real.pi / 3) -
      (1 / Real.pi) * (1 + Real.pi / 3) * (1 / 25)) :=
    mul_pos (sq_pos_of_pos hα0) hbracket
  change 0 < Real.pi * α ^ 2 * _ +
      deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) x) X / deriv (Real.jacobiTheta₂Cos X) x + _
  linarith

/-- Strict horizontal decrease of $\mathcal{W}_{1/(2\pi)}(\alpha; z)$ on
$\mathcal{D}_{\mathcal{G}}$ for $\alpha \ge 11 / 10$. -/
theorem prop32a {α : ℝ} (hα : 11 / 10 ≤ α) {z : ℍ} (hz : z ∈ fdG) :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      z.re < 0 := by
  have hα0 : 0 < α := by linarith
  have hx0 : 0 < z.re := (mem_fdG_iff z).mp hz |>.2.1
  have hx1 : z.re < 1 / 2 := (mem_fdG_iff z).mp hz |>.2.2
  have hy_gt : Real.sqrt 3 / 2 < z.im := im_gt_sqrt_three_div_two_of_mem_fdG hz
  obtain ⟨hθ_pos, h37⟩ := lemma37_repaired hα0 z.im_pos hx0 hx1
  have hbracket : 0 < Real.pi * α ^ 2 *
      (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-α * Real.pi * z.im * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (Real.jacobiTheta₂Cos (z.im / α)) (((n + 2 : ℕ) : ℝ) * z.re) /
          deriv (Real.jacobiTheta₂Cos (z.im / α)) z.re)) +
      deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) z.re) (z.im / α) /
        deriv (Real.jacobiTheta₂Cos (z.im / α)) z.re +
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        Real.exp (-α * Real.pi * z.im * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
        (deriv (fun t ↦ deriv (Real.jacobiTheta₂Cos t) (((n + 2 : ℕ) : ℝ) * z.re)) (z.im / α) /
          deriv (Real.jacobiTheta₂Cos (z.im / α)) z.re) := by
    rcases le_or_gt (1 / 2 : ℝ) (z.im / α) with hge | hlt
    · exact prop32a_case_large hα hy_gt hge
    · exact prop32a_case_small hα hy_gt hlt
  have hpre : 0 < (2 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * z.im ^ (3 / 2 : ℝ) *
      (-deriv (Real.jacobiTheta₂Cos (z.im / α)) z.re) * Real.exp (-α * Real.pi * z.im) := by
    positivity
  have hpos : 0 < -deriv (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      z.re := by
    rw [h37]
    exact mul_pos hpre hbracket
  linarith

/-! ### 3. Horizontal Monotonicity on $\mathcal{D}_{\mathcal{G}}$ and Its Closure -/

/-- Repaired strict horizontal decrease of $\mathcal{W}_{1/(2\pi)}(\alpha; z)$ on
$\mathcal{D}_{\mathcal{G}}$ for all $\alpha > 1$. -/
theorem thm32_repaired {α : ℝ} (hα : 1 < α) {z : ℍ} (hz : z ∈ fdG) :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      z.re < 0 := by
  rcases le_total α (11 / 10) with hle | hge
  · exact prop32b hα hle hz
  · exact prop32a hge hz

/-- Nonpositive horizontal derivative of $\mathcal{W}_{1/(2\pi)}(\alpha; z)$ on
$\mathcal{D}_{\mathcal{G}}$ for all $\alpha \ge 1$. -/
theorem thm32_nonpos {α : ℝ} (hα : 1 ≤ α) {z : ℍ} (hz : z ∈ fdG) :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      z.re ≤ 0 := by
  rcases eq_or_lt_of_le hα with rfl | hgt
  · have hzero : (fun t : ℝ ↦ W (1 / (2 * Real.pi)) 1
        (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I))) = fun _ ↦ 0 := by
      ext t
      exact W_one_div_two_pi_one _
    rw [hzero, deriv_const']
  · exact (thm32_repaired hgt hz).le

private lemma ofComplex_mem_fdG_of_mem_closure_fdG {z : ℍ} (hz : z ∈ closure fdG)
    {t : ℝ} (ht : t ∈ Ioo z.re (1 / 2)) :
    UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I) ∈ fdG := by
  rw [closure_fdG_eq] at hz
  have him : 0 < ((t : ℂ) + (z.im : ℂ) * Complex.I).im := by simpa using z.im_pos
  rw [mem_fdG_iff, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  have hre_eq : (⟨(t : ℂ) + (z.im : ℂ) * Complex.I, him⟩ : ℍ).re = t := by
    rw [← UpperHalfPlane.coe_re]
    simp
  rw [hre_eq]
  refine ⟨?_, by linarith [hz.2.1, ht.1], ht.2⟩
  rw [UpperHalfPlane.coe_mk, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have hnorm_z : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h1 := hz.1
    rw [Complex.normSq_apply] at h1
    simpa [sq] using h1
  nlinarith [hz.2.1, ht.1]

private lemma ofComplex_re_eq_self {t y : ℝ} (hy : 0 < y) :
    (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I)).re = t := by
  have him : 0 < ((t : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  simp

private lemma ofComplex_im_eq_self {t y : ℝ} (hy : 0 < y) :
    (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * Complex.I)).im = y := by
  have him : 0 < ((t : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
  rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  simp

/-- Horizontal antitonicity along the segment $[\mathrm{Re}\, z, 1/2]$ for any
$z \in \overline{\mathcal{D}_{\mathcal{G}}}$ and $\alpha \ge 1$. -/
theorem W_borderline_antitoneOn_Icc_of_mem_closure_fdG {α : ℝ} (hα : 1 ≤ α) {z : ℍ}
    (hz : z ∈ closure fdG) :
    AntitoneOn
      (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      (Icc z.re (1 / 2)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hcd := contDiff_W_re (1 / (2 * Real.pi)) hα0 z.im_pos
  refine antitoneOn_of_deriv_nonpos (convex_Icc z.re (1 / 2)) hcd.continuous.continuousOn
    (hcd.differentiable (by simp)).differentiableOn ?_
  rw [interior_Icc]
  intro t ht
  have hmem := ofComplex_mem_fdG_of_mem_closure_fdG hz ht
  have hderiv := thm32_nonpos hα hmem
  rwa [ofComplex_re_eq_self z.im_pos, ofComplex_im_eq_self z.im_pos] at hderiv

/-- Strict horizontal decrease along the segment $[\mathrm{Re}\, z, 1/2]$ for any
$z \in \overline{\mathcal{D}_{\mathcal{G}}}$ and $\alpha > 1$. -/
theorem W_borderline_strictAntiOn_Icc_of_mem_closure_fdG {α : ℝ} (hα : 1 < α) {z : ℍ}
    (hz : z ∈ closure fdG) :
    StrictAntiOn
      (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      (Icc z.re (1 / 2)) := by
  have hα0 : 0 < α := by linarith
  have hcd := contDiff_W_re (1 / (2 * Real.pi)) hα0 z.im_pos
  refine strictAntiOn_of_deriv_neg (convex_Icc z.re (1 / 2)) hcd.continuous.continuousOn ?_
  rw [interior_Icc]
  intro t ht
  have hmem := ofComplex_mem_fdG_of_mem_closure_fdG hz ht
  have hderiv := thm32_repaired hα hmem
  rwa [ofComplex_re_eq_self z.im_pos, ofComplex_im_eq_self z.im_pos] at hderiv

/-- Projection inequality onto the vertical boundary ray for
$z \in \overline{\mathcal{D}_{\mathcal{G}}}$ and $\alpha \ge 1$. -/
theorem W_borderline_half_add_im_le_of_mem_closure_fdG {α : ℝ} (hα : 1 ≤ α) {z : ℍ}
    (hz : z ∈ closure fdG) :
    W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (z.im : ℂ) * Complex.I)) ≤
      W (1 / (2 * Real.pi)) α z := by
  have hz_re_le : z.re ≤ 1 / 2 := (closure_fdG_eq ▸ hz).2.2
  have hanti := W_borderline_antitoneOn_Icc_of_mem_closure_fdG hα hz
  have hle := hanti ⟨le_rfl, hz_re_le⟩ ⟨hz_re_le, le_rfl⟩ hz_re_le
  simpa only [UpperHalfPlane.re_add_im, UpperHalfPlane.ofComplex_apply] using hle

/-- Strict projection inequality onto the vertical boundary ray for
$z \in \overline{\mathcal{D}_{\mathcal{G}}}$ with $\mathrm{Re}\, z < 1 / 2$ and $\alpha > 1$. -/
theorem W_borderline_half_add_im_lt_of_mem_closure_fdG {α : ℝ} (hα : 1 < α) {z : ℍ}
    (hz : z ∈ closure fdG) (hzre : z.re < 1 / 2) :
    W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (z.im : ℂ) * Complex.I)) <
      W (1 / (2 * Real.pi)) α z := by
  have hanti := W_borderline_strictAntiOn_Icc_of_mem_closure_fdG hα hz
  have hlt := hanti ⟨le_rfl, hzre.le⟩ ⟨hzre.le, le_rfl⟩ hzre
  simpa only [UpperHalfPlane.re_add_im, UpperHalfPlane.ofComplex_apply] using hlt

/-! ### 4. Uniform Lower Boundedness and Reduction of the Global Infimum to $\Gamma$ -/

private lemma abs_deriv_fst_jacobiTheta₂Cos_le_four_pi_exp {X : ℝ} (hX : 1 ≤ X) (Y : ℝ) :
    |deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t Y) X| ≤ 4 * Real.pi * Real.exp (-Real.pi * X) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  rw [Real.deriv_jacobiTheta₂Cos_left hX0 Y, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  let a : ℕ → ℝ := fun k ↦
    ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X)
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by dsimp only [a]; positivity
  have hexp_lt : Real.exp (-Real.pi) < 1 / 4 := by
    have h1 : (4 : ℝ) < Real.exp Real.pi := by
      linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three]
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h1
  have hstep : ∀ k : ℕ, a (k + 1) ≤ (1 / 2 : ℝ) * a k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hdiv : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    have hpow : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      exact (pow_le_pow_left₀ (by positivity) hdiv 2).trans (by norm_num)
    have hexp_diff : Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * X) ≤
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) * (Real.exp (-Real.pi)) ^ 3 := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add, Real.exp_le_exp]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsub : ((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2 = 2 * (k : ℝ) + 3 := by
        push_cast
        ring
      have h3 : (3 : ℝ) ≤ (2 * (k : ℝ) + 3) * X := by nlinarith
      have hpi : 3 * Real.pi ≤ Real.pi * ((2 * (k : ℝ) + 3) * X) := by nlinarith [Real.pi_pos]
      have hid : -Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * X -
          (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X + 3 * -Real.pi) =
          3 * Real.pi - Real.pi * ((((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) * X) := by
        push_cast
        ring
      rw [hsub] at hid
      linarith
    have hpow_exp : (Real.exp (-Real.pi)) ^ 3 ≤ 1 / 64 :=
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt.le 3).trans_eq (by norm_num)
    calc a (k + 1)
      _ = ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * X) := by
          dsimp only [a]
      _ ≤ (4 * ((k + 1 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) * (Real.exp (-Real.pi)) ^ 3) :=
          mul_le_mul hpow hexp_diff (Real.exp_pos _).le (by positivity)
      _ = (4 * (Real.exp (-Real.pi)) ^ 3) * a k := by dsimp only [a]; ring
      _ ≤ (4 * (1 / 64 : ℝ)) * a k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_exp (by norm_num)) (ha_nn k)
      _ ≤ (1 / 2 : ℝ) * a k := mul_le_mul_of_nonneg_right (by norm_num) (ha_nn k)
  obtain ⟨ha_sum, ha_le⟩ := Real.summable_and_tsum_le_geom ha_nn (by norm_num) (by norm_num) hstep
  have htsum_abs := abs_tsum_le_tsum_of_abs_le ha_sum (g := fun k : ℕ ↦
    ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y)) fun k ↦ by
    rw [abs_mul, abs_of_nonneg (ha_nn k)]
    exact mul_le_of_le_one_right (ha_nn k) (Real.abs_cos_le_one _)
  have ha0 : a 0 = Real.exp (-Real.pi * X) := by dsimp only [a]; simp
  have ha_ub : ∑' k : ℕ, a k ≤ 2 * Real.exp (-Real.pi * X) := by
    have hhalf : Real.exp (-Real.pi * X) / (1 - 1 / 2 : ℝ) = 2 * Real.exp (-Real.pi * X) := by
      ring
    exact ha_le.trans (by rw [ha0, hhalf])
  nlinarith [Real.pi_pos]

private lemma W_borderline_ge_of_le_im {α : ℝ} (hα : 1 ≤ α) {z : ℍ} (hz : α ≤ z.im) :
    -(4 * Real.jacobiTheta₃ 1) ≤ W (1 / (2 * Real.pi)) α z := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hy0 : 0 < z.im := z.im_pos
  let u : ℝ := z.im / α
  have hu : 1 ≤ u := (one_le_div hα0).mpr hz
  have hαy : 1 ≤ α * z.im := by nlinarith
  rw [lemma32_borderline hα0 z]
  have hS1_nn : 0 ≤ Real.pi * α ^ 2 *
      ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos u ((n : ℝ) * z.re) :=
    mul_nonneg (by positivity) (tsum_nonneg fun n ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (Real.jacobiTheta₂Cos_nonneg (div_pos hy0 hα0) _))
  let H : ℤ → ℝ := fun n ↦
    (4 * Real.pi * Real.exp (-Real.pi * u)) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * (α * z.im))
  have hH_sum : Summable H :=
    (Real.hasSum_jacobiTheta₃ (mul_pos hα0 hy0)).summable.mul_left _
  have hS2_abs : |∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
      deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) u| ≤
      4 * Real.pi * Real.jacobiTheta₃ 1 * Real.exp (-Real.pi * u) := by
    have hle := abs_tsum_le_tsum_of_abs_le hH_sum (g := fun n : ℤ ↦
      Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) u) fun n ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) =
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * (α * z.im)) := by
        congr 1
        ring
      calc Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            |deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) u|
        _ ≤ Real.exp (-Real.pi * (n : ℝ) ^ 2 * (α * z.im)) *
              (4 * Real.pi * Real.exp (-Real.pi * u)) := by
            rw [hexp]
            exact mul_le_mul_of_nonneg_left (abs_deriv_fst_jacobiTheta₂Cos_le_four_pi_exp hu _)
              (Real.exp_pos _).le
        _ = H n := by dsimp only [H]; ring
    have hsum : ∑' n : ℤ, H n =
        4 * Real.pi * Real.exp (-Real.pi * u) * Real.jacobiTheta₃ (α * z.im) := by
      dsimp only [H]
      rw [tsum_mul_left, ← Real.jacobiTheta₃_def]
    have hθ : Real.jacobiTheta₃ (α * z.im) ≤ Real.jacobiTheta₃ 1 :=
      Real.jacobiTheta₃_anti zero_lt_one hαy
    have hmul : 4 * Real.pi * Real.exp (-Real.pi * u) * Real.jacobiTheta₃ (α * z.im) ≤
        4 * Real.pi * Real.jacobiTheta₃ 1 * Real.exp (-Real.pi * u) := by
      have hpre_nn : 0 ≤ 4 * Real.pi * Real.exp (-Real.pi * u) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hθ hpre_nn
      linarith
    exact hle.trans (hsum ▸ hmul)
  have hu_rpow : u ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * u) ≤ 1 := by
    have h1 : u ^ (3 / 2 : ℝ) ≤ u ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
    have h2 : u ^ (2 : ℝ) = u ^ 2 := Real.rpow_two u
    have h3 : u ^ 2 ≤ Real.exp (Real.pi * u) := by
      have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi * u) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
      norm_num at hexp
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg u, mul_nonneg Real.pi_pos.le (by positivity : 0 ≤ u)]
    have h4 : u ^ (3 / 2 : ℝ) ≤ Real.exp (Real.pi * u) := (h1.trans_eq h2).trans h3
    calc u ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * u)
      _ ≤ Real.exp (Real.pi * u) * Real.exp (-Real.pi * u) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show Real.pi * u + -Real.pi * u = 0 by ring, Real.exp_zero]
  have hy_rpow : z.im ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * u) ≤ α ^ (3 / 2 : ℝ) := by
    have hy_eq : z.im = α * u := by dsimp only [u]; field_simp [hα0.ne']
    rw [hy_eq, Real.mul_rpow hα0.le (by positivity), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu_rpow (by positivity)).trans_eq (mul_one _)
  have hα_rpow : α ^ (-(5 / 2 : ℝ)) * α ^ (3 / 2 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hα0, show -(5 / 2 : ℝ) + 3 / 2 = -1 by norm_num, Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hα
  have hpre_bound : (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * z.im ^ (3 / 2 : ℝ) *
      (4 * Real.pi * Real.jacobiTheta₃ 1 * Real.exp (-Real.pi * u)) ≤
      4 * Real.jacobiTheta₃ 1 := by
    have hrearr : (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * z.im ^ (3 / 2 : ℝ) *
        (4 * Real.pi * Real.jacobiTheta₃ 1 * Real.exp (-Real.pi * u)) =
        (4 * Real.jacobiTheta₃ 1) *
          (α ^ (-(5 / 2 : ℝ)) * (z.im ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * u))) := by
      field_simp [Real.pi_ne_zero]
    rw [hrearr]
    have hprod : α ^ (-(5 / 2 : ℝ)) * (z.im ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * u)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hy_rpow (by positivity)).trans hα_rpow
    exact (mul_le_mul_of_nonneg_left hprod (by linarith [Real.jacobiTheta₃_nonneg 1])).trans_eq
      (mul_one _)
  have hS2_lb : -(4 * Real.pi * Real.jacobiTheta₃ 1 * Real.exp (-Real.pi * u)) ≤
      ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) u :=
    (abs_le.mp hS2_abs).1
  have hsum_lb : -(4 * Real.pi * Real.jacobiTheta₃ 1 * Real.exp (-Real.pi * u)) ≤
      Real.pi * α ^ 2 *
          ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos u ((n : ℝ) * z.re) +
        ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
          deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) u := by
    linarith
  have hmul_lb := mul_le_mul_of_nonneg_left hsum_lb
    (by positivity : 0 ≤ (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * z.im ^ (3 / 2 : ℝ))
  change _ ≤ (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * z.im ^ (3 / 2 : ℝ) *
      (Real.pi * α ^ 2 *
          ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos u ((n : ℝ) * z.re) +
        ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
          deriv (fun t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * z.re)) u)
  linarith

/-- Lower boundedness of $\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ on the vertical boundary ray
$\Gamma$ for every $\alpha \ge 1$. -/
theorem bddBelow_W_borderline_verticalLine {α : ℝ} (hα : 1 ≤ α) :
    BddBelow (W (1 / (2 * Real.pi)) α '' verticalLine) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  let f : ℝ → ℝ := fun y ↦
    W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))
  have hcont : ContinuousOn f (Icc (Real.sqrt 3 / 2) α) :=
    (contDiffOn_W_im (1 / (2 * Real.pi)) hα0 (1 / 2)).continuousOn.mono fun y hy ↦
      lt_of_lt_of_le (by positivity) hy.1
  obtain ⟨m₀, hm₀⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddBelow
  refine ⟨min m₀ (-(4 * Real.jacobiTheta₃ 1)), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rcases le_or_gt w.im α with hle | hgt
  · have hm : f w.im ∈ f '' Icc (Real.sqrt 3 / 2) α :=
      mem_image_of_mem f ⟨((mem_verticalLine_iff w).mp hw).2, hle⟩
    have hw_eq : W (1 / (2 * Real.pi)) α w = f w.im := by
      conv_lhs => rw [eq_ofComplex_half_add_im_of_mem_verticalLine hw]
    exact (min_le_left _ _).trans ((hm₀ hm).trans_eq hw_eq.symm)
  · exact (min_le_right _ _).trans (W_borderline_ge_of_le_im hα hgt.le)

/-- Pointwise reduction to the vertical boundary ray: for every $\alpha \ge 1$ and
$z \in \mathbb{H}$, there exists $w \in \Gamma$ with
$\mathcal{W}_{1/(2\pi)}(\alpha; w) \le \mathcal{W}_{1/(2\pi)}(\alpha; z)$. -/
theorem thm31_pointwise {α : ℝ} (hα : 1 ≤ α) (z : ℍ) :
    ∃ w ∈ verticalLine, W (1 / (2 * Real.pi)) α w ≤ W (1 / (2 * Real.pi)) α z := by
  obtain ⟨g, hg, hz'⟩ := exists_groupG_smul_mem_closure_fdG z
  let w : ℍ := UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + ((g • z).im : ℂ) * Complex.I)
  refine ⟨w, ofComplex_half_add_im_mem_verticalLine
    (im_ge_sqrt_three_div_two_of_mem_closure_fdG hz'), ?_⟩
  have hle := W_borderline_half_add_im_le_of_mem_closure_fdG hα hz'
  rwa [W_groupG_smul (zero_lt_one.trans_le hα) (1 / (2 * Real.pi)) hg z] at hle

/-- Strict pointwise reduction to the vertical boundary ray: for $\alpha > 1$ and
$z \in \mathbb{H}$ whose `groupG`-orbit avoids $\Gamma$, there exists $w \in \Gamma$ with
$\mathcal{W}_{1/(2\pi)}(\alpha; w) < \mathcal{W}_{1/(2\pi)}(\alpha; z)$. -/
theorem thm31_pointwise_strict {α : ℝ} (hα : 1 < α) {z : ℍ}
    (hz : ∀ g ∈ groupG, g • z ∉ verticalLine) :
    ∃ w ∈ verticalLine, W (1 / (2 * Real.pi)) α w < W (1 / (2 * Real.pi)) α z := by
  obtain ⟨g, hg, hz'⟩ := exists_groupG_smul_mem_closure_fdG z
  have him : Real.sqrt 3 / 2 ≤ (g • z).im := im_ge_sqrt_three_div_two_of_mem_closure_fdG hz'
  have hnot : g • z ∉ verticalLine := hz g hg
  have hre_ne : (g • z).re ≠ 1 / 2 := fun hre ↦ hnot ((mem_verticalLine_iff _).mpr ⟨hre, him⟩)
  have hre_lt : (g • z).re < 1 / 2 := lt_of_le_of_ne (closure_fdG_eq ▸ hz').2.2 hre_ne
  let w : ℍ := UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + ((g • z).im : ℂ) * Complex.I)
  refine ⟨w, ofComplex_half_add_im_mem_verticalLine him, ?_⟩
  have hlt := W_borderline_half_add_im_lt_of_mem_closure_fdG hα hz' hre_lt
  rwa [W_groupG_smul (by linarith) (1 / (2 * Real.pi)) hg z] at hlt

/-- Global lower boundedness of $\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ on $\mathbb{H}$ for
every $\alpha \ge 1$. -/
theorem bddBelow_W_borderline_univ {α : ℝ} (hα : 1 ≤ α) :
    BddBelow (W (1 / (2 * Real.pi)) α '' Set.univ) := by
  obtain ⟨M, hM⟩ := bddBelow_W_borderline_verticalLine hα
  refine ⟨M, ?_⟩
  rintro _ ⟨z, -, rfl⟩
  obtain ⟨w, hw, hle⟩ := thm31_pointwise hα z
  exact (hM (mem_image_of_mem _ hw)).trans hle

/-- Lower boundedness of $\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ on
$\overline{\mathcal{D}_{\mathcal{G}}}$ for every $\alpha \ge 1$. -/
theorem bddBelow_W_borderline_closure_fdG {α : ℝ} (hα : 1 ≤ α) :
    BddBelow (W (1 / (2 * Real.pi)) α '' closure fdG) :=
  (bddBelow_W_borderline_univ hα).mono (Set.image_mono (Set.subset_univ _))

/-- Global infimum reduction for $\alpha \ge 1$: the infimum of
$\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ over $\mathbb{H}$ equals its infimum over
$\overline{\mathcal{D}_{\mathcal{G}}}$ and its infimum over the vertical boundary ray $\Gamma$. -/
theorem thm31 {α : ℝ} (hα : 1 ≤ α) :
    sInf (W (1 / (2 * Real.pi)) α '' Set.univ) =
        sInf (W (1 / (2 * Real.pi)) α '' closure fdG) ∧
      sInf (W (1 / (2 * Real.pi)) α '' closure fdG) =
        sInf (W (1 / (2 * Real.pi)) α '' verticalLine) := by
  let f : ℍ → ℝ := W (1 / (2 * Real.pi)) α
  have hne_vert : (f '' verticalLine).Nonempty :=
    ⟨f UpperHalfPlane.hexagonalPoint, mem_image_of_mem f hexagonalPoint_mem_verticalLine⟩
  have hne_cl : (f '' closure fdG).Nonempty :=
    hne_vert.mono (Set.image_mono verticalLine_subset_closure_fdG)
  have hbdd_univ : BddBelow (f '' Set.univ) := bddBelow_W_borderline_univ hα
  have hbdd_cl : BddBelow (f '' closure fdG) := bddBelow_W_borderline_closure_fdG hα
  have hbdd_vert : BddBelow (f '' verticalLine) := bddBelow_W_borderline_verticalLine hα
  have h1 : sInf (f '' Set.univ) ≤ sInf (f '' closure fdG) :=
    csInf_le_csInf hbdd_univ hne_cl (Set.image_mono (Set.subset_univ _))
  have h2 : sInf (f '' closure fdG) ≤ sInf (f '' verticalLine) :=
    csInf_le_csInf hbdd_cl hne_vert (Set.image_mono verticalLine_subset_closure_fdG)
  have h3 : sInf (f '' verticalLine) ≤ sInf (f '' Set.univ) := by
    refine le_csInf ⟨f UpperHalfPlane.hexagonalPoint, mem_image_of_mem f (mem_univ _)⟩ ?_
    rintro _ ⟨z, -, rfl⟩
    obtain ⟨w, hw, hle⟩ := thm31_pointwise hα z
    exact (csInf_le hbdd_vert (mem_image_of_mem f hw)).trans hle
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm h2 (h3.trans h1)⟩

end Papers.arxiv_2302_05042

end
