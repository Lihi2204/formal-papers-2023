module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414v2,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2312_05414.InverseBranchDynamics
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Section 6.1: Univalent Fatou Coordinate on the Right Half-Plane

Formalization of Section 6.1 of Shaosong Liu, *Fisher Zeros and its Critical Behavior for the
Ising Model on Sierpinski Gasket* (`arXiv:2312.05414v2`), under standard Lean axioms.

We prove the asymptotic logarithmic injectivity criterion on right half-planes (Lemma 6.3) and
establish uniform convergence of the approximants
$F_n(x) = h^{\circ n}(x) - 4n + 4\log(x + 4n)$ on $\mathbb{H}_0 = \{\Re(x) > 10\}$ to a
holomorphic, univalent Fatou coordinate $F : \mathbb{H}_0 \to \mathbb{C}$ satisfying the Abel
functional equation $F(h(x)) = F(x) + 4$, the asymptotic bound
$|F(x) - x - 4\log x| \le C \log \Re(x) / \Re(x)$, and preservation of the real axis
(Proposition 6.2).

## Main declarations

- `Papers.arxiv_2312_05414.injOn_of_asymptotic_log`: injectivity on $\{x \mid R < \Re(x)\}$ of
  any function holomorphic on $\mathbb{H}^+$ satisfying
  $|E(x) - x - 4\log x| \le C' \log \Re(x) / \Re(x)$ on $\mathbb{H}_0$ (Lemma 6.3).
- `Papers.arxiv_2312_05414.fatouApprox`: the $n$-th Fatou coordinate approximant
  $F_n(x) = h^{\circ n}(x) - 4n + 4\log(x + 4n)$.
- `Papers.arxiv_2312_05414.fatouCoordF`: the Fatou coordinate
  $F(x) = \lim_{n \to \infty} F_n(x)$ on $\mathbb{H}_0$.
- `Papers.arxiv_2312_05414.tendstoUniformlyOn_fatouApprox`,
  `Papers.arxiv_2312_05414.differentiableOn_fatouCoordF`,
  `Papers.arxiv_2312_05414.fatouCoordF_invBranchH`,
  `Papers.arxiv_2312_05414.fatouCoordF_iterate_invBranchH`,
  `Papers.arxiv_2312_05414.norm_fatouCoordF_sub_bound`,
  `Papers.arxiv_2312_05414.injOn_fatouCoordF`,
  `Papers.arxiv_2312_05414.fatouCoordF_im_eq_zero`: uniform convergence, holomorphicity,
  Abel functional equation (eq. (6.1)), asymptotic bound (eq. (6.2)), univalence on
  $\mathbb{H}_0$, and real-to-real preservation of $F$ (Proposition 6.2).

## Source correspondence

- Lemma 6.3 (eq. (6.3)): `injOn_of_asymptotic_log`.
- Proposition 6.2 (eqs. (6.1)–(6.2)): `fatouApprox`,
  `fatouCoordF`, `tendstoUniformlyOn_fatouApprox`, `tendsto_fatouApprox`,
  `differentiableOn_fatouCoordF`, `fatouCoordF_invBranchH`, `fatouCoordF_iterate_invBranchH`,
  `norm_fatouCoordF_sub_bound`, `injOn_fatouCoordF`, `fatouCoordF_im_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted distinctness qualifier $x_1 \neq x_2$ in
Lemma 6.3.
-/

public section

namespace Papers.arxiv_2312_05414

open Complex Filter Topology Set

/-! ### Helper Estimates for Principal Logarithm and Half-Plane Domains -/

private lemma norm_log_sub_le_of_re_gt {r : ℝ} (hr : 0 < r) (z₁ z₂ : ℂ)
    (hz₁ : r < z₁.re) (hz₂ : r < z₂.re) :
    ‖Complex.log z₂ - Complex.log z₁‖ ≤ (1 / r) * ‖z₂ - z₁‖ := by
  let S : Set ℂ := {w : ℂ | r < w.re}
  have hS_conv : Convex ℝ S := convex_halfSpace_re_gt r
  have hderiv : ∀ w ∈ S, HasDerivWithinAt Complex.log w⁻¹ S w := by
    intro w hw
    have hslit : w ∈ Complex.slitPlane := by
      rw [Complex.slitPlane_eq_union]; exact Or.inl (lt_trans hr hw)
    exact (Complex.hasDerivAt_log hslit).hasDerivWithinAt
  have hbound : ∀ w ∈ S, ‖w⁻¹‖ ≤ 1 / r := by
    intro w hw
    have hw_re : r < w.re := hw
    have hw_norm : r < ‖w‖ := lt_of_lt_of_le hw_re (Complex.re_le_norm w)
    rw [norm_inv, one_div]
    exact inv_anti₀ hr hw_norm.le
  exact hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hz₁ hz₂

private lemma convex_combo_gt {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : r < u) (hv : r < v) : r < a * u + b * v := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]; simp [hv]
  · have h1 : 0 < a * (u - r) := mul_pos ha_pos (by linarith)
    have h2 : 0 ≤ b * (v - r) := mul_nonneg hb (by linarith)
    have h3 : (a + b) * r = r := by rw [hab, one_mul]
    linarith

private lemma real_log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← Real.sq_sqrt ht.le, Real.log_pow]
    norm_num
  linarith

private lemma real_log_div_lt_of_ge {C' R' t : ℝ} (hC' : 0 < C')
    (hR' : 41 + (10 * C') ^ 2 ≤ R') (ht : R' ≤ t) :
    C' * Real.log t / t < 1 / 5 := by
  have ht_pos : 0 < t := by linarith [sq_nonneg (10 * C')]
  have hsq_lt : (10 * C') ^ 2 < t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_gt : 10 * C' < Real.sqrt t := by
    nlinarith [Real.mul_self_sqrt ht_pos.le]
  have hlog_le : Real.log t ≤ 2 * Real.sqrt t := real_log_le_two_sqrt ht_pos
  have hnum : C' * Real.log t < (1 / 5) * t := by
    have hmul1 : C' * Real.log t ≤ 2 * C' * Real.sqrt t := by nlinarith
    have hmul2 : 2 * C' * Real.sqrt t < (1 / 5) * (Real.sqrt t * Real.sqrt t) := by nlinarith
    rw [Real.mul_self_sqrt ht_pos.le] at hmul2
    linarith
  rw [div_lt_iff₀ ht_pos]
  linarith

private lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane := by
  rw [rightHalfPlane_def]; exact isOpen_lt continuous_const Complex.continuous_re

private lemma isOpen_rightHalfPlaneTen : IsOpen rightHalfPlaneTen := by
  rw [rightHalfPlaneTen_def]; exact isOpen_lt continuous_const Complex.continuous_re

private lemma notMem_closedSegmentNegFifteenOne_of_mem_rightHalfPlaneTen {x : ℂ}
    (hx : x ∈ rightHalfPlaneTen) : x ∉ closedSegmentNegFifteenOne := by
  rw [mem_closedSegmentNegFifteenOne]
  intro ⟨_, _, hle⟩
  linarith [mem_rightHalfPlaneTen.mp hx]

/-! ### Lemma 6.3: Asymptotic Logarithmic Injectivity Criterion -/

private lemma injOn_of_asymptotic_log_far {E : ℂ → ℂ} {C' R' : ℝ}
    (hE_bound : ∀ x ∈ rightHalfPlaneTen,
      ‖E x - x - 4 * Complex.log x‖ ≤ C' * Real.log x.re / x.re)
    (hC' : 0 < C') (hR' : 41 + (10 * C') ^ 2 ≤ R') {x₁ x₂ : ℂ}
    (hx₁ : R' + 1 < x₁.re) (hx₂ : R' + 1 < x₂.re) (hdist : 1 ≤ ‖x₁ - x₂‖) :
    E x₁ ≠ E x₂ := by
  have hR'_ge : 41 ≤ R' := by linarith [sq_nonneg (10 * C')]
  have hx₁_ten : x₁ ∈ rightHalfPlaneTen := by rw [mem_rightHalfPlaneTen]; linarith
  have hx₂_ten : x₂ ∈ rightHalfPlaneTen := by rw [mem_rightHalfPlaneTen]; linarith
  have hb₁ : ‖E x₁ - x₁ - 4 * Complex.log x₁‖ < 1 / 5 :=
    lt_of_le_of_lt (hE_bound x₁ hx₁_ten) (real_log_div_lt_of_ge hC' hR' (by linarith))
  have hb₂ : ‖E x₂ - x₂ - 4 * Complex.log x₂‖ < 1 / 5 :=
    lt_of_le_of_lt (hE_bound x₂ hx₂_ten) (real_log_div_lt_of_ge hC' hR' (by linarith))
  have hlog : ‖4 * (Complex.log x₁ - Complex.log x₂)‖ ≤ (2 / 5) * ‖x₁ - x₂‖ := by
    have hdiff := norm_log_sub_le_of_re_gt (by linarith : 0 < R') x₂ x₁
      (by linarith : R' < x₂.re) (by linarith : R' < x₁.re)
    rw [norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    have h4R : 4 * (1 / R') ≤ 2 / 5 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    nlinarith [norm_nonneg (x₁ - x₂)]
  have hid : (x₁ - x₂) = (E x₁ - E x₂) -
      ((E x₁ - x₁ - 4 * Complex.log x₁) - (E x₂ - x₂ - 4 * Complex.log x₂) +
        4 * (Complex.log x₁ - Complex.log x₂)) := by ring
  have htri : ‖x₁ - x₂‖ ≤ ‖E x₁ - E x₂‖ +
      (‖E x₁ - x₁ - 4 * Complex.log x₁‖ + ‖E x₂ - x₂ - 4 * Complex.log x₂‖ +
        ‖4 * (Complex.log x₁ - Complex.log x₂)‖) := by
    calc ‖x₁ - x₂‖
        ≤ ‖E x₁ - E x₂‖ + ‖(E x₁ - x₁ - 4 * Complex.log x₁) -
            (E x₂ - x₂ - 4 * Complex.log x₂) + 4 * (Complex.log x₁ - Complex.log x₂)‖ := by
          conv_lhs => rw [hid]
          exact norm_sub_le _ _
      _ ≤ ‖E x₁ - E x₂‖ + (‖(E x₁ - x₁ - 4 * Complex.log x₁) -
            (E x₂ - x₂ - 4 * Complex.log x₂)‖ + ‖4 * (Complex.log x₁ - Complex.log x₂)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖E x₁ - E x₂‖ + (‖E x₁ - x₁ - 4 * Complex.log x₁‖ +
            ‖E x₂ - x₂ - 4 * Complex.log x₂‖ + ‖4 * (Complex.log x₁ - Complex.log x₂)‖) := by
          gcongr; exact norm_sub_le _ _
  have hpos : 0 < ‖E x₁ - E x₂‖ := by linarith
  intro heq
  rw [heq, sub_self, norm_zero] at hpos
  linarith

private lemma injOn_of_asymptotic_log_near {E : ℂ → ℂ} {C' R' : ℝ}
    (hE_diff : DifferentiableOn ℂ E rightHalfPlane)
    (hE_bound : ∀ x ∈ rightHalfPlaneTen,
      ‖E x - x - 4 * Complex.log x‖ ≤ C' * Real.log x.re / x.re)
    (hC' : 0 < C') (hR' : 41 + (10 * C') ^ 2 ≤ R') {x₁ x₂ : ℂ}
    (hx₁ : R' + 1 < x₁.re) (hx₂ : R' + 1 < x₂.re) (hdist : ‖x₁ - x₂‖ < 1) (hne : x₁ ≠ x₂) :
    E x₁ ≠ E x₂ := by
  have hR'_ge : 41 ≤ R' := by linarith [sq_nonneg (10 * C')]
  let x₀ : ℂ := (x₁ + x₂) / 2
  have hx₀_re : R' + 1 < x₀.re := by
    rw [show x₀ = (x₁ + x₂) / ((2 : ℝ) : ℂ) from (by dsimp [x₀]),
      Complex.div_ofReal_re, add_re]
    linarith
  have hderiv_seg : ∀ x ∈ segment ℝ x₁ x₂, ‖deriv (fun z ↦ E z - z) x‖ ≤ 2 / 5 := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    set x := a • x₁ + b • x₂
    have hx_re : R' + 1 < x.re := by
      have hre : x.re = a * x₁.re + b * x₂.re := by
        simp only [x, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]; exact convex_combo_gt ha hb hab hx₁ hx₂
    have hx_x₀ : ‖x - x₀‖ ≤ 1 / 2 := by
      have heq : x - x₀ = (a - 1 / 2) • (x₁ - x₂) := by
        have hb' : b = 1 - a := by linarith
        simp only [x, x₀, hb', Complex.real_smul]
        push_cast; ring
      rw [heq, norm_smul, Real.norm_eq_abs]
      have habs : |a - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [norm_nonneg (x₁ - x₂)]
    let g : ℂ → ℂ := fun z ↦ E z - z - 4 * Complex.log x₀
    have hball_sub : Metric.closedBall x 1 ⊆ rightHalfPlane := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [mem_rightHalfPlane]
      have hre_diff : x.re - z.re ≤ ‖z - x‖ := by
        have h1 : (x - z).re ≤ ‖x - z‖ := Complex.re_le_norm (x - z)
        rw [norm_sub_rev] at h1; simp only [sub_re] at h1; exact h1
      linarith
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall x 1) :=
      ((hE_diff.mono hball_sub).sub differentiableOn_id).sub (differentiableOn_const _)
    have hg_sphere : ∀ z ∈ Metric.sphere x 1, ‖g z‖ ≤ 2 / 5 := by
      intro z hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hz_re : R' < z.re := by
        have hre_diff : x.re - z.re ≤ ‖z - x‖ := by
          have h1 : (x - z).re ≤ ‖x - z‖ := Complex.re_le_norm (x - z)
          rw [norm_sub_rev] at h1; simp only [sub_re] at h1; exact h1
        linarith
      have hz_ten : z ∈ rightHalfPlaneTen := by rw [mem_rightHalfPlaneTen]; linarith
      have hb₁ : ‖E z - z - 4 * Complex.log z‖ < 1 / 5 :=
        lt_of_le_of_lt (hE_bound z hz_ten) (real_log_div_lt_of_ge hC' hR' hz_re.le)
      have hzx₀ : ‖z - x₀‖ ≤ 2 := by
        calc ‖z - x₀‖ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub z x x₀
          _ ≤ 1 + 1 / 2 := by linarith
          _ ≤ 2 := by norm_num
      have hb₂ : ‖4 * (Complex.log z - Complex.log x₀)‖ < 1 / 5 := by
        have hlog := norm_log_sub_le_of_re_gt (by linarith : 0 < R') x₀ z
          (by linarith : R' < x₀.re) hz_re
        rw [norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
        have h4R : 4 * (1 / R' * 2) < 1 / 5 := by
          have h1 : 4 * (1 / R' * 2) = 8 / R' := by ring
          rw [h1, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        have h4_le : 4 * ‖Complex.log z - Complex.log x₀‖ ≤ 4 * (1 / R' * 2) := by
          have hstep : ‖Complex.log z - Complex.log x₀‖ ≤ 1 / R' * 2 :=
            le_trans hlog (mul_le_mul_of_nonneg_left hzx₀ (by positivity))
          linarith
        linarith
      have hg_eq : g z = (E z - z - 4 * Complex.log z) + 4 * (Complex.log z - Complex.log x₀) := by
        dsimp [g]; ring
      rw [hg_eq]
      exact le_of_lt (lt_of_le_of_lt (norm_add_le _ _) (by linarith))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (hg_diff.mono Metric.closure_ball_subset_closedBall).diffContOnCl hg_sphere
    rw [div_one] at hcauchy
    have hE_at : DifferentiableAt ℂ E x :=
      (hE_diff x (by rw [mem_rightHalfPlane]; linarith)).differentiableAt
        (isOpen_rightHalfPlane.mem_nhds (by rw [mem_rightHalfPlane]; linarith))
    have hderiv_eq : deriv g x = deriv (fun z ↦ E z - z) x := by
      have h1 : HasDerivAt (fun z ↦ E z - z) (deriv E x - 1) x :=
        hE_at.hasDerivAt.sub (hasDerivAt_id x)
      have h2 : HasDerivAt g (deriv E x - 1) x := by
        simpa [g] using h1.sub_const (4 * Complex.log x₀)
      rw [h1.deriv, h2.deriv]
    rwa [← hderiv_eq]
  have hdiff_seg : ∀ x ∈ segment ℝ x₁ x₂,
      HasDerivWithinAt (fun z ↦ E z - z) (deriv (fun z ↦ E z - z) x) (segment ℝ x₁ x₂) x := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hx_re : R' + 1 < (a • x₁ + b • x₂).re := by
      have hre : (a • x₁ + b • x₂).re = a * x₁.re + b * x₂.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]; exact convex_combo_gt ha hb hab hx₁ hx₂
    have hE_at : DifferentiableAt ℂ E (a • x₁ + b • x₂) :=
      (hE_diff _ (by rw [mem_rightHalfPlane]; linarith)).differentiableAt
        (isOpen_rightHalfPlane.mem_nhds (by rw [mem_rightHalfPlane]; linarith))
    exact (hE_at.sub differentiableAt_id).hasDerivAt.hasDerivWithinAt
  have hmv := (convex_segment x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff_seg hderiv_seg (right_mem_segment ℝ x₁ x₂) (left_mem_segment ℝ x₁ x₂)
  have hsub_eq : (E x₁ - x₁) - (E x₂ - x₂) = (E x₁ - E x₂) - (x₁ - x₂) := by ring
  rw [hsub_eq, norm_sub_rev] at hmv
  have htri : ‖x₁ - x₂‖ - ‖E x₁ - E x₂‖ ≤ ‖(x₁ - x₂) - (E x₁ - E x₂)‖ := norm_sub_norm_le _ _
  have hnorm_pos : 0 < ‖x₁ - x₂‖ := norm_sub_pos_iff.mpr hne
  have hE_pos : 0 < ‖E x₁ - E x₂‖ := by linarith
  intro heq
  rw [heq, sub_self, norm_zero] at hE_pos
  linarith

/-- Asymptotic log-perturbation injectivity criterion: if $E$ is holomorphic on $\mathbb{H}^+$
and $|E(x) - x - 4\log x| \le C' \log \Re(x) / \Re(x)$ on $\mathbb{H}_0$ for some $C' > 0$,
then $E$ is injective on $\{x \in \mathbb{C} \mid R < \Re(x)\}$ for some $R \ge 10$
(Lemma 6.3). -/
theorem injOn_of_asymptotic_log {E : ℂ → ℂ} {C' : ℝ}
    (hE_diff : DifferentiableOn ℂ E rightHalfPlane) (hC' : 0 < C')
    (hE_bound : ∀ x ∈ rightHalfPlaneTen,
      ‖E x - x - 4 * Complex.log x‖ ≤ C' * Real.log x.re / x.re) :
    ∃ R : ℝ, 10 ≤ R ∧ Set.InjOn E {x : ℂ | R < x.re} := by
  let R' : ℝ := 41 + (10 * C') ^ 2
  refine ⟨R' + 1, by linarith [sq_nonneg (10 * C')], fun x₁ hx₁ x₂ hx₂ heq ↦ ?_⟩
  by_contra hne
  rcases le_or_gt 1 ‖x₁ - x₂‖ with hfar | hnear
  · exact injOn_of_asymptotic_log_far hE_bound hC' le_rfl hx₁ hx₂ hfar heq
  · exact injOn_of_asymptotic_log_near hE_diff hE_bound hC' le_rfl hx₁ hx₂ hnear hne heq

/-! ### Proposition 6.2: Construction and Properties of the Fatou Coordinate $F$ -/

/-- The $n$-th Fatou coordinate approximant
$F_n(x) = h^{\circ n}(x) - 4n + 4\log(x + 4n)$ on $\mathbb{H}_0$
(Proposition 6.2). -/
@[expose] noncomputable def fatouApprox (n : ℕ) (x : ℂ) : ℂ :=
  invBranchH^[n] x - 4 * (n : ℂ) + 4 * Complex.log (x + 4 * (n : ℂ))

theorem fatouApprox_def (n : ℕ) (x : ℂ) :
    fatouApprox n x = invBranchH^[n] x - 4 * (n : ℂ) + 4 * Complex.log (x + 4 * (n : ℂ)) := rfl

@[simp, grind =]
theorem fatouApprox_apply (n : ℕ) (x : ℂ) :
    fatouApprox n x = invBranchH^[n] x - 4 * (n : ℂ) + 4 * Complex.log (x + 4 * (n : ℂ)) := rfl

/-- The Fatou coordinate $F(x) = \lim_{n \to \infty} (h^{\circ n}(x) - 4n + 4\log(x + 4n))$ on
$\mathbb{H}_0$ (Proposition 6.2). -/
@[expose] noncomputable def fatouCoordF (x : ℂ) : ℂ :=
  limUnder Filter.atTop (fun n ↦ fatouApprox n x)

theorem fatouCoordF_def (x : ℂ) :
    fatouCoordF x = limUnder Filter.atTop (fun n ↦ fatouApprox n x) := rfl

private lemma complex_log_div_of_re_pos' {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.log (v / u) = Complex.log v - Complex.log u := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have harg_le : ∀ w : ℂ, 0 < w.re → |w.arg| < Real.pi / 2 := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rw [Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl hw
  have h1 := abs_lt.mp (harg_le u hu)
  have h2 := abs_lt.mp (harg_le v hv)
  have him_gt : -Real.pi < (Complex.log v - Complex.log u).im := by
    simp only [sub_im, Complex.log_im]; linarith
  have him_le : (Complex.log v - Complex.log u).im ≤ Real.pi := by
    simp only [sub_im, Complex.log_im]; linarith
  rw [← Complex.log_exp him_gt him_le, Complex.exp_sub, Complex.exp_log hv0, Complex.exp_log hu0]

private lemma fatouApprox_sub_eq {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (n : ℕ) :
    fatouApprox n x - x - 4 * Complex.log x =
      invBranchH^[n] x - x - 4 * (n : ℂ) + 4 * Complex.log ((x + 4 * (n : ℂ)) / x) := by
  have hx_pos : 0 < x.re := lt_trans (by norm_num) (mem_rightHalfPlaneTen.mp hx)
  have hxn_pos : 0 < (x + 4 * (n : ℂ)).re := by
    simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [fatouApprox_apply, complex_log_div_of_re_pos' hx_pos hxn_pos]
  ring

private lemma norm_log_add_four_nat_div_le {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (j : ℕ) :
    ‖Complex.log ((x + 4 * (j : ℂ)) / x)‖ ≤ 2 * Real.sqrt (1 + 4 * (j : ℝ)) + 4 := by
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have hx_pos : 0 < x.re := by linarith
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx_pos
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hnorm_ge_one : 1 ≤ ‖(x + 4 * (j : ℂ)) / x‖ := by
    rw [norm_div, one_le_div (norm_pos_iff.mpr hx0)]
    have hsq : ‖x‖ ^ 2 ≤ ‖x + 4 * (j : ℂ)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
        natCast_re, natCast_im]
      norm_num; nlinarith
    nlinarith [norm_nonneg x, norm_nonneg (x + 4 * (j : ℂ))]
  have hnorm_le : ‖(x + 4 * (j : ℂ)) / x‖ ≤ 1 + 4 * (j : ℝ) := by
    have hsplit : (x + 4 * (j : ℂ)) / x = 1 + 4 * (j : ℂ) / x := by
      rw [add_div, div_self hx0]
    rw [hsplit]
    have hdiv_le : ‖4 * (j : ℂ) / x‖ ≤ 4 * (j : ℝ) := by
      rw [norm_div, norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), Complex.norm_natCast]
      calc 4 * (j : ℝ) / ‖x‖ ≤ 4 * (j : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one
              (le_trans (by linarith) (Complex.re_le_norm x))
        _ = 4 * (j : ℝ) := div_one _
    calc ‖1 + 4 * (j : ℂ) / x‖ ≤ ‖(1 : ℂ)‖ + ‖4 * (j : ℂ) / x‖ := norm_add_le _ _
      _ ≤ 1 + 4 * (j : ℝ) := by rw [norm_one]; linarith
  have hre_bound :
      |(Complex.log ((x + 4 * (j : ℂ)) / x)).re| ≤ 2 * Real.sqrt (1 + 4 * (j : ℝ)) := by
    rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg hnorm_ge_one)]
    exact le_trans (Real.log_le_log (by linarith) hnorm_le)
      (real_log_le_two_sqrt (by linarith))
  have him_bound : |(Complex.log ((x + 4 * (j : ℂ)) / x)).im| ≤ 4 := by
    rw [Complex.log_im]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    exact le_trans (Complex.abs_arg_le_pi _) hpi.le
  calc ‖Complex.log ((x + 4 * (j : ℂ)) / x)‖
      ≤ |(Complex.log ((x + 4 * (j : ℂ)) / x)).re| +
          |(Complex.log ((x + 4 * (j : ℂ)) / x)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * Real.sqrt (1 + 4 * (j : ℝ)) + 4 := by linarith

private lemma norm_fatouApprox_sub_le_of_le {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ rightHalfPlaneTen, ∀ n : ℕ, 1 ≤ n →
      ‖invBranchH^[n] x - x - 4 * (n : ℂ) + 4 * Complex.log ((x + 4 * (n : ℂ)) / x)‖ <
        C * Real.log x.re / x.re)
    {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    ‖fatouApprox k x - fatouApprox j x‖ ≤
      (2 * C) / Real.sqrt (3 * (j : ℝ)) +
        8 * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · rw [sub_self, norm_zero]
    positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    set m' := m + 1
    have hm'_pos : 1 ≤ m' := by omega
    set y : ℂ := invBranchH^[j] x
    have hy : y ∈ rightHalfPlaneTen := iterate_invBranchH_mem_rightHalfPlaneTen hx j
    have hy_re : x.re + 3 * (j : ℝ) < y.re := re_iterate_invBranchH_gt hx hj
    have hy_gt10 : 10 < y.re := mem_rightHalfPlaneTen.mp hy
    have hy_pos : 0 < y.re := by linarith
    have hym'_pos : 0 < (y + 4 * (m' : ℂ)).re := by
      simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
      linarith [Nat.cast_nonneg (α := ℝ) m']
    have hiter_eq : invBranchH^[j + m'] x = invBranchH^[m'] y := by
      rw [add_comm, Function.iterate_add_apply]
    have hsplit : fatouApprox (j + m') x - fatouApprox j x =
        (invBranchH^[m'] y - y - 4 * (m' : ℂ) + 4 * Complex.log ((y + 4 * (m' : ℂ)) / y)) +
          4 * ((Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) -
                Complex.log (y + 4 * (m' : ℂ))) -
               (Complex.log (x + 4 * (j : ℂ)) - Complex.log y)) := by
      simp only [fatouApprox_apply, hiter_eq]
      rw [complex_log_div_of_re_pos' hy_pos hym'_pos]
      push_cast; ring
    have hp1 : ‖invBranchH^[m'] y - y - 4 * (m' : ℂ) +
        4 * Complex.log ((y + 4 * (m' : ℂ)) / y)‖ ≤ (2 * C) / Real.sqrt (3 * (j : ℝ)) := by
      have hb := hbound y hy m' hm'_pos
      have hlog := real_log_le_two_sqrt hy_pos
      have hsqrt_y : Real.sqrt (3 * (j : ℝ)) ≤ Real.sqrt y.re :=
        Real.sqrt_le_sqrt (by linarith [mem_rightHalfPlaneTen.mp hx])
      have hdiv_y : C * Real.log y.re / y.re ≤ (2 * C) / Real.sqrt y.re := by
        rw [div_le_div_iff₀ hy_pos (Real.sqrt_pos.mpr hy_pos)]
        have hmul : C * Real.log y.re * Real.sqrt y.re ≤
            2 * C * (Real.sqrt y.re * Real.sqrt y.re) := by
          have h1 : C * Real.log y.re ≤ 2 * C * Real.sqrt y.re := by nlinarith
          have h2 : 0 ≤ Real.sqrt y.re := Real.sqrt_nonneg y.re
          calc C * Real.log y.re * Real.sqrt y.re
              ≤ (2 * C * Real.sqrt y.re) * Real.sqrt y.re := mul_le_mul_of_nonneg_right h1 h2
            _ = 2 * C * (Real.sqrt y.re * Real.sqrt y.re) := by ring
        rwa [Real.mul_self_sqrt hy_pos.le] at hmul
      have hdiv_j : (2 * C) / Real.sqrt y.re ≤ (2 * C) / Real.sqrt (3 * (j : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_y
      linarith
    have hy_sub_bound : ‖y - (x + 4 * (j : ℂ))‖ ≤ 8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C := by
      have hbj := hbound x hx j hj
      have hlogj := norm_log_add_four_nat_div_le hx j
      have hCx : C * Real.log x.re / x.re ≤ C := by
        have hx10 : 10 < x.re := mem_rightHalfPlaneTen.mp hx
        have h1 : Real.log x.re ≤ x.re := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x.re)]
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have htri : ‖y - (x + 4 * (j : ℂ))‖ ≤
          ‖invBranchH^[j] x - x - 4 * (j : ℂ) + 4 * Complex.log ((x + 4 * (j : ℂ)) / x)‖ +
            4 * ‖Complex.log ((x + 4 * (j : ℂ)) / x)‖ := by
        have heq : y - (x + 4 * (j : ℂ)) =
            (invBranchH^[j] x - x - 4 * (j : ℂ) + 4 * Complex.log ((x + 4 * (j : ℂ)) / x)) -
              4 * Complex.log ((x + 4 * (j : ℂ)) / x) := by dsimp [y]; ring
        calc ‖y - (x + 4 * (j : ℂ))‖
            = ‖(invBranchH^[j] x - x - 4 * (j : ℂ) + 4 * Complex.log ((x + 4 * (j : ℂ)) / x)) -
                4 * Complex.log ((x + 4 * (j : ℂ)) / x)‖ := by rw [heq]
          _ ≤ ‖invBranchH^[j] x - x - 4 * (j : ℂ) + 4 * Complex.log ((x + 4 * (j : ℂ)) / x)‖ +
                ‖4 * Complex.log ((x + 4 * (j : ℂ)) / x)‖ := norm_sub_le _ _
          _ = ‖invBranchH^[j] x - x - 4 * (j : ℂ) + 4 * Complex.log ((x + 4 * (j : ℂ)) / x)‖ +
                4 * ‖Complex.log ((x + 4 * (j : ℂ)) / x)‖ := by
              rw [norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                Real.norm_of_nonneg (by norm_num)]
      linarith
    have hx_j_re : 3 * (j : ℝ) < (x + 4 * (j : ℂ)).re := by
      simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
      linarith [mem_rightHalfPlaneTen.mp hx]
    have hy_j_re : 3 * (j : ℝ) < y.re := by linarith [mem_rightHalfPlaneTen.mp hx]
    have hlog1 : ‖Complex.log (x + 4 * (j : ℂ)) - Complex.log y‖ ≤
        (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by
      have h1 := norm_log_sub_le_of_re_gt (by positivity : 0 < 3 * (j : ℝ)) y (x + 4 * (j : ℂ))
        hy_j_re hx_j_re
      calc ‖Complex.log (x + 4 * (j : ℂ)) - Complex.log y‖
          ≤ 1 / (3 * (j : ℝ)) * ‖(x + 4 * (j : ℂ)) - y‖ := h1
        _ = 1 / (3 * (j : ℝ)) * ‖y - (x + 4 * (j : ℂ))‖ := by rw [norm_sub_rev]
        _ ≤ 1 / (3 * (j : ℝ)) * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) := by gcongr
        _ = (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by ring
    have hlog2 : ‖Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) -
        Complex.log (y + 4 * (m' : ℂ))‖ ≤
        (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by
      have hxm_re : 3 * (j : ℝ) < (x + 4 * ((j + m' : ℕ) : ℂ)).re := by
        simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
        linarith [mem_rightHalfPlaneTen.mp hx, Nat.cast_nonneg (α := ℝ) m']
      have hym_re : 3 * (j : ℝ) < (y + 4 * (m' : ℂ)).re := by
        simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
        linarith [Nat.cast_nonneg (α := ℝ) m']
      have h1 := norm_log_sub_le_of_re_gt (by positivity : 0 < 3 * (j : ℝ))
        (y + 4 * (m' : ℂ)) (x + 4 * ((j + m' : ℕ) : ℂ)) hym_re hxm_re
      have hdiff_eq : (x + 4 * ((j + m' : ℕ) : ℂ)) - (y + 4 * (m' : ℂ)) =
          -(y - (x + 4 * (j : ℂ))) := by push_cast; ring
      rw [hdiff_eq, norm_neg] at h1
      calc ‖Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) - Complex.log (y + 4 * (m' : ℂ))‖
          ≤ 1 / (3 * (j : ℝ)) * ‖y - (x + 4 * (j : ℂ))‖ := h1
        _ ≤ 1 / (3 * (j : ℝ)) * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) := by gcongr
        _ = (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by ring
    have hp2 : ‖4 * ((Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) -
          Complex.log (y + 4 * (m' : ℂ))) -
         (Complex.log (x + 4 * (j : ℂ)) - Complex.log y))‖ ≤
        8 * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by
      rw [norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      calc 4 * ‖(Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) - Complex.log (y + 4 * (m' : ℂ))) -
              (Complex.log (x + 4 * (j : ℂ)) - Complex.log y)‖
          ≤ 4 * (‖Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) - Complex.log (y + 4 * (m' : ℂ))‖ +
              ‖Complex.log (x + 4 * (j : ℂ)) - Complex.log y‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ 4 * ((8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) +
              (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ))) := by linarith
        _ = 8 * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by ring
    rw [show j + m + 1 = j + m' by dsimp [m']; ring, hsplit]
    calc ‖(invBranchH^[m'] y - y - 4 * (m' : ℂ) + 4 * Complex.log ((y + 4 * (m' : ℂ)) / y)) +
            4 * ((Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) - Complex.log (y + 4 * (m' : ℂ))) -
                 (Complex.log (x + 4 * (j : ℂ)) - Complex.log y))‖
        ≤ ‖invBranchH^[m'] y - y - 4 * (m' : ℂ) + 4 * Complex.log ((y + 4 * (m' : ℂ)) / y)‖ +
            ‖4 * ((Complex.log (x + 4 * ((j + m' : ℕ) : ℂ)) - Complex.log (y + 4 * (m' : ℂ))) -
                  (Complex.log (x + 4 * (j : ℂ)) - Complex.log y))‖ := norm_add_le _ _
      _ ≤ (2 * C) / Real.sqrt (3 * (j : ℝ)) +
            8 * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by linarith

private lemma tendsto_cauchy_bound_zero {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun j : ℕ ↦
        (2 * C) / Real.sqrt (3 * (j : ℝ)) +
          8 * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsqrt : Filter.Tendsto (fun j : ℕ ↦ Real.sqrt (1 / (j : ℝ))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h1
  have hterm1 : Filter.Tendsto (fun j : ℕ ↦ (2 * C) / Real.sqrt (3 * (j : ℝ)))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun j : ℕ ↦ (2 * C / Real.sqrt 3) * Real.sqrt (1 / (j : ℝ)))
        Filter.atTop (nhds 0) := by simpa using hsqrt.const_mul (2 * C / Real.sqrt 3)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hj_s : Real.sqrt (j : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hj_pos
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [h3, hj_s]
  have hterm2 : Filter.Tendsto
      (fun j : ℕ ↦ 8 * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsub1 : Filter.Tendsto (fun j : ℕ ↦ (64 * Real.sqrt 5 / 3) * Real.sqrt (1 / (j : ℝ)))
        Filter.atTop (nhds 0) := by simpa using hsqrt.const_mul (64 * Real.sqrt 5 / 3)
    have hsub2 : Filter.Tendsto (fun j : ℕ ↦ (8 * (16 + C) / 3) * ((1 : ℝ) / (j : ℝ)))
        Filter.atTop (nhds 0) := by simpa using h1.const_mul (8 * (16 + C) / 3)
    have hsum : Filter.Tendsto
        (fun j : ℕ ↦ (64 * Real.sqrt 5 / 3) * Real.sqrt (1 / (j : ℝ)) +
          (8 * (16 + C) / 3) * ((1 : ℝ) / (j : ℝ)))
        Filter.atTop (nhds 0) := by simpa using hsub1.add hsub2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hsqrt5 : Real.sqrt (1 + 4 * (j : ℝ)) ≤ Real.sqrt 5 * Real.sqrt (j : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsqrt_rel : Real.sqrt (j : ℝ) / (j : ℝ) = Real.sqrt (1 / (j : ℝ)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        div_eq_div_iff hj_pos.ne' (Real.sqrt_ne_zero'.mpr hj_pos),
        one_mul, Real.mul_self_sqrt hj_pos.le]
    calc 8 * (8 * Real.sqrt (1 + 4 * (j : ℝ)) + 16 + C) / (3 * (j : ℝ))
        ≤ 8 * (8 * (Real.sqrt 5 * Real.sqrt (j : ℝ)) + 16 + C) / (3 * (j : ℝ)) := by gcongr
      _ = (64 * Real.sqrt 5 / 3) * (Real.sqrt (j : ℝ) / (j : ℝ)) +
            (8 * (16 + C) / 3) * ((1 : ℝ) / (j : ℝ)) := by ring
      _ = (64 * Real.sqrt 5 / 3) * Real.sqrt (1 / (j : ℝ)) +
            (8 * (16 + C) / 3) * ((1 : ℝ) / (j : ℝ)) := by rw [hsqrt_rel]
  simpa using hterm1.add hterm2

private lemma uniformCauchySeqOn_fatouApprox :
    UniformCauchySeqOn fatouApprox Filter.atTop rightHalfPlaneTen := by
  obtain ⟨C, hC, hbound⟩ := exists_const_iterate_invBranchH_bound
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hlim := tendsto_cauchy_bound_zero hC
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₀, hN₀⟩ := hlim ε hε
  refine ⟨max N₀ 1, fun j hj k hk x hx ↦ ?_⟩
  rw [dist_eq_norm]
  have hj1 : 1 ≤ j := le_trans (le_max_right N₀ 1) hj
  have hk1 : 1 ≤ k := le_trans (le_max_right N₀ 1) hk
  rcases le_total j k with hjk | hkj
  · rw [norm_sub_rev]
    have hb := norm_fatouApprox_sub_le_of_le hC hbound hx hj1 hjk
    have hN := hN₀ j (le_trans (le_max_left N₀ 1) hj)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    linarith
  · have hb := norm_fatouApprox_sub_le_of_le hC hbound hx hk1 hkj
    have hN := hN₀ k (le_trans (le_max_left N₀ 1) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    linarith

/-- Pointwise convergence $F_n(x) \to F(x)$ as $n \to \infty$ for $x \in \mathbb{H}_0$
(Proposition 6.2). -/
theorem tendsto_fatouApprox {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    Filter.Tendsto (fun n ↦ fatouApprox n x) Filter.atTop (nhds (fatouCoordF x)) :=
  (uniformCauchySeqOn_fatouApprox.cauchySeq hx).tendsto_limUnder

/-- The sequence $F_n(x) = h^{\circ n}(x) - 4n + 4\log(x + 4n)$ converges uniformly on
$\mathbb{H}_0$ to $F(x)$ as $n \to \infty$ (Proposition 6.2). -/
theorem tendstoUniformlyOn_fatouApprox :
    TendstoUniformlyOn fatouApprox fatouCoordF Filter.atTop rightHalfPlaneTen :=
  uniformCauchySeqOn_fatouApprox.tendstoUniformlyOn_of_tendsto fun _ hx ↦ tendsto_fatouApprox hx

private lemma differentiableOn_iterate_invBranchH (n : ℕ) :
    DifferentiableOn ℂ (invBranchH^[n]) rightHalfPlaneTen := by
  induction n with
  | zero => simpa using differentiableOn_id
  | succ k ih =>
      have heq : invBranchH^[k + 1] = fun x ↦ invBranchH (invBranchH^[k] x) := by
        ext x; exact Function.iterate_succ_apply' invBranchH k x
      rw [heq]
      exact differentiableOn_invBranchH.comp ih fun x hx ↦
        notMem_closedSegmentNegFifteenOne_of_mem_rightHalfPlaneTen
          (iterate_invBranchH_mem_rightHalfPlaneTen hx k)

private lemma differentiableOn_fatouApprox (n : ℕ) :
    DifferentiableOn ℂ (fatouApprox n) rightHalfPlaneTen := by
  have hlog : DifferentiableOn ℂ (fun x : ℂ ↦ Complex.log (x + 4 * (n : ℂ)))
      rightHalfPlaneTen := by
    intro x hx
    have hre : 0 < (x + 4 * (n : ℂ)).re := by
      simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
      linarith [mem_rightHalfPlaneTen.mp hx, Nat.cast_nonneg (α := ℝ) n]
    have hslit : x + 4 * (n : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.slitPlane_eq_union]; exact Or.inl hre
    have hadd : DifferentiableAt ℂ (fun z : ℂ ↦ z + 4 * (n : ℂ)) x :=
      differentiableAt_id.add (differentiableAt_const _)
    exact ((Complex.hasDerivAt_log hslit).differentiableAt.comp x hadd).differentiableWithinAt
  intro x hx
  exact (((differentiableOn_iterate_invBranchH n x hx).sub
    (differentiableWithinAt_const _)).add ((hlog x hx).const_mul 4))

/-- The Fatou coordinate $F$ is complex-differentiable on $\mathbb{H}_0$
(Proposition 6.2). -/
theorem differentiableOn_fatouCoordF : DifferentiableOn ℂ fatouCoordF rightHalfPlaneTen :=
  tendstoUniformlyOn_fatouApprox.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall differentiableOn_fatouApprox) isOpen_rightHalfPlaneTen

/-- The Abel functional equation $F(h(x)) = F(x) + 4$ for $x \in \mathbb{H}_0$
(Proposition 6.2, eq. (6.1)). -/
theorem fatouCoordF_invBranchH {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    fatouCoordF (invBranchH x) = fatouCoordF x + 4 := by
  have hhx : invBranchH x ∈ rightHalfPlaneTen := by
    simpa using iterate_invBranchH_mem_rightHalfPlaneTen hx 1
  have hlim1 : Filter.Tendsto (fun n ↦ fatouApprox n (invBranchH x))
      Filter.atTop (nhds (fatouCoordF (invBranchH x))) := tendsto_fatouApprox hhx
  have hlim2 : Filter.Tendsto (fun n ↦ fatouApprox (n + 1) x + 4)
      Filter.atTop (nhds (fatouCoordF x + 4)) :=
    ((tendsto_fatouApprox hx).comp (tendsto_add_atTop_nat 1)).add tendsto_const_nhds
  have hdiff_zero : Filter.Tendsto
      (fun n ↦ fatouApprox n (invBranchH x) - (fatouApprox (n + 1) x + 4))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ n : ℕ, ‖fatouApprox n (invBranchH x) - (fatouApprox (n + 1) x + 4)‖ ≤
        4 * ‖invBranchH x - x - 4‖ / (10 + 4 * (n : ℝ)) := by
      intro n
      have heq : fatouApprox n (invBranchH x) - (fatouApprox (n + 1) x + 4) =
          4 * (Complex.log (invBranchH x + 4 * (n : ℂ)) -
            Complex.log (x + 4 * ((n + 1 : ℕ) : ℂ))) := by
        simp only [fatouApprox_apply, ← Function.iterate_succ_apply invBranchH n]
        push_cast; ring
      have hre1 : 10 + 4 * (n : ℝ) < (invBranchH x + 4 * (n : ℂ)).re := by
        simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
        linarith [mem_rightHalfPlaneTen.mp hhx]
      have hre2 : 10 + 4 * (n : ℝ) < (x + 4 * ((n + 1 : ℕ) : ℂ)).re := by
        simp only [add_re, mul_re, natCast_re, natCast_im]; norm_num
        linarith [mem_rightHalfPlaneTen.mp hx]
      have hlog := norm_log_sub_le_of_re_gt (r := 10 + 4 * (n : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (x + 4 * ((n + 1 : ℕ) : ℂ))
        (invBranchH x + 4 * (n : ℂ)) hre2 hre1
      have hdiff_arg : (invBranchH x + 4 * (n : ℂ)) - (x + 4 * ((n + 1 : ℕ) : ℂ)) =
          invBranchH x - x - 4 := by push_cast; ring
      rw [heq, norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      rw [hdiff_arg] at hlog
      calc 4 * ‖Complex.log (invBranchH x + 4 * (n : ℂ)) -
              Complex.log (x + 4 * ((n + 1 : ℕ) : ℂ))‖
          ≤ 4 * (1 / (10 + 4 * (n : ℝ)) * ‖invBranchH x - x - 4‖) := by gcongr
        _ = 4 * ‖invBranchH x - x - 4‖ / (10 + 4 * (n : ℝ)) := by ring
    have hupper : Filter.Tendsto (fun n : ℕ ↦ 4 * ‖invBranchH x - x - 4‖ / (10 + 4 * (n : ℝ)))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_const_nhds.add_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hupper
  have hlim1' : Filter.Tendsto (fun n ↦ fatouApprox n (invBranchH x))
      Filter.atTop (nhds (fatouCoordF x + 4)) := by
    have hadd := hdiff_zero.add hlim2
    simpa [sub_add_cancel] using hadd
  exact tendsto_nhds_unique hlim1 hlim1'

/-- Iterated Abel functional equation $F(h^{\circ k}(x)) = F(x) + 4k$ for $x \in \mathbb{H}_0$
and $k \in \mathbb{N}$ (Proposition 6.2). -/
theorem fatouCoordF_iterate_invBranchH {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (k : ℕ) :
    fatouCoordF (invBranchH^[k] x) = fatouCoordF x + 4 * (k : ℂ) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply',
        fatouCoordF_invBranchH (iterate_invBranchH_mem_rightHalfPlaneTen hx m), ih]
      push_cast; ring

/-- Asymptotic logarithmic bound $|F(x) - x - 4\log x| \le C \log \Re(x) / \Re(x)$ on
$\mathbb{H}_0$ (Proposition 6.2, eq. (6.2)). -/
theorem norm_fatouCoordF_sub_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ rightHalfPlaneTen,
      ‖fatouCoordF x - x - 4 * Complex.log x‖ ≤ C * Real.log x.re / x.re := by
  obtain ⟨C, hC, hbound⟩ := exists_const_iterate_invBranchH_bound
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hlim : Filter.Tendsto (fun n ↦ ‖fatouApprox n x - x - 4 * Complex.log x‖)
      Filter.atTop (nhds ‖fatouCoordF x - x - 4 * Complex.log x‖) :=
    (((tendsto_fatouApprox hx).sub tendsto_const_nhds).sub tendsto_const_nhds).norm
  refine le_of_tendsto' hlim fun n ↦ ?_
  rw [fatouApprox_sub_eq hx n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, add_zero, sub_self,
      div_self (show x ≠ 0 by intro h; simp [h] at hx; linarith), Complex.log_one, norm_zero]
    have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
    have hlog_pos : 0 < Real.log x.re := Real.log_pos (by linarith)
    positivity
  · exact (hbound x hx n hn).le

/-- Univalence (injectivity) of the Fatou coordinate $F$ on $\mathbb{H}_0$
(Proposition 6.2). -/
theorem injOn_fatouCoordF : Set.InjOn fatouCoordF rightHalfPlaneTen := by
  obtain ⟨C, hC, hF_bound⟩ := norm_fatouCoordF_sub_bound
  let E : ℂ → ℂ := fun z ↦ fatouCoordF (z + 10) - 10
  have hE_diff : DifferentiableOn ℂ E rightHalfPlane := by
    have hshift : MapsTo (fun z : ℂ ↦ z + 10) rightHalfPlane rightHalfPlaneTen := by
      intro z hz; rw [mem_rightHalfPlaneTen, add_re]; norm_num; linarith [mem_rightHalfPlane.mp hz]
    have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ fatouCoordF (z + 10)) rightHalfPlane :=
      differentiableOn_fatouCoordF.comp (differentiableOn_id.add (differentiableOn_const 10)) hshift
    exact hcomp.sub (differentiableOn_const 10)
  have hE_bound : ∀ z ∈ rightHalfPlaneTen,
      ‖E z - z - 4 * Complex.log z‖ ≤ (2 * C + 40) * Real.log z.re / z.re := by
    intro z hz
    have hz_re : 10 < z.re := mem_rightHalfPlaneTen.mp hz
    have hz10 : z + 10 ∈ rightHalfPlaneTen := by
      rw [mem_rightHalfPlaneTen, add_re]; norm_num; linarith
    have hb1 : ‖fatouCoordF (z + 10) - (z + 10) - 4 * Complex.log (z + 10)‖ ≤
        (2 * C) * Real.log z.re / z.re := by
      have h1 := hF_bound (z + 10) hz10
      have hre10 : (z + 10).re = z.re + 10 := by simp
      rw [hre10] at h1
      have hlog_sq : Real.log (z.re + 10) < 2 * Real.log z.re := by
        calc Real.log (z.re + 10) < Real.log (z.re ^ 2) :=
              Real.log_lt_log (by linarith) (by nlinarith)
          _ = 2 * Real.log z.re := by rw [Real.log_pow]; norm_num
      have hdiv : C * Real.log (z.re + 10) / (z.re + 10) ≤ (2 * C) * Real.log z.re / z.re := by
        calc C * Real.log (z.re + 10) / (z.re + 10)
            ≤ (2 * C) * Real.log z.re / (z.re + 10) :=
              div_le_div_of_nonneg_right (by nlinarith) (by linarith)
          _ ≤ (2 * C) * Real.log z.re / z.re :=
              div_le_div_of_nonneg_left (mul_nonneg (by positivity)
                (Real.log_pos (by linarith)).le) (by linarith) (by linarith)
      linarith
    have hb2 : ‖4 * (Complex.log (z + 10) - Complex.log z)‖ ≤ 40 * Real.log z.re / z.re := by
      have hlog := norm_log_sub_le_of_re_gt (r := z.re / 2) (by linarith) z (z + 10)
        (by linarith) (by simp; linarith)
      have hten : ‖(z + 10) - z‖ = 10 := by
        rw [show (z + 10) - z = ((10 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      rw [hten] at hlog
      rw [norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      have hlog_gt2 : 2 < Real.log z.re := by
        have h10 : 2 < Real.log 10 := by
          have hq : Real.exp (1 / 4) < 4 / 3 := by
            have hneg : 3 / 4 < Real.exp (-(1 / 4 : ℝ)) := by
              linarith [Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)]
            rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg
            linarith
          have hexp2 : Real.exp 2 < 10 := by
            have hpow : Real.exp (1 / 4) ^ 8 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
            have hlt8 : Real.exp (1 / 4) ^ 8 < (4 / 3 : ℝ) ^ 8 :=
              pow_lt_pow_left₀ hq (Real.exp_pos _).le (by norm_num)
            linarith [show (4 / 3 : ℝ) ^ 8 < 10 by norm_num]
          rw [← Real.log_exp 2]
          exact Real.log_lt_log (Real.exp_pos 2) hexp2
        linarith [Real.log_lt_log (by norm_num) hz_re]
      calc 4 * ‖Complex.log (z + 10) - Complex.log z‖
          ≤ 4 * (1 / (z.re / 2) * 10) := by gcongr
        _ = 80 / z.re := by ring
        _ ≤ 40 * Real.log z.re / z.re :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hid : E z - z - 4 * Complex.log z =
        (fatouCoordF (z + 10) - (z + 10) - 4 * Complex.log (z + 10)) +
          4 * (Complex.log (z + 10) - Complex.log z) := by
      dsimp [E]; ring
    rw [hid]
    calc ‖(fatouCoordF (z + 10) - (z + 10) - 4 * Complex.log (z + 10)) +
            4 * (Complex.log (z + 10) - Complex.log z)‖
        ≤ ‖fatouCoordF (z + 10) - (z + 10) - 4 * Complex.log (z + 10)‖ +
            ‖4 * (Complex.log (z + 10) - Complex.log z)‖ := norm_add_le _ _
      _ ≤ (2 * C) * Real.log z.re / z.re + 40 * Real.log z.re / z.re := by linarith
      _ = (2 * C + 40) * Real.log z.re / z.re := by ring
  obtain ⟨R, hR10, hE_inj⟩ := injOn_of_asymptotic_log hE_diff (by positivity) hE_bound
  intro x₁ hx₁ x₂ hx₂ heq
  let k : ℕ := Nat.ceil ((R + 10) / 3) + 1
  have hk1 : 1 ≤ k := by omega
  have hk_bound : R + 10 < 3 * (k : ℝ) := by
    have h1 : (R + 10) / 3 ≤ (Nat.ceil ((R + 10) / 3) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((R + 10) / 3) : ℝ) + 1 = (k : ℝ) := by simp [k]
    linarith
  have hy₁_re : R + 10 < (invBranchH^[k] x₁).re := by
    linarith [re_iterate_invBranchH_gt hx₁ hk1, mem_rightHalfPlaneTen.mp hx₁]
  have hy₂_re : R + 10 < (invBranchH^[k] x₂).re := by
    linarith [re_iterate_invBranchH_gt hx₂ hk1, mem_rightHalfPlaneTen.mp hx₂]
  have hFy_eq : fatouCoordF (invBranchH^[k] x₁) = fatouCoordF (invBranchH^[k] x₂) := by
    rw [fatouCoordF_iterate_invBranchH hx₁ k, fatouCoordF_iterate_invBranchH hx₂ k, heq]
  have hEy_eq : E (invBranchH^[k] x₁ - 10) = E (invBranchH^[k] x₂ - 10) := by
    dsimp [E]
    have hsub1 : invBranchH^[k] x₁ - 10 + 10 = invBranchH^[k] x₁ := sub_add_cancel _ _
    have hsub2 : invBranchH^[k] x₂ - 10 + 10 = invBranchH^[k] x₂ := sub_add_cancel _ _
    rw [hsub1, hsub2]
    exact congr_arg (fun w ↦ w - 10) hFy_eq
  have hy_sub_eq : invBranchH^[k] x₁ - 10 = invBranchH^[k] x₂ - 10 :=
    hE_inj (by simp; linarith) (by simp; linarith) hEy_eq
  have hy_eq : invBranchH^[k] x₁ = invBranchH^[k] x₂ := sub_left_injective hy_sub_eq
  revert hy_eq
  generalize k = n
  intro hy_eq
  induction n with
  | zero => simpa using hy_eq
  | succ m ih =>
      apply ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hy_eq
      have hm1 : invBranchH^[m] x₁ ∉ closedSegmentNegFifteenOne :=
        notMem_closedSegmentNegFifteenOne_of_mem_rightHalfPlaneTen
          (iterate_invBranchH_mem_rightHalfPlaneTen hx₁ m)
      have hm2 : invBranchH^[m] x₂ ∉ closedSegmentNegFifteenOne :=
        notMem_closedSegmentNegFifteenOne_of_mem_rightHalfPlaneTen
          (iterate_invBranchH_mem_rightHalfPlaneTen hx₂ m)
      calc invBranchH^[m] x₁ = ratF (invBranchH (invBranchH^[m] x₁)) := (ratF_invBranchH hm1).symm
        _ = ratF (invBranchH (invBranchH^[m] x₂)) := by rw [hy_eq]
        _ = invBranchH^[m] x₂ := ratF_invBranchH hm2

private lemma invBranchH_im_eq_zero {y : ℂ} (hy : y ∈ rightHalfPlaneTen) (him : y.im = 0) :
    (invBranchH y).im = 0 := by
  have hy_eq : y = (y.re : ℂ) := Complex.ext rfl him
  have hy_re : 10 < y.re := mem_rightHalfPlaneTen.mp hy
  have ha_pos : 0 < 1 - 64 / (y.re + 7) ^ 2 := by
    have hlt : 64 / (y.re + 7) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have ha_eq : quadDiscrA y = ((1 - 64 / (y.re + 7) ^ 2 : ℝ) : ℂ) := by
    rw [quadDiscrA_def]; nth_rw 1 [hy_eq]; push_cast; ring
  have hs_eq : principalSqrt (quadDiscrA y) =
      (Real.sqrt (1 - 64 / (y.re + 7) ^ 2) : ℂ) := by
    rw [ha_eq, principalSqrt_ofReal_nonneg ha_pos]
  rw [invBranchH_def, hs_eq]
  nth_rw 1 2 [hy_eq]
  simp

private lemma iterate_invBranchH_im_eq_zero {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (him : x.im = 0)
    (n : ℕ) : (invBranchH^[n] x).im = 0 := by
  induction n with
  | zero => simpa using him
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact invBranchH_im_eq_zero (iterate_invBranchH_mem_rightHalfPlaneTen hx k) ih

/-- The Fatou coordinate $F$ maps real numbers in $\mathbb{H}_0$ to real numbers:
$\Im(x) = 0 \implies \Im(F(x)) = 0$ (Proposition 6.2). -/
theorem fatouCoordF_im_eq_zero {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (him : x.im = 0) :
    (fatouCoordF x).im = 0 := by
  have hlim : Filter.Tendsto (fun n ↦ (fatouApprox n x).im)
      Filter.atTop (nhds (fatouCoordF x).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (tendsto_fatouApprox hx)
  have hzero : ∀ n : ℕ, (fatouApprox n x).im = 0 := by
    intro n
    have hxn_re : 0 < x.re + 4 * (n : ℝ) := by
      linarith [mem_rightHalfPlaneTen.mp hx, Nat.cast_nonneg (α := ℝ) n]
    have hxn_eq : x + 4 * (n : ℂ) = ((x.re + 4 * (n : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    rw [fatouApprox_apply, hxn_eq, ← Complex.ofReal_log hxn_re.le]
    simp [iterate_invBranchH_im_eq_zero hx him n]
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim hconst

end Papers.arxiv_2312_05414

end
