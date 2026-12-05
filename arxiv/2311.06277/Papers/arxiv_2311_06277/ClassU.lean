module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a special class of Schwartz functions", arXiv:2311.06277v1
(submitted 2023-10-26), https://arxiv.org/abs/2311.06277v1. Original paper copyright (c) 2023
Milutin Obradović and Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4 (with standard errata repairs); no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_06277.Estimates

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Class $\mathcal{U}$ and the Third-Order Hankel Determinant Bound

This module formalizes Remark 3 (`lines 349–359`) of Milutin Obradović and Nikola Tuneski,
*On a special class of Schwartz functions* (`arXiv:2311.06277`), defining the analytic class
$\mathcal{U}$ (`Complex.IsClassU`) on the open unit disc `Metric.ball (0 : ℂ) 1` and the
third-order Hankel determinant `Complex.hankelDetThree`, deriving the representation
$(z / f(z)) = 1 - a_2 z - z \omega(z)$ with $\omega \in \mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`) directly via
`Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO`, expressing $a_3, a_4, a_5$ and
$H_3(1)(f) = c_1 c_3 - c_2^2$, and establishing the sharp bound $|H_3(1)(f)| \le 1 / 4$ with
extremal witness `Complex.hankelExtremalU`.

## Main declarations

- `Papers.arxiv_2311_06277.IsClassU`, `Papers.arxiv_2311_06277.isClassU_def`,
  `Papers.arxiv_2311_06277.isClassU_iff`, `Papers.arxiv_2311_06277.IsClassU.isNormalizedAnalytic`,
  `Papers.arxiv_2311_06277.IsClassU.differentiableOn`,
  `Papers.arxiv_2311_06277.IsClassU.map_zero`, `Papers.arxiv_2311_06277.IsClassU.deriv_zero`,
  `Papers.arxiv_2311_06277.IsClassU.norm_dslope_inv_sq_mul_deriv_sub_one_lt`,
  `Papers.arxiv_2311_06277.IsClassU.dslope_ne_zero`, `Papers.arxiv_2311_06277.IsClassU.ne_zero`,
  `Papers.arxiv_2311_06277.IsClassU.norm_div_sq_mul_deriv_sub_one_lt`,
  `Papers.arxiv_2311_06277.IsClassU.congr`, `Papers.arxiv_2311_06277.isClassU_id`,
  `Papers.arxiv_2311_06277.not_isClassU_zero`: the class $\mathcal{U}$, its nonvanishing and
  quotient properties on `Metric.ball (0 : ℂ) 1`, and positive/negative witnesses.
- `Papers.arxiv_2311_06277.hankelDetThree`, `Papers.arxiv_2311_06277.hankelDetThree_def`,
  `Papers.arxiv_2311_06277.hankelDetThree_eq`: the third-order Hankel determinant $H_3(1)(f)$ and
  its expanded polynomial form in $a_1, \dots, a_5$.
- `Papers.arxiv_2311_06277.IsClassU.exists_schwarzDerivMap_repr`,
  `Papers.arxiv_2311_06277.IsClassU.exists_schwarzDerivMap_div_repr`: representation of
  `(dslope f 0 z)⁻¹` and `z / f z` by `1 - a₂ * z - z * ω z` for
  `ω ∈ Papers.arxiv_2311_06277.IsSchwarzDerivMap`.
- `Papers.arxiv_2311_06277.IsClassU.coeff_three_four_five_eq`,
  `Papers.arxiv_2311_06277.IsClassU.hankelDetThree_eq`,
  `Papers.arxiv_2311_06277.IsClassU.norm_hankelDetThree_le`: expressions for `a₃, a₄, a₅`,
  reduction of `hankelDetThree f` to `c₁ * c₃ - c₂ ^ 2`, and the sharp bound
  `‖hankelDetThree f‖ ≤ 1 / 4`.
- `Papers.arxiv_2311_06277.hankelExtremalU`, `Papers.arxiv_2311_06277.hankelExtremalU_def`,
  `Papers.arxiv_2311_06277.hankelExtremalU_apply`,
  `Papers.arxiv_2311_06277.isClassU_hankelExtremalU`,
  `Papers.arxiv_2311_06277.norm_hankelDetThree_hankelExtremalU`,
  `Papers.arxiv_2311_06277.exists_isClassU_norm_hankelDetThree_eq_quarter`: the extremal function
  $z / (1 - z^3 / 2)$ attaining `‖hankelDetThree f‖ = 1 / 4`.

## Source correspondence

In `main.tex` (`lines 349–359`):

- Definition of class $\mathcal{U}$ (`lines 350–351`): `Papers.arxiv_2311_06277.IsClassU`,
  `Papers.arxiv_2311_06277.IsClassU.norm_div_sq_mul_deriv_sub_one_lt`.
- Representation Eq. (8) (`lines 352–356`):
  `Papers.arxiv_2311_06277.IsClassU.exists_schwarzDerivMap_repr`,
  `Papers.arxiv_2311_06277.IsClassU.exists_schwarzDerivMap_div_repr`.
- Coefficients $a_3, a_4, a_5$ and $H_3(1)(f) = c_1 c_3 - c_2^2$ (`lines 356–357`):
  `Papers.arxiv_2311_06277.IsClassU.coeff_three_four_five_eq`,
  `Papers.arxiv_2311_06277.hankelDetThree`, `Papers.arxiv_2311_06277.hankelDetThree_eq`,
  `Papers.arxiv_2311_06277.IsClassU.hankelDetThree_eq`.
- Sharp bound $|H_3(1)(f)| \le 1 / 4$ (`lines 357–358`):
  `Papers.arxiv_2311_06277.IsClassU.norm_hankelDetThree_le`,
  `Papers.arxiv_2311_06277.hankelExtremalU`,
  `Papers.arxiv_2311_06277.isClassU_hankelExtremalU`,
  `Papers.arxiv_2311_06277.norm_hankelDetThree_hankelExtremalU`,
  `Papers.arxiv_2311_06277.exists_isClassU_norm_hankelDetThree_eq_quarter`.
-/

@[expose] public section

open Filter Metric Set Topology Complex

namespace Papers.arxiv_2311_06277

/-! ### The class $\mathcal{U}$ on the open unit disc -/

section ClassUDef

/-- The class $\mathcal{U}$ of normalized analytic functions `f` on `Metric.ball (0 : ℂ) 1`
satisfying `‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < 1` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsClassU (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < 1

/-- Definitional formula for `Complex.IsClassU`. -/
theorem isClassU_def {f : ℂ → ℂ} :
    IsClassU f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < 1 :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsClassU`. -/
@[simp, grind =]
theorem isClassU_iff {f : ℂ → ℂ} :
    IsClassU f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < 1 :=
  Iff.rfl

/-- Every function in `Complex.IsClassU` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsClassU.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsClassU f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- Every function in `Complex.IsClassU` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassU.differentiableOn {f : ℂ → ℂ} (hf : IsClassU f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.isNormalizedAnalytic.differentiableOn

/-- Every function in `Complex.IsClassU` vanishes at `0`. -/
theorem IsClassU.map_zero {f : ℂ → ℂ} (hf : IsClassU f) : f 0 = 0 :=
  hf.isNormalizedAnalytic.map_zero

/-- Every function in `Complex.IsClassU` has derivative `1` at `0`. -/
theorem IsClassU.deriv_zero {f : ℂ → ℂ} (hf : IsClassU f) : deriv f 0 = 1 :=
  hf.isNormalizedAnalytic.deriv_zero

/-- Pointwise defining inequality for `Complex.IsClassU` in terms of `dslope f 0`. -/
theorem IsClassU.norm_dslope_inv_sq_mul_deriv_sub_one_lt {f : ℂ → ℂ} (hf : IsClassU f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < 1 :=
  hf.2 z hz

/-- For every `f` in `Complex.IsClassU`, `dslope f 0 z ≠ 0` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassU.dslope_ne_zero {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  intro h0
  have hlt := hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt hz
  rw [h0, inv_zero, zero_pow two_ne_zero, zero_mul, zero_sub, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Every `f` in `Complex.IsClassU` is nonzero on the punctured unit disc. -/
theorem IsClassU.ne_zero {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 := by
  rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
  exact mul_ne_zero hz0 (hf.dslope_ne_zero hz)

/-- Pointwise defining inequality for `Complex.IsClassU` on the punctured unit disc in quotient
form `‖(z / f z) ^ 2 * deriv f z - 1‖ < 1`. -/
theorem IsClassU.norm_div_sq_mul_deriv_sub_one_lt {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1 := by
  have hlt := hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt hz
  rwa [hf.isNormalizedAnalytic.dslope_eq_div hz0, inv_div] at hlt

/-- Membership in `Complex.IsClassU` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassU.congr {f₁ f₂ : ℂ → ℂ} (hf : IsClassU f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsClassU f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ ?_⟩
  have hderiv : deriv f₁ z = deriv f₂ z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hdslope : dslope f₁ 0 z = dslope f₂ 0 z := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz,
        heq h0]
  rw [← hdslope, ← hderiv]
  exact hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt hz

/-- Positive witness: the identity map belongs to `Complex.IsClassU`. -/
theorem isClassU_id : IsClassU id := by
  refine ⟨isNormalizedAnalytic_id, fun z _ ↦ ?_⟩
  have hd : dslope id (0 : ℂ) z = 1 := by
    by_cases hz0 : z = 0
    · subst hz0
      simp
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp [hz0]
  simp [hd]

/-- Negative witness: the constant zero function does not belong to `Complex.IsClassU`. -/
theorem not_isClassU_zero : ¬ IsClassU (fun _ ↦ 0) := fun hf ↦
  not_isNormalizedAnalytic_const 0 hf.isNormalizedAnalytic

end ClassUDef

/-! ### Third-order Hankel determinant -/

section HankelDetThree

/-- The third-order Hankel determinant
$H_3(1)(f) = \det (a_{i + j + 1})_{0 \le i, j < 3}$ formed from the Taylor coefficients
$a_n = f^{(n)}(0) / n!$ of `f`. -/
noncomputable def hankelDetThree (f : ℂ → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin 3 ↦ taylorCoeffZero f (i.1 + j.1 + 1)).det

/-- Definitional formula for `Complex.hankelDetThree`. -/
theorem hankelDetThree_def (f : ℂ → ℂ) :
    hankelDetThree f =
      (Matrix.of fun i j : Fin 3 ↦ taylorCoeffZero f (i.1 + j.1 + 1)).det :=
  rfl

/-- Explicit polynomial expansion of `Complex.hankelDetThree f` in terms of the Taylor coefficients
`taylorCoeffZero f 1` through `taylorCoeffZero f 5`. -/
theorem hankelDetThree_eq (f : ℂ → ℂ) :
    hankelDetThree f =
      taylorCoeffZero f 1 * taylorCoeffZero f 3 * taylorCoeffZero f 5 -
        taylorCoeffZero f 1 * taylorCoeffZero f 4 ^ 2 -
        taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 5 +
        2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 * taylorCoeffZero f 4 -
        taylorCoeffZero f 3 ^ 3 := by
  rw [hankelDetThree_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

end HankelDetThree

/-! ### Schwarz-derivative representation and Hankel bound on $\mathcal{U}$ -/

section ClassURepresentation

/-- **Representation of class $\mathcal{U}$ via $\mathcal{B}'_0$.** For every `f` in
`Complex.IsClassU`, there exists `ω` in `Complex.IsSchwarzDerivMap` such that
`(dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsClassU.exists_schwarzDerivMap_repr {f : ℂ → ℂ} (hf : IsClassU f) :
    ∃ ω : ℂ → ℂ, IsSchwarzDerivMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z := by
  let d : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := fun z ↦ (d z)⁻¹
  let a₂ : ℂ := taylorCoeffZero f 2
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_diff : DifferentiableOn ℂ d (ball 0 1) := hf.isNormalizedAnalytic.differentiableOn_dslope
  have hd0 : d 0 = 1 := hf.isNormalizedAnalytic.dslope_zero
  have hd_ne : ∀ z ∈ ball (0 : ℂ) 1, d z ≠ 0 := fun _ hz ↦ hf.dslope_ne_zero hz
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) := hd_diff.inv hd_ne
  have hq0 : q 0 = 1 := by simp [q, hd0]
  have hdq_one : ∀ z ∈ ball (0 : ℂ) 1, d z * q z = 1 := fun z hz ↦
    mul_inv_cancel₀ (hd_ne z hz)
  have hdq_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv d z * q z + d z * deriv q z = 0 := fun z hz ↦ by
    have hev : (fun w ↦ d w * q w) =ᶠ[𝓝 z] fun _ ↦ 1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdq_one w hw
    have hd_at : HasDerivAt d (deriv d z) z :=
      (hd_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hq_at : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hd_at.fun_mul hq_at).deriv.symm.trans (hev.deriv_eq.trans (deriv_const z 1))
  have hf_eq_mul : f = fun z ↦ z * d z := funext hf.isNormalizedAnalytic.eq_mul_dslope
  let H : ℂ → ℂ := fun z ↦ q z - z * deriv q z - 1
  have hH_eq : ∀ z ∈ ball (0 : ℂ) 1, H z = q z ^ 2 * deriv f z - 1 := fun z hz ↦ by
    have hd_at : HasDerivAt d (deriv d z) z :=
      (hd_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hf_at : HasDerivAt f (1 * d z + z * deriv d z) z := by
      rw [hf_eq_mul]
      exact (hasDerivAt_id' z).fun_mul hd_at
    have hfd : deriv f z = d z + z * deriv d z := by simpa [one_mul] using hf_at.deriv
    have hmul : q z ^ 2 * (d z + z * deriv d z) = q z - z * deriv q z := by
      have h1 := hdq_one z hz
      have h2 := hdq_deriv z hz
      linear_combination q z * h1 - z * deriv q z * h1 + z * q z * h2
    dsimp only [H]
    rw [hfd, hmul]
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
    (hq_diff.sub (differentiableOn_id.mul (hq_diff.deriv isOpen_ball))).sub
      (differentiableOn_const 1)
  have hH0 : H 0 = 0 := by simp [H, hq0]
  have hH_maps : MapsTo H (ball 0 1) (closedBall (H 0) 1) := fun z hz ↦ by
    rw [hH0, mem_closedBall_zero_iff, hH_eq z hz]
    exact (hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt hz).le
  have hH_hasDeriv0 : HasDerivAt H 0 0 := by
    have hq_at : HasDerivAt q (deriv q 0) 0 :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hq'_at : HasDerivAt (deriv q) (deriv (deriv q) 0) 0 :=
      ((hq_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hmul_at : HasDerivAt (fun w ↦ w * deriv q w) (1 * deriv q 0 + 0 * deriv (deriv q) 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).fun_mul hq'_at
    exact ((hq_at.sub hmul_at).sub (hasDerivAt_const (0 : ℂ) 1)).congr_deriv (by ring)
  have hH_o : (H · - H 0) =o[𝓝 (0 : ℂ)] (fun w : ℂ ↦ ‖w - 0‖ ^ 1) := by
    simpa [pow_one] using hH_hasDeriv0.isLittleO.norm_right
  have hH_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ ‖z‖ ^ 2 := fun z hz ↦ by
    have hs := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hH_diff hH_maps hH_o hz
    simpa [hH0, dist_eq_norm] using hs
  have hd'_zero : deriv d 0 = a₂ := by
    rw [show deriv d 0 = taylorCoeffZero d 1 from (taylorCoeffZero_one d).symm]
    exact taylorCoeffZero_dslope_eq hf.differentiableOn hf.map_zero 1
  have hq'_zero : deriv q 0 = -a₂ := by
    have h0 := hdq_deriv 0 h0_mem
    rw [hd0, hq0, hd'_zero, mul_one, one_mul] at h0
    linear_combination h0
  let r : ℂ → ℂ := fun z ↦ 1 - a₂ * z - q z
  let ω : ℂ → ℂ := dslope r 0
  have hr_diff : DifferentiableOn ℂ r (ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const a₂).mul differentiableOn_id)).sub
      hq_diff
  have hr0 : r 0 = 0 := by simp [r, hq0]
  have hr'_zero : HasDerivAt r 0 0 := by
    have hq_at : HasDerivAt q (-a₂) 0 := by
      rw [← hq'_zero]
      exact (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - a₂ * w) (-a₂) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul a₂).const_sub 1
    exact (hlin.sub hq_at).congr_deriv (by ring)
  have hω_diff : DifferentiableOn ℂ ω (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hr_diff
  have hω0 : ω 0 = 0 := by
    rw [show ω 0 = deriv r 0 from dslope_same r 0, hr'_zero.deriv]
  have hq_repr : ∀ z : ℂ, q z = 1 - a₂ * z - z * ω z := fun z ↦ by
    have h := sub_smul_dslope r 0 z
    rw [sub_zero, smul_eq_mul, hr0, sub_zero] at h
    have hr_eq : r z = z * ω z := h.symm
    dsimp only [r] at hr_eq
    linear_combination -hr_eq
  have hH_mul_deriv : ∀ z ∈ ball (0 : ℂ) 1, H z = z ^ 2 * deriv ω z := fun z hz ↦ by
    have hω_at : HasDerivAt ω (deriv ω z) z :=
      (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hq_at : HasDerivAt q (-a₂ - (1 * ω z + z * deriv ω z)) z := by
      rw [show q = fun w ↦ 1 - a₂ * w - w * ω w from funext hq_repr]
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - a₂ * w) (-a₂) z := by
        simpa using ((hasDerivAt_id' z).const_mul a₂).const_sub 1
      exact hlin.sub ((hasDerivAt_id' z).fun_mul hω_at)
    have hqd : deriv q z = -a₂ - ω z - z * deriv ω z := by
      rw [hq_at.deriv]
      ring
    dsimp only [H]
    rw [hq_repr z, hqd]
    ring
  have hω'_ne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖deriv ω z‖ ≤ 1 := fun z hz hz0 ↦ by
    have hb := hH_bound z hz
    rw [hH_mul_deriv z hz, norm_mul, norm_pow] at hb
    have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hb) hz_pos
  have hω'_zero : ‖deriv ω 0‖ ≤ 1 := by
    have hcont : ContinuousAt (fun z ↦ ‖deriv ω z‖) 0 :=
      (((hω_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0_mem)).continuousAt).norm
    have htend : Tendsto (fun z ↦ ‖deriv ω z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖deriv ω 0‖) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖deriv ω z‖ ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem), self_mem_nhdsWithin] with
        z hz hz0
      exact hω'_ne z hz hz0
    exact le_of_tendsto htend hev
  have hω'_le : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      exact hω'_zero
    · exact hω'_ne z hz hz0
  exact ⟨ω, isSchwarzDerivMap_iff.mpr ⟨hω_diff, hω0, hω'_le⟩, fun z _ ↦ hq_repr z⟩

/-- Punctured-disc quotient form of `Complex.IsClassU.exists_schwarzDerivMap_repr`:
`z / f z = 1 - taylorCoeffZero f 2 * z - z * ω z` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsClassU.exists_schwarzDerivMap_div_repr {f : ℂ → ℂ} (hf : IsClassU f) :
    ∃ ω : ℂ → ℂ, IsSchwarzDerivMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        z / f z = 1 - taylorCoeffZero f 2 * z - z * ω z := by
  obtain ⟨ω, hω, hq⟩ := hf.exists_schwarzDerivMap_repr
  refine ⟨ω, hω, fun z hz hz0 ↦ ?_⟩
  rw [← inv_div, ← hf.isNormalizedAnalytic.dslope_eq_div hz0]
  exact hq z hz

/-- Coefficient relations expressing `a₃, a₄, a₅` of `f ∈ Complex.IsClassU` in terms of `a₂` and
the first three Taylor coefficients `c₁, c₂, c₃` of its `Complex.IsSchwarzDerivMap` witness `ω`.
-/
theorem IsClassU.coeff_three_four_five_eq {f ω : ℂ → ℂ} (hf : IsClassU f)
    (hω : IsSchwarzDerivMap ω)
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    taylorCoeffZero f 3 = taylorCoeffZero f 2 ^ 2 + taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 4 =
        taylorCoeffZero f 2 ^ 3 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
          taylorCoeffZero ω 2 ∧
      taylorCoeffZero f 5 =
        taylorCoeffZero f 2 ^ 4 + 3 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero ω 1 +
          2 * taylorCoeffZero f 2 * taylorCoeffZero ω 2 + taylorCoeffZero ω 1 ^ 2 +
          taylorCoeffZero ω 3 := by
  let d : ℂ → ℂ := dslope f 0
  let a₂ : ℂ := taylorCoeffZero f 2
  let g : ℂ → ℂ := fun z ↦ 1 - a₂ * z - z * ω z
  have hd_diff : DifferentiableOn ℂ d (ball 0 1) := hf.isNormalizedAnalytic.differentiableOn_dslope
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const a₂).mul differentiableOn_id)).sub
      (differentiableOn_id.mul hω.differentiableOn)
  have hprod_eq : EqOn (fun z ↦ d z * g z) (fun _ ↦ 1) (ball 0 1) := fun z hz ↦ by
    dsimp only [g]
    rw [← hq z hz]
    exact mul_inv_cancel₀ (hf.dslope_ne_zero hz)
  have hd_coeff : ∀ k : ℕ, taylorCoeffZero d k = taylorCoeffZero f (k + 1) := fun k ↦
    taylorCoeffZero_dslope_eq hf.differentiableOn hf.map_zero k
  have hd0 : taylorCoeffZero d 0 = 1 := by
    rw [hd_coeff 0, taylorCoeffZero_one, hf.deriv_zero]
  have ha2z_diff : DifferentiableOn ℂ (fun z : ℂ ↦ a₂ * z) (ball 0 1) :=
    differentiableOn_id.const_mul a₂
  have hlin_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - a₂ * z) (ball 0 1) :=
    (differentiableOn_const 1).sub ha2z_diff
  have hmul_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * ω z) (ball 0 1) :=
    differentiableOn_id.mul hω.differentiableOn
  have hlin_coeff : ∀ n : ℕ,
      taylorCoeffZero (fun z : ℂ ↦ 1 - a₂ * z) n =
        (if n = 0 then 1 else 0) - a₂ * (if n = 1 then 1 else 0) := fun n ↦ by
    rw [taylorCoeffZero_sub (differentiableOn_const 1) ha2z_diff n,
      taylorCoeffZero_const, taylorCoeffZero_const_mul,
      show taylorCoeffZero (fun z : ℂ ↦ z) n = if n = 1 then 1 else 0 from taylorCoeffZero_id n]
  have hg0 : taylorCoeffZero g 0 = 1 := by
    rw [show g = fun z ↦ (1 - a₂ * z) - z * ω z from rfl,
      taylorCoeffZero_sub hlin_diff hmul_diff 0, hlin_coeff 0, taylorCoeffZero_id_mul_zero]
    norm_num
  have hg1 : taylorCoeffZero g 1 = -a₂ := by
    rw [show g = fun z ↦ (1 - a₂ * z) - z * ω z from rfl,
      taylorCoeffZero_sub hlin_diff hmul_diff 1, hlin_coeff 1,
      taylorCoeffZero_id_mul_succ hω.differentiableOn 0, taylorCoeffZero_zero, hω.map_zero]
    norm_num
  have hg_succ : ∀ k : ℕ, taylorCoeffZero g (k + 2) = -taylorCoeffZero ω (k + 1) := fun k ↦ by
    rw [show g = fun z ↦ (1 - a₂ * z) - z * ω z from rfl,
      taylorCoeffZero_sub hlin_diff hmul_diff (k + 2), hlin_coeff (k + 2),
      taylorCoeffZero_id_mul_succ hω.differentiableOn (k + 1)]
    simp
  have hsum : ∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero d i * taylorCoeffZero g (n - i) = 0 :=
    fun n hn ↦ by
      rw [← taylorCoeffZero_fun_mul hd_diff hg_diff n, taylorCoeffZero_congr_ball hprod_eq n,
        taylorCoeffZero_const]
      simp [Nat.ne_of_gt hn]
  have ha3 : taylorCoeffZero f 3 = a₂ ^ 2 + taylorCoeffZero ω 1 := by
    have h2 := hsum 2 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, Nat.sub_self, hd0, one_mul, hg0, mul_one, hg1, hg_succ 0,
      hd_coeff 1, hd_coeff 2] at h2
    linear_combination h2
  have ha4 : taylorCoeffZero f 4 = a₂ ^ 3 + 2 * a₂ * taylorCoeffZero ω 1 + taylorCoeffZero ω 2 := by
    have h3 := hsum 3 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, Nat.sub_self, hd0, one_mul, hg0, mul_one, hg1, hg_succ 0, hg_succ 1,
      hd_coeff 1, hd_coeff 2, hd_coeff 3] at h3
    rw [ha3] at h3
    linear_combination h3
  have ha5 : taylorCoeffZero f 5 =
      a₂ ^ 4 + 3 * a₂ ^ 2 * taylorCoeffZero ω 1 + 2 * a₂ * taylorCoeffZero ω 2 +
        taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ω 3 := by
    have h4 := hsum 4 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, Nat.sub_self, hd0, one_mul, hg0, mul_one, hg1, hg_succ 0, hg_succ 1,
      hg_succ 2, hd_coeff 1, hd_coeff 2, hd_coeff 3, hd_coeff 4] at h4
    rw [ha3, ha4] at h4
    linear_combination h4
  exact ⟨ha3, ha4, ha5⟩

/-- Reduction of the third-order Hankel determinant $H_3(1)(f)$ for `f ∈ Complex.IsClassU` to
`c₁ * c₃ - c₂ ^ 2` for its `Complex.IsSchwarzDerivMap` witness `ω`. -/
theorem IsClassU.hankelDetThree_eq {f ω : ℂ → ℂ} (hf : IsClassU f) (hω : IsSchwarzDerivMap ω)
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    hankelDetThree f =
      taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - taylorCoeffZero ω 2 ^ 2 := by
  have ha1 : taylorCoeffZero f 1 = 1 := by
    rw [taylorCoeffZero_one, hf.deriv_zero]
  obtain ⟨ha3, ha4, ha5⟩ := hf.coeff_three_four_five_eq hω hq
  rw [Papers.arxiv_2311_06277.hankelDetThree_eq, ha1, ha3, ha4, ha5]
  ring

/-- **Sharp third-order Hankel determinant bound on $\mathcal{U}$.** Every `f` in
`Complex.IsClassU` satisfies `‖hankelDetThree f‖ ≤ 1 / 4`. -/
theorem IsClassU.norm_hankelDetThree_le {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖hankelDetThree f‖ ≤ 1 / 4 := by
  obtain ⟨ω, hω, hq⟩ := hf.exists_schwarzDerivMap_repr
  rw [hf.hankelDetThree_eq hω hq]
  exact hω.norm_taylorCoeffZero_one_mul_three_sub_sq_le_quarter

end ClassURepresentation

/-! ### Extremal sharpness of the bound `1 / 4` -/

section ExtremalClassU

/-- Extremal function $f_0(z) = z / (1 - z^3 / 2)$ in $\mathcal{U}$ attaining
$|H_3(1)(f_0)| = 1 / 4$. -/
noncomputable def hankelExtremalU (z : ℂ) : ℂ := z / (1 - z ^ 3 / 2)

/-- Definitional formula for `Complex.hankelExtremalU`. -/
theorem hankelExtremalU_def : hankelExtremalU = fun z ↦ z / (1 - z ^ 3 / 2) := rfl

/-- Pointwise evaluation formula for `Complex.hankelExtremalU`. -/
@[simp, grind =]
theorem hankelExtremalU_apply (z : ℂ) : hankelExtremalU z = z / (1 - z ^ 3 / 2) := rfl

private lemma one_sub_cube_div_two_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ^ 3 / 2 ≠ 0 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlt : ‖z ^ 3 / 2‖ < 1 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    have hpow : ‖z‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by decide)
    linarith
  exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

private lemma hasDerivAt_hankelExtremalU {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt hankelExtremalU ((1 + z ^ 3) / (1 - z ^ 3 / 2) ^ 2) z := by
  have hden_ne : 1 - z ^ 3 / 2 ≠ 0 := one_sub_cube_div_two_ne_zero hz
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 3 / 2) (-(3 * z ^ 2 / 2)) z := by
    simpa using ((hasDerivAt_pow 3 z).div_const (2 : ℂ)).const_sub (1 : ℂ)
  rw [hankelExtremalU_def]
  refine ((hasDerivAt_id' z).fun_div hden hden_ne).congr_deriv ?_
  field_simp [hden_ne]
  ring

private lemma dslope_hankelExtremalU {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dslope hankelExtremalU 0 z = (1 - z ^ 3 / 2)⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, (hasDerivAt_hankelExtremalU hz).deriv]
    norm_num
  · rw [dslope_of_ne _ hz0, slope_def_field, hankelExtremalU_apply, hankelExtremalU_apply]
    have hden : 1 - z ^ 3 / 2 ≠ 0 := one_sub_cube_div_two_ne_zero hz
    field_simp [hz0, hden]
    ring

/-- The extremal function `Complex.hankelExtremalU` belongs to `Complex.IsClassU`. -/
theorem isClassU_hankelExtremalU : IsClassU hankelExtremalU := by
  have hdiff : DifferentiableOn ℂ hankelExtremalU (ball 0 1) := fun z hz ↦
    (hasDerivAt_hankelExtremalU hz).differentiableAt.differentiableWithinAt
  have hd0 : deriv hankelExtremalU 0 = 1 := by
    simpa using (hasDerivAt_hankelExtremalU (mem_ball_self one_pos)).deriv
  refine ⟨isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp, hd0⟩, fun z hz ↦ ?_⟩
  have hden : 1 - z ^ 3 / 2 ≠ 0 := one_sub_cube_div_two_ne_zero hz
  rw [dslope_hankelExtremalU hz, inv_inv, (hasDerivAt_hankelExtremalU hz).deriv]
  have hval : (1 - z ^ 3 / 2) ^ 2 * ((1 + z ^ 3) / (1 - z ^ 3 / 2) ^ 2) - 1 = z ^ 3 := by
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hden)]
    ring
  rw [hval, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

/-- Sharpness of `Complex.IsClassU.norm_hankelDetThree_le`: `Complex.hankelExtremalU` attains
`‖hankelDetThree hankelExtremalU‖ = 1 / 4`. -/
theorem norm_hankelDetThree_hankelExtremalU :
    ‖hankelDetThree hankelExtremalU‖ = 1 / 4 := by
  let h : ℂ → ℂ := fun z ↦ 1 - z ^ 3 / 2
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_id.pow 3).div_const 2)
  have hprod_eq : EqOn (fun z ↦ hankelExtremalU z * h z) id (ball 0 1) := fun z hz ↦ by
    dsimp only [h]
    rw [hankelExtremalU_apply, div_mul_cancel₀ _ (one_sub_cube_div_two_ne_zero hz), id_eq]
  have hh0 : taylorCoeffZero h 0 = 1 := by simp [h, taylorCoeffZero_zero]
  have hh1 : taylorCoeffZero h 1 = 0 := by
    have h1 : HasDerivAt h 0 0 := by
      simpa using (((hasDerivAt_pow 3 (0 : ℂ)).div_const 2).const_sub 1)
    rw [taylorCoeffZero_one, h1.deriv]
  have ha0 : taylorCoeffZero hankelExtremalU 0 = 0 := by simp [taylorCoeffZero_zero]
  have ha1 : taylorCoeffZero hankelExtremalU 1 = 1 := by
    rw [taylorCoeffZero_one, isClassU_hankelExtremalU.deriv_zero]
  have ha2 : taylorCoeffZero hankelExtremalU 2 = 0 := by
    have hmul := taylorCoeffZero_fun_mul isClassU_hankelExtremalU.differentiableOn hh_diff 2
    rw [taylorCoeffZero_congr_ball hprod_eq 2, taylorCoeffZero_id] at hmul
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, Nat.sub_self, ha0, zero_mul, ha1, one_mul, hh1, hh0, mul_one,
      OfNat.ofNat_ne_one, ↓reduceIte] at hmul
    linear_combination -hmul
  have hq : ∀ z ∈ ball (0 : ℂ) 1,
      (dslope hankelExtremalU 0 z)⁻¹ =
        1 - taylorCoeffZero hankelExtremalU 2 * z - z * (z ^ 2 / 2) := fun z hz ↦ by
    rw [dslope_hankelExtremalU hz, inv_inv, ha2]
    ring
  rw [isClassU_hankelExtremalU.hankelDetThree_eq isSchwarzDerivMap_half_sq hq]
  exact norm_taylorCoeffZero_one_mul_three_sub_sq_half_sq

/-- Existence of a function in `Complex.IsClassU` achieving the sharp bound
`‖hankelDetThree f‖ = 1 / 4`. -/
theorem exists_isClassU_norm_hankelDetThree_eq_quarter :
    ∃ f : ℂ → ℂ, IsClassU f ∧ ‖hankelDetThree f‖ = 1 / 4 :=
  ⟨hankelExtremalU, isClassU_hankelExtremalU, norm_hankelDetThree_hankelExtremalU⟩

end ExtremalClassU

end Papers.arxiv_2311_06277
