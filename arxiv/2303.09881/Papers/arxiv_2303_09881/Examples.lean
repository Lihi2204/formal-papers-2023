module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.AbsSmooth.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Concrete Abs-Smooth Examples and Nonlinear Test Functions (`arXiv:2303.09881v2`)

Formalizes the concrete abs-smooth function constructions, directional differentiability witnesses,
closed-form abs-linearizations, convexity properties, and nonlinear test functions from Sections 1
and 4.1–4.2 of Kreimeier, Pokutta, Walther, and Woodstock, *On a Frank-Wolfe Approach for
Abs-smooth Functions* (`arXiv:2303.09881v2`).

## Main declarations

- `Papers.arxiv_2303_09881.isAbsSmooth_l1Norm`, `Papers.arxiv_2303_09881.isAbsSmooth_relu`,
  `Papers.arxiv_2303_09881.relu_eq_half_add_abs`,
  `Papers.arxiv_2303_09881.complementarity_iff_min_eq_zero`,
  `Papers.arxiv_2303_09881.min_eq_half_add_sub_abs`,
  `Papers.arxiv_2303_09881.isAbsSmooth_complementarityMin`,
  `Papers.arxiv_2303_09881.half_add_add_abs_eq_max`,
  `Papers.arxiv_2303_09881.not_complementarity_iff_half_add_add_abs_eq_zero`:
  Section 1.1 examples ($\ell_1$ norm, ReLU, complementarity via $\min$, and sign-discrepancy
  witness for `0.5(x + y + |x - y|)`).
- `Papers.arxiv_2303_09881.isAbsSmooth_threeStageMax`,
  `Papers.arxiv_2303_09881.threeStageMax_kink_point`,
  `Papers.arxiv_2303_09881.threeStageMax_smooth_switching_point`:
  Example 1.2 (`f(x) = max(0, x_0, 2 x_0 + 1)`), verifying the nonsmooth kink at `x_0 = -1/2`
  (`z_1 = 0`) and smooth switching point at `x_0 = -1` (`z_0 = 0`).
- `Papers.arxiv_2303_09881.mifflinIIForm`, `Papers.arxiv_2303_09881.mifflinIIForm_switchVec`,
  `Papers.arxiv_2303_09881.mifflinIIForm_eval`, `Papers.arxiv_2303_09881.isAbsSmooth_mifflinII`,
  `Papers.arxiv_2303_09881.mifflinIIAbsLinearize`,
  `Papers.arxiv_2303_09881.mifflinIIForm_absLinearize`,
  `Papers.arxiv_2303_09881.convexOn_mifflinIIAbsLinearize`,
  `Papers.arxiv_2303_09881.convexOn_mifflinIIForm_absLinearize`:
  Examples 1.3 and 1.5, deriving the exact incremental abs-linearization of Mifflin II and proving
  its global convexity.
- `Papers.arxiv_2303_09881.rosenbrockNesterovIIFun`,
  `Papers.arxiv_2303_09881.isAbsSmooth_rosenbrockNesterovIIFun`,
  `Papers.arxiv_2303_09881.isMinOn_rosenbrockNesterovIIFun_ones`,
  `Papers.arxiv_2303_09881.rosenbrockNesterovIFun`,
  `Papers.arxiv_2303_09881.isAbsSmooth_rosenbrockNesterovIFun`,
  `Papers.arxiv_2303_09881.isMinOn_rosenbrockNesterovIFun_ones`,
  `Papers.arxiv_2303_09881.chainedCrescent1Fun`,
  `Papers.arxiv_2303_09881.isAbsSmooth_chainedCrescent1Fun`:
  Section 4.1 Rosenbrock-Nesterov II, Section 4.2.3 nonconvex Rosenbrock-Nesterov I, and
  Section 4.2.4 Chained Crescent 1.

## Source correspondence

Corresponds to `arXiv:2303.09881v2`:
- Section 1.1 text examples: `isAbsSmooth_l1Norm`, `isAbsSmooth_relu`,
  `relu_eq_half_add_abs`, `complementarity_iff_min_eq_zero`, `min_eq_half_add_sub_abs`,
  `isAbsSmooth_complementarityMin`, `half_add_add_abs_eq_max`,
  `not_complementarity_iff_half_add_add_abs_eq_zero` (with the complementarity sign repaired as
  noted in `README.md#formalization-notes`).
- Example 1.2: `isAbsSmooth_threeStageMax`, `threeStageMax_kink_point`,
  `threeStageMax_smooth_switching_point`.
- Examples 1.3 & 1.5 (Mifflin II): `mifflinIIForm`, `mifflinIIForm_switchVec`,
  `mifflinIIForm_eval`, `isAbsSmooth_mifflinII`, `mifflinIIAbsLinearize`,
  `mifflinIIForm_absLinearize`, `convexOn_mifflinIIAbsLinearize`,
  `convexOn_mifflinIIForm_absLinearize`.
- Section 4.1 (Rosenbrock-Nesterov II): `rosenbrockNesterovIIFun`,
  `isAbsSmooth_rosenbrockNesterovIIFun`, `isMinOn_rosenbrockNesterovIIFun_ones`.
- Sections 4.2.3 & 4.2.4 (Rosenbrock-Nesterov I and Chained Crescent 1):
  `rosenbrockNesterovIFun`, `isAbsSmooth_rosenbrockNesterovIFun`,
  `isMinOn_rosenbrockNesterovIFun_ones`, `chainedCrescent1Fun`,
  `isAbsSmooth_chainedCrescent1Fun`.
-/

public section

open Filter Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### Private algebraic and convexity helpers -/

section Helpers

private lemma convexOn_abs_affine {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ |inner ℝ a x + c|) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  change |inner ℝ a (u • x + v • y) + c| ≤
    u * |inner ℝ a x + c| + v * |inner ℝ a y + c|
  have hlin : inner ℝ a (u • x + v • y) + c =
      u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      u * inner ℝ a x + v * inner ℝ a y + c
        = u * inner ℝ a x + v * inner ℝ a y + (u + v) * c := by rw [huv, one_mul]
      _ = u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by ring
  rw [hlin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]

private lemma convexOn_affine {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ a x + c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  change inner ℝ a (u • x + v • y) + c ≤
    u * (inner ℝ a x + c) + v * (inner ℝ a y + c)
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  refine le_of_eq ?_
  calc
    u * inner ℝ a x + v * inner ℝ a y + c
      = u * inner ℝ a x + v * inner ℝ a y + (u + v) * c := by rw [huv, one_mul]
    _ = u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by ring

private lemma contDiff_coord {d n : ℕ} (i : Fin n) :
    ContDiff ℝ d (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

end Helpers

/-! ### Section 1.1: Basic abs-smooth examples and complementarity reformulation -/

section BasicExamples

/-- The $\ell_1$ norm `x ↦ ∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)` is $C^d$ abs-smooth for
`1 ≤ d` (Section 1.1, line 391). -/
theorem isAbsSmooth_l1Norm {d n : ℕ} (hd : 1 ≤ d) :
    IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |x i|) :=
  IsAbsSmooth.l1Norm hd

/-- The ReLU activation `x ↦ max (x i) 0` on `EuclideanSpace ℝ (Fin n)` is $C^d$ abs-smooth for
`1 ≤ d` (Section 1.1, line 396). -/
theorem isAbsSmooth_relu {d n : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦ max (x i) 0) :=
  IsAbsSmooth.relu hd i

/-- Univariate ReLU identity `max(t, 0) = 0.5 * (t + |t|)` (Section 1.1, line 396). -/
theorem relu_eq_half_add_abs (t : ℝ) : max t 0 = (1 / 2 : ℝ) * (t + |t|) := by
  cases le_total t 0 with
  | inl h =>
      rw [max_eq_right h, abs_of_nonpos h]
      ring
  | inr h =>
      rw [max_eq_left h, abs_of_nonneg h]
      ring

/-- Real complementarity `0 ≤ a ∧ 0 ≤ b ∧ a * b = 0` holds if and only if `min a b = 0`
(Section 1.1, line 413). -/
theorem complementarity_iff_min_eq_zero {a b : ℝ} :
    (0 ≤ a ∧ 0 ≤ b ∧ a * b = 0) ↔ min a b = 0 := by
  constructor
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact min_eq_left hb
    · exact min_eq_right ha
  · intro hmin
    have h0a : 0 ≤ a := hmin ▸ min_le_left a b
    have h0b : 0 ≤ b := hmin ▸ min_le_right a b
    refine ⟨h0a, h0b, ?_⟩
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hmin
      simp [hmin]
    · rw [min_eq_right hba] at hmin
      simp [hmin]

/-- Corrected abs-smooth identity for the binary minimum:
`min(a, b) = 0.5 * (a + b - |a - b|)` (cf. line 413). -/
theorem min_eq_half_add_sub_abs (a b : ℝ) :
    min a b = (1 / 2 : ℝ) * (a + b - |a - b|) := by
  cases le_total a b with
  | inl h =>
      rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  | inr h =>
      rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring

/-- The bivariate minimum `(x_0, x_1) ↦ min(x_0, x_1)` is $C^d$ abs-smooth for `1 ≤ d`. -/
theorem isAbsSmooth_complementarityMin {d : ℕ} (hd : 1 ≤ d) :
    IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin 2) ↦ min (x 0) (x 1)) :=
  (IsAbsSmooth.of_contDiff hd (contDiff_coord 0)).min hd
    (IsAbsSmooth.of_contDiff hd (contDiff_coord 1))

/-- The expression `0.5 * (a + b + |a - b|)` printed in Section 1.1 of `arXiv:2303.09881v2` equals
`max a b` rather than `min a b`. -/
theorem half_add_add_abs_eq_max (a b : ℝ) :
    (1 / 2 : ℝ) * (a + b + |a - b|) = max a b := by
  cases le_total a b with
  | inl h =>
      rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  | inr h =>
      rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring

/-- Counterexample to the sign in Section 1.1 of `arXiv:2303.09881v2`: `(a, b) = (0, 1)` satisfies
`0 ≤ a ∧ 0 ≤ b ∧ a * b = 0`, yet `0.5 * (a + b + |a - b|) = 1 ≠ 0`. -/
theorem not_complementarity_iff_half_add_add_abs_eq_zero :
    ¬ ∀ a b : ℝ, (0 ≤ a ∧ 0 ≤ b ∧ a * b = 0) ↔ (1 / 2 : ℝ) * (a + b + |a - b|) = 0 := by
  intro h
  have h01 := (h 0 1).mp ⟨le_rfl, zero_le_one, zero_mul 1⟩
  norm_num at h01

end BasicExamples

/-! ### Example 1.2: Three-stage maximum `max(0, x_0, 2 x_0 + 1)` -/

section Example12

/-- The three-stage maximum `x ↦ max(0, x_0, 2 x_0 + 1)` on `EuclideanSpace ℝ (Fin 1)` is $C^d$
abs-smooth for `1 ≤ d` (Example 1.2, lines 424–438). -/
theorem isAbsSmooth_threeStageMax {d : ℕ} (hd : 1 ≤ d) :
    IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin 1) ↦ max 0 (max (x 0) (2 * x 0 + 1))) := by
  rw [← funext (threeStageMaxAbsSmoothForm_eval d)]
  exact (threeStageMaxAbsSmoothForm d).isAbsSmooth hd

/-- At `x = (-1/2)` (Example 1.2, line 437), the second switching variable `z_1(x)` vanishes and
the function `max(0, x_0, 2 x_0 + 1)` is not differentiable at `x`. -/
theorem threeStageMax_kink_point (d : ℕ) :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(1 / 2 : ℝ)]
    (threeStageMaxAbsSmoothForm d).switchVec x 1 = 0 ∧
      ¬ DifferentiableAt ℝ (threeStageMaxAbsSmoothForm d).eval x := by
  intro x
  refine ⟨?_, not_differentiableAt_threeStageMaxAbsSmoothForm d⟩
  obtain ⟨_, hz1, _⟩ := threeStageMaxAbsSmoothForm_switchVec d x
  have hx0 : x 0 = -(1 / 2 : ℝ) := rfl
  rw [hz1, hx0]
  norm_num

/-- At `x = (-1)` (Example 1.2, lines 437–438), the first switching variable `z_0(x)` vanishes
even though `max(0, x_0, 2 x_0 + 1)` is differentiable at `x`. -/
theorem threeStageMax_smooth_switching_point (d : ℕ) :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    (threeStageMaxAbsSmoothForm d).switchVec x 0 = 0 ∧
      DifferentiableAt ℝ (threeStageMaxAbsSmoothForm d).eval x := by
  intro x
  refine ⟨?_, differentiableAt_threeStageMaxAbsSmoothForm d⟩
  obtain ⟨hz0, _, _⟩ := threeStageMaxAbsSmoothForm_switchVec d x
  have hx0 : x 0 = -1 := rfl
  rw [hz0, hx0]
  norm_num

end Example12

/-! ### Examples 1.3 and 1.5: Mifflin II -/

section MifflinII

/-- Explicit $C^d$ abs-smooth form on `EuclideanSpace ℝ (Fin 2)` with `2` switching variables
`z_0(x) = x_0^2 + x_1^2 - 1` and `z_1(x) = |z_0(x)|` representing the Mifflin II function
`f(x) = -x_0 + 2(x_0^2 + x_1^2 - 1) + 1.75 |x_0^2 + x_1^2 - 1|` (Example 1.3). -/
@[nolint defsWithUnderscore]
noncomputable def mifflinIIForm (d : ℕ) : AbsSmoothForm d 2 2 where
  switchFun p := WithLp.toLp 2 ![p.1 0 ^ 2 + p.1 1 ^ 2 - 1, p.2.2 0]
  outFun p := -p.1 0 + 2 * p.2 0 + (7 / 4 : ℝ) * p.2 1
  contDiff_switchFun := by
    let c0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ p.1 0 ^ 2 + p.1 1 ^ 2 - 1
    let c1 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ p.2.2 0
    have hx0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.1 0) :=
      (contDiff_coord (0 : Fin 2)).comp contDiff_fst
    have hx1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.1 1) :=
      (contDiff_coord (1 : Fin 2)).comp contDiff_fst
    have hw0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.2.2 0) :=
      (contDiff_coord (0 : Fin 2)).comp (contDiff_snd.comp contDiff_snd)
    have hc0 : ContDiff ℝ d c0 := ((hx0.pow 2).add (hx1.pow 2)).sub contDiff_const
    have hc1 : ContDiff ℝ d c1 := hw0
    let L0 : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun r ↦ WithLp.toLp 2 ![r, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    let L1 : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun r ↦ WithLp.toLp 2 ![0, r]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    have hsum :
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![p.1 0 ^ 2 + p.1 1 ^ 2 - 1, p.2.2 0]) =
        fun p ↦ L0.toContinuousLinearMap (c0 p) + L1.toContinuousLinearMap (c1 p) := by
      ext p i
      fin_cases i <;> simp [L0, L1, c0, c1]
    rw [hsum]
    exact (L0.toContinuousLinearMap.contDiff.comp hc0).add
      (L1.toContinuousLinearMap.contDiff.comp hc1)
  contDiff_outFun := by
    have hx0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0) :=
      (contDiff_coord (0 : Fin 2)).comp contDiff_fst
    have hz0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
      (contDiff_coord (0 : Fin 2)).comp contDiff_snd
    have hz1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
      (contDiff_coord (1 : Fin 2)).comp contDiff_snd
    exact (hx0.neg.add (contDiff_const.mul hz0)).add (contDiff_const.mul hz1)
  strictLowerTriangular i x z z' w w' h := by
    fin_cases i
    · rfl
    · have h0 := (h 0 (by decide)).2
      simp [h0]

/-- Explicit switching coordinates of `mifflinIIForm d` (Example 1.3). -/
theorem mifflinIIForm_switchVec (d : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (mifflinIIForm d).switchVec x 0 = x 0 ^ 2 + x 1 ^ 2 - 1 ∧
      (mifflinIIForm d).switchVec x 1 = |x 0 ^ 2 + x 1 ^ 2 - 1| := by
  have hz0 : (mifflinIIForm d).switchVec x 0 = x 0 ^ 2 + x 1 ^ 2 - 1 := by
    rw [(mifflinIIForm d).switchVec_eq x]
    rfl
  have hz1 : (mifflinIIForm d).switchVec x 1 = |x 0 ^ 2 + x 1 ^ 2 - 1| := by
    rw [(mifflinIIForm d).switchVec_eq x]
    have h1 : (mifflinIIForm d).switchFun
        (x, (mifflinIIForm d).switchVec x, euclidAbs ((mifflinIIForm d).switchVec x)) 1 =
        |(mifflinIIForm d).switchVec x 0| := rfl
    rw [h1, hz0]
  exact ⟨hz0, hz1⟩

/-- Scalar evaluation of `mifflinIIForm d` equals the Mifflin II objective (Example 1.3). -/
theorem mifflinIIForm_eval (d : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (mifflinIIForm d).eval x =
      -x 0 + 2 * (x 0 ^ 2 + x 1 ^ 2 - 1) + (7 / 4 : ℝ) * |x 0 ^ 2 + x 1 ^ 2 - 1| := by
  obtain ⟨hz0, hz1⟩ := mifflinIIForm_switchVec d x
  rw [AbsSmoothForm.eval_apply]
  change -x 0 + 2 * (mifflinIIForm d).switchVec x 0 +
    (7 / 4 : ℝ) * (mifflinIIForm d).switchVec x 1 = _
  rw [hz0, hz1]

/-- The Mifflin II function is $C^d$ abs-smooth for all `1 ≤ d` (Example 1.3). -/
theorem isAbsSmooth_mifflinII {d : ℕ} (hd : 1 ≤ d) :
    IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -x 0 + 2 * (x 0 ^ 2 + x 1 ^ 2 - 1) + (7 / 4 : ℝ) * |x 0 ^ 2 + x 1 ^ 2 - 1|) := by
  rw [← funext (mifflinIIForm_eval d)]
  exact (mifflinIIForm d).isAbsSmooth hd

/-- Closed-form incremental abs-linearization `Δf(x̄; Δx)` of Mifflin II at base point
`xBar` and step `dx` (Example 1.5). -/
@[nolint defsWithUnderscore]
noncomputable def mifflinIIAbsLinearize (xBar dx : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -dx 0 + 2 * (2 * xBar 0 * dx 0 + 2 * xBar 1 * dx 1) +
    (7 / 4 : ℝ) *
      (|xBar 0 ^ 2 + xBar 1 ^ 2 - 1 + 2 * xBar 0 * dx 0 + 2 * xBar 1 * dx 1| -
        |xBar 0 ^ 2 + xBar 1 ^ 2 - 1|)

/-- For every base point `xBar`, the Mifflin II abs-linearization
`dx ↦ mifflinIIAbsLinearize xBar dx` is globally convex on `ℝ²` (Example 1.5, Section 3). -/
theorem convexOn_mifflinIIAbsLinearize (xBar : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (mifflinIIAbsLinearize xBar) := by
  let aLin : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-1 + 4 * xBar 0, 4 * xBar 1]
  let cLin : ℝ := -((7 / 4 : ℝ) * |xBar 0 ^ 2 + xBar 1 ^ 2 - 1|)
  let aAbs : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![2 * xBar 0, 2 * xBar 1]
  let cAbs : ℝ := xBar 0 ^ 2 + xBar 1 ^ 2 - 1
  have heq : mifflinIIAbsLinearize xBar =
      (fun dx ↦ inner ℝ aLin dx + cLin) +
        (7 / 4 : ℝ) • (fun dx ↦ |inner ℝ aAbs dx + cAbs|) := by
    ext dx
    dsimp only [mifflinIIAbsLinearize, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      aLin, cLin, aAbs, cAbs]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  rw [heq]
  exact (convexOn_affine aLin cLin).add ((convexOn_abs_affine aAbs cAbs).smul (by norm_num))

/-- The incremental abs-linearization of `mifflinIIForm d` equals `mifflinIIAbsLinearize`
(Example 1.5). -/
theorem mifflinIIForm_absLinearize (d : ℕ) (xBar dx : EuclideanSpace ℝ (Fin 2)) :
    (mifflinIIForm d).absLinearize xBar dx = mifflinIIAbsLinearize xBar dx := by
  let zBar := (mifflinIIForm d).switchVec xBar
  let p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (xBar, zBar, euclidAbs zBar)
  let cx0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let cx1 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let cw0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let L0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let L1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let Df0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      ℝ :=
    (((2 : ℕ) • cx0 p₀ ^ (2 - 1)) • cx0) + (((2 : ℕ) • cx1 p₀ ^ (2 - 1)) • cx1)
  let Df : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    Df0.smulRight L0 + cw0.smulRight L1
  have hF : HasFDerivAt (mifflinIIForm d).switchFun Df p₀ := by
    have hsw : (mifflinIIForm d).switchFun =
        fun p ↦ (cx0 p ^ 2 + cx1 p ^ 2 - 1) • L0 + cw0 p • L1 := by
      ext p i
      fin_cases i <;> simp [mifflinIIForm, cx0, cx1, cw0, L0, L1]
    rw [hsw]
    have hq : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          cx0 p ^ 2 + cx1 p ^ 2 - 1) Df0 p₀ :=
      ((cx0.hasFDerivAt.pow 2).add (cx1.hasFDerivAt.pow 2)).sub_const 1
    have hs0 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (cx0 p ^ 2 + cx1 p ^ 2 - 1) • L0) (Df0.smulRight L0) p₀ :=
      hq.smul_const L0
    have hs1 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          cw0 p • L1) (cw0.smulRight L1) p₀ :=
      cw0.hasFDerivAt.smul_const L1
    exact hs0.add hs1
  let zLin := ((mifflinIIForm d).absLinearizeForm xBar).switchVec dx
  have hsub := (mifflinIIForm d).absLinearizeForm_switchVec_sub_eq_fderiv xBar dx
  rw [hF.fderiv, ← (mifflinIIForm d).switchVec_eq xBar] at hsub
  obtain ⟨hz0, hz1⟩ := mifflinIIForm_switchVec d xBar
  have hzLin0 :
      zLin 0 = xBar 0 ^ 2 + xBar 1 ^ 2 - 1 + 2 * xBar 0 * dx 0 + 2 * xBar 1 * dx 1 := by
    have h0 := congrFun (congrArg WithLp.ofLp hsub) 0
    change zLin 0 =
      ((mifflinIIForm d).switchVec xBar) 0 +
        Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) 0 at h0
    simp only [Df, Df0, L0, L1, cx0, cx1, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, p₀] at h0
    change zLin 0 = zBar 0 + ((2 * xBar 0 * dx 0 + 2 * xBar 1 * dx 1) * 1 +
      cw0 (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) * 0) at h0
    rw [hz0] at h0
    linarith
  have hzLin1 :
      zLin 1 = |xBar 0 ^ 2 + xBar 1 ^ 2 - 1 + 2 * xBar 0 * dx 0 + 2 * xBar 1 * dx 1| := by
    have h1 := congrFun (congrArg WithLp.ofLp hsub) 1
    change zLin 1 =
      ((mifflinIIForm d).switchVec xBar) 1 +
        Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) 1 at h1
    simp only [Df, L0, L1, cw0, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at h1
    change zLin 1 = ((mifflinIIForm d).switchVec xBar) 1 +
      (Df0 (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) * 0 +
        (euclidAbs zLin - euclidAbs zBar) 0 * 1) at h1
    simp only [PiLp.sub_apply, euclidAbs_apply] at h1
    rw [hz0, hz1, hzLin0] at h1
    linarith
  let Dg : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) +
      ((2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) +
        (7 / 4 : ℝ) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))))
  have hG : HasFDerivAt (mifflinIIForm d).outFun Dg (xBar, zBar) := by
    have hout : (mifflinIIForm d).outFun = Dg := by
      ext q
      simp only [mifflinIIForm, Dg, add_apply, neg_apply, smul_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      change -q.1 0 + 2 * q.2 0 + 7 / 4 * q.2 1 =
        -q.1 0 + (2 * q.2 0 + 7 / 4 * q.2 1)
      ring
    rw [hout]
    exact Dg.hasFDerivAt
  rw [(mifflinIIForm d).absLinearize_eq_fderiv_outFun xBar dx, hG.fderiv]
  change Dg (dx, zLin - zBar) = mifflinIIAbsLinearize xBar dx
  simp only [Dg, add_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  change -dx 0 + (2 * (zLin 0 - zBar 0) + 7 / 4 * (zLin 1 - zBar 1)) =
    mifflinIIAbsLinearize xBar dx
  rw [hz0, hz1, hzLin0, hzLin1]
  dsimp only [mifflinIIAbsLinearize]
  ring

/-- Global convexity of `(mifflinIIForm d).absLinearize xBar` on `ℝ²` (Example 1.5). -/
theorem convexOn_mifflinIIForm_absLinearize (d : ℕ) (xBar : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ ((mifflinIIForm d).absLinearize xBar) := by
  rw [funext (mifflinIIForm_absLinearize d xBar)]
  exact convexOn_mifflinIIAbsLinearize xBar

end MifflinII

/-! ### Sections 4.1 & 4.2.3–4.2.4: Rosenbrock-Nesterov I/II and Chained Crescent 1 -/

section NonlinearBenchmarks

/-- Rosenbrock-Nesterov II piecewise linear test objective
`ψ(x) = (1/4)|x_0 - 1| + ∑_{i=0}^{n-2} |x_{i+1} - 2|x_i| + 1|` (Section 4.1). -/
@[nolint defsWithUnderscore]
noncomputable def rosenbrockNesterovIIFun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (if h : 0 < n then (1 / 4 : ℝ) * |x ⟨0, h⟩ - 1| else 0) +
    ∑ i : Fin (n - 1), |x ⟨i.1 + 1, by omega⟩ - 2 * |x ⟨i.1, by omega⟩| + 1|

/-- Rosenbrock-Nesterov II is $C^d$ abs-smooth for all `1 ≤ d` and `n : ℕ`. -/
theorem isAbsSmooth_rosenbrockNesterovIIFun {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsAbsSmooth d (rosenbrockNesterovIIFun n) := by
  have hfirst : IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦
      if h : 0 < n then (1 / 4 : ℝ) * |x ⟨0, h⟩ - 1| else 0) := by
    split_ifs with hn
    · exact ((IsAbsSmooth.of_contDiff hd (contDiff_coord ⟨0, hn⟩)).sub hd
        (IsAbsSmooth.of_contDiff hd contDiff_const)).abs hd |>.smul hd (1 / 4 : ℝ)
    · exact IsAbsSmooth.of_contDiff hd contDiff_const
  have hsum : IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin (n - 1), |x ⟨i.1 + 1, by omega⟩ - 2 * |x ⟨i.1, by omega⟩| + 1|) := by
    suffices h : ∀ s : Finset (Fin (n - 1)),
        IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ i ∈ s, |x ⟨i.1 + 1, by omega⟩ - 2 * |x ⟨i.1, by omega⟩| + 1|) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (IsAbsSmooth.of_contDiff hd contDiff_const :
          IsAbsSmooth d (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)))
    | insert i s hi ih =>
        have hsplit :
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              ∑ j ∈ insert i s, |x ⟨j.1 + 1, by omega⟩ - 2 * |x ⟨j.1, by omega⟩| + 1|) =
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              |x ⟨i.1 + 1, by omega⟩ - 2 * |x ⟨i.1, by omega⟩| + 1|) +
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              ∑ j ∈ s, |x ⟨j.1 + 1, by omega⟩ - 2 * |x ⟨j.1, by omega⟩| + 1|) := by
          ext x
          exact Finset.sum_insert hi
        rw [hsplit]
        have hterm : IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦
            |x ⟨i.1 + 1, by omega⟩ - 2 * |x ⟨i.1, by omega⟩| + 1|) := by
          have ha := IsAbsSmooth.of_contDiff hd (contDiff_coord (n := n) ⟨i.1 + 1, by omega⟩)
          have hb := ((IsAbsSmooth.of_contDiff hd
            (contDiff_coord (n := n) ⟨i.1, by omega⟩)).abs hd).smul hd (2 : ℝ)
          exact ((ha.sub hd hb).add hd (IsAbsSmooth.of_contDiff hd contDiff_const)).abs hd
        exact hterm.add hd ih
  exact hfirst.add hd hsum

/-- The all-ones vector `(1, ..., 1)` is a global minimizer of `rosenbrockNesterovIIFun n` on
`ℝ^n` with optimal value `0` (Section 4.1, line 1222). -/
theorem isMinOn_rosenbrockNesterovIIFun_ones (n : ℕ) :
    let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    rosenbrockNesterovIIFun n xStar = 0 ∧ IsMinOn (rosenbrockNesterovIIFun n) Set.univ xStar := by
  intro xStar
  have hval : rosenbrockNesterovIIFun n xStar = 0 := by
    simp only [rosenbrockNesterovIIFun, xStar, sub_self, abs_zero, mul_zero,
      dite_eq_ite, ite_self, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    norm_num
  refine ⟨hval, fun x _ ↦ ?_⟩
  rw [hval]
  have h1 : 0 ≤ if h : 0 < n then (1 / 4 : ℝ) * |x ⟨0, h⟩ - 1| else 0 := by
    split_ifs <;> positivity
  have h2 : 0 ≤ ∑ i : Fin (n - 1),
      |x ⟨i.1 + 1, by omega⟩ - 2 * |x ⟨i.1, by omega⟩| + 1| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact add_nonneg h1 h2

/-- Nonconvex Rosenbrock-Nesterov I objective
`f(x) = (1/4)(x_0 - 1)^2 + ∑_{i=0}^{n-2} |x_{i+1} - 2 x_i^2 + 1|` (Section 4.2.3). -/
@[nolint defsWithUnderscore]
noncomputable def rosenbrockNesterovIFun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (if h : 0 < n then (1 / 4 : ℝ) * (x ⟨0, h⟩ - 1) ^ 2 else 0) +
    ∑ i : Fin (n - 1), |x ⟨i.1 + 1, by omega⟩ - 2 * x ⟨i.1, by omega⟩ ^ 2 + 1|

/-- Nonconvex Rosenbrock-Nesterov I is $C^d$ abs-smooth for all `1 ≤ d` and `n : ℕ`. -/
theorem isAbsSmooth_rosenbrockNesterovIFun {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsAbsSmooth d (rosenbrockNesterovIFun n) := by
  have hfirst : IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦
      if h : 0 < n then (1 / 4 : ℝ) * (x ⟨0, h⟩ - 1) ^ 2 else 0) := by
    split_ifs with hn
    · exact IsAbsSmooth.of_contDiff hd
        (contDiff_const.mul (((contDiff_coord ⟨0, hn⟩).sub contDiff_const).pow 2))
    · exact IsAbsSmooth.of_contDiff hd contDiff_const
  have hsum : IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin (n - 1), |x ⟨i.1 + 1, by omega⟩ - 2 * x ⟨i.1, by omega⟩ ^ 2 + 1|) := by
    suffices h : ∀ s : Finset (Fin (n - 1)),
        IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ i ∈ s, |x ⟨i.1 + 1, by omega⟩ - 2 * x ⟨i.1, by omega⟩ ^ 2 + 1|) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (IsAbsSmooth.of_contDiff hd contDiff_const :
          IsAbsSmooth d (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)))
    | insert i s hi ih =>
        have hsplit :
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              ∑ j ∈ insert i s, |x ⟨j.1 + 1, by omega⟩ - 2 * x ⟨j.1, by omega⟩ ^ 2 + 1|) =
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              |x ⟨i.1 + 1, by omega⟩ - 2 * x ⟨i.1, by omega⟩ ^ 2 + 1|) +
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              ∑ j ∈ s, |x ⟨j.1 + 1, by omega⟩ - 2 * x ⟨j.1, by omega⟩ ^ 2 + 1|) := by
          ext x
          exact Finset.sum_insert hi
        rw [hsplit]
        have hpoly : ContDiff ℝ d (fun x : EuclideanSpace ℝ (Fin n) ↦
            x ⟨i.1 + 1, by omega⟩ - 2 * x ⟨i.1, by omega⟩ ^ 2 + 1) :=
          ((contDiff_coord (n := n) ⟨i.1 + 1, by omega⟩).sub
            (contDiff_const.mul ((contDiff_coord (n := n) ⟨i.1, by omega⟩).pow 2))).add
            contDiff_const
        exact ((IsAbsSmooth.of_contDiff hd hpoly).abs hd).add hd ih
  exact hfirst.add hd hsum

/-- The all-ones vector `(1, ..., 1)` is a global minimizer of `rosenbrockNesterovIFun n` on
`ℝ^n` with optimal value `0` (Section 4.2.3, line 1536). -/
theorem isMinOn_rosenbrockNesterovIFun_ones (n : ℕ) :
    let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    rosenbrockNesterovIFun n xStar = 0 ∧ IsMinOn (rosenbrockNesterovIFun n) Set.univ xStar := by
  intro xStar
  have hval : rosenbrockNesterovIFun n xStar = 0 := by
    simp only [rosenbrockNesterovIFun, xStar, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, dite_eq_ite, ite_self, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    norm_num
  refine ⟨hval, fun x _ ↦ ?_⟩
  rw [hval]
  have h1 : 0 ≤ if h : 0 < n then (1 / 4 : ℝ) * (x ⟨0, h⟩ - 1) ^ 2 else 0 := by
    split_ifs <;> positivity
  have h2 : 0 ≤ ∑ i : Fin (n - 1),
      |x ⟨i.1 + 1, by omega⟩ - 2 * x ⟨i.1, by omega⟩ ^ 2 + 1| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact add_nonneg h1 h2

/-- Nonconvex Chained Crescent 1 objective `f(x) = max(f₁(x), f₂(x))` (Section 4.2.4). -/
@[nolint defsWithUnderscore]
noncomputable def chainedCrescent1Fun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max
    (∑ i : Fin (n - 1),
      (x ⟨i.1, by omega⟩ ^ 2 + (x ⟨i.1 + 1, by omega⟩ - 1) ^ 2 + x ⟨i.1 + 1, by omega⟩ - 1))
    (∑ i : Fin (n - 1),
      (-x ⟨i.1, by omega⟩ ^ 2 - (x ⟨i.1 + 1, by omega⟩ - 1) ^ 2 + x ⟨i.1 + 1, by omega⟩ + 1))

/-- Nonconvex Chained Crescent 1 is $C^d$ abs-smooth for all `1 ≤ d` and `n : ℕ`. -/
theorem isAbsSmooth_chainedCrescent1Fun {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsAbsSmooth d (chainedCrescent1Fun n) := by
  let cOne : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ (1 : ℝ)
  have hcOne : ContDiff ℝ d cOne := contDiff_const
  have hf1 : ContDiff ℝ d (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin (n - 1),
        (x ⟨i.1, by omega⟩ ^ 2 + (x ⟨i.1 + 1, by omega⟩ - 1) ^ 2 +
          x ⟨i.1 + 1, by omega⟩ - 1)) := by
    refine ContDiff.sum fun i _ ↦ ?_
    have ha := (contDiff_coord (d := d) (n := n) ⟨i.1, by omega⟩).pow 2
    have hb := ((contDiff_coord (d := d) (n := n) ⟨i.1 + 1, by omega⟩).sub hcOne).pow 2
    have hc := contDiff_coord (d := d) (n := n) ⟨i.1 + 1, by omega⟩
    exact ((ha.add hb).add hc).sub hcOne
  have hf2 : ContDiff ℝ d (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin (n - 1),
        (-x ⟨i.1, by omega⟩ ^ 2 - (x ⟨i.1 + 1, by omega⟩ - 1) ^ 2 +
          x ⟨i.1 + 1, by omega⟩ + 1)) := by
    refine ContDiff.sum fun i _ ↦ ?_
    have ha := ((contDiff_coord (d := d) (n := n) ⟨i.1, by omega⟩).pow 2).neg
    have hb := ((contDiff_coord (d := d) (n := n) ⟨i.1 + 1, by omega⟩).sub hcOne).pow 2
    have hc := contDiff_coord (d := d) (n := n) ⟨i.1 + 1, by omega⟩
    exact ((ha.sub hb).add hc).add hcOne
  exact (IsAbsSmooth.of_contDiff hd hf1).max hd (IsAbsSmooth.of_contDiff hd hf2)

end NonlinearBenchmarks

end Papers.arxiv_2303_09881
