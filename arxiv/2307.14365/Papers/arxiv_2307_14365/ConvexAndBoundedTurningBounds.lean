module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
   univalent functions", arXiv:2307.14365, https://arxiv.org/abs/2307.14365. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14365.Coefficients

import Papers.arxiv_2307_14365.ChoKimSugawa
import Papers.arxiv_2307_14365.Extremals
import Papers.arxiv_2307_14365.Preliminaries

/-!
# Sharp Hankel Determinant Bounds for $\mathcal{S}^c(1/2)$ and $\mathcal{R}(1/2)$

Formalization of Sections 4 and 5 (Theorems 4.1 and 5.1) of Sanju Mandal and Molla Basir Ahamed,
*Second Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
univalent functions* (`arXiv:2307.14365`), under standard Lean axioms.

## Main declarations

- Carathéodory bridges and coefficient representations for `Complex.IsConvexOfOrder (1 / 2)`:
  `isNormalizedCaratheodory_convexHalf`, `taylorCoeffs_of_isConvexOfOrder_half`,
  `hankel21InvLogCoeff_eq_caratheodory_of_isConvexOfOrder_half`,
  `exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isConvexOfOrder_half`.
- Sharp bound for convex functions of order `1 / 2`:
  `norm_hankel21InvLogCoeff_le_of_isConvexOfOrder_half`,
  `sharp_hankel21InvLogCoeff_isConvexOfOrder_half`.
- Carathéodory bridges and coefficient representations for `IsBoundedTurningOfOrder (1 / 2)`:
  `isNormalizedCaratheodory_boundedTurningHalf`,
  `taylorCoeffs_of_isBoundedTurningOfOrder_half`,
  `hankel21InvLogCoeff_eq_caratheodory_of_isBoundedTurningOfOrder_half`,
  `exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isBoundedTurningOfOrder_half`.
- Sharp bound for bounded turning functions of order `1 / 2`:
  `norm_hankel21InvLogCoeff_le_of_isBoundedTurningOfOrder_half`,
  `sharp_hankel21InvLogCoeff_isBoundedTurningOfOrder_half`.

## Source correspondence

In `main.tex` (Sections 4–5):

- `\label{th-2.3}` (`\eqref{eq-4.1}`): `norm_hankel21InvLogCoeff_le_of_isConvexOfOrder_half`,
  `sharp_hankel21InvLogCoeff_isConvexOfOrder_half`.
- `\eqref{eq-4.2}`–`\eqref{eq-4.5}`: `isNormalizedCaratheodory_convexHalf`,
  `taylorCoeffs_of_isConvexOfOrder_half`,
  `hankel21InvLogCoeff_eq_caratheodory_of_isConvexOfOrder_half`,
  `exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isConvexOfOrder_half`.
- `\label{th-5.1}` (`\eqref{eq-5.1}`):
  `norm_hankel21InvLogCoeff_le_of_isBoundedTurningOfOrder_half`,
  `sharp_hankel21InvLogCoeff_isBoundedTurningOfOrder_half`.
- `\eqref{eq-5.2}`–`\eqref{eq-5.5}`: `isNormalizedCaratheodory_boundedTurningHalf`,
  `taylorCoeffs_of_isBoundedTurningOfOrder_half`,
  `hankel21InvLogCoeff_eq_caratheodory_of_isBoundedTurningOfOrder_half`,
  `exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isBoundedTurningOfOrder_half`.

## Formalization Notes

None (the internal cross-reference typos in `main.tex` Section 5 referring to `\eqref{eq-4.3}`
and `\eqref{eq-4.4}` instead of `\eqref{eq-5.3}` and `\eqref{eq-5.4}` have no effect on the
mathematical statements or proofs).
-/

public section

open Complex Metric Set Filter Topology

namespace Papers.arxiv_2307_14365

section Helpers

private lemma hasDerivAt_iteratedDeriv_disc {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) :
    HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F z) z := by
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k F) (Metric.ball 0 1) := fun k ↦ by
    induction k with
    | zero => simpa using hF
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball
  rw [iteratedDeriv_succ]
  exact ((hdiff n).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

private lemma norm_hankel_case3_le {K A B C : ℝ} {τ₂ τ₃ : ℂ}
    (hK : 0 ≤ K) (hτ₂ : ‖τ₂‖ ≤ 1) (hτ₃ : ‖τ₃‖ ≤ 1)
    (hAC : 0 ≤ A * C) (hB : 2 * (1 - |C|) ≤ |B|) :
    ‖(K : ℂ) * (((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
        ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)‖ ≤ K * (|A| + |B| + |C|) := by
  have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
  have htri :
      ‖((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
          ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤
        choKimSugawaObj A B C τ₂ := by
    have hrem : ‖((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1τ₂]
      exact mul_le_of_le_one_right h1τ₂ hτ₃
    rw [choKimSugawaObj_apply]
    linarith [norm_add_le ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2)
      (((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)]
  have hcks := htri.trans (choKimSugawaObj_le_add_of_mul_nonneg hτ₂ hAC hB)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left hcks hK

private lemma deriv_comp_mul_const_of_ne_zero {u : ℂ} (hu : u ≠ 0) (g : ℂ → ℂ) (z : ℂ) :
    deriv (fun w ↦ g (u * w)) z = u * deriv g (u * z) := by
  by_cases hg : DifferentiableAt ℂ g (u * z)
  · have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hcomp : HasDerivAt (fun w ↦ g (u * w)) (deriv g (u * z) * u) z :=
      hg.hasDerivAt.comp z hlin
    rw [hcomp.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℂ (fun w ↦ g (u * w)) z := fun hcomp ↦ by
      have hcomp' : DifferentiableAt ℂ
          ((fun w ↦ g (u * w)) ∘ fun w ↦ u⁻¹ * w) (u * z) := by
        have hz' : u⁻¹ * (u * z) = z := inv_mul_cancel_left₀ hu z
        rw [← hz'] at hcomp
        exact hcomp.comp (u * z) (differentiableAt_id.const_mul u⁻¹)
      have hfun : ((fun w ↦ g (u * w)) ∘ fun w ↦ u⁻¹ * w) = g :=
        funext fun w ↦ by simp [mul_inv_cancel_left₀ hu]
      rw [hfun] at hcomp'
      exact hg hcomp'
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hg, mul_zero]

private lemma deriv_rotMap_eq {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    deriv (rotMap u f) z = deriv f (u * z) := by
  rw [rotMap_def, deriv_const_mul_field, deriv_comp_mul_const_of_ne_zero hu]
  field_simp [hu]

private lemma deriv_deriv_rotMap_eq {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    deriv (deriv (rotMap u f)) z = u * deriv (deriv f) (u * z) := by
  rw [show deriv (rotMap u f) = fun w ↦ deriv f (u * w) from funext (deriv_rotMap_eq hu f)]
  exact deriv_comp_mul_const_of_ne_zero hu (deriv f) z

end Helpers

/-! ### Section 4: Sharp Hankel bound for $\mathcal{S}^c(1/2)$ -/

section ConvexHalf

private lemma logDerivNormalized_id_mul_deriv {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (z : ℂ) :
    Complex.logDerivNormalized (fun w ↦ w * deriv f w) z =
      1 + z * deriv (deriv f) z / deriv f z := by
  let g : ℂ → ℂ := fun w ↦ w * deriv f w
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hd0 : HasDerivAt g (deriv f 0) 0 := by
    have h0 := (hf1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    simpa [g] using (hasDerivAt_id' (0 : ℂ)).fun_mul h0
  have hdslope : dslope g 0 = deriv f := by
    ext w
    by_cases hw : w = 0
    · subst hw; rw [dslope_same, hd0.deriv]
    · rw [dslope_of_ne _ hw, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hw]
  rw [Complex.logDerivNormalized_def, hdslope]

/-- Carathéodory bridge for convex functions of order `1 / 2`: if
`f ∈ Complex.IsConvexOfOrder (1 / 2)`, then
`z ↦ 2 * (1 + z * deriv (deriv f) z / deriv f z) - 1` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_convexHalf {f : ℂ → ℂ}
    (hf : Complex.IsConvexOfOrder (1 / 2) f) :
    Complex.IsNormalizedCaratheodory
      (fun z ↦ 2 * (1 + z * deriv (deriv f) z / deriv f z) - 1) := by
  have hg : Complex.IsStarlikeOfOrder (1 / 2) (fun w ↦ w * deriv f w) :=
    (Complex.isConvexOfOrder_iff_isStarlikeOfOrder.mp hf).2
  have hcar := hg.isNormalizedCaratheodory
  have heq :
      (fun z ↦
        (Complex.logDerivNormalized (fun w ↦ w * deriv f w) z - ((1 / 2 : ℝ) : ℂ)) /
          ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) =
        fun z ↦ 2 * (1 + z * deriv (deriv f) z / deriv f z) - 1 := by
    ext z
    rw [logDerivNormalized_id_mul_deriv hf.isNormalizedAnalytic z]
    push_cast
    ring
  rwa [heq] at hcar

/-- Coefficient identities expressing `taylorCoeffZero f 2`, `taylorCoeffZero f 3`, and
`taylorCoeffZero f 4` in terms of the associated normalized Carathéodory function `p` for
`f ∈ Complex.IsConvexOfOrder (1 / 2)`. -/
theorem taylorCoeffs_of_isConvexOfOrder_half {f p : ℂ → ℂ}
    (hf : Complex.IsConvexOfOrder (1 / 2) f)
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = (p z + 1) / 2) :
    Complex.taylorCoeffZero f 2 = deriv p 0 / 4 ∧
      Complex.taylorCoeffZero f 3 =
        (2 * (iteratedDeriv 2 p 0 / 2) + (deriv p 0) ^ 2) / 24 ∧
      Complex.taylorCoeffZero f 4 =
        (8 * (iteratedDeriv 3 p 0 / 6) + 6 * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
          (deriv p 0) ^ 3) / 192 := by
  have hfA := hf.isNormalizedAnalytic
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (Complex.isNormalizedCaratheodory_iff.mp hp).2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_f := hasDerivAt_iteratedDeriv_disc hfA.differentiableOn
  have hd_p := hasDerivAt_iteratedDeriv_disc hp_diff
  have hode0 :
      (fun z ↦ 2 * z * iteratedDeriv 2 f z) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (p z - 1) * iteratedDeriv 1 f z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hdiv : z * deriv (deriv f) z / deriv f z = (p z - 1) / 2 := by
      linear_combination hode z hz
    have hne : deriv f z ≠ 0 := hf.deriv_ne_zero hz
    have hmul : 2 * z * deriv (deriv f) z = (p z - 1) * deriv f z := by
      have h' := congrArg (· * (2 * deriv f z)) hdiv
      field_simp [hne] at h'
      linear_combination h'
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hmul
  have h2w : ∀ w : ℂ, HasDerivAt (fun t : ℂ ↦ 2 * t) 2 w := fun w ↦ by
    simpa using (hasDerivAt_id' w).const_mul (2 : ℂ)
  have hode1 :
      (fun z ↦ 2 * iteratedDeriv 2 f z + 2 * z * iteratedDeriv 3 f z) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ iteratedDeriv 1 p z * iteratedDeriv 1 f z +
          (p z - 1) * iteratedDeriv 2 f z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hode0.eventuallyEq_nhds] with z hz heq
    have hL := (h2w z).fun_mul (hd_f z hz 2)
    have hR := ((hd_p z hz 0).sub_const 1).fun_mul (hd_f z hz 1)
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    simp only [iteratedDeriv_zero] at hEq
    exact hEq
  have hode2 :
      (fun z ↦ 4 * iteratedDeriv 3 f z + 2 * z * iteratedDeriv 4 f z) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ iteratedDeriv 2 p z * iteratedDeriv 1 f z +
          2 * iteratedDeriv 1 p z * iteratedDeriv 2 f z +
          (p z - 1) * iteratedDeriv 3 f z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hode1.eventuallyEq_nhds] with z hz heq
    have hL := ((hd_f z hz 2).const_mul 2).fun_add ((h2w z).fun_mul (hd_f z hz 3))
    have hR := ((hd_p z hz 1).fun_mul (hd_f z hz 1)).fun_add
      (((hd_p z hz 0).sub_const 1).fun_mul (hd_f z hz 2))
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    simp only [iteratedDeriv_zero] at hEq
    linear_combination hEq
  have hf1 : iteratedDeriv 1 f 0 = 1 := by rw [iteratedDeriv_one]; exact hfA.deriv_zero
  have hf2 : iteratedDeriv 2 f 0 = deriv p 0 / 2 := by
    have h := hode1.self_of_nhds; dsimp only at h
    rw [hp0, hf1, iteratedDeriv_one] at h; linear_combination h / 2
  have hf3 : iteratedDeriv 3 f 0 = (iteratedDeriv 2 p 0 + (deriv p 0) ^ 2) / 4 := by
    have h := hode2.self_of_nhds; dsimp only at h
    rw [hp0, hf1, hf2, iteratedDeriv_one] at h; linear_combination h / 4
  have hf4 : 6 * iteratedDeriv 4 f 0 =
      iteratedDeriv 3 p 0 + 3 * iteratedDeriv 2 p 0 * iteratedDeriv 2 f 0 +
        3 * deriv p 0 * iteratedDeriv 3 f 0 := by
    have hL := ((hd_f 0 h0 3).const_mul 4).fun_add ((h2w 0).fun_mul (hd_f 0 h0 4))
    have hR := (((hd_p 0 h0 2).fun_mul (hd_f 0 h0 1)).fun_add
      (((hd_p 0 h0 1).const_mul 2).fun_mul (hd_f 0 h0 2))).fun_add
      (((hd_p 0 h0 0).sub_const 1).fun_mul (hd_f 0 h0 3))
    have hEq := hL.deriv.symm.trans (hode2.deriv_eq.trans hR.deriv)
    simp only [iteratedDeriv_zero, zero_add, hp0, hf1, iteratedDeriv_one, sub_self, mul_zero,
      zero_mul, add_zero, mul_one] at hEq
    linear_combination hEq
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.taylorCoeffZero_def, Nat.factorial]; push_cast; rw [hf2]; ring
  · simp only [Complex.taylorCoeffZero_def, Nat.factorial]; push_cast; rw [hf3]; ring
  · simp only [Complex.taylorCoeffZero_def, Nat.factorial]; push_cast
    rw [hf2, hf3] at hf4; linear_combination hf4 / 144

/-- Second Hankel determinant `hankel21InvLogCoeff f` expressed in terms of the first three
Carathéodory coefficients of `p` for `f ∈ Complex.IsConvexOfOrder (1 / 2)`. -/
theorem hankel21InvLogCoeff_eq_caratheodory_of_isConvexOfOrder_half {f p : ℂ → ℂ}
    (hf : Complex.IsConvexOfOrder (1 / 2) f)
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = (p z + 1) / 2) :
    hankel21InvLogCoeff f =
      (1 / 36864 : ℂ) *
        (11 * (deriv p 0) ^ 4 -
          40 * (deriv p 0) ^ 2 * (iteratedDeriv 2 p 0 / 2) -
          64 * (iteratedDeriv 2 p 0 / 2) ^ 2 +
          96 * deriv p 0 * (iteratedDeriv 3 p 0 / 6)) := by
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffs_of_isConvexOfOrder_half hf hp hode
  rw [hankel21InvLogCoeff_eq_taylorCoeffZero hf.isNormalizedAnalytic, ha2, ha3, ha4]
  ring

/-- Libera–Złotkiewicz parameterization of `hankel21InvLogCoeff f` for
`f ∈ Complex.IsConvexOfOrder (1 / 2)` when `deriv p 0` is real and nonnegative. -/
theorem exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isConvexOfOrder_half
    {f p : ℂ → ℂ} (hf : Complex.IsConvexOfOrder (1 / 2) f)
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = (p z + 1) / 2)
    (him : (deriv p 0).im = 0) (hre : 0 ≤ (deriv p 0).re) :
    ∃ (τ₁ : ℝ) (τ₂ τ₃ : ℂ), 0 ≤ τ₁ ∧ τ₁ ≤ 1 ∧ ‖τ₂‖ ≤ 1 ∧ ‖τ₃‖ ≤ 1 ∧
      hankel21InvLogCoeff f =
        (1 / 2304 : ℂ) *
          (-(τ₁ : ℂ) ^ 4 - 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            8 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((2 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
            24 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
              ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, hc1, hc2, hc3⟩ :=
    exists_liberaZlotkiewicz_params hp him hre
  refine ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, ?_⟩
  rw [hankel21InvLogCoeff_eq_caratheodory_of_isConvexOfOrder_half hf hp hode, hc1, hc2, hc3]
  push_cast
  ring

/-- Sharp upper bound on the second Hankel determinant of inverse logarithmic coefficients for
convex functions of order `1 / 2`: every `f ∈ Complex.IsConvexOfOrder (1 / 2)` satisfies
`‖hankel21InvLogCoeff f‖ ≤ 1 / 144`. -/
theorem norm_hankel21InvLogCoeff_le_of_isConvexOfOrder_half {f : ℂ → ℂ}
    (hf : Complex.IsConvexOfOrder (1 / 2) f) :
    ‖hankel21InvLogCoeff f‖ ≤ 1 / 144 := by
  let p : ℂ → ℂ := fun z ↦ 2 * (1 + z * deriv (deriv f) z / deriv f z) - 1
  have hp : Complex.IsNormalizedCaratheodory p := isNormalizedCaratheodory_convexHalf hf
  obtain ⟨u, hu_norm, him, hre⟩ := exists_unit_rot_caratheodory_im_zero_re_nonneg hp
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  let g : ℂ → ℂ := rotMap u f
  have hg : Complex.IsConvexOfOrder (1 / 2) g := IsConvexOfOrder.rotMap hf hu_norm
  rw [← norm_hankel21InvLogCoeff_rotMap hu_norm hf.isNormalizedAnalytic]
  let q : ℂ → ℂ := fun z ↦ p (u * z)
  have hq : Complex.IsNormalizedCaratheodory q := hp.comp_mul hu_norm.le
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv g) z / deriv g z = (q z + 1) / 2 := fun z _ ↦ by
    simp only [q, p, g, deriv_rotMap_eq hu0, deriv_deriv_rotMap_eq hu0]; ring
  obtain ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, hrep⟩ :=
    exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isConvexOfOrder_half hg hq hode him hre
  rw [hrep]
  rcases eq_or_lt_of_le hτ₁1 with rfl | hτ₁_lt
  · norm_num
  rcases eq_or_lt_of_le hτ₁0 with rfl | hτ₁_pos
  · suffices h : ‖-(1 / 144 : ℂ) * τ₂ ^ 2‖ ≤ 1 / 144 by convert h using 2; push_cast; ring
    rw [norm_mul, norm_neg, Complex.norm_div, norm_one, Complex.norm_ofNat, norm_pow]
    nlinarith [norm_nonneg τ₂]
  have h1τ₁ : 0 < 1 - τ₁ ^ 2 := by nlinarith
  let A : ℝ := -τ₁ ^ 3 / (24 * (1 - τ₁ ^ 2))
  let B : ℝ := -τ₁ / 6
  let C : ℝ := -(2 + τ₁ ^ 2) / (3 * τ₁)
  let K : ℝ := τ₁ * (1 - τ₁ ^ 2) / 96
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hτ₁_c : (τ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ₁_pos.ne'
  have h1τ₁_c : (1 - (τ₁ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1τ₁.ne'
  suffices h : ‖(K : ℂ) * (((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
      ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)‖ ≤ 1 / 144 by
    convert h using 2
    dsimp only [K, A, B, C]; push_cast; field_simp [hτ₁_c, h1τ₁_c]; ring
  have hA_neg : A < 0 := by
    dsimp [A]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hB_neg : B < 0 := by dsimp [B]; linarith
  have hC_neg : C < 0 := by
    dsimp [C]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hB_cond : 2 * (1 - |C|) ≤ |B| := by
    have hdiff : |B| - 2 * (1 - |C|) = (5 * τ₁ ^ 2 - 12 * τ₁ + 8) / (6 * τ₁) := by
      rw [abs_of_neg hB_neg, abs_of_neg hC_neg]; dsimp only [B, C]; field_simp [hτ₁_pos.ne']; ring
    linarith [div_nonneg
      (show 0 ≤ 5 * τ₁ ^ 2 - 12 * τ₁ + 8 by nlinarith [sq_nonneg (5 * τ₁ - 6)])
      (by positivity : 0 ≤ 6 * τ₁)]
  have hle := norm_hankel_case3_le hK hτ₂ hτ₃ (mul_pos_of_neg_of_neg hA_neg hC_neg).le hB_cond
  have hval : K * (|A| + |B| + |C|) = (16 - 4 * τ₁ ^ 2 - 11 * τ₁ ^ 4) / 2304 := by
    rw [abs_of_neg hA_neg, abs_of_neg hB_neg, abs_of_neg hC_neg]
    dsimp only [K, A, B, C]; field_simp [hτ₁_pos.ne', h1τ₁.ne']; ring
  rw [hval] at hle
  exact hle.trans (by nlinarith [sq_nonneg τ₁, sq_nonneg (τ₁ ^ 2)])

/-- Sharpness of the second Hankel determinant bound for convex functions of order `1 / 2`:
`‖hankel21InvLogCoeff f‖ ≤ 1 / 144` for every `f ∈ Complex.IsConvexOfOrder (1 / 2)`, and
equality is attained. -/
theorem sharp_hankel21InvLogCoeff_isConvexOfOrder_half :
    (∀ f : ℂ → ℂ, Complex.IsConvexOfOrder (1 / 2) f → ‖hankel21InvLogCoeff f‖ ≤ 1 / 144) ∧
      ∃ f : ℂ → ℂ, Complex.IsConvexOfOrder (1 / 2) f ∧ ‖hankel21InvLogCoeff f‖ = 1 / 144 :=
  ⟨fun _ hf ↦ norm_hankel21InvLogCoeff_le_of_isConvexOfOrder_half hf,
    convexHalfExtremal, isConvexOfOrder_half_convexHalfExtremal,
    norm_hankel21InvLogCoeff_convexHalfExtremal⟩

end ConvexHalf

/-! ### Section 5: Sharp Hankel bound for $\mathcal{R}(1/2)$ -/

section BoundedTurningHalf

/-- Carathéodory bridge for functions of bounded turning of order `1 / 2`: if
`f ∈ IsBoundedTurningOfOrder (1 / 2)`, then `z ↦ 2 * deriv f z - 1` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_boundedTurningHalf {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder (1 / 2) f) :
    Complex.IsNormalizedCaratheodory (fun z ↦ 2 * deriv f z - 1) := by
  have hcar := hf.isNormalizedCaratheodory
  have heq :
      (fun z ↦ (deriv f z - ((1 / 2 : ℝ) : ℂ)) / ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) =
        fun z ↦ 2 * deriv f z - 1 := by
    ext z
    push_cast
    ring
  rwa [heq] at hcar

/-- Coefficient identities expressing `taylorCoeffZero f 2`, `taylorCoeffZero f 3`, and
`taylorCoeffZero f 4` in terms of the associated normalized Carathéodory function `p` whenever
`deriv f z = (p z + 1) / 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffs_of_isBoundedTurningOfOrder_half {f p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = (p z + 1) / 2) :
    Complex.taylorCoeffZero f 2 = deriv p 0 / 4 ∧
      Complex.taylorCoeffZero f 3 = (iteratedDeriv 2 p 0 / 2) / 6 ∧
      Complex.taylorCoeffZero f 4 = (iteratedDeriv 3 p 0 / 6) / 8 := by
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_p := hasDerivAt_iteratedDeriv_disc hp_diff
  have hode0 : iteratedDeriv 1 f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (p z + 1) / 2 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    rw [iteratedDeriv_one]
    exact hode z hz
  have hode1 : iteratedDeriv 2 f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ iteratedDeriv 1 p z / 2 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hode0.eventuallyEq_nhds] with z hz heq
    have hR := ((hd_p z hz 0).add_const 1).div_const 2
    simp only [iteratedDeriv_zero, zero_add] at hR
    rw [iteratedDeriv_succ, heq.deriv_eq, hR.deriv]
  have hode2 : iteratedDeriv 3 f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ iteratedDeriv 2 p z / 2 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hode1.eventuallyEq_nhds] with z hz heq
    have hR := (hd_p z hz 1).div_const 2
    rw [iteratedDeriv_succ, heq.deriv_eq, hR.deriv]
  have hf2 : iteratedDeriv 2 f 0 = deriv p 0 / 2 := by
    simpa only [iteratedDeriv_one] using hode1.self_of_nhds
  have hf3 : iteratedDeriv 3 f 0 = iteratedDeriv 2 p 0 / 2 := hode2.self_of_nhds
  have hf4 : iteratedDeriv 4 f 0 = iteratedDeriv 3 p 0 / 2 := by
    have hR := (hd_p 0 h0 2).div_const 2
    rw [iteratedDeriv_succ, hode2.deriv_eq, hR.deriv]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.taylorCoeffZero_def, Nat.factorial]; push_cast; rw [hf2]; ring
  · simp only [Complex.taylorCoeffZero_def, Nat.factorial]; push_cast; rw [hf3]
  · simp only [Complex.taylorCoeffZero_def, Nat.factorial]; push_cast; rw [hf4]; ring

/-- Second Hankel determinant `hankel21InvLogCoeff f` expressed in terms of the first three
Carathéodory coefficients of `p` for `f ∈ IsBoundedTurningOfOrder (1 / 2)`. -/
theorem hankel21InvLogCoeff_eq_caratheodory_of_isBoundedTurningOfOrder_half {f p : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder (1 / 2) f)
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = (p z + 1) / 2) :
    hankel21InvLogCoeff f =
      (1 / 36864 : ℂ) *
        (39 * (deriv p 0) ^ 4 -
          96 * (deriv p 0) ^ 2 * (iteratedDeriv 2 p 0 / 2) -
          256 * (iteratedDeriv 2 p 0 / 2) ^ 2 +
          288 * deriv p 0 * (iteratedDeriv 3 p 0 / 6)) := by
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffs_of_isBoundedTurningOfOrder_half hp hode
  rw [hankel21InvLogCoeff_eq_taylorCoeffZero hf.isNormalizedAnalytic, ha2, ha3, ha4]
  ring

/-- Libera–Złotkiewicz parameterization of `hankel21InvLogCoeff f` for
`f ∈ IsBoundedTurningOfOrder (1 / 2)` when `deriv p 0` is real and nonnegative. -/
theorem exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isBoundedTurningOfOrder_half
    {f p : ℂ → ℂ} (hf : IsBoundedTurningOfOrder (1 / 2) f)
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = (p z + 1) / 2)
    (him : (deriv p 0).im = 0) (hre : 0 ≤ (deriv p 0).re) :
    ∃ (τ₁ : ℝ) (τ₂ τ₃ : ℂ), 0 ≤ τ₁ ∧ τ₁ ≤ 1 ∧ ‖τ₂‖ ≤ 1 ∧ ‖τ₃‖ ≤ 1 ∧
      hankel21InvLogCoeff f =
        (1 / 2304 : ℂ) *
          (-(τ₁ : ℂ) ^ 4 - 32 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            8 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((8 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
            72 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
              ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, hc1, hc2, hc3⟩ :=
    exists_liberaZlotkiewicz_params hp him hre
  refine ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, ?_⟩
  rw [hankel21InvLogCoeff_eq_caratheodory_of_isBoundedTurningOfOrder_half hf hp hode,
    hc1, hc2, hc3]
  push_cast
  ring

/-- Sharp upper bound on the second Hankel determinant of inverse logarithmic coefficients for
functions of bounded turning of order `1 / 2`: every `f ∈ IsBoundedTurningOfOrder (1 / 2)`
satisfies `‖hankel21InvLogCoeff f‖ ≤ 1 / 36`. -/
theorem norm_hankel21InvLogCoeff_le_of_isBoundedTurningOfOrder_half {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder (1 / 2) f) :
    ‖hankel21InvLogCoeff f‖ ≤ 1 / 36 := by
  let p : ℂ → ℂ := fun z ↦ 2 * deriv f z - 1
  have hp : Complex.IsNormalizedCaratheodory p := isNormalizedCaratheodory_boundedTurningHalf hf
  obtain ⟨u, hu_norm, him, hre⟩ := exists_unit_rot_caratheodory_im_zero_re_nonneg hp
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  let g : ℂ → ℂ := rotMap u f
  have hg : IsBoundedTurningOfOrder (1 / 2) g := IsBoundedTurningOfOrder.rotMap hf hu_norm
  rw [← norm_hankel21InvLogCoeff_rotMap hu_norm hf.isNormalizedAnalytic]
  let q : ℂ → ℂ := fun z ↦ p (u * z)
  have hq : Complex.IsNormalizedCaratheodory q := hp.comp_mul hu_norm.le
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = (q z + 1) / 2 := fun z _ ↦ by
    simp only [q, p, g, deriv_rotMap_eq hu0]; ring
  obtain ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, hrep⟩ :=
    exists_hankel21InvLogCoeff_liberaZlotkiewicz_of_isBoundedTurningOfOrder_half
      hg hq hode him hre
  rw [hrep]
  rcases eq_or_lt_of_le hτ₁1 with rfl | hτ₁_lt
  · norm_num
  rcases eq_or_lt_of_le hτ₁0 with rfl | hτ₁_pos
  · suffices h : ‖-(1 / 36 : ℂ) * τ₂ ^ 2‖ ≤ 1 / 36 by convert h using 2; push_cast; ring
    rw [norm_mul, norm_neg, Complex.norm_div, norm_one, Complex.norm_ofNat, norm_pow]
    nlinarith [norm_nonneg τ₂]
  have h1τ₁ : 0 < 1 - τ₁ ^ 2 := by nlinarith
  let A : ℝ := -τ₁ ^ 3 / (72 * (1 - τ₁ ^ 2))
  let B : ℝ := -4 * τ₁ / 9
  let C : ℝ := -(8 + τ₁ ^ 2) / (9 * τ₁)
  let K : ℝ := τ₁ * (1 - τ₁ ^ 2) / 32
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hτ₁_c : (τ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ₁_pos.ne'
  have h1τ₁_c : (1 - (τ₁ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1τ₁.ne'
  suffices h : ‖(K : ℂ) * (((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
      ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)‖ ≤ 1 / 36 by
    convert h using 2
    dsimp only [K, A, B, C]; push_cast; field_simp [hτ₁_c, h1τ₁_c]; ring
  have hA_neg : A < 0 := by
    dsimp [A]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hB_neg : B < 0 := by dsimp [B]; linarith
  have hC_neg : C < 0 := by
    dsimp [C]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hB_cond : 2 * (1 - |C|) ≤ |B| := by
    have hdiff : |B| - 2 * (1 - |C|) = (6 * τ₁ ^ 2 - 18 * τ₁ + 16) / (9 * τ₁) := by
      rw [abs_of_neg hB_neg, abs_of_neg hC_neg]; dsimp only [B, C]; field_simp [hτ₁_pos.ne']; ring
    linarith [div_nonneg
      (show 0 ≤ 6 * τ₁ ^ 2 - 18 * τ₁ + 16 by nlinarith [sq_nonneg (6 * τ₁ - 9)])
      (by positivity : 0 ≤ 9 * τ₁)]
  have hle := norm_hankel_case3_le hK hτ₂ hτ₃ (mul_pos_of_neg_of_neg hA_neg hC_neg).le hB_cond
  have hval : K * (|A| + |B| + |C|) = (64 - 24 * τ₁ ^ 2 - 39 * τ₁ ^ 4) / 2304 := by
    rw [abs_of_neg hA_neg, abs_of_neg hB_neg, abs_of_neg hC_neg]
    dsimp only [K, A, B, C]; field_simp [hτ₁_pos.ne', h1τ₁.ne']; ring
  rw [hval] at hle
  exact hle.trans (by nlinarith [sq_nonneg τ₁, sq_nonneg (τ₁ ^ 2)])

/-- Sharpness of the second Hankel determinant bound for functions of bounded turning of order
`1 / 2`: `‖hankel21InvLogCoeff f‖ ≤ 1 / 36` for every `f ∈ IsBoundedTurningOfOrder (1 / 2)`,
and equality is attained. -/
theorem sharp_hankel21InvLogCoeff_isBoundedTurningOfOrder_half :
    (∀ f : ℂ → ℂ, IsBoundedTurningOfOrder (1 / 2) f → ‖hankel21InvLogCoeff f‖ ≤ 1 / 36) ∧
      ∃ f : ℂ → ℂ, IsBoundedTurningOfOrder (1 / 2) f ∧ ‖hankel21InvLogCoeff f‖ = 1 / 36 :=
  ⟨fun _ hf ↦ norm_hankel21InvLogCoeff_le_of_isBoundedTurningOfOrder_half hf,
    boundedTurningHalfExtremal, isBoundedTurningOfOrder_half_boundedTurningHalfExtremal,
    norm_hankel21InvLogCoeff_boundedTurningHalfExtremal⟩

end BoundedTurningHalf

end Papers.arxiv_2307_14365
