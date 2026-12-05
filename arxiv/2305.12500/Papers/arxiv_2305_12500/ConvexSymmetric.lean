module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Partha Pratim Roy, Molla
   Basir Ahamed, "Sharp bounds for second Hankel determinant of logarithmic coefficients for
   certain classes of univalent functions", arXiv:2305.12500, https://arxiv.org/abs/2305.12500v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.EfraimidisCoeff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_12500.BoundsPoly
public import Papers.arxiv_2305_12500.Defs

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Second Logarithmic Hankel Determinant on $\mathcal{K}_S$ (`arXiv:2305.12500`)

Formalizes all main results and examples of Section 2.2 (`main.tex:429-519`) for
`IsConvexSymmetricPoints`:

- `convexSymm_logHankelDet_two_two_eq_schwarz`: identity `\eqref{eq-2.9}` expressing
  `logHankelDet f 2 2` in terms of `c₁..c₄` of the associated Schwarz map `ω`.
- `convexSymm_norm_logHankelDet_le_polyN` and `convexSymm_norm_logHankelDet_two_two_le`:
  the polynomial bound `276480 * ‖H_{2,2}(F_f / 2)‖ ≤ N(|c₁|, |c₂|)` (`\eqref{eq-2.11}`) and
  `Theorem 2.3` (`\label{th-2.3}`, `‖logHankelDet f 2 2‖ ≤ 13 / 1080`).
- `convexSymmExtremal` (`g*(z) = (1 / 2) * log ((1 + z) / (1 - z))`),
  `exists_isConvexSymmetricPoints_norm_logHankelDet_eq`, and `sSup_norm_logHankelDet_convexSymm`:
  genuine sharpness of `13 / 1080` in `Theorem 2.3` on `Metric.ball 0 1`.
- `convexSymmExampleTwo` (`g₂(z) = -log (1 - z)`, `Example 2`, `main.tex:506-519`): membership in
  `K_S` and exact value `‖logHankelDet g₂ 2 2‖ = 35 / 55296 < 13 / 1080`.
- `not_isConvexSymmetricPoints_convexSymmCandidateG1`: verification that the paper's candidate
  `g₁` (`main.tex:493`) has parameter `r₂ > 1` and singularity `1 / r₂ ∈ Metric.ball 0 1`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2305_12500

open Complex

/-! ### Exact Schwarz formula and `Theorem 2.3` upper bound on `K_S` -/

section Theorem23Upper

/-- Equation `\eqref{eq-2.9}` (`main.tex:450-452`): for `f ∈ K_S` with associated Schwarz map
`ω` satisfying `2 (z f'(z))' / (f(z) - f(-z))' = (1 + ω z) / (1 - ω z)`, `H_{2,2}(F_f / 2)`
equals the nine-term polynomial in `c₁..c₄`. -/
theorem convexSymm_logHankelDet_two_two_eq_schwarz {f ω : ℂ → ℂ}
    (hf : IsConvexSymmetricPoints f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ω z ≠ 0 ∧ convexSymmQuot f z = (1 + ω z) / (1 - ω z)) :
    logHankelDet f 2 2 =
      (1 / 276480 : ℂ) * (175 * (taylorCoeffZero ω 1) ^ 6 +
        2508 * (taylorCoeffZero ω 1) ^ 4 * taylorCoeffZero ω 2 -
        180 * (taylorCoeffZero ω 1) ^ 3 * taylorCoeffZero ω 3 -
        432 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 * taylorCoeffZero ω 3 +
        5640 * (taylorCoeffZero ω 1) ^ 2 * (taylorCoeffZero ω 2) ^ 2 +
        1440 * (taylorCoeffZero ω 1) ^ 2 * taylorCoeffZero ω 4 +
        3328 * (taylorCoeffZero ω 2) ^ 3 - 1080 * (taylorCoeffZero ω 3) ^ 2 +
        2304 * taylorCoeffZero ω 2 * taylorCoeffZero ω 4) := by
  obtain ⟨ha2, ha3, ha4, ha5⟩ := convexSymm_coeffs_of_eq hf.isNormalizedAnalytic hω heq
  rw [logHankelDet_two_two_eq_taylorCoeffZero hf.isNormalizedAnalytic, ha2, ha3, ha4, ha5]
  ring

/-- Inequalities `\eqref{eq-2.10}` and `\eqref{eq-2.11}` (`main.tex:455-460`):
`276480 * ‖H_{2,2}(F_f / 2)‖ ≤ N(|c₁|, |c₂|)`. -/
theorem convexSymm_norm_logHankelDet_le_polyN {f ω : ℂ → ℂ}
    (hf : IsConvexSymmetricPoints f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ω z ≠ 0 ∧ convexSymmQuot f z = (1 + ω z) / (1 - ω z)) :
    276480 * ‖logHankelDet f 2 2‖ ≤
      convexSymmPolyN ‖taylorCoeffZero ω 1‖ ‖taylorCoeffZero ω 2‖ := by
  set c₁ : ℂ := taylorCoeffZero ω 1
  set c₂ : ℂ := taylorCoeffZero ω 2
  set c₃ : ℂ := taylorCoeffZero ω 3
  set c₄ : ℂ := taylorCoeffZero ω 4
  set x : ℝ := ‖c₁‖
  set y : ℝ := ‖c₂‖
  have h276480 : (276480 : ℂ) * logHankelDet f 2 2 =
      175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃ - 432 * c₁ * c₂ * c₃ +
        5640 * c₁ ^ 2 * c₂ ^ 2 + 1440 * c₁ ^ 2 * c₄ + 3328 * c₂ ^ 3 -
        1080 * c₃ ^ 2 + 2304 * c₂ * c₄ := by
    rw [convexSymm_logHankelDet_two_two_eq_schwarz hf hω heq]
    ring
  have hnorm_lhs :
      ‖(276480 : ℂ) * logHankelDet f 2 2‖ = 276480 * ‖logHankelDet f 2 2‖ := by
    rw [norm_mul, show ‖(276480 : ℂ)‖ = 276480 by norm_num]
  have htri :
      276480 * ‖logHankelDet f 2 2‖ ≤
        175 * x ^ 6 + 2508 * x ^ 4 * y + 180 * x ^ 3 * ‖c₃‖ + 432 * x * y * ‖c₃‖ +
          5640 * x ^ 2 * y ^ 2 + 1440 * x ^ 2 * ‖c₄‖ + 3328 * y ^ 3 +
          1080 * ‖c₃‖ ^ 2 + 2304 * y * ‖c₄‖ := by
    rw [← hnorm_lhs, h276480]
    calc ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃ - 432 * c₁ * c₂ * c₃ +
            5640 * c₁ ^ 2 * c₂ ^ 2 + 1440 * c₁ ^ 2 * c₄ + 3328 * c₂ ^ 3 -
            1080 * c₃ ^ 2 + 2304 * c₂ * c₄‖
        ≤ ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃ - 432 * c₁ * c₂ * c₃ +
            5640 * c₁ ^ 2 * c₂ ^ 2 + 1440 * c₁ ^ 2 * c₄ + 3328 * c₂ ^ 3 -
            1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := norm_add_le _ _
      _ ≤ ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃ - 432 * c₁ * c₂ * c₃ +
            5640 * c₁ ^ 2 * c₂ ^ 2 + 1440 * c₁ ^ 2 * c₄ + 3328 * c₂ ^ 3‖ +
            ‖1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃ - 432 * c₁ * c₂ * c₃ +
            5640 * c₁ ^ 2 * c₂ ^ 2 + 1440 * c₁ ^ 2 * c₄‖ + ‖3328 * c₂ ^ 3‖ +
            ‖1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃ - 432 * c₁ * c₂ * c₃ +
            5640 * c₁ ^ 2 * c₂ ^ 2‖ + ‖1440 * c₁ ^ 2 * c₄‖ + ‖3328 * c₂ ^ 3‖ +
            ‖1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃ - 432 * c₁ * c₂ * c₃‖ +
            ‖5640 * c₁ ^ 2 * c₂ ^ 2‖ + ‖1440 * c₁ ^ 2 * c₄‖ + ‖3328 * c₂ ^ 3‖ +
            ‖1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂ - 180 * c₁ ^ 3 * c₃‖ + ‖432 * c₁ * c₂ * c₃‖ +
            ‖5640 * c₁ ^ 2 * c₂ ^ 2‖ + ‖1440 * c₁ ^ 2 * c₄‖ + ‖3328 * c₂ ^ 3‖ +
            ‖1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖175 * c₁ ^ 6 + 2508 * c₁ ^ 4 * c₂‖ + ‖180 * c₁ ^ 3 * c₃‖ + ‖432 * c₁ * c₂ * c₃‖ +
            ‖5640 * c₁ ^ 2 * c₂ ^ 2‖ + ‖1440 * c₁ ^ 2 * c₄‖ + ‖3328 * c₂ ^ 3‖ +
            ‖1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖175 * c₁ ^ 6‖ + ‖2508 * c₁ ^ 4 * c₂‖ + ‖180 * c₁ ^ 3 * c₃‖ + ‖432 * c₁ * c₂ * c₃‖ +
            ‖5640 * c₁ ^ 2 * c₂ ^ 2‖ + ‖1440 * c₁ ^ 2 * c₄‖ + ‖3328 * c₂ ^ 3‖ +
            ‖1080 * c₃ ^ 2‖ + ‖2304 * c₂ * c₄‖ := by gcongr; exact norm_add_le _ _
      _ = 175 * x ^ 6 + 2508 * x ^ 4 * y + 180 * x ^ 3 * ‖c₃‖ + 432 * x * y * ‖c₃‖ +
            5640 * x ^ 2 * y ^ 2 + 1440 * x ^ 2 * ‖c₄‖ + 3328 * y ^ 3 +
            1080 * ‖c₃‖ ^ 2 + 2304 * y * ‖c₄‖ := by
          simp only [norm_mul, norm_pow, x, y]
          norm_num
  have h3 : ‖c₃‖ ≤ 1 - x ^ 2 - y ^ 2 / (1 + x) := hω.norm_taylorCoeffZero_three_le
  have h4 : ‖c₄‖ ≤ 1 - x ^ 2 - y ^ 2 := hω.norm_taylorCoeffZero_four_le
  have h3sq : ‖c₃‖ ^ 2 ≤ (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have ht1 : 180 * x ^ 3 * ‖c₃‖ ≤ 180 * x ^ 3 * (1 - x ^ 2 - y ^ 2 / (1 + x)) := by gcongr
  have ht2 : 432 * x * y * ‖c₃‖ ≤ 432 * x * y * (1 - x ^ 2 - y ^ 2 / (1 + x)) := by gcongr
  have ht3 : 1440 * x ^ 2 * ‖c₄‖ ≤ 1440 * x ^ 2 * (1 - x ^ 2 - y ^ 2) := by gcongr
  have ht4 : 1080 * ‖c₃‖ ^ 2 ≤ 1080 * (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2 := by gcongr
  have ht5 : 2304 * y * ‖c₄‖ ≤ 2304 * y * (1 - x ^ 2 - y ^ 2) := by gcongr
  rw [convexSymmPolyN_def]
  linarith

/-- **`Theorem 2.3`** (`\label{th-2.3}`, `main.tex:431-435`):
for every `f ∈ K_S`, `‖logHankelDet f 2 2‖ ≤ 13 / 1080`. -/
theorem convexSymm_norm_logHankelDet_two_two_le {f : ℂ → ℂ}
    (hf : IsConvexSymmetricPoints f) :
    ‖logHankelDet f 2 2‖ ≤ 13 / 1080 := by
  obtain ⟨ω, hω, heq⟩ := hf.exists_schwarzMap_eq
  have hN := convexSymm_norm_logHankelDet_le_polyN hf hω heq
  have hbd := convexSymmPolyN_le (norm_nonneg _) hω.norm_taylorCoeffZero_one_le
    (norm_nonneg _) hω.norm_taylorCoeffZero_two_le
  linarith

end Theorem23Upper

/-! ### Genuine sharpness witness `g*(z) = (1/2) log((1 + z)/(1 - z))` -/

section SharpnessWitness

/-- The odd convex extremal `g*(z) = (1 / 2) * Complex.log ((1 + z) / (1 - z))`, realizing equality
`‖H_{2,2}(F_{g*} / 2)‖ = 13 / 1080` in `Theorem 2.3`. -/
noncomputable def convexSymmExtremal (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))

/-- Definitional formula for `convexSymmExtremal`. -/
theorem convexSymmExtremal_def :
    convexSymmExtremal = fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)) := by
  ext z
  rw [convexSymmExtremal]

/-- Pointwise evaluation formula for `convexSymmExtremal`. -/
@[simp, grind =]
theorem convexSymmExtremal_apply (z : ℂ) :
    convexSymmExtremal z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)) := by
  rw [convexSymmExtremal]

private lemma hasDerivAt_convexSymmExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt convexSymmExtremal ((1 - z ^ 2)⁻¹) z := by
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have h1pz : 1 + z ≠ 0 := by
    have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    simpa [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hnz)).ne_zero
  have hslit : (1 + z) / (1 - z) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simpa [cayleyCaratheodoryKernel_apply] using
        isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz))
  have hcay_d : HasDerivAt (fun w : ℂ ↦ (1 + w) / (1 - w)) (2 * ((1 - z) ^ 2)⁻¹) z :=
    (((hasDerivAt_id' z).const_add 1).fun_div
      (by simpa using (hasDerivAt_id' z).const_sub 1) h1z).congr_deriv
      (by field_simp [h1z]; ring)
  refine (((hasDerivAt_log hslit).comp z hcay_d).const_mul (1 / 2 : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by rw [convexSymmExtremal_apply]; rfl) |>.congr_deriv ?_
  rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
  field_simp [h1z, h1pz]

/-- `convexSymmExtremal` belongs to `IsConvexSymmetricPoints` (`\mathcal{K}_S`). -/
theorem isConvexSymmetricPoints_convexSymmExtremal :
    IsConvexSymmetricPoints convexSymmExtremal := by
  have hfA := isConvexAnalytic_half_log_add_div_sub.isNormalizedAnalytic
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 := fun z hz ↦ by
    have hsq : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
    exact (isUnit_one_sub_of_norm_lt_one hsq).ne_zero
  have hfA' : IsNormalizedAnalytic convexSymmExtremal :=
    hfA.congr fun _ _ ↦ (convexSymmExtremal_apply _).symm
  rw [isConvexSymmetricPoints_iff]
  refine ⟨hfA', fun z hz ↦ ?_⟩
  have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hd_eq : Set.EqOn (deriv convexSymmExtremal) (fun w ↦ (1 - w ^ 2)⁻¹) (Metric.ball 0 1) :=
    fun w hw ↦ (hasDerivAt_convexSymmExtremal hw).deriv
  have hodd_d : deriv (oddSymmPart convexSymmExtremal) z = (1 - z ^ 2)⁻¹ := by
    have h1 : (oddSymmPart convexSymmExtremal) =ᶠ[𝓝 z] fun w ↦
        (convexSymmExtremal w - convexSymmExtremal (-w)) / 2 :=
      Eventually.of_forall fun w ↦ oddSymmPart_apply _ _
    have hd_pos := hasDerivAt_convexSymmExtremal hz
    have hd_neg : HasDerivAt (fun w : ℂ ↦ convexSymmExtremal (-w)) (-((1 - z ^ 2)⁻¹)) z := by
      have hc := (hasDerivAt_convexSymmExtremal hnz).comp z (hasDerivAt_id' z).neg
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hsub := ((hd_pos.sub hd_neg).div_const 2).congr_of_eventuallyEq h1
    rw [hsub.deriv]
    ring
  have hnum_ev : (fun w ↦ w * deriv convexSymmExtremal w) =ᶠ[𝓝 z] fun w ↦ w / (1 - w ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hd_eq hw, div_eq_mul_inv]
  have hnum_d : HasDerivAt (fun w : ℂ ↦ w / (1 - w ^ 2)) ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) z := by
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
        (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ sq w)).congr_deriv (by ring)
      exact (hsq.const_sub 1).congr_deriv (by ring)
    refine ((hasDerivAt_id' z).fun_div hden (hne z hz)).congr_deriv ?_
    field_simp [hne z hz]
    ring
  have hnum_deriv :
      deriv (fun w ↦ w * deriv convexSymmExtremal w) z = (1 + z ^ 2) / (1 - z ^ 2) ^ 2 := by
    rw [hnum_ev.deriv_eq, hnum_d.deriv]
  have hquot : convexSymmQuot convexSymmExtremal z = cayleyCaratheodoryKernel (z ^ 2) := by
    rw [convexSymmQuot_apply, hnum_deriv, hodd_d, cayleyCaratheodoryKernel_apply]
    field_simp [hne z hz]
  have hsq_mem : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  rw [hquot]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hsq_mem

/-- Exact Taylor coefficients `a₂..a₅` of `convexSymmExtremal` (`0, 1 / 3, 0, 1 / 5`). -/
theorem taylorCoeffZero_convexSymmExtremal_two_to_five :
    taylorCoeffZero convexSymmExtremal 2 = 0 ∧
      taylorCoeffZero convexSymmExtremal 3 = 1 / 3 ∧
      taylorCoeffZero convexSymmExtremal 4 = 0 ∧
      taylorCoeffZero convexSymmExtremal 5 = 1 / 5 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfA := isConvexSymmetricPoints_convexSymmExtremal.isNormalizedAnalytic
  have hf_an : AnalyticAt ℂ convexSymmExtremal 0 :=
    hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hdf_an : AnalyticAt ℂ (deriv convexSymmExtremal) 0 := hf_an.deriv
  have hD_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2) 0 :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  have hrel : (fun z : ℂ ↦ (1 - z ^ 2) * deriv convexSymmExtremal z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hsq : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
    have hne : 1 - z ^ 2 ≠ 0 := (isUnit_one_sub_of_norm_lt_one hsq).ne_zero
    rw [(hasDerivAt_convexSymmExtremal hz).deriv, mul_inv_cancel₀ hne]
  have hd1_fun : deriv (fun z : ℂ ↦ 1 - z ^ 2) = fun z ↦ -2 * z := by
    ext z
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
      (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ sq w)).congr_deriv (by ring)
    exact ((hsq.const_sub 1).congr_deriv (by ring)).deriv
  have hD0 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) 0 = 1 := by simp [taylorCoeffZero_zero]
  have hD1 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) 1 = 0 := by
    rw [taylorCoeffZero_one, hd1_fun]
    norm_num
  have hD2 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) 2 = -1 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hd1_fun]
    have hd2 : HasDerivAt (fun z : ℂ ↦ -2 * z) (-2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (-2 : ℂ)
    rw [hd2.deriv]
    norm_num
  have hDk : ∀ k : ℕ, 3 ≤ k → taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) k = 0 := by
    intro k hk
    have hk1 : k = (k - 1) + 1 := by omega
    have hk_ne : k - 1 ≠ 1 := by omega
    rw [taylorCoeffZero_def, hk1, iteratedDeriv_succ', hd1_fun, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_id_zero]
    simp [hk_ne]
  have hderiv_c : ∀ k : ℕ,
      taylorCoeffZero (deriv convexSymmExtremal) k =
        ((k + 1 : ℕ) : ℂ) * taylorCoeffZero convexSymmExtremal (k + 1) := fun k ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul]
    have hfac : ((k.factorial : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (((k + 1 : ℕ) : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hfac, hk1]
  have heq_n : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1),
          taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) k *
            taylorCoeffZero (deriv convexSymmExtremal) (n - k) = 0 := by
    intro n hn
    have h1n : n = (n - 1) + 1 := by omega
    rw [← taylorCoeffZero_mul_of_analyticAt hD_an hdf_an n, taylorCoeffZero_congr_nhds hrel n,
      taylorCoeffZero_def, h1n, iteratedDeriv_succ']
    simp
  have ha1 : taylorCoeffZero convexSymmExtremal 1 = 1 := by
    rw [taylorCoeffZero_one, hfA.deriv_zero]
  have hs1 := heq_n 1 le_rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at hs1
  simp only [hD0, hD1, hderiv_c, Nat.sub_self, Nat.sub_zero] at hs1
  norm_num at hs1
  have ha2 : taylorCoeffZero convexSymmExtremal 2 = 0 := hs1
  have hs2 := heq_n 2 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add] at hs2
  simp only [hD0, hD1, hD2, hderiv_c, ha1, Nat.sub_self, Nat.sub_zero,
    show (2 - 1 : ℕ) = 1 by rfl] at hs2
  norm_num at hs2
  have ha3 : taylorCoeffZero convexSymmExtremal 3 = 1 / 3 := by linear_combination hs2 / 3
  have hs3 := heq_n 3 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs3
  simp only [hD0, hD1, hD2, hDk 3 le_rfl, hderiv_c, ha2, Nat.sub_self, Nat.sub_zero,
    show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl] at hs3
  norm_num at hs3
  have ha4 : taylorCoeffZero convexSymmExtremal 4 = 0 := hs3
  have hs4 := heq_n 4 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at hs4
  simp only [hD0, hD1, hD2, hDk 3 le_rfl, hDk 4 (by decide), hderiv_c, ha3, Nat.sub_self,
    Nat.sub_zero, show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show (4 - 3 : ℕ) = 1 by rfl] at hs4
  norm_num at hs4
  have ha5 : taylorCoeffZero convexSymmExtremal 5 = 1 / 5 := by linear_combination hs4 / 5
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- Exact evaluation `H_{2,2}(F_{g*} / 2) = 13 / 1080` on `convexSymmExtremal`. -/
theorem logHankelDet_convexSymmExtremal_two_two :
    logHankelDet convexSymmExtremal 2 2 = 13 / 1080 := by
  have hfA := isConvexSymmetricPoints_convexSymmExtremal.isNormalizedAnalytic
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_convexSymmExtremal_two_to_five
  rw [logHankelDet_two_two_eq_taylorCoeffZero hfA, ha2, ha3, ha4, ha5]
  norm_num

/-- `convexSymmExtremal` attains `‖H_{2,2}(F_{g*} / 2)‖ = 13 / 1080`. -/
theorem norm_logHankelDet_convexSymmExtremal_two_two :
    ‖logHankelDet convexSymmExtremal 2 2‖ = 13 / 1080 := by
  rw [logHankelDet_convexSymmExtremal_two_two]
  norm_num

/-- Sharpness of `Theorem 2.3` (`\label{th-2.3}`, `main.tex:436`): there exists `f ∈ K_S`
attaining `‖logHankelDet f 2 2‖ = 13 / 1080`. -/
theorem exists_isConvexSymmetricPoints_norm_logHankelDet_eq :
    ∃ f : ℂ → ℂ, IsConvexSymmetricPoints f ∧ ‖logHankelDet f 2 2‖ = 13 / 1080 :=
  ⟨convexSymmExtremal, isConvexSymmetricPoints_convexSymmExtremal,
    norm_logHankelDet_convexSymmExtremal_two_two⟩

/-- Non-vacuity witness for `IsConvexSymmetricPoints`. -/
theorem exists_isConvexSymmetricPoints : ∃ f : ℂ → ℂ, IsConvexSymmetricPoints f :=
  ⟨convexSymmExtremal, isConvexSymmetricPoints_convexSymmExtremal⟩

/-- Exact supremum of `‖logHankelDet f 2 2‖` over `f ∈ K_S` is `13 / 1080`. -/
theorem sSup_norm_logHankelDet_convexSymm :
    sSup ((fun f ↦ ‖logHankelDet f 2 2‖) '' {f | IsConvexSymmetricPoints f}) = 13 / 1080 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨‖logHankelDet convexSymmExtremal 2 2‖,
        convexSymmExtremal, isConvexSymmetricPoints_convexSymmExtremal, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact convexSymm_norm_logHankelDet_two_two_le hf
  · have hbdd : BddAbove ((fun f ↦ ‖logHankelDet f 2 2‖) '' {f | IsConvexSymmetricPoints f}) :=
      ⟨13 / 1080, by rintro _ ⟨f, hf, rfl⟩; exact convexSymm_norm_logHankelDet_two_two_le hf⟩
    rw [← norm_logHankelDet_convexSymmExtremal_two_two]
    exact le_csSup hbdd ⟨convexSymmExtremal, isConvexSymmetricPoints_convexSymmExtremal, rfl⟩

end SharpnessWitness

/-! ### `Example 2` and erratum verification for `g₁` -/

section ExampleTwoAndErratum

/-- The convex function `g₂(z) = -Complex.log (1 - z)` from `Example 2` (`main.tex:506-519`). -/
noncomputable def convexSymmExampleTwo (z : ℂ) : ℂ :=
  -Complex.log (1 - z)

/-- Definitional formula for `convexSymmExampleTwo`. -/
theorem convexSymmExampleTwo_def :
    convexSymmExampleTwo = fun z : ℂ ↦ -Complex.log (1 - z) := by
  ext z
  rw [convexSymmExampleTwo]

/-- Pointwise evaluation formula for `convexSymmExampleTwo`. -/
@[simp, grind =]
theorem convexSymmExampleTwo_apply (z : ℂ) :
    convexSymmExampleTwo z = -Complex.log (1 - z) := by
  rw [convexSymmExampleTwo]

private lemma hasDerivAt_convexSymmExampleTwo {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt convexSymmExampleTwo ((1 - z)⁻¹) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : 0 < (1 - z).re := by
    have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [sub_re, one_re]
    linarith
  have hslit : 1 - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  have hlog := ((hasDerivAt_log hslit).comp z hsub).neg
  refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    rw [convexSymmExampleTwo_apply]; rfl)).congr_deriv ?_
  ring

/-- Positive membership check (`main.tex:511-515`): `g₂(z) = -log (1 - z) ∈ K_S`. -/
theorem isConvexSymmetricPoints_convexSymmExampleTwo :
    IsConvexSymmetricPoints convexSymmExampleTwo := by
  have h1m : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have h1p : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz ↦ by
    have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    simpa [sub_neg_eq_add] using h1m (-z) hnz
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 := fun z hz ↦ by
    rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
    exact mul_ne_zero (h1p z hz) (h1m z hz)
  have hfA : IsNormalizedAnalytic convexSymmExampleTwo := by
    refine isNormalizedAnalytic_iff.mpr ⟨?_, ?_, ?_⟩
    · exact fun z hz ↦
        (hasDerivAt_convexSymmExampleTwo hz).differentiableAt.differentiableWithinAt
    · simp [convexSymmExampleTwo_apply]
    · have h0 := (hasDerivAt_convexSymmExampleTwo (mem_ball_self one_pos)).deriv
      simpa using h0
  rw [isConvexSymmetricPoints_iff]
  refine ⟨hfA, fun z hz ↦ ?_⟩
  have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hd_eq : Set.EqOn (deriv convexSymmExampleTwo) (fun w ↦ (1 - w)⁻¹) (Metric.ball 0 1) :=
    fun w hw ↦ (hasDerivAt_convexSymmExampleTwo hw).deriv
  have hodd_d : deriv (oddSymmPart convexSymmExampleTwo) z = (1 - z ^ 2)⁻¹ := by
    have h1 : (oddSymmPart convexSymmExampleTwo) =ᶠ[𝓝 z] fun w ↦
        (convexSymmExampleTwo w - convexSymmExampleTwo (-w)) / 2 :=
      Eventually.of_forall fun w ↦ oddSymmPart_apply _ _
    have hd_pos := hasDerivAt_convexSymmExampleTwo hz
    have hd_neg : HasDerivAt (fun w : ℂ ↦ convexSymmExampleTwo (-w)) (-((1 + z)⁻¹)) z := by
      have hc := (hasDerivAt_convexSymmExampleTwo hnz).comp z (hasDerivAt_id' z).neg
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [sub_neg_eq_add]; ring)
    have hsub := ((hd_pos.sub hd_neg).div_const 2).congr_of_eventuallyEq h1
    rw [hsub.deriv, show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
    field_simp [h1m z hz, h1p z hz]
    ring
  have hnum_ev : (fun w ↦ w * deriv convexSymmExampleTwo w) =ᶠ[𝓝 z] fun w ↦ w / (1 - w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hd_eq hw, div_eq_mul_inv]
  have hnum_d : HasDerivAt (fun w : ℂ ↦ w / (1 - w)) (((1 - z) ^ 2)⁻¹) z := by
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    refine ((hasDerivAt_id' z).fun_div hden (h1m z hz)).congr_deriv ?_
    field_simp [h1m z hz]
    ring
  have hnum_deriv :
      deriv (fun w ↦ w * deriv convexSymmExampleTwo w) z = ((1 - z) ^ 2)⁻¹ := by
    rw [hnum_ev.deriv_eq, hnum_d.deriv]
  have hquot : convexSymmQuot convexSymmExampleTwo z = cayleyCaratheodoryKernel z := by
    rw [convexSymmQuot_apply, hnum_deriv, hodd_d, cayleyCaratheodoryKernel_apply,
      show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
    field_simp [h1m z hz, h1p z hz]
  rw [hquot]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- Exact Taylor coefficients `a₂..a₅` of `convexSymmExampleTwo` (`1 / 2, 1 / 3, 1 / 4, 1 / 5`). -/
theorem taylorCoeffZero_convexSymmExampleTwo_two_to_five :
    taylorCoeffZero convexSymmExampleTwo 2 = 1 / 2 ∧
      taylorCoeffZero convexSymmExampleTwo 3 = 1 / 3 ∧
      taylorCoeffZero convexSymmExampleTwo 4 = 1 / 4 ∧
      taylorCoeffZero convexSymmExampleTwo 5 = 1 / 5 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfA := isConvexSymmetricPoints_convexSymmExampleTwo.isNormalizedAnalytic
  have hf_an : AnalyticAt ℂ convexSymmExampleTwo 0 :=
    hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hdf_an : AnalyticAt ℂ (deriv convexSymmExampleTwo) 0 := hf_an.deriv
  have hD_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) 0 := analyticAt_const.sub analyticAt_id
  have hrel : (fun z : ℂ ↦ (1 - z) * deriv convexSymmExampleTwo z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hne : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
    rw [(hasDerivAt_convexSymmExampleTwo hz).deriv, mul_inv_cancel₀ hne]
  have hD0 : taylorCoeffZero (fun z : ℂ ↦ 1 - z) 0 = 1 := by simp [taylorCoeffZero_zero]
  have hD1 : taylorCoeffZero (fun z : ℂ ↦ 1 - z) 1 = -1 := by
    rw [taylorCoeffZero_one]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_sub 1
    exact hd.deriv
  have hDk : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero (fun z : ℂ ↦ 1 - z) k = 0 := by
    intro k hk
    rw [taylorCoeffZero_def, iteratedDeriv_const_sub (by omega : 0 < k)]
    have hk1 : k ≠ 1 := by omega
    simp [iteratedDeriv_fun_id_zero, hk1]
  have hderiv_c : ∀ k : ℕ,
      taylorCoeffZero (deriv convexSymmExampleTwo) k =
        ((k + 1 : ℕ) : ℂ) * taylorCoeffZero convexSymmExampleTwo (k + 1) := fun k ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul]
    have hfac : ((k.factorial : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (((k + 1 : ℕ) : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hfac, hk1]
  have heq_n : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1),
          taylorCoeffZero (fun z : ℂ ↦ 1 - z) k *
            taylorCoeffZero (deriv convexSymmExampleTwo) (n - k) = 0 := by
    intro n hn
    have h1n : n = (n - 1) + 1 := by omega
    rw [← taylorCoeffZero_mul_of_analyticAt hD_an hdf_an n, taylorCoeffZero_congr_nhds hrel n,
      taylorCoeffZero_def, h1n, iteratedDeriv_succ']
    simp
  have ha1 : taylorCoeffZero convexSymmExampleTwo 1 = 1 := by
    rw [taylorCoeffZero_one, hfA.deriv_zero]
  have hs1 := heq_n 1 le_rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at hs1
  simp only [hD0, hD1, hderiv_c, ha1, Nat.sub_self, Nat.sub_zero] at hs1
  norm_num at hs1
  have ha2 : taylorCoeffZero convexSymmExampleTwo 2 = 1 / 2 := by linear_combination hs1 / 2
  have hs2 := heq_n 2 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add] at hs2
  simp only [hD0, hD1, hDk 2 le_rfl, hderiv_c, ha2, Nat.sub_self, Nat.sub_zero,
    show (2 - 1 : ℕ) = 1 by rfl] at hs2
  norm_num at hs2
  have ha3 : taylorCoeffZero convexSymmExampleTwo 3 = 1 / 3 := by linear_combination hs2 / 3
  have hs3 := heq_n 3 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs3
  simp only [hD0, hD1, hDk 2 le_rfl, hDk 3 (by decide), hderiv_c, ha3, Nat.sub_self, Nat.sub_zero,
    show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl] at hs3
  norm_num at hs3
  have ha4 : taylorCoeffZero convexSymmExampleTwo 4 = 1 / 4 := by linear_combination hs3 / 4
  have hs4 := heq_n 4 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at hs4
  simp only [hD0, hD1, hDk 2 le_rfl, hDk 3 (by decide), hDk 4 (by decide), hderiv_c, ha4,
    Nat.sub_self, Nat.sub_zero, show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show (4 - 3 : ℕ) = 1 by rfl] at hs4
  norm_num at hs4
  have ha5 : taylorCoeffZero convexSymmExampleTwo 5 = 1 / 5 := by linear_combination hs4 / 5
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- Exact evaluation `H_{2,2}(F_{g₂} / 2) = 35 / 55296` (`Example 2`, `main.tex:517`). -/
theorem logHankelDet_convexSymmExampleTwo_two_two :
    logHankelDet convexSymmExampleTwo 2 2 = 35 / 55296 := by
  have hfA := isConvexSymmetricPoints_convexSymmExampleTwo.isNormalizedAnalytic
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_convexSymmExampleTwo_two_to_five
  rw [logHankelDet_two_two_eq_taylorCoeffZero hfA, ha2, ha3, ha4, ha5]
  norm_num

/-- `Example 2` (`main.tex:517`): `‖H_{2,2}(F_{g₂} / 2)‖ = 35 / 55296 < 13 / 1080`. -/
theorem norm_logHankelDet_convexSymmExampleTwo_two_two :
    ‖logHankelDet convexSymmExampleTwo 2 2‖ = 35 / 55296 := by
  rw [logHankelDet_convexSymmExampleTwo_two_two]
  norm_num

/-- Strict inequality in `Example 2` (`main.tex:517`): `35 / 55296 < 13 / 1080`. -/
theorem norm_logHankelDet_convexSymmExampleTwo_lt :
    ‖logHankelDet convexSymmExampleTwo 2 2‖ < 13 / 1080 := by
  rw [norm_logHankelDet_convexSymmExampleTwo_two_two]
  norm_num

/-- The radical parameter `r₂ = 2 * (2 / 5)^(1/3) * (13 / 7)^(1/6)` in `g₁` (`main.tex:493`). -/
noncomputable def convexSymmCandidateParam : ℝ :=
  2 * (2 / 5 : ℝ) ^ (1 / 3 : ℝ) * (13 / 7 : ℝ) ^ (1 / 6 : ℝ)

/-- Definitional formula for `convexSymmCandidateParam`. -/
theorem convexSymmCandidateParam_def :
    convexSymmCandidateParam =
      2 * (2 / 5 : ℝ) ^ (1 / 3 : ℝ) * (13 / 7 : ℝ) ^ (1 / 6 : ℝ) := by
  rw [convexSymmCandidateParam]

/-- The candidate extremal function `g₁(z) = -(1 / r₂) * log (1 - r₂ z)` (`main.tex:493`). -/
noncomputable def convexSymmCandidateG1 (z : ℂ) : ℂ :=
  -(1 / (convexSymmCandidateParam : ℂ)) * Complex.log (1 - (convexSymmCandidateParam : ℂ) * z)

/-- The parameter `r₂` in `main.tex:493` satisfies `r₂⁶ = 3328 / 175 > 1`, so `1 < r₂`. -/
theorem one_lt_convexSymmCandidateParam : 1 < convexSymmCandidateParam := by
  have hr_pos : 0 < convexSymmCandidateParam := by
    rw [convexSymmCandidateParam_def]
    positivity
  have hpow6 : convexSymmCandidateParam ^ 6 = 3328 / 175 := by
    rw [convexSymmCandidateParam_def, mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 / 5 : ℝ) ^ (1 / 3 : ℝ)) 6,
      ← Real.rpow_natCast ((13 / 7 : ℝ) ^ (1 / 6 : ℝ)) 6,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hgt : (1 : ℝ) < convexSymmCandidateParam ^ 6 := by linarith
  by_contra hle
  have hr_le : convexSymmCandidateParam ≤ 1 := le_of_not_gt hle
  have hpow_le : convexSymmCandidateParam ^ 6 ≤ 1 :=
    pow_le_one₀ hr_pos.le hr_le
  linarith

/-- The candidate function `g₁` (`main.tex:493`) fails continuity/holomorphicity at
`1 / r₂ ∈ Metric.ball 0 1` and therefore does not belong to `K_S`. -/
theorem not_isConvexSymmetricPoints_convexSymmCandidateG1 :
    ¬ IsConvexSymmetricPoints convexSymmCandidateG1 := by
  intro hf
  have hr : 1 < convexSymmCandidateParam := one_lt_convexSymmCandidateParam
  have hr0 : (convexSymmCandidateParam : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  set z₀ : ℂ := (convexSymmCandidateParam : ℂ)⁻¹
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ hr
  have hcont : ContinuousAt convexSymmCandidateG1 z₀ :=
    hf.isNormalizedAnalytic.differentiableOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds hz₀_mem)
  have hexp_cont :
      ContinuousAt (fun z : ℂ ↦ Complex.exp (-((convexSymmCandidateParam : ℂ) *
        convexSymmCandidateG1 z))) z₀ :=
    ((continuousAt_const.mul hcont).neg).cexp
  have hlim0 :
      Tendsto (fun z : ℂ ↦ Complex.exp (-((convexSymmCandidateParam : ℂ) *
        convexSymmCandidateG1 z))) (𝓝[≠] z₀) (𝓝 0) := by
    have heq :
        (fun z : ℂ ↦ Complex.exp (-((convexSymmCandidateParam : ℂ) *
          convexSymmCandidateG1 z))) =ᶠ[𝓝[≠] z₀]
          fun z ↦ 1 - (convexSymmCandidateParam : ℂ) * z := by
      refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      have hden : 1 - (convexSymmCandidateParam : ℂ) * z ≠ 0 := by
        intro h0
        apply hz
        have h1 : (convexSymmCandidateParam : ℂ) * z = 1 := by linear_combination -h0
        calc z = z₀ * ((convexSymmCandidateParam : ℂ) * z) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
          _ = z₀ := by rw [h1, mul_one]
      have hcancel :
          -((convexSymmCandidateParam : ℂ) * convexSymmCandidateG1 z) =
            Complex.log (1 - (convexSymmCandidateParam : ℂ) * z) := by
        dsimp only [convexSymmCandidateG1]
        field_simp [hr0]
      dsimp only
      rw [hcancel, Complex.exp_log hden]
    have ht : Tendsto (fun z : ℂ ↦ 1 - (convexSymmCandidateParam : ℂ) * z) (𝓝[≠] z₀) (𝓝 0) := by
      have h0_eq : 1 - (convexSymmCandidateParam : ℂ) * z₀ = 0 := by
        simp [z₀, mul_inv_cancel₀ hr0]
      have hd : HasDerivAt (fun z : ℂ ↦ 1 - (convexSymmCandidateParam : ℂ) * z)
          (-(convexSymmCandidateParam : ℂ)) z₀ := by
        simpa using ((hasDerivAt_id' z₀).const_mul (convexSymmCandidateParam : ℂ)).const_sub 1
      simpa [h0_eq] using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.congr' heq.symm
  have hlim1 :
      Tendsto (fun z : ℂ ↦ Complex.exp (-((convexSymmCandidateParam : ℂ) *
        convexSymmCandidateG1 z))) (𝓝[≠] z₀) (𝓝 1) := by
    have hval :
        Complex.exp (-((convexSymmCandidateParam : ℂ) * convexSymmCandidateG1 z₀)) = 1 := by
      have h0 : 1 - (convexSymmCandidateParam : ℂ) * z₀ = 0 := by
        simp [z₀, mul_inv_cancel₀ hr0]
      dsimp only [convexSymmCandidateG1]
      simp [h0]
    simpa [hval] using hexp_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

end ExampleTwoAndErratum

end Papers.arxiv_2305_12500
