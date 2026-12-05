module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.PlancherelSymmetrization

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real Cosine Extension, Helmholtz Equation, and Tent-Cutoff Integration by Parts

Formalization of the real cosine representation of `E u`, the Helmholtz identity `Δ(E u) = -E u`,
and 1D tent-cutoff integration-by-parts helpers for Steps 3–4 of the Carneiro–Foschi–Oliveira e
Silva–Thiele (2017) identity in Section 2 (lines 142–145) of Lars Becker, *Sharp Fourier
extension for functions with localized support on the circle* (`arXiv:2304.02345`):

1. **Real-valued cosine formula for antipodal `u`** (`circleExtensionReal`,
   `circleExtension_ofReal_antipodal_eq`):
   for real-valued antipodal `u : ℝ → ℝ` (`u(θ + π) = u(θ)`),
   `(E u)(ξ) = 2 ∫_0^π u(θ) cos ⟪ω(θ), ξ⟫ dθ ∈ ℝ`.
2. **Coordinate partial derivatives and Helmholtz equation `Δ(E u) = -E u`**
   (`circleExtensionPartial0`, `circleExtensionPartial1`, `circleExtensionSecond0`,
   `circleExtensionSecond1`, `hasDerivAt_circleExtensionReal_zero`,
   `hasDerivAt_circleExtensionPartial0_zero`, `hasDerivAt_circleExtensionReal_one`,
   `hasDerivAt_circleExtensionPartial1_one`, `circleExtensionSecond_add_eq_neg`,
   `continuous_circleExtension_family`, `abs_circleExtensionPartial_le`):
   differentiating twice under the integral sign gives `(∂₀² + ∂₁²)(E u) = -E u`.
3. **Tent cutoff and 1D integration by parts** (`tentCutoff`, `integral_tentCutoff_ibp_1d`,
   `abs_pow_five_le_sqrt_mul_pow_six_add`):
   piecewise-linear cutoff `max 0 (min 1 (2 - |t| / R))` and boundary-annulus remainder identity
   for `5 w⁴ (w')² + w⁵ w''`.

## Main declarations

- `Papers.arxiv_2304_02345.circleExtensionReal`
- `Papers.arxiv_2304_02345.circleExtensionPartial0`,
  `Papers.arxiv_2304_02345.circleExtensionPartial1`
- `Papers.arxiv_2304_02345.circleExtensionSecond0`,
  `Papers.arxiv_2304_02345.circleExtensionSecond1`
- `Papers.arxiv_2304_02345.circleExtension_ofReal_antipodal_eq`
- `Papers.arxiv_2304_02345.circleExtensionSecond_add_eq_neg`
- `Papers.arxiv_2304_02345.tentCutoff`
- `Papers.arxiv_2304_02345.integral_tentCutoff_ibp_1d`
- `Papers.arxiv_2304_02345.continuous_circleExtension_family`,
  `Papers.arxiv_2304_02345.abs_circleExtensionPartial_le`

## Source correspondence

In `main.tex`:
- Section 2, Steps 3–4 prerequisites (lines 142–145).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2304_02345


/-! ### 1. Real Cosine Representation and Partial Derivatives of `E u` -/

/-- Real-valued cosine integral `2 ∫_0^π u(θ) cos ⟪ω(θ), ξ⟫ dθ` representing `(E u)(ξ)` for
real-valued antipodal functions `u : ℝ → ℝ`. -/
noncomputable def circleExtensionReal (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)

/-- Unfolding lemma for `circleExtensionReal`. -/
theorem circleExtensionReal_def (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleExtensionReal u ξ =
      2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ) := rfl

/-- First partial derivative `∂₀ (E u)(ξ) = -2 ∫_0^π u(θ) cos θ sin ⟪ω(θ), ξ⟫ dθ`. -/
noncomputable def circleExtensionPartial0 (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.cos θ * Real.sin (⟪circlePoint θ, ξ⟫_ℝ)

/-- Unfolding lemma for `circleExtensionPartial0`. -/
theorem circleExtensionPartial0_def (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleExtensionPartial0 u ξ =
      -2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.cos θ * Real.sin (⟪circlePoint θ, ξ⟫_ℝ) := rfl

/-- First partial derivative `∂₁ (E u)(ξ) = -2 ∫_0^π u(θ) sin θ sin ⟪ω(θ), ξ⟫ dθ`. -/
noncomputable def circleExtensionPartial1 (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.sin θ * Real.sin (⟪circlePoint θ, ξ⟫_ℝ)

/-- Unfolding lemma for `circleExtensionPartial1`. -/
theorem circleExtensionPartial1_def (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleExtensionPartial1 u ξ =
      -2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.sin θ * Real.sin (⟪circlePoint θ, ξ⟫_ℝ) := rfl

/-- Second partial derivative `∂₀² (E u)(ξ) = -2 ∫_0^π u(θ) cos² θ cos ⟪ω(θ), ξ⟫ dθ`. -/
noncomputable def circleExtensionSecond0 (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.cos θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)

/-- Second partial derivative `∂₁² (E u)(ξ) = -2 ∫_0^π u(θ) sin² θ cos ⟪ω(θ), ξ⟫ dθ`. -/
noncomputable def circleExtensionSecond1 (u : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * ∫ θ in Ioo 0 Real.pi, u θ * Real.sin θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)

private lemma inner_circlePoint_eq (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪circlePoint θ, ξ⟫_ℝ = ξ.ofLp 0 * Real.cos θ + ξ.ofLp 1 * Real.sin θ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, circlePoint_apply_zero, circlePoint_apply_one,
    RCLike.inner_apply, conj_trivial]

/-- For a bounded measurable real-valued antipodal function `u : ℝ → ℝ`,
`circleExtension (fun θ ↦ (u θ : ℂ)) ξ = (circleExtensionReal u ξ : ℂ)`. -/
theorem circleExtension_ofReal_antipodal_eq {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_bdd : ∀ θ, |u θ| ≤ M) (hu_anti : ∀ θ, u (θ + Real.pi) = u θ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleExtension (fun θ ↦ (u θ : ℂ)) ξ = (circleExtensionReal u ξ : ℂ) := by
  rw [circleExtension_def, circleExtensionReal]
  have hsplit : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
      (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) : Set ℝ) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton Real.pi)
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx ⊢
      rcases hx with ⟨⟨hx0, hx2pi⟩, h1, h2⟩
      exact mem_singleton_iff.mpr
        (le_antisymm (h2.resolve_right (not_le.mpr hx2pi)) (h1.resolve_left (not_le.mpr hx0)))
    · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      simp only [Set.mem_sdiff, mem_empty_iff_false] at hx ⊢
      rcases hx with ⟨⟨hx0, hxp⟩ | ⟨hxp, hx2pi⟩, hnot⟩
      · exact hnot ⟨hx0, by linarith [Real.pi_pos]⟩
      · exact hnot ⟨by linarith [Real.pi_pos], hx2pi⟩
  have hint_c : ∀ a b : ℝ, IntegrableOn (fun θ : ℝ ↦
      (u θ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ))) (Ioo a b) volume := by
    intro a b
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ M (ae_of_all _ fun θ ↦ ?_))
    · exact ((Complex.measurable_ofReal.comp hu_m).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ) =
          ((-⟪circlePoint θ, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hu_bdd θ
  rw [setIntegral_congr_set hsplit, setIntegral_union
    (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioo 0 Real.pi)
      (h2 : x ∈ Ioo Real.pi (2 * Real.pi)) ↦ lt_asymm h1.2 h2.1)
    measurableSet_Ioo (hint_c 0 Real.pi) (hint_c Real.pi (2 * Real.pi))]
  have himg : (· + Real.pi) '' Ioo (0 : ℝ) Real.pi = Ioo Real.pi (2 * Real.pi) := by
    ext β; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨θ, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨β - Real.pi, ⟨by linarith, by linarith⟩, sub_add_cancel β Real.pi⟩⟩
  have hmp := measurePreserving_add_right (volume : Measure ℝ) Real.pi
  have hemb := (Homeomorph.addRight Real.pi).measurableEmbedding
  have hp2 : ∫ θ in Ioo Real.pi (2 * Real.pi),
      (u θ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)) =
      ∫ θ in Ioo 0 Real.pi,
        (u θ : ℂ) * Complex.exp (Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)) := by
    rw [← himg, hmp.setIntegral_image_emb hemb]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [hu_anti θ, circlePoint_add_pi, inner_neg_left]
    congr 2; push_cast; ring
  have hint_c2 : IntegrableOn (fun θ : ℝ ↦
      (u θ : ℂ) * Complex.exp (Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)))
      (Ioo 0 Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ M (ae_of_all _ fun θ ↦ ?_))
    · exact ((Complex.measurable_ofReal.comp hu_m).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ) =
          ((⟪circlePoint θ, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hu_bdd θ
  rw [hp2, ← integral_add (hint_c 0 Real.pi) hint_c2]
  have hcos_pt : (∫ θ in Ioo 0 Real.pi,
      ((u θ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)) +
        (u θ : ℂ) * Complex.exp (Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)))) =
      ∫ θ in Ioo 0 Real.pi,
        Complex.ofRealCLM (2 * (u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    change _ = (((2 * (u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)) : ℝ) : ℂ))
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    have he1 : Complex.exp (Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)) =
        Complex.cos (⟪circlePoint θ, ξ⟫_ℝ : ℂ) +
          Complex.sin (⟪circlePoint θ, ξ⟫_ℝ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have he2 : Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)) =
        Complex.cos (⟪circlePoint θ, ξ⟫_ℝ : ℂ) -
          Complex.sin (⟪circlePoint θ, ξ⟫_ℝ : ℂ) * Complex.I := by
      rw [show -Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ) =
          (-(⟪circlePoint θ, ξ⟫_ℝ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [he1, he2]; ring
  have hint_r : IntegrableOn (fun θ : ℝ ↦ 2 * (u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)))
      (Ioo 0 Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (2 * M) (ae_of_all _ fun θ ↦ ?_))
    · exact (measurable_const.mul (hu_m.mul (Real.continuous_cos.measurable.comp
        (continuous_circlePoint.inner continuous_const).measurable))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have h1 : |u θ| * |Real.cos (⟪circlePoint θ, ξ⟫_ℝ)| ≤ M * 1 :=
        mul_le_mul (hu_bdd θ) (Real.abs_cos_le_one _) (abs_nonneg _) hM
      linarith
  rw [hcos_pt, Complex.ofRealCLM.integral_comp_comm hint_r]
  change (((∫ θ in Ioo 0 Real.pi, 2 * (u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)) : ℝ) : ℂ)) = _
  rw [integral_const_mul]

private lemma integrableOn_Ioo_pi_of_bound {f : ℝ → ℝ} {C : ℝ}
    (hf_m : Measurable f) (hf_bdd : ∀ θ, |f θ| ≤ C) :
    IntegrableOn f (Ioo 0 Real.pi) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.integrable one_le_two
    (MemLp.of_bound hf_m.aestronglyMeasurable C (ae_of_all _ fun θ ↦ ?_))
  rw [Real.norm_eq_abs]; exact hf_bdd θ

/-- First partial derivative of `circleExtensionReal u` along coordinate `0`. -/
theorem hasDerivAt_circleExtensionReal_zero {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_bdd : ∀ θ, |u θ| ≤ M) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun x₀ : ℝ ↦ circleExtensionReal u (WithLp.toLp 2 ![x₀, ξ 1]))
      (circleExtensionPartial0 u ξ) (ξ 0) := by
  let μ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let F : ℝ → ℝ → ℝ := fun x₀ θ ↦ u θ * Real.cos (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ)
  let F' : ℝ → ℝ → ℝ :=
    fun x₀ θ ↦ -(u θ * Real.cos θ * Real.sin (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ))
  have hdiff_pt : ∀ (x₀ θ : ℝ), HasDerivAt (F · θ) (F' x₀ θ) x₀ := by
    intro x₀ θ
    have hlin :
        HasDerivAt (fun t : ℝ ↦ t * Real.cos θ + ξ.ofLp 1 * Real.sin θ) (Real.cos θ) x₀ := by
      simpa using ((hasDerivAt_id x₀).mul_const (Real.cos θ)).add_const (ξ.ofLp 1 * Real.sin θ)
    have hcos := (Real.hasDerivAt_cos (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ)).comp x₀ hlin
    exact (hcos.const_mul (u θ)).congr_deriv (by dsimp only [F']; ring)
  have hmeas_F : ∀ x₀ : ℝ, Measurable (F x₀) := fun x₀ ↦
    hu_m.mul (Real.continuous_cos.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add (measurable_const.mul Real.measurable_sin)))
  have hmeas_F' : ∀ x₀ : ℝ, Measurable (F' x₀) := fun x₀ ↦
    ((hu_m.mul Real.measurable_cos).mul (Real.continuous_sin.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add
        (measurable_const.mul Real.measurable_sin)))).neg
  have hbnd : ∀ (x₀ θ : ℝ), ‖F' x₀ θ‖ ≤ M := fun x₀ θ ↦ by
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
    calc
      |u θ| * |Real.cos θ| * |Real.sin (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ)|
        ≤ M * 1 * 1 :=
          mul_le_mul (mul_le_mul (hu_bdd θ) (Real.abs_cos_le_one θ) (abs_nonneg _) hM)
            (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
      _ = M := by ring
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := univ)
    (F := F) (F' := F') (x₀ := ξ.ofLp 0) Filter.univ_mem
    (Filter.Eventually.of_forall fun x₀ ↦ (hmeas_F x₀).aestronglyMeasurable)
    (integrableOn_Ioo_pi_of_bound (hmeas_F (ξ.ofLp 0)) fun θ ↦ by
      dsimp only [F]; rw [abs_mul]
      calc |u θ| * |Real.cos _| ≤ M * 1 :=
            mul_le_mul (hu_bdd θ) (Real.abs_cos_le_one _) (abs_nonneg _) hM
        _ = M := mul_one M)
    (hmeas_F' (ξ.ofLp 0)).aestronglyMeasurable
    (ae_of_all _ fun θ x₀ _ ↦ hbnd x₀ θ)
    (integrableOn_Ioo_pi_of_bound measurable_const fun _ ↦ (abs_of_nonneg hM).le)
    (ae_of_all _ fun θ x₀ _ ↦ hdiff_pt x₀ θ)
  have hfn_eq : (fun x₀ : ℝ ↦ circleExtensionReal u (WithLp.toLp 2 ![x₀, ξ 1])) =
      fun x₀ : ℝ ↦ 2 * ∫ θ in Ioo 0 Real.pi, F x₀ θ := by
    ext x₀; dsimp only [circleExtensionReal, F]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [inner_circlePoint_eq]; rfl
  rw [hfn_eq]
  refine (hdom.2.const_mul 2).congr_deriv ?_
  dsimp only [circleExtensionPartial0, F']
  rw [integral_neg, show (2 : ℝ) * -(∫ a in Ioo 0 Real.pi,
      u a * Real.cos a * Real.sin (ξ.ofLp 0 * Real.cos a + ξ.ofLp 1 * Real.sin a)) =
    -2 * ∫ a in Ioo 0 Real.pi,
      u a * Real.cos a * Real.sin (ξ.ofLp 0 * Real.cos a + ξ.ofLp 1 * Real.sin a) by ring]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [inner_circlePoint_eq]

/-- Second partial derivative of `circleExtensionReal u` along coordinate `0`. -/
theorem hasDerivAt_circleExtensionPartial0_zero {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_bdd : ∀ θ, |u θ| ≤ M) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun x₀ : ℝ ↦ circleExtensionPartial0 u (WithLp.toLp 2 ![x₀, ξ 1]))
      (circleExtensionSecond0 u ξ) (ξ 0) := by
  let μ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let F : ℝ → ℝ → ℝ :=
    fun x₀ θ ↦ u θ * Real.cos θ * Real.sin (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ)
  let F' : ℝ → ℝ → ℝ :=
    fun x₀ θ ↦ u θ * Real.cos θ ^ 2 * Real.cos (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ)
  have hdiff_pt : ∀ (x₀ θ : ℝ), HasDerivAt (F · θ) (F' x₀ θ) x₀ := by
    intro x₀ θ
    have hlin :
        HasDerivAt (fun t : ℝ ↦ t * Real.cos θ + ξ.ofLp 1 * Real.sin θ) (Real.cos θ) x₀ := by
      simpa using ((hasDerivAt_id x₀).mul_const (Real.cos θ)).add_const (ξ.ofLp 1 * Real.sin θ)
    have hsin := (Real.hasDerivAt_sin (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ)).comp x₀ hlin
    exact (hsin.const_mul (u θ * Real.cos θ)).congr_deriv (by dsimp only [F']; ring)
  have hmeas_F : ∀ x₀ : ℝ, Measurable (F x₀) := fun x₀ ↦
    (hu_m.mul Real.measurable_cos).mul (Real.continuous_sin.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add (measurable_const.mul Real.measurable_sin)))
  have hmeas_F' : ∀ x₀ : ℝ, Measurable (F' x₀) := fun x₀ ↦
    (hu_m.mul (Real.measurable_cos.pow_const 2)).mul (Real.continuous_cos.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add (measurable_const.mul Real.measurable_sin)))
  have hbnd : ∀ (x₀ θ : ℝ), ‖F' x₀ θ‖ ≤ M := fun x₀ θ ↦ by
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hcsq : |Real.cos θ| ^ 2 ≤ 1 := by
      nlinarith [Real.abs_cos_le_one θ, abs_nonneg (Real.cos θ)]
    calc
      |u θ| * |Real.cos θ| ^ 2 * |Real.cos (x₀ * Real.cos θ + ξ.ofLp 1 * Real.sin θ)|
        ≤ M * 1 * 1 :=
          mul_le_mul (mul_le_mul (hu_bdd θ) hcsq (sq_nonneg _) hM)
            (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
      _ = M := by ring
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := univ)
    (F := F) (F' := F') (x₀ := ξ.ofLp 0) Filter.univ_mem
    (Filter.Eventually.of_forall fun x₀ ↦ (hmeas_F x₀).aestronglyMeasurable)
    (integrableOn_Ioo_pi_of_bound (hmeas_F (ξ.ofLp 0)) fun θ ↦ by
      dsimp only [F]; rw [abs_mul, abs_mul]
      calc |u θ| * |Real.cos θ| * |Real.sin _| ≤ M * 1 * 1 :=
            mul_le_mul (mul_le_mul (hu_bdd θ) (Real.abs_cos_le_one _) (abs_nonneg _) hM)
              (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
        _ = M := by ring)
    (hmeas_F' (ξ.ofLp 0)).aestronglyMeasurable
    (ae_of_all _ fun θ x₀ _ ↦ hbnd x₀ θ)
    (integrableOn_Ioo_pi_of_bound measurable_const fun _ ↦ (abs_of_nonneg hM).le)
    (ae_of_all _ fun θ x₀ _ ↦ hdiff_pt x₀ θ)
  have hfn_eq : (fun x₀ : ℝ ↦ circleExtensionPartial0 u (WithLp.toLp 2 ![x₀, ξ 1])) =
      fun x₀ : ℝ ↦ (-2) * ∫ θ in Ioo 0 Real.pi, F x₀ θ := by
    ext x₀; dsimp only [circleExtensionPartial0, F]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [inner_circlePoint_eq]; rfl
  rw [hfn_eq]
  refine (hdom.2.const_mul (-2)).congr_deriv ?_
  dsimp only [circleExtensionSecond0, F']
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [inner_circlePoint_eq]

/-- First partial derivative of `circleExtensionReal u` along coordinate `1`. -/
theorem hasDerivAt_circleExtensionReal_one {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_bdd : ∀ θ, |u θ| ≤ M) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun x₁ : ℝ ↦ circleExtensionReal u (WithLp.toLp 2 ![ξ 0, x₁]))
      (circleExtensionPartial1 u ξ) (ξ 1) := by
  let μ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let F : ℝ → ℝ → ℝ := fun x₁ θ ↦ u θ * Real.cos (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ)
  let F' : ℝ → ℝ → ℝ :=
    fun x₁ θ ↦ -(u θ * Real.sin θ * Real.sin (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ))
  have hdiff_pt : ∀ (x₁ θ : ℝ), HasDerivAt (F · θ) (F' x₁ θ) x₁ := by
    intro x₁ θ
    have hlin :
        HasDerivAt (fun t : ℝ ↦ ξ.ofLp 0 * Real.cos θ + t * Real.sin θ) (Real.sin θ) x₁ := by
      simpa using ((hasDerivAt_id x₁).mul_const (Real.sin θ)).const_add (ξ.ofLp 0 * Real.cos θ)
    have hcos := (Real.hasDerivAt_cos (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ)).comp x₁ hlin
    exact (hcos.const_mul (u θ)).congr_deriv (by dsimp only [F']; ring)
  have hmeas_F : ∀ x₁ : ℝ, Measurable (F x₁) := fun x₁ ↦
    hu_m.mul (Real.continuous_cos.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add (measurable_const.mul Real.measurable_sin)))
  have hmeas_F' : ∀ x₁ : ℝ, Measurable (F' x₁) := fun x₁ ↦
    ((hu_m.mul Real.measurable_sin).mul (Real.continuous_sin.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add
        (measurable_const.mul Real.measurable_sin)))).neg
  have hbnd : ∀ (x₁ θ : ℝ), ‖F' x₁ θ‖ ≤ M := fun x₁ θ ↦ by
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
    calc
      |u θ| * |Real.sin θ| * |Real.sin (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ)|
        ≤ M * 1 * 1 :=
          mul_le_mul (mul_le_mul (hu_bdd θ) (Real.abs_sin_le_one θ) (abs_nonneg _) hM)
            (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
      _ = M := by ring
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := univ)
    (F := F) (F' := F') (x₀ := ξ.ofLp 1) Filter.univ_mem
    (Filter.Eventually.of_forall fun x₁ ↦ (hmeas_F x₁).aestronglyMeasurable)
    (integrableOn_Ioo_pi_of_bound (hmeas_F (ξ.ofLp 1)) fun θ ↦ by
      dsimp only [F]; rw [abs_mul]
      calc |u θ| * |Real.cos _| ≤ M * 1 :=
            mul_le_mul (hu_bdd θ) (Real.abs_cos_le_one _) (abs_nonneg _) hM
        _ = M := mul_one M)
    (hmeas_F' (ξ.ofLp 1)).aestronglyMeasurable
    (ae_of_all _ fun θ x₁ _ ↦ hbnd x₁ θ)
    (integrableOn_Ioo_pi_of_bound measurable_const fun _ ↦ (abs_of_nonneg hM).le)
    (ae_of_all _ fun θ x₁ _ ↦ hdiff_pt x₁ θ)
  have hfn_eq : (fun x₁ : ℝ ↦ circleExtensionReal u (WithLp.toLp 2 ![ξ 0, x₁])) =
      fun x₁ : ℝ ↦ 2 * ∫ θ in Ioo 0 Real.pi, F x₁ θ := by
    ext x₁; dsimp only [circleExtensionReal, F]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [inner_circlePoint_eq]; rfl
  rw [hfn_eq]
  refine (hdom.2.const_mul 2).congr_deriv ?_
  dsimp only [circleExtensionPartial1, F']
  rw [integral_neg, show (2 : ℝ) * -(∫ a in Ioo 0 Real.pi,
      u a * Real.sin a * Real.sin (ξ.ofLp 0 * Real.cos a + ξ.ofLp 1 * Real.sin a)) =
    -2 * ∫ a in Ioo 0 Real.pi,
      u a * Real.sin a * Real.sin (ξ.ofLp 0 * Real.cos a + ξ.ofLp 1 * Real.sin a) by ring]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [inner_circlePoint_eq]

/-- Second partial derivative of `circleExtensionReal u` along coordinate `1`. -/
theorem hasDerivAt_circleExtensionPartial1_one {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_bdd : ∀ θ, |u θ| ≤ M) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun x₁ : ℝ ↦ circleExtensionPartial1 u (WithLp.toLp 2 ![ξ 0, x₁]))
      (circleExtensionSecond1 u ξ) (ξ 1) := by
  let μ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let F : ℝ → ℝ → ℝ :=
    fun x₁ θ ↦ u θ * Real.sin θ * Real.sin (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ)
  let F' : ℝ → ℝ → ℝ :=
    fun x₁ θ ↦ u θ * Real.sin θ ^ 2 * Real.cos (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ)
  have hdiff_pt : ∀ (x₁ θ : ℝ), HasDerivAt (F · θ) (F' x₁ θ) x₁ := by
    intro x₁ θ
    have hlin :
        HasDerivAt (fun t : ℝ ↦ ξ.ofLp 0 * Real.cos θ + t * Real.sin θ) (Real.sin θ) x₁ := by
      simpa using ((hasDerivAt_id x₁).mul_const (Real.sin θ)).const_add (ξ.ofLp 0 * Real.cos θ)
    have hsin := (Real.hasDerivAt_sin (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ)).comp x₁ hlin
    exact (hsin.const_mul (u θ * Real.sin θ)).congr_deriv (by dsimp only [F']; ring)
  have hmeas_F : ∀ x₁ : ℝ, Measurable (F x₁) := fun x₁ ↦
    (hu_m.mul Real.measurable_sin).mul (Real.continuous_sin.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add (measurable_const.mul Real.measurable_sin)))
  have hmeas_F' : ∀ x₁ : ℝ, Measurable (F' x₁) := fun x₁ ↦
    (hu_m.mul (Real.measurable_sin.pow_const 2)).mul (Real.continuous_cos.measurable.comp
      ((measurable_const.mul Real.measurable_cos).add (measurable_const.mul Real.measurable_sin)))
  have hbnd : ∀ (x₁ θ : ℝ), ‖F' x₁ θ‖ ≤ M := fun x₁ θ ↦ by
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hssq : |Real.sin θ| ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one θ, abs_nonneg (Real.sin θ)]
    calc
      |u θ| * |Real.sin θ| ^ 2 * |Real.cos (ξ.ofLp 0 * Real.cos θ + x₁ * Real.sin θ)|
        ≤ M * 1 * 1 :=
          mul_le_mul (mul_le_mul (hu_bdd θ) hssq (sq_nonneg _) hM)
            (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
      _ = M := by ring
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := univ)
    (F := F) (F' := F') (x₀ := ξ.ofLp 1) Filter.univ_mem
    (Filter.Eventually.of_forall fun x₁ ↦ (hmeas_F x₁).aestronglyMeasurable)
    (integrableOn_Ioo_pi_of_bound (hmeas_F (ξ.ofLp 1)) fun θ ↦ by
      dsimp only [F]; rw [abs_mul, abs_mul]
      calc |u θ| * |Real.sin θ| * |Real.sin _| ≤ M * 1 * 1 :=
            mul_le_mul (mul_le_mul (hu_bdd θ) (Real.abs_sin_le_one _) (abs_nonneg _) hM)
              (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
        _ = M := by ring)
    (hmeas_F' (ξ.ofLp 1)).aestronglyMeasurable
    (ae_of_all _ fun θ x₁ _ ↦ hbnd x₁ θ)
    (integrableOn_Ioo_pi_of_bound measurable_const fun _ ↦ (abs_of_nonneg hM).le)
    (ae_of_all _ fun θ x₁ _ ↦ hdiff_pt x₁ θ)
  have hfn_eq : (fun x₁ : ℝ ↦ circleExtensionPartial1 u (WithLp.toLp 2 ![ξ 0, x₁])) =
      fun x₁ : ℝ ↦ (-2) * ∫ θ in Ioo 0 Real.pi, F x₁ θ := by
    ext x₁; dsimp only [circleExtensionPartial1, F]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [inner_circlePoint_eq]; rfl
  rw [hfn_eq]
  refine (hdom.2.const_mul (-2)).congr_deriv ?_
  dsimp only [circleExtensionSecond1, F']
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [inner_circlePoint_eq]

/-- **Helmholtz equation** `Δ(E u) = -E u` on `ℝ²` (`cos² θ + sin² θ = 1`). -/
theorem circleExtensionSecond_add_eq_neg {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_bdd : ∀ θ, |u θ| ≤ M) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleExtensionSecond0 u ξ + circleExtensionSecond1 u ξ = -circleExtensionReal u ξ := by
  dsimp only [circleExtensionSecond0, circleExtensionSecond1, circleExtensionReal]
  have hi0 := integrableOn_Ioo_pi_of_bound
    (f := fun θ ↦ u θ * Real.cos θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ))
    ((hu_m.mul (Real.measurable_cos.pow_const 2)).mul
      (Real.continuous_cos.measurable.comp
        (continuous_circlePoint.inner continuous_const).measurable))
    fun θ ↦ by
      rw [abs_mul, abs_mul, abs_pow]
      have h1 : |Real.cos θ| ^ 2 ≤ 1 := by
        nlinarith [Real.abs_cos_le_one θ, abs_nonneg (Real.cos θ)]
      calc |u θ| * |Real.cos θ| ^ 2 * |Real.cos _| ≤ M * 1 * 1 :=
            mul_le_mul (mul_le_mul (hu_bdd θ) h1 (sq_nonneg _) hM)
              (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
        _ = M := by ring
  have hi1 := integrableOn_Ioo_pi_of_bound
    (f := fun θ ↦ u θ * Real.sin θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ))
    ((hu_m.mul (Real.measurable_sin.pow_const 2)).mul
      (Real.continuous_cos.measurable.comp
        (continuous_circlePoint.inner continuous_const).measurable))
    fun θ ↦ by
      rw [abs_mul, abs_mul, abs_pow]
      have h1 : |Real.sin θ| ^ 2 ≤ 1 := by
        nlinarith [Real.abs_sin_le_one θ, abs_nonneg (Real.sin θ)]
      calc |u θ| * |Real.sin θ| ^ 2 * |Real.cos _| ≤ M * 1 * 1 :=
            mul_le_mul (mul_le_mul (hu_bdd θ) h1 (sq_nonneg _) hM)
              (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
        _ = M := by ring
  rw [← mul_add, ← integral_add hi0 hi1]
  have hsum : (∫ θ in Ioo 0 Real.pi,
      (u θ * Real.cos θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ) +
        u θ * Real.sin θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ))) =
      ∫ θ in Ioo 0 Real.pi, u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    calc
      u θ * Real.cos θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ) +
          u θ * Real.sin θ ^ 2 * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)
        = u θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.cos (⟪circlePoint θ, ξ⟫_ℝ) := by ring
      _ = u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ) := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsum]; ring


/-- Piecewise-linear 1D tent cutoff `max 0 (min 1 (2 - |t| / R))` equal to `1` on `[-R, R]` and
supported in `[-2R, 2R]`. -/
noncomputable def tentCutoff (R t : ℝ) : ℝ :=
  max 0 (min 1 (2 - |t| / R))

theorem tentCutoff_nonneg (R t : ℝ) : 0 ≤ tentCutoff R t :=
  le_max_left _ _

theorem tentCutoff_le_one (R t : ℝ) : tentCutoff R t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem continuous_tentCutoff (R : ℝ) : Continuous (tentCutoff R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const R)))

theorem tentCutoff_eq_zero_of_abs_ge {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ |t|) :
    tentCutoff R t = 0 := by
  dsimp only [tentCutoff]
  have h1 : 2 ≤ |t| / R := (le_div_iff₀ hR).mpr ht
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem tentCutoff_eq_one_of_abs_le {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R) :
    tentCutoff R t = 1 := by
  dsimp only [tentCutoff]
  have h1 : |t| / R ≤ 1 := (div_le_iff₀ hR).mpr (by linarith)
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem tentCutoff_eq_of_mem_Icc_neg {R t : ℝ} (hR : 0 < R) (ht1 : -2 * R ≤ t) (ht2 : t ≤ -R) :
    tentCutoff R t = 2 + t / R := by
  dsimp only [tentCutoff]
  have ht0 : t ≤ 0 := by linarith
  rw [abs_of_nonpos ht0, neg_div, sub_neg_eq_add]
  have hlo : 0 ≤ 2 + t / R := by
    have : -2 ≤ t / R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  have hhi : 2 + t / R ≤ 1 := by
    have : t / R ≤ -1 := (div_le_iff₀ hR).mpr (by linarith)
    linarith
  rw [min_eq_right (by linarith), max_eq_right hlo]

theorem tentCutoff_eq_of_mem_Icc_pos {R t : ℝ} (hR : 0 < R) (ht1 : R ≤ t) (ht2 : t ≤ 2 * R) :
    tentCutoff R t = 2 - t / R := by
  dsimp only [tentCutoff]
  have ht0 : 0 ≤ t := by linarith
  rw [abs_of_nonneg ht0]
  have hlo : 0 ≤ 2 - t / R := by
    have : t / R ≤ 2 := (div_le_iff₀ hR).mpr (by linarith)
    linarith
  have hhi : 2 - t / R ≤ 1 := by
    have : 1 ≤ t / R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  rw [min_eq_right (by linarith), max_eq_right hlo]

theorem tentCutoff_tendsto_one (t : ℝ) :
    Tendsto (fun n : ℕ ↦ tentCutoff (n + 1 : ℝ) t) atTop (nhds 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hn_cast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  exact tentCutoff_eq_one_of_abs_le (by positivity) (by linarith)

theorem integral_tentCutoff_ibp_1d {w w' w'' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (w'' t) t)
    (hw''_cont : Continuous w'') {R : ℝ} (hR : 0 < R) :
    (∫ t : ℝ, tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
      -(R⁻¹ * ∫ t in (-2 * R)..(-R), w t ^ 5 * w' t) +
        R⁻¹ * ∫ t in R..(2 * R), w t ^ 5 * w' t := by
  have hw_cont : Continuous w :=
    Differentiable.continuous fun t ↦ (hw t).differentiableAt
  have hw'_cont : Continuous w' :=
    Differentiable.continuous fun t ↦ (hw' t).differentiableAt
  have hG_cont : Continuous (fun t ↦ 5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t) :=
    ((continuous_const.mul (hw_cont.pow 4)).mul (hw'_cont.pow 2)).add
      ((hw_cont.pow 5).mul hw''_cont)
  have hF_cont :
      Continuous (fun t ↦ tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) :=
    (continuous_tentCutoff R).mul hG_cont
  -- Restrict integral over `ℝ` to `Ioc (-2 * R) (2 * R)`
  have hsupp : (fun t : ℝ ↦ tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
      (Ioc (-2 * R) (2 * R)).indicator
        (fun t : ℝ ↦ tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) := by
    ext t; by_cases ht : t ∈ Ioc (-2 * R) (2 * R)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      have habs : 2 * R ≤ |t| := by
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      rw [tentCutoff_eq_zero_of_abs_ge hR habs, zero_mul]
  rw [hsupp, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
  -- Split `(-2R)..(2R)` at `-R` and `R`
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (-2 * R) R) (hF_cont.intervalIntegrable R (2 * R)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (-2 * R) (-R)) (hF_cont.intervalIntegrable (-R) R)]
  -- Piece 1: `(-2R)..(-R)`
  have hp1 :
      (∫ t in (-2 * R)..(-R), tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
      w (-R) ^ 5 * w' (-R) - R⁻¹ * ∫ t in (-2 * R)..(-R), w t ^ 5 * w' t := by
    have hcongr1 :
        (∫ t in (-2 * R)..(-R), tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
        ∫ t in (-2 * R)..(-R), (2 + t / R) * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : -2 * R ≤ -R)] at ht
      rw [tentCutoff_eq_of_mem_Icc_neg hR ht.1 ht.2]
    rw [hcongr1]
    have hd1 : ∀ t ∈ uIcc (-2 * R) (-R),
        HasDerivAt (fun s ↦ (2 + s / R) * (w s ^ 5 * w' s))
          (R⁻¹ * (w t ^ 5 * w' t) +
            (2 + t / R) * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 + s / R) R⁻¹ t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const R⁻¹).const_add 2
      have hwp : HasDerivAt (fun s ↦ w s ^ 5 * w' s)
          (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t) t := by
        have hw5 : HasDerivAt (fun s ↦ w s ^ 5) (5 * w t ^ 4 * w' t) t := by
          convert (hw t).pow 5 using 1
        convert hw5.mul (hw' t) using 1
        ring
      convert hlin.mul hwp using 1
    have hint_a : IntervalIntegrable (fun t ↦ R⁻¹ * (w t ^ 5 * w' t)) volume (-2 * R) (-R) :=
      (continuous_const.mul ((hw_cont.pow 5).mul hw'_cont)).intervalIntegrable _ _
    have hint_b : IntervalIntegrable
        (fun t ↦ (2 + t / R) * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) volume (-2 * R) (-R) :=
      ((continuous_const.add (continuous_id.div_const R)).mul hG_cont).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hint_a.add hint_b)
    rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_const_mul] at hftc
    have hbot : (2 + (-2 * R) / R) * (w (-2 * R) ^ 5 * w' (-2 * R)) = 0 := by
      have : (-2 * R) / R = -2 := by field_simp [hR.ne']
      rw [this]; ring
    have htop : (2 + (-R) / R) * (w (-R) ^ 5 * w' (-R)) = w (-R) ^ 5 * w' (-R) := by
      have : (-R) / R = -1 := by field_simp [hR.ne']
      rw [this]; ring
    rw [hbot, htop] at hftc
    linarith
  -- Piece 2: `(-R)..R`
  have hp2 : (∫ t in (-R)..R, tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
      w R ^ 5 * w' R - w (-R) ^ 5 * w' (-R) := by
    have hcongr2 :
        (∫ t in (-R)..R, tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
        ∫ t in (-R)..R, (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : -R ≤ R)] at ht
      rw [tentCutoff_eq_one_of_abs_le hR (abs_le.mpr ht), one_mul]
    rw [hcongr2]
    have hd2 : ∀ t ∈ uIcc (-R) R,
        HasDerivAt (fun s ↦ w s ^ 5 * w' s)
          (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t) t := by
      intro t _
      have hw5 : HasDerivAt (fun s ↦ w s ^ 5) (5 * w t ^ 4 * w' t) t := by
        convert (hw t).pow 5 using 1
      convert hw5.mul (hw' t) using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hG_cont.intervalIntegrable (-R) R)
  -- Piece 3: `R..(2R)`
  have hp3 :
      (∫ t in R..(2 * R), tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
      -w R ^ 5 * w' R + R⁻¹ * ∫ t in R..(2 * R), w t ^ 5 * w' t := by
    have hcongr3 :
        (∫ t in R..(2 * R), tentCutoff R t * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) =
        ∫ t in R..(2 * R), (2 - t / R) * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : R ≤ 2 * R)] at ht
      rw [tentCutoff_eq_of_mem_Icc_pos hR ht.1 ht.2]
    rw [hcongr3]
    have hd3 : ∀ t ∈ uIcc R (2 * R),
        HasDerivAt (fun s ↦ (2 - s / R) * (w s ^ 5 * w' s))
          (-(R⁻¹ * (w t ^ 5 * w' t)) +
            (2 - t / R) * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 - s / R) (-R⁻¹) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const R⁻¹).const_sub 2
      have hwp : HasDerivAt (fun s ↦ w s ^ 5 * w' s)
          (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t) t := by
        have hw5 : HasDerivAt (fun s ↦ w s ^ 5) (5 * w t ^ 4 * w' t) t := by
          convert (hw t).pow 5 using 1
        convert hw5.mul (hw' t) using 1
        ring
      convert hlin.mul hwp using 1
      ring
    have hint_a : IntervalIntegrable (fun t ↦ -(R⁻¹ * (w t ^ 5 * w' t))) volume R (2 * R) :=
      (continuous_const.mul ((hw_cont.pow 5).mul hw'_cont)).neg.intervalIntegrable _ _
    have hint_b : IntervalIntegrable
        (fun t ↦ (2 - t / R) * (5 * w t ^ 4 * w' t ^ 2 + w t ^ 5 * w'' t)) volume R (2 * R) :=
      ((continuous_const.sub (continuous_id.div_const R)).mul hG_cont).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd3 (hint_a.add hint_b)
    rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hftc
    have hbot : (2 - R / R) * (w R ^ 5 * w' R) = w R ^ 5 * w' R := by
      have : R / R = 1 := div_self hR.ne'
      rw [this]; ring
    have htop : (2 - (2 * R) / R) * (w (2 * R) ^ 5 * w' (2 * R)) = 0 := by
      have : (2 * R) / R = 2 := by field_simp [hR.ne']
      rw [this]; ring
    rw [hbot, htop] at hftc
    linarith
  rw [hp1, hp2, hp3]
  ring

theorem abs_pow_five_le_sqrt_mul_pow_six_add {a R : ℝ} (ha : 0 ≤ a) (hR : 1 ≤ R) :
    a ^ 5 ≤ Real.sqrt R * a ^ 6 + (Real.sqrt R ^ 5)⁻¹ := by
  have hsR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
  by_cases hle : a ≤ (Real.sqrt R)⁻¹
  · have h5 : a ^ 5 ≤ ((Real.sqrt R)⁻¹) ^ 5 := pow_le_pow_left₀ ha hle 5
    rw [inv_pow] at h5
    linarith [mul_nonneg hsR_pos.le (pow_nonneg ha 6)]
  · push Not at hle
    have h1 : 1 ≤ Real.sqrt R * a := by
      have := mul_lt_mul_of_pos_left hle hsR_pos
      rw [mul_inv_cancel₀ hsR_pos.ne'] at this
      exact this.le
    have h6 : a ^ 5 ≤ Real.sqrt R * a ^ 6 := by
      calc
        a ^ 5 = 1 * a ^ 5 := (one_mul _).symm
        _ ≤ (Real.sqrt R * a) * a ^ 5 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ha 5)
        _ = Real.sqrt R * a ^ 6 := by ring
    linarith [inv_nonneg.mpr (pow_nonneg hsR_pos.le 5)]

theorem continuous_circleExtension_family {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_bdd : ∀ θ, |u θ| ≤ M) :
    Continuous (circleExtensionReal u) ∧
    Continuous (circleExtensionPartial0 u) ∧
    Continuous (circleExtensionPartial1 u) ∧
    Continuous (circleExtensionSecond0 u) ∧
    Continuous (circleExtensionSecond1 u) := by
  have hdom_gen : ∀ (K : ℝ → ℝ) (T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      Measurable K → (∀ θ, |K θ| ≤ 1) →
      (∀ ξ, Measurable fun θ ↦ T θ ξ) →
      (∀ θ, Continuous (T θ)) → (∀ θ ξ, |T θ ξ| ≤ 1) →
      Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ θ in Ioo 0 Real.pi, u θ * K θ * T θ ξ) := by
    intro K T hKm hKb hTm hTc hTb
    refine continuous_of_dominated (bound := fun _ ↦ M)
      (fun ξ ↦ ((hu_m.mul hKm).mul (hTm ξ)).aestronglyMeasurable)
      (fun ξ ↦ ae_of_all _ fun θ ↦ ?_)
      (integrableOn_Ioo_pi_of_bound measurable_const fun _ ↦ (abs_of_nonneg hM).le)
      (ae_of_all _ fun θ ↦ (continuous_const.mul (hTc θ)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |u θ| * |K θ| * |T θ ξ| ≤ M * 1 * 1 :=
        mul_le_mul (mul_le_mul (hu_bdd θ) (hKb θ) (abs_nonneg _) hM)
          (hTb θ ξ) (abs_nonneg _) (mul_nonneg hM zero_le_one)
      _ = M := by ring
  have hcos_m : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      Measurable fun θ : ℝ ↦ Real.cos (⟪circlePoint θ, ξ⟫_ℝ) := fun _ ↦
    Real.continuous_cos.measurable.comp (continuous_circlePoint.inner continuous_const).measurable
  have hsin_m : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      Measurable fun θ : ℝ ↦ Real.sin (⟪circlePoint θ, ξ⟫_ℝ) := fun _ ↦
    Real.continuous_sin.measurable.comp (continuous_circlePoint.inner continuous_const).measurable
  have hcos_ip : ∀ θ : ℝ,
      Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (⟪circlePoint θ, ξ⟫_ℝ)) :=
    fun θ ↦ Real.continuous_cos.comp (continuous_const.inner continuous_id)
  have hsin_ip : ∀ θ : ℝ,
      Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (⟪circlePoint θ, ξ⟫_ℝ)) :=
    fun θ ↦ Real.continuous_sin.comp (continuous_const.inner continuous_id)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hdom_gen (fun _ ↦ 1) (fun θ ξ ↦ Real.cos (⟪circlePoint θ, ξ⟫_ℝ))
      measurable_const (fun _ ↦ by norm_num) hcos_m hcos_ip (fun _ _ ↦ Real.abs_cos_le_one _)
    have h1' : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ θ in Ioo 0 Real.pi, u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)) := by
      simpa only [mul_one] using h1
    exact continuous_const.mul h1'
  · have h1 := hdom_gen Real.cos (fun θ ξ ↦ Real.sin (⟪circlePoint θ, ξ⟫_ℝ))
      Real.measurable_cos Real.abs_cos_le_one hsin_m hsin_ip (fun _ _ ↦ Real.abs_sin_le_one _)
    exact continuous_const.mul h1
  · have h1 := hdom_gen Real.sin (fun θ ξ ↦ Real.sin (⟪circlePoint θ, ξ⟫_ℝ))
      Real.measurable_sin Real.abs_sin_le_one hsin_m hsin_ip (fun _ _ ↦ Real.abs_sin_le_one _)
    exact continuous_const.mul h1
  · have h1 := hdom_gen (fun θ ↦ Real.cos θ ^ 2) (fun θ ξ ↦ Real.cos (⟪circlePoint θ, ξ⟫_ℝ))
      (Real.measurable_cos.pow_const 2)
      (fun θ ↦ by rw [abs_pow]; nlinarith [Real.abs_cos_le_one θ, abs_nonneg (Real.cos θ)])
      hcos_m hcos_ip (fun _ _ ↦ Real.abs_cos_le_one _)
    exact continuous_const.mul h1
  · have h1 := hdom_gen (fun θ ↦ Real.sin θ ^ 2) (fun θ ξ ↦ Real.cos (⟪circlePoint θ, ξ⟫_ℝ))
      (Real.measurable_sin.pow_const 2)
      (fun θ ↦ by rw [abs_pow]; nlinarith [Real.abs_sin_le_one θ, abs_nonneg (Real.sin θ)])
      hcos_m hcos_ip (fun _ _ ↦ Real.abs_cos_le_one _)
    exact continuous_const.mul h1

theorem abs_circleExtensionPartial_le {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_bdd : ∀ θ, |u θ| ≤ M) (ξ : EuclideanSpace ℝ (Fin 2)) :
    |circleExtensionPartial0 u ξ| ≤ 2 * Real.pi * M ∧
    |circleExtensionPartial1 u ξ| ≤ 2 * Real.pi * M := by
  have hbnd : ∀ (K : ℝ → ℝ), (∀ θ, |K θ| ≤ 1) →
      |-2 * ∫ θ in Ioo 0 Real.pi, u θ * K θ * Real.sin (⟪circlePoint θ, ξ⟫_ℝ)| ≤
        2 * Real.pi * M := by
    intro K hKb
    rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
    have hle := norm_setIntegral_le_of_norm_le_const
      (f := fun θ ↦ u θ * K θ * Real.sin (⟪circlePoint θ, ξ⟫_ℝ))
      (s := Ioo (0 : ℝ) Real.pi) (C := M)
      (hs := by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top)
      (fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |u θ| * |K θ| * |Real.sin _| ≤ M * 1 * 1 :=
              mul_le_mul (mul_le_mul (hu_bdd θ) (hKb θ) (abs_nonneg _) hM)
                (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hM zero_le_one)
          _ = M := by ring)
    rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le] at hle
    nlinarith
  exact ⟨hbnd Real.cos Real.abs_cos_le_one, hbnd Real.sin Real.abs_sin_le_one⟩


end Papers.arxiv_2304_02345
