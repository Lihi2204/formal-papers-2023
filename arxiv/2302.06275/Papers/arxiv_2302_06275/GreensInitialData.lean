module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275,
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.GreensRegularity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Green's Function Mass Conservation and Dirac-Delta Initial Limit

Global `L¹(ℝ)` integrability, unit probability mass conservation at the interface, and
distributional Dirac-delta initial-data convergence as `t → 0⁺` for the explicit Green's functions
`G(t, x; a)`, `W(t, y; a)`, and `G_D(t, x; a)` in Section 5 of Jaywan Chung, Yong-Jung Kim, and
Min-Gi Lee, *Random walk with heterogeneous sojourn time* (`arXiv:2302.06275v1`,
`SojournTime_arxiv.tex`).

## Main declarations

- **Integrability and total probability mass**:
  `integrable_greensG`, `integral_greensG_zero_eq_one`.
- **Dirac-delta initial convergence as `t → 0⁺`**:
  `tendsto_integral_greensG_nhdsGT_zero` (`\eqref{GV}`),
  `tendsto_integral_tau_mul_greensW_nhdsGT_zero`,
  `tendsto_integral_greensW_nhdsGT_zero_of_ne` (`\eqref{5.2}` for `a ≠ 0`),
  `tendsto_integral_greensW_zero_nhdsGT_zero` (`\eqref{w0}` for `a = 0`),
  `tendsto_integral_greensGRescaled_nhdsGT_zero` (`\eqref{GVD}`).

## Source correspondence

- `SojournTime_arxiv.tex` (Section 5, lines 630–784).
- `\eqref{GV}` (`G(0, x; a) = δ_a(x)`): `tendsto_integral_greensG_nhdsGT_zero`.
- `\eqref{5.2}` (`W(0, y; a) = γ(a) δ_a(y)` for `a ≠ 0`):
  `tendsto_integral_greensW_nhdsGT_zero_of_ne`.
- `\eqref{w0}` (`W(0, y; 0) = (√2 / 2) δ_0(y)`):
  `tendsto_integral_greensW_zero_nhdsGT_zero`.
- `\eqref{GVD}` (`G_D(0, x; a) = δ_a(x)`):
  `tendsto_integral_greensGRescaled_nhdsGT_zero`.

## Formalization Notes

None.
-/

public noncomputable section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2302_06275

/-! ### Affine Change-of-Variables Helpers -/

section JacobianHelpers

private lemma integral_affine_univ {σ a : ℝ} (hσ : 0 < σ) (F : ℝ → ℝ) :
    (∫ x : ℝ, F x) = ∫ u : ℝ, σ * F (a + σ * u) := by
  let φ : ℝ → ℝ := fun u ↦ a + σ * u
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt φ σ univ u := fun u _ ↦ by
    have hd : HasDerivAt φ (0 + σ * 1) u :=
      (hasDerivAt_const u a).add ((hasDerivAt_id u).const_mul σ)
    exact hd.hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn φ univ := fun u₁ _ u₂ _ h ↦ by
    dsimp [φ] at h
    exact mul_left_cancel₀ hσ.ne' (by linarith)
  have himg : φ '' univ = univ := by
    ext x
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨(x - a) / σ, by dsimp [φ]; field_simp [hσ.ne']; ring⟩
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ hderiv hinj F
  rw [himg] at hjac
  simp only [setIntegral_univ, abs_of_pos hσ, smul_eq_mul] at hjac
  exact hjac

private lemma integral_affine_Ioi {σ a b : ℝ} (hσ : 0 < σ) (F : ℝ → ℝ) :
    (∫ x in Ioi b, F x) = ∫ u in Ioi ((b - a) / σ), σ * F (a + σ * u) := by
  let u₀ : ℝ := (b - a) / σ
  let φ : ℝ → ℝ := fun u ↦ a + σ * u
  have hderiv : ∀ u ∈ Ioi u₀, HasDerivWithinAt φ σ (Ioi u₀) u := fun u _ ↦ by
    have hd : HasDerivAt φ (0 + σ * 1) u :=
      (hasDerivAt_const u a).add ((hasDerivAt_id u).const_mul σ)
    exact hd.hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn φ (Ioi u₀) := fun u₁ _ u₂ _ h ↦ by
    dsimp [φ] at h
    exact mul_left_cancel₀ hσ.ne' (by linarith)
  have himg : φ '' Ioi u₀ = Ioi b := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : b - a < u * σ := (div_lt_iff₀ hσ).mp hu
      dsimp [φ]; linarith
    · intro hx
      refine ⟨(x - a) / σ, ?_, by dsimp [φ]; field_simp [hσ.ne']; ring⟩
      dsimp [u₀]
      exact div_lt_div_of_pos_right (by linarith) hσ
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj F
  rw [himg] at hjac
  simpa only [abs_of_pos hσ, smul_eq_mul] using hjac

private lemma integral_affine_Iio {σ a b : ℝ} (hσ : 0 < σ) (F : ℝ → ℝ) :
    (∫ x in Iio b, F x) = ∫ u in Iio ((b - a) / σ), σ * F (a + σ * u) := by
  let u₀ : ℝ := (b - a) / σ
  let φ : ℝ → ℝ := fun u ↦ a + σ * u
  have hderiv : ∀ u ∈ Iio u₀, HasDerivWithinAt φ σ (Iio u₀) u := fun u _ ↦ by
    have hd : HasDerivAt φ (0 + σ * 1) u :=
      (hasDerivAt_const u a).add ((hasDerivAt_id u).const_mul σ)
    exact hd.hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn φ (Iio u₀) := fun u₁ _ u₂ _ h ↦ by
    dsimp [φ] at h
    exact mul_left_cancel₀ hσ.ne' (by linarith)
  have himg : φ '' Iio u₀ = Iio b := by
    ext x
    simp only [mem_image, mem_Iio]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : u * σ < b - a := (lt_div_iff₀ hσ).mp hu
      dsimp [φ]; linarith
    · intro hx
      refine ⟨(x - a) / σ, ?_, by dsimp [φ]; field_simp [hσ.ne']; ring⟩
      dsimp [u₀]
      exact div_lt_div_of_pos_right (by linarith) hσ
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Iio hderiv hinj F
  rw [himg] at hjac
  simpa only [abs_of_pos hσ, smul_eq_mul] using hjac

private lemma integral_neg_Iio (F : ℝ → ℝ) :
    (∫ x in Iio (0 : ℝ), F x) = ∫ u in Ioi (0 : ℝ), F (-u) := by
  let φ : ℝ → ℝ := fun u ↦ -u
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-1) (Ioi 0) u := fun u _ ↦ by
    simpa using (hasDerivAt_neg u).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun u₁ _ u₂ _ h ↦ neg_inj.mp h
  have himg : φ '' Ioi (0 : ℝ) = Iio 0 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Iio, φ]
    exact ⟨fun ⟨u, hu, hx⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj F
  rw [himg] at hjac
  simpa only [abs_neg, abs_one, one_smul] using hjac

end JacobianHelpers

/-! ### Section 5.1–5.2: Mass Conservation and Dirac-Delta Initial Limit as `t → 0⁺` -/

section DiracDeltaInitialLimit

private lemma tau_mul_greensBoundaryTerm_le {t x a : ℝ} (ht : 0 < t) :
    tauSojourn x * greensBoundaryTerm t x a ≤
      Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 := by
  have hγa : 0 < gammaDiff a := gammaDiff_pos a
  have hγx : 0 < gammaDiff x := gammaDiff_pos x
  have hτ_pos : 0 < tauSojourn x := tauSojourn_pos x
  rw [greensBoundaryTerm_eq_gaussian ht, greensG_def, greensW_zero_source_eq ht]
  have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hpre_pos : 0 < (Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t) :=
    div_pos hsqrt2 (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht))
  have hexp_le :
      Real.exp (-((|a| / Real.sqrt (gammaDiff a) +
          |x| / Real.sqrt (gammaDiff x)) ^ 2) / (4 * t)) ≤
        Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) *
          Real.exp (-x ^ 2 / (4 * gammaDiff x * t)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcross : 0 ≤ 2 * (|a| / Real.sqrt (gammaDiff a)) * (|x| / Real.sqrt (gammaDiff x)) := by
      positivity
    have hsq_ge :
        (|a| / Real.sqrt (gammaDiff a)) ^ 2 + (|x| / Real.sqrt (gammaDiff x)) ^ 2 ≤
          (|a| / Real.sqrt (gammaDiff a) + |x| / Real.sqrt (gammaDiff x)) ^ 2 := by
      nlinarith
    have ha2 : (|a| / Real.sqrt (gammaDiff a)) ^ 2 / (4 * t) =
        a ^ 2 / (4 * gammaDiff a * t) := by
      rw [div_pow, sq_abs, Real.sq_sqrt hγa.le]; field_simp [hγa.ne', ht.ne']
    have hx2 : (|x| / Real.sqrt (gammaDiff x)) ^ 2 / (4 * t) =
        x ^ 2 / (4 * gammaDiff x * t) := by
      rw [div_pow, sq_abs, Real.sq_sqrt hγx.le]; field_simp [hγx.ne', ht.ne']
    have hdiv : ((|a| / Real.sqrt (gammaDiff a)) ^ 2 +
          (|x| / Real.sqrt (gammaDiff x)) ^ 2) / (4 * t) ≤
        (|a| / Real.sqrt (gammaDiff a) + |x| / Real.sqrt (gammaDiff x)) ^ 2 / (4 * t) :=
      div_le_div_of_nonneg_right hsq_ge (by positivity)
    rw [add_div, ha2, hx2] at hdiv
    simp only [neg_div]
    linarith
  calc
    tauSojourn x * (((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-((|a| / Real.sqrt (gammaDiff a) +
          |x| / Real.sqrt (gammaDiff x)) ^ 2) / (4 * t)))
        ≤ tauSojourn x * (((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
            (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) *
              Real.exp (-x ^ 2 / (4 * gammaDiff x * t)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hpre_pos.le) hτ_pos.le
    _ = Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) *
          (tauSojourn x * (((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
            Real.exp (-x ^ 2 / (4 * gammaDiff x * t)))) := by ring

private lemma greensG_zero_scaling {t z : ℝ} (ht : 0 < t) :
    Real.sqrt t * greensG t (Real.sqrt t * z) 0 = greensG 1 z 0 := by
  have hsq_t : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hτ : tauSojourn (Real.sqrt t * z) = tauSojourn z := by
    by_cases hz : z < 0
    · rw [tauSojourn_of_neg (mul_neg_of_pos_of_neg hsq_pos hz), tauSojourn_of_neg hz]
    · have hznn : 0 ≤ z := not_lt.mp hz
      rw [tauSojourn_of_nonneg (mul_nonneg hsq_pos.le hznn), tauSojourn_of_nonneg hznn]
  have hγ : gammaDiff (Real.sqrt t * z) = gammaDiff z := by
    rw [gammaDiff_def, gammaDiff_def, hτ]
  rw [greensG_def, greensG_def, greensW_zero_source_eq ht, greensW_zero_source_eq one_pos,
    hτ, hγ, Real.sqrt_mul Real.pi_pos.le t, mul_one]
  have hexp_eq : -(Real.sqrt t * z) ^ 2 / (4 * gammaDiff z * t) =
      -z ^ 2 / (4 * gammaDiff z * 1) := by
    rw [mul_pow, hsq_t]
    field_simp [(gammaDiff_pos z).ne', ht.ne']
  rw [hexp_eq]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hsq_pos.ne']

private lemma integrable_greensG_one_zero :
    Integrable (fun z : ℝ ↦ greensG 1 z 0) volume ∧
      (∫ z : ℝ, greensG 1 z 0) = 1 ∧
      (∫ z : ℝ, greensW 1 z 0) = Real.sqrt 2 / 2 := by
  have hmeasW : Measurable (fun z : ℝ ↦ greensW 1 z 0) :=
    (continuous_greensW (t := 1) (a := 0) one_pos).measurable
  have hmeasG : Measurable (fun z : ℝ ↦ greensG 1 z 0) := by
    simp_rw [greensG_def]
    exact measurable_tauSojourn.mul hmeasW
  have hintW : Integrable (fun z : ℝ ↦ greensW 1 z 0) volume := by
    let C : ℝ := (Real.sqrt 2 - 1) / Real.sqrt Real.pi
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C).mono'
      hmeasW.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (greensW_pos one_pos).le, greensW_zero_source_eq one_pos, mul_one]
    dsimp [C]
    have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hγ_le : gammaDiff z ≤ 1 := gammaDiff_le_one z
    have hγ_pos : 0 < gammaDiff z := gammaDiff_pos z
    have hdiv : z ^ 2 / 4 ≤ z ^ 2 / (4 * gammaDiff z * 1) :=
      div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith)
    rw [neg_div]
    linarith [show -(1 / 4 : ℝ) * z ^ 2 = -(z ^ 2 / 4) by ring]
  have hintG : Integrable (fun z : ℝ ↦ greensG 1 z 0) volume := by
    simp_rw [greensG_def]
    refine hintW.bdd_mul (c := 2) aestronglyMeasurable_tauSojourn (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (tauSojourn_pos z).le]
    exact tauSojourn_le_two z
  -- Compute integrals on `Iio 0` and `Ioi 0`
  have h_neg_W : (∫ z in Iio (0 : ℝ), greensW 1 z 0) = Real.sqrt 2 - 1 := by
    rw [integral_neg_Iio]
    have hcongr : EqOn (fun u : ℝ ↦ greensW 1 (-u) 0)
        (fun u : ℝ ↦ ((Real.sqrt 2 - 1) / Real.sqrt Real.pi) * Real.exp (-(1 / 4 : ℝ) * u ^ 2))
        (Ioi 0) := fun u hu ↦ by
      dsimp only
      have hu_neg : -u < 0 := neg_lt_zero.mpr (mem_Ioi.mp hu)
      rw [greensW_zero_source_eq one_pos, gammaDiff_of_neg hu_neg, mul_one]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
      integral_gaussian_Ioi (1 / 4 : ℝ)]
    have hsq : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
      rw [show Real.pi / (1 / 4 : ℝ) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have h_pos_W : (∫ z in Ioi (0 : ℝ), greensW 1 z 0) = 1 - Real.sqrt 2 / 2 := by
    have hcongr : EqOn (fun z : ℝ ↦ greensW 1 z 0)
        (fun z : ℝ ↦ ((Real.sqrt 2 - 1) / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * z ^ 2))
        (Ioi 0) := fun z hz ↦ by
      dsimp only
      rw [greensW_zero_source_eq one_pos, gammaDiff_of_pos (mem_Ioi.mp hz), mul_one]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
      integral_gaussian_Ioi (1 / 2 : ℝ)]
    have hsq : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt 2 * Real.sqrt Real.pi := by
      rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_mul (by norm_num)]
    rw [hsq]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring_nf
    simp only [hsq2]
    ring
  have h_all_W : (∫ z : ℝ, greensW 1 z 0) = Real.sqrt 2 / 2 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hintW.integrableOn hintW.integrableOn,
      integral_Iic_eq_integral_Iio, h_neg_W, h_pos_W]
    ring
  have h_all_G : (∫ z : ℝ, greensG 1 z 0) = 1 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hintG.integrableOn hintG.integrableOn,
      integral_Iic_eq_integral_Iio]
    have hcongr_neg : EqOn (fun z : ℝ ↦ greensG 1 z 0) (fun z ↦ greensW 1 z 0) (Iio 0) :=
      fun z hz ↦ greensG_of_neg (mem_Iio.mp hz)
    have hcongr_pos : EqOn (fun z : ℝ ↦ greensG 1 z 0) (fun z ↦ 2 * greensW 1 z 0) (Ioi 0) :=
      fun z hz ↦ greensG_of_nonneg (mem_Ioi.mp hz).le
    rw [setIntegral_congr_fun measurableSet_Iio hcongr_neg,
      setIntegral_congr_fun measurableSet_Ioi hcongr_pos,
      MeasureTheory.integral_const_mul, h_neg_W, h_pos_W]
    ring
  exact ⟨hintG, h_all_G, h_all_W⟩

/-- Global spatial integrability of `G(t, ·; a)` on `ℝ` for every `t > 0` and `a : ℝ`. -/
theorem integrable_greensG {t a : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ greensG t x a) volume := by
  have hmeasG : Measurable (fun x ↦ greensG t x a) := by
    simp_rw [greensG_def]
    exact measurable_tauSojourn.mul (continuous_greensW (a := a) ht).measurable
  have hint_G0 : Integrable (fun x ↦ greensG t x 0) volume := by
    have hmeas0 : Measurable (fun x ↦ greensG t x 0) := by
      simp_rw [greensG_def]
      exact measurable_tauSojourn.mul (continuous_greensW (a := 0) ht).measurable
    let C : ℝ := 2 * ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t))
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).const_mul C).mono'
      hmeas0.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hγx : 0 < gammaDiff x := gammaDiff_pos x
    rw [Real.norm_of_nonneg (greensG_pos ht).le, greensG_def, greensW_zero_source_eq ht]
    dsimp [C]
    have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    have hexp_le : Real.exp (-x ^ 2 / (4 * gammaDiff x * t)) ≤
        Real.exp (-(1 / (4 * t)) * x ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hγ_le : gammaDiff x ≤ 1 := gammaDiff_le_one x
      have hdiv : x ^ 2 / (4 * t) ≤ x ^ 2 / (4 * gammaDiff x * t) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by nlinarith)
      rw [neg_div]
      linarith [show -(1 / (4 * t)) * x ^ 2 = -(x ^ 2 / (4 * t)) by ring]
    calc
      tauSojourn x * (((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
          Real.exp (-x ^ 2 / (4 * gammaDiff x * t)))
          ≤ 2 * (((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
              Real.exp (-(1 / (4 * t)) * x ^ 2)) :=
            mul_le_mul (tauSojourn_le_two x)
              (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (by positivity) (by positivity)
      _ = 2 * ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
            Real.exp (-(1 / (4 * t)) * x ^ 2) := by ring
  let dom : ℝ → ℝ := fun x ↦
    greensG t x 0 +
      (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(1 / (4 * t)) * (x - a) ^ 2)
  have hdom_int : Integrable dom volume := by
    refine hint_G0.add ?_
    have hgauss := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).comp_sub_right a
    exact hgauss.const_mul (1 / Real.sqrt (2 * Real.pi * t))
  refine hdom_int.mono' hmeasG.aestronglyMeasurable ?_
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hne0] with x hx0
  have hγx : 0 < gammaDiff x := gammaDiff_pos x
  rw [Real.norm_of_nonneg (greensG_pos ht).le, greensG_def, greensW_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx0, mul_add]
  dsimp [dom]
  refine add_le_add ?_ ?_
  · have hb := tau_mul_greensBoundaryTerm_le (a := a) (x := x) ht
    have hexp1 : Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a])
          (by positivity [gammaDiff_pos a]))
    calc
      tauSojourn x * greensBoundaryTerm t x a
          ≤ Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 := hb
      _ ≤ 1 * greensG t x 0 := mul_le_mul_of_nonneg_right hexp1 (greensG_pos ht).le
      _ = greensG t x 0 := one_mul _
  · rw [greensReflectedTerm_def]
    split_ifs with hcond
    · have hτγ : tauSojourn x * gammaDiff x = 1 := tauSojourn_mul_gammaDiff x
      have hpre_le :
          tauSojourn x * (gammaDiff x / Real.sqrt (4 * Real.pi * gammaDiff x * t)) ≤
            1 / Real.sqrt (2 * Real.pi * t) := by
        calc
          tauSojourn x * (gammaDiff x / Real.sqrt (4 * Real.pi * gammaDiff x * t))
              = (tauSojourn x * gammaDiff x) / Real.sqrt (4 * Real.pi * gammaDiff x * t) :=
                (mul_div_assoc _ _ _).symm
          _ = 1 / Real.sqrt (4 * Real.pi * gammaDiff x * t) := by rw [hτγ]
          _ ≤ 1 / Real.sqrt (2 * Real.pi * t) := by
                refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt ?_)
                have hπt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
                have hγ2 : (1 / 2 : ℝ) ≤ gammaDiff x := half_le_gammaDiff x
                nlinarith
      have hdiff_le :
          Real.exp (-((x - a) ^ 2) / (4 * gammaDiff x * t)) -
              Real.exp (-((x + a) ^ 2) / (4 * gammaDiff x * t)) ≤
            Real.exp (-(1 / (4 * t)) * (x - a) ^ 2) := by
        have h1 : Real.exp (-((x - a) ^ 2) / (4 * gammaDiff x * t)) ≤
            Real.exp (-(1 / (4 * t)) * (x - a) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv : (x - a) ^ 2 / (4 * t) ≤ (x - a) ^ 2 / (4 * gammaDiff x * t) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (by nlinarith [gammaDiff_le_one x])
          rw [neg_div]
          linarith [show -(1 / (4 * t)) * (x - a) ^ 2 = -((x - a) ^ 2 / (4 * t)) by ring]
        linarith [Real.exp_pos (-((x + a) ^ 2) / (4 * gammaDiff x * t))]
      have hdiff_nn :
          0 ≤ Real.exp (-((x - a) ^ 2) / (4 * gammaDiff x * t)) -
              Real.exp (-((x + a) ^ 2) / (4 * gammaDiff x * t)) := by
        have hxa : 0 < x * a := by
          rcases hcond with ⟨ha, hx⟩ | ⟨ha, hx⟩
          · exact mul_pos hx ha
          · exact mul_pos_of_neg_of_neg hx ha
        refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      rw [← mul_assoc]
      exact mul_le_mul hpre_le hdiff_le hdiff_nn (by positivity)
    · rw [mul_zero]; positivity

/-- Total probability mass `∫ x, G(t, x; 0) dx = 1` for all `t > 0`. -/
theorem integral_greensG_zero_eq_one {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, greensG t x 0) = 1 := by
  rw [integral_affine_univ (a := 0) (Real.sqrt_pos.mpr ht)]
  simp_rw [zero_add, greensG_zero_scaling ht]
  exact integrable_greensG_one_zero.2.1

private lemma tendsto_exp_neg_div_nhdsGT_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℝ ↦ Real.exp (-C / t)) (𝓝[>] 0) (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun t : ℝ ↦ C * t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop hC hinv
  have hneg : Tendsto (fun t : ℝ ↦ -(C * t⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  refine hneg.congr fun t ↦ ?_
  ring

/-- **Dirac-delta initial convergence of `G(t, x; a)` (`\eqref{GV}`, line 634)**: for every
source location `a : ℝ` and every compactly supported continuous test function `ψ ∈ C_c(ℝ)`,
`∫ x, G(t, x; a) ψ(x) dx → ψ(a)` as `t → 0⁺`. -/
theorem tendsto_integral_greensG_nhdsGT_zero (a : ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ x, greensG t x a * ψ x) (𝓝[>] 0) (𝓝 (ψ a)) := by
  obtain ⟨M₀, hM₀⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  let Mψ : ℝ := max M₀ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hψ_bdd : ∀ x : ℝ, |ψ x| ≤ Mψ := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact hMψ_nn
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · -- Case `a < 0`: boundary + image terms vanish exponentially; direct Gaussian on `Iio 0` → `ψ a`
    let F_b : ℝ → ℝ := fun t ↦
      ∫ x, tauSojourn x * greensBoundaryTerm t x a * ψ x
    let F_img : ℝ → ℝ := fun t ↦
      ∫ x in Iio (0 : ℝ),
        (1 / (2 * Real.sqrt (Real.pi * t))) * Real.exp (-((x + a) ^ 2) / (4 * t)) * ψ x
    let F_dir : ℝ → ℝ := fun t ↦
      ∫ x in Iio (0 : ℝ),
        (1 / (2 * Real.sqrt (Real.pi * t))) * Real.exp (-((x - a) ^ 2) / (4 * t)) * ψ x
    have hsplit : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∫ x, greensG t x a * ψ x) = F_b t + (F_dir t - F_img t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hmeas_b : Measurable (fun x ↦ tauSojourn x * greensBoundaryTerm t x a * ψ x) := by
        simp_rw [greensBoundaryTerm_eq_gaussian ht_pos]
        exact (measurable_tauSojourn.mul (measurable_const.mul
          (Real.continuous_exp.measurable.comp
            ((((measurable_const.add (continuous_abs.measurable.div
              (Real.continuous_sqrt.measurable.comp measurable_gammaDiff))).pow_const 2).neg).div
              measurable_const)))).mul hψ_cont.measurable
      have hint_b : Integrable (fun x ↦ tauSojourn x * greensBoundaryTerm t x a * ψ x) volume := by
        refine ((integrable_greensG (t := t) (a := 0) ht_pos).const_mul Mψ).mono'
          hmeas_b.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        have hb_nn : 0 ≤ tauSojourn x * greensBoundaryTerm t x a := by
          rw [greensBoundaryTerm_eq_gaussian ht_pos]
          have : 0 < Real.sqrt 2 - 1 := by
            have : (1 : ℝ) < Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
            linarith
          positivity [tauSojourn_pos x]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb_nn]
        calc
          tauSojourn x * greensBoundaryTerm t x a * |ψ x|
              ≤ (1 * greensG t x 0) * Mψ := by
                refine mul_le_mul ?_ (hψ_bdd x) (abs_nonneg _)
                  (by positivity [greensG_pos (x := x) (a := 0) ht_pos])
                refine (tau_mul_greensBoundaryTerm_le ht_pos).trans ?_
                have : Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                    (by nlinarith [sq_nonneg a]) (by positivity [gammaDiff_pos a]))
                exact mul_le_mul_of_nonneg_right this
                  (greensG_pos (x := x) (a := 0) ht_pos).le
          _ = Mψ * greensG t x 0 := by ring
      have hint_dir : IntegrableOn
          (fun x ↦ (1 / (2 * Real.sqrt (Real.pi * t))) *
            Real.exp (-((x - a) ^ 2) / (4 * t)) * ψ x) (Iio 0) volume := by
        have hg := (((integrable_exp_neg_mul_sq
          (by positivity : 0 < 1 / (4 * t))).comp_sub_right a).const_mul
          (1 / (2 * Real.sqrt (Real.pi * t)))).bdd_mul hψ_cont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd x)
        refine (hg.congr (Eventually.of_forall fun x ↦ ?_)).integrableOn
        dsimp; ring_nf
      have hint_img : IntegrableOn
          (fun x ↦ (1 / (2 * Real.sqrt (Real.pi * t))) *
            Real.exp (-((x + a) ^ 2) / (4 * t)) * ψ x) (Iio 0) volume := by
        have hg := (((integrable_exp_neg_mul_sq
          (by positivity : 0 < 1 / (4 * t))).comp_add_right a).const_mul
          (1 / (2 * Real.sqrt (Real.pi * t)))).bdd_mul hψ_cont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd x)
        refine (hg.congr (Eventually.of_forall fun x ↦ ?_)).integrableOn
        dsimp; ring_nf
      have hind_eq : (fun x ↦ tauSojourn x * greensReflectedTerm t x a * ψ x) =
          (Iio (0 : ℝ)).indicator (fun x ↦
            (1 / (2 * Real.sqrt (Real.pi * t))) *
              Real.exp (-((x - a) ^ 2) / (4 * t)) * ψ x -
            (1 / (2 * Real.sqrt (Real.pi * t))) *
              Real.exp (-((x + a) ^ 2) / (4 * t)) * ψ x) := by
        ext x
        by_cases hx : x < 0
        · rw [Set.indicator_of_mem hx, greensReflectedTerm_def,
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨ha_neg, hx⟩) h,
            tauSojourn_of_neg hx, gammaDiff_of_neg hx]
          have hsq : Real.sqrt (4 * Real.pi * (1 : ℝ) * t) = 2 * Real.sqrt (Real.pi * t) := by
            rw [show 4 * Real.pi * (1 : ℝ) * t = 2 ^ 2 * (Real.pi * t) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          rw [hsq, show 4 * (1 : ℝ) * t = 4 * t by ring]
          ring
        · rw [Set.indicator_of_notMem hx, greensReflectedTerm_def,
            ite_eq_right_iff.mpr fun h ↦ by
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · linarith
              · exact (hx h2).elim]
          ring
      have hint_refl : Integrable (fun x ↦ tauSojourn x * greensReflectedTerm t x a * ψ x) := by
        rw [hind_eq]
        exact (hint_dir.sub hint_img).integrable_indicator measurableSet_Iio
      have hae_sum :
          (fun x ↦ greensG t x a * ψ x) =ᵐ[volume]
            fun x ↦ tauSojourn x * greensBoundaryTerm t x a * ψ x +
              tauSojourn x * greensReflectedTerm t x a * ψ x := by
        have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
        filter_upwards [hne0] with x hx0
        rw [greensG_def, greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
        ring
      rw [integral_congr_ae hae_sum, integral_add hint_b hint_refl, hind_eq,
        integral_indicator measurableSet_Iio, integral_sub hint_dir hint_img]
    have hFb_lim : Tendsto F_b (𝓝[>] 0) (𝓝 0) := by
      have hdecay : Tendsto
          (fun t : ℝ ↦ Mψ * Real.exp (-(a ^ 2 / (4 * gammaDiff a)) / t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_exp_neg_div_nhdsGT_zero
          (by positivity [sq_pos_of_ne_zero ha_neg.ne, gammaDiff_pos a])).const_mul Mψ
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      have hdom : Integrable (fun x ↦
          Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0) volume :=
        (integrable_greensG ht_pos).const_mul _
      have hpt : ∀ x : ℝ,
          |tauSojourn x * greensBoundaryTerm t x a * ψ x| ≤
            Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 := by
        intro x
        have hb_nn : 0 ≤ tauSojourn x * greensBoundaryTerm t x a := by
          rw [greensBoundaryTerm_eq_gaussian ht_pos]
          have : 0 < Real.sqrt 2 - 1 := by
            have : (1 : ℝ) < Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
            linarith
          positivity [tauSojourn_pos x]
        rw [abs_mul, abs_of_nonneg hb_nn]
        calc
          tauSojourn x * greensBoundaryTerm t x a * |ψ x|
              ≤ (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0) * Mψ :=
                mul_le_mul (tau_mul_greensBoundaryTerm_le ht_pos) (hψ_bdd x) (abs_nonneg _)
                  (by positivity [greensG_pos (x := x) (a := 0) ht_pos])
          _ = Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 := by ring
      calc
        (∫ x, |tauSojourn x * greensBoundaryTerm t x a * ψ x|)
            ≤ ∫ x, Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hdom
                (Eventually.of_forall hpt)
        _ = Mψ * Real.exp (-(a ^ 2 / (4 * gammaDiff a)) / t) := by
              rw [MeasureTheory.integral_const_mul, integral_greensG_zero_eq_one ht_pos, mul_one]
              congr 2; ring
    have hFimg_lim : Tendsto F_img (𝓝[>] 0) (𝓝 0) := by
      have hdecay : Tendsto (fun t : ℝ ↦ (Mψ / 2) * Real.exp (-(a ^ 2 / 4) / t))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_exp_neg_div_nhdsGT_zero
          (by positivity [sq_pos_of_ne_zero ha_neg.ne])).const_mul (Mψ / 2)
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      have hgauss_int : IntegrableOn
          (fun x ↦ (Mψ * Real.exp (-a ^ 2 / (4 * t)) / (2 * Real.sqrt (Real.pi * t))) *
            Real.exp (-(1 / (4 * t)) * x ^ 2)) (Iio 0) volume :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).const_mul _).integrableOn
      have hpt : ∀ x ∈ Iio (0 : ℝ),
          |(1 / (2 * Real.sqrt (Real.pi * t))) * Real.exp (-((x + a) ^ 2) / (4 * t)) * ψ x| ≤
            (Mψ * Real.exp (-a ^ 2 / (4 * t)) / (2 * Real.sqrt (Real.pi * t))) *
              Real.exp (-(1 / (4 * t)) * x ^ 2) := by
        intro x hx
        have hx_neg : x < 0 := mem_Iio.mp hx
        rw [abs_mul, abs_of_pos (by positivity)]
        have hexp_le : Real.exp (-((x + a) ^ 2) / (4 * t)) ≤
            Real.exp (-a ^ 2 / (4 * t)) * Real.exp (-(1 / (4 * t)) * x ^ 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hxa : 0 < x * a := mul_pos_of_neg_of_neg hx_neg ha_neg
          have hsq : x ^ 2 + a ^ 2 ≤ (x + a) ^ 2 := by nlinarith
          have hdiv : (x ^ 2 + a ^ 2) / (4 * t) ≤ (x + a) ^ 2 / (4 * t) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          rw [add_div] at hdiv
          simp only [neg_div]
          linarith [show -(1 / (4 * t)) * x ^ 2 = -(x ^ 2 / (4 * t)) by ring]
        calc
          1 / (2 * Real.sqrt (Real.pi * t)) * Real.exp (-((x + a) ^ 2) / (4 * t)) * |ψ x|
              ≤ 1 / (2 * Real.sqrt (Real.pi * t)) *
                  (Real.exp (-a ^ 2 / (4 * t)) * Real.exp (-(1 / (4 * t)) * x ^ 2)) * Mψ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (hψ_bdd x)
                  (abs_nonneg _) (by positivity)
          _ = (Mψ * Real.exp (-a ^ 2 / (4 * t)) / (2 * Real.sqrt (Real.pi * t))) *
                Real.exp (-(1 / (4 * t)) * x ^ 2) := by ring
      have h_val :
          (∫ x in Iio (0 : ℝ),
            (Mψ * Real.exp (-a ^ 2 / (4 * t)) / (2 * Real.sqrt (Real.pi * t))) *
              Real.exp (-(1 / (4 * t)) * x ^ 2)) =
            (Mψ / 2) * Real.exp (-(a ^ 2 / 4) / t) := by
        rw [MeasureTheory.integral_const_mul, integral_neg_Iio]
        have hcongr : EqOn (fun u : ℝ ↦ Real.exp (-(1 / (4 * t)) * (-u) ^ 2))
            (fun u : ℝ ↦ Real.exp (-(1 / (4 * t)) * u ^ 2)) (Ioi 0) := fun u _ ↦ by
          dsimp only
          rw [neg_sq]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_gaussian_Ioi (1 / (4 * t))]
        have hsq : Real.sqrt (Real.pi / (1 / (4 * t))) = 2 * Real.sqrt (Real.pi * t) := by
          have hdiv_eq : Real.pi / (1 / (4 * t)) = 2 ^ 2 * (Real.pi * t) := by
            field_simp [ht_pos.ne']; ring
          rw [hdiv_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        rw [hsq, show -(a ^ 2 / 4) / t = -a ^ 2 / (4 * t) by ring]
        field_simp [(Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)).ne']
      refine (setIntegral_mono_on ?_ hgauss_int measurableSet_Iio hpt).trans_eq h_val
      have hg := (((integrable_exp_neg_mul_sq
        (by positivity : 0 < 1 / (4 * t))).comp_add_right a).const_mul
        (1 / (2 * Real.sqrt (Real.pi * t)))).bdd_mul hψ_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd x)
      exact ((hg.congr (Eventually.of_forall fun x ↦ by dsimp; ring_nf)).abs).integrableOn
    have hFdir_lim : Tendsto F_dir (𝓝[>] 0) (𝓝 (ψ a)) := by
      have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          F_dir t = ∫ u : ℝ, (Iio (-a / (2 * Real.sqrt t))).indicator
            (fun u ↦ (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
              ψ (a + 2 * Real.sqrt t * u)) u := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        dsimp [F_dir]
        rw [integral_affine_Iio (a := a) (σ := 2 * Real.sqrt t) (by positivity), zero_sub,
          ← integral_indicator measurableSet_Iio]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Iio (-a / (2 * Real.sqrt t))
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
          have hsq_t : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht_pos.le
          have hsq_πt : Real.sqrt (Real.pi * t) = Real.sqrt Real.pi * Real.sqrt t :=
            Real.sqrt_mul Real.pi_pos.le t
          have hexp_eq : -((a + 2 * Real.sqrt t * u - a) ^ 2) / (4 * t) = -1 * u ^ 2 := by
            have : (a + 2 * Real.sqrt t * u - a) ^ 2 = 4 * (Real.sqrt t) ^ 2 * u ^ 2 := by ring
            rw [this, hsq_t]; field_simp [ht_pos.ne']
          rw [hexp_eq, hsq_πt]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      have hdom_int : Integrable
          (fun u : ℝ ↦ (Mψ / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2)) volume :=
        (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
      have hdct : Tendsto
          (fun t : ℝ ↦ ∫ u : ℝ, (Iio (-a / (2 * Real.sqrt t))).indicator
            (fun u ↦ (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
              ψ (a + 2 * Real.sqrt t * u)) u)
          (𝓝[>] 0)
          (𝓝 (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun u : ℝ ↦ (Mψ / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2)) ?_ ?_ hdom_int ?_
        · exact Eventually.of_forall fun t ↦
            (((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_pow 2)))).mul
              (hψ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))
              |>.measurable.indicator measurableSet_Iio).aestronglyMeasurable
        · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun u ↦ ?_
          rw [Real.norm_eq_abs]
          by_cases hu : u ∈ Iio (-a / (2 * Real.sqrt t))
          · rw [Set.indicator_of_mem hu, abs_mul, abs_of_pos (by positivity)]
            calc
              1 / Real.sqrt Real.pi * Real.exp (-1 * u ^ 2) * |ψ (a + 2 * Real.sqrt t * u)|
                  ≤ 1 / Real.sqrt Real.pi * Real.exp (-1 * u ^ 2) * Mψ :=
                    mul_le_mul_of_nonneg_left (hψ_bdd _) (by positivity)
              _ = (Mψ / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) := by ring
          · rw [Set.indicator_of_notMem hu, abs_zero]
            positivity
        · refine Eventually.of_forall fun u ↦ ?_
          have hcont_u : Continuous (fun t : ℝ ↦
              (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
                ψ (a + 2 * Real.sqrt t * u)) := by fun_prop
          have hlim_u : Tendsto (fun t : ℝ ↦
              (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
                ψ (a + 2 * Real.sqrt t * u)) (𝓝[>] 0)
              (𝓝 ((1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a)) := by
            simpa using (hcont_u.tendsto 0).mono_left nhdsWithin_le_nhds
          refine hlim_u.congr' ?_
          let δ : ℝ := (-a / (2 * (|u| + 1))) ^ 2
          have hδ_pos : 0 < δ := by
            dsimp [δ]
            exact sq_pos_of_pos (div_pos (neg_pos.mpr ha_neg) (by positivity))
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos))] with t ⟨ht0, htδ⟩
          have ht_pos : 0 < t := mem_Ioi.mp ht0
          have hsqrt_lt : Real.sqrt t < -a / (2 * (|u| + 1)) := by
            rw [← Real.sqrt_sq (show 0 ≤ -a / (2 * (|u| + 1)) by
              exact div_nonneg (neg_pos.mpr ha_neg).le (by positivity))]
            exact Real.sqrt_lt_sqrt ht_pos.le (mem_Iio.mp htδ)
          have hu_lt : u < -a / (2 * Real.sqrt t) := by
            have h1 : |u| + 1 < -a / (2 * Real.sqrt t) := by
              rw [lt_div_iff₀ (by positivity)]
              have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * (|u| + 1))).mp hsqrt_lt
              linarith
            linarith [le_abs_self u]
          rw [Set.indicator_of_mem (mem_Iio.mpr hu_lt)]
      have h_gauss : (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a) = ψ a := by
        have hfn : (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a) =
            fun u ↦ ((1 / Real.sqrt Real.pi) * ψ a) * Real.exp (-1 * u ^ 2) :=
          funext fun _ ↦ by ring
        rw [hfn, MeasureTheory.integral_const_mul, integral_gaussian 1, div_one]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [h_gauss] at hdct
      exact hdct.congr' (hrew.mono fun _ h ↦ h.symm)
    have hcomb := hFb_lim.add (hFdir_lim.sub hFimg_lim)
    rw [zero_add, sub_zero] at hcomb
    exact hcomb.congr' (hsplit.mono fun _ h ↦ h.symm)
  · -- Case `a = 0`: self-similar scaling `x = √t z` and `∫ G(1, z; 0) dz = 1`
    have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∫ x, greensG t x 0 * ψ x) = ∫ z : ℝ, greensG 1 z 0 * ψ (Real.sqrt t * z) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [integral_affine_univ (a := 0) (Real.sqrt_pos.mpr ht_pos)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [zero_add, ← mul_assoc, greensG_zero_scaling ht_pos]
    obtain ⟨hint_G1, h_int_G1_eq, _⟩ := integrable_greensG_one_zero
    have hdct : Tendsto (fun t : ℝ ↦ ∫ z : ℝ, greensG 1 z 0 * ψ (Real.sqrt t * z))
        (𝓝[>] 0) (𝓝 (∫ z : ℝ, greensG 1 z 0 * ψ 0)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ greensG 1 z 0 * Mψ) ?_ ?_ (hint_G1.mul_const Mψ) ?_
      · exact Eventually.of_forall fun t ↦
          hint_G1.aestronglyMeasurable.mul
            (hψ_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (greensG_pos one_pos)]
        exact mul_le_mul_of_nonneg_left (hψ_bdd _) (greensG_pos one_pos).le
      · refine Eventually.of_forall fun z ↦ ?_
        have hc : Continuous (fun t : ℝ ↦ greensG 1 z 0 * ψ (Real.sqrt t * z)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hval : (∫ z : ℝ, greensG 1 z 0 * ψ 0) = ψ 0 := by
      rw [MeasureTheory.integral_mul_const, h_int_G1_eq, one_mul]
    rw [hval] at hdct
    exact hdct.congr' (hrew.mono fun _ h ↦ h.symm)
  · -- Case `0 < a`: boundary + image terms vanish exponentially; direct Gaussian on `Ioi 0` → `ψ a`
    let F_b : ℝ → ℝ := fun t ↦
      ∫ x, tauSojourn x * greensBoundaryTerm t x a * ψ x
    let F_img : ℝ → ℝ := fun t ↦
      ∫ x in Ioi (0 : ℝ),
        (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-((x + a) ^ 2) / (2 * t)) * ψ x
    let F_dir : ℝ → ℝ := fun t ↦
      ∫ x in Ioi (0 : ℝ),
        (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-((x - a) ^ 2) / (2 * t)) * ψ x
    have hsplit : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∫ x, greensG t x a * ψ x) = F_b t + (F_dir t - F_img t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hmeas_b : Measurable (fun x ↦ tauSojourn x * greensBoundaryTerm t x a * ψ x) := by
        simp_rw [greensBoundaryTerm_eq_gaussian ht_pos]
        exact (measurable_tauSojourn.mul (measurable_const.mul
          (Real.continuous_exp.measurable.comp
            ((((measurable_const.add (continuous_abs.measurable.div
              (Real.continuous_sqrt.measurable.comp measurable_gammaDiff))).pow_const 2).neg).div
              measurable_const)))).mul hψ_cont.measurable
      have hint_b : Integrable (fun x ↦ tauSojourn x * greensBoundaryTerm t x a * ψ x) volume := by
        refine ((integrable_greensG (t := t) (a := 0) ht_pos).const_mul Mψ).mono'
          hmeas_b.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        have hb_nn : 0 ≤ tauSojourn x * greensBoundaryTerm t x a := by
          rw [greensBoundaryTerm_eq_gaussian ht_pos]
          have : 0 < Real.sqrt 2 - 1 := by
            have : (1 : ℝ) < Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
            linarith
          positivity [tauSojourn_pos x]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb_nn]
        calc
          tauSojourn x * greensBoundaryTerm t x a * |ψ x|
              ≤ (1 * greensG t x 0) * Mψ := by
                refine mul_le_mul ?_ (hψ_bdd x) (abs_nonneg _)
                  (by positivity [greensG_pos (x := x) (a := 0) ht_pos])
                refine (tau_mul_greensBoundaryTerm_le ht_pos).trans ?_
                have : Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                    (by nlinarith [sq_nonneg a]) (by positivity [gammaDiff_pos a]))
                exact mul_le_mul_of_nonneg_right this
                  (greensG_pos (x := x) (a := 0) ht_pos).le
          _ = Mψ * greensG t x 0 := by ring
      have hint_dir : IntegrableOn
          (fun x ↦ (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.exp (-((x - a) ^ 2) / (2 * t)) * ψ x) (Ioi 0) volume := by
        have hg := (((integrable_exp_neg_mul_sq
          (by positivity : 0 < 1 / (2 * t))).comp_sub_right a).const_mul
          (1 / Real.sqrt (2 * Real.pi * t))).bdd_mul hψ_cont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd x)
        refine (hg.congr (Eventually.of_forall fun x ↦ ?_)).integrableOn
        dsimp; ring_nf
      have hint_img : IntegrableOn
          (fun x ↦ (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.exp (-((x + a) ^ 2) / (2 * t)) * ψ x) (Ioi 0) volume := by
        have hg := (((integrable_exp_neg_mul_sq
          (by positivity : 0 < 1 / (2 * t))).comp_add_right a).const_mul
          (1 / Real.sqrt (2 * Real.pi * t))).bdd_mul hψ_cont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd x)
        refine (hg.congr (Eventually.of_forall fun x ↦ ?_)).integrableOn
        dsimp; ring_nf
      have hind_eq : (fun x ↦ tauSojourn x * greensReflectedTerm t x a * ψ x) =
          (Ioi (0 : ℝ)).indicator (fun x ↦
            (1 / Real.sqrt (2 * Real.pi * t)) *
              Real.exp (-((x - a) ^ 2) / (2 * t)) * ψ x -
            (1 / Real.sqrt (2 * Real.pi * t)) *
              Real.exp (-((x + a) ^ 2) / (2 * t)) * ψ x) := by
        ext x
        by_cases hx : 0 < x
        · rw [Set.indicator_of_mem hx, greensReflectedTerm_def,
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨ha_pos, hx⟩) h,
            tauSojourn_of_pos hx, gammaDiff_of_pos hx,
            show 4 * Real.pi * (2⁻¹ : ℝ) * t = 2 * Real.pi * t by ring,
            show 4 * (2⁻¹ : ℝ) * t = 2 * t by ring]
          ring
        · rw [Set.indicator_of_notMem hx, greensReflectedTerm_def,
            ite_eq_right_iff.mpr fun h ↦ by
              rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
              · exact (hx h1).elim
              · linarith]
          ring
      have hint_refl : Integrable (fun x ↦ tauSojourn x * greensReflectedTerm t x a * ψ x) := by
        rw [hind_eq]
        exact (hint_dir.sub hint_img).integrable_indicator measurableSet_Ioi
      have hae_sum :
          (fun x ↦ greensG t x a * ψ x) =ᵐ[volume]
            fun x ↦ tauSojourn x * greensBoundaryTerm t x a * ψ x +
              tauSojourn x * greensReflectedTerm t x a * ψ x := by
        have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
        filter_upwards [hne0] with x hx0
        rw [greensG_def, greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
        ring
      rw [integral_congr_ae hae_sum, integral_add hint_b hint_refl, hind_eq,
        integral_indicator measurableSet_Ioi, integral_sub hint_dir hint_img]
    have hFb_lim : Tendsto F_b (𝓝[>] 0) (𝓝 0) := by
      have hdecay : Tendsto
          (fun t : ℝ ↦ Mψ * Real.exp (-(a ^ 2 / (4 * gammaDiff a)) / t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_exp_neg_div_nhdsGT_zero
          (by positivity [sq_pos_of_ne_zero ha_pos.ne', gammaDiff_pos a])).const_mul Mψ
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      have hdom : Integrable (fun x ↦
          Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0) volume :=
        (integrable_greensG ht_pos).const_mul _
      have hpt : ∀ x : ℝ,
          |tauSojourn x * greensBoundaryTerm t x a * ψ x| ≤
            Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 := by
        intro x
        have hb_nn : 0 ≤ tauSojourn x * greensBoundaryTerm t x a := by
          rw [greensBoundaryTerm_eq_gaussian ht_pos]
          have : 0 < Real.sqrt 2 - 1 := by
            have : (1 : ℝ) < Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
            linarith
          positivity [tauSojourn_pos x]
        rw [abs_mul, abs_of_nonneg hb_nn]
        calc
          tauSojourn x * greensBoundaryTerm t x a * |ψ x|
              ≤ (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0) * Mψ :=
                mul_le_mul (tau_mul_greensBoundaryTerm_le ht_pos) (hψ_bdd x) (abs_nonneg _)
                  (by positivity [greensG_pos (x := x) (a := 0) ht_pos])
          _ = Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 := by ring
      calc
        (∫ x, |tauSojourn x * greensBoundaryTerm t x a * ψ x|)
            ≤ ∫ x, Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t x 0 :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hdom
                (Eventually.of_forall hpt)
        _ = Mψ * Real.exp (-(a ^ 2 / (4 * gammaDiff a)) / t) := by
              rw [MeasureTheory.integral_const_mul, integral_greensG_zero_eq_one ht_pos, mul_one]
              congr 2; ring
    have hFimg_lim : Tendsto F_img (𝓝[>] 0) (𝓝 0) := by
      have hdecay : Tendsto (fun t : ℝ ↦ (Mψ / 2) * Real.exp (-(a ^ 2 / 2) / t))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_exp_neg_div_nhdsGT_zero
          (by positivity [sq_pos_of_ne_zero ha_pos.ne'])).const_mul (Mψ / 2)
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      have hgauss_int : IntegrableOn
          (fun x ↦ (Mψ * Real.exp (-a ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)) *
            Real.exp (-(1 / (2 * t)) * x ^ 2)) (Ioi 0) volume :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).const_mul _).integrableOn
      have hpt : ∀ x ∈ Ioi (0 : ℝ),
          |(1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-((x + a) ^ 2) / (2 * t)) * ψ x| ≤
            (Mψ * Real.exp (-a ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)) *
              Real.exp (-(1 / (2 * t)) * x ^ 2) := by
        intro x hx
        have hx_pos : 0 < x := mem_Ioi.mp hx
        rw [abs_mul, abs_of_pos (by positivity)]
        have hexp_le : Real.exp (-((x + a) ^ 2) / (2 * t)) ≤
            Real.exp (-a ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * x ^ 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq : x ^ 2 + a ^ 2 ≤ (x + a) ^ 2 := by nlinarith
          have hdiv : (x ^ 2 + a ^ 2) / (2 * t) ≤ (x + a) ^ 2 / (2 * t) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          rw [add_div] at hdiv
          simp only [neg_div]
          linarith [show -(1 / (2 * t)) * x ^ 2 = -(x ^ 2 / (2 * t)) by ring]
        calc
          1 / Real.sqrt (2 * Real.pi * t) * Real.exp (-((x + a) ^ 2) / (2 * t)) * |ψ x|
              ≤ 1 / Real.sqrt (2 * Real.pi * t) *
                  (Real.exp (-a ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * x ^ 2)) * Mψ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (hψ_bdd x)
                  (abs_nonneg _) (by positivity)
          _ = (Mψ * Real.exp (-a ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)) *
                Real.exp (-(1 / (2 * t)) * x ^ 2) := by ring
      have h_val :
          (∫ x in Ioi (0 : ℝ),
            (Mψ * Real.exp (-a ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)) *
              Real.exp (-(1 / (2 * t)) * x ^ 2)) =
            (Mψ / 2) * Real.exp (-(a ^ 2 / 2) / t) := by
        rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi (1 / (2 * t))]
        have hsq : Real.sqrt (Real.pi / (1 / (2 * t))) = Real.sqrt (2 * Real.pi * t) := by
          have hdiv_eq : Real.pi / (1 / (2 * t)) = 2 * Real.pi * t := by
            field_simp [ht_pos.ne']
          rw [hdiv_eq]
        rw [hsq, show -(a ^ 2 / 2) / t = -a ^ 2 / (2 * t) by ring]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * t)).ne']
      refine (setIntegral_mono_on ?_ hgauss_int measurableSet_Ioi hpt).trans_eq h_val
      have hg := (((integrable_exp_neg_mul_sq
        (by positivity : 0 < 1 / (2 * t))).comp_add_right a).const_mul
        (1 / Real.sqrt (2 * Real.pi * t))).bdd_mul hψ_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd x)
      exact ((hg.congr (Eventually.of_forall fun x ↦ by dsimp; ring_nf)).abs).integrableOn
    have hFdir_lim : Tendsto F_dir (𝓝[>] 0) (𝓝 (ψ a)) := by
      have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          F_dir t = ∫ u : ℝ, (Ioi (-a / Real.sqrt (2 * t))).indicator
            (fun u ↦ (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
              ψ (a + Real.sqrt (2 * t) * u)) u := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        dsimp [F_dir]
        rw [integral_affine_Ioi (a := a) (σ := Real.sqrt (2 * t)) (by positivity), zero_sub,
          ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Ioi (-a / Real.sqrt (2 * t))
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
          have hsq_2t : (Real.sqrt (2 * t)) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
          have hsq_2πt : Real.sqrt (2 * Real.pi * t) = Real.sqrt Real.pi * Real.sqrt (2 * t) := by
            rw [show 2 * Real.pi * t = Real.pi * (2 * t) by ring, Real.sqrt_mul Real.pi_pos.le]
          have hexp_eq : -((a + Real.sqrt (2 * t) * u - a) ^ 2) / (2 * t) = -1 * u ^ 2 := by
            have : (a + Real.sqrt (2 * t) * u - a) ^ 2 = (Real.sqrt (2 * t)) ^ 2 * u ^ 2 := by ring
            rw [this, hsq_2t]; field_simp [ht_pos.ne']
          rw [hexp_eq, hsq_2πt]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 2 * t)).ne']
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      have hdom_int : Integrable
          (fun u : ℝ ↦ (Mψ / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2)) volume :=
        (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
      have hdct : Tendsto
          (fun t : ℝ ↦ ∫ u : ℝ, (Ioi (-a / Real.sqrt (2 * t))).indicator
            (fun u ↦ (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
              ψ (a + Real.sqrt (2 * t) * u)) u)
          (𝓝[>] 0)
          (𝓝 (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun u : ℝ ↦ (Mψ / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2)) ?_ ?_ hdom_int ?_
        · exact Eventually.of_forall fun t ↦
            (((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_pow 2)))).mul
              (hψ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))
              |>.measurable.indicator measurableSet_Ioi).aestronglyMeasurable
        · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun u ↦ ?_
          rw [Real.norm_eq_abs]
          by_cases hu : u ∈ Ioi (-a / Real.sqrt (2 * t))
          · rw [Set.indicator_of_mem hu, abs_mul, abs_of_pos (by positivity)]
            calc
              1 / Real.sqrt Real.pi * Real.exp (-1 * u ^ 2) * |ψ (a + Real.sqrt (2 * t) * u)|
                  ≤ 1 / Real.sqrt Real.pi * Real.exp (-1 * u ^ 2) * Mψ :=
                    mul_le_mul_of_nonneg_left (hψ_bdd _) (by positivity)
              _ = (Mψ / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) := by ring
          · rw [Set.indicator_of_notMem hu, abs_zero]
            positivity
        · refine Eventually.of_forall fun u ↦ ?_
          have hcont_u : Continuous (fun t : ℝ ↦
              (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
                ψ (a + Real.sqrt (2 * t) * u)) := by fun_prop
          have hlim_u : Tendsto (fun t : ℝ ↦
              (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) *
                ψ (a + Real.sqrt (2 * t) * u)) (𝓝[>] 0)
              (𝓝 ((1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a)) := by
            simpa using (hcont_u.tendsto 0).mono_left nhdsWithin_le_nhds
          refine hlim_u.congr' ?_
          let δ : ℝ := (a / (|u| + 1)) ^ 2 / 2
          have hδ_pos : 0 < δ := by dsimp [δ]; positivity
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos))] with t ⟨ht0, htδ⟩
          have ht_pos : 0 < t := mem_Ioi.mp ht0
          have h2t_lt : 2 * t < (a / (|u| + 1)) ^ 2 := by
            have := mem_Iio.mp htδ; dsimp [δ] at this; linarith
          have hsqrt_lt : Real.sqrt (2 * t) < a / (|u| + 1) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ a / (|u| + 1))]
            exact Real.sqrt_lt_sqrt (by positivity) h2t_lt
          have hu_gt : -a / Real.sqrt (2 * t) < u := by
            have h1 : |u| + 1 < a / Real.sqrt (2 * t) := by
              rw [lt_div_iff₀ (by positivity)]
              have h2 := (lt_div_iff₀ (by positivity : 0 < |u| + 1)).mp hsqrt_lt
              linarith
            have hneg_div : -a / Real.sqrt (2 * t) = -(a / Real.sqrt (2 * t)) := neg_div _ _
            linarith [neg_abs_le u]
          rw [Set.indicator_of_mem (mem_Ioi.mpr hu_gt)]
      have h_gauss : (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a) = ψ a := by
        have hfn : (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) * ψ a) =
            fun u ↦ ((1 / Real.sqrt Real.pi) * ψ a) * Real.exp (-1 * u ^ 2) :=
          funext fun _ ↦ by ring
        rw [hfn, MeasureTheory.integral_const_mul, integral_gaussian 1, div_one]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [h_gauss] at hdct
      exact hdct.congr' (hrew.mono fun _ h ↦ h.symm)
    have hcomb := hFb_lim.add (hFdir_lim.sub hFimg_lim)
    rw [zero_add, sub_zero] at hcomb
    exact hcomb.congr' (hsplit.mono fun _ h ↦ h.symm)

/-- Weighted `τ`-form of the Dirac-delta initial convergence for `W(t, y; a)` (`\eqref{GV}`,
`\eqref{5.2}`): `∫ y, τ(y) W(t, y; a) ψ(y) dy → ψ(a)` as `t → 0⁺` for every `a : ℝ`. -/
theorem tendsto_integral_tau_mul_greensW_nhdsGT_zero (a : ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ y, tauSojourn y * greensW t y a * ψ y) (𝓝[>] 0) (𝓝 (ψ a)) := by
  simpa only [← greensG_def] using tendsto_integral_greensG_nhdsGT_zero a hψ_cont hψ_supp

/-- **Dirac-delta initial convergence of `W(t, y; a)` away from the interface
(`\eqref{5.2}`, line 648)**: for `a ≠ 0` and `ψ ∈ C_c(ℝ)`,
`∫ y, W(t, y; a) ψ(y) dy → γ(a) ψ(a)` as `t → 0⁺`. -/
theorem tendsto_integral_greensW_nhdsGT_zero_of_ne {a : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ y, greensW t y a * ψ y) (𝓝[>] 0) (𝓝 (gammaDiff a * ψ a)) := by
  obtain ⟨M₀, hM₀⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  let Mψ : ℝ := max M₀ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hψ_bdd : ∀ y : ℝ, |ψ y| ≤ Mψ := fun y ↦ by
    by_cases hy : y ∈ tsupport ψ
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact hMψ_nn
  have hmain := (tendsto_integral_greensG_nhdsGT_zero a hψ_cont hψ_supp).const_mul (gammaDiff a)
  have hdiff_zero :
      Tendsto (fun t ↦ (∫ y, greensW t y a * ψ y) - gammaDiff a * ∫ y, greensG t y a * ψ y)
        (𝓝[>] 0) (𝓝 0) := by
    have hdecay : Tendsto
        (fun t : ℝ ↦ Mψ * Real.exp (-(a ^ 2 / (4 * gammaDiff a)) / t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_nhdsGT_zero
        (by positivity [sq_pos_of_ne_zero ha, gammaDiff_pos a])).const_mul Mψ
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hintG : Integrable (fun y ↦ greensG t y a * ψ y) volume := by
      simpa only [mul_comm] using
        (integrable_greensG (a := a) ht_pos).bdd_mul hψ_cont.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd y)
    have hintW : Integrable (fun y ↦ greensW t y a * ψ y) volume := by
      refine hintG.mono ((continuous_greensW (a := a) ht_pos).mul hψ_cont).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (greensW_pos (a := a) ht_pos),
        abs_of_pos (greensG_pos (a := a) ht_pos), greensG_def]
      calc
        greensW t y a * |ψ y| = 1 * greensW t y a * |ψ y| := by ring
        _ ≤ tauSojourn y * greensW t y a * |ψ y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (one_le_tauSojourn y) (greensW_pos ht_pos).le)
            (abs_nonneg _)
    rw [← MeasureTheory.integral_const_mul, ← integral_sub hintW (hintG.const_mul _),
      Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    have hdom : Integrable
        (fun y ↦ Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t y 0) volume :=
      (integrable_greensG ht_pos).const_mul _
    have hae_le : ∀ᵐ y : ℝ ∂volume,
        |greensW t y a * ψ y - gammaDiff a * (greensG t y a * ψ y)| ≤
          Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t y 0 := by
      have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hne0] with y hy0
      have hrefl_zero_off : (1 - gammaDiff a * tauSojourn y) * greensReflectedTerm t y a = 0 := by
        rw [greensReflectedTerm_def]
        split_ifs with hcond
        · rcases hcond with ⟨ha_p, hy_p⟩ | ⟨ha_n, hy_n⟩
          · rw [gammaDiff_of_pos ha_p, tauSojourn_of_pos hy_p]; norm_num
          · rw [gammaDiff_of_neg ha_n, tauSojourn_of_neg hy_n]; norm_num
        · ring
      have hid : greensW t y a * ψ y - gammaDiff a * (greensG t y a * ψ y) =
          (1 - gammaDiff a * tauSojourn y) * greensBoundaryTerm t y a * ψ y := by
        rw [greensG_def, greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy0]
        linear_combination (ψ y) * hrefl_zero_off
      rw [hid, abs_mul, abs_mul]
      have hcoeff_le : |1 - gammaDiff a * tauSojourn y| ≤ tauSojourn y := by
        rcases lt_or_gt_of_ne ha with ha_n | ha_p <;> rcases lt_or_gt_of_ne hy0 with hy_n | hy_p
        · rw [gammaDiff_of_neg ha_n, tauSojourn_of_neg hy_n]; norm_num
        · rw [gammaDiff_of_neg ha_n, tauSojourn_of_pos hy_p]; norm_num
        · rw [gammaDiff_of_pos ha_p, tauSojourn_of_neg hy_n]; norm_num
        · rw [gammaDiff_of_pos ha_p, tauSojourn_of_pos hy_p]; norm_num
      have hb_nn : 0 ≤ greensBoundaryTerm t y a := by
        rw [greensBoundaryTerm_eq_gaussian ht_pos]
        have : 0 < Real.sqrt 2 - 1 := by
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
          linarith
        positivity
      rw [abs_of_nonneg hb_nn]
      calc
        |1 - gammaDiff a * tauSojourn y| * greensBoundaryTerm t y a * |ψ y|
            ≤ tauSojourn y * greensBoundaryTerm t y a * Mψ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_le hb_nn) (hψ_bdd y)
                (abs_nonneg _) (mul_nonneg (tauSojourn_pos y).le hb_nn)
        _ ≤ (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t y 0) * Mψ :=
              mul_le_mul_of_nonneg_right (tau_mul_greensBoundaryTerm_le ht_pos) hMψ_nn
        _ = Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t y 0 := by ring
    calc
      (∫ y, |greensW t y a * ψ y - gammaDiff a * (greensG t y a * ψ y)|)
          ≤ ∫ y, Mψ * Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * greensG t y 0 :=
            integral_mono_ae (hintW.sub (hintG.const_mul _)).abs hdom hae_le
      _ = Mψ * Real.exp (-(a ^ 2 / (4 * gammaDiff a)) / t) := by
            rw [MeasureTheory.integral_const_mul, integral_greensG_zero_eq_one ht_pos, mul_one]
            congr 2; ring
  have hsum := hdiff_zero.add hmain
  rw [zero_add] at hsum
  exact hsum.congr fun t ↦ sub_add_cancel _ _

/-- **Interface initial limit of `W(t, y; 0)` (`\eqref{w0}`)**: when the point source sits on the
interface `a = 0`, `∫ y, W(t, y; 0) ψ(y) dy → (√2 / 2) ψ(0)` as `t → 0⁺` for every `ψ ∈ C_c(ℝ)`. -/
theorem tendsto_integral_greensW_zero_nhdsGT_zero {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ y, greensW t y 0 * ψ y) (𝓝[>] 0) (𝓝 ((Real.sqrt 2 / 2) * ψ 0)) := by
  obtain ⟨M₀, hM₀⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  let Mψ : ℝ := max M₀ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hψ_bdd : ∀ y : ℝ, |ψ y| ≤ Mψ := fun y ↦ by
    by_cases hy : y ∈ tsupport ψ
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact hMψ_nn
  have hscaleW : ∀ {t z : ℝ}, 0 < t →
      Real.sqrt t * greensW t (Real.sqrt t * z) 0 = greensW 1 z 0 := by
    intro t z ht_pos
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hτ : tauSojourn (Real.sqrt t * z) = tauSojourn z := by
      by_cases hz : z < 0
      · rw [tauSojourn_of_neg (mul_neg_of_pos_of_neg hsq_pos hz), tauSojourn_of_neg hz]
      · rw [tauSojourn_of_nonneg (mul_nonneg hsq_pos.le (not_lt.mp hz)),
          tauSojourn_of_nonneg (not_lt.mp hz)]
    have hg := greensG_zero_scaling (z := z) ht_pos
    rw [greensG_def, greensG_def, hτ] at hg
    exact mul_left_cancel₀ (tauSojourn_ne_zero z) (by linarith)
  have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ y, greensW t y 0 * ψ y) = ∫ z : ℝ, greensW 1 z 0 * ψ (Real.sqrt t * z) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [integral_affine_univ (a := 0) (Real.sqrt_pos.mpr ht_pos)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [zero_add, ← mul_assoc, hscaleW ht_pos]
  obtain ⟨hint_G1, _, h_int_W1_eq⟩ := integrable_greensG_one_zero
  have hint_W1 : Integrable (fun z : ℝ ↦ greensW 1 z 0) volume := by
    refine hint_G1.mono' (continuous_greensW (a := 0) one_pos).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (greensW_pos one_pos).le, greensG_def]
    calc
      greensW 1 z 0 = 1 * greensW 1 z 0 := (one_mul _).symm
      _ ≤ tauSojourn z * greensW 1 z 0 :=
        mul_le_mul_of_nonneg_right (one_le_tauSojourn z) (greensW_pos one_pos).le
  have hdct : Tendsto (fun t : ℝ ↦ ∫ z : ℝ, greensW 1 z 0 * ψ (Real.sqrt t * z))
      (𝓝[>] 0) (𝓝 (∫ z : ℝ, greensW 1 z 0 * ψ 0)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ greensW 1 z 0 * Mψ) ?_ ?_ (hint_W1.mul_const Mψ) ?_
    · exact Eventually.of_forall fun t ↦
        hint_W1.aestronglyMeasurable.mul
          (hψ_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (greensW_pos one_pos)]
      exact mul_le_mul_of_nonneg_left (hψ_bdd _) (greensW_pos one_pos).le
    · refine Eventually.of_forall fun z ↦ ?_
      have hc : Continuous (fun t : ℝ ↦ greensW 1 z 0 * ψ (Real.sqrt t * z)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [MeasureTheory.integral_mul_const, h_int_W1_eq] at hdct
  exact hdct.congr' (hrew.mono fun _ h ↦ h.symm)

/-- **Dirac-delta initial convergence for the rescaled Green's function `greensGRescaled`
(`\eqref{GVD}`, line 781)**: for `D > 0`, `a : ℝ`, and `ψ ∈ C_c(ℝ)`,
`∫ x, G_D(t, x; a) ψ(x) dx → ψ(a)` as `t → 0⁺`. -/
theorem tendsto_integral_greensGRescaled_nhdsGT_zero {D : ℝ} (hD : 0 < D) (a : ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ x, greensGRescaled D t x a * ψ x) (𝓝[>] 0) (𝓝 (ψ a)) := by
  have hmul : Tendsto (fun t : ℝ ↦ D * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ D * t) := continuous_const.mul continuous_id'
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hD (mem_Ioi.mp ht)
  have hcomp := (tendsto_integral_greensG_nhdsGT_zero a hψ_cont hψ_supp).comp hmul
  exact hcomp.congr fun t ↦ by simp only [Function.comp_apply, greensGRescaled_def]

end DiracDeltaInitialLimit

end Papers.arxiv_2302_06275
