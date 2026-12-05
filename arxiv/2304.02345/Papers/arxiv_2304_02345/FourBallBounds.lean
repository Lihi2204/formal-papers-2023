module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.DimReduction
public import Papers.arxiv_2304_02345.TermIEstimate
public import Papers.arxiv_2304_02345.TermIIEstimate

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Four-Ball Decomposition and Lower Bound for `I(f)` (Lemma 7)

Complete formalization of the four-ball decomposition `I(f) = I₁(f) + I₂(f) + I₃(f) + I₄(f)`,
the multiplier identity `I₂(f) + I₃(f) + I₄(f) = ∫_{B_ε(0)} m(θ) |f(θ)|² dℋ²_H(θ)`, the quadratic
lower bound `30 ∫_{B_ε(0)} ‖u‖² |f(u)|² du ≤ I(f)` (Lemma 7), and the
rotational/radial pushforward helpers for Lars Becker, *Sharp Fourier extension for functions
with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- `Papers.arxiv_2304_02345.termIBall`
- `Papers.arxiv_2304_02345.termI_eq_sum_fourBalls`
- `Papers.arxiv_2304_02345.zero_le_termIBall_zero`
- `Papers.arxiv_2304_02345.termI_offCenterBalls_eq_multiplierM`
- `Papers.arxiv_2304_02345.termI_four_balls_ge_thirty`

## Source correspondence

In `main.tex`:
- Section 3.3, equation `\eqref{eq Ii def}` (lines 294–298): `termIBall`,
  `termI_eq_sum_fourBalls`.
- Section 4, Lemma `\label{lem I est}` (lines 320–397): `termI_offCenterBalls_eq_multiplierM`,
  `termI_four_balls_ge_thirty`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace

namespace Papers.arxiv_2304_02345

/-! ### 1. Lattice-Center Magnitude Invariance and Prism Fubini Identity -/

theorem measurable_sumThree3 : Measurable sumThree := by
  have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
    funext sumThree_def
  rw [heq]
  exact (((continuous_circlePoint.comp (continuous_apply 0)).add
    (continuous_circlePoint.comp (continuous_apply 1))).add
    (continuous_circlePoint.comp (continuous_apply 2))).measurable

private lemma norm_f_center2_add {f : (Fin 3 → ℝ) → ℂ} (hf_anti : IsAntipodal3 f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    ‖f ((center2 + θ : EuclideanSpace ℝ (Fin 3)).ofLp)‖ = ‖f θ.ofLp‖ := by
  let ψ : Fin 3 → ℝ := fun i ↦ θ i + (-Real.pi / 3)
  have heq : (center2 + θ : EuclideanSpace ℝ (Fin 3)).ofLp =
      Function.update ψ 0 (ψ 0 + Real.pi) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, center2_def, latticeV1_apply_zero,
        ψ, Function.update_self]
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, center2_def, latticeV1_apply_one,
        ψ, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, center2_def, latticeV1_apply_two,
        ψ, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      ring
  rw [heq, hf_anti ψ 0]
  exact hf_shift (-Real.pi / 3) θ.ofLp

private lemma norm_f_center3_add {f : (Fin 3 → ℝ) → ℂ} (hf_anti : IsAntipodal3 f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    ‖f ((center3 + θ : EuclideanSpace ℝ (Fin 3)).ofLp)‖ = ‖f θ.ofLp‖ := by
  let ψ : Fin 3 → ℝ := fun i ↦ θ i + (-Real.pi / 3)
  have heq : (center3 + θ : EuclideanSpace ℝ (Fin 3)).ofLp =
      Function.update ψ 1 (ψ 1 + Real.pi) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, center3_def, latticeV2_apply_zero,
        ψ, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, center3_def, latticeV2_apply_one,
        ψ, Function.update_self]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, center3_def, latticeV2_apply_two,
        ψ, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
  rw [heq, hf_anti ψ 1]
  exact hf_shift (-Real.pi / 3) θ.ofLp

private lemma norm_f_center4Shift_add {f : (Fin 3 → ℝ) → ℂ} (hf_anti : IsAntipodal3 f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    ‖f ((center4Shift + θ : EuclideanSpace ℝ (Fin 3)).ofLp)‖ = ‖f θ.ofLp‖ := by
  let ψ : Fin 3 → ℝ := fun i ↦ θ i + (-2 * Real.pi / 3)
  let ψ₀ : Fin 3 → ℝ := Function.update ψ 0 (ψ 0 + Real.pi)
  have heq : (center4Shift + θ : EuclideanSpace ℝ (Fin 3)).ofLp =
      Function.update ψ₀ 1 (ψ₀ 1 + Real.pi) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, center4Shift_def, latticeV1_apply_zero,
        latticeV2_apply_zero, ψ₀, ψ,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, center4Shift_def, latticeV1_apply_one,
        latticeV2_apply_one, ψ₀, ψ, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, center4Shift_def,
        latticeV1_apply_two, latticeV2_apply_two, ψ₀, ψ,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      ring
  rw [heq, hf_anti ψ₀ 1, hf_anti ψ 0]
  exact hf_shift (-2 * Real.pi / 3) θ.ofLp

theorem norm_f_ballCenter2D_add {f : (Fin 3 → ℝ) → ℂ} (hf_anti : IsAntipodal3 f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖)
    (j : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖f (hyperplaneMap (ballCenter2D j + v)).ofLp‖ = ‖f (hyperplaneMap v).ofLp‖ := by
  rw [hyperplaneMap_add]
  fin_cases j
  · rw [Fin.zero_eta, hyperplaneMap_ballCenter2D_zero, center1_def, zero_add]
  · rw [Fin.mk_one, hyperplaneMap_ballCenter2D_one]
    exact norm_f_center2_add hf_anti hf_shift _
  · change ‖f ((hyperplaneMap (ballCenter2D 2) + hyperplaneMap v).ofLp)‖ = _
    rw [hyperplaneMap_ballCenter2D_two]
    exact norm_f_center3_add hf_anti hf_shift _
  · change ‖f ((hyperplaneMap (ballCenter2D 3) + hyperplaneMap v).ofLp)‖ = _
    rw [hyperplaneMap_ballCenter2D_three]
    exact norm_f_center4Shift_add hf_anti hf_shift _

theorem f_hyperplaneMap_eq_zero_of_not_mem_fourBalls {ε : ℝ} (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_loc : IsLocalized3 ε f)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ domainCShift2)
    (hnot : u ∉ Metric.ball (ballCenter2D 0) ε ∪ Metric.ball (ballCenter2D 1) ε ∪
      Metric.ball (ballCenter2D 2) ε ∪ Metric.ball (ballCenter2D 3) ε) :
    f (hyperplaneMap u).ofLp = 0 := by
  have hnot_lat : ¬∃ v ∈ latticeLambda, ‖hyperplaneMap u - v‖ < ε :=
    fun h ↦ hnot ((domainCShift2_inter_periodicBall hε hu).mp h)
  have hnot_cyl : hyperplaneMap u ∉ periodicCylinder ε := by
    rw [mem_periodicCylinder_iff_projH, projH_of_mem_hyperplaneH (hyperplaneMap_mem_H u)]
    exact hnot_lat
  exact hf_loc (hyperplaneMap u) hnot_cyl

theorem f_eq_zero_of_nonpos {ε : ℝ} (hε0 : ε ≤ 0)
    {f : (Fin 3 → ℝ) → ℂ} (hf_loc : IsLocalized3 ε f) (θ : EuclideanSpace ℝ (Fin 3)) :
    f θ.ofLp = 0 := by
  refine hf_loc θ ?_
  rw [mem_periodicCylinder_iff_projH]
  rintro ⟨v, _, hv⟩
  linarith [norm_nonneg (projH θ - v)]

theorem lintegral_cube2Pi3_eq_lintegral_domainCShift2 {G : (Fin 3 → ℝ) → ℝ≥0∞}
    (hG_m : Measurable G)
    (hG_per : ∀ (θ : Fin 3 → ℝ) (i : Fin 3),
      G (Function.update θ i (θ i + 2 * Real.pi)) = G θ)
    (hG_shift : ∀ (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      G ((hyperplaneMap u + t • diagVec3).ofLp) = G (hyperplaneMap u).ofLp) :
    ∫⁻ θ in cube2Pi3, G θ =
      ENNReal.ofReal (2 * Real.pi * Real.sqrt 3) *
        ∫⁻ u in domainCShift2, G (hyperplaneMap u).ofLp := by
  have hcube_ico : cube2Pi3 =ᵐ[volume] Set.univ.pi fun _ : Fin 3 ↦ Ico (0 : ℝ) (2 * Real.pi) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  have hG_ofLp : Measurable fun θ : EuclideanSpace ℝ (Fin 3) ↦ G θ.ofLp :=
    hG_m.comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  rw [setLIntegral_congr hcube_ico, lintegral_cube_eq_lintegral_prismP hG_per,
    lintegral_prismP_eq_lintegral_prismPShift hG_per, lintegral_prismPShift_eq hG_ofLp]
  have hinner : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫⁻ t in Ico (0 : ℝ) (2 * Real.pi), G ((hyperplaneMap u + t • diagVec3).ofLp) =
        ENNReal.ofReal (2 * Real.pi) * G (hyperplaneMap u).ofLp := by
    intro u
    simp_rw [hG_shift u]
    rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.sqrt 3), mul_comm (Real.sqrt 3)]

theorem lintegral_domainCShift2_enorm_sq_lt_top {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3))
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖) :
    ∫⁻ u in domainCShift2, ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 < ⊤ := by
  have hG_m : Measurable fun θ : Fin 3 → ℝ ↦ ‖f θ‖ₑ ^ 2 := hf_m.eNorm.pow_const 2
  have hG_per : ∀ (θ : Fin 3 → ℝ) (i : Fin 3),
      ‖f (Function.update θ i (θ i + 2 * Real.pi))‖ₑ ^ 2 = ‖f θ‖ₑ ^ 2 := fun θ i ↦ by
    simp only [← ofReal_norm, hf_per θ i]
  have hG_shift : ∀ (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      ‖f ((hyperplaneMap u + t • diagVec3).ofLp)‖ₑ ^ 2 = ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
    intro u t
    have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
        fun i ↦ (hyperplaneMap u).ofLp i + t := by
      ext i; simp [diagVec3_apply]
    rw [hvec]; congr 1
    simp only [← ofReal_norm, hf_shift t]
  have heq := lintegral_cube2Pi3_eq_lintegral_domainCShift2 hG_m hG_per hG_shift
  have hlt : ∫⁻ θ in cube2Pi3, ‖f θ‖ₑ ^ 2 < ⊤ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num)
      ENNReal.ofNat_ne_top hf_m.aestronglyMeasurable).mp hf_L2.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
  rw [heq] at hlt
  exact (ENNReal.mul_lt_top_iff.mp hlt).elim (fun h ↦ h.2)
    (fun h ↦ h.elim (fun h0 ↦ absurd h0 (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (fun h0 ↦ h0.symm ▸ ENNReal.zero_lt_top))

theorem measurable_radialKernelWeight_fn : Measurable radialKernelWeight := by
  have heq : radialKernelWeight = fun r : ℝ ↦
      if 0 < r ∧ r < 3 ∧ r ≠ 1 then
        (r ^ 2 - 1) * (triplePushforwardENNReal (fun _ ↦ 1) (WithLp.toLp 2 ![r, 0])).toReal
      else 0 := by
    ext r; split_ifs with h
    · have hnorm : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
        have hsq : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)), h.1]
      have h1 := triplePushforwardENNReal_one_eq_rhoFormula
        (x := (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)))
        (hnorm.symm ▸ h.1) (hnorm.symm ▸ h.2.1) (hnorm.symm ▸ h.2.2)
      rw [hnorm] at h1
      rw [radialKernelWeight_def, h1, ENNReal.toReal_ofReal (rhoFormula_nonneg r)]
    · simp [radialKernelWeight_def, rhoFormula_def, h]
  have hpt : Measurable fun r : ℝ ↦ (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_id
    · exact measurable_const
  rw [heq]
  refine Measurable.ite ?_ (((measurable_id.pow_const 2).sub measurable_const).mul
    ((measurable_triplePushforwardENNReal measurable_const).comp hpt).ennreal_toReal)
    measurable_const
  exact (measurableSet_Ioi (a := (0 : ℝ))).inter
    ((measurableSet_Iio (a := (3 : ℝ))).inter (measurableSet_singleton (1 : ℝ)).compl)

theorem integrableOn_termI_domainCShift2 {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3))
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖) :
    IntegrableOn
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (weightA (hyperplaneMap u) - 1) *
          (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
          ‖f (hyperplaneMap u).ofLp‖ ^ 2)
      domainCShift2 volume := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    (weightA (hyperplaneMap u) - 1) *
      (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
      ‖f (hyperplaneMap u).ofLp‖ ^ 2
  have hG_eq : G = fun u ↦
      (radialKernelWeight ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
        ‖f (hyperplaneMap u).ofLp‖ ^ 2 := by
    ext u; simp only [G, radialKernelWeight_def, weightA_def]; ring
  have hm_sum : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦ sumThree (hyperplaneMap u) :=
    measurable_sumThree3.comp
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_hyperplaneMap)
  have hm_f : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦ f (hyperplaneMap u).ofLp :=
    hf_m.comp ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_hyperplaneMap)
  have hG_m : Measurable G := by
    rw [hG_eq]
    exact ((measurable_radialKernelWeight_fn.comp hm_sum.norm).div_const _).mul
      (hm_f.norm.pow_const 2)
  refine ⟨hG_m.aestronglyMeasurable, ?_⟩
  have hC_nn : 0 ≤ (500 / (2 * Real.sqrt 3) : ℝ) := by positivity
  have hbound : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖G u‖ₑ ≤ ENNReal.ofReal (500 / (2 * Real.sqrt 3)) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
    intro u
    rw [hG_eq, Real.eNorm_eq_ofReal_abs, abs_mul, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 3),
      abs_of_nonneg (sq_nonneg ‖f (hyperplaneMap u).ofLp‖),
      ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) (by positivity)),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact div_le_div_of_nonneg_right (abs_radialKernelWeight_le _) (by positivity)
  refine (setLIntegral_mono' measurableSet_domainCShift2 fun u _ ↦ hbound u).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_domainCShift2_enorm_sq_lt_top hf_m hf_per hf_L2 hf_shift)

/-! ### 2. Four-Ball Decomposition and Lower Bound for `I(f)` (Lemma 7) -/

/-- Ball piece `I_{j+1}(f)` of the diagonal integral `termI f` over `Metric.ball (ballCenter2D j) ε`
(`\eqref{eq Ii def}` of `arXiv:2304.02345`). -/
noncomputable def termIBall (ε : ℝ) (j : Fin 4) (f : (Fin 3 → ℝ) → ℂ) : ℝ :=
  ∫ u in Metric.ball (ballCenter2D j) ε,
    (weightA (hyperplaneMap u) - 1) *
      (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
      ‖f (hyperplaneMap u).ofLp‖ ^ 2

theorem termIBall_def (ε : ℝ) (j : Fin 4) (f : (Fin 3 → ℝ) → ℂ) :
    termIBall ε j f =
      ∫ u in Metric.ball (ballCenter2D j) ε,
        (weightA (hyperplaneMap u) - 1) *
          (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
          ‖f (hyperplaneMap u).ofLp‖ ^ 2 := rfl

/-- Decomposition `I(f) = I₁(f) + I₂(f) + I₃(f) + I₄(f)` (`\eqref{eq Ii def}` of
`arXiv:2304.02345`) for every `ε ≤ 1 / 20` and `ε`-localized `f`. -/
theorem termI_eq_sum_fourBalls {ε : ℝ} (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_loc : IsLocalized3 ε f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖) :
    termI f = termIBall ε 0 f + termIBall ε 1 f + termIBall ε 2 f + termIBall ε 3 f := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    (weightA (hyperplaneMap u) - 1) *
      (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
      ‖f (hyperplaneMap u).ofLp‖ ^ 2
  change ∫ u in domainCShift2, G u =
    (∫ u in Metric.ball (ballCenter2D 0) ε, G u) +
      (∫ u in Metric.ball (ballCenter2D 1) ε, G u) +
      (∫ u in Metric.ball (ballCenter2D 2) ε, G u) +
      (∫ u in Metric.ball (ballCenter2D 3) ε, G u)
  by_cases hε0 : ε ≤ 0
  · have hG0 : ∀ u, G u = 0 := fun u ↦ by simp [G, f_eq_zero_of_nonpos hε0 hf_loc (hyperplaneMap u)]
    simp [hG0]
  push Not at hε0
  let B0 := Metric.ball (ballCenter2D 0) ε
  let B1 := Metric.ball (ballCenter2D 1) ε
  let B2 := Metric.ball (ballCenter2D 2) ε
  let B3 := Metric.ball (ballCenter2D 3) ε
  let U := B0 ∪ B1 ∪ B2 ∪ B3
  have hU_sub : U ⊆ domainCShift2 := by
    intro u hu
    rcases hu with (((h0 | h1) | h2) | h3)
    · exact ball_ballCenter2D_subset_domainCShift2 hε 0 h0
    · exact ball_ballCenter2D_subset_domainCShift2 hε 1 h1
    · exact ball_ballCenter2D_subset_domainCShift2 hε 2 h2
    · exact ball_ballCenter2D_subset_domainCShift2 hε 3 h3
  have hU_meas : MeasurableSet U :=
    ((measurableSet_ball.union measurableSet_ball).union measurableSet_ball).union
      measurableSet_ball
  have hdisj := pairwise_disjoint_ball_ballCenter2D hε
  have hd01 : Disjoint B0 B1 := hdisj (by decide)
  have hd01_2 : Disjoint (B0 ∪ B1) B2 :=
    Set.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩
  have hd012_3 : Disjoint (B0 ∪ B1 ∪ B2) B3 :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨hdisj (by decide), hdisj (by decide)⟩, hdisj (by decide)⟩
  have hint_dom : IntegrableOn G domainCShift2 volume :=
    integrableOn_termI_domainCShift2 hf_m hf_per hf_L2 hf_shift
  have hint_j : ∀ j : Fin 4, IntegrableOn G (Metric.ball (ballCenter2D j) ε) volume := fun j ↦
    hint_dom.mono_set (ball_ballCenter2D_subset_domainCShift2 hε j)
  have hzero : ∀ u ∈ domainCShift2, u ∉ U → G u = 0 := fun u hu hnot ↦ by
    simp [G, f_hyperplaneMap_eq_zero_of_not_mem_fourBalls hε hf_loc hu hnot]
  have hind_eq : domainCShift2.indicator G = U.indicator G := by
    ext u; by_cases hu : u ∈ U
    · simp [hu, hU_sub hu]
    · by_cases huD : u ∈ domainCShift2
      · simp [huD, hu, hzero u huD hu]
      · simp [huD, hu]
  rw [← integral_indicator measurableSet_domainCShift2, hind_eq,
    integral_indicator hU_meas,
    setIntegral_union hd012_3 measurableSet_ball
      (((hint_j 0).union (hint_j 1)).union (hint_j 2)) (hint_j 3),
    setIntegral_union hd01_2 measurableSet_ball ((hint_j 0).union (hint_j 1)) (hint_j 2),
    setIntegral_union hd01 measurableSet_ball (hint_j 0) (hint_j 1)]

/-- Non-negativity `0 ≤ I₁(f)` on the central ball `B_ε(0)` (since `a(θ) ≥ 6 > 1` on `B_ε(0)`). -/
theorem zero_le_termIBall_zero {ε : ℝ} (hε : ε ≤ 1 / 20) (f : (Fin 3 → ℝ) → ℂ) :
    0 ≤ termIBall ε 0 f := by
  rw [termIBall_def]
  refine setIntegral_nonneg measurableSet_ball fun u hu ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_zero, sub_zero] at hu
  have hnorm : ‖hyperplaneMap u‖ < Real.pi / 6 := by
    rw [norm_hyperplaneMap]; linarith [Real.two_le_pi]
  have ha6 : 6 ≤ weightA (hyperplaneMap u) := weightA_ge_six_of_norm_lt hnorm
  have hrho := rhoFormula_nonneg ‖sumThree (hyperplaneMap u)‖
  exact mul_nonneg (mul_nonneg (by linarith) (div_nonneg hrho (by positivity))) (sq_nonneg _)

/-- Exact multiplier identity `I₂(f) + I₃(f) + I₄(f) = ∫_{B_ε(0)} m(θ) |f(θ)|² dℋ²_H(θ)`
(`\eqref{eq lem I est}` of `arXiv:2304.02345`). -/
theorem termI_offCenterBalls_eq_multiplierM {ε : ℝ} (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_anti : IsAntipodal3 f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖) :
    termIBall ε 1 f + termIBall ε 2 f + termIBall ε 3 f =
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
        multiplierM (hyperplaneMap u) * ‖f (hyperplaneMap u).ofLp‖ ^ 2 := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    (weightA (hyperplaneMap u) - 1) *
      (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
      ‖f (hyperplaneMap u).ofLp‖ ^ 2
  have hpre_ball : ∀ j : Fin 4,
      (ballCenter2D j + ·) ⁻¹' Metric.ball (ballCenter2D j) ε =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := fun j ↦ by
    ext v; simp [Metric.mem_ball, dist_eq_norm]
  have htrans : ∀ j : Fin 4, termIBall ε j f =
      ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε, G (ballCenter2D j + v) := by
    intro j
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (ballCenter2D j)
    have hemb := (Homeomorph.addLeft (ballCenter2D j)).measurableEmbedding
    rw [termIBall_def, ← hpre_ball j,
      ← hmp.setIntegral_preimage_emb hemb G (Metric.ball (ballCenter2D j) ε)]
  rw [htrans 1, htrans 2, htrans 3]
  have hint_dom := integrableOn_termI_domainCShift2 hf_m hf_per hf_L2 hf_shift
  have hint_j : ∀ j : Fin 4,
      IntegrableOn (fun v ↦ G (ballCenter2D j + v))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε) volume := by
    intro j
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (ballCenter2D j)
    have hemb := (Homeomorph.addLeft (ballCenter2D j)).measurableEmbedding
    rw [IntegrableOn, ← hpre_ball j]
    exact (hmp.integrableOn_comp_preimage hemb).mpr
      (hint_dom.mono_set (ball_ballCenter2D_subset_domainCShift2 hε j))
  have h12 : IntegrableOn (fun v ↦ G (ballCenter2D 1 + v) + G (ballCenter2D 2 + v))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε) volume := (hint_j 1).add (hint_j 2)
  rw [← integral_add (hint_j 1) (hint_j 2), ← integral_add h12 (hint_j 3)]
  refine setIntegral_congr_fun measurableSet_ball fun v _ ↦ ?_
  have hf1 := norm_f_ballCenter2D_add hf_anti hf_shift 1 v
  have hf2 := norm_f_ballCenter2D_add hf_anti hf_shift 2 v
  have hf3 := norm_f_ballCenter2D_add hf_anti hf_shift 3 v
  have h1 : hyperplaneMap (ballCenter2D 1 + v) = center2 + hyperplaneMap v := by
    rw [hyperplaneMap_add, hyperplaneMap_ballCenter2D_one]
  have h2 : hyperplaneMap (ballCenter2D 2 + v) = center3 + hyperplaneMap v := by
    rw [hyperplaneMap_add, hyperplaneMap_ballCenter2D_two]
  have h3 : hyperplaneMap (ballCenter2D 3 + v) = center4Shift + hyperplaneMap v := by
    rw [hyperplaneMap_add, hyperplaneMap_ballCenter2D_three]
  have hw3 : weightA (center4Shift + hyperplaneMap v) = weightA (center4 + hyperplaneMap v) :=
    weightA_center4Shift_add (hyperplaneMap v)
  have hn3 : ‖sumThree (center4Shift + hyperplaneMap v)‖ =
      ‖sumThree (center4 + hyperplaneMap v)‖ := by
    have hsq : ‖sumThree (center4Shift + hyperplaneMap v)‖ ^ 2 =
        ‖sumThree (center4 + hyperplaneMap v)‖ ^ 2 := by
      rw [← weightA_def, ← weightA_def, hw3]
    nlinarith [norm_nonneg (sumThree (center4Shift + hyperplaneMap v)),
      norm_nonneg (sumThree (center4 + hyperplaneMap v))]
  dsimp only [G]
  have hsqrt : ∀ θ : EuclideanSpace ℝ (Fin 3), Real.sqrt (weightA θ) = ‖sumThree θ‖ := fun θ ↦ by
    rw [weightA_def, Real.sqrt_sq (norm_nonneg _)]
  rw [hf1, hf2, hf3, h1, h2, h3, multiplierM_def]
  simp only [WithLp.ofLp_add]
  rw [hw3, hn3, hsqrt, hsqrt, hsqrt]
  ring

/-- Quadratic lower bound `30 ∫_{B_ε(0)} ‖u‖² |f(u)|² du ≤ I(f)` for every `ε ≤ 1 / 20`
(Lemma 7, `\label{lem I est}` of `arXiv:2304.02345`). -/
theorem termI_four_balls_ge_thirty {ε : ℝ} (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_anti : IsAntipodal3 f)
    (hf_loc : IsLocalized3 ε f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖) :
    termIBall ε 0 f +
      30 * ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 ≤
      termI f := by
  rw [termI_eq_sum_fourBalls hε hf_m hf_per hf_L2 hf_loc hf_shift,
    add_assoc (termIBall ε 0 f), add_assoc (termIBall ε 0 f),
    termI_offCenterBalls_eq_multiplierM hε hf_m hf_per hf_L2 hf_anti hf_shift]
  have h_off :
      30 * ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 ≤
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          multiplierM (hyperplaneMap u) * ‖f (hyperplaneMap u).ofLp‖ ^ 2 := by
    rw [← integral_const_mul (r := (30 : ℝ))]
    have hm_f : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦ f (hyperplaneMap u).ofLp :=
      hf_m.comp
        ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_hyperplaneMap)
    have hint_f2 : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖f (hyperplaneMap u).ofLp‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε) volume := by
      refine ⟨(hm_f.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ⊆ domainCShift2 := by
        simpa [ballCenter2D_zero] using ball_ballCenter2D_subset_domainCShift2 hε 0
      refine (setLIntegral_mono' measurableSet_ball fun u _ ↦ ?_).trans_lt
        ((lintegral_mono_set hsub).trans_lt
          (lintegral_domainCShift2_enorm_sq_lt_top hf_m hf_per hf_L2 hf_shift))
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint_lhs : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ 30 * (‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε) volume := by
      refine (hint_f2.const_mul (30 * (1 / 20 : ℝ) ^ 2)).mono'
        (((continuous_norm.pow 2).measurable.mul
          (hm_f.norm.pow_const 2)).const_mul 30).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hu_le : ‖u‖ ≤ 1 / 20 := hu.le.trans hε
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : ‖u‖ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [norm_nonneg u]
      nlinarith [sq_nonneg ‖f (hyperplaneMap u).ofLp‖]
    have hint_rhs : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          multiplierM (hyperplaneMap u) * ‖f (hyperplaneMap u).ofLp‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε) volume := by
      have hm_sum : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦ sumThree (hyperplaneMap u) :=
        measurable_sumThree3.comp
          ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_hyperplaneMap)
      have hm_M : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦ multiplierM (hyperplaneMap u) := by
        have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ multiplierM (hyperplaneMap u)) =
            fun u ↦
              (radialKernelWeight ‖sumThree (center2 + hyperplaneMap u)‖ +
               radialKernelWeight ‖sumThree (center3 + hyperplaneMap u)‖ +
               radialKernelWeight ‖sumThree (center4 + hyperplaneMap u)‖) /
              (2 * Real.sqrt 3) := by
          ext u
          simp only [multiplierM_def, radialKernelWeight_def, weightA_def,
            Real.sqrt_sq (norm_nonneg _), WithLp.ofLp_add]
          ring
        rw [heq]
        have hm_c : ∀ c : EuclideanSpace ℝ (Fin 3),
            Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦
              radialKernelWeight ‖sumThree (c + hyperplaneMap u)‖ := fun c ↦
          measurable_radialKernelWeight_fn.comp (measurable_sumThree3.comp
            ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp
              (measurable_const.add measurable_hyperplaneMap))).norm
        exact (((hm_c center2).add (hm_c center3)).add (hm_c center4)).div_const _
      refine (hint_f2.const_mul (1500 / (2 * Real.sqrt 3))).mono'
        (hm_M.mul (hm_f.norm.pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hm_nn : 0 ≤ multiplierM (hyperplaneMap u) := by
        have h1 := multiplierM_ge_thirty_norm_sq_ball (hyperplaneMap_mem_H u)
          (by rw [norm_hyperplaneMap]; exact hu.trans_le hε)
        linarith [sq_nonneg ‖hyperplaneMap u‖]
      have hm_le : multiplierM (hyperplaneMap u) ≤ 1500 / (2 * Real.sqrt 3) := by
        have heq : multiplierM (hyperplaneMap u) =
            (radialKernelWeight ‖sumThree (center2 + hyperplaneMap u)‖ +
             radialKernelWeight ‖sumThree (center3 + hyperplaneMap u)‖ +
             radialKernelWeight ‖sumThree (center4 + hyperplaneMap u)‖) /
            (2 * Real.sqrt 3) := by
          simp only [multiplierM_def, radialKernelWeight_def, weightA_def,
            Real.sqrt_sq (norm_nonneg _), WithLp.ofLp_add]
          ring
        rw [heq]
        have b1 := (abs_le.mp (abs_radialKernelWeight_le ‖sumThree (center2 + hyperplaneMap u)‖)).2
        have b2 := (abs_le.mp (abs_radialKernelWeight_le ‖sumThree (center3 + hyperplaneMap u)‖)).2
        have b3 := (abs_le.mp (abs_radialKernelWeight_le ‖sumThree (center4 + hyperplaneMap u)‖)).2
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_nn (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball fun u hu ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hM := multiplierM_ge_thirty_norm_sq_ball (hyperplaneMap_mem_H u)
      (by rw [norm_hyperplaneMap]; exact hu.trans_le hε)
    rw [norm_hyperplaneMap] at hM
    calc
      30 * (‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2)
        = (30 * ‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ ^ 2 := by ring
      _ ≤ multiplierM (hyperplaneMap u) * ‖f (hyperplaneMap u).ofLp‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  linarith

/-! ### 3. Off-Diagonal Four-Ball Bound and the Reduced Lemma (Lemmas 8 and 6) -/

theorem triplePushforwardENNReal_abs_sq_le {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x) ^ 2 ≤
      triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
        triplePushforwardENNReal (fun _ ↦ 1) x := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  let w : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then
      ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹
    else 0
  let a : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then
      ‖f ![twoCircleAngleMinus (x - circlePoint t),
        twoCircleAnglePlus (x - circlePoint t), t]‖ₑ
    else 0
  let b : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then
      ‖f ![twoCircleAnglePlus (x - circlePoint t),
        twoCircleAngleMinus (x - circlePoint t), t]‖ₑ
    else 0
  have hlt_meas : MeasurableSet {t : ℝ | ‖x - circlePoint t‖ < 2} :=
    isOpen_lt (continuous_const.sub continuous_circlePoint).norm continuous_const |>.measurableSet
  have hw : Measurable w :=
    Measurable.ite hlt_meas (Measurable.ennreal_ofReal
      (measurable_twoCircleJacobian.comp
        (measurable_const.sub continuous_circlePoint.measurable)).inv)
      measurable_const
  have hm_minus : Measurable fun t : ℝ ↦
      ![twoCircleAngleMinus (x - circlePoint t), twoCircleAnglePlus (x - circlePoint t), t] :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_twoCircleAngleMinus.comp
          (measurable_const.sub continuous_circlePoint.measurable)
      · exact measurable_twoCircleAnglePlus.comp
          (measurable_const.sub continuous_circlePoint.measurable)
      · exact measurable_id
  have hm_plus : Measurable fun t : ℝ ↦
      ![twoCircleAnglePlus (x - circlePoint t), twoCircleAngleMinus (x - circlePoint t), t] :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_twoCircleAnglePlus.comp
          (measurable_const.sub continuous_circlePoint.measurable)
      · exact measurable_twoCircleAngleMinus.comp
          (measurable_const.sub continuous_circlePoint.measurable)
      · exact measurable_id
  have ha : Measurable a := Measurable.ite hlt_meas (hf_m.eNorm.comp hm_minus) measurable_const
  have hb : Measurable b := Measurable.ite hlt_meas (hf_m.eNorm.comp hm_plus) measurable_const
  have hcs : ∀ {u : ℝ → ℝ≥0∞}, Measurable u →
      (∫⁻ t, u t * w t ∂μ) ^ 2 ≤ (∫⁻ t, u t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ) := by
    intro u hu
    have hsplit : ∀ t : ℝ, u t * w t = (u t * w t ^ (1 / 2 : ℝ)) * w t ^ (1 / 2 : ℝ) := fun t ↦ by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    simp_rw [hsplit]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hu.mul (hw.pow_const (1 / 2 : ℝ))).aemeasurable
      (hw.pow_const (1 / 2 : ℝ)).aemeasurable
    have hsq := pow_le_pow_left' hholder 2
    rw [mul_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_natCast _ 2,
      ← ENNReal.rpow_natCast _ 2] at hsq
    simp only [Nat.cast_ofNat] at hsq
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    have hl : ∀ t : ℝ, (u t * w t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = u t ^ 2 * w t := fun t ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    have hr : ∀ t : ℝ, (w t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w t := fun t ↦ by
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    simp only [Pi.mul_apply, hl, hr, ENNReal.rpow_two] at hsq
    exact hsq
  have hsum_eq : triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x =
      (∫⁻ t, a t * w t ∂μ) + (∫⁻ t, b t * w t ∂μ) := by
    rw [triplePushforwardENNReal_def,
      ← lintegral_add_left (f := fun t ↦ a t * w t) (ha.mul hw)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [a, b, w]; split_ifs <;> simp [add_mul]
  have hsq_sum_eq : triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x =
      (∫⁻ t, a t ^ 2 * w t ∂μ) + (∫⁻ t, b t ^ 2 * w t ∂μ) := by
    rw [triplePushforwardENNReal_def,
      ← lintegral_add_left (f := fun t ↦ a t ^ 2 * w t) ((ha.pow_const 2).mul hw)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [a, b, w]; split_ifs <;> simp [add_mul]
  have hone_eq : triplePushforwardENNReal (fun _ ↦ 1) x = 2 * ∫⁻ t, w t ∂μ := by
    rw [triplePushforwardENNReal_def, ← lintegral_const_mul 2 hw]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [w]; split_ifs <;> simp [one_add_one_eq_two]
  have hadd_sq : ∀ p q : ℝ≥0∞, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
    intro p q
    cases p with
    | top => simp
    | coe p =>
      cases q with
      | top => simp
      | coe q =>
        exact_mod_cast (by nlinarith [sq_nonneg ((p : ℝ) - q)] :
          ((p : ℝ) + q) ^ 2 ≤ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
  calc
    (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x) ^ 2
      = ((∫⁻ t, a t * w t ∂μ) + (∫⁻ t, b t * w t ∂μ)) ^ 2 := by rw [hsum_eq]
    _ ≤ 2 * ((∫⁻ t, a t * w t ∂μ) ^ 2 + (∫⁻ t, b t * w t ∂μ) ^ 2) := hadd_sq _ _
    _ ≤ 2 * ((∫⁻ t, a t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ) +
          (∫⁻ t, b t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hcs ha) (hcs hb)) zero_le
    _ = ((∫⁻ t, a t ^ 2 * w t ∂μ) + (∫⁻ t, b t ^ 2 * w t ∂μ)) * (2 * ∫⁻ t, w t ∂μ) := by
        rw [← add_mul, ← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc]
    _ = triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
          triplePushforwardENNReal (fun _ ↦ 1) x := by rw [hsq_sum_eq, hone_eq]

private lemma argE2_rotE2_exists_int (φ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ∃ k : ℤ, argE2 (rotE2 φ y) = argE2 y + φ + (k : ℝ) * (2 * Real.pi) := by
  let z : ℂ := ⟨y 0, y 1⟩
  let w : ℂ := ⟨rotE2 φ y 0, rotE2 φ y 1⟩
  have hz_ne : z ≠ 0 := by
    intro h; apply hy; ext i; fin_cases i
    · exact congr_arg Complex.re h
    · exact congr_arg Complex.im h
  have hw_eq : w = Complex.exp ((φ : ℂ) * Complex.I) * z := by
    apply Complex.ext
    · simp only [w, z, rotE2_apply_zero, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    · simp only [w, z, rotE2_apply_one, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      ring
  have hwnorm : ‖w‖ = ‖z‖ := by
    rw [hw_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hexp_w := Complex.norm_mul_exp_arg_mul_I w
  have hexp_z := Complex.norm_mul_exp_arg_mul_I z
  change (‖w‖ : ℂ) * Complex.exp ((argE2 (rotE2 φ y) : ℂ) * Complex.I) = w at hexp_w
  change (‖z‖ : ℂ) * Complex.exp ((argE2 y : ℂ) * Complex.I) = z at hexp_z
  have hrhs : w = (‖z‖ : ℂ) * Complex.exp (((argE2 y + φ : ℝ) : ℂ) * Complex.I) := by
    rw [hw_eq]
    conv_lhs => rw [← hexp_z]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [hwnorm, hrhs] at hexp_w
  have hexp_eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)) hexp_w
  rcases Complex.exp_eq_exp_iff_exists_int.mp hexp_eq with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have him := congr_arg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_one, mul_zero, sub_zero, add_zero, zero_add, Complex.add_im] at him
  linarith

theorem triplePushforwardENNReal_abs_rotE2 {f : (Fin 3 → ℝ) → ℂ}
    (hf_per : IsTwoPiPeriodic3 f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖)
    (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) (rotE2 φ x) =
      triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x := by
  let G : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then
      (‖f ![twoCircleAngleMinus (x - circlePoint t),
            twoCircleAnglePlus (x - circlePoint t), t]‖ₑ +
       ‖f ![twoCircleAnglePlus (x - circlePoint t),
            twoCircleAngleMinus (x - circlePoint t), t]‖ₑ) *
      ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹
    else 0
  have hG_per : Function.Periodic G (2 * Real.pi) := by
    intro t
    have hcp : circlePoint (t + 2 * Real.pi) = circlePoint t := circlePoint_add_two_pi t
    have h2pi : ∀ a b : ℝ, ‖f ![a, b, t + 2 * Real.pi]‖ₑ = ‖f ![a, b, t]‖ₑ := by
      intro a b
      have hupd : (![a, b, t + 2 * Real.pi] : Fin 3 → ℝ) =
          Function.update ![a, b, t] 2 ((![a, b, t] : Fin 3 → ℝ) 2 + 2 * Real.pi) := by
        ext i; fin_cases i <;> rfl
      rw [hupd, ← ofReal_norm, hf_per, ofReal_norm]
    simp only [G, hcp, h2pi]
  have hper_coord : ∀ (θ : Fin 3 → ℝ) (i : Fin 3) (k : ℤ),
      ‖f (Function.update θ i (θ i + (k : ℝ) * (2 * Real.pi)))‖ₑ = ‖f θ‖ₑ := by
    intro θ i k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hstep : Function.update θ i (θ i + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update θ i (θ i + ((n : ℤ) : ℝ) * (2 * Real.pi))) i
            ((Function.update θ i (θ i + ((n : ℤ) : ℝ) * (2 * Real.pi))) i + 2 * Real.pi) := by
        rw [Function.update_self, Function.update_idem]
        congr 1; push_cast; ring
      rw [hstep, ← ofReal_norm, hf_per, ofReal_norm, ih]
    | pred n ih =>
      have hstep : Function.update θ i (θ i + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update θ i (θ i + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) i
            ((Function.update θ i (θ i + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) i +
              2 * Real.pi) := by
        rw [Function.update_self, Function.update_idem]
        congr 1; push_cast; ring
      rw [hstep, ← ofReal_norm, hf_per, ofReal_norm] at ih
      exact ih
  have hper_01 : ∀ (a b c : ℝ) (k : ℤ),
      ‖f ![a + (k : ℝ) * (2 * Real.pi), b + (k : ℝ) * (2 * Real.pi), c]‖ₑ = ‖f ![a, b, c]‖ₑ := by
    intro a b c k
    have h1 := hper_coord ![a, b, c] 0 k
    have h2 := hper_coord (Function.update ![a, b, c] 0 (a + (k : ℝ) * (2 * Real.pi))) 1 k
    have hvec : Function.update (Function.update ![a, b, c] 0 (a + (k : ℝ) * (2 * Real.pi))) 1
        ((Function.update ![a, b, c] 0 (a + (k : ℝ) * (2 * Real.pi))) 1 +
          (k : ℝ) * (2 * Real.pi)) =
        ![a + (k : ℝ) * (2 * Real.pi), b + (k : ℝ) * (2 * Real.pi), c] := by
      ext i; fin_cases i <;> rfl
    rw [← hvec]; exact h2.trans h1
  have hrot_eq : ∀ t : ℝ, x - circlePoint t ≠ 0 →
      (if ‖rotE2 φ x - circlePoint (t + φ)‖ < 2 then
          (‖f ![twoCircleAngleMinus (rotE2 φ x - circlePoint (t + φ)),
                twoCircleAnglePlus (rotE2 φ x - circlePoint (t + φ)), t + φ]‖ₑ +
           ‖f ![twoCircleAnglePlus (rotE2 φ x - circlePoint (t + φ)),
                twoCircleAngleMinus (rotE2 φ x - circlePoint (t + φ)), t + φ]‖ₑ) *
          ENNReal.ofReal (twoCircleJacobian (rotE2 φ x - circlePoint (t + φ)))⁻¹
        else 0) = G t := by
    intro t hne
    have hdiff : rotE2 φ x - circlePoint (t + φ) = rotE2 φ (x - circlePoint t) := by
      ext i; fin_cases i <;>
        simp [rotE2_apply_zero, rotE2_apply_one, circlePoint_def, Real.cos_add, Real.sin_add] <;>
        ring
    have hnorm : ‖rotE2 φ x - circlePoint (t + φ)‖ = ‖x - circlePoint t‖ := by
      have hsq : ‖rotE2 φ (x - circlePoint t)‖ ^ 2 = ‖x - circlePoint t‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [rotE2_apply_zero, rotE2_apply_one]
        linear_combination ((x - circlePoint t) 0 ^ 2 + (x - circlePoint t) 1 ^ 2) *
          Real.cos_sq_add_sin_sq φ
      rw [hdiff]
      nlinarith [norm_nonneg (rotE2 φ (x - circlePoint t)), norm_nonneg (x - circlePoint t)]
    rw [hdiff] at hnorm
    have hjac : twoCircleJacobian (rotE2 φ (x - circlePoint t)) =
        twoCircleJacobian (x - circlePoint t) := by simp only [twoCircleJacobian_def, hnorm]
    obtain ⟨k, hk⟩ := argE2_rotE2_exists_int φ hne
    have hp : twoCircleAnglePlus (rotE2 φ (x - circlePoint t)) =
        twoCircleAnglePlus (x - circlePoint t) + φ + (k : ℝ) * (2 * Real.pi) := by
      simp only [twoCircleAnglePlus_def, hk, hnorm]; ring
    have hm : twoCircleAngleMinus (rotE2 φ (x - circlePoint t)) =
        twoCircleAngleMinus (x - circlePoint t) + φ + (k : ℝ) * (2 * Real.pi) := by
      simp only [twoCircleAngleMinus_def, hk, hnorm]; ring
    have hfn1 :
        ‖f ![twoCircleAngleMinus (rotE2 φ (x - circlePoint t)),
              twoCircleAnglePlus (rotE2 φ (x - circlePoint t)), t + φ]‖ₑ =
        ‖f ![twoCircleAngleMinus (x - circlePoint t),
              twoCircleAnglePlus (x - circlePoint t), t]‖ₑ := by
      rw [hm, hp, hper_01, ← ofReal_norm,
        show (![twoCircleAngleMinus (x - circlePoint t) + φ,
              twoCircleAnglePlus (x - circlePoint t) + φ, t + φ] : Fin 3 → ℝ) =
            fun i ↦ (![twoCircleAngleMinus (x - circlePoint t),
              twoCircleAnglePlus (x - circlePoint t), t] : Fin 3 → ℝ) i + φ by
          ext i; fin_cases i <;> rfl,
        hf_shift φ, ofReal_norm]
    have hfn2 :
        ‖f ![twoCircleAnglePlus (rotE2 φ (x - circlePoint t)),
              twoCircleAngleMinus (rotE2 φ (x - circlePoint t)), t + φ]‖ₑ =
        ‖f ![twoCircleAnglePlus (x - circlePoint t),
              twoCircleAngleMinus (x - circlePoint t), t]‖ₑ := by
      rw [hm, hp, hper_01, ← ofReal_norm,
        show (![twoCircleAnglePlus (x - circlePoint t) + φ,
              twoCircleAngleMinus (x - circlePoint t) + φ, t + φ] : Fin 3 → ℝ) =
            fun i ↦ (![twoCircleAnglePlus (x - circlePoint t),
              twoCircleAngleMinus (x - circlePoint t), t] : Fin 3 → ℝ) i + φ by
          ext i; fin_cases i <;> rfl,
        hf_shift φ, ofReal_norm]
    simp only [G, hdiff, hnorm, hjac, hfn1, hfn2]
  simp only [triplePushforwardENNReal_def]
  change (∫⁻ t in Ioo 0 (2 * Real.pi),
      if ‖rotE2 φ x - circlePoint t‖ < 2 then
        (‖f ![twoCircleAngleMinus (rotE2 φ x - circlePoint t),
              twoCircleAnglePlus (rotE2 φ x - circlePoint t), t]‖ₑ +
         ‖f ![twoCircleAnglePlus (rotE2 φ x - circlePoint t),
              twoCircleAngleMinus (rotE2 φ x - circlePoint t), t]‖ₑ) *
        ENNReal.ofReal (twoCircleJacobian (rotE2 φ x - circlePoint t))⁻¹
      else 0) = ∫⁻ t in Ioo 0 (2 * Real.pi), G t
  have hper_shift : ∫⁻ t in Ioo 0 (2 * Real.pi), G (t - φ) = ∫⁻ t in Ioo 0 (2 * Real.pi), G t := by
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let G' : AddCircle (2 * Real.pi) → ℝ≥0∞ := hG_per.lift
    have hG' : ∀ t : ℝ, G' (t : AddCircle (2 * Real.pi)) = G t := hG_per.lift_coe
    have h1 : (fun t : ℝ ↦ G (t - φ)) =
        fun t : ℝ ↦ G' ((t : AddCircle (2 * Real.pi)) + ((-φ : ℝ) : AddCircle (2 * Real.pi))) := by
      ext t; rw [← QuotientAddGroup.mk_add, hG', sub_eq_add_neg]
    rw [h1, setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr Ioo_ae_eq_Ioc]
    have hA := AddCircle.lintegral_preimage (2 * Real.pi) 0
      (fun b : AddCircle (2 * Real.pi) ↦ G' (b + ((-φ : ℝ) : AddCircle (2 * Real.pi))))
    have hB := AddCircle.lintegral_preimage (2 * Real.pi) 0 G'
    simp only [zero_add, hG'] at hA hB
    rw [hA, lintegral_add_right_eq_self G' ((-φ : ℝ) : AddCircle (2 * Real.pi)), ← hB]
  rw [← hper_shift]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  by_cases hne : x - circlePoint (t - φ) = 0
  · have hdiff0 : rotE2 φ x - circlePoint t = 0 := by
      have h1 : rotE2 φ (x - circlePoint (t - φ)) = 0 := by
        rw [hne]; ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, rotE2_apply_zero,
          rotE2_apply_one]
      have h2 : rotE2 φ (x - circlePoint (t - φ)) = rotE2 φ x - circlePoint t := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, rotE2_apply_zero, PiLp.sub_apply,
            circlePoint_apply_zero, circlePoint_apply_one, Real.cos_sub, Real.sin_sub]
          linear_combination -Real.cos t * Real.cos_sq_add_sin_sq φ
        · simp only [Fin.mk_one, Fin.isValue, rotE2_apply_one, PiLp.sub_apply,
            circlePoint_apply_zero, circlePoint_apply_one, Real.cos_sub, Real.sin_sub]
          linear_combination -Real.sin t * Real.cos_sq_add_sin_sq φ
      rw [← h2, h1]
    simp [G, hne, hdiff0, twoCircleJacobian_def]
  · simpa only [sub_add_cancel] using hrot_eq (t - φ) hne

theorem lintegral_E2_radial_comp_sub_one {Ψ : ℝ → ℝ≥0∞} (hΨ : Measurable Ψ)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg_m : Measurable g)
    (hg_rot : ∀ (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)), g (rotE2 φ x) = g x) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), Ψ (‖x‖ ^ 2 - 1) * g x =
      ENNReal.ofReal Real.pi *
        ∫⁻ v in Ioi (-1 : ℝ), Ψ v * g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0]) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have he_symm : ∀ x y : ℝ, e.symm (x, y) = WithLp.toLp 2 ![x, y] := fun x y ↦ by
    ext i; fin_cases i <;> rfl
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ Ψ (‖e.symm p‖ ^ 2 - 1) * g (e.symm p)
  have hF_m : Measurable F :=
    ((hΨ.comp ((continuous_norm.pow 2).sub continuous_const).measurable).mul hg_m).comp
      e.symm.measurable
  rw [(hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding
    (fun u ↦ Ψ (‖u‖ ^ 2 - 1) * g u)).symm, ← lintegral_comp_polarCoord_symm F,
    polarCoord_target, Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod]
  · dsimp only
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • F (polarCoord.symm (r, φ)) =
        ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal r * Ψ (r ^ 2 - 1) * g (WithLp.toLp 2 ![r, 0])) := by
      intro r (hr0 : 0 < r)
      have hpt : ∀ φ : ℝ,
          e.symm (polarCoord.symm (r, φ)) = rotE2 φ (WithLp.toLp 2 ![r, 0]) := by
        intro φ
        rw [polarCoord_symm_apply, he_symm]
        ext i; fin_cases i
        · simp [rotE2_apply_zero]; ring
        · simp [rotE2_apply_one]; ring
      have hnorm_pt : ∀ φ : ℝ, ‖rotE2 φ (WithLp.toLp 2 ![r, 0])‖ = r := by
        intro φ
        have hsq : ‖rotE2 φ (WithLp.toLp 2 ![r, 0])‖ ^ 2 = r ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [rotE2_apply_zero, rotE2_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, sub_zero, add_zero]
          linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
        nlinarith [norm_nonneg (rotE2 φ (WithLp.toLp 2 ![r, 0]))]
      have hF_eval : ∀ φ : ℝ,
          F (polarCoord.symm (r, φ)) = Ψ (r ^ 2 - 1) * g (WithLp.toLp 2 ![r, 0]) := fun φ ↦ by
        dsimp only [F]; rw [hpt, hnorm_pt, hg_rot]
      simp_rw [hF_eval]
      rw [setLIntegral_const, Real.volume_Ioo]
      simp only [smul_eq_mul]
      rw [sub_neg_eq_add, ← two_mul]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    let φv : ℝ → ℝ := fun v ↦ Real.sqrt (v + 1)
    have himg : φv '' Ioi (-1 : ℝ) = Ioi (0 : ℝ) := by
      ext r; simp only [mem_image, mem_Ioi, φv]
      refine ⟨fun ⟨v, hv, hvr⟩ ↦ hvr ▸ Real.sqrt_pos.mpr (by linarith),
        fun hr0 ↦ ⟨r ^ 2 - 1, by nlinarith, ?_⟩⟩
      rw [sub_add_cancel, Real.sqrt_sq hr0.le]
    have hinj : InjOn φv (Ioi (-1 : ℝ)) := fun v₁ hv₁ v₂ hv₂ hEq ↦ by
      have hsq : Real.sqrt (v₁ + 1) ^ 2 = Real.sqrt (v₂ + 1) ^ 2 := congr_arg (· ^ 2) hEq
      rw [Real.sq_sqrt (by linarith [show (-1 : ℝ) < v₁ from hv₁]),
        Real.sq_sqrt (by linarith [show (-1 : ℝ) < v₂ from hv₂])] at hsq
      linarith
    have hderiv : ∀ v ∈ Ioi (-1 : ℝ),
        HasDerivWithinAt φv ((2 * Real.sqrt (v + 1))⁻¹) (Ioi (-1 : ℝ)) v := by
      intro v (hv : -1 < v)
      simpa only [id_eq, one_div] using
        (((hasDerivAt_id v).add_const 1).sqrt (by simp; linarith)).hasDerivWithinAt
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
    have hsub_int :
        ∫⁻ v in Ioi (-1 : ℝ),
          ENNReal.ofReal |(2 * Real.sqrt (v + 1))⁻¹| *
            (ENNReal.ofReal (Real.sqrt (v + 1)) * Ψ (Real.sqrt (v + 1) ^ 2 - 1) *
              g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0])) =
        ENNReal.ofReal (1 / 2) *
          ∫⁻ v in Ioi (-1 : ℝ), Ψ v * g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0]) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : -1 < v) ↦ ?_
      have hsq : Real.sqrt (v + 1) ^ 2 - 1 = v := by
        rw [Real.sq_sqrt (by linarith)]; ring
      have hpos : 0 < Real.sqrt (v + 1) := Real.sqrt_pos.mpr (by linarith)
      rw [hsq, abs_of_pos (by positivity), ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        show (2 * Real.sqrt (v + 1))⁻¹ * Real.sqrt (v + 1) = 1 / 2 by field_simp, mul_assoc]
    rw [hsub_int, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  · refine ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hF_m.comp continuous_polarCoord_symm.measurable)).aemeasurable


end Papers.arxiv_2304_02345
