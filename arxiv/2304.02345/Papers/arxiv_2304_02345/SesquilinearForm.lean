module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.AsymptoticsRho
public import Papers.arxiv_2304_02345.ConvolutionKernel
public import Papers.arxiv_2304_02345.Defs
public import Papers.arxiv_2304_02345.FundamentalDomain
public import Papers.arxiv_2304_02345.OrthogonalDecomp
public import Papers.arxiv_2304_02345.TermIEstimate
public import Papers.arxiv_2304_02345.TermIIEstimate

/-!
# Radial Kernel Weight and Integral Sesquilinear Form `B(f, g)`

Formalization of the radial kernel weight `(r² - 1) ρ(r)`, the integral sesquilinear form
`sesquilinearBInt`, `L²((0, 2π)³)` periodic extension `extPeriod`, `L²`-integrability of the
three-fold pushforward kernel, and the `CubeL2` sesquilinear form `sesquilinearBLp` (Section 3.1)
of Lars Becker, *Sharp Fourier extension for functions with localized support on the circle*
(`arXiv:2304.02345`).

## Main declarations

- **Radial kernel weight and integral form `B(f, g)`**: `radialKernelWeight`,
  `abs_radialKernelWeight_le`, `measurable_radialKernelWeight`, `sesquilinearBInt`,
  `lintegral_cube2Pi3_eq_iterated`, `integrable_radialKernel_mul`,
  `triplePushforward_enorm_sq_lintegral_le`.
- **Periodic extension on `CubeL2` and pushforward integrability**: `extPeriod`,
  `measurable_extPeriod`, `isTwoPiPeriodic3_extPeriod`, `extPeriod_eq_on_cube2Pi3`,
  `memLp_extPeriod`, `lintegral_enorm_sq_extPeriod`, `integrable_triplePushforward_of_memLp2`,
  `integrable_triplePushforward_kernel_mul`, `triplePushforward_ae_add`,
  `triplePushforward_smul`.
- **Congruence, sesquilinearity, and `CubeL2` form**: `sesquilinearBInt_congr_left`,
  `sesquilinearBInt_congr_right`, `sesquilinearBInt_add_left`, `sesquilinearBInt_smul_left`,
  `sesquilinearBInt_add_right`, `sesquilinearBInt_smul_right`, `sesquilinearBLp`.

## Source correspondence

- Section 3.1 (lines 163–166): `radialKernelWeight`, `sesquilinearBInt`, `extPeriod`,
  `sesquilinearBLp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real InnerProductSpace ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2304_02345

/-! ### 1. Radial Kernel Weight `(r² - 1) ρ(r)` and Sesquilinear Form `B(f, g)` -/

/-- Radial kernel weight `(r ^ 2 - 1) * rhoFormula r` arising from integrating `(a(θ) - 1)` against
the three-fold circle convolution measure `σ * σ * σ`. -/
noncomputable def radialKernelWeight (r : ℝ) : ℝ :=
  (r ^ 2 - 1) * rhoFormula r

theorem radialKernelWeight_def (r : ℝ) :
    radialKernelWeight r = (r ^ 2 - 1) * rhoFormula r := rfl

/-- Uniform bound `|radialKernelWeight r| ≤ 500` for all `r : ℝ`. -/
theorem abs_radialKernelWeight_le (r : ℝ) : |radialKernelWeight r| ≤ 500 := by
  rw [radialKernelWeight_def]
  by_cases hr0 : 0 < r
  · by_cases hr3 : r < 3
    · by_cases hr1 : r = 1
      · subst hr1; norm_num
      · exact abs_sq_sub_one_mul_rhoFormula_le hr0 hr3 hr1
    · rw [rhoFormula_def]; split_ifs with h1
      · exact absurd h1.2.1 hr3
      · simp
  · rw [rhoFormula_def]; split_ifs with h1
    · exact absurd h1.1 hr0
    · simp

/-- Measurability of `radialKernelWeight`. -/
@[fun_prop]
theorem measurable_radialKernelWeight : Measurable radialKernelWeight := by
  have hrho_eq : rhoFormula = fun r : ℝ ↦
      if 0 < r ∧ r < 3 ∧ r ≠ 1 then
        (triplePushforwardENNReal (fun _ ↦ 1) (WithLp.toLp 2 ![r, 0])).toReal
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
      rw [h1, ENNReal.toReal_ofReal (rhoFormula_nonneg r)]
    · simp [rhoFormula_def, h]
  have hpt_meas : Measurable fun r : ℝ ↦
      (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_id
    · exact measurable_const
  have hrho_meas : Measurable rhoFormula := by
    rw [hrho_eq]
    refine Measurable.ite ?_ ((measurable_triplePushforwardENNReal measurable_const).comp
      hpt_meas).ennreal_toReal measurable_const
    exact (measurableSet_Ioi (a := (0 : ℝ))).inter
      ((measurableSet_Iio (a := (3 : ℝ))).inter (measurableSet_singleton (1 : ℝ)).compl)
  have heq : radialKernelWeight = fun r ↦ (r ^ 2 - 1) * rhoFormula r :=
    funext radialKernelWeight_def
  rw [heq]
  exact ((measurable_id.pow_const 2).sub measurable_const).mul hrho_meas

/-- Explicit integral formula for the sesquilinear form `B(f, g)` on `(0, 2π)³`:
`∫_{(0, 2π)³} (a(θ) - 1) f(θ) \overline{g(θ)} ρ(‖sumThree θ‖) dθ -
 ∫_{ℝ²} (‖x‖² - 1) (T f)(x) \overline{(T g)(-x)} dx`. -/
noncomputable def sesquilinearBInt (f g : (Fin 3 → ℝ) → ℂ) : ℂ :=
  (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * f θ * starRingEnd ℂ (g θ)) -
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward f x *
        starRingEnd ℂ (triplePushforward g (-x))

theorem sesquilinearBInt_def (f g : (Fin 3 → ℝ) → ℂ) :
    sesquilinearBInt f g =
      (∫ θ in cube2Pi3,
          (radialKernelWeight ‖sumThree θ‖ : ℂ) * f θ * starRingEnd ℂ (g θ)) -
        ∫ x : EuclideanSpace ℝ (Fin 2),
          ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward f x *
            starRingEnd ℂ (triplePushforward g (-x)) := rfl

private noncomputable def periodize3 (w : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) : ℂ :=
  w fun i ↦ toIocMod Real.two_pi_pos 0 (θ i)

private lemma measurable_periodize3 {w : (Fin 3 → ℝ) → ℂ} (hw : Measurable w) :
    Measurable (periodize3 w) := by
  have hdiv_meas : Measurable (toIocDiv Real.two_pi_pos 0) := by
    refine measurable_to_countable fun b ↦ ?_
    set n : ℤ := toIocDiv Real.two_pi_pos 0 b
    have hpre : toIocDiv Real.two_pi_pos 0 ⁻¹' ({n} : Set ℤ) =
        {x : ℝ | x - n • (2 * Real.pi) ∈ Ioc 0 (0 + 2 * Real.pi)} := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact toIocDiv_eq_iff Real.two_pi_pos
    rw [hpre]
    exact measurableSet_Ioc.preimage (measurable_id.sub_const _)
  have hmod_meas : Measurable (toIocMod Real.two_pi_pos 0) := by
    have heq : toIocMod Real.two_pi_pos 0 =
        fun b ↦ b - ((toIocDiv Real.two_pi_pos 0 b : ℤ) : ℝ) * (2 * Real.pi) :=
      funext fun b ↦ by
        rw [← zsmul_eq_mul, ← self_sub_toIocDiv_zsmul Real.two_pi_pos 0 b]
    rw [heq]
    exact measurable_id.sub
      (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp hdiv_meas).mul_const _)
  refine hw.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact hmod_meas.comp (measurable_pi_apply i)

private lemma periodize3_eq_on_cube2Pi3 (w : (Fin 3 → ℝ) → ℂ) {θ : Fin 3 → ℝ}
    (hθ : θ ∈ cube2Pi3) : periodize3 w θ = w θ := by
  dsimp only [periodize3]
  congr 1; ext i
  have hi : θ i ∈ Ioc 0 (0 + 2 * Real.pi) := by
    rw [zero_add]; exact hθ i trivial
  exact (toIocMod_eq_self Real.two_pi_pos).mpr hi

private lemma periodize3_isTwoPiPeriodic3 (w : (Fin 3 → ℝ) → ℂ) :
    IsTwoPiPeriodic3 (periodize3 w) := by
  intro θ i
  dsimp only [periodize3]
  congr 1; ext j
  by_cases hij : j = i
  · subst hij
    rw [Function.update_self, toIocMod_add_right]
  · rw [Function.update_of_ne hij]

private lemma periodize3_eq_self_of_isTwoPiPeriodic3 {u : (Fin 3 → ℝ) → ℂ}
    (hu : IsTwoPiPeriodic3 u) (θ : Fin 3 → ℝ) : periodize3 u θ = u θ := by
  have hshift : ∀ (ψ : Fin 3 → ℝ) (i : Fin 3) (k : ℤ),
      u (Function.update ψ i (ψ i + k • (2 * Real.pi))) = u ψ := by
    intro ψ i k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hstep := hu (Function.update ψ i (ψ i + (n : ℤ) • (2 * Real.pi))) i
      rw [show Function.update (Function.update ψ i (ψ i + (n : ℤ) • (2 * Real.pi))) i
          (Function.update ψ i (ψ i + (n : ℤ) • (2 * Real.pi)) i + 2 * Real.pi) =
          Function.update ψ i (ψ i + ((n : ℤ) + 1) • (2 * Real.pi)) by
        rw [Function.update_self, Function.update_idem]; congr 1
        rw [add_zsmul, one_zsmul, add_assoc]] at hstep
      exact hstep.trans ih
    | pred n ih =>
      have hstep := hu (Function.update ψ i (ψ i + (-(n : ℤ) - 1) • (2 * Real.pi))) i
      rw [show Function.update
          (Function.update ψ i (ψ i + (-(n : ℤ) - 1) • (2 * Real.pi))) i
          (Function.update ψ i (ψ i + (-(n : ℤ) - 1) • (2 * Real.pi)) i + 2 * Real.pi) =
          Function.update ψ i (ψ i + (-(n : ℤ)) • (2 * Real.pi)) by
        rw [Function.update_self, Function.update_idem]; congr 1
        rw [sub_zsmul, one_zsmul]; ring] at hstep
      exact hstep.symm.trans ih
  dsimp only [periodize3]
  let m₀ := toIocMod Real.two_pi_pos 0 (θ 0)
  let m₁ := toIocMod Real.two_pi_pos 0 (θ 1)
  let m₂ := toIocMod Real.two_pi_pos 0 (θ 2)
  let k₀ := toIocDiv Real.two_pi_pos 0 (θ 0)
  let k₁ := toIocDiv Real.two_pi_pos 0 (θ 1)
  let k₂ := toIocDiv Real.two_pi_pos 0 (θ 2)
  have hk₀ : m₀ + k₀ • (2 * Real.pi) = θ 0 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (θ 0)
  have hk₁ : m₁ + k₁ • (2 * Real.pi) = θ 1 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (θ 1)
  have hk₂ : m₂ + k₂ • (2 * Real.pi) = θ 2 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (θ 2)
  let m : Fin 3 → ℝ := fun i ↦ toIocMod Real.two_pi_pos 0 (θ i)
  let m' := Function.update m 0 (m 0 + k₀ • (2 * Real.pi))
  let m'' := Function.update m' 1 (m' 1 + k₁ • (2 * Real.pi))
  let m''' := Function.update m'' 2 (m'' 2 + k₂ • (2 * Real.pi))
  have heq : θ = m''' := by
    ext i; fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, m''', m'', m', m]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self]
      exact hk₀.symm
    · dsimp only [Fin.mk_one, Fin.isValue, m''', m'', m', m]
      rw [Function.update_of_ne (by decide), Function.update_self]
      exact hk₁.symm
    · dsimp only [Fin.reduceFinMk, Fin.isValue, m''', m'', m', m]
      rw [Function.update_self]
      exact hk₂.symm
  conv_rhs => rw [heq]
  exact ((hshift m'' 2 k₂).trans ((hshift m' 1 k₁).trans (hshift m 0 k₀))).symm

theorem lintegral_cube2Pi3_eq_iterated {G : (Fin 3 → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ θ in cube2Pi3, G θ =
      ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
        ∫⁻ t₃ in Ioo 0 (2 * Real.pi), G ![t₁, t₂, t₃] := by
  rw [← setLIntegral_congr cube2Pi3_ae_eq_Ioo]
  let S : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Ioo 0 (2 * Real.pi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [← lintegral_indicator hS_meas]
  have hmp0 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  rw [← hmp0.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding
    (S.indicator G), Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  have hmp1 := (volume_preserving_finTwoArrow ℝ).symm
  have hinner1 : ∀ t₁ : ℝ,
      ∫⁻ x : Fin 2 → ℝ, S.indicator G
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (t₁, x)) =
        (Ioo 0 (2 * Real.pi)).indicator (fun a ↦
          ∫⁻ t₂ in Ioo 0 (2 * Real.pi), ∫⁻ t₃ in Ioo 0 (2 * Real.pi), G ![a, t₂, t₃]) t₁ := by
    intro t₁
    rw [← hmp1.lintegral_comp_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
      (fun x ↦ S.indicator G
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (t₁, x))),
      Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    have hpt : ∀ t₂ t₃ : ℝ,
        S.indicator G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
          (t₁, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (t₂, t₃))) =
        (Ioo 0 (2 * Real.pi)).indicator (fun a ↦ (Ioo 0 (2 * Real.pi)).indicator
          (fun b ↦ (Ioo 0 (2 * Real.pi)).indicator (fun c ↦ G ![a, b, c]) t₃) t₂) t₁ := by
      intro t₂ t₃
      have hvec : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
          (t₁, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (t₂, t₃)) = ![t₁, t₂, t₃] := by
        ext i; fin_cases i <;> rfl
      rw [hvec]
      by_cases h1 : t₁ ∈ Ioo 0 (2 * Real.pi)
      · by_cases h2 : t₂ ∈ Ioo 0 (2 * Real.pi)
        · by_cases h3 : t₃ ∈ Ioo 0 (2 * Real.pi)
          · have hm : ![t₁, t₂, t₃] ∈ S := by
              intro i _; fin_cases i <;> simp [h1, h2, h3]
            simp [hm, h1, h2, h3]
          · have hnm : ![t₁, t₂, t₃] ∉ S := fun h ↦ h3 (h 2 trivial)
            simp [hnm, h3]
        · have hnm : ![t₁, t₂, t₃] ∉ S := fun h ↦ h2 (h 1 trivial)
          simp [hnm, h2]
      · have hnm : ![t₁, t₂, t₃] ∉ S := fun h ↦ h1 (h 0 trivial)
        simp [hnm, h1]
    simp_rw [hpt]
    by_cases h1 : t₁ ∈ Ioo 0 (2 * Real.pi)
    · simp only [indicator_of_mem h1]
      conv_rhs => rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t₂ ↦ ?_
      by_cases h2 : t₂ ∈ Ioo 0 (2 * Real.pi)
      · simp only [indicator_of_mem h2, lintegral_indicator measurableSet_Ioo]
      · simp [indicator_of_notMem h2]
    · simp [indicator_of_notMem h1]
  simp_rw [hinner1, lintegral_indicator measurableSet_Ioo]

theorem integrable_radialKernel_mul {u v : (Fin 3 → ℝ) → ℂ}
    (hu : MemLp u 2 (volume.restrict cube2Pi3)) (hv : MemLp v 2 (volume.restrict cube2Pi3)) :
    IntegrableOn (fun θ ↦ (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ (v θ))
      cube2Pi3 := by
  have huv : IntegrableOn (fun θ ↦ u θ * starRingEnd ℂ (v θ)) cube2Pi3 := by
    have hconj : MemLp (fun θ ↦ starRingEnd ℂ (v θ)) 2 (volume.restrict cube2Pi3) := hv.star
    have hmul : Integrable (fun θ ↦ u θ * starRingEnd ℂ (v θ)) (volume.restrict cube2Pi3) :=
      hu.integrable_mul hconj
    rw [IntegrableOn]
    simpa [mul_comm] using hmul
  have hsum_meas : Measurable sumThree := by
    have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
      funext sumThree_def
    rw [heq]
    exact (((continuous_circlePoint.comp (continuous_apply 0)).add
      (continuous_circlePoint.comp (continuous_apply 1))).add
      (continuous_circlePoint.comp (continuous_apply 2))).measurable
  refine (huv.norm.const_mul 500).mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp
      (measurable_radialKernelWeight.comp hsum_meas.norm)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable).mul hv.aestronglyMeasurable.star
  · filter_upwards with θ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_radialKernelWeight_le _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem triplePushforward_enorm_sq_lintegral_le {w : (Fin 3 → ℝ) → ℂ}
    (hw_meas : Measurable w) (hw_per : IsTwoPiPeriodic3 w) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward w x‖ₑ ^ 2 ≤
      500 * ∫⁻ θ in cube2Pi3, ‖w θ‖ₑ ^ 2 := by
  calc
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward w x‖ₑ ^ 2
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal |‖x‖ ^ 2 - 1| *
            (triplePushforwardENNReal (fun θ ↦ ‖w θ‖ₑ ^ 2) x *
              triplePushforwardENNReal (fun _ ↦ 1) x) := by
        refine lintegral_mono fun x ↦ ?_
        exact mul_le_mul_of_nonneg_left (enorm_sq_triplePushforward_le hw_meas x) zero_le
    _ = ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          (ENNReal.ofReal |‖x‖ ^ 2 - 1| *
            ENNReal.ofReal (rhoFormula ‖x‖)) *
            triplePushforwardENNReal (fun θ ↦ ‖w θ‖ₑ ^ 2) x := by
        refine lintegral_congr_ae ?_
        filter_upwards [triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hx
        rw [hx]; ring
    _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          500 * triplePushforwardENNReal (fun θ ↦ ‖w θ‖ₑ ^ 2) x := by
        refine lintegral_mono fun x ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_of_nonneg (rhoFormula_nonneg ‖x‖),
          ← abs_mul, ← radialKernelWeight_def]
        exact (ENNReal.ofReal_le_ofReal (abs_radialKernelWeight_le ‖x‖)).trans_eq
          (by norm_num)
    _ = 500 * ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          triplePushforwardENNReal (fun θ ↦ ‖w θ‖ₑ ^ 2) x :=
        lintegral_const_mul 500 (measurable_triplePushforwardENNReal (hw_meas.eNorm.pow_const 2))
    _ = 500 * ∫⁻ θ in cube2Pi3, ‖w θ‖ₑ ^ 2 := by
        congr 1
        have h1 := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞))
          measurable_const (hw_meas.eNorm.pow_const 2) (fun θ i ↦ by simp [hw_per θ i])
        simp only [one_mul] at h1
        rw [h1, ← lintegral_cube2Pi3_eq_iterated (hw_meas.eNorm.pow_const 2)]

/-! ### 2. Sesquilinear Form `B(f, g)`, Quadratic Form `Q(f)`, and Conjecture 1 -/

/-- Canonical coordinatewise `2π`-periodic extension of `U : CubeL2` to `Fin 3 → ℝ`. -/
noncomputable def extPeriod (U : CubeL2) : (Fin 3 → ℝ) → ℂ :=
  fun θ ↦ (U : (Fin 3 → ℝ) → ℂ) fun i ↦ toIocMod Real.two_pi_pos 0 (θ i)

theorem measurable_extPeriod (U : CubeL2) : Measurable (extPeriod U) :=
  measurable_periodize3 (Lp.stronglyMeasurable U).measurable

theorem isTwoPiPeriodic3_extPeriod (U : CubeL2) : IsTwoPiPeriodic3 (extPeriod U) :=
  periodize3_isTwoPiPeriodic3 _

theorem extPeriod_eq_on_cube2Pi3 (U : CubeL2) {θ : Fin 3 → ℝ} (hθ : θ ∈ cube2Pi3) :
    extPeriod U θ = (U : (Fin 3 → ℝ) → ℂ) θ :=
  periodize3_eq_on_cube2Pi3 _ hθ

theorem memLp_extPeriod (U : CubeL2) : MemLp (extPeriod U) 2 (volume.restrict cube2Pi3) := by
  refine (Lp.memLp U).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_cube2Pi3] with θ hθ
  exact (extPeriod_eq_on_cube2Pi3 U hθ).symm

theorem lintegral_enorm_sq_extPeriod (U : CubeL2) :
    ∫⁻ θ in cube2Pi3, ‖extPeriod U θ‖ₑ ^ 2 = ENNReal.ofReal (‖U‖ ^ 2) := by
  have hcongr : ∫⁻ θ in cube2Pi3, ‖extPeriod U θ‖ₑ ^ 2 =
      ∫⁻ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ₑ ^ 2 := by
    refine setLIntegral_congr_fun measurableSet_cube2Pi3 fun θ hθ ↦ ?_
    rw [extPeriod_eq_on_cube2Pi3 U hθ]
  have hfin : ∫⁻ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ₑ ^ 2 < ⊤ := by
    have hlt := (Lp.memLp U).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top] at hlt
    · simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlt
    · exact Lp.aestronglyMeasurable U
  have hnorm_sq : ‖U‖ ^ 2 = ∫ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2 := by
    have h := congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) U U)
    rw [← integral_re (L2.integrable_inner U U)] at h
    simp only [← norm_sq_eq_re_inner] at h
    exact h
  have htoReal : (∫⁻ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ₑ ^ 2).toReal = ‖U‖ ^ 2 := by
    have hae_m : AEMeasurable (fun θ : Fin 3 → ℝ ↦ ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ₑ ^ (2 : ℕ))
        (volume.restrict cube2Pi3) := (Lp.aestronglyMeasurable U).eNorm.pow_const 2
    rw [hnorm_sq, ← integral_toReal hae_m (ae_lt_top' hae_m hfin.ne)]
    refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ ?_
    rw [ENNReal.toReal_pow, toReal_eNorm]
  rw [hcongr, ← htoReal, ENNReal.ofReal_toReal hfin.ne]

theorem integrable_triplePushforward_of_memLp2 {w : (Fin 3 → ℝ) → ℂ}
    (hw_meas : Measurable w) (hw_per : IsTwoPiPeriodic3 w)
    (hw_L2 : MemLp w 2 (volume.restrict cube2Pi3)) :
    AEStronglyMeasurable (triplePushforward w) ∧
      Integrable (triplePushforward w) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), triplePushforward w x = ∫ θ in cube2Pi3, w θ := by
  have hcube_fin : Fact (volume (cube2Pi3) < ⊤) := ⟨by
    rw [cube2Pi3_def, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by
      rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
  have hw_L1 : MemLp w 1 (volume.restrict cube2Pi3) := hw_L2.mono_exponent one_le_two
  have hiter_fin : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) →
      (∀ θ, P θ ≤ ‖w θ‖) →
      ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
        ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (P ![t₁, t₂, t₃]) < ⊤ := by
    intro P hP_meas hP_nn hP_le
    rw [← lintegral_cube2Pi3_eq_iterated hP_meas.ennreal_ofReal]
    have h1_lt : ∫⁻ θ in cube2Pi3, ‖w θ‖ₑ < ⊤ := by
      have h := hw_L1.eLpNorm_lt_top
      rwa [eLpNorm_one_eq_lintegral_eNorm hw_L1.aestronglyMeasurable] at h
    refine (lintegral_mono fun θ ↦ ?_).trans_lt h1_lt
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hP_le θ)
  let P₁ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max ((w θ).re) 0
  let P₂ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max (-(w θ).re) 0
  let P₃ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max ((w θ).im) 0
  let P₄ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max (-(w θ).im) 0
  have hP₁_m : Measurable P₁ := (Complex.measurable_re.comp hw_meas).max measurable_const
  have hP₂_m : Measurable P₂ := (Complex.measurable_re.comp hw_meas).neg.max measurable_const
  have hP₃_m : Measurable P₃ := (Complex.measurable_im.comp hw_meas).max measurable_const
  have hP₄_m : Measurable P₄ := (Complex.measurable_im.comp hw_meas).neg.max measurable_const
  have h1 := integrable_triplePushforward_of_nonneg hP₁_m (fun θ ↦ le_max_right _ _)
    (fun θ i ↦ by simp [P₁, hw_per θ i])
    (hiter_fin P₁ hP₁_m (fun θ ↦ le_max_right _ _) fun θ ↦
      max_le ((Complex.abs_re_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _))
  have h2 := integrable_triplePushforward_of_nonneg hP₂_m (fun θ ↦ le_max_right _ _)
    (fun θ i ↦ by simp [P₂, hw_per θ i])
    (hiter_fin P₂ hP₂_m (fun θ ↦ le_max_right _ _) fun θ ↦
      max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm (w θ))) (norm_nonneg _))
  have h3 := integrable_triplePushforward_of_nonneg hP₃_m (fun θ ↦ le_max_right _ _)
    (fun θ i ↦ by simp [P₃, hw_per θ i])
    (hiter_fin P₃ hP₃_m (fun θ ↦ le_max_right _ _) fun θ ↦
      max_le ((Complex.abs_im_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _))
  have h4 := integrable_triplePushforward_of_nonneg hP₄_m (fun θ ↦ le_max_right _ _)
    (fun θ i ↦ by simp [P₄, hw_per θ i])
    (hiter_fin P₄ hP₄_m (fun θ ↦ le_max_right _ _) fun θ ↦
      max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm (w θ))) (norm_nonneg _))
  have hsplit : ∀ θ, w θ =
      (P₁ θ : ℂ) - (P₂ θ : ℂ) + Complex.I * ((P₃ θ : ℂ) - (P₄ θ : ℂ)) := by
    intro θ
    apply Complex.ext
    · rcases le_total 0 (w θ).re with hre | hre
      · simp [P₁, P₂, P₃, P₄, max_eq_left hre, max_eq_right (neg_nonpos.mpr hre)]
      · simp [P₁, P₂, P₃, P₄, max_eq_right hre, max_eq_left (neg_nonneg.mpr hre)]
    · rcases le_total 0 (w θ).im with him | him
      · simp [P₁, P₂, P₃, P₄, max_eq_left him, max_eq_right (neg_nonpos.mpr him)]
      · simp [P₁, P₂, P₃, P₄, max_eq_right him, max_eq_left (neg_nonneg.mpr him)]
  have hfin_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal (P₁ θ)) x < ⊤ ∧
      triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal (P₂ θ)) x < ⊤ ∧
      triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal (P₃ θ)) x < ⊤ ∧
      triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal (P₄ θ)) x < ⊤ := by
    have hae_k : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) →
        (∀ θ, P θ ≤ ‖w θ‖) →
        (∀ θ i, P (Function.update θ i (θ i + 2 * Real.pi)) = P θ) →
        ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
          triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal (P θ)) x < ⊤ := by
      intro P hPm hPnn hP_le hP_per
      refine ae_lt_top (measurable_triplePushforwardENNReal hPm.ennreal_ofReal) ?_
      have htot := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞))
        measurable_const hPm.ennreal_ofReal (fun θ i ↦ by simp [hP_per θ i])
      simp only [one_mul] at htot
      rw [htot]
      exact (hiter_fin P hPm hPnn hP_le).ne
    exact (hae_k P₁ hP₁_m (fun θ ↦ le_max_right _ _) (fun θ ↦
        max_le ((Complex.abs_re_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _))
        (fun θ i ↦ by simp [P₁, hw_per θ i])).and
      ((hae_k P₂ hP₂_m (fun θ ↦ le_max_right _ _) (fun θ ↦
        max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm (w θ))) (norm_nonneg _))
        (fun θ i ↦ by simp [P₂, hw_per θ i])).and
      ((hae_k P₃ hP₃_m (fun θ ↦ le_max_right _ _) (fun θ ↦
        max_le ((Complex.abs_im_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _))
        (fun θ i ↦ by simp [P₃, hw_per θ i])).and
      (hae_k P₄ hP₄_m (fun θ ↦ le_max_right _ _) (fun θ ↦
        max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm (w θ))) (norm_nonneg _))
        (fun θ i ↦ by simp [P₄, hw_per θ i]))))
  have hvec3_m : ∀ {α : Type} [MeasurableSpace α] {a b c : α → ℝ},
      Measurable a → Measurable b → Measurable c → Measurable (fun x ↦ ![a x, b x, c x]) := by
    intro α _ a b c ha hb hc
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hT_ae : triplePushforward w =ᵐ[volume]
      fun x ↦ triplePushforward (fun θ ↦ (P₁ θ : ℂ)) x -
        triplePushforward (fun θ ↦ (P₂ θ : ℂ)) x +
        Complex.I * (triplePushforward (fun θ ↦ (P₃ θ : ℂ)) x -
          triplePushforward (fun θ ↦ (P₄ θ : ℂ)) x) := by
    filter_upwards [hfin_ae] with x ⟨hf1, hf2, hf3, hf4⟩
    have hint_k : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) →
        triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal (P θ)) x < ⊤ →
        IntegrableOn (fun t : ℝ ↦
          if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (((P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
                (P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
              ((twoCircleJacobian y)⁻¹ : ℝ))
          else 0) (Ioo 0 (2 * Real.pi)) := by
      intro P hPm hPnn hfinP
      refine ⟨?_, ?_⟩
      · have hy : Measurable fun t : ℝ ↦ x - circlePoint t :=
          (continuous_const.sub continuous_circlePoint).measurable
        have hjac_inv : Measurable fun t : ℝ ↦ (twoCircleJacobian (x - circlePoint t))⁻¹ :=
          Measurable.inv (measurable_twoCircleJacobian.comp hy)
        have hjac_c : Measurable fun t : ℝ ↦
            (((twoCircleJacobian (x - circlePoint t))⁻¹ : ℝ) : ℂ) :=
          Complex.measurable_ofReal.comp hjac_inv
        refine (Measurable.ite (measurableSet_lt hy.norm measurable_const)
          ?_ measurable_const).aestronglyMeasurable
        exact ((Complex.measurable_ofReal.comp (hPm.comp (hvec3_m
          (measurable_twoCircleAngleMinus.comp hy) (measurable_twoCircleAnglePlus.comp hy)
          measurable_id))).add
          (Complex.measurable_ofReal.comp (hPm.comp (hvec3_m
            (measurable_twoCircleAnglePlus.comp hy) (measurable_twoCircleAngleMinus.comp hy)
            measurable_id)))).mul hjac_c
      · rw [hasFiniteIntegral_iff_eNorm]
        refine (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_).trans_lt hfinP
        dsimp only; split_ifs with hlt
        · set y := x - circlePoint t
          have hj_nn : 0 ≤ (twoCircleJacobian y)⁻¹ := by
            rw [twoCircleJacobian_def]
            exact inv_nonneg.mpr (mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two)
              (Real.sqrt_nonneg _))
          rw [eNorm_mul, ← ofReal_norm (((twoCircleJacobian y)⁻¹ : ℝ) : ℂ),
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj_nn]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          refine (eNorm_add_le _ _).trans ?_
          rw [← ofReal_norm (P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ),
            ← ofReal_norm (P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ),
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hPnn _), abs_of_nonneg (hPnn _)]
        · simp
    have hi1 := hint_k P₁ hP₁_m (fun θ ↦ le_max_right _ _) hf1
    have hi2 := hint_k P₂ hP₂_m (fun θ ↦ le_max_right _ _) hf2
    have hi3 := hint_k P₃ hP₃_m (fun θ ↦ le_max_right _ _) hf3
    have hi4 := hint_k P₄ hP₄_m (fun θ ↦ le_max_right _ _) hf4
    have hlin : (∫ t in Ioo 0 (2 * Real.pi),
        ((if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (((P₁ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
              (P₁ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
            ((twoCircleJacobian y)⁻¹ : ℝ))
        else 0) -
        (if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (((P₂ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
              (P₂ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
            ((twoCircleJacobian y)⁻¹ : ℝ))
        else 0)) +
        Complex.I * ((if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (((P₃ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
              (P₃ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
            ((twoCircleJacobian y)⁻¹ : ℝ))
        else 0) -
        (if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (((P₄ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
              (P₄ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
            ((twoCircleJacobian y)⁻¹ : ℝ))
        else 0))) =
        (triplePushforward (fun θ ↦ (P₁ θ : ℂ)) x - triplePushforward (fun θ ↦ (P₂ θ : ℂ)) x) +
          Complex.I *
            (triplePushforward (fun θ ↦ (P₃ θ : ℂ)) x -
              triplePushforward (fun θ ↦ (P₄ θ : ℂ)) x) := by
      have hi12 : IntegrableOn (fun t ↦
          (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (((P₁ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
                (P₁ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
              ((twoCircleJacobian y)⁻¹ : ℝ))
          else 0) -
          (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (((P₂ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
                (P₂ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
              ((twoCircleJacobian y)⁻¹ : ℝ))
          else 0)) (Ioo 0 (2 * Real.pi)) := hi1.sub hi2
      have hi34 : IntegrableOn (fun t ↦
          (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (((P₃ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
                (P₃ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
              ((twoCircleJacobian y)⁻¹ : ℝ))
          else 0) -
          (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (((P₄ ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
                (P₄ ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
              ((twoCircleJacobian y)⁻¹ : ℝ))
          else 0)) (Ioo 0 (2 * Real.pi)) := hi3.sub hi4
      rw [integral_add hi12 (hi34.const_mul Complex.I),
        integral_sub hi1 hi2, integral_const_mul, integral_sub hi3 hi4,
        triplePushforward_def, triplePushforward_def, triplePushforward_def,
        triplePushforward_def]
    rw [triplePushforward_def, ← hlin]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only; split_ifs with hlt
    · set y := x - circlePoint t
      rw [hsplit ![twoCircleAngleMinus y, twoCircleAnglePlus y, t],
        hsplit ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]]
      ring
    · simp
  have h12 : Integrable (fun x ↦
      triplePushforward (fun θ ↦ (P₁ θ : ℂ)) x - triplePushforward (fun θ ↦ (P₂ θ : ℂ)) x) :=
    h1.2.1.sub h2.2.1
  have h34 : Integrable (fun x ↦
      triplePushforward (fun θ ↦ (P₃ θ : ℂ)) x - triplePushforward (fun θ ↦ (P₄ θ : ℂ)) x) :=
    h3.2.1.sub h4.2.1
  have hint_rhs : Integrable (fun x ↦
      (triplePushforward (fun θ ↦ (P₁ θ : ℂ)) x -
        triplePushforward (fun θ ↦ (P₂ θ : ℂ)) x) +
        Complex.I * (triplePushforward (fun θ ↦ (P₃ θ : ℂ)) x -
          triplePushforward (fun θ ↦ (P₄ θ : ℂ)) x)) :=
    h12.add (h34.const_mul Complex.I)
  refine ⟨hint_rhs.aestronglyMeasurable.congr hT_ae.symm, hint_rhs.congr hT_ae.symm, ?_⟩
  rw [integral_congr_ae hT_ae,
    integral_add h12 (h34.const_mul Complex.I),
    integral_sub h1.2.1 h2.2.1, integral_const_mul, integral_sub h3.2.1 h4.2.1,
    h1.2.2, h2.2.2, h3.2.2, h4.2.2]
  have hP_int_of : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) →
      (∀ θ, P θ ≤ ‖w θ‖) → IntegrableOn (fun θ ↦ (P θ : ℂ)) cube2Pi3 := by
    intro P hPm hPnn hP_le
    refine (hw_L1.integrable le_rfl).norm.mono'
      (Complex.measurable_ofReal.comp hPm).aestronglyMeasurable ?_
    filter_upwards with θ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hPnn θ)]
    exact hP_le θ
  have hiter_c : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) →
      (∀ θ, P θ ≤ ‖w θ‖) →
      (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
        ∫ t₃ in Ioo 0 (2 * Real.pi), (P ![t₁, t₂, t₃] : ℂ)) =
      ∫ θ in cube2Pi3, (P θ : ℂ) := by
    intro P hPm hPnn hP_le
    have hP_int := hP_int_of P hPm hPnn hP_le
    let S : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Ioo 0 (2 * Real.pi)
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hP_intS : IntegrableOn (fun θ ↦ (P θ : ℂ)) S := by
      rw [IntegrableOn, ← Measure.restrict_congr_set cube2Pi3_ae_eq_Ioo.symm]
      exact hP_int
    have hS_int : Integrable (S.indicator (fun θ ↦ (P θ : ℂ))) :=
      (integrable_indicator_iff hS_meas).mpr hP_intS
    rw [← setIntegral_congr_set cube2Pi3_ae_eq_Ioo, ← integral_indicator hS_meas]
    have hmp0 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
    have hint0 : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦
        S.indicator (fun θ ↦ (P θ : ℂ))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm p)) :=
      (hmp0.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding).mpr hS_int
    rw [← hmp0.integral_comp' (S.indicator fun θ ↦ (P θ : ℂ)),
      Measure.volume_eq_prod, integral_prod _ hint0, ← integral_indicator measurableSet_Ioo]
    have hmp1 := (volume_preserving_finTwoArrow ℝ).symm
    refine integral_congr_ae ?_
    filter_upwards [hint0.prod_right_ae] with t₁ ht₁
    by_cases h1t : t₁ ∈ Ioo 0 (2 * Real.pi)
    · simp only [indicator_of_mem h1t]
      have hint1 : Integrable (fun q : ℝ × ℝ ↦
          S.indicator (fun θ ↦ (P θ : ℂ))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
              (t₁, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q))) :=
        (hmp1.integrable_comp_emb
          (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding).mpr ht₁
      rw [← hmp1.integral_comp'
          (fun x ↦ S.indicator (fun θ ↦ (P θ : ℂ))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (t₁, x))),
        Measure.volume_eq_prod, integral_prod _ hint1, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hint1.prod_right_ae] with t₂ ht₂
      by_cases h2t : t₂ ∈ Ioo 0 (2 * Real.pi)
      · simp only [indicator_of_mem h2t, ← integral_indicator measurableSet_Ioo]
        congr 1; ext t₃
        have hvec : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
            (t₁, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (t₂, t₃)) = ![t₁, t₂, t₃] := by
          ext i; fin_cases i <;> rfl
        rw [hvec]
        by_cases h3t : t₃ ∈ Ioo 0 (2 * Real.pi)
        · have hm : ![t₁, t₂, t₃] ∈ S := fun i _ ↦ by fin_cases i <;> simp [h1t, h2t, h3t]
          simp [hm, h3t]
        · have hnm : ![t₁, t₂, t₃] ∉ S := fun h ↦ h3t (h 2 trivial)
          simp [hnm, h3t]
      · simp only [indicator_of_notMem h2t]
        have hzero : (fun t₃ : ℝ ↦
            S.indicator (fun θ ↦ (P θ : ℂ))
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
                (t₁, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (t₂, t₃)))) = 0 := by
          ext t₃
          have hvec : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
              (t₁, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (t₂, t₃)) = ![t₁, t₂, t₃] := by
            ext i; fin_cases i <;> rfl
          rw [hvec]
          have hnm : ![t₁, t₂, t₃] ∉ S := fun h ↦ h2t (h 1 trivial)
          simp [hnm]
        rw [hzero]; simp
    · simp only [indicator_of_notMem h1t]
      have hzero : (fun x : Fin 2 → ℝ ↦
          S.indicator (fun θ ↦ (P θ : ℂ))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (t₁, x))) = 0 := by
        ext x
        have hvec : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (t₁, x) =
            ![t₁, x 0, x 1] := by
          ext i; fin_cases i <;> rfl
        rw [hvec]
        have hnm : ![t₁, x 0, x 1] ∉ S := fun h ↦ h1t (h 0 trivial)
        simp [hnm]
      rw [hzero]; simp
  have hP₁_int := hP_int_of P₁ hP₁_m (fun θ ↦ le_max_right _ _) (fun θ ↦
    max_le ((Complex.abs_re_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _))
  have hP₂_int := hP_int_of P₂ hP₂_m (fun θ ↦ le_max_right _ _) (fun θ ↦
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm (w θ))) (norm_nonneg _))
  have hP₃_int := hP_int_of P₃ hP₃_m (fun θ ↦ le_max_right _ _) (fun θ ↦
    max_le ((Complex.abs_im_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _))
  have hP₄_int := hP_int_of P₄ hP₄_m (fun θ ↦ le_max_right _ _) (fun θ ↦
    max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm (w θ))) (norm_nonneg _))
  have hadd1234 : (∫ a in cube2Pi3, ((P₁ a : ℂ) - P₂ a) + Complex.I * ((P₃ a : ℂ) - P₄ a)) =
      (∫ a in cube2Pi3, ((P₁ a : ℂ) - P₂ a)) +
        ∫ a in cube2Pi3, Complex.I * ((P₃ a : ℂ) - P₄ a) :=
    integral_add (hP₁_int.sub hP₂_int) ((hP₃_int.sub hP₄_int).const_mul Complex.I)
  rw [hiter_c P₁ hP₁_m (fun θ ↦ le_max_right _ _) (fun θ ↦
      max_le ((Complex.abs_re_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _)),
    hiter_c P₂ hP₂_m (fun θ ↦ le_max_right _ _) (fun θ ↦
      max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm (w θ))) (norm_nonneg _)),
    hiter_c P₃ hP₃_m (fun θ ↦ le_max_right _ _) (fun θ ↦
      max_le ((Complex.abs_im_le_norm (w θ)).trans' (le_abs_self _)) (norm_nonneg _)),
    hiter_c P₄ hP₄_m (fun θ ↦ le_max_right _ _) (fun θ ↦
      max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm (w θ))) (norm_nonneg _)),
    ← integral_sub hP₃_int hP₄_int, ← integral_const_mul Complex.I,
    ← integral_sub hP₁_int hP₂_int, ← hadd1234]
  refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ (hsplit θ).symm

theorem integrable_triplePushforward_kernel_mul {u v : (Fin 3 → ℝ) → ℂ}
    (hu_meas : Measurable u) (hu_per : IsTwoPiPeriodic3 u)
    (hu_L2 : MemLp u 2 (volume.restrict cube2Pi3))
    (hv_meas : Measurable v) (hv_per : IsTwoPiPeriodic3 v)
    (hv_L2 : MemLp v 2 (volume.restrict cube2Pi3)) :
    Integrable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
        starRingEnd ℂ (triplePushforward v (-x)) := by
  have hu_int := integrable_triplePushforward_of_memLp2 hu_meas hu_per hu_L2
  have hv_int := integrable_triplePushforward_of_memLp2 hv_meas hv_per hv_L2
  have hv_neg_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ triplePushforward v (-x)) :=
    hv_int.1.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hw_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 - 1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_norm.pow 2).sub continuous_const)).aestronglyMeasurable
  refine ⟨(hw_m.mul hu_int.1).mul hv_neg_m.star, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hmu : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward u x‖ₑ ^ 2) :=
    ((ENNReal.measurable_ofReal.comp (continuous_abs.comp
      ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
      (hu_int.1.aemeasurable.eNorm.pow_const 2))
  have hmv : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward v (-x)‖ₑ ^ 2) :=
    ((ENNReal.measurable_ofReal.comp (continuous_abs.comp
      ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
      (hv_neg_m.aemeasurable.eNorm.pow_const 2))
  have hfin_u : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward u x‖ₑ ^ 2 < ⊤ := by
    refine (triplePushforward_enorm_sq_lintegral_le hu_meas hu_per).trans_lt ?_
    have hlt := hu_L2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top] at hlt
    · have h2 : ∫⁻ θ in cube2Pi3, ‖u θ‖ₑ ^ 2 < ⊤ := by
        simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlt
      exact ENNReal.mul_lt_top (by norm_num) h2
    · exact hu_L2.aestronglyMeasurable
  have hfin_v : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward v (-x)‖ₑ ^ 2 < ⊤ := by
    have hmu_v : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward v x‖ₑ ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (continuous_abs.comp
        ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
        (hv_int.1.aemeasurable.eNorm.pow_const 2))
    have hneg := (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).lintegral_comp' hmu_v
    have hsimp : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal |‖-x‖ ^ 2 - 1| * ‖triplePushforward v (-x)‖ₑ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward v (-x)‖ₑ ^ 2 := by
      ext x; simp
    rw [hsimp] at hneg
    rw [hneg]
    refine (triplePushforward_enorm_sq_lintegral_le hv_meas hv_per).trans_lt ?_
    have hlt := hv_L2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top] at hlt
    · have h2 : ∫⁻ θ in cube2Pi3, ‖v θ‖ₑ ^ 2 < ⊤ := by
        simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlt
      exact ENNReal.mul_lt_top (by norm_num) h2
    · exact hv_L2.aestronglyMeasurable
  calc
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ‖((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
          starRingEnd ℂ (triplePushforward v (-x))‖ₑ
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          (ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward u x‖ₑ ^ 2 +
            ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward v (-x)‖ₑ ^ 2) := by
          refine lintegral_mono fun x ↦ ?_
          rw [eNorm_mul, eNorm_mul, ← ofReal_norm (starRingEnd ℂ _), Complex.norm_conj,
            ofReal_norm, ← ofReal_norm (((‖x‖ ^ 2 - 1 : ℝ) : ℂ)),
            Complex.norm_real, Real.norm_eq_abs]
          have hab : ‖triplePushforward u x‖ₑ * ‖triplePushforward v (-x)‖ₑ ≤
              ‖triplePushforward u x‖ₑ ^ 2 + ‖triplePushforward v (-x)‖ₑ ^ 2 := by
            cases h1 : ‖triplePushforward u x‖ₑ with
            | top => simp
            | coe a =>
              cases h2 : ‖triplePushforward v (-x)‖ₑ with
              | top => simp
              | coe b =>
                exact_mod_cast (by nlinarith [sq_nonneg ((a : ℝ) - b)] :
                  (a : ℝ) * b ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2)
          calc
            ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward u x‖ₑ *
                ‖triplePushforward v (-x)‖ₑ
              = ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                  (‖triplePushforward u x‖ₑ * ‖triplePushforward v (-x)‖ₑ) := by ring
            _ ≤ ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                  (‖triplePushforward u x‖ₑ ^ 2 + ‖triplePushforward v (-x)‖ₑ ^ 2) :=
                mul_le_mul_of_nonneg_left hab zero_le
            _ = ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward u x‖ₑ ^ 2 +
                  ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward v (-x)‖ₑ ^ 2 := by ring
    _ = (∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward u x‖ₑ ^ 2) +
          ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward v (-x)‖ₑ ^ 2 :=
        lintegral_add_left' hmu _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin_u, hfin_v⟩

theorem triplePushforward_ae_add {u₁ u₂ : (Fin 3 → ℝ) → ℂ}
    (hu₁_m : Measurable u₁) (hu₁_per : IsTwoPiPeriodic3 u₁)
    (hu₁_L2 : MemLp u₁ 2 (volume.restrict cube2Pi3))
    (hu₂_m : Measurable u₂) (hu₂_per : IsTwoPiPeriodic3 u₂)
    (hu₂_L2 : MemLp u₂ 2 (volume.restrict cube2Pi3)) :
    triplePushforward (u₁ + u₂) =ᵐ[volume] triplePushforward u₁ + triplePushforward u₂ := by
  have hcube_fin : Fact (volume (cube2Pi3) < ⊤) := ⟨by
    rw [cube2Pi3_def, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by
      rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
  have hae_fin : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      triplePushforwardENNReal (fun θ ↦ ‖u₁ θ‖ₑ) x < ⊤ ∧
      triplePushforwardENNReal (fun θ ↦ ‖u₂ θ‖ₑ) x < ⊤ := by
    have h1f : ∀ᵐ x, triplePushforwardENNReal (fun θ ↦ ‖u₁ θ‖ₑ) x < ⊤ := by
      refine ae_lt_top (measurable_triplePushforwardENNReal hu₁_m.eNorm) ?_
      have htot := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞))
        measurable_const hu₁_m.eNorm (fun θ i ↦ by simp [hu₁_per θ i])
      simp only [one_mul] at htot
      rw [htot, ← lintegral_cube2Pi3_eq_iterated hu₁_m.eNorm]
      have hL1 := (hu₁_L2.mono_exponent one_le_two).eLpNorm_lt_top
      rw [eLpNorm_one_eq_lintegral_eNorm hu₁_L2.aestronglyMeasurable] at hL1
      exact hL1.ne
    have h2f : ∀ᵐ x, triplePushforwardENNReal (fun θ ↦ ‖u₂ θ‖ₑ) x < ⊤ := by
      refine ae_lt_top (measurable_triplePushforwardENNReal hu₂_m.eNorm) ?_
      have htot := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞))
        measurable_const hu₂_m.eNorm (fun θ i ↦ by simp [hu₂_per θ i])
      simp only [one_mul] at htot
      rw [htot, ← lintegral_cube2Pi3_eq_iterated hu₂_m.eNorm]
      have hL1 := (hu₂_L2.mono_exponent one_le_two).eLpNorm_lt_top
      rw [eLpNorm_one_eq_lintegral_eNorm hu₂_L2.aestronglyMeasurable] at hL1
      exact hL1.ne
    exact h1f.and h2f
  filter_upwards [hae_fin] with x ⟨hf1, hf2⟩
  have hint_u : ∀ (u : (Fin 3 → ℝ) → ℂ), Measurable u →
      triplePushforwardENNReal (fun θ ↦ ‖u θ‖ₑ) x < ⊤ →
      IntegrableOn (fun t : ℝ ↦
        if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          ((u ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
            u ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) *
            ((twoCircleJacobian y)⁻¹ : ℝ))
        else 0) (Ioo 0 (2 * Real.pi)) := by
    intro u hum hfu
    refine ⟨?_, ?_⟩
    · have hy : Measurable fun t : ℝ ↦ x - circlePoint t :=
        (continuous_const.sub continuous_circlePoint).measurable
      have hjac_c : Measurable fun t : ℝ ↦
          (((twoCircleJacobian (x - circlePoint t))⁻¹ : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp (Measurable.inv (measurable_twoCircleJacobian.comp hy))
      have hvec : ∀ {a b c : ℝ → ℝ}, Measurable a → Measurable b → Measurable c →
          Measurable fun t ↦ ![a t, b t, c t] := by
        intro a b c ha hb hc
        refine measurable_pi_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
      refine (Measurable.ite (measurableSet_lt hy.norm measurable_const)
        ?_ measurable_const).aestronglyMeasurable
      exact ((hum.comp (hvec (measurable_twoCircleAngleMinus.comp hy)
        (measurable_twoCircleAnglePlus.comp hy) measurable_id)).add
        (hum.comp (hvec (measurable_twoCircleAnglePlus.comp hy)
          (measurable_twoCircleAngleMinus.comp hy) measurable_id))).mul hjac_c
    · rw [hasFiniteIntegral_iff_eNorm]
      refine (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_).trans_lt hfu
      dsimp only; split_ifs with hlt
      · set y := x - circlePoint t
        have hj_nn : 0 ≤ (twoCircleJacobian y)⁻¹ := by
          rw [twoCircleJacobian_def]
          exact inv_nonneg.mpr (mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two)
            (Real.sqrt_nonneg _))
        rw [eNorm_mul, ← ofReal_norm (((twoCircleJacobian y)⁻¹ : ℝ) : ℂ),
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj_nn]
        exact mul_le_mul_of_nonneg_right (eNorm_add_le _ _) zero_le
      · simp
  have hi1 := hint_u u₁ hu₁_m hf1
  have hi2 := hint_u u₂ hu₂_m hf2
  simp only [Pi.add_apply, triplePushforward_def]
  rw [← integral_add hi1 hi2]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  dsimp only; split_ifs with hlt
  · ring
  · simp

theorem triplePushforward_smul (c : ℂ) (u : (Fin 3 → ℝ) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforward (c • u) x = c * triplePushforward u x := by
  rw [triplePushforward_def, triplePushforward_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem sesquilinearBInt_congr_left {u₁ u₂ v : (Fin 3 → ℝ) → ℂ}
    (hu₁_m : Measurable u₁) (hu₁_per : IsTwoPiPeriodic3 u₁)
    (hu₁_L2 : MemLp u₁ 2 (volume.restrict cube2Pi3))
    (hu₂_m : Measurable u₂) (hu₂_per : IsTwoPiPeriodic3 u₂)
    (hu₂_L2 : MemLp u₂ 2 (volume.restrict cube2Pi3))
    (hae : u₁ =ᵐ[volume.restrict cube2Pi3] u₂) :
    sesquilinearBInt u₁ v = sesquilinearBInt u₂ v := by
  rw [sesquilinearBInt_def, sesquilinearBInt_def]
  congr 1
  · refine setIntegral_congr_ae measurableSet_cube2Pi3 ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cube2Pi3).mp hae] with θ hθ hmem
    rw [hθ hmem]
  · let w : (Fin 3 → ℝ) → ℂ := u₁ - u₂
    have hw_m : Measurable w := hu₁_m.sub hu₂_m
    have hw_per : IsTwoPiPeriodic3 w := fun θ i ↦ by simp [w, hu₁_per θ i, hu₂_per θ i]
    have hw_ae : w =ᵐ[volume.restrict cube2Pi3] 0 := by
      filter_upwards [hae] with θ hθ
      simp [w, hθ]
    have hzero_int : ∫⁻ θ in cube2Pi3, ‖w θ‖ₑ ^ 2 = 0 := by
      rw [lintegral_eq_zero_iff' (hw_m.eNorm.pow_const 2).aemeasurable]
      filter_upwards [hw_ae] with θ hθ
      simp [hθ]
    have hpush_zero : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward w x‖ₑ ^ 2 = 0 :=
      le_antisymm ((triplePushforward_enorm_sq_lintegral_le hw_m hw_per).trans_eq
        (by rw [hzero_int, mul_zero])) zero_le
    have hae_w : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward w x‖ₑ ^ 2 = 0 :=
      (lintegral_eq_zero_iff' ((ENNReal.measurable_ofReal.comp
        (continuous_abs.comp
          ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
        ((integrable_triplePushforward_of_memLp2 hw_m hw_per
          (hu₁_L2.sub hu₂_L2)).1.aemeasurable.eNorm.pow_const 2))).mp hpush_zero
    have hae_sub := triplePushforward_ae_add hu₁_m hu₁_per hu₁_L2 hu₂_m.neg
      (fun θ i ↦ by simp [hu₂_per θ i]) hu₂_L2.neg
    refine integral_congr_ae ?_
    filter_upwards [hae_w, hae_sub] with x hxw hxs
    have hw_eq : triplePushforward w x = triplePushforward u₁ x - triplePushforward u₂ x := by
      have hsub_eq : w = u₁ + -u₂ := sub_eq_add_neg u₁ u₂
      rw [hsub_eq, hxs, Pi.add_apply,
        show (-u₂ : (Fin 3 → ℝ) → ℂ) = (-1 : ℂ) • u₂ from funext fun θ ↦ by simp,
        triplePushforward_smul]
      ring
    rw [hw_eq] at hxw
    rcases mul_eq_zero.mp hxw with h1 | h2
    · have hnorm1 : |‖x‖ ^ 2 - 1| = 0 := by
        simpa [ENNReal.ofReal_eq_zero] using h1
      have hsq1 : ‖x‖ ^ 2 - 1 = 0 := abs_eq_zero.mp hnorm1
      simp [hsq1]
    · have hu_eq : triplePushforward u₁ x = triplePushforward u₂ x := by
        have h0 : ‖triplePushforward u₁ x - triplePushforward u₂ x‖ₑ = 0 := by
          simpa using h2
        exact sub_eq_zero.mp (eNorm_eq_zero.mp h0)
      rw [hu_eq]

theorem sesquilinearBInt_congr_right {u v₁ v₂ : (Fin 3 → ℝ) → ℂ}
    (hv₁_m : Measurable v₁) (hv₁_per : IsTwoPiPeriodic3 v₁)
    (hv₁_L2 : MemLp v₁ 2 (volume.restrict cube2Pi3))
    (hv₂_m : Measurable v₂) (hv₂_per : IsTwoPiPeriodic3 v₂)
    (hv₂_L2 : MemLp v₂ 2 (volume.restrict cube2Pi3))
    (hae : v₁ =ᵐ[volume.restrict cube2Pi3] v₂) :
    sesquilinearBInt u v₁ = sesquilinearBInt u v₂ := by
  rw [sesquilinearBInt_def, sesquilinearBInt_def]
  congr 1
  · refine setIntegral_congr_ae measurableSet_cube2Pi3 ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cube2Pi3).mp hae] with θ hθ hmem
    rw [hθ hmem]
  · let w : (Fin 3 → ℝ) → ℂ := v₁ - v₂
    have hw_m : Measurable w := hv₁_m.sub hv₂_m
    have hw_per : IsTwoPiPeriodic3 w := fun θ i ↦ by simp [w, hv₁_per θ i, hv₂_per θ i]
    have hw_ae : w =ᵐ[volume.restrict cube2Pi3] 0 := by
      filter_upwards [hae] with θ hθ
      simp [w, hθ]
    have hzero_int : ∫⁻ θ in cube2Pi3, ‖w θ‖ₑ ^ 2 = 0 := by
      rw [lintegral_eq_zero_iff' (hw_m.eNorm.pow_const 2).aemeasurable]
      filter_upwards [hw_ae] with θ hθ
      simp [hθ]
    have hpush_zero : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward w x‖ₑ ^ 2 = 0 :=
      le_antisymm ((triplePushforward_enorm_sq_lintegral_le hw_m hw_per).trans_eq
        (by rw [hzero_int, mul_zero])) zero_le
    have hae_w : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward w x‖ₑ ^ 2 = 0 :=
      (lintegral_eq_zero_iff' ((ENNReal.measurable_ofReal.comp
        (continuous_abs.comp
          ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
        ((integrable_triplePushforward_of_memLp2 hw_m hw_per
          (hv₁_L2.sub hv₂_L2)).1.aemeasurable.eNorm.pow_const 2))).mp hpush_zero
    have hae_sub := triplePushforward_ae_add hv₁_m hv₁_per hv₁_L2 hv₂_m.neg
      (fun θ i ↦ by simp [hv₂_per θ i]) hv₂_L2.neg
    have hae_neg := (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).quasiMeasurePreserving.ae
      (hae_w.and hae_sub)
    refine integral_congr_ae ?_
    filter_upwards [hae_neg] with x ⟨hxw, hxs⟩
    have hw_eq : triplePushforward w (-x) =
        triplePushforward v₁ (-x) - triplePushforward v₂ (-x) := by
      have hsub_eq : w = v₁ + -v₂ := sub_eq_add_neg v₁ v₂
      rw [hsub_eq, hxs, Pi.add_apply,
        show (-v₂ : (Fin 3 → ℝ) → ℂ) = (-1 : ℂ) • v₂ from funext fun θ ↦ by simp,
        triplePushforward_smul]
      ring
    rw [hw_eq, norm_neg] at hxw
    rcases mul_eq_zero.mp hxw with h1 | h2
    · have hnorm1 : |‖x‖ ^ 2 - 1| = 0 := by
        simpa [ENNReal.ofReal_eq_zero] using h1
      have hsq1 : ‖x‖ ^ 2 - 1 = 0 := abs_eq_zero.mp hnorm1
      simp [hsq1]
    · have hv_eq : triplePushforward v₁ (-x) = triplePushforward v₂ (-x) := by
        have h0 : ‖triplePushforward v₁ (-x) - triplePushforward v₂ (-x)‖ₑ = 0 := by
          simpa using h2
        exact sub_eq_zero.mp (eNorm_eq_zero.mp h0)
      rw [hv_eq]

theorem sesquilinearBInt_add_left {u₁ u₂ v : (Fin 3 → ℝ) → ℂ}
    (hu₁_m : Measurable u₁) (hu₁_per : IsTwoPiPeriodic3 u₁)
    (hu₁_L2 : MemLp u₁ 2 (volume.restrict cube2Pi3))
    (hu₂_m : Measurable u₂) (hu₂_per : IsTwoPiPeriodic3 u₂)
    (hu₂_L2 : MemLp u₂ 2 (volume.restrict cube2Pi3))
    (hv_m : Measurable v) (hv_per : IsTwoPiPeriodic3 v)
    (hv_L2 : MemLp v 2 (volume.restrict cube2Pi3)) :
    sesquilinearBInt (u₁ + u₂) v = sesquilinearBInt u₁ v + sesquilinearBInt u₂ v := by
  rw [sesquilinearBInt_def, sesquilinearBInt_def, sesquilinearBInt_def]
  have h1 := integrable_radialKernel_mul hu₁_L2 hv_L2
  have h2 := integrable_radialKernel_mul hu₂_L2 hv_L2
  have hsum1 : (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * (u₁ + u₂) θ * starRingEnd ℂ (v θ)) =
      (∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * u₁ θ * starRingEnd ℂ (v θ)) +
      (∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * u₂ θ * starRingEnd ℂ (v θ)) := by
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ ?_
    simp only [Pi.add_apply]; ring
  have hk1 := integrable_triplePushforward_kernel_mul hu₁_m hu₁_per hu₁_L2 hv_m hv_per hv_L2
  have hk2 := integrable_triplePushforward_kernel_mul hu₂_m hu₂_per hu₂_L2 hv_m hv_per hv_L2
  have hae := triplePushforward_ae_add hu₁_m hu₁_per hu₁_L2 hu₂_m hu₂_per hu₂_L2
  have hsum2 : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (u₁ + u₂) x *
        starRingEnd ℂ (triplePushforward v (-x))) =
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u₁ x *
          starRingEnd ℂ (triplePushforward v (-x))) +
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u₂ x *
          starRingEnd ℂ (triplePushforward v (-x))) := by
    rw [← integral_add hk1 hk2]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [hsum1, hsum2]; ring

theorem sesquilinearBInt_smul_left (c : ℂ) {u v : (Fin 3 → ℝ) → ℂ}
    (hu_L2 : MemLp u 2 (volume.restrict cube2Pi3))
    (hv_L2 : MemLp v 2 (volume.restrict cube2Pi3)) :
    sesquilinearBInt (c • u) v = c * sesquilinearBInt u v := by
  rw [sesquilinearBInt_def, sesquilinearBInt_def]
  have h1 := integrable_radialKernel_mul hu_L2 hv_L2
  have hsum1 : (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * (c • u) θ * starRingEnd ℂ (v θ)) =
      c * ∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ (v θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsum2 : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (c • u) x *
        starRingEnd ℂ (triplePushforward v (-x))) =
      c * ∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
          starRingEnd ℂ (triplePushforward v (-x)) := by
    rw [← integral_const_mul]
    congr 1; ext x
    rw [triplePushforward_smul]; ring
  rw [hsum1, hsum2]; ring

theorem sesquilinearBInt_add_right {u v₁ v₂ : (Fin 3 → ℝ) → ℂ}
    (hu_m : Measurable u) (hu_per : IsTwoPiPeriodic3 u)
    (hu_L2 : MemLp u 2 (volume.restrict cube2Pi3))
    (hv₁_m : Measurable v₁) (hv₁_per : IsTwoPiPeriodic3 v₁)
    (hv₁_L2 : MemLp v₁ 2 (volume.restrict cube2Pi3))
    (hv₂_m : Measurable v₂) (hv₂_per : IsTwoPiPeriodic3 v₂)
    (hv₂_L2 : MemLp v₂ 2 (volume.restrict cube2Pi3)) :
    sesquilinearBInt u (v₁ + v₂) = sesquilinearBInt u v₁ + sesquilinearBInt u v₂ := by
  rw [sesquilinearBInt_def, sesquilinearBInt_def, sesquilinearBInt_def]
  have h1 := integrable_radialKernel_mul hu_L2 hv₁_L2
  have h2 := integrable_radialKernel_mul hu_L2 hv₂_L2
  have hsum1 : (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ ((v₁ + v₂) θ)) =
      (∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ (v₁ θ)) +
      (∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ (v₂ θ)) := by
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ ?_
    simp only [Pi.add_apply, map_add]; ring
  have hk1 := integrable_triplePushforward_kernel_mul hu_m hu_per hu_L2 hv₁_m hv₁_per hv₁_L2
  have hk2 := integrable_triplePushforward_kernel_mul hu_m hu_per hu_L2 hv₂_m hv₂_per hv₂_L2
  have hae := (Measure.measurePreserving_neg
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))).quasiMeasurePreserving.ae
    (triplePushforward_ae_add hv₁_m hv₁_per hv₁_L2 hv₂_m hv₂_per hv₂_L2)
  have hsum2 : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
        starRingEnd ℂ (triplePushforward (v₁ + v₂) (-x))) =
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
          starRingEnd ℂ (triplePushforward v₁ (-x))) +
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
          starRingEnd ℂ (triplePushforward v₂ (-x))) := by
    rw [← integral_add hk1 hk2]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, Pi.add_apply, map_add]; ring
  rw [hsum1, hsum2]; ring

theorem sesquilinearBInt_smul_right (c : ℂ) {u v : (Fin 3 → ℝ) → ℂ}
    (hu_L2 : MemLp u 2 (volume.restrict cube2Pi3))
    (hv_L2 : MemLp v 2 (volume.restrict cube2Pi3)) :
    sesquilinearBInt u (c • v) = star c * sesquilinearBInt u v := by
  rw [sesquilinearBInt_def, sesquilinearBInt_def]
  have h1 := integrable_radialKernel_mul hu_L2 hv_L2
  have hsum1 : (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ ((c • v) θ)) =
      star c * ∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ (v θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, starRingEnd_apply]; ring
  have hsum2 : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
        starRingEnd ℂ (triplePushforward (c • v) (-x))) =
      star c * ∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
          starRingEnd ℂ (triplePushforward v (-x)) := by
    rw [← integral_const_mul]
    congr 1; ext x
    rw [triplePushforward_smul, map_mul, starRingEnd_apply]; ring
  rw [hsum1, hsum2]; ring

/-- Sesquilinear form `B(U, V)` on `CubeL2 = L²((0, 2π)³; ℂ)`. -/
noncomputable def sesquilinearBLp (U V : CubeL2) : ℂ :=
  sesquilinearBInt (extPeriod U) (extPeriod V)

theorem sesquilinearBLp_def (U V : CubeL2) :
    sesquilinearBLp U V = sesquilinearBInt (extPeriod U) (extPeriod V) := rfl

end Papers.arxiv_2304_02345
