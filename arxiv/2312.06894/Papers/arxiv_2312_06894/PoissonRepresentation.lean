module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2312_06894.Defs
public import Papers.arxiv_2312_06894.RadialFourierODE

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2312_06894.KernelEstimates
import Papers.arxiv_2312_06894.PoissonDifferentiation
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Poisson Integral Representation for Hardy Spaces `h^p_{\alpha,\beta}(\mathbb{D})`

Proves `Theorem \ref{ReprLp}` of `arXiv:2312.06894` (`main.tex:368-371`) under standard Lean
axioms: for admissible parameters `\alpha, \beta` and `1 < p \le \infty`, every
`u \in h^p_{\alpha,\beta}(\mathbb{D})` admits a unique boundary function `\psi \in L^p(\mathbb{T})`
such that `u = P_{\alpha,\beta}[\psi]` on `\mathbb{D}`, together with the sharp norm bound
`\|\psi\|_{L^p} \le \|u\|_{\alpha,\beta; p}` and the continuous-boundary representation.

## Main declarations

* `radialFourierCoeff_alphaBetaPoissonIntegral`: radial Fourier mode formula for
  `P_{\alpha,\beta}[\varphi]`.
* `alphaBetaPoissonIntegral_unique_ae`: `L^1` a.e.-uniqueness of the `(\alpha, \beta)`-Poisson
  representation on `\mathbb{D}`.
* `theorem_ReprLp_exists_and_norm_le`: existence of `\psi \in L^p(\mathbb{T})` with
  `eLpNorm ψ p unitCircleMeasure ≤ alphaBetaHardyNorm p u` and `u = P_{\alpha,\beta}[\psi]`.
* `theorem_ReprLp`, `theorem_ReprLp_fun`: `Theorem \ref{ReprLp}` in `Lp` and function forms.
* `alphaBetaPoissonIntegral_eq_of_continuousOn_closedBall`: Poisson reproduction for
  `(\alpha, \beta)`-harmonic functions continuous on `\overline{\mathbb{D}}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2312_06894

/-! ### Measure-Preserving Circle Identification and Fourier Uniqueness -/

section CircleFourierBridge

private lemma fourier_one_coe_eq_unitCircleParam (θ : ℝ) :
    fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) = unitCircleParam θ := by
  rw [fourier_coe_apply, unitCircleParam_def]
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  congr 1
  push_cast
  field_simp [hpi]

private lemma fourier_zpow_eq (n : ℤ) (t : AddCircle (2 * π)) :
    fourier (T := 2 * π) n t = (fourier (T := 2 * π) 1 t) ^ n := by
  induction t using QuotientAddGroup.induction_on with
  | H θ =>
    rw [fourier_coe_apply, fourier_one_coe_eq_unitCircleParam, unitCircleParam_def]
    have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    have harg : 2 * (π : ℂ) * I * (n : ℂ) * (θ : ℂ) / ((2 * π : ℝ) : ℂ) =
        (n : ℂ) * (I * (θ : ℂ)) := by
      push_cast; field_simp [hpi]
    rw [harg]
    rcases n with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast, ← Complex.exp_nat_mul]; simp
    · rw [zpow_negSucc, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring

private lemma fourier_one_mem_unitCircleSet (t : AddCircle (2 * π)) :
    fourier (T := 2 * π) 1 t ∈ unitCircleSet := by
  induction t using QuotientAddGroup.induction_on with
  | H θ =>
    rw [fourier_one_coe_eq_unitCircleParam]
    exact unitCircleParam_mem_unitCircleSet θ

private lemma unitCircleSet_eq_range_fourier_one {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    ∃ t : AddCircle (2 * π), fourier (T := 2 * π) 1 t = ζ := by
  refine ⟨(Complex.arg ζ : AddCircle (2 * π)), ?_⟩
  rw [fourier_one_coe_eq_unitCircleParam, unitCircleParam_def, mul_comm I]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rw [mem_unitCircleSet_iff.mp hζ, ofReal_one, one_mul] at h
  exact h

private lemma measurePreserving_fourier_one :
    MeasurePreserving (fourier (T := 2 * π) 1) (@AddCircle.haarAddCircle (2 * π) ⟨Real.two_pi_pos⟩)
      unitCircleMeasure := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hmp_mk : MeasurePreserving ((↑) : ℝ → AddCircle (2 * π))
      (volume.restrict (Ioc 0 (2 * π))) volume := by
    simpa [zero_add] using AddCircle.measurePreserving_mk (T := 2 * π) 0
  have hhaar : (@AddCircle.haarAddCircle (2 * π) ⟨Real.two_pi_pos⟩) =
      ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_smul]
  refine ⟨(fourier (T := 2 * π) 1).continuous.measurable, ?_⟩
  rw [hhaar, Measure.map_smul, ← hmp_mk.map_eq,
    Measure.map_map (fourier (T := 2 * π) 1).continuous.measurable
      (QuotientAddGroup.continuous_mk.measurable),
    unitCircleMeasure_def]
  · congr 2
    ext θ
    exact fourier_one_coe_eq_unitCircleParam θ
  · exact (fourier (T := 2 * π) 1).continuous.measurable.aemeasurable

private lemma continuousOn_zpow_unitCircleSet (m : ℤ) :
    ContinuousOn (fun ζ : ℂ ↦ ζ ^ m) unitCircleSet :=
  continuousOn_id.zpow₀ m fun ζ hζ ↦ Or.inl <| by
    intro h0
    have h1 := mem_unitCircleSet_iff.mp hζ
    change ζ = 0 at h0
    rw [h0, norm_zero] at h1
    norm_num at h1

private lemma aestronglyMeasurable_of_continuousOn_unitCircleSet {g : ℂ → ℂ}
    (hg : ContinuousOn g unitCircleSet) : AEStronglyMeasurable g unitCircleMeasure :=
  aestronglyMeasurable_unitCircleMeasure_iff.mpr
    (hg.comp_continuous continuous_unitCircleParam
      unitCircleParam_mem_unitCircleSet).aestronglyMeasurable

private lemma fourierCoeff_comp_fourier_one {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f unitCircleMeasure) (n : ℤ) :
    @fourierCoeff (2 * π) ⟨Real.two_pi_pos⟩ ℂ _ _
        (fun t : AddCircle (2 * π) ↦ f (fourier (T := 2 * π) 1 t)) n =
      ∫ ζ, f ζ * ζ ^ (-n) ∂unitCircleMeasure := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hmp := measurePreserving_fourier_one
  have hmeas_mul : AEStronglyMeasurable (fun ζ : ℂ ↦ f ζ * ζ ^ (-n)) unitCircleMeasure :=
    hf.mul (aestronglyMeasurable_of_continuousOn_unitCircleSet
      (continuousOn_zpow_unitCircleSet (-n)))
  rw [fourierCoeff]
  have heq : (fun t : AddCircle (2 * π) ↦
        fourier (T := 2 * π) (-n) t • f (fourier (T := 2 * π) 1 t)) =
      fun t : AddCircle (2 * π) ↦
        (fun ζ : ℂ ↦ f ζ * ζ ^ (-n)) (fourier (T := 2 * π) 1 t) := by
    ext t
    simp only [smul_eq_mul, fourier_zpow_eq (-n) t, mul_comm]
  rw [heq, ← hmp.map_eq,
    integral_map (fourier (T := 2 * π) 1).continuous.measurable.aemeasurable
      (by rwa [hmp.map_eq])]

private lemma eq_zero_on_unitCircleSet_of_forall_integral_mul_zpow_eq_zero {f : ℂ → ℂ}
    (hf : ContinuousOn f unitCircleSet)
    (h : ∀ n : ℤ, ∫ ζ, f ζ * ζ ^ (-n) ∂unitCircleMeasure = 0) :
    ∀ ζ ∈ unitCircleSet, f ζ = 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨fun t ↦ f (fourier (T := 2 * π) 1 t),
      hf.comp_continuous (fourier (T := 2 * π) 1).continuous fourier_one_mem_unitCircleSet⟩
  have hf_meas : AEStronglyMeasurable f unitCircleMeasure :=
    aestronglyMeasurable_of_continuousOn_unitCircleSet hf
  have hF0 : F = 0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F fun n ↦ by
    change @fourierCoeff (2 * π) ⟨Real.two_pi_pos⟩ ℂ _ _
      (fun t ↦ f (fourier (T := 2 * π) 1 t)) n = 0
    rw [fourierCoeff_comp_fourier_one hf_meas n, h n]
  intro ζ hζ
  obtain ⟨t, rfl⟩ := unitCircleSet_eq_range_fourier_one hζ
  exact DFunLike.congr_fun hF0 t

private lemma ae_eq_zero_of_forall_integral_mul_zpow_eq_zero {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure)
    (h : ∀ n : ℤ, ∫ ζ, φ ζ * ζ ^ (-n) ∂unitCircleMeasure = 0) :
    φ =ᵐ[unitCircleMeasure] 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hmp := measurePreserving_fourier_one
  have hφ' : Integrable (φ ∘ fourier (T := 2 * π) 1) (AddCircle.haarAddCircle (T := 2 * π)) :=
    hmp.integrable_comp_of_integrable hφ
  have hae : (φ ∘ fourier (T := 2 * π) 1) =ᵐ[AddCircle.haarAddCircle (T := 2 * π)] 0 :=
    hφ'.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ by
      change fourierCoeff (fun t ↦ φ (fourier (T := 2 * π) 1 t)) n = 0
      rw [fourierCoeff_comp_fourier_one hφ.aestronglyMeasurable n, h n]
  set φ₀ := hφ.aestronglyMeasurable.mk φ
  have hφ₀_meas : StronglyMeasurable φ₀ := hφ.aestronglyMeasurable.stronglyMeasurable_mk
  have hφ₀_ae : φ =ᵐ[unitCircleMeasure] φ₀ := hφ.aestronglyMeasurable.ae_eq_mk
  have hcomp_ae : (φ ∘ fourier (T := 2 * π) 1) =ᵐ[AddCircle.haarAddCircle (T := 2 * π)]
      (φ₀ ∘ fourier (T := 2 * π) 1) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hφ₀_ae
  have hφ₀_comp : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 2 * π), φ₀ (fourier (T := 2 * π) 1 t) = 0 :=
    hcomp_ae.symm.trans hae
  have hset : MeasurableSet {ζ : ℂ | φ₀ ζ = 0} :=
    measurableSet_eq_fun hφ₀_meas.measurable measurable_const
  have hφ₀_zero : φ₀ =ᵐ[unitCircleMeasure] 0 := by
    rw [← hmp.map_eq]
    exact (ae_map_iff (fourier (T := 2 * π) 1).continuous.measurable.aemeasurable hset).mpr hφ₀_comp
  exact hφ₀_ae.trans hφ₀_zero

end CircleFourierBridge

/-! ### Radial Fourier Modes of `(\alpha, \beta)`-Poisson Integrals -/

section PoissonFourierModes

private lemma unitCircleParam_mul_star (θ θ₀ : ℝ) :
    unitCircleParam θ * star (unitCircleParam θ₀) = unitCircleParam (θ - θ₀) := by
  rw [star_unitCircleParam, unitCircleParam_def, unitCircleParam_def, unitCircleParam_def,
    ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma unitCircleParam_zpow_eq (n : ℤ) (θ : ℝ) :
    (unitCircleParam θ) ^ n = Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
  rw [unitCircleParam_def]
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · rw [zpow_negSucc, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

private lemma integral_rotate_unitCircleMeasure (g : ℂ → ℂ) (n : ℤ) {ζ : ℂ}
    (hζ : ζ ∈ unitCircleSet) :
    ∫ w, g (w * star ζ) * w ^ (-n) ∂unitCircleMeasure =
      ζ ^ (-n) * ∫ η, g (star η) * η ^ n ∂unitCircleMeasure := by
  have hζ_eq : unitCircleParam (Complex.arg ζ) = ζ := by
    rw [unitCircleParam_def, mul_comm I]
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [mem_unitCircleSet_iff.mp hζ, ofReal_one, one_mul] at h
  set θ₀ : ℝ := Complex.arg ζ
  have hstep1 : ∫ w, g (w * star ζ) * w ^ (-n) ∂unitCircleMeasure =
      ζ ^ (-n) * ∫ w, g w * w ^ (-n) ∂unitCircleMeasure := by
    rw [integral_unitCircleMeasure_eq, integral_unitCircleMeasure_eq]
    have hfun : (fun θ : ℝ ↦ g (unitCircleParam θ * star ζ) * (unitCircleParam θ) ^ (-n)) =
        fun θ : ℝ ↦ ζ ^ (-n) *
          (g (unitCircleParam (θ - θ₀)) * (unitCircleParam (θ - θ₀)) ^ (-n)) := by
      ext θ
      rw [← hζ_eq, unitCircleParam_mul_star, unitCircleParam_zpow_eq, unitCircleParam_zpow_eq,
        unitCircleParam_zpow_eq, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have hper : Function.Periodic (fun t : ℝ ↦ g (unitCircleParam t) * (unitCircleParam t) ^ (-n))
        (2 * π) := fun t ↦ by
      have hp : unitCircleParam (t + 2 * π) = unitCircleParam t := by
        rw [unitCircleParam_def, unitCircleParam_def, ofReal_add, mul_add, Complex.exp_add,
          show I * ((2 * π : ℝ) : ℂ) = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I,
          mul_one]
      simp only [hp]
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right
        (fun t ↦ g (unitCircleParam t) * (unitCircleParam t) ^ (-n)) θ₀,
      show (0 : ℝ) - θ₀ = -θ₀ by ring, show (2 * π : ℝ) - θ₀ = -θ₀ + 2 * π by ring,
      hper.intervalIntegral_add_eq (-θ₀) 0, zero_add]
    simp only [real_smul]
    ring
  rw [hstep1, ← integral_comp_star_unitCircleMeasure]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitCircleSet] with η hη
  rw [star_eq_inv_of_mem_unitCircleSet hη, inv_zpow, ← zpow_neg, neg_neg]

private lemma integrable_poissonKernel_mul {α β : ℂ} {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    Integrable (fun ζ ↦ alphaBetaPoissonKernel α β z ζ * φ ζ) unitCircleMeasure := by
  have hc : ContinuousOn (fun ζ ↦ alphaBetaPoissonKernel α β z ζ) unitCircleSet := by
    simp_rw [alphaBetaPoissonKernel_apply]
    refine continuousOn_const.mul ((contDiffOn_alphaBetaKernel α β).continuousOn.comp
      (continuousOn_const.mul continuous_star.continuousOn) fun ζ hζ ↦ ?_)
    rw [mem_openUnitDisk_iff, norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, mul_one]
    exact mem_openUnitDisk_iff.mp hz
  obtain ⟨C, hC⟩ := isCompact_unitCircleSet.bddAbove_image hc.norm
  have hmeas : AEStronglyMeasurable (fun ζ ↦ alphaBetaPoissonKernel α β z ζ) unitCircleMeasure :=
    aestronglyMeasurable_of_continuousOn_unitCircleSet hc
  refine (hφ.norm.const_mul (max C 0)).mono' (hmeas.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC ⟨ζ, hζ, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _)

/-- Radial Fourier mode formula for `P_{\alpha,\beta}[\varphi]` at `0 \le r < 1`. -/
theorem radialFourierCoeff_alphaBetaPoissonIntegral (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) (n : ℤ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialFourierCoeff (alphaBetaPoissonIntegral α β φ) n r =
      (∫ ζ, φ ζ * ζ ^ (-n) ∂unitCircleMeasure) * (r : ℂ) ^ n.natAbs *
        hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  rw [radialFourierCoeff_apply]
  have hprod_cont : ContinuousOn
      (fun p : ℂ × ℂ ↦ alphaBetaPoissonKernel α β ((r : ℂ) * p.1) p.2 * p.1 ^ (-n))
      (unitCircleSet ×ˢ unitCircleSet) := by
    have hk : ContinuousOn (fun p : ℂ × ℂ ↦ alphaBetaPoissonKernel α β ((r : ℂ) * p.1) p.2)
        (unitCircleSet ×ˢ unitCircleSet) := by
      simp_rw [alphaBetaPoissonKernel_apply]
      refine continuousOn_const.mul ((contDiffOn_alphaBetaKernel α β).continuousOn.comp
        ((continuousOn_const.mul continuous_fst.continuousOn).mul
          (continuous_star.comp continuous_snd).continuousOn) fun p hp ↦ ?_)
      rw [mem_openUnitDisk_iff, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1, norm_star, mem_unitCircleSet_iff.mp hp.1,
        mem_unitCircleSet_iff.mp hp.2, mul_one, mul_one]
      exact hr.2
    have hpow : ContinuousOn (fun p : ℂ × ℂ ↦ p.1 ^ (-n)) (unitCircleSet ×ˢ unitCircleSet) :=
      (continuousOn_zpow_unitCircleSet (-n)).comp continuousOn_fst fun _ hp ↦ hp.1
    exact hk.mul hpow
  obtain ⟨C, hC⟩ := (isCompact_unitCircleSet.prod isCompact_unitCircleSet).bddAbove_image
    hprod_cont.norm
  have hae_prod : ∀ᵐ p : ℂ × ℂ ∂unitCircleMeasure.prod unitCircleMeasure,
      p ∈ unitCircleSet ×ˢ unitCircleSet := by
    change ∀ᵐ p : ℂ × ℂ ∂unitCircleMeasure.prod unitCircleMeasure,
      p.1 ∈ unitCircleSet ∧ p.2 ∈ unitCircleSet
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_unitCircleSet.prod measurableSet_unitCircleSet)]
    filter_upwards [ae_mem_unitCircleSet] with w hw
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    exact ⟨hw, hζ⟩
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℂ × ℂ ↦ alphaBetaPoissonKernel α β ((r : ℂ) * p.1) p.2 * p.1 ^ (-n))
      (unitCircleMeasure.prod unitCircleMeasure) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_prod]
    exact hprod_cont.aestronglyMeasurable
      (measurableSet_unitCircleSet.prod measurableSet_unitCircleSet)
  have hF_int : Integrable
      (Function.uncurry fun w ζ : ℂ ↦
        alphaBetaPoissonKernel α β ((r : ℂ) * w) ζ * φ ζ * w ^ (-n))
      (unitCircleMeasure.prod unitCircleMeasure) := by
    have hdom : Integrable (fun p : ℂ × ℂ ↦ max C 0 * ‖φ p.2‖)
        (unitCircleMeasure.prod unitCircleMeasure) :=
      (integrable_const (max C 0)).mul_prod hφ.norm
    have hrew : (Function.uncurry fun w ζ : ℂ ↦
          alphaBetaPoissonKernel α β ((r : ℂ) * w) ζ * φ ζ * w ^ (-n)) =
        fun p : ℂ × ℂ ↦
          (alphaBetaPoissonKernel α β ((r : ℂ) * p.1) p.2 * p.1 ^ (-n)) * φ p.2 := by
      ext ⟨w, ζ⟩; simp [Function.uncurry]; ring
    rw [hrew]
    refine hdom.mono' (hprod_meas.mul hφ.aestronglyMeasurable.comp_snd) ?_
    filter_upwards [hae_prod] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC ⟨p, hp, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _)
  have hstep1 : ∫ w, alphaBetaPoissonIntegral α β φ ((r : ℂ) * w) * w ^ (-n) ∂unitCircleMeasure =
      ∫ w, ∫ ζ, alphaBetaPoissonKernel α β ((r : ℂ) * w) ζ * φ ζ * w ^ (-n)
        ∂unitCircleMeasure ∂unitCircleMeasure := by
    congr 1; ext w
    rw [alphaBetaPoissonIntegral_apply, ← integral_mul_const]
  rw [hstep1, integral_integral_swap hF_int]
  have hinner : (fun ζ ↦ ∫ w, alphaBetaPoissonKernel α β ((r : ℂ) * w) ζ * φ ζ * w ^ (-n)
        ∂unitCircleMeasure) =ᵐ[unitCircleMeasure]
      fun ζ ↦ (φ ζ * ζ ^ (-n)) *
        ((r : ℂ) ^ n.natAbs * hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hpull : (fun w ↦ alphaBetaPoissonKernel α β ((r : ℂ) * w) ζ * φ ζ * w ^ (-n)) =
        fun w ↦ (φ ζ * alphaBetaNormConst α β) *
          (alphaBetaKernel α β ((r : ℂ) * (w * star ζ)) * w ^ (-n)) := by
      ext w
      simp only [alphaBetaPoissonKernel_apply, mul_assoc]
      ring
    rw [hpull, integral_const_mul,
      integral_rotate_unitCircleMeasure (fun z ↦ alphaBetaKernel α β ((r : ℂ) * z)) n hζ]
    have hmode := integral_alphaBetaKernel_mul_zpow α β hr.1 hr.2 n
    calc (φ ζ * alphaBetaNormConst α β) *
          (ζ ^ (-n) * ∫ η, alphaBetaKernel α β ((r : ℂ) * star η) * η ^ n ∂unitCircleMeasure)
        = (φ ζ * ζ ^ (-n)) * (alphaBetaNormConst α β *
            ∫ η, alphaBetaKernel α β ((r : ℂ) * star η) * η ^ n ∂unitCircleMeasure) := by ring
      _ = (φ ζ * ζ ^ (-n)) *
            ((r : ℂ) ^ n.natAbs * hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ)) := by rw [hmode]
  rw [integral_congr_ae hinner, integral_mul_const, mul_assoc]

/-- If two `L^1` boundary functions have the same `(\alpha, \beta)`-Poisson integral on
`\mathbb{D}` for admissible parameters `(\alpha, \beta)`, they agree a.e. on `\mathbb{T}`. -/
theorem alphaBetaPoissonIntegral_unique_ae {α β : ℂ} (hαβ : IsAdmissibleParams α β)
    {ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : Integrable ψ₁ unitCircleMeasure) (hψ₂ : Integrable ψ₂ unitCircleMeasure)
    (h : ∀ z ∈ openUnitDisk,
      alphaBetaPoissonIntegral α β ψ₁ z = alphaBetaPoissonIntegral α β ψ₂ z) :
    ψ₁ =ᵐ[unitCircleMeasure] ψ₂ := by
  have hsub_int : Integrable (fun ζ ↦ ψ₁ ζ - ψ₂ ζ) unitCircleMeasure := hψ₁.sub hψ₂
  have hP0 : ∀ z ∈ openUnitDisk, alphaBetaPoissonIntegral α β (fun ζ ↦ ψ₁ ζ - ψ₂ ζ) z = 0 := by
    intro z hz
    rw [alphaBetaPoissonIntegral_sub (integrable_poissonKernel_mul hψ₁ hz)
      (integrable_poissonKernel_mul hψ₂ hz), h z hz, sub_self]
  have hfour : ∀ n : ℤ, ∫ ζ, (ψ₁ ζ - ψ₂ ζ) * ζ ^ (-n) ∂unitCircleMeasure = 0 := fun n ↦ by
    have hlim : Tendsto (fun r : ℝ ↦
          (∫ ζ, (ψ₁ ζ - ψ₂ ζ) * ζ ^ (-n) ∂unitCircleMeasure) * (r : ℂ) ^ n.natAbs *
            hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ))
        (𝓝[<] 1) (𝓝 (∫ ζ, (ψ₁ ζ - ψ₂ ζ) * ζ ^ (-n) ∂unitCircleMeasure)) := by
      have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ n.natAbs) (𝓝[<] 1) (𝓝 ((1 : ℂ) ^ n.natAbs)) :=
        ((continuous_ofReal.pow n.natAbs).continuousAt (x := 1)).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds.mul h1).mul (tendsto_hypergeomKernelMode_one hαβ n))
    have hev0 : (fun r : ℝ ↦
          (∫ ζ, (ψ₁ ζ - ψ₂ ζ) * ζ ^ (-n) ∂unitCircleMeasure) * (r : ℂ) ^ n.natAbs *
            hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ)) =ᶠ[𝓝[<] 1] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      rw [← radialFourierCoeff_alphaBetaPoissonIntegral α β hsub_int n ⟨hr.1.le, hr.2⟩,
        radialFourierCoeff_apply]
      have hae0 : (fun ζ : ℂ ↦
            alphaBetaPoissonIntegral α β (fun ζ ↦ ψ₁ ζ - ψ₂ ζ) ((r : ℂ) * ζ) * ζ ^ (-n)) =ᵐ[
            unitCircleMeasure] fun _ ↦ (0 : ℂ) := by
        filter_upwards [ae_mem_unitCircleSet] with ζ hζ
        have hrz : (r : ℂ) * ζ ∈ openUnitDisk := by
          rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            mem_unitCircleSet_iff.mp hζ, mul_one]
          exact hr.2
        rw [hP0 _ hrz, zero_mul]
      rw [integral_congr_ae hae0, integral_zero]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
  exact (ae_eq_zero_of_forall_integral_mul_zpow_eq_zero hsub_int hfour).mono fun ζ hζ ↦
    sub_eq_zero.mp hζ

private lemma eq_alphaBetaPoissonIntegral_of_radialFourierCoeff_eq {α β : ℂ} {u φ : ℂ → ℂ}
    (hu_cont : ContinuousOn u openUnitDisk) (hφ : Integrable φ unitCircleMeasure)
    (hcoeff : ∀ (n : ℤ), ∀ r ∈ Set.Ico (0 : ℝ) 1,
      radialFourierCoeff u n r = radialFourierCoeff (alphaBetaPoissonIntegral α β φ) n r) :
    ∀ z ∈ openUnitDisk, u z = alphaBetaPoissonIntegral α β φ z := by
  have hP_cont : ContinuousOn (alphaBetaPoissonIntegral α β φ) openUnitDisk :=
    (contDiffOn_alphaBetaPoissonIntegral α β hφ).continuousOn
  intro z hz
  set r : ℝ := ‖z‖
  have hr : r ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg z, mem_openUnitDisk_iff.mp hz⟩
  have hmaps : MapsTo (fun ζ : ℂ ↦ (r : ℂ) * ζ) unitCircleSet openUnitDisk := fun ζ hζ ↦ by
    rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      mem_unitCircleSet_iff.mp hζ, mul_one]
    exact hr.2
  have hu_c : ContinuousOn (fun ζ ↦ u ((r : ℂ) * ζ)) unitCircleSet :=
    hu_cont.comp (continuousOn_const.mul continuousOn_id) hmaps
  have hP_c : ContinuousOn (fun ζ ↦ alphaBetaPoissonIntegral α β φ ((r : ℂ) * ζ)) unitCircleSet :=
    hP_cont.comp (continuousOn_const.mul continuousOn_id) hmaps
  have hdiff_int : ∀ {g : ℂ → ℂ}, ContinuousOn g unitCircleSet →
      ∀ n : ℤ, Integrable (fun ζ ↦ g ζ * ζ ^ (-n)) unitCircleMeasure := fun {g} hg n ↦ by
    have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
    have hc : ContinuousOn (fun ζ ↦ g ζ * ζ ^ (-n)) unitCircleSet :=
      hg.mul (continuousOn_zpow_unitCircleSet (-n))
    obtain ⟨C, hC⟩ := isCompact_unitCircleSet.bddAbove_image hc.norm
    refine (integrable_const (max C 0)).mono'
      (aestronglyMeasurable_of_continuousOn_unitCircleSet hc) ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    exact (hC ⟨ζ, hζ, rfl⟩).trans (le_max_left C 0)
  have hzero := eq_zero_on_unitCircleSet_of_forall_integral_mul_zpow_eq_zero
    (f := fun ζ ↦ u ((r : ℂ) * ζ) - alphaBetaPoissonIntegral α β φ ((r : ℂ) * ζ))
    (hu_c.sub hP_c) fun n ↦ by
      have heq : (fun ζ : ℂ ↦ (u ((r : ℂ) * ζ) - alphaBetaPoissonIntegral α β φ ((r : ℂ) * ζ)) *
            ζ ^ (-n)) =
          fun ζ ↦ u ((r : ℂ) * ζ) * ζ ^ (-n) -
            alphaBetaPoissonIntegral α β φ ((r : ℂ) * ζ) * ζ ^ (-n) := by
        ext ζ; ring
      rw [heq, integral_sub (hdiff_int hu_c n) (hdiff_int hP_c n),
        ← radialFourierCoeff_apply, ← radialFourierCoeff_apply]
      exact sub_eq_zero.mpr (hcoeff n r hr)
  by_cases hz0 : z = 0
  · subst hz0
    have h1 := hzero 1 (by simp [mem_unitCircleSet_iff])
    simpa [r] using sub_eq_zero.mp h1
  · have hζ_mem : z / (r : ℂ) ∈ unitCircleSet := by
      rw [mem_unitCircleSet_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1,
        div_self (norm_ne_zero_iff.mpr hz0)]
    have hmul : (r : ℂ) * (z / (r : ℂ)) = z :=
      mul_div_cancel₀ z (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
    have h := hzero (z / (r : ℂ)) hζ_mem
    rw [hmul] at h
    exact sub_eq_zero.mp h

end PoissonFourierModes

/-! ### `Theorem \ref{ReprLp}` and Continuous-Boundary Representation -/

section ReprLpTheorem

private lemma memLp_of_continuousOn_unitCircleSet {g : ℂ → ℂ} (hg : ContinuousOn g unitCircleSet)
    (p : ℝ≥0∞) : MemLp g p unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  obtain ⟨C, hC⟩ := isCompact_unitCircleSet.bddAbove_image hg.norm
  exact MemLp.of_bound (aestronglyMeasurable_of_continuousOn_unitCircleSet hg) (max C 0)
    (ae_mem_unitCircleSet.mono fun ζ hζ ↦ (hC ⟨ζ, hζ, rfl⟩).trans (le_max_left C 0))

private lemma mapClusterPt_eq_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : Type*} {F : Filter ι} {u : ι → X} {a b : X}
    (hclust : MapClusterPt a F u) (htend : Tendsto u F (𝓝 b)) : a = b :=
  eq_of_nhds_neBot ((mapClusterPt_def.mp hclust).mono htend)

private lemma exists_dual_repr {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq_top : q ≠ ⊤) (Λ : StrongDual ℂ (Lp ℂ q unitCircleMeasure)) :
    ∃ ψ : Lp ℂ p unitCircleMeasure,
      ‖ψ‖ = ‖Λ‖ ∧ ∀ f : Lp ℂ q unitCircleMeasure, ∫ ζ, ψ ζ * f ζ ∂unitCircleMeasure = Λ f := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  by_cases hq1 : q = 1
  · subst hq1
    have : (1 : ℝ≥0∞).HolderConjugate p := ‹p.HolderConjugate 1›.symm
    have : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.HolderConjugate.one_top
    have hp_top : p = ⊤ := ENNReal.HolderConjugate.unique 1 p ⊤
    subst hp_top
    let e := MeasureTheory.Lp.dualOneEquiv ℂ unitCircleMeasure
    refine ⟨e.symm Λ, e.symm.norm_map Λ, fun f ↦
      MeasureTheory.Lp.integral_dualOneEquiv_symm_mul Λ f⟩
  · have hq_gt : 1 < q := lt_of_le_of_ne Fact.out (Ne.symm hq1)
    let e := MeasureTheory.Lp.dualEquiv ℂ unitCircleMeasure p q hq_gt hq_top
    refine ⟨e.symm Λ, e.symm.norm_map Λ, fun f ↦
      MeasureTheory.Lp.integral_dualEquiv_symm_mul hq_gt hq_top Λ f⟩

/-- Existence and sharp norm bound for the `(\alpha, \beta)`-Poisson representation:
for admissible `(\alpha, \beta)` and `1 < p \le \infty`, every
`u \in h^p_{\alpha,\beta}(\mathbb{D})` is the `(\alpha, \beta)`-Poisson integral of a boundary
function `\psi \in L^p(\mathbb{T})` with `\|\psi\|_{L^p} \le \|u\|_{\alpha,\beta; p}`. -/
theorem theorem_ReprLp_exists_and_norm_le {α β : ℂ} (hαβ : IsAdmissibleParams α β)
    {p : ℝ≥0∞} (hp : 1 < p) {u : ℂ → ℂ} (hu : IsInAlphaBetaHardySpace α β p u) :
    ∃ ψ : ℂ → ℂ, MemLp ψ p unitCircleMeasure ∧
      eLpNorm ψ p unitCircleMeasure ≤ alphaBetaHardyNorm p u ∧
      ∀ z ∈ openUnitDisk, u z = alphaBetaPoissonIntegral α β ψ z := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  let q : ℝ≥0∞ := p.conjExponent
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hconj_symm : q.HolderConjugate p := hconj.symm
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ⊤ := by
    intro hqt
    have : (⊤ : ℝ≥0∞).HolderConjugate p := by rwa [hqt] at hconj_symm
    have : (⊤ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
    have hp1 : p = 1 := ENNReal.HolderConjugate.unique ⊤ p 1
    exact hp.ne' hp1
  set M : ℝ := (alphaBetaHardyNorm p u).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = alphaBetaHardyNorm p u :=
    ENNReal.ofReal_toReal hu.hardyNorm_lt_top.ne
  let r : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hr_mem : ∀ k : ℕ, r k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk.le
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr_tendsto : Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r ?_
      (Eventually.of_forall fun k ↦ (hr_mem k).2)
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  let u_r : ℕ → ℂ → ℂ := fun k ζ ↦ u ((r k : ℂ) * ζ)
  have hu_r_memLp : ∀ k : ℕ, MemLp (u_r k) p unitCircleMeasure := fun k ↦ by
    refine memLp_of_continuousOn_unitCircleSet ?_ p
    refine hu.isAlphaBetaHarmonic.continuousOn.comp
      (continuousOn_const.mul continuousOn_id) fun ζ hζ ↦ ?_
    rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_mem k).1,
      mem_unitCircleSet_iff.mp hζ, mul_one]
    exact (hr_mem k).2
  have hu_r_norm : ∀ k : ℕ, eLpNorm (u_r k) p unitCircleMeasure ≤ alphaBetaHardyNorm p u := by
    intro k
    by_cases hpt : p = ⊤
    · subst hpt
      have hbd : ∀ z ∈ openUnitDisk, ‖u z‖ ≤ M :=
        (alphaBetaHardyNorm_top_le_iff hM0).mp hM_eq.ge
      rw [eLpNorm_exponent_top, ← hM_eq]
      · refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [ae_mem_unitCircleSet] with ζ hζ
        exact hbd ((r k : ℂ) * ζ) <| by
          rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_mem k).1,
            mem_unitCircleSet_iff.mp hζ, mul_one]
          exact (hr_mem k).2
      · exact (hu_r_memLp k).aestronglyMeasurable
    · rw [alphaBetaHardyNorm_of_ne_top hpt]
      exact le_iSup₂_of_le (r k) (hr_mem k) le_rfl
  let g : ℕ → Lp ℂ p unitCircleMeasure := fun k ↦ (hu_r_memLp k).toLp (u_r k)
  let Λseq : ℕ → StrongDual ℂ (Lp ℂ q unitCircleMeasure) :=
    fun k ↦ MeasureTheory.Lp.toDual ℂ unitCircleMeasure p q (g k)
  have hΛ_bound : ∀ k : ℕ, Λseq k ∈ Metric.closedBall 0 M := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    change ‖MeasureTheory.Lp.toDual ℂ unitCircleMeasure p q (g k)‖ ≤ M
    rw [(MeasureTheory.Lp.toDual ℂ unitCircleMeasure p q).norm_map (g k),
      Lp.norm_def, eLpNorm_congr_ae (hu_r_memLp k).coeFn_toLp]
    exact ENNReal.toReal_mono hu.hardyNorm_lt_top.ne (hu_r_norm k)
  let K : Set (WeakDual ℂ (Lp ℂ q unitCircleMeasure)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (Lp ℂ q unitCircleMeasure)) M
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall 0 M
  obtain ⟨Λ_w, hΛ_w_mem, hclust⟩ := hK_compact.exists_mapClusterPt (f := atTop)
    (u := fun k ↦ (Λseq k).toWeakDual)
    (tendsto_principal.mpr (Eventually.of_forall fun k ↦ by
      change (Λseq k).toWeakDual.toStrongDual ∈ Metric.closedBall 0 M
      rw [StrongDual.toStrongDual_toWeakDual]
      exact hΛ_bound k))
  let Λ : StrongDual ℂ (Lp ℂ q unitCircleMeasure) := Λ_w.toStrongDual
  have hΛ_norm : ‖Λ‖ ≤ M := by
    have hmem : Λ ∈ Metric.closedBall 0 M := hΛ_w_mem
    rwa [mem_closedBall_zero_iff] at hmem
  obtain ⟨ψ_Lp, hψ_norm, hψ_repr⟩ := exists_dual_repr (p := p) hq_top Λ
  refine ⟨ψ_Lp, Lp.memLp ψ_Lp, ?_, ?_⟩
  · rw [← hM_eq, ← Lp.eNorm_def, eNorm_eq_nnNorm]
    calc (‖ψ_Lp‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖ψ_Lp‖ :=
          (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
      _ = ENNReal.ofReal ‖Λ‖ := by rw [hψ_norm]
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hΛ_norm
  · have hψ_int : Integrable (ψ_Lp : ℂ → ℂ) unitCircleMeasure := (Lp.memLp ψ_Lp).integrable hp.le
    refine eq_alphaBetaPoissonIntegral_of_radialFourierCoeff_eq
      hu.isAlphaBetaHarmonic.continuousOn hψ_int fun n r' hr' ↦ ?_
    obtain ⟨d, hd⟩ := radialFourierCoeff_alphaBetaHarmonic_eq hαβ hu.isAlphaBetaHarmonic n
    have htend_d : Tendsto (fun k ↦ radialFourierCoeff u n (r k)) atTop (𝓝 d) := by
      have heq : (fun k ↦ radialFourierCoeff u n (r k)) =
          fun k ↦ d * (r k : ℂ) ^ n.natAbs * hypergeomKernelMode α β n (((r k) ^ 2 : ℝ) : ℂ) :=
        funext fun k ↦ hd (r k) (hr_mem k)
      rw [heq]
      have h1 : Tendsto (fun k ↦ (r k : ℂ) ^ n.natAbs) atTop (𝓝 ((1 : ℂ) ^ n.natAbs)) :=
        (((continuous_ofReal.pow n.natAbs).continuousAt (x := 1)).tendsto.mono_left
          nhdsWithin_le_nhds).comp hr_tendsto
      have h2 := (tendsto_hypergeomKernelMode_one hαβ n).comp hr_tendsto
      simpa using (tendsto_const_nhds.mul h1).mul h2
    have he_memLp : MemLp (fun ζ : ℂ ↦ ζ ^ (-n)) q unitCircleMeasure :=
      memLp_of_continuousOn_unitCircleSet (continuousOn_zpow_unitCircleSet (-n)) q
    let fn : Lp ℂ q unitCircleMeasure := he_memLp.toLp (fun ζ : ℂ ↦ ζ ^ (-n))
    have hΛk_fn : ∀ k : ℕ, Λseq k fn = radialFourierCoeff u n (r k) := fun k ↦ by
      dsimp only [Λseq]
      rw [MeasureTheory.Lp.toDual_apply, radialFourierCoeff_apply]
      refine integral_congr_ae ?_
      filter_upwards [(hu_r_memLp k).coeFn_toLp, he_memLp.coeFn_toLp] with ζ h1 h2
      rw [h1, h2]
    have hΛ_fn : Λ fn = ∫ ζ, ψ_Lp ζ * ζ ^ (-n) ∂unitCircleMeasure := by
      rw [← hψ_repr fn]
      refine integral_congr_ae ?_
      filter_upwards [he_memLp.coeFn_toLp] with ζ hζ
      rw [hζ]
    have hclust_eval : MapClusterPt (Λ fn) atTop (fun k ↦ Λseq k fn) := by
      have hcont_ev : Continuous (fun φ : WeakDual ℂ (Lp ℂ q unitCircleMeasure) ↦ φ fn) :=
        WeakBilin.eval_continuous _ fn
      have h := hcont_ev.continuousAt.mapClusterPt (mapClusterPt_def.mp hclust)
      rw [← mapClusterPt_comp] at h
      simpa only [Function.comp_def, Λ, WeakDual.toStrongDual_apply,
        StrongDual.toWeakDual_apply] using h
    have hd_eq : ∫ ζ, ψ_Lp ζ * ζ ^ (-n) ∂unitCircleMeasure = d := by
      rw [← hΛ_fn]
      exact mapClusterPt_eq_of_tendsto hclust_eval (by simpa only [hΛk_fn] using htend_d)
    rw [hd r' hr', radialFourierCoeff_alphaBetaPoissonIntegral α β hψ_int n hr', hd_eq]

/-- Poisson integral representation for `h^p_{\alpha,\beta}(\mathbb{D})`:
for admissible parameters `(\alpha, \beta)` and `1 < p \le \infty`, every
`u \in h^p_{\alpha,\beta}(\mathbb{D})` is uniquely represented in `L^p(\mathbb{T})` as
`u = P_{\alpha,\beta}[\psi]`. -/
theorem theorem_ReprLp {α β : ℂ} (hαβ : IsAdmissibleParams α β)
    {p : ℝ≥0∞} (hp : 1 < p) {u : ℂ → ℂ} (hu : IsInAlphaBetaHardySpace α β p u) :
    ∃! ψ : Lp ℂ p unitCircleMeasure,
      ∀ z ∈ openUnitDisk, u z = alphaBetaPoissonIntegral α β ψ z := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  obtain ⟨ψ₀, hψ₀_memLp, _, hψ₀_eq⟩ := theorem_ReprLp_exists_and_norm_le hαβ hp hu
  refine ⟨hψ₀_memLp.toLp ψ₀, fun z hz ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · rw [hψ₀_eq z hz]
    exact (alphaBetaPoissonIntegral_congr_ae hψ₀_memLp.coeFn_toLp z).symm
  · apply Lp.ext
    refine alphaBetaPoissonIntegral_unique_ae hαβ ((Lp.memLp ψ').integrable hp.le)
      ((Lp.memLp _).integrable hp.le) fun z hz ↦ ?_
    rw [← hψ' z hz, hψ₀_eq z hz]
    exact (alphaBetaPoissonIntegral_congr_ae hψ₀_memLp.coeFn_toLp z).symm

/-- Function-level form of the Poisson integral representation on `h^p_{\alpha,\beta}(\mathbb{D})`:
existence of `\psi \in L^p(\mathbb{T})` with `u = P_{\alpha,\beta}[\psi]` and a.e.-uniqueness. -/
theorem theorem_ReprLp_fun {α β : ℂ} (hαβ : IsAdmissibleParams α β)
    {p : ℝ≥0∞} (hp : 1 < p) {u : ℂ → ℂ} (hu : IsInAlphaBetaHardySpace α β p u) :
    ∃ ψ : ℂ → ℂ, MemLp ψ p unitCircleMeasure ∧
      (∀ z ∈ openUnitDisk, u z = alphaBetaPoissonIntegral α β ψ z) ∧
      ∀ ψ' : ℂ → ℂ, MemLp ψ' p unitCircleMeasure →
        (∀ z ∈ openUnitDisk, u z = alphaBetaPoissonIntegral α β ψ' z) →
        ψ' =ᵐ[unitCircleMeasure] ψ := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  obtain ⟨ψ, hψ_memLp, _, hψ_eq⟩ := theorem_ReprLp_exists_and_norm_le hαβ hp hu
  refine ⟨ψ, hψ_memLp, hψ_eq, fun ψ' hψ'_memLp hψ'_eq ↦ ?_⟩
  exact alphaBetaPoissonIntegral_unique_ae hαβ (hψ'_memLp.integrable hp.le)
    (hψ_memLp.integrable hp.le) fun z hz ↦ by rw [← hψ'_eq z hz, hψ_eq z hz]

/-- Every `(\alpha, \beta)`-harmonic function continuous on the closed unit disc is reproduced on
`\mathbb{D}` by the `(\alpha, \beta)`-Poisson integral of its boundary values. -/
theorem alphaBetaPoissonIntegral_eq_of_continuousOn_closedBall {α β : ℂ}
    (hαβ : IsAdmissibleParams α β) {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u)
    (hcont : ContinuousOn u (Metric.closedBall 0 1)) :
    ∀ z ∈ openUnitDisk, u z = alphaBetaPoissonIntegral α β u z := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hsub : unitCircleSet ⊆ Metric.closedBall (0 : ℂ) 1 := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, mem_unitCircleSet_iff.mp hζ]
  have hu_int : Integrable u unitCircleMeasure :=
    (memLp_of_continuousOn_unitCircleSet (hcont.mono hsub) 1).integrable le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hcont.norm
  refine eq_alphaBetaPoissonIntegral_of_radialFourierCoeff_eq hu.continuousOn hu_int
    fun n r hr ↦ ?_
  obtain ⟨d, hd⟩ := radialFourierCoeff_alphaBetaHarmonic_eq hαβ hu n
  have htend_rhs : Tendsto (fun t : ℝ ↦ radialFourierCoeff u n t) (𝓝[<] 1) (𝓝 d) := by
    refine Tendsto.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact (hd t ⟨ht.1.le, ht.2⟩).symm) ?_
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ n.natAbs) (𝓝[<] 1) (𝓝 ((1 : ℂ) ^ n.natAbs)) :=
      ((continuous_ofReal.pow n.natAbs).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.mul h1).mul (tendsto_hypergeomKernelMode_one hαβ n)
  have htend_lhs : Tendsto (fun t : ℝ ↦ radialFourierCoeff u n t) (𝓝[<] 1)
      (𝓝 (∫ ζ, u ζ * ζ ^ (-n) ∂unitCircleMeasure)) := by
    simp_rw [radialFourierCoeff_apply]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M 0) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hmaps : MapsTo (fun ζ : ℂ ↦ (t : ℂ) * ζ) unitCircleSet (Metric.closedBall 0 1) :=
        fun ζ hζ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, mem_unitCircleSet_iff.mp hζ, mul_one]
          exact ht.2.le
      exact aestronglyMeasurable_of_continuousOn_unitCircleSet
        ((hcont.comp (continuousOn_const.mul continuousOn_id) hmaps).mul
          (continuousOn_zpow_unitCircleSet (-n)))
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hmem : (t : ℂ) * ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le, mem_unitCircleSet_iff.mp hζ, mul_one]
        exact ht.2.le
      rw [norm_mul, norm_zpow, mem_unitCircleSet_iff.mp hζ, one_zpow, mul_one]
      exact (hM ⟨(t : ℂ) * ζ, hmem, rfl⟩).trans (le_max_left M 0)
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hlim_arg : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝[<] 1)
          (𝓝[Metric.closedBall 0 1] ζ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * ζ) := continuous_ofReal.mul continuous_const
          simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, mem_unitCircleSet_iff.mp hζ, mul_one]
          exact ht.2.le
      exact ((hcont ζ (hsub hζ)).tendsto.comp hlim_arg).mul_const (ζ ^ (-n))
  have hd_eq : ∫ ζ, u ζ * ζ ^ (-n) ∂unitCircleMeasure = d :=
    tendsto_nhds_unique htend_lhs htend_rhs
  rw [hd r hr, radialFourierCoeff_alphaBetaPoissonIntegral α β hu_int n hr, hd_eq]

end ReprLpTheorem

end Papers.arxiv_2312_06894

end
