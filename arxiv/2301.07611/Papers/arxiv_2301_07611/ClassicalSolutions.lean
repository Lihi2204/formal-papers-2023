module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.PeriodicLift
public import Papers.arxiv_2301_07611.PhaseRegularity
public import TauCeti.Analysis.PDE.Regularity.Classical
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
import Papers.arxiv_2301_07611.GradientRegularity
import Papers.arxiv_2301_07611.HessianHolder
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# Classical Solutions in Each Phase

Formalizes Theorem `thm:classical_sols_each_phase` (lines 1127–1160 of
`JMFM_resubmission.tex`, `arXiv:2301.07611v2`) under standard Lean
axioms: when `M ∈ H¹(𝕋³)` is continuous with `∇M, ∇∂₃M ∈ L^q({M < ∂₃p})`, `PV_e ∈ L^q(𝕋³)` has
zero spatial mean (as used at `JMFM_resubmission.tex:1154`) with `∇PV_e ∈ L^q({M ≠ ∂₃p})`
(`q > 3`), the periodic lift `pLift` of any weak solution satisfies
$(-\Delta_h - \frac{1}{2}\partial_3^2) p = -PV_e + \frac{1}{2}\partial_3 M$ pointwise on
`{M < ∂₃p}` and $-\Delta p = -PV_e$ pointwise on `{∂₃p < M}`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set
open TopologicalSpace Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma twoPi_pos_cl : 0 < 2 * Real.pi := Real.two_pi_pos

/-! ### 1. Ball-Level Weak Identity for Zero-Mean Periodized Test Functions -/

private lemma l2ToHMinus1_periodizeW1p0ZeroMean_eq {PV_e : L2Torus}
    (hPV_zm : IsPeriodicZeroMean PV_e)
    {B : Opens (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB_sub : (B : Set _) ⊆ Metric.ball x₀ r) (hr_pi : r ≤ Real.pi) (φ : 𝓓(B, ℝ)) :
    let v_φ : TauCeti.W1p0 volume B 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    l2ToHMinus1 PV_e (periodizeW1p0ZeroMean hB_sub hr_pi v_φ) =
      ∫ x in (B : Set _), liftTorus (PV_e : T3 → ℝ) x * φ x := by
  intro v_φ
  let ψ := periodizeW1p0ZeroMean hB_sub hr_pi v_φ
  have hgrad_eq : gradH1 ψ.toH1 = gradH1 (periodizeTestFunc φ) := by
    dsimp only [ψ]
    rw [gradH1_periodizeW1p0ZeroMean, periodizeW1p0_ofTestFunction hB_sub hr_pi φ]
  have hpd_eq (j : Fin 3) :
      (partialDeriv j ψ.toH1).val = (partialDeriv j (periodizeTestFunc φ)).val := by
    refine Lp.ext (Eventually.of_forall fun z ↦ ?_)
    have hz := congrArg (fun g : T3 → EuclideanSpace ℝ (Fin 3) ↦ g z j) hgrad_eq
    simpa only [gradH1_apply] using hz
  have htoL2 : PeriodicSobolev.toL2 ψ.toH1 =
      periodicFluctProjL2 3 twoPi_pos_cl (PeriodicSobolev.toL2 (periodizeTestFunc φ)) := by
    refine eq_of_torusCoeff_eq_periodic twoPi_pos_cl (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_periodicFluctProjL2]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, PeriodicSobolev.toL2_apply]
        exact (isPeriodicZeroMean_iff _).1
          (by simpa only [PeriodicSobolev.toL2_apply] using ψ.zeroMean)
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
        have hkj : (k j : ℝ) ≠ 0 := Int.cast_ne_zero.2 hj
        have hsin := congrArg (fun f : L2Torus ↦ torusSinCoeff f k) (hpd_eq j)
        rw [torusSinCoeff_partialDeriv, torusSinCoeff_partialDeriv] at hsin
        simp only [hk, ↓reduceIte, PeriodicSobolev.toL2_apply]
        exact mul_left_cancel₀ hkj hsin
    · rw [torusSinCoeff_periodicFluctProjL2]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, PeriodicSobolev.toL2_apply, torusSinCoeff_zero]
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
        have hkj : -(k j : ℝ) ≠ 0 := neg_ne_zero.2 (Int.cast_ne_zero.2 hj)
        have hcos := congrArg (fun f : L2Torus ↦ torusCosCoeff f k) (hpd_eq j)
        rw [torusCosCoeff_partialDeriv, torusCosCoeff_partialDeriv] at hcos
        simp only [hk, ↓reduceIte, PeriodicSobolev.toL2_apply]
        exact mul_left_cancel₀ hkj hcos
  have hinner : l2ToHMinus1 PV_e ψ =
      ∫ z : T3, PV_e z * (periodizeTestFunc φ).val z ∂torusMeasure := by
    rw [l2ToHMinus1_apply, htoL2, real_inner_comm, inner_periodicFluctProjL2_left,
      real_inner_comm, periodicFluctProjL2_eq_self_of_zeroMean twoPi_pos_cl hPV_zm,
      PeriodicSobolev.toL2_apply, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [mul_comm])
  rw [hinner, ← periodizeW1p0_ofTestFunction hB_sub hr_pi φ,
    ← liftW1p_test_value_eq hB_sub hr_pi PV_e v_φ]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
  change liftTorus (PV_e : T3 → ℝ) x *
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x =
    liftTorus (PV_e : T3 → ℝ) x * φ x
  rw [hx]

private lemma memLp_phaseGradVec (M : H1Torus) (p : ZeroMeanH1Dot) :
    MemLp (fun z : T3 ↦ gradH1 p.toH1 z +
      ((1 / 2 : ℝ) * min0 (M.val z - (partialDeriv 2 p.toH1).val z)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 torusMeasure := by
  have hgrad_2 : MemLp (gradH1 p.toH1) 2 torusMeasure :=
    (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_gradH1 p.toH1)).2
      (by simpa only [real_inner_self_eq_norm_sq, sq] using
        integrable_inner_gradH1 p.toH1 p.toH1)
  have hdiff : MemLp (fun z : T3 ↦ M.val z - (partialDeriv 2 p.toH1).val z) 2 torusMeasure :=
    (Lp.memLp M.val).sub (Lp.memLp (partialDeriv 2 p.toH1).val)
  have hmin_2 : MemLp (fun z : T3 ↦ ((1 / 2 : ℝ) *
      min0 (M.val z - (partialDeriv 2 p.toH1).val z)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      2 torusMeasure := by
    refine MemLp.of_le_mul (c := 1) hdiff
      ((aestronglyMeasurable_const.mul (lipschitzWith_min0.continuous.comp_aestronglyMeasurable
        hdiff.aestronglyMeasurable)).smul_const _)
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    have hmin : |min0 (M.val z - (partialDeriv 2 p.toH1).val z)| ≤
        |M.val z - (partialDeriv 2 p.toH1).val z| := by
      rw [min0_apply]; rcases le_total (M.val z - (partialDeriv 2 p.toH1).val z) 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
    have hnn : 0 ≤ |min0 (M.val z - (partialDeriv 2 p.toH1).val z)| := abs_nonneg _
    linarith
  exact hgrad_2.add hmin_2

private lemma inner_add_smul_single_two (u w : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ⟪u + c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), w⟫_ℝ = ⟪u, w⟫_ℝ + c * w 2 := by
  rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, one_mul]

private lemma matrixBilinearForm_unsat_eq (w u : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.matrixBilinearForm unsatEllipticMatrix w u =
      w 0 * u 0 + w 1 * u 1 + (1 / 2 : ℝ) * (w 2 * u 2) := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, unsatEllipticMatrix_def,
    Fin.sum_univ_three]
  simp_rw [Matrix.mulVec_diagonal]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma real_inner_three_eq (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma unsat_integrand_eq (u w : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    ⟪u + ((1 / 2 : ℝ) * (m - u 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), w⟫_ℝ =
      TauCeti.PDE.matrixBilinearForm unsatEllipticMatrix w u + ((1 / 2 : ℝ) * m) * w 2 := by
  rw [inner_add_smul_single_two, real_inner_three_eq, matrixBilinearForm_unsat_eq]
  ring

private lemma unsat_integrand_eq_of_eq {u u' w : EuclideanSpace ℝ (Fin 3)} {m s : ℝ}
    (huu' : u' = u) (hs : s < 0) (hm : m - u 2 = s) :
    ⟪u + ((1 / 2 : ℝ) * min0 s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), w⟫_ℝ =
      TauCeti.PDE.matrixBilinearForm unsatEllipticMatrix w u' + ((1 / 2 : ℝ) * m) * w 2 := by
  rw [huu', ← hm, min0_apply, min_eq_left (hm ▸ hs.le)]
  exact unsat_integrand_eq u w m

private lemma matrixBilinearForm_one_eq (w u : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 3) (Fin 3) ℝ) w u = ⟪u, w⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec, real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma weakSolution_ball_integral_identity {M : H1Torus} {PV_e : L2Torus}
    (hPV_zm : IsPeriodicZeroMean PV_e) {p : ZeroMeanH1Dot}
    (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr_pi : r ≤ Real.pi)
    (φ : 𝓓((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let V : T3 → EuclideanSpace ℝ (Fin 3) := fun z ↦ gradH1 p.toH1 z +
      ((1 / 2 : ℝ) * min0 (M.val z - (partialDeriv 2 p.toH1).val z)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    ∫ x in (B : Set _), ⟪liftTorusVec V x,
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x⟫_ℝ =
      -∫ x in (B : Set _), liftTorus (PV_e : T3 → ℝ) x * φ x := by
  intro B V
  let v_φ : TauCeti.W1p0 volume B 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let ψ : ZeroMeanH1Dot := periodizeW1p0ZeroMean (B := B) subset_rfl hr_pi v_φ
  have hweak := (weakSolution_iff M.val (l2ToHMinus1 PV_e) p).1 hp ψ
  rw [ZeroMeanH1Dot.inner_eq_integral] at hweak
  have hint1 : Integrable (fun z : T3 ↦ ⟪gradH1 p.toH1 z, gradH1 ψ.toH1 z⟫_ℝ) torusMeasure :=
    integrable_inner_gradH1 p.toH1 ψ.toH1
  have hint2 : Integrable (fun z : T3 ↦ (1 / 2 : ℝ) *
      (min0 (M.val z - (partialDeriv 2 p.toH1).val z) *
        (partialDeriv 2 ψ.toH1).val z)) torusMeasure := by
    have hdiff : MemLp (fun z : T3 ↦ M.val z - (partialDeriv 2 p.toH1).val z) 2 torusMeasure :=
      (Lp.memLp M.val).sub (Lp.memLp (partialDeriv 2 p.toH1).val)
    have hmin : MemLp (fun z : T3 ↦ min0 (M.val z - (partialDeriv 2 p.toH1).val z)) 2
        torusMeasure := by
      refine MemLp.of_le_mul (c := 1) hdiff
        (lipschitzWith_min0.continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, min0_apply]
      rcases le_total (M.val z - (partialDeriv 2 p.toH1).val z) 0 with h | h <;> simp [h]
    exact (hmin.integrable_mul (Lp.memLp _)).const_mul _
  have hV_torus : ∫ x in (B : Set _), ⟪liftTorusVec V x,
        TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x⟫_ℝ =
      (∫ z : T3, ⟪gradH1 p.toH1 z, gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure) +
      (1 / 2 : ℝ) * ∫ z : T3, min0 (M.val z - (partialDeriv 2 p.toH1).val z) *
        (partialDeriv 2 ψ.toH1).val z ∂torusMeasure := by
    rw [liftW1p_test_zeroMean_eq (B := B) subset_rfl hr_pi (memLp_phaseGradVec M p) v_φ]
    change ∫ z : T3, ⟪V z, gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure = _
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change ⟪gradH1 p.toH1 z +
        ((1 / 2 : ℝ) * min0 (M.val z - (partialDeriv 2 p.toH1).val z)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ), gradH1 ψ.toH1 z⟫_ℝ = _
    rw [inner_add_smul_single_two, gradH1_apply, mul_assoc]
  rw [hV_torus, hweak, l2ToHMinus1_periodizeW1p0ZeroMean_eq hPV_zm (B := B) subset_rfl hr_pi φ]

/-! ### 2. Phasewise Classical PDE Proofs -/

private lemma classical_unsat_M_ibp {M : H1Torus} {M_cont : C(T3, ℝ)} {p : ZeroMeanH1Dot}
    {B : Opens (EuclideanSpace ℝ (Fin 3))} (hBO_unsat : B ≤ unsatPhaseOpens M_cont p)
    (hM3_ae : liftTorus (partialDeriv 2 M).val
      =ᵐ[volume.restrict (unsatPhaseOpens M_cont p : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
    (φ : 𝓓(B, ℝ)) :
    let v_φ : TauCeti.W1p0 volume B 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    let M3Lift :=
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val)
    ∫ x in (B : Set _), ((1 / 2 : ℝ) * liftTorus M.val x) *
        TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x 2 =
      -(1 / 2 : ℝ) * ∫ x in (B : Set _), M3Lift x * φ x := by
  intro v_φ M3Lift
  let φ_un : 𝓓(unsatPhaseOpens M_cont p, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBO_unsat⟩
  have hM_w := ((liftTorus_hasWeakFDerivOn (unsatPhaseOpens M_cont p) M).hasWeakLineDerivOn
    (EuclideanSpace.single 2 (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul φ_un
  have hM_eq : ∫ x, lineDeriv ℝ (φ_un : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
        liftTorus M.val x =
      -∫ x, (φ_un : _ → ℝ) x * liftTorus (partialDeriv 2 M).val x := by
    simpa [smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      liftTorusVec_apply, gradH1_apply] using hM_w
  have hlhs_grad : ∫ x in (B : Set _), ((1 / 2 : ℝ) * liftTorus M.val x) *
        TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x 2 =
      (1 / 2 : ℝ) * ∫ x, lineDeriv ℝ (φ_un : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
        liftTorus M.val x := by
    have hae : (fun x ↦ ((1 / 2 : ℝ) * liftTorus M.val x) *
          TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x 2)
        =ᵐ[volume.restrict (B : Set _)] fun x ↦ (1 / 2 : ℝ) *
          (lineDeriv ℝ (φ_un : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
            liftTorus M.val x) := by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B)
        2 φ] with x hx
      have hgx : TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x 2 =
          ∇ (φ : _ → ℝ) x 2 := by
        change TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x 2 = _
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx]
      rw [hgx, show ∇ (φ : _ → ℝ) x 2 =
          ⟪∇ (φ : _ → ℝ) x, EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ by
            rw [EuclideanSpace.inner_single_right]; simp,
        inner_gradient_left, ← ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
      change (1 / 2 : ℝ) * liftTorus M.val x *
          lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) =
        (1 / 2 : ℝ) * (lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
          liftTorus M.val x)
      ring
    rw [integral_congr_ae hae, integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        change lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
          liftTorus M.val x = 0
        rw [TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)),
          zero_mul])]
  have hrhs_M3 : ∫ x, (φ_un : _ → ℝ) x * liftTorus (partialDeriv 2 M).val x =
      ∫ x in (B : Set _), M3Lift x * φ x := by
    have hae : (fun x ↦ (φ_un : _ → ℝ) x * liftTorus (partialDeriv 2 M).val x)
        =ᵐ[volume.restrict (B : Set _)] fun x ↦ M3Lift x * φ x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBO_unsat hM3_ae] with x hx
      change (φ : _ → ℝ) x * liftTorus (partialDeriv 2 M).val x = M3Lift x * φ x
      rw [hx, mul_comm]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (B : Set _)) (fun x hx ↦ by
        change (φ : _ → ℝ) x * _ = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul]),
      integral_congr_ae hae]
  rw [hlhs_grad, hM_eq, hrhs_M3]; ring

private lemma classical_unsat_split {M : H1Torus} {M_cont : C(T3, ℝ)}
    (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    {p : ZeroMeanH1Dot} {G : C(T3, EuclideanSpace ℝ (Fin 3))}
    (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hball : Metric.ball x₀ r ⊆ unsatPhaseSet M_cont p)
    (φ : 𝓓((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let uB : TauCeti.W1p volume B 2 := liftW1p (Omega := B) Metric.isBounded_ball p.toH1
    let v_φ : TauCeti.W1p0 volume B 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    ∫ x in (B : Set _), ⟪liftTorusVec (fun z ↦ gradH1 p.toH1 z +
          ((1 / 2 : ℝ) * min0 (M.val z - (partialDeriv 2 p.toH1).val z)) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x,
        TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x⟫_ℝ =
      TauCeti.PDE.energyFormH1 (fun _ ↦ unsatEllipticMatrix) 0 0 uB
          (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) +
        ∫ x in (B : Set _), ((1 / 2 : ℝ) * liftTorus M.val x) *
          TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x 2 := by
  intro B uB v_φ
  have hp3_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ G z 2 :=
    hG_ae.mono fun z hz ↦ by simpa [gradH1_apply] using congrArg (fun v ↦ v 2) hz
  have hae : (fun x ↦ ⟪liftTorusVec (fun z ↦ gradH1 p.toH1 z +
          ((1 / 2 : ℝ) * min0 (M.val z - (partialDeriv 2 p.toH1).val z)) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x,
        TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x⟫_ℝ)
      =ᵐ[volume.restrict (B : Set _)]
      fun x ↦ TauCeti.PDE.matrixBilinearForm unsatEllipticMatrix
          (TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x) (TauCeti.W1p.gradient uB x) +
        ((1 / 2 : ℝ) * liftTorus M.val x) *
          TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x 2 := by
    filter_upwards [liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball p.toH1,
      ae_restrict_of_ae (ae_liftTorus hM_cont), ae_restrict_of_ae (ae_liftTorus hp3_ae),
      ae_restrict_mem B.isOpen.measurableSet] with x hgu hxM hxp hxB
    have hlt : M.val (toTorus x) - (partialDeriv 2 p.toH1).val (toTorus x) < 0 := by
      rw [hxM, hxp, sub_neg]
      simpa [mem_unsatPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hball hxB
    rw [liftTorusVec_apply, liftTorus_apply]
    exact unsat_integrand_eq_of_eq (hgu.trans (liftTorusVec_apply _ x)) hlt
      (congrArg (fun t ↦ M.val (toTorus x) - t) (gradH1_apply p.toH1 (toTorus x) 2))
  have hcomp_v (j : Fin 3) : MemLp (fun x ↦
        TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x j)
      2 (volume.restrict (B : Set _)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (Lp.memLp _)
  have hcomp_u (j : Fin 3) : MemLp (fun x ↦ TauCeti.W1p.gradient uB x j)
      2 (volume.restrict (B : Set _)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (Lp.memLp _)
  have hi_e : IntegrableOn (fun x ↦ TauCeti.PDE.matrixBilinearForm unsatEllipticMatrix
      (TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x) (TauCeti.W1p.gradient uB x))
      (B : Set _) volume := by
    simp_rw [matrixBilinearForm_unsat_eq]
    exact (((hcomp_v 0).integrable_mul (hcomp_u 0)).add
      ((hcomp_v 1).integrable_mul (hcomp_u 1))).add
      (((hcomp_v 2).integrable_mul (hcomp_u 2)).const_mul _)
  have hi_M : IntegrableOn (fun x ↦ ((1 / 2 : ℝ) * liftTorus M.val x) *
      TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x 2) (B : Set _) volume :=
    ((memLp_liftTorus_of_isBounded Metric.isBounded_ball (Lp.memLp M.val)).const_mul _
      |>.integrable_mul (hcomp_v 2))
  rw [integral_congr_ae hae, integral_add hi_e hi_M,
    ← TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral (a := fun _ ↦ unsatEllipticMatrix)]

private lemma classical_unsat_rhs_comb {M : H1Torus} {M_cont : C(T3, ℝ)} {PV_e : L2Torus}
    {p : ZeroMeanH1Dot} {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hBO_unsat : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) ≤
      unsatPhaseOpens M_cont p)
    (hBO_nonInt : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) ≤
      nonInterfaceOpens M_cont p)
    (hPV_ae : liftTorus (PV_e : T3 → ℝ) =ᵐ[volume.restrict (nonInterfaceOpens M_cont p : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
    (hM3_ae : liftTorus (partialDeriv 2 M).val
      =ᵐ[volume.restrict (unsatPhaseOpens M_cont p : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
    (φ : 𝓓((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let PVLift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ))
    let M3Lift :=
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val)
    ∫ x in (B : Set _), (-PVLift x + (1 / 2 : ℝ) * M3Lift x) * φ x =
      -(∫ x in (B : Set _), PVLift x * φ x) +
        (1 / 2 : ℝ) * ∫ x in (B : Set _), M3Lift x * φ x := by
  intro B PVLift M3Lift
  have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 (volume.restrict (B : Set _)) :=
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict (B : Set _)
  have hpv_int : Integrable (fun x ↦ PVLift x * φ x) (volume.restrict (B : Set _)) :=
    ((memLp_liftTorus_of_isBounded Metric.isBounded_ball
        (Lp.memLp PV_e)).integrable_mul hφ_mem).congr
      ((ae_restrict_of_ae_restrict_of_subset hBO_nonInt hPV_ae).mono fun x hx ↦ by
        change liftTorus (PV_e : T3 → ℝ) x * φ x = PVLift x * φ x; rw [hx])
  have hm3_lp : MemLp ((partialDeriv 2 M).val : T3 → ℝ) 2 torusMeasure :=
    Lp.memLp (partialDeriv 2 M).val
  have hm3_int : Integrable (fun x ↦ M3Lift x * φ x) (volume.restrict (B : Set _)) :=
    ((memLp_liftTorus_of_isBounded Metric.isBounded_ball hm3_lp).integrable_mul hφ_mem).congr
      ((ae_restrict_of_ae_restrict_of_subset hBO_unsat hM3_ae).mono fun x hx ↦ by
        change liftTorus (partialDeriv 2 M).val x * φ x = M3Lift x * φ x; rw [hx])
  have hpv_neg : Integrable (fun x ↦ -(PVLift x * φ x)) (volume.restrict (B : Set _)) :=
    hpv_int.neg
  rw [show (fun x ↦ (-PVLift x + (1 / 2 : ℝ) * M3Lift x) * φ x) =
      fun x ↦ -(PVLift x * φ x) + (1 / 2 : ℝ) * (M3Lift x * φ x) from funext fun _ ↦ by ring,
    integral_add hpv_neg (hm3_int.const_mul _), integral_neg, integral_const_mul]

private lemma classical_unsat_pde {M : H1Torus} {M_cont : C(T3, ℝ)}
    (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    {PV_e : L2Torus} (hPV_zm : IsPeriodicZeroMean PV_e)
    {p : ZeroMeanH1Dot} (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    {G : C(T3, EuclideanSpace ℝ (Fin 3))} (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G)
    {pLift' : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hpLift'_ae : liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift')
    (hpLift'_cd2 : ContDiffOn ℝ 2 pLift' (nonInterfaceSet M_cont p))
    (hPV_cont_set : ContinuousOn
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
      (nonInterfaceSet M_cont p))
    (hPV_ae : liftTorus (PV_e : T3 → ℝ) =ᵐ[volume.restrict (nonInterfaceOpens M_cont p : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
    (hM3_cont_set : ContinuousOn
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
      (unsatPhaseSet M_cont p))
    (hM3_ae : liftTorus (partialDeriv 2 M).val
      =ᵐ[volume.restrict (unsatPhaseOpens M_cont p : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ unsatPhaseSet M_cont p) :
    let PVLift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ));
    let M3Lift :=
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val);
    -TauCeti.PDE.divMatrixGradient (fun _ ↦ Matrix.diagonal ![1, 1, (1 / 2 : ℝ)]) pLift' x₀ =
      -PVLift x₀ + (1 / 2 : ℝ) * M3Lift x₀ ∧
    -(fderiv ℝ (fun y ↦ fderiv ℝ pLift' y (EuclideanSpace.single 0 (1 : ℝ))) x₀
        (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun y ↦ fderiv ℝ pLift' y (EuclideanSpace.single 1 (1 : ℝ))) x₀
        (EuclideanSpace.single 1 (1 : ℝ)) +
      (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ pLift' y (EuclideanSpace.single 2 (1 : ℝ))) x₀
        (EuclideanSpace.single 2 (1 : ℝ))) = -PVLift x₀ + (1 / 2 : ℝ) * M3Lift x₀ := by
  intro PVLift M3Lift
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hu_open : IsOpen (unsatPhaseSet M_cont p) := hphase.1
  obtain ⟨R₀, hR₀, hR₀u⟩ := Metric.isOpen_iff.1 hu_open x₀ hx₀
  let r : ℝ := min R₀ Real.pi
  have hr : 0 < r := lt_min hR₀ Real.pi_pos
  have hr_pi : r ≤ Real.pi := min_le_right R₀ Real.pi
  have hball : Metric.ball x₀ r ⊆ unsatPhaseSet M_cont p :=
    (Metric.ball_subset_ball (min_le_left R₀ Real.pi)).trans hR₀u
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hBO_unsat : B ≤ unsatPhaseOpens M_cont p := by
    intro x hx
    change x ∈ (unsatPhaseOpens M_cont p : Set _)
    rw [hphase.2.2.2.1]
    exact hball hx
  have hBO_nonInt : B ≤ nonInterfaceOpens M_cont p :=
    hBO_unsat.trans (unsatPhaseOpens_le_nonInterfaceOpens M_cont p)
  let uB : TauCeti.W1p volume B 2 := liftW1p (Omega := B) Metric.isBounded_ball p.toH1
  have hpLift_eq_val : liftTorus (p.toH1.val : T3 → ℝ) =ᵐ[volume] pLift' := by
    simpa only [PeriodicSobolev.toL2_apply] using hpLift'_ae
  have huB_ae : TauCeti.W1p.value uB =ᵐ[volume.restrict (B : Set _)] pLift' :=
    (liftW1p_value_ae (Omega := B) Metric.isBounded_ball p.toH1).trans
      (ae_restrict_of_ae hpLift_eq_val)
  have hpLift_cd2_B : ContDiffOn ℝ 2 pLift' B :=
    hpLift'_cd2.mono (hball.trans (nonInterfaceSet_eq_union M_cont p ▸ Set.subset_union_left))
  have h_weak_B : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ unsatEllipticMatrix) 0 0 uB
          (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ x in (B : Set _), (-PVLift x + (1 / 2 : ℝ) * M3Lift x) * φ x := by
    intro φ
    have hweak_ball := weakSolution_ball_integral_identity hPV_zm hp hr_pi φ
    have hM_ibp := classical_unsat_M_ibp hBO_unsat hM3_ae φ
    have hsplit := classical_unsat_split hM_cont hG_ae hball φ
    have hPV_eq : -∫ x in (B : Set _), liftTorus (PV_e : T3 → ℝ) x * φ x =
        -∫ x in (B : Set _), PVLift x * φ x := by
      congr 1; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBO_nonInt hPV_ae] with x hx
      rw [hx]
    have hrhs_comb := classical_unsat_rhs_comb hBO_unsat hBO_nonInt hPV_ae hM3_ae φ
    have h_step := hweak_ball.trans hPV_eq
    have h_diff := (eq_sub_of_add_eq hsplit.symm).trans (congrArg₂ (· - ·) h_step hM_ibp)
    exact h_diff.trans (by rw [hrhs_comb]; ring)
  have hdiv_eq := TauCeti.PDE.divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    (A := unsatEllipticMatrix) (f := fun x ↦ -PVLift x + (1 / 2 : ℝ) * M3Lift x)
    hpLift_cd2_B ((hPV_cont_set.mono (hball.trans (nonInterfaceSet_eq_union M_cont p ▸
      Set.subset_union_left))).neg.add (continuousOn_const.mul (hM3_cont_set.mono hball)))
    huB_ae h_weak_B x₀ (Metric.mem_ball_self hr)
  have h1 : -TauCeti.PDE.divMatrixGradient (fun _ ↦ unsatEllipticMatrix) pLift' x₀ =
      -PVLift x₀ + (1 / 2 : ℝ) * M3Lift x₀ := by
    rw [hdiv_eq]; ring
  refine ⟨?_, ?_⟩
  · simpa only [unsatEllipticMatrix_def] using h1
  · rwa [divMatrixGradient_unsatEllipticMatrix hpLift_cd2_B (Metric.mem_ball_self hr)] at h1

private lemma classical_sat_pde {M : H1Torus} {M_cont : C(T3, ℝ)}
    (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    {PV_e : L2Torus} (hPV_zm : IsPeriodicZeroMean PV_e)
    {p : ZeroMeanH1Dot} (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    {G : C(T3, EuclideanSpace ℝ (Fin 3))} (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G)
    {pLift' : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hpLift'_ae : liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift')
    (hpLift'_cd2 : ContDiffOn ℝ 2 pLift' (nonInterfaceSet M_cont p))
    (hPV_cont_set : ContinuousOn
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
      (nonInterfaceSet M_cont p))
    (hPV_ae : liftTorus (PV_e : T3 → ℝ) =ᵐ[volume.restrict (nonInterfaceOpens M_cont p : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ satPhaseSet M_cont p) :
    let PVLift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ));
    -TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) pLift' x₀ =
      -PVLift x₀ ∧
    -Δ pLift' x₀ = -PVLift x₀ := by
  intro PVLift
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hs_open : IsOpen (satPhaseSet M_cont p) := hphase.2.1
  have hp3_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ G z 2 :=
    hG_ae.mono fun z hz ↦ by simpa [gradH1_apply] using congrArg (fun v ↦ v 2) hz
  obtain ⟨R₀, hR₀, hR₀s⟩ := Metric.isOpen_iff.1 hs_open x₀ hx₀
  let r : ℝ := min R₀ Real.pi
  have hr : 0 < r := lt_min hR₀ Real.pi_pos
  have hr_pi : r ≤ Real.pi := min_le_right R₀ Real.pi
  have hball : Metric.ball x₀ r ⊆ satPhaseSet M_cont p :=
    (Metric.ball_subset_ball (min_le_left R₀ Real.pi)).trans hR₀s
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hBO_sat : B ≤ satPhaseOpens M_cont p := by
    intro x hx
    change x ∈ (satPhaseOpens M_cont p : Set _)
    rw [hphase.2.2.2.2.1]
    exact hball hx
  have hBO_nonInt : B ≤ nonInterfaceOpens M_cont p :=
    hBO_sat.trans (satPhaseOpens_le_nonInterfaceOpens M_cont p)
  let uB : TauCeti.W1p volume B 2 := liftW1p (Omega := B) Metric.isBounded_ball p.toH1
  have hpLift_eq_val : liftTorus (p.toH1.val : T3 → ℝ) =ᵐ[volume] pLift' := by
    simpa only [PeriodicSobolev.toL2_apply] using hpLift'_ae
  have huB_ae : TauCeti.W1p.value uB =ᵐ[volume.restrict (B : Set _)] pLift' :=
    (liftW1p_value_ae (Omega := B) Metric.isBounded_ball p.toH1).trans
      (ae_restrict_of_ae hpLift_eq_val)
  have hpLift_cd2_B : ContDiffOn ℝ 2 pLift' B :=
    hpLift'_cd2.mono (hball.trans (nonInterfaceSet_eq_union M_cont p ▸ Set.subset_union_right))
  have h_weak_B : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 uB
          (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ x in (B : Set _), (-PVLift x) * φ x := by
    intro φ
    let v_φ : TauCeti.W1p0 volume B 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hweak_ball := weakSolution_ball_integral_identity hPV_zm hp hr_pi φ
    have hlhs_sat : ∫ x in (B : Set _), ⟪liftTorusVec (fun z ↦ gradH1 p.toH1 z +
            ((1 / 2 : ℝ) * min0 (M.val z - (partialDeriv 2 p.toH1).val z)) •
              EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x,
          TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x⟫_ℝ =
        TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 uB
          (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) := by
      rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral (a := fun _ ↦ 1)]
      refine integral_congr_ae ?_
      filter_upwards [liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball p.toH1,
        ae_restrict_of_ae (ae_liftTorus hM_cont), ae_restrict_of_ae (ae_liftTorus hp3_ae),
        ae_restrict_mem B.isOpen.measurableSet] with x hgu hxM hxp hxB
      have hgt : 0 < M.val (toTorus x) - (partialDeriv 2 p.toH1).val (toTorus x) := by
        rw [hxM, hxp, sub_pos]
        simpa [mem_satPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hball hxB
      change _ = TauCeti.PDE.matrixBilinearForm 1
        (TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x) (TauCeti.W1p.gradient uB x)
      rw [liftTorusVec_apply, min0_apply, min_eq_right hgt.le, mul_zero, zero_smul, add_zero,
        congrArg (fun u ↦ TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x) u)
          (hgu.trans (liftTorusVec_apply _ x)),
        matrixBilinearForm_one_eq]
    have hPV_eq : -∫ x in (B : Set _), liftTorus (PV_e : T3 → ℝ) x * φ x =
        ∫ x in (B : Set _), (-PVLift x) * φ x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBO_nonInt hPV_ae] with x hx
      rw [hx]; ring
    exact hlhs_sat.symm.trans (hweak_ball.trans hPV_eq)
  have hdiv_eq := TauCeti.PDE.divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    (A := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (f := fun x ↦ -PVLift x)
    hpLift_cd2_B (hPV_cont_set.mono (hball.trans (nonInterfaceSet_eq_union M_cont p ▸
      Set.subset_union_right))).neg huB_ae h_weak_B x₀ (Metric.mem_ball_self hr)
  have h1 : -TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) pLift' x₀ =
      -PVLift x₀ := by
    rw [hdiv_eq, neg_neg]
  exact ⟨h1, by
    rwa [divMatrixGradient_one_eq_laplacian hpLift_cd2_B (Metric.mem_ball_self hr)] at h1⟩

/-! ### 3. Classical Solutions in Each Phase (`thm:classical_sols_each_phase`) -/

/-- **Classical solutions in each phase** (`thm:classical_sols_each_phase`,
`JMFM_resubmission.tex:1127–1160`):
if `M ∈ H¹` is continuous with `∇M, ∇∂₃M ∈ L^q({M < ∂₃p})`, `PV_e ∈ L^q(𝕋³)` has zero spatial
mean (as used at `JMFM_resubmission.tex:1154`) with `∇PV_e ∈ L^q({M ≠ ∂₃p})` (`q > 3`), then the
periodic lift `pLift`
is `C^{2, 1-3/q}_{\mathrm{loc}}` away from `{M = ∂₃p}` and solves the classical PDEs
$(-\Delta_h - \frac{1}{2}\partial_3^2) p = -PV_e + \frac{1}{2}\partial_3 M$ in `{M < ∂₃p}` and
$-\Delta p = -PV_e$ in `{∂₃p < M}`. -/
theorem thm_classical_sols_each_phase {q : ℝ} (hq : 3 < q)
    (M : H1Torus) (M_cont : C(T3, ℝ)) (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    (PV_e : L2Torus) (hPV_zm : IsPeriodicZeroMean PV_e)
    (p : ZeroMeanH1Dot) (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    (hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (dM3 : T3 → EuclideanSpace ℝ (Fin 3))
    (hdM3_weak : TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)))
    (hdM3q : MemLp dM3 (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hPVq : MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure)
    (dPV : T3 → EuclideanSpace ℝ (Fin 3))
    (hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)))
    (hdPVq : MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z})) :
    let PVLift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ))
    let M3Lift :=
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val)
    ContinuousOn PVLift (nonInterfaceSet M_cont p) ∧
    (∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) PVLift T) ∧
    ContinuousOn M3Lift (unsatPhaseSet M_cont p) ∧
    (∀ x ∈ unsatPhaseSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) M3Lift T) ∧
    ∃ pLift : EuclideanSpace ℝ (Fin 3) → ℝ,
      liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
      ContDiff ℝ 1 pLift ∧
      liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), liftPartial3 p x = gradient pLift x 2) ∧
      ContDiffOn ℝ 2 pLift (nonInterfaceSet M_cont p) ∧
      (∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 - 3 / q)) (iteratedFDeriv ℝ 2 pLift) T) ∧
      (∀ x ∈ unsatPhaseSet M_cont p,
        -TauCeti.PDE.divMatrixGradient (fun _ ↦ Matrix.diagonal ![1, 1, (1 / 2 : ℝ)]) pLift x =
          -PVLift x + (1 / 2 : ℝ) * M3Lift x ∧
        -(fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 0 (1 : ℝ))) x
            (EuclideanSpace.single 0 (1 : ℝ)) +
          fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 1 (1 : ℝ))) x
            (EuclideanSpace.single 1 (1 : ℝ)) +
          (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 2 (1 : ℝ))) x
            (EuclideanSpace.single 2 (1 : ℝ))) = -PVLift x + (1 / 2 : ℝ) * M3Lift x) ∧
      (∀ x ∈ satPhaseSet M_cont p,
        -TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) pLift x =
          -PVLift x ∧
        -Δ pLift x = -PVLift x) := by
  intro PVLift M3Lift
  obtain ⟨G, -, hG_ae, -, -, -, -, -, -, -, -, -, -⟩ :=
    cor_phases_are_open hq M M_cont hM_cont PV_e p hp hMq hPVq
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hG2_cont : Continuous fun z : T3 ↦ G z 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp G.continuous
  let U_T3 : Set T3 := {z : T3 | M_cont z < G z 2}
  let N_T3 : Set T3 := {z : T3 | M_cont z ≠ G z 2}
  have hU_open : IsOpen U_T3 := isOpen_lt M_cont.continuous hG2_cont
  have hN_eq : N_T3 = {z : T3 | M_cont z < G z 2} ∪ {z : T3 | G z 2 < M_cont z} := by
    ext z; exact ne_iff_lt_or_gt
  have hN_open : IsOpen N_T3 :=
    hN_eq ▸ (isOpen_lt M_cont.continuous hG2_cont).union (isOpen_lt hG2_cont M_cont.continuous)
  have hp3_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ G z 2 :=
    hG_ae.mono fun z hz ↦ by simpa [gradH1_apply] using congrArg (fun v ↦ v 2) hz
  have hU_ae : {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z} =ᵐ[torusMeasure] U_T3 := by
    filter_upwards [hM_cont, hp3_ae] with z hzM hzp
    change (M.val z < (partialDeriv 2 p.toH1).val z) ↔ (M_cont z < G z 2)
    rw [hzM, hzp]
  have hN_ae : {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z} =ᵐ[torusMeasure] N_T3 := by
    filter_upwards [hM_cont, hp3_ae] with z hzM hzp
    change (M.val z ≠ (partialDeriv 2 p.toH1).val z) ↔ (M_cont z ≠ G z 2)
    rw [hzM, hzp]
  have hOm_U : (unsatPhaseOpens M_cont p : Set _) = toTorus ⁻¹' U_T3 := by
    rw [hphase.2.2.2.1]; ext x
    simp [U_T3, mem_unsatPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x]
  have hOm_N : (nonInterfaceOpens M_cont p : Set _) = toTorus ⁻¹' N_T3 := by
    rw [hphase.2.2.2.2.2]; ext x
    simp [N_T3, mem_nonInterfaceSet, liftPartial3_eq_of_ae_continuous hG_ae x]
  obtain ⟨hPV_cont, hPV_ae, hPV_hol⟩ :=
    preciseRepresentative_liftTorus_of_hasWeakFDerivOn hq hN_open hN_ae hOm_N hdPV_weak hdPVq
  obtain ⟨hM3_cont, hM3_ae, hM3_hol⟩ :=
    preciseRepresentative_liftTorus_of_hasWeakFDerivOn hq hU_open hU_ae hOm_U hdM3_weak hdM3q
  have hd3M_weak := hasWeakLineDerivOn_gradM_of_dM3 hdM3_weak
  obtain ⟨pLift', hpLift'_ae, hpLift'_cd, hpLift'_grad, hp3', hpLift'_cd2, hpLift'_hol⟩ :=
    lemma_Holder_cty_Hessian hq M M_cont hM_cont PV_e p hp hMq dM3 hd3M_weak hdM3q hPVq dPV
      hdPV_weak hdPVq
  have hPV_cont_set : ContinuousOn PVLift (nonInterfaceSet M_cont p) := by
    rwa [← hphase.2.2.2.2.2]
  have hPV_hol_set : ∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) PVLift T := by
    rwa [← hphase.2.2.2.2.2]
  have hM3_cont_set : ContinuousOn M3Lift (unsatPhaseSet M_cont p) := by
    rwa [← hphase.2.2.2.1]
  have hM3_hol_set : ∀ x ∈ unsatPhaseSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) M3Lift T := by
    rwa [← hphase.2.2.2.1]
  refine ⟨hPV_cont_set, hPV_hol_set, hM3_cont_set, hM3_hol_set, pLift', hpLift'_ae, hpLift'_cd,
    hpLift'_grad, hp3', hpLift'_cd2, hpLift'_hol, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · exact classical_unsat_pde hM_cont hPV_zm hp hG_ae hpLift'_ae hpLift'_cd2
      hPV_cont_set hPV_ae hM3_cont_set hM3_ae hx₀
  · exact classical_sat_pde hM_cont hPV_zm hp hG_ae hpLift'_ae hpLift'_cd2
      hPV_cont_set hPV_ae hx₀

/-- **General classical solutions in each phase (without zero-mean assumption on `PV_e`)**:
under the same hypotheses as `thm_classical_sols_each_phase` without `IsPeriodicZeroMean PV_e`,
separating `c := periodicMean PV_e` via `periodicFluctProjL2` gives
$(-\Delta_h - \frac{1}{2}\partial_3^2) p = -PV_e + \overline{PV}_e + \frac{1}{2}\partial_3 M$ in
`{M < ∂₃p}` and $-\Delta p = -PV_e + \overline{PV}_e$ in `{∂₃p < M}`. -/
theorem thm_classical_sols_each_phase_general {q : ℝ} (hq : 3 < q)
    (M : H1Torus) (M_cont : C(T3, ℝ)) (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    (PV_e : L2Torus)
    (p : ZeroMeanH1Dot) (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    (hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (dM3 : T3 → EuclideanSpace ℝ (Fin 3))
    (hdM3_weak : TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)))
    (hdM3q : MemLp dM3 (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hPVq : MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure)
    (dPV : T3 → EuclideanSpace ℝ (Fin 3))
    (hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)))
    (hdPVq : MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z})) :
    let PVLift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ))
    let M3Lift :=
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val)
    let c : ℝ := periodicMean PV_e
    ContinuousOn PVLift (nonInterfaceSet M_cont p) ∧
    (∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) PVLift T) ∧
    ContinuousOn M3Lift (unsatPhaseSet M_cont p) ∧
    (∀ x ∈ unsatPhaseSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) M3Lift T) ∧
    ∃ pLift : EuclideanSpace ℝ (Fin 3) → ℝ,
      liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
      ContDiff ℝ 1 pLift ∧
      liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), liftPartial3 p x = gradient pLift x 2) ∧
      ContDiffOn ℝ 2 pLift (nonInterfaceSet M_cont p) ∧
      (∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 - 3 / q)) (iteratedFDeriv ℝ 2 pLift) T) ∧
      (∀ x ∈ unsatPhaseSet M_cont p,
        -TauCeti.PDE.divMatrixGradient (fun _ ↦ Matrix.diagonal ![1, 1, (1 / 2 : ℝ)]) pLift x =
          -PVLift x + c + (1 / 2 : ℝ) * M3Lift x ∧
        -(fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 0 (1 : ℝ))) x
            (EuclideanSpace.single 0 (1 : ℝ)) +
          fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 1 (1 : ℝ))) x
            (EuclideanSpace.single 1 (1 : ℝ)) +
          (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 2 (1 : ℝ))) x
            (EuclideanSpace.single 2 (1 : ℝ))) = -PVLift x + c + (1 / 2 : ℝ) * M3Lift x) ∧
      (∀ x ∈ satPhaseSet M_cont p,
        -TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) pLift x =
          -PVLift x + c ∧
        -Δ pLift x = -PVLift x + c) := by
  intro PVLift M3Lift c
  let PV₀ : L2Torus := periodicFluctProjL2 3 twoPi_pos_cl PV_e
  have hPV₀_zm : IsPeriodicZeroMean PV₀ := isPeriodicZeroMean_periodicFluctProjL2 twoPi_pos_cl PV_e
  let hc_mem : MemLp (fun _ : T3 ↦ c) 2 torusMeasure := memLp_const c
  have hPV₀_sub : PV₀ = PV_e - hc_mem.toLp (fun _ ↦ c) := by
    refine eq_of_torusCoeff_eq_periodic twoPi_pos_cl (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_periodicFluctProjL2, torusCosCoeff_sub_periodic twoPi_pos_cl,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_cl).1 hc_mem.coeFn_toLp),
        torusCosCoeff_const]
      by_cases hn : n = 0
      · subst hn; simp [c, periodicMean_def]
      · simp [hn]
    · rw [torusSinCoeff_periodicFluctProjL2, torusSinCoeff_sub_periodic twoPi_pos_cl,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_cl).1 hc_mem.coeFn_toLp),
        torusSinCoeff_const, sub_zero]
      by_cases hn : n = 0
      · subst hn; simp [torusSinCoeff_zero]
      · simp [hn]
  have hPV₀_ae : (PV₀ : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ PV_e z - c := by
    rw [hPV₀_sub]
    filter_upwards [Lp.coeFn_sub PV_e (hc_mem.toLp (fun _ ↦ c)), hc_mem.coeFn_toLp] with z hz hc
    change (PV_e - hc_mem.toLp (fun _ ↦ c)) z = PV_e z - c
    rw [hz, Pi.sub_apply, hc]
  have hp₀ : weakSolution M.val (l2ToHMinus1 PV₀) p := by
    rw [weakSolution_iff] at hp ⊢
    intro φ
    rw [l2ToHMinus1_apply, inner_periodicFluctProjL2_eq_of_zeroMean twoPi_pos_cl PV_e
      (by simpa [PeriodicSobolev.toL2_apply] using φ.zeroMean)]
    simpa only [l2ToHMinus1_apply] using hp φ
  have hPV₀q : MemLp (PV₀ : T3 → ℝ) (ENNReal.ofReal q) torusMeasure :=
    (hPVq.sub (memLp_const c)).ae_eq hPV₀_ae.symm
  have hdPV₀_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV₀ : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hsub := (hdPV_weak.hasWeakLineDerivOn v).sub
      (TauCeti.hasWeakLineDerivOn_const c (μ := volume) (Ω := nonInterfaceOpens M_cont p) (v := v))
    have hae : (liftTorus (PV_e : T3 → ℝ) - fun _ ↦ c)
        =ᵐ[volume.restrict (nonInterfaceOpens M_cont p : Set _)] liftTorus (PV₀ : T3 → ℝ) := by
      refine ae_restrict_of_ae ((ae_liftTorus hPV₀_ae.symm).mono fun x hx ↦ ?_)
      change liftTorus (PV_e : T3 → ℝ) x - c = liftTorus (PV₀ : T3 → ℝ) x
      simpa only [liftTorus_apply] using hx
    refine (hsub.congr_ae hae).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    change innerSL ℝ (liftTorusVec dPV x) v - 0 = innerSL ℝ (liftTorusVec dPV x) v
    exact sub_zero _
  obtain ⟨hPV₀_cont, hPV₀_hol, hM3_cont, hM3_hol, pLift, hpLift_ae, hpLift_cd, hpLift_grad,
      hp3_eq, hpLift_cd2, hpLift_hol, hunsat_pde, hsat_pde⟩ :=
    thm_classical_sols_each_phase hq M M_cont hM_cont PV₀ hPV₀_zm p hp₀ hMq dM3 hdM3_weak hdM3q
      hPV₀q dPV hdPV₀_weak hdPVq
  obtain ⟨G, -, hG_ae, -, -, -, -, -, -, -, -, -, -⟩ :=
    cor_phases_are_open hq M M_cont hM_cont PV_e p hp hMq hPVq
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hn_open : IsOpen (nonInterfaceSet M_cont p) := hphase.2.2.1
  let PV₀Lift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV₀ : T3 → ℝ))
  have hPV₀_ae_res : liftTorus (PV₀ : T3 → ℝ) =ᵐ[volume.restrict (nonInterfaceSet M_cont p)]
      PV₀Lift := by
    rw [← hphase.2.2.2.2.2]
    exact TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative
      (nonInterfaceOpens M_cont p).isOpen hdPV₀_weak.locallyIntegrableOn
  have hPV_ae_res : liftTorus (PV_e : T3 → ℝ) =ᵐ[volume.restrict (nonInterfaceSet M_cont p)]
      PVLift := by
    rw [← hphase.2.2.2.2.2]
    exact TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative
      (nonInterfaceOpens M_cont p).isOpen hdPV_weak.locallyIntegrableOn
  have hPV_eq_on : Set.EqOn PVLift (fun x ↦ PV₀Lift x + c) (nonInterfaceSet M_cont p) := by
    intro x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hn_open x hx
    have hloc : LocallyIntegrableOn (liftTorus (PV₀ : T3 → ℝ))
        (nonInterfaceSet M_cont p) volume := by
      rw [← hphase.2.2.2.2.2]
      exact hdPV₀_weak.locallyIntegrableOn
    have hlim₀ : Tendsto (fun r ↦ ⨍ y in closedBall x r, liftTorus (PV₀ : T3 → ℝ) y)
        (𝓝[>] 0) (𝓝 (PV₀Lift x)) := by
      refine TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative
        (by simpa [nhdsWithin_eq_nhds.2 (hn_open.mem_nhds hx)] using hloc x hx)
        fun ε hε ↦ ?_
      have hnhds : {y | dist (PV₀Lift y) (PV₀Lift x) < ε / 2} ∩ nonInterfaceSet M_cont p ∈ 𝓝 x :=
        Filter.inter_mem
          ((hPV₀_cont.continuousAt (hn_open.mem_nhds hx)).preimage_mem_nhds
            (ball_mem_nhds (PV₀Lift x) (half_pos hε)))
          (hn_open.mem_nhds hx)
      obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 hnhds
      refine ⟨r, hr, PV₀Lift x, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun y hy ↦ (hr_ball hy).2) hPV₀_ae_res,
        self_mem_ae_restrict measurableSet_ball] with y hy hyr
      rw [hy]
      exact mem_closedBall_iff_norm.2 (le_of_lt (by
        simpa [Real.dist_eq, Real.norm_eq_abs] using
          lt_trans (hr_ball hyr).1 (half_lt_self hε)))
    have hev : (fun r ↦ ⨍ y in closedBall x r, liftTorus (PV_e : T3 → ℝ) y) =ᶠ[𝓝[>] 0]
        fun r ↦ (⨍ y in closedBall x r, liftTorus (PV₀ : T3 → ℝ) y) + c := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
      have hcb_sub : closedBall x r ⊆ nonInterfaceSet M_cont p :=
        (closedBall_subset_ball (lt_of_le_of_lt hr.2.le (half_lt_self hδ))).trans hsub
      have hint₀ : IntegrableOn (liftTorus (PV₀ : T3 → ℝ)) (closedBall x r) volume :=
        ((hPV₀_cont.mono hcb_sub).integrableOn_compact
          (isCompact_closedBall x r)).congr_fun_ae
          (ae_restrict_of_ae_restrict_of_subset hcb_sub hPV₀_ae_res.symm)
      have hae_cb : ∀ᵐ y ∂volume, y ∈ closedBall x r →
          liftTorus (PV_e : T3 → ℝ) y = liftTorus (PV₀ : T3 → ℝ) y + c :=
        (ae_liftTorus hPV₀_ae).mono fun y hy _ ↦ by
          simp only [liftTorus_apply]
          rw [hy, sub_add_cancel]
      have hfin : volume (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
      have hpos : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr.1).ne'
      rw [setAverage_congr_fun measurableSet_closedBall hae_cb, setAverage_eq, setAverage_eq,
        integral_add hint₀ (integrableOn_const hfin), setIntegral_const, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, mul_add, Measure.real,
        inv_mul_cancel_left₀ (ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩)]
    exact TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto
      ((hlim₀.add tendsto_const_nhds).congr' hev.symm)
  have hPV_cont : ContinuousOn PVLift (nonInterfaceSet M_cont p) :=
    (hPV₀_cont.add continuousOn_const).congr hPV_eq_on
  have hPV_hol : ∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) PVLift T := by
    intro x hx
    obtain ⟨T, hT, K, hK⟩ := hPV₀_hol x hx
    refine ⟨T ∩ nonInterfaceSet M_cont p, Filter.inter_mem hT (hn_open.mem_nhds hx), K,
      HolderOnWith.of_dist_le fun a ha b hb ↦ ?_⟩
    rw [hPV_eq_on ha.2, hPV_eq_on hb.2, Real.dist_eq,
      show (PV₀Lift a + c) - (PV₀Lift b + c) = PV₀Lift a - PV₀Lift b by ring]
    simpa only [Real.dist_eq] using hK.dist_le ha.1 hb.1
  refine ⟨hPV_cont, hPV_hol, hM3_cont, hM3_hol, pLift, hpLift_ae, hpLift_cd, hpLift_grad, hp3_eq,
    hpLift_cd2, hpLift_hol, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hPV₀x : PV₀Lift x = PVLift x - c := by
      rw [hPV_eq_on (nonInterfaceSet_eq_union M_cont p ▸ Set.mem_union_left _ hx)]; ring
    obtain ⟨h1, h2⟩ := hunsat_pde x hx
    change -TauCeti.PDE.divMatrixGradient (fun _ ↦ Matrix.diagonal ![1, 1, (1 / 2 : ℝ)]) pLift x =
        -PV₀Lift x + (1 / 2 : ℝ) * M3Lift x at h1
    change -(fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 0 (1 : ℝ))) x
        (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 1 (1 : ℝ))) x
        (EuclideanSpace.single 1 (1 : ℝ)) +
      (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ pLift y (EuclideanSpace.single 2 (1 : ℝ))) x
        (EuclideanSpace.single 2 (1 : ℝ))) = -PV₀Lift x + (1 / 2 : ℝ) * M3Lift x at h2
    rw [hPV₀x] at h1 h2
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  · have hPV₀x : PV₀Lift x = PVLift x - c := by
      rw [hPV_eq_on (nonInterfaceSet_eq_union M_cont p ▸ Set.mem_union_right _ hx)]; ring
    obtain ⟨h1, h2⟩ := hsat_pde x hx
    change -TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) pLift x =
        -PV₀Lift x at h1
    change -Δ pLift x = -PV₀Lift x at h2
    rw [hPV₀x] at h1 h2
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- Counterexample showing that the literal printed statement of `thm:classical_sols_each_phase`
(`JMFM_resubmission.tex:1127–1160`, `arXiv:2301.07611v2`) without `IsPeriodicZeroMean PV_e` fails:
taking $M \equiv 1$,
$PV_e \equiv 1$, $p = 0$, $q = 4 > 3$, $dM_3 = 0$, and $dPV = 0$, every stated hypothesis holds and
$0 \in \{\partial_3 p < M\}$, yet $-\Delta p(0) = 0 \neq -1 = -PV_e(0)$. -/
theorem errata_classical_sols_each_phase_nonzero_mean_counterexample :
    let q : ℝ := 4
    let M_cont : C(T3, ℝ) := ContinuousMap.const T3 (1 : ℝ)
    let M : H1Torus := ⟨(memLp_const (1 : ℝ)).toLp (fun _ : T3 ↦ (1 : ℝ)), by
      rw [memPeriodicSobolev_iff]
      refine summable_of_ne_finset_zero (s := {(0 : Fin 3 → ℤ)}) fun k hk ↦ ?_
      rw [Finset.mem_singleton] at hk
      rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_cl).1
          (memLp_const (1 : ℝ)).coeFn_toLp),
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_cl).1
          (memLp_const (1 : ℝ)).coeFn_toLp),
        torusCosCoeff_const, torusSinCoeff_const]
      simp [hk]⟩
    let PV_e : L2Torus := (memLp_const (1 : ℝ)).toLp (fun _ : T3 ↦ (1 : ℝ))
    let p : ZeroMeanH1Dot := 0
    let dM3 : T3 → EuclideanSpace ℝ (Fin 3) := 0
    let dPV : T3 → EuclideanSpace ℝ (Fin 3) := 0
    let pLift : EuclideanSpace ℝ (Fin 3) → ℝ := 0
    let PVLift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ))
    3 < q ∧
    ((M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont) ∧
    weakSolution M.val (l2ToHMinus1 PV_e) p ∧
    MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) ∧
    TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)) ∧
    MemLp dM3 (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) ∧
    MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure ∧
    TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)) ∧
    MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z}) ∧
    liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
    ContDiff ℝ 1 pLift ∧
    liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), liftPartial3 p x = gradient pLift x 2) ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ satPhaseSet M_cont p ∧
    -TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) pLift 0 ≠
      -PVLift 0 ∧
    -Δ pLift 0 ≠ -PVLift 0 := by
  intro q M_cont M PV_e p dM3 dPV pLift PVLift
  have hM_ae : (M.val : T3 → ℝ) =ᵐ[torusMeasure] fun _ : T3 ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hM_ae' : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont := hM_ae
  have hPV_ae : (PV_e : T3 → ℝ) =ᵐ[torusMeasure] fun _ : T3 ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hpdM_zero (j : Fin 3) : partialDeriv j M = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic twoPi_pos_cl (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_partialDeriv, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic twoPi_pos_cl]
      change -(k j : ℝ) * torusSinCoeff M.val k = 0
      rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_cl).1 hM_ae),
        torusSinCoeff_const, mul_zero]
    · rw [torusSinCoeff_partialDeriv, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic twoPi_pos_cl]
      change (k j : ℝ) * torusCosCoeff M.val k = 0
      rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_cl).1 hM_ae),
        torusCosCoeff_const]
      by_cases hk : k = 0 <;> simp [hk]
  have hgradM_ae : gradH1 M =ᵐ[torusMeasure] 0 := by
    filter_upwards [ae_all_iff.2 fun j : Fin 3 ↦
      (by rw [hpdM_zero j, PeriodicSobolev.val_zero]; exact Lp.coeFn_zero ℝ 2 torusMeasure :
        ((partialDeriv j M).val : T3 → ℝ) =ᵐ[torusMeasure] 0)] with z hz
    ext j
    rw [gradH1_apply, hz j]
    rfl
  have hp_dp2_zero : (partialDeriv 2 p.toH1).val = 0 := by
    change (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val = 0
    rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
  have hp_grad_ae : gradH1 p.toH1 =ᵐ[torusMeasure] 0 := by
    filter_upwards [ae_all_iff.2 fun j : Fin 3 ↦
      (by
        change ((partialDeriv j (0 : ZeroMeanH1Dot).toH1).val : T3 → ℝ) =ᵐ[torusMeasure] 0
        rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
        exact Lp.coeFn_zero ℝ 2 torusMeasure :
        ((partialDeriv j p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] 0)] with z hz
    ext j
    rw [gradH1_apply, hz j]
    rfl
  have hweak : weakSolution M.val (l2ToHMinus1 PV_e) p := by
    rw [weakSolution_iff]
    intro φ
    have hint1 : ∫ x : T3, min0 (M.val x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 φ.toH1).val x ∂torusMeasure = 0 := by
      have hae : (fun x : T3 ↦ min0 (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x) =ᵐ[torusMeasure] fun _ ↦ 0 := by
        filter_upwards [hM_ae, Lp.coeFn_zero ℝ 2 torusMeasure] with x hxM hz0
        rw [hp_dp2_zero, hz0]
        change min0 (M.val x - 0) * (partialDeriv 2 φ.toH1).val x = 0
        rw [hxM]
        simp [min0_apply]
      rw [integral_congr_ae hae, integral_zero]
    have hint2 : -l2ToHMinus1 PV_e φ = 0 := by
      rw [l2ToHMinus1_apply_eq_integral]
      have hφ_zm : ∫ x : T3, φ.toH1.val x ∂torusMeasure = 0 := by
        have h1 := φ.zeroMean
        rw [isPeriodicZeroMean_def, periodicMean_eq_inv_mul_integral twoPi_pos_cl,
          PeriodicSobolev.toL2_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (pow_ne_zero 3 twoPi_pos_cl.ne'))
      have hae : (fun x : T3 ↦ PV_e x * φ.toH1.val x) =ᵐ[torusMeasure]
          fun x : T3 ↦ φ.toH1.val x :=
        hPV_ae.mono fun x hx ↦ by dsimp only; rw [hx, one_mul]
      rw [integral_congr_ae hae, hφ_zm, neg_zero]
    rw [show p = 0 from rfl, inner_zero_left, zero_add, hint1, mul_zero, hint2]
  have hdM3_weak : TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)) := by
    have hae : (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unsatPhaseOpens M_cont p : Set _)]
        liftTorus (partialDeriv 2 M).val := by
      rw [hpdM_zero 2, PeriodicSobolev.val_zero]
      exact ae_restrict_of_ae ((ae_liftTorus (Lp.coeFn_zero ℝ 2 torusMeasure)).mono fun x hx ↦ by
        rw [liftTorus_apply, hx, Pi.zero_apply, Pi.zero_apply])
    refine (TauCeti.hasWeakFDerivOn_zero.congr_ae hae).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    simp [dM3, liftTorusVec_apply]
  have hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)) := by
    have hconst : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) 0 := by
      rw [TauCeti.hasWeakFDerivOn_iff]
      intro v
      exact TauCeti.hasWeakLineDerivOn_const 1
    have hae : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))
        =ᵐ[volume.restrict (nonInterfaceOpens M_cont p : Set _)]
        liftTorus (PV_e : T3 → ℝ) :=
      ae_restrict_of_ae ((ae_liftTorus hPV_ae).mono fun x hx ↦ by
        simp only [liftTorus_apply]
        exact hx.symm)
    refine (hconst.congr_ae hae).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [dPV, liftTorusVec_apply]
  have hpLift_ae : liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift := by
    rw [PeriodicSobolev.toL2_apply]
    change liftTorus (0 : ZeroMeanH1Dot).toH1.val =ᵐ[volume] pLift
    rw [ZeroMeanH1Dot.toH1_zero, PeriodicSobolev.val_zero]
    exact (ae_liftTorus (Lp.coeFn_zero ℝ 2 torusMeasure)).mono fun x hx ↦ by
      rw [liftTorus_apply, hx, Pi.zero_apply]
      rfl
  have hpLift_grad_ae : liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift := by
    filter_upwards [ae_liftTorus hp_grad_ae] with x hx
    rw [liftTorusVec_apply, hx, Pi.zero_apply]
    have hp0 : pLift = fun _ ↦ 0 := rfl
    simp [hp0]
  have hp_dp3_all (x : EuclideanSpace ℝ (Fin 3)) : liftPartial3 p x = gradient pLift x 2 := by
    have h1 : liftPartial3 p x = 0 := by
      rw [liftPartial3_def, hp_dp2_zero]
      have h0 : liftTorus ((0 : L2Torus) : T3 → ℝ) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) :=
        (ae_liftTorus (Lp.coeFn_zero ℝ 2 torusMeasure)).mono fun y hy ↦ by
          rw [liftTorus_apply, hy, Pi.zero_apply, Pi.zero_apply]
      exact TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt univ_mem
        ((locallyIntegrable_const (0 : ℝ) x).congr h0.symm)
        (by rwa [Measure.restrict_univ]) continuousAt_const
    have h2 : gradient pLift x 2 = 0 := by
      have hp0 : pLift = fun _ ↦ 0 := rfl
      simp [hp0]
    exact h1.trans h2.symm
  have hPVLift0 : PVLift 0 = 1 := by
    dsimp only [PVLift]
    have h1 : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) =ᵐ[volume]
        liftTorus (PV_e : T3 → ℝ) :=
      (ae_liftTorus hPV_ae).mono fun x hx ↦ by simp [liftTorus_apply, hx]
    refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt univ_mem
      ((locallyIntegrable_const (1 : ℝ) 0).congr h1) ?_ continuousAt_const
    rw [Measure.restrict_univ]
    exact h1.symm
  have hlap0 : -Δ pLift 0 = 0 := by
    have hp0 : pLift = fun _ ↦ 0 := rfl
    have h1 : Δ pLift 0 = 0 := by
      rw [← laplacianWithin_univ (E := EuclideanSpace ℝ (Fin 3)),
        laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis
          (f := pLift) (s := Set.univ) (e := 0) uniqueDiffOn_univ (mem_univ _)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h2 : iteratedFDerivWithin ℝ 2 pLift Set.univ 0 = 0 := by
        rw [hp0, iteratedFDerivWithin_univ]
        exact congrFun
          (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
            (by decide : 2 ≠ 0) (0 : ℝ))
          0
      rw [h2]
      rfl
    rw [h1, neg_zero]
  have hdiv0 : -TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) pLift 0 =
      0 := by
    have hp0 : pLift = fun _ ↦ 0 := rfl
    rw [divMatrixGradient_one_eq_laplacian (U := ⊤) (by rw [hp0]; exact contDiffOn_const)
      trivial]
    exact hlap0
  refine ⟨by norm_num, hM_ae', hweak, ?_, hdM3_weak, ?_, ?_, hdPV_weak, ?_, hpLift_ae,
    contDiff_const, hpLift_grad_ae, hp_dp3_all, ?_, ?_, ?_⟩
  · exact ((memLp_const (0 : EuclideanSpace ℝ (Fin 3))).ae_eq hgradM_ae.symm).restrict _
  · exact (memLp_const (0 : EuclideanSpace ℝ (Fin 3))).restrict _
  · exact (memLp_const (1 : ℝ)).ae_eq hPV_ae.symm
  · exact (memLp_const (0 : EuclideanSpace ℝ (Fin 3))).restrict _
  · rw [mem_satPhaseSet, hp_dp3_all 0]
    have hp0 : pLift = fun _ ↦ 0 := rfl
    simp [hp0, M_cont]
  · rw [hdiv0, hPVLift0]
    norm_num
  · rw [hlap0, hPVLift0]
    norm_num

end Papers.arxiv_2301_07611
