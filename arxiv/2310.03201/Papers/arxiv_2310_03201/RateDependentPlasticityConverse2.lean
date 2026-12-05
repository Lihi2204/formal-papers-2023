module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v1), https://arxiv.org/abs/2310.03201v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.RateDependentPlasticityConverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Converse Variational Recovery and Dual Existence for Rate-Dependent Plasticity

This module formalizes converse Euler–Lagrange and initial-condition recovery from the dual first
variation, $D = 0$ dual existence from strong $C^1$ primal solutions, and a non-vacuous
instantiation on the 3D unit ball $B(0, 1) \subset \mathbb{R}^3$ for Section 4 of Amit Acharya,
*A Hidden Convexity in Continuum Mechanics, with application to classical, continuous-time,
rate-(in)dependent plasticity* (`arXiv:2310.03201v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.primalEqs_and_ic_of_rateDependentFirstVariation_eq_zero`: converse
  recovery of all five interior equations and all four initial conditions from vanishing of
  `rateDependentFirstVariation` on admissible variations.
- `Papers.arxiv_2310_03201.rateDependentDual_zero_solution_of_primalSolution`: dual existence at
  $D = 0$ from any regular strong primal solution.
- `Papers.arxiv_2310_03201.exists_nontrivial_rateDependent_dual_zero_solution_on_unitBall3`:
  unconditional joint-hypothesis instantiation on `Metric.ball 0 1` (`ballGaussGreenBundle3 0 1`).

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 4 (,
  lines 351–364).

## Source notes

None in this module; see `Papers/arxiv_2310_03201/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2310_03201.RateDependentPlasticityDtP` for the Sec. 4 line-346 hardening-gradient
product-rule discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Converse variational recovery of interior equations and initial conditions -/

section ConverseRecovery

private lemma frobInnerCLM_single_one_apply (i j : Fin 3) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM (Matrix.single i j (1 : ℝ)) Q = Q i j := by
  rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
  rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hr.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp

private lemma continuous_matEntry_val (i j : Fin 3) :
    Continuous (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; exact (frobInnerCLM_single_one_apply i j Q).symm
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).continuous

private lemma contDiff_matEntry_val (i j : Fin 3) :
    ContDiff ℝ 1 (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; exact (frobInnerCLM_single_one_apply i j Q).symm
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).contDiff

private lemma hasFDerivAt_matEntry_val (i j : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j)
      (frobInnerCLM (Matrix.single i j (1 : ℝ))) A := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; exact (frobInnerCLM_single_one_apply i j Q).symm
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).hasFDerivAt

private lemma continuous_rdResiduals {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (bc : RateDependentSideConditions M) (U : RateDependentPrimalField M)
    (hreg : RateDependentRegularity law bc U) :
    (∀ i : Fin 3, Continuous (uncurry fun x t ↦ rdMomentumResidual law U x t i)) ∧
    (∀ i j : Fin 3, Continuous (uncurry fun x t ↦ rdPlasticFlowResidual law U x t i j)) ∧
    (∀ α : Fin M, Continuous (uncurry fun x t ↦ rdHardeningResidual law U x t α)) ∧
    (∀ i : Fin 3, Continuous (uncurry fun x t ↦ rdVelocityResidual U x t i)) ∧
    (∀ i j : Fin 3, Continuous (uncurry fun x t ↦ rdDeformationGradResidual U x t i j)) ∧
    (∀ i : Fin 3, Continuous (fun x ↦ law.rho0 x * (U.v x 0 i - bc.v0 x i))) ∧
    (∀ i j : Fin 3, Continuous (fun x ↦ U.P x 0 i j - bc.P0 x i j)) ∧
    (∀ α : Fin M, Continuous (fun x ↦ U.g x 0 α - bc.g0 x α)) ∧
    (∀ i : Fin 3, Continuous (fun x ↦ U.y x 0 i - bc.y0 x i)) := by
  obtain ⟨hrho, hN, hr, hh, -, -, hy0, hv0, hP0, hg0, hy, hv, hF, hP, hg⟩ :=
    (rateDependentRegularity_iff law bc U).mp hreg
  have hy_i : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.y x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hy
  have hv_i : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.v x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hv
  have hF_ij : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.F x t i j) := fun i j ↦
    (contDiff_matEntry_val i j).comp hF
  have hP_ij : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.P x t i j) := fun i j ↦
    (contDiff_matEntry_val i j).comp hP
  have hg_a : ∀ α : Fin M, ContDiff ℝ 1 (uncurry fun x t ↦ U.g x t α) := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp hg
  have hN_ij : ∀ i j : Fin 3,
      ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t) i j) := fun i j ↦
    (hN i j).comp (hF.prodMk hP)
  have hr_a : ∀ α : Fin M,
      Continuous (uncurry fun x t ↦ law.slipRate α (U.F x t) (U.P x t) (U.g x t)) := fun α ↦
    (hr α).comp (hF.continuous.prodMk (hP.continuous.prodMk hg.continuous))
  have hh_ab : ∀ α β : Fin M,
      Continuous (uncurry fun x t ↦ law.hardening α β (U.g x t)) := fun α β ↦
    (hh α β).comp hg.continuous
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun α ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_,
    fun i ↦ ?_, fun i j ↦ ?_, fun α ↦ ?_, fun i ↦ ?_⟩
  · have heq : (uncurry fun x t ↦ rdMomentumResidual law U x t i) =
        fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          law.rho0 p.1 * timePartial (fun z s ↦ U.v z s i) p.1 p.2 -
            ∑ j : Fin 3,
              spatialPartial j (fun z ↦ law.stressN (U.F z p.2) (U.P z p.2) i j) p.1 := by
      ext ⟨x, t⟩; simp [rdMomentumResidual_apply]
    rw [heq]
    exact ((hrho.continuous.comp continuous_fst).mul (continuous_uncurry_timePartial (hv_i i))).sub
      (continuous_finsetSum _ fun j _ ↦ continuous_uncurry_spatialPartial (hN_ij i j) j)
  · have heq : (uncurry fun x t ↦ rdPlasticFlowResidual law U x t i j) =
        fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          timePartial (fun z s ↦ U.P z s i j) p.1 p.2 -
            ∑ α : Fin M, law.slipRate α (U.F p.1 p.2) (U.P p.1 p.2) (U.g p.1 p.2) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P p.1 p.2 k j := by
      ext ⟨x, t⟩; simp [rdPlasticFlowResidual_apply]
    rw [heq]
    exact (continuous_uncurry_timePartial (hP_ij i j)).sub
      (continuous_finsetSum _ fun α _ ↦ ((hr_a α).mul continuous_const).mul
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hP_ij k j).continuous))
  · have heq : (uncurry fun x t ↦ rdHardeningResidual law U x t α) =
        fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          timePartial (fun z s ↦ U.g z s α) p.1 p.2 -
            ∑ β : Fin M, law.hardening α β (U.g p.1 p.2) *
              law.slipRate β (U.F p.1 p.2) (U.P p.1 p.2) (U.g p.1 p.2) := by
      ext ⟨x, t⟩; simp [rdHardeningResidual_apply]
    rw [heq]
    exact (continuous_uncurry_timePartial (hg_a α)).sub
      (continuous_finsetSum _ fun β _ ↦ (hh_ab α β).mul (hr_a β))
  · have heq : (uncurry fun x t ↦ rdVelocityResidual U x t i) =
        fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          timePartial (fun z s ↦ U.y z s i) p.1 p.2 - U.v p.1 p.2 i := by
      ext ⟨x, t⟩; simp [rdVelocityResidual_apply]
    rw [heq]
    exact (continuous_uncurry_timePartial (hy_i i)).sub (hv_i i).continuous
  · have heq : (uncurry fun x t ↦ rdDeformationGradResidual U x t i j) =
        fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          spatialPartial j (fun z ↦ U.y z p.2 i) p.1 - U.F p.1 p.2 i j := by
      ext ⟨x, t⟩; simp [rdDeformationGradResidual_apply]
    rw [heq]
    exact (continuous_uncurry_spatialPartial (hy_i i) j).sub (hF_ij i j).continuous
  · exact hrho.continuous.mul
      ((contDiff_spaceSlice (hv_i i) 0).continuous.sub
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hv0))
  · exact (contDiff_spaceSlice (hP_ij i j) 0).continuous.sub
      ((continuous_matEntry_val i j).comp hP0)
  · exact (contDiff_spaceSlice (hg_a α) 0).continuous.sub
      ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp hg0)
  · exact (contDiff_spaceSlice (hy_i i) 0).continuous.sub
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hy0)

private lemma intervalIntegral_eq_zero_of_Ioo {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, f t = 0) : (∫ t in (0 : ℝ)..T, f t) = 0 := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hf

private lemma test_pair_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) {T : ℝ} (hT : 0 < T)
    {rBulk : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hrBulk : Continuous (uncurry rBulk))
    {rInit : EuclideanSpace ℝ (Fin 3) → ℝ} (hrInit : Continuous rInit)
    (hpair : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      (∀ x, φ x T = 0) → (∀ x ∈ frontier Ω, ∀ t, φ x t = 0) →
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, rBulk x t * φ x t) +
        (∫ x in Ω, rInit x * φ x 0) = 0) :
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, rBulk x t = 0) ∧ (∀ x ∈ Ω, rInit x = 0) := by
  have hbulk : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, rBulk x t = 0 :=
    eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT hrBulk fun φ hφ_sm hφ_supp hφ_sub ↦ by
      have hφ_T : ∀ x, φ x T = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport
        (f := uncurry φ) (x := (x, T)) fun hm ↦ (hφ_sub hm).2.2.ne rfl
      have hφ_0 : ∀ x, φ x 0 = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport
        (f := uncurry φ) (x := (x, (0 : ℝ))) fun hm ↦ (hφ_sub hm).2.1.ne' rfl
      have hφ_bdry : ∀ x ∈ frontier Ω, ∀ t, φ x t = 0 := fun x hxf t ↦ by
        have hxnot : x ∉ Ω := by rw [← hΩ.interior_eq]; exact hxf.2
        exact image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (x, t))
          fun hm ↦ hxnot (hφ_sub hm).1
      have hsum := hpair φ hφ_sm hφ_supp hφ_T hφ_bdry
      have hi0 : (∫ x in Ω, rInit x * φ x 0) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [hφ_0 x]
      linarith
  refine ⟨hbulk, eq_zero_on_initial_of_integral_eq_zero hΩ hT hrInit
    fun φ hφ_sm hφ_supp hφ_T hφ_bdry ↦ ?_⟩
  have hsum := hpair φ hφ_sm hφ_supp hφ_T hφ_bdry
  have hb0 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, rBulk x t * φ x t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      intervalIntegral_eq_zero_of_Ioo hT.le fun t ht ↦ by rw [hbulk x hx t ht, zero_mul]
  linarith

private lemma admissible_of_smooth_test {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (_hφ_sm : ContDiff ℝ ∞ (uncurry φ))
    (hφ_T : ∀ x, φ x T = 0) (hφ_bdry : ∀ x ∈ frontier Ω, ∀ t, φ x t = 0)
    {δD : RateDependentDualField M}
    (hc_xi : ContDiff ℝ 1 (uncurry δD.xi)) (hc_gam : ContDiff ℝ 1 (uncurry δD.gamma))
    (hc_Phi : ContDiff ℝ 1 (uncurry δD.Phi)) (hc_Pi : ContDiff ℝ 1 (uncurry δD.Pi))
    (hc_Gam : ContDiff ℝ 1 (uncurry δD.CapGamma))
    (hsupp : ∀ x t, φ x t = 0 →
      δD.xi x t = 0 ∧ δD.gamma x t = 0 ∧ δD.Phi x t = 0 ∧ δD.Pi x t = 0 ∧ δD.CapGamma x t = 0) :
    IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD := by
  rw [isRateDependentAdmissibleVariation_iff]
  have hc1 : RateDependentDualC1 δD :=
    (rateDependentDualC1_iff δD).mpr ⟨hc_xi, hc_gam, hc_Phi, hc_Pi, hc_Gam⟩
  refine ⟨hc1,
    fun x _ i ↦ by simp [(hsupp x T (hφ_T x)).2.1],
    fun x _ i j ↦ by simp [(hsupp x T (hφ_T x)).2.2.2.1],
    fun x _ α ↦ by simp [(hsupp x T (hφ_T x)).2.2.2.2],
    fun x _ i ↦ by simp [(hsupp x T (hφ_T x)).1],
    fun x hxf _ t _ i ↦ by simp [(hsupp x t (hφ_bdry x hxf t)).2.1],
    fun x hxf _ t _ i j ↦ by simp [(hsupp x t (hφ_bdry x hxf t)).2.2.1]⟩

/-- Converse variational recovery for rate-dependent single-crystal plasticity: if $\Omega$ is open
and bounded, $T > 0$, $\rho_0(x) \ne 0$ on $\Omega$, and `rateDependentFirstVariation` vanishes
for every admissible variation $\delta D$, then a regular field $U$ satisfies all five interior
governing equations pointwise on $\Omega \times (0, T)$ and all four initial conditions pointwise
on $\Omega$. -/
theorem primalEqs_and_ic_of_rateDependentFirstVariation_eq_zero {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateDependentConstitutiveLaw M)
    (hrho : ∀ x ∈ Ω, law.rho0 x ≠ 0) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) (hreg : RateDependentRegularity law bc U)
    (hstat : ∀ δD : RateDependentDualField M,
      IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateDependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0) :
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdMomentumResidual law U x t i = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdPlasticFlowResidual law U x t i j = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, rdHardeningResidual law U x t α = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdVelocityResidual U x t i = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdDeformationGradResidual U x t i j = 0) ∧
    (∀ x ∈ Ω, ∀ i : Fin 3, U.y x 0 i = bc.y0 x i) ∧
    (∀ x ∈ Ω, ∀ i : Fin 3, U.v x 0 i = bc.v0 x i) ∧
    (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
    (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) := by
  obtain ⟨hc_mom, hc_flw, hc_hrd, hc_vel, hc_def, hc_icv, hc_icP, hc_icg, hc_icy⟩ :=
    continuous_rdResiduals law bc U hreg
  have hmom_icv : ∀ i₀ : Fin 3,
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, rdMomentumResidual law U x t i₀ = 0) ∧
      (∀ x ∈ Ω, law.rho0 x * (U.v x 0 i₀ - bc.v0 x i₀) = 0) := fun i₀ ↦
    test_pair_eq_zero hΩ hT (hc_mom i₀) (hc_icv i₀) fun φ hφ_sm _ hφ_T hφ_bdry ↦ by
      let δD : RateDependentDualField M :=
        { xi := 0, gamma := fun x t ↦ φ x t • EuclideanSpace.single i₀ 1,
          Phi := 0, Pi := 0, CapGamma := 0 }
      have hadm : IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
        admissible_of_smooth_test hφ_sm hφ_T hφ_bdry contDiff_const
          ((hφ_sm.of_le (by simp)).smul contDiff_const) contDiff_const contDiff_const
          contDiff_const fun x t h0 ↦ by simp [δD, h0]
      have hz := hstat δD hadm
      rw [rateDependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩ.measurableSet hbt hbtm hbd hbdm
        hT.le law bc U hreg δD hadm] at hz
      have hbt0 : (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, rdTractionBdryResidual DΩ law bc U x t i * δD.gamma x t i)
            ∂DΩ.boundaryMeasure) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          intervalIntegral_eq_zero_of_Ioo hT.le fun t _ ↦ by
            simp [δD, hφ_bdry x (hbt hx) t]
      have h1 : ∀ x t,
          ((∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
            (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) +
            (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j)) =
          rdMomentumResidual law U x t i₀ * φ x t := fun x t ↦ by
        simp only [δD, Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have h2 : ∀ x,
          (∑ i : Fin 3, law.rho0 x * (U.v x 0 i - bc.v0 x i) * δD.gamma x 0 i) =
          law.rho0 x * (U.v x 0 i₀ - bc.v0 x i₀) * φ x 0 := fun x ↦ by
        simp only [δD, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      simp_rw [h1, h2] at hz
      have hbt0' : (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, rdTractionBdryResidual DΩ law bc U x t i *
            (φ x t • EuclideanSpace.single i₀ (1 : ℝ)).ofLp i)
            ∂DΩ.boundaryMeasure) = 0 := hbt0
      have hrest0 : (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3,
            (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) = 0 := by simp [δD]
      have hicP0 : (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3,
          (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) = 0 := by simp [δD]
      have hicg0 : (∫ x in Ω, ∑ α : Fin M,
          (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) = 0 := by simp [δD]
      have hicy0 : (∫ x in Ω, ∑ i : Fin 3,
          (U.y x 0 i - bc.y0 x i) * δD.xi x 0 i) = 0 := by simp [δD]
      rw [hrest0, hbt0, hicP0, hicg0, hicy0] at hz
      simpa using hz
  have hflw_icP : ∀ i₀ j₀ : Fin 3,
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, rdPlasticFlowResidual law U x t i₀ j₀ = 0) ∧
      (∀ x ∈ Ω, U.P x 0 i₀ j₀ - bc.P0 x i₀ j₀ = 0) := fun i₀ j₀ ↦
    test_pair_eq_zero hΩ hT (hc_flw i₀ j₀) (hc_icP i₀ j₀) fun φ hφ_sm _ hφ_T hφ_bdry ↦ by
      let δD : RateDependentDualField M :=
        { xi := 0, gamma := 0, Phi := 0,
          Pi := fun x t ↦ φ x t • Matrix.single i₀ j₀ 1, CapGamma := 0 }
      have hadm : IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
        admissible_of_smooth_test hφ_sm hφ_T hφ_bdry contDiff_const contDiff_const contDiff_const
          ((hφ_sm.of_le (by simp)).smul contDiff_const) contDiff_const fun x t h0 ↦ by simp [δD, h0]
      have hz := hstat δD hadm
      rw [rateDependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩ.measurableSet hbt hbtm hbd hbdm
        hT.le law bc U hreg δD hadm] at hz
      have h1 : ∀ x t,
          ((∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
            (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) +
            (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j)) =
          rdPlasticFlowResidual law U x t i₀ j₀ * φ x t := fun x t ↦ by
        simp only [δD, Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have h2 : ∀ x,
          (∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) =
          (U.P x 0 i₀ j₀ - bc.P0 x i₀ j₀) * φ x 0 := fun x ↦ by
        simp only [δD, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      simp_rw [h1, h2] at hz
      simpa [δD] using hz
  have hhrd_icg : ∀ α₀ : Fin M,
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, rdHardeningResidual law U x t α₀ = 0) ∧
      (∀ x ∈ Ω, U.g x 0 α₀ - bc.g0 x α₀ = 0) := fun α₀ ↦
    test_pair_eq_zero hΩ hT (hc_hrd α₀) (hc_icg α₀) fun φ hφ_sm _ hφ_T hφ_bdry ↦ by
      let δD : RateDependentDualField M :=
        { xi := 0, gamma := 0, Phi := 0, Pi := 0,
          CapGamma := fun x t ↦ φ x t • EuclideanSpace.single α₀ 1 }
      have hadm : IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
        admissible_of_smooth_test hφ_sm hφ_T hφ_bdry contDiff_const contDiff_const contDiff_const
          contDiff_const ((hφ_sm.of_le (by simp)).smul contDiff_const) fun x t h0 ↦ by simp [δD, h0]
      have hz := hstat δD hadm
      rw [rateDependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩ.measurableSet hbt hbtm hbd hbdm
        hT.le law bc U hreg δD hadm] at hz
      have h1 : ∀ x t,
          ((∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
            (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) +
            (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j)) =
          rdHardeningResidual law U x t α₀ * φ x t := fun x t ↦ by
        simp only [δD, Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single α₀]
        · simp
        · intro α _ hα; simp [Ne.symm hα]
        · intro h; exact absurd (Finset.mem_univ α₀) h
      have h2 : ∀ x,
          (∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) =
          (U.g x 0 α₀ - bc.g0 x α₀) * φ x 0 := fun x ↦ by
        simp only [δD, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single α₀]
        · simp
        · intro α _ hα; simp [Ne.symm hα]
        · intro h; exact absurd (Finset.mem_univ α₀) h
      simp_rw [h1, h2] at hz
      simpa [δD] using hz
  have hvel_icy : ∀ i₀ : Fin 3,
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, rdVelocityResidual U x t i₀ = 0) ∧
      (∀ x ∈ Ω, U.y x 0 i₀ - bc.y0 x i₀ = 0) := fun i₀ ↦
    test_pair_eq_zero hΩ hT (hc_vel i₀) (hc_icy i₀) fun φ hφ_sm _ hφ_T hφ_bdry ↦ by
      let δD : RateDependentDualField M :=
        { xi := fun x t ↦ φ x t • EuclideanSpace.single i₀ 1,
          gamma := 0, Phi := 0, Pi := 0, CapGamma := 0 }
      have hadm : IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
        admissible_of_smooth_test hφ_sm hφ_T hφ_bdry ((hφ_sm.of_le (by simp)).smul contDiff_const)
          contDiff_const contDiff_const contDiff_const contDiff_const fun x t h0 ↦ by simp [δD, h0]
      have hz := hstat δD hadm
      rw [rateDependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩ.measurableSet hbt hbtm hbd hbdm
        hT.le law bc U hreg δD hadm] at hz
      have h1 : ∀ x t,
          ((∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
            (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) +
            (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j)) =
          rdVelocityResidual U x t i₀ * φ x t := fun x t ↦ by
        simp only [δD, Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have h2 : ∀ x,
          (∑ i : Fin 3, (U.y x 0 i - bc.y0 x i) * δD.xi x 0 i) =
          (U.y x 0 i₀ - bc.y0 x i₀) * φ x 0 := fun x ↦ by
        simp only [δD, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      simp_rw [h1, h2] at hz
      simpa [δD] using hz
  have hdef_all : ∀ i₀ j₀ : Fin 3,
      ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, rdDeformationGradResidual U x t i₀ j₀ = 0 := fun i₀ j₀ ↦
    (test_pair_eq_zero hΩ hT (hc_def i₀ j₀) (continuous_const : Continuous fun _ ↦ (0 : ℝ))
      fun φ hφ_sm _ hφ_T hφ_bdry ↦ by
      let δD : RateDependentDualField M :=
        { xi := 0, gamma := 0,
          Phi := fun x t ↦ φ x t • Matrix.single i₀ j₀ 1, Pi := 0, CapGamma := 0 }
      have hadm : IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
        admissible_of_smooth_test hφ_sm hφ_T hφ_bdry contDiff_const contDiff_const
          ((hφ_sm.of_le (by simp)).smul contDiff_const) contDiff_const contDiff_const
          fun x t h0 ↦ by simp [δD, h0]
      have hz := hstat δD hadm
      rw [rateDependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩ.measurableSet hbt hbtm hbd hbdm
        hT.le law bc U hreg δD hadm] at hz
      have hbd0 : (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3,
            (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          intervalIntegral_eq_zero_of_Ioo hT.le fun t _ ↦ by
            simp [δD, hφ_bdry x (hbd hx) t]
      have h1 : ∀ x t,
          ((∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
            (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) +
            (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) +
            (∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j)) =
          rdDeformationGradResidual U x t i₀ j₀ * φ x t := fun x t ↦ by
        simp only [δD, Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      simp_rw [h1] at hz
      have hbt0' : (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, rdTractionBdryResidual DΩ law bc U x t i * δD.gamma x t i)
            ∂DΩ.boundaryMeasure) = 0 := by simp [δD]
      have hicv0 : (∫ x in Ω, ∑ i : Fin 3,
          law.rho0 x * (U.v x 0 i - bc.v0 x i) * δD.gamma x 0 i) = 0 := by simp [δD]
      have hicP0 : (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3,
          (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) = 0 := by simp [δD]
      have hicg0 : (∫ x in Ω, ∑ α : Fin M,
          (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) = 0 := by simp [δD]
      have hicy0 : (∫ x in Ω, ∑ i : Fin 3,
          (U.y x 0 i - bc.y0 x i) * δD.xi x 0 i) = 0 := by simp [δD]
      rw [hbt0', hbd0, hicv0, hicP0, hicg0, hicy0, add_zero, add_zero, add_zero, add_zero,
        add_zero, add_zero] at hz
      simpa using hz).1
  refine ⟨fun x hx t ht i ↦ (hmom_icv i).1 x hx t ht,
    fun x hx t ht i j ↦ (hflw_icP i j).1 x hx t ht,
    fun x hx t ht α ↦ (hhrd_icg α).1 x hx t ht,
    fun x hx t ht i ↦ (hvel_icy i).1 x hx t ht,
    fun x hx t ht i j ↦ hdef_all i j x hx t ht,
    fun x hx i ↦ sub_eq_zero.mp ((hvel_icy i).2 x hx),
    fun x hx i ↦ sub_eq_zero.mp ((mul_eq_zero.mp ((hmom_icv i).2 x hx)).resolve_left (hrho x hx)),
    fun x hx i j ↦ sub_eq_zero.mp ((hflw_icP i j).2 x hx),
    fun x hx α ↦ sub_eq_zero.mp ((hhrd_icg α).2 x hx)⟩

end ConverseRecovery

/-! ### 2. Dual existence at D = 0 and unit-ball witness -/

section DualExistenceAndWitness

/-- Dual existence and consistency at $D = 0$: if $\bar{U}$ is any regular strong primal
solution (`RateDependentRegularity` and `IsRateDependentPrimalSolution`) and `uDtP` solves the
shifted power-law DtP stationarity condition ($a_y, a_v, a_F, a_P, a_g > 0$,
$b_F, b_P, b_g \ge 0$, $p > 2$), then `uDtP` recovers $\bar{U}$ along $D = 0$ and $D = 0$ satisfies
`rateDependentFirstVariation = 0` for every admissible variation $\delta D$. -/
theorem rateDependentDual_zero_solution_of_primalSolution {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 ≤ T) (law : RateDependentConstitutiveLaw M)
    (bc : RateDependentSideConditions M) (W : RateDependentWeights)
    (hay : 0 < W.ay) (hav : 0 < W.av) (haF : 0 < W.aF) (haP : 0 < W.aP) (hag : 0 < W.ag)
    (hbF : 0 ≤ W.bF) (hbP : 0 ≤ W.bP) (hbg : 0 ≤ W.bg) (hp : 2 < W.p)
    (UBar : RateDependentPrimalField M) (hreg : RateDependentRegularity law bc UBar)
    (hsol : IsRateDependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc UBar)
    (uDtP : RateDependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateDependentPrimalPoint M)
    (hDtP : ∀ 𝒟 x t, IsRateDependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t) :
    (∀ x t, uDtP (rateDependentDualJetAt 0 x t) x t = UBar.atPoint x t) ∧
      ∀ δD : RateDependentDualField M,
        IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
        rateDependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc
          { y := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).y
            v := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).v
            F := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).F
            P := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).P
            g := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).g } δD = 0 := by
  have hrec : ∀ x t, uDtP (rateDependentDualJetAt 0 x t) x t = UBar.atPoint x t := fun x t ↦ by
    rw [rateDependentDualJetAt_zero]
    exact (isRateDependentDtPStationary_zero_jet_iff law W UBar (uDtP 0 x t) x t
      hay hav haF haP hag hbF hbP hbg hp).mp (hDtP 0 x t)
  refine ⟨hrec, fun δD hadm ↦ ?_⟩
  have hUeq :
      ({ y := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).y
         v := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).v
         F := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).F
         P := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).P
         g := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).g } :
        RateDependentPrimalField M) = UBar := by
    ext x t i j
    · have h0 := congrArg (fun P : RateDependentPrimalPoint M ↦ P.y i) (hrec x t)
      rw [RateDependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateDependentPrimalPoint M ↦ P.v i) (hrec x t)
      rw [RateDependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateDependentPrimalPoint M ↦ P.F i j) (hrec x t)
      rw [RateDependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateDependentPrimalPoint M ↦ P.P i j) (hrec x t)
      rw [RateDependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateDependentPrimalPoint M ↦ P.g i) (hrec x t)
      rw [RateDependentPrimalField.atPoint_apply] at h0
      exact h0
  rw [hUeq]
  exact rateDependentFirstVariation_eq_zero_of_primalSolution hDΩ hΩb hΩm hbt hbtm hbd hbdm hT
    law bc UBar hreg hsol δD hadm

/-- Non-vacuous joint-hypothesis witness on the 3D unit ball $B(0, 1) \subset \mathbb{R}^3$: there
exist a constitutive law, side conditions, positive shifted power-law weights ($p = 4 > 2$), a
non-constant smooth dynamic primal solution $\bar{U}$ on $B(0, 1) \times (0, 1)$, and an explicit
DtP map `uDtP` solving `IsRateDependentDtPStationary` everywhere such that $D = 0$ recovers
$\bar{U}$ and satisfies `rateDependentFirstVariation = 0`. -/
theorem exists_nontrivial_rateDependent_dual_zero_solution_on_unitBall3 :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let DΩ : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
    ∃ (law : RateDependentConstitutiveLaw 1) (bc : RateDependentSideConditions 1)
      (W : RateDependentWeights) (UBar : RateDependentPrimalField 1)
      (uDtP : RateDependentDualJet 1 → EuclideanSpace ℝ (Fin 3) → ℝ → RateDependentPrimalPoint 1),
      IsGaussGreenBoundaryDomain Ω DΩ ∧
      0 < W.ay ∧ 0 < W.av ∧ 0 < W.aF ∧ 0 < W.aP ∧ 0 < W.ag ∧
      0 ≤ W.bF ∧ 0 ≤ W.bP ∧ 0 ≤ W.bg ∧ 2 < W.p ∧
      UBar.atPoint 0 0 ≠ UBar.atPoint 0 1 ∧
      RateDependentRegularity law bc UBar ∧
      IsRateDependentPrimalSolution Ω (frontier Ω) (frontier Ω) DΩ 1 law bc UBar ∧
      (∀ 𝒟 x t, IsRateDependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t) ∧
      (∀ x t, uDtP (rateDependentDualJetAt 0 x t) x t = UBar.atPoint x t) ∧
      (∀ δD : RateDependentDualField 1,
        IsRateDependentAdmissibleVariation Ω (frontier Ω) (frontier Ω) 1 δD →
        rateDependentFirstVariation Ω (frontier Ω) (frontier Ω) DΩ 1 law bc
          { y := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).y
            v := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).v
            F := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).F
            P := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).P
            g := fun x t ↦ (uDtP (rateDependentDualJetAt 0 x t) x t).g } δD = 0) := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let DΩ : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
  have hDΩ : IsGaussGreenBoundaryDomain Ω DΩ := isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  let law : RateDependentConstitutiveLaw 1 :=
    { rho0 := fun _ ↦ 1
      stressN := fun F _ ↦ F
      slipRate := fun _ _ _ _ ↦ 0
      slipDir := fun _ ↦ EuclideanSpace.single 0 1
      slipNormal := fun _ ↦ EuclideanSpace.single 1 1
      hardening := fun _ _ _ ↦ 0 }
  let UBar : RateDependentPrimalField 1 :=
    { y := fun x t ↦ ((1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * t ^ 2) • EuclideanSpace.single 0 1
      v := fun x t ↦ t • EuclideanSpace.single 0 1
      F := fun x _ ↦ (x 0) • Matrix.single 0 0 1
      P := fun _ _ ↦ Matrix.single 1 1 1
      g := fun _ _ ↦ EuclideanSpace.single 0 1 }
  let bc : RateDependentSideConditions 1 :=
    { tractionBar := fun x t ↦
        WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, law.stressN (UBar.F x t) (UBar.P x t) i j * x j
      yBdry := UBar.y
      y0 := fun x ↦ UBar.y x 0
      v0 := fun x ↦ UBar.v x 0
      P0 := fun x ↦ UBar.P x 0
      g0 := fun x ↦ UBar.g x 0 }
  let W : RateDependentWeights := ⟨1, 1, 1, 1, 1, 0, 0, 0, 4⟩
  let uDtP :
      RateDependentDualJet 1 → EuclideanSpace ℝ (Fin 3) → ℝ → RateDependentPrimalPoint 1 :=
    fun 𝒟 x t ↦
      { y := UBar.y x t + 𝒟.dtXi + 𝒟.divPhi
        v := UBar.v x t + 𝒟.dtGamma + 𝒟.xi
        F := UBar.F x t - 𝒟.gradGamma + 𝒟.Phi
        P := UBar.P x t + 𝒟.dtPi
        g := UBar.g x t + 𝒟.dtCapGamma }
  have hy_c1 : ContDiff ℝ 1 (uncurry UBar.y) := by
    change ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ((1 / 2 : ℝ) * (p.1 0) ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2) • EuclideanSpace.single (0 : Fin 3) 1
    have hx0 : ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst
    exact ((contDiff_const.mul (hx0.pow 2)).add
      (contDiff_const.mul (contDiff_snd.pow 2))).smul contDiff_const
  have hv_c1 : ContDiff ℝ 1 (uncurry UBar.v) := by
    change ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      p.2 • EuclideanSpace.single (0 : Fin 3) 1
    exact contDiff_snd.smul contDiff_const
  have hF_c1 : ContDiff ℝ 1 (uncurry UBar.F) := by
    change ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (p.1 0) • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ)
    exact ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst).smul contDiff_const
  have hreg : RateDependentRegularity law bc UBar := by
    rw [rateDependentRegularity_iff]
    refine ⟨contDiff_const, fun i j ↦ ?_, fun _ ↦ continuous_const, fun _ _ ↦ continuous_const,
      ?_, hy_c1.continuous, (contDiff_spaceSlice hy_c1 0).continuous,
      (contDiff_spaceSlice hv_c1 0).continuous, continuous_const, continuous_const,
      hy_c1, hv_c1, hF_c1, contDiff_const, contDiff_const⟩
    · change ContDiff ℝ 1 fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ p.1 i j
      exact (contDiff_matEntry_val i j).comp contDiff_fst
    · have heq : (uncurry bc.tractionBar) = fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          ∑ i : Fin 3, (∑ j : Fin 3, UBar.F p.1 p.2 i j * p.1 j) •
            EuclideanSpace.single i (1 : ℝ) := by
        ext ⟨x, t⟩ i
        dsimp only [uncurry_apply_pair, bc, law, UBar]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases i <;> simp [EuclideanSpace.single, Matrix.single_apply]
      rw [heq]
      exact continuous_finsetSum _ fun i _ ↦ (continuous_finsetSum _ fun j _ ↦
        ((continuous_matEntry_val i j).comp hF_c1.continuous).mul
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
            continuous_fst)).smul continuous_const
  have hsol : IsRateDependentPrimalSolution Ω (frontier Ω) (frontier Ω) DΩ 1 law bc UBar := by
    rw [isRateDependentPrimalSolution_iff]
    refine ⟨fun x _ t _ i ↦ ?_, fun x _ t _ i j ↦ ?_, fun _ _ _ _ _ ↦ ?_,
      fun x _ t _ i ↦ ?_, fun x _ t _ i j ↦ ?_, fun x hx t _ i ↦ ?_,
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ _ ↦ rfl,
      fun x _ t _ ↦ ((contDiff_spaceSlice hy_c1 t).differentiable one_ne_zero) x,
      fun x _ t _ ↦ ((contDiff_timeSlice hy_c1 x).differentiable one_ne_zero) t,
      fun x _ t _ ↦ ((contDiff_timeSlice hv_c1 x).differentiable one_ne_zero) t,
      fun _ _ _ _ _ _ ↦ differentiableAt_const _,
      fun _ _ _ _ ↦ differentiableAt_const _,
      fun x _ t _ i j ↦
        (((contDiff_matEntry_val i j).comp (contDiff_spaceSlice hF_c1 t)).differentiable
          one_ne_zero) x⟩
    · rw [rdMomentumResidual_apply]
      have hdtv : timePartial (fun z s ↦ UBar.v z s i) x t = if i = 0 then 1 else 0 := by
        simp only [timePartial_apply, UBar, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = 0
        · subst hi
          have hd : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
          have heq : (fun s : ℝ ↦ s * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0) =
              fun s : ℝ ↦ s := by
            ext s; simp
          rw [heq, hd.deriv]; simp
        · simp [hi]
      have hdxF : ∀ j : Fin 3,
          spatialPartial j (fun z ↦ law.stressN (UBar.F z t) (UBar.P z t) i j) x =
            if i = 0 ∧ j = 0 then 1 else 0 := fun j ↦ by
        simp only [spatialPartial_apply, law, UBar, Matrix.smul_apply, smul_eq_mul]
        by_cases hij : i = 0 ∧ j = 0
        · rcases hij with ⟨rfl, rfl⟩
          have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦
              z.ofLp 0 * (Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ)) 0 0)
              (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := by
            simpa using (EuclideanSpace.proj (0 : Fin 3) :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
          rw [hp0.fderiv]; simp
        · have hz : (fun z : EuclideanSpace ℝ (Fin 3) ↦
              z 0 * (Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ)) i j) = fun _ ↦ 0 := by
            ext z
            have hm0 : (Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ)) i j = 0 := by
              rw [Matrix.single_apply]
              split_ifs with h1
              · exact False.elim (hij ⟨h1.1.symm, h1.2.symm⟩)
              · rfl
            rw [hm0, mul_zero]
          rw [hz]; simp [hij]
      rw [hdtv]; simp_rw [hdxF]; by_cases hi : i = 0 <;> simp [law, hi]
    · rw [rdPlasticFlowResidual_apply]; simp [law, UBar]
    · rw [rdHardeningResidual_apply]; simp [law, UBar]
    · rw [rdVelocityResidual_apply]
      simp only [timePartial_apply, UBar, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi
        have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * s ^ 2) t t := by
          have h0 : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) * (x 0) ^ 2) 0 t :=
            hasDerivAt_const t _
          have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
              (0 * t ^ 2 + (1 / 2 : ℝ) * (↑2 * t ^ (2 - 1))) t :=
            (hasDerivAt_const t (1 / 2 : ℝ)).mul (hasDerivAt_pow 2 t)
          have h1 := h0.add h2
          exact h1.congr_deriv (by ring)
        have heq : (fun s : ℝ ↦ ((1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * s ^ 2) *
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0) =
            fun s : ℝ ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * s ^ 2 := by
          ext s; simp
        rw [heq, hd.deriv]
        simp
      · simp [hi]
    · rw [rdDeformationGradResidual_apply]
      simp only [spatialPartial_apply, UBar, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply]
      by_cases hi : i = 0
      · subst hi
        let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hf : HasFDerivAt
            (fun z : EuclideanSpace ℝ (Fin 3) ↦
              ((1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 2 : ℝ) * t ^ 2) *
                (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0)
            ((x 0) • p0) x := by
          have h1 := (((p0.hasFDerivAt (x := x)).pow 2).const_smul (1 / 2 : ℝ)).const_add
            ((1 / 2 : ℝ) * t ^ 2)
          convert h1 using 1
          · ext z; simp [p0, smul_eq_mul]; ring
          · ext w; simp [p0, smul_eq_mul]; ring
        rw [hf.fderiv]
        by_cases hj : j = 0
        · subst hj; simp [p0]
        · have hj' : (0 : Fin 3) ≠ j := fun h ↦ hj h.symm
          simp [p0, hj']
      · have hi' : (0 : Fin 3) ≠ i := fun h ↦ hi h.symm
        simp [hi', hi]
    · rw [rdTractionBdryResidual_apply]
      have hnorm : ‖x‖ = 1 := by
        have hs : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
          rwa [← frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
        simpa [dist_zero_right] using hs
      have hnout : DΩ.outwardNormal x = x := by
        simp [DΩ, ballGaussGreenBundle3_outwardNormal, hnorm]
      simp [bc, hnout]
  have hDtP : ∀ 𝒟 x t, IsRateDependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t := by
    intro 𝒟 x t; rw [isRateDependentDtPStationary_iff]
    have hNF : ∀ k l i j : Fin 3,
        fderiv ℝ (fun F1 ↦ law.stressN F1 (uDtP 𝒟 x t).P k l) (uDtP 𝒟 x t).F
          (Matrix.single i j 1) = if k = i ∧ l = j then 1 else 0 := fun k l i j ↦ by
      have hf := (hasFDerivAt_matEntry_val k l (uDtP 𝒟 x t).F).fderiv
      change fderiv ℝ (fun F1 : Matrix (Fin 3) (Fin 3) ℝ ↦ F1 k l) (uDtP 𝒟 x t).F
        (Matrix.single i j 1) = _
      rw [hf, frobInnerCLM_single_one_apply, Matrix.single_apply]
      by_cases hkl : k = i ∧ l = j
      · rcases hkl with ⟨rfl, rfl⟩; simp
      · have hne : ¬(i = k ∧ j = l) := fun h ↦ hkl ⟨h.1.symm, h.2.symm⟩
        simp [hkl, hne]
    have hNP : ∀ k l r s : Fin 3,
        fderiv ℝ (fun P1 ↦ law.stressN (uDtP 𝒟 x t).F P1 k l) (uDtP 𝒟 x t).P
          (Matrix.single r s 1) = 0 := fun k l r s ↦ by
      change fderiv ℝ (fun _ : Matrix (Fin 3) (Fin 3) ℝ ↦ (uDtP 𝒟 x t).F k l) (uDtP 𝒟 x t).P
        (Matrix.single r s 1) = 0
      simp
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun r s ↦ ?_, fun α ↦ ?_⟩
    · simp [W, uDtP]; ring
    · simp [law, W, uDtP]; ring
    · simp_rw [hNF]
      have hs : (∑ k : Fin 3, ∑ l : Fin 3,
          𝒟.gradGamma k l * if k = i ∧ l = j then (1 : ℝ) else 0) = 𝒟.gradGamma i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hs]; simp [law, W, uDtP, shiftedPowerScale_apply]; ring
    · simp_rw [hNP]; simp [law, W, uDtP, shiftedPowerScale_apply]
    · simp [law, W, uDtP, shiftedPowerScale_apply]
  have hdual := rateDependentDual_zero_solution_of_primalSolution hDΩ isBounded_ball
    isOpen_ball.measurableSet Subset.rfl isClosed_frontier.measurableSet Subset.rfl
    isClosed_frontier.measurableSet zero_le_one law bc W zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one le_rfl le_rfl le_rfl (by norm_num : (2 : ℝ) < W.p) UBar hreg hsol uDtP
    hDtP
  refine ⟨law, bc, W, UBar, uDtP, hDΩ, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, le_rfl, le_rfl, le_rfl, by norm_num, fun heq ↦ ?_, hreg, hsol, hDtP,
    hdual.1, hdual.2⟩
  have h01 := congrArg (fun P : RateDependentPrimalPoint 1 ↦ P.y 0) heq
  simp [RateDependentPrimalField.atPoint_apply, UBar] at h01

end DualExistenceAndWitness

end Papers.arxiv_2310_03201
