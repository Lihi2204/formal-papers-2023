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

public import Papers.arxiv_2310_03201.RateIndependentPlasticityEulerLagrange

/-!
# Converse Variational Recovery, KKT Complementarity, and Dual Existence for Rate-Independent
Plasticity

This module formalizes the converse Euler–Lagrange, initial-condition, and KKT yield/slip-rate
recovery theorems, zero-dual-field existence from strong primal solutions, and an unconditional
3D unit-ball instantiation with the canonical Schmid resolved shear stress law for Section 5 of
Amit Acharya, *A Hidden Convexity in Continuum Mechanics, with application to classical,
continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.primalEqs_and_ic_of_rateIndependentFirstVariation_eq_zero`: converse
  recovery of all 7 interior equations on $\Omega \times (0, T)$ and initial conditions
  $(P^{(0)}, g^{(0)})$ on $\Omega$ from stationarity of `rateIndependentFirstVariation`.
- `Papers.arxiv_2310_03201.kkt_inequalities_of_rateIndependentFirstVariation_eq_zero`: KKT yield
  and slip-rate inequalities $Y^\alpha \le 0$, $r^\alpha \ge 0$, $r^\alpha Y^\alpha = 0$ deduced
  via `kktSlack_vec_iff`.
- `Papers.arxiv_2310_03201.rateIndependentDual_zero_solution_of_primalSolution`: dual existence at
  $D = 0$ when $\bar{U}$ is a regular strong primal solution.
- `Papers.arxiv_2310_03201.exists_nontrivial_rateIndependent_dual_zero_solution_on_unitBall3`:
  unconditional non-degenerate witness on $B(0, 1) \subset \mathbb{R}^3$ using
  `schmidYieldResponse`.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 5 (,
  lines 445–457).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 7. Converse variational recovery, KKT conditions, and dual existence -/

section ConverseAndExistence

private lemma single_ofLp_apply {m : ℕ} (k j : Fin m) (c : ℝ) :
    (c • EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then c else 0 := by
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hs : (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then (1 : ℝ) else 0 :=
    Pi.single_apply k (1 : ℝ) j
  rw [hs]; split_ifs <;> ring

private lemma matrix_single_apply_eq_ite (i j r s : Fin 3) :
    (Matrix.single i j (1 : ℝ)) r s = if r = i ∧ s = j then 1 else 0 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp_all [eq_comm]

private lemma intervalIntegral_eq_zero_of_forall_Ioo {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, f t = 0) : (∫ t in (0 : ℝ)..T, f t) = 0 := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hf

private lemma tsupport_subset_bdry_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {T : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sub : tsupport (uncurry φ) ⊆ Ω ×ˢ Ioo 0 T)
    {x : EuclideanSpace ℝ (Fin 3)} (hxf : x ∈ frontier Ω) (t : ℝ) : φ x t = 0 := by
  have hxnot : x ∉ Ω := by rw [← hΩ.interior_eq]; exact hxf.2
  exact image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (x, t))
    fun hm ↦ hxnot (hφ_sub hm).1

private lemma tsupport_subset_zero_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sub : tsupport (uncurry φ) ⊆ Ω ×ˢ Ioo 0 T) (x : EuclideanSpace ℝ (Fin 3)) :
    φ x 0 = 0 :=
  image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (x, (0 : ℝ)))
    fun hm ↦ (hφ_sub hm).2.1.ne' rfl

private lemma tsupport_subset_T_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sub : tsupport (uncurry φ) ⊆ Ω ×ˢ Ioo 0 T) (x : EuclideanSpace ℝ (Fin 3)) :
    φ x T = 0 :=
  image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (x, T))
    fun hm ↦ (hφ_sub hm).2.2.ne rfl

private lemma spaceTimeTest_c1 {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (uncurry φ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ContDiff ℝ 1 (uncurry fun x t ↦ φ x t • v) :=
  (hφ_sm.of_le (by simp)).smul contDiff_const

private lemma spaceTimeTest_cont {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (uncurry φ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    Continuous (uncurry fun x t ↦ φ x t • v) :=
  (spaceTimeTest_c1 hφ_sm v).continuous

private lemma admissibleVariation_of_parts {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {D : RateIndependentDualField M}
    (hg_c1 : ContDiff ℝ 1 (uncurry D.gamma)) (hPhi_c1 : ContDiff ℝ 1 (uncurry D.Phi))
    (hPi_c1 : ContDiff ℝ 1 (uncurry D.Pi)) (hGam_c1 : ContDiff ℝ 1 (uncurry D.CapGamma))
    (hmu : Continuous (uncurry D.mu)) (hrho : Continuous (uncurry D.rho))
    (hnu : Continuous (uncurry D.nu))
    (hg : ∀ x ∈ frontier Ω, x ∉ bdryTraction → ∀ t ∈ Icc 0 T, D.gamma x t = 0)
    (hPhi : ∀ x ∈ frontier Ω, x ∉ bdryDisp → ∀ t ∈ Icc 0 T, D.Phi x t = 0)
    (hPi : ∀ x ∈ Ω, D.Pi x T = 0) (hGam : ∀ x ∈ Ω, D.CapGamma x T = 0) :
    IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T D :=
  (isRateIndependentAdmissibleVariation_iff Ω bdryTraction bdryDisp T D).mpr
    ⟨hg_c1, hPhi_c1, hPi_c1, hGam_c1, hmu, hrho, hnu, hg, hPhi, hPi, hGam⟩

private lemma integral_bulk_plus_ic_eq_zero {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0)
    (δD : RateIndependentDualField M)
    (hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD)
    (hgam0 : ∀ x ∈ frontier Ω, ∀ t, δD.gamma x t = 0)
    (hPhi0 : ∀ x ∈ frontier Ω, ∀ t, δD.Phi x t = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      ((∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) +
        (∑ i : Fin 3, ∑ j : Fin 3, riPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
        (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) +
        (∑ i : Fin 3, ∑ j : Fin 3, riDeformationGradResidual U x t i j * δD.Phi x t i j) +
        (∑ α : Fin M,
          ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
            (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
            (U.r x t α - U.p x t α ^ 2) * δD.nu x t α)))) +
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) +
      (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) = 0 := by
  have hz := hvar δD hadm
  rw [rateIndependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩ.measurableSet hbt hbtm hbd hbdm
    hT.le law bc U hreg δD hadm] at hz
  have hbt0 : (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, (-riTractionBdryResidual DΩ law bc U x t i) * δD.gamma x t i)
        ∂DΩ.boundaryMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      intervalIntegral_eq_zero_of_forall_Ioo hT.le fun t _ ↦
        Finset.sum_eq_zero fun i _ ↦ by
          have hg : δD.gamma x t i = 0 := by simp [hgam0 x (hbt hx) t]
          rw [hg, mul_zero]
  have hbd0 : (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, ∑ j : Fin 3,
        (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      intervalIntegral_eq_zero_of_forall_Ioo hT.le fun t _ ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hp : δD.Phi x t i j = 0 := by simp [hPhi0 x (hbd hx) t]
          rw [hp, mul_zero, zero_mul]
  rw [hbt0, hbd0, add_zero, add_zero] at hz
  exact hz

private lemma sum_euclid_mul_single {m : ℕ} (f : Fin m → ℝ) (k₀ : Fin m) (c : ℝ) :
    (∑ k : Fin m, f k * (c • EuclideanSpace.single k₀ (1 : ℝ)) k) = f k₀ * c := by
  simp_rw [show ∀ k : Fin m, (c • EuclideanSpace.single k₀ (1 : ℝ)) k =
    if k = k₀ then c else 0 from fun k ↦ single_ofLp_apply k₀ k c]; simp

private lemma sum_mat_mul_single (f : Fin 3 → Fin 3 → ℝ) (i₀ j₀ : Fin 3) (c : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, f i j * (c • Matrix.single i₀ j₀ (1 : ℝ)) i j) =
      f i₀ j₀ * c := by
  have ha : ∀ i j : Fin 3,
      (c • Matrix.single i₀ j₀ (1 : ℝ)) i j = if i = i₀ ∧ j = j₀ then c else 0 := fun i j ↦ by
    change c * (Matrix.single i₀ j₀ (1 : ℝ)) i j = _
    rw [matrix_single_apply_eq_ite]; split_ifs <;> ring
  simp_rw [ha, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i₀ (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
    split_ifs with h0
    · exact absurd h0.1 ha
    · rfl) (fun hi ↦ absurd (Finset.mem_univ i₀) hi),
    Finset.sum_eq_single j₀ (fun b _ hb ↦ by
      split_ifs with h0
      · exact absurd h0.2 hb
      · rfl) (fun hj ↦ absurd (Finset.mem_univ j₀) hj)]
  simp

private lemma test_spaceTime_single_residual {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0)
    (δD : RateIndependentDualField M)
    (hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD)
    (hgam0 : ∀ x ∈ frontier Ω, ∀ t, δD.gamma x t = 0)
    (hPhi0 : ∀ x ∈ frontier Ω, ∀ t, δD.Phi x t = 0)
    (hPi0 : ∀ x, δD.Pi x 0 = 0)
    (hGam0 : ∀ x, δD.CapGamma x 0 = 0)
    {res φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hres : ∀ x t,
      ((∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) +
        (∑ i : Fin 3, ∑ j : Fin 3, riPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
        (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) +
        (∑ i : Fin 3, ∑ j : Fin 3, riDeformationGradResidual U x t i j * δD.Phi x t i j) +
        (∑ α : Fin M,
          ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
            (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
            (U.r x t α - U.p x t α ^ 2) * δD.nu x t α))) = res x t * φ x t) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, res x t * φ x t) = 0 := by
  have hz := integral_bulk_plus_ic_eq_zero hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar
    δD hadm hgam0 hPhi0
  have hP0 : (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3,
      (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) = 0 := by simp [hPi0]
  have hg0 : (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) = 0 := by
    simp [hGam0]
  rw [hP0, hg0, add_zero, add_zero] at hz
  refine Eq.trans ?_ hz
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦
    intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (hres x t).symm

private lemma test_gamma_spaceTime {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0)
    (i₀ : Fin 3) {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (uncurry φ)) (hφ_sub : tsupport (uncurry φ) ⊆ Ω ×ˢ Ioo 0 T) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, riEquilibriumResidual law U x t i₀ * φ x t) = 0 := by
  let δD : RateIndependentDualField M :=
    { gamma := fun x t ↦ φ x t • EuclideanSpace.single i₀ (1 : ℝ)
      Phi := 0, Pi := 0, CapGamma := 0, mu := 0, rho := 0, nu := 0 }
  have hgam0 : ∀ x ∈ frontier Ω, ∀ t, δD.gamma x t = 0 := fun x hxf t ↦ by
    simp [δD, tsupport_subset_bdry_eq_zero hΩ hφ_sub hxf t]
  have hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
    admissibleVariation_of_parts (spaceTimeTest_c1 hφ_sm _) contDiff_const contDiff_const
      contDiff_const continuous_const continuous_const continuous_const
      (fun x hxf _ t _ ↦ hgam0 x hxf t) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine test_spaceTime_single_residual hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar
    δD hadm hgam0 (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun x t ↦ ?_
  have hg := sum_euclid_mul_single (riEquilibriumResidual law U x t) i₀ (φ x t)
  simp only [δD, Matrix.zero_apply, Pi.zero_apply, WithLp.ofLp_zero, mul_zero, add_zero,
    Finset.sum_const_zero]
  exact hg

private lemma test_Phi_spaceTime {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0)
    (i₀ j₀ : Fin 3) {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (uncurry φ)) (hφ_sub : tsupport (uncurry φ) ⊆ Ω ×ˢ Ioo 0 T) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, riDeformationGradResidual U x t i₀ j₀ * φ x t) = 0 := by
  let δD : RateIndependentDualField M :=
    { gamma := 0
      Phi := fun x t ↦ φ x t • Matrix.single i₀ j₀ (1 : ℝ)
      Pi := 0, CapGamma := 0, mu := 0, rho := 0, nu := 0 }
  have hPhi0 : ∀ x ∈ frontier Ω, ∀ t, δD.Phi x t = 0 := fun x hxf t ↦ by
    simp [δD, tsupport_subset_bdry_eq_zero hΩ hφ_sub hxf t]
  have hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
    admissibleVariation_of_parts contDiff_const (spaceTimeTest_c1 hφ_sm _) contDiff_const
      contDiff_const continuous_const continuous_const continuous_const
      (fun _ _ _ _ _ ↦ rfl) (fun x hxf _ t _ ↦ hPhi0 x hxf t) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine test_spaceTime_single_residual hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar
    δD hadm (fun _ _ _ ↦ rfl) hPhi0 (fun _ ↦ rfl) (fun _ ↦ rfl) fun x t ↦ ?_
  have hphi := sum_mat_mul_single (riDeformationGradResidual U x t) i₀ j₀ (φ x t)
  simp only [δD, Matrix.zero_apply, Pi.zero_apply, WithLp.ofLp_zero, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero]
  exact hphi

private lemma test_Pi_pair {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0)
    (i₀ j₀ : Fin 3) {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (uncurry φ)) (hφ_T : ∀ x, φ x T = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, riPlasticFlowResidual law U x t i₀ j₀ * φ x t) +
      (∫ x in Ω, (U.P x 0 i₀ j₀ - bc.P0 x i₀ j₀) * φ x 0) = 0 := by
  let δD : RateIndependentDualField M :=
    { gamma := 0, Phi := 0
      Pi := fun x t ↦ φ x t • Matrix.single i₀ j₀ (1 : ℝ)
      CapGamma := 0, mu := 0, rho := 0, nu := 0 }
  have hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
    admissibleVariation_of_parts contDiff_const contDiff_const (spaceTimeTest_c1 hφ_sm _)
      contDiff_const continuous_const continuous_const continuous_const
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun x _ ↦ by simp [δD, hφ_T x])
      (fun _ _ ↦ rfl)
  have hz := integral_bulk_plus_ic_eq_zero hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar
    δD hadm (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hg0 : (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) = 0 := by
    simp [δD]
  rw [hg0, add_zero] at hz
  have h1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      ((∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) +
        (∑ i : Fin 3, ∑ j : Fin 3, riPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
        (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) +
        (∑ i : Fin 3, ∑ j : Fin 3, riDeformationGradResidual U x t i j * δD.Phi x t i j) +
        (∑ α : Fin M,
          ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
            (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
            (U.r x t α - U.p x t α ^ 2) * δD.nu x t α)))) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, riPlasticFlowResidual law U x t i₀ j₀ * φ x t :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      have hp := sum_mat_mul_single (riPlasticFlowResidual law U x t) i₀ j₀ (φ x t)
      simp only [δD, Matrix.zero_apply, Pi.zero_apply, WithLp.ofLp_zero, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero]
      exact hp
  have h2 : (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) =
      ∫ x in Ω, (U.P x 0 i₀ j₀ - bc.P0 x i₀ j₀) * φ x 0 :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦
      sum_mat_mul_single (fun i j ↦ U.P x 0 i j - bc.P0 x i j) i₀ j₀ (φ x 0)
  rwa [h1, h2] at hz

private lemma test_CapGamma_pair {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0)
    (α₀ : Fin M) {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (uncurry φ)) (hφ_T : ∀ x, φ x T = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, riHardeningResidual law U x t α₀ * φ x t) +
      (∫ x in Ω, (U.g x 0 α₀ - bc.g0 x α₀) * φ x 0) = 0 := by
  let δD : RateIndependentDualField M :=
    { gamma := 0, Phi := 0, Pi := 0
      CapGamma := fun x t ↦ φ x t • EuclideanSpace.single α₀ (1 : ℝ)
      mu := 0, rho := 0, nu := 0 }
  have hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD :=
    admissibleVariation_of_parts contDiff_const contDiff_const contDiff_const
      (spaceTimeTest_c1 hφ_sm _) continuous_const continuous_const continuous_const
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun x _ ↦ by simp [δD, hφ_T x])
  have hz := integral_bulk_plus_ic_eq_zero hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar
    δD hadm (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hP0 : (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3,
      (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) = 0 := by simp [δD]
  rw [hP0, add_zero] at hz
  have h1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      ((∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) +
        (∑ i : Fin 3, ∑ j : Fin 3, riPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
        (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) +
        (∑ i : Fin 3, ∑ j : Fin 3, riDeformationGradResidual U x t i j * δD.Phi x t i j) +
        (∑ α : Fin M,
          ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
            (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
            (U.r x t α - U.p x t α ^ 2) * δD.nu x t α)))) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, riHardeningResidual law U x t α₀ * φ x t :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      have hcg := sum_euclid_mul_single (riHardeningResidual law U x t) α₀ (φ x t)
      simp only [δD, Matrix.zero_apply, Pi.zero_apply, WithLp.ofLp_zero, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero]
      exact hcg
  have h2 : (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) =
      ∫ x in Ω, (U.g x 0 α₀ - bc.g0 x α₀) * φ x 0 :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦
      sum_euclid_mul_single (fun α ↦ U.g x 0 α - bc.g0 x α) α₀ (φ x 0)
  rwa [h1, h2] at hz

private lemma test_slack_spaceTime {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0)
    (α₀ : Fin M) {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (uncurry φ)) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      (law.yieldFunc α₀ (U.F x t) (U.P x t) (U.g x t) + U.s x t α₀ ^ 2) * φ x t) = 0 ∧
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      (U.r x t α₀ * law.yieldFunc α₀ (U.F x t) (U.P x t) (U.g x t)) * φ x t) = 0 ∧
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, (U.r x t α₀ - U.p x t α₀ ^ 2) * φ x t) = 0 := by
  let v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M) :=
    fun x t ↦ φ x t • EuclideanSpace.single α₀ (1 : ℝ)
  have hv_cont : Continuous (uncurry v) := spaceTimeTest_cont hφ_sm _
  have hv_sum : ∀ (c : Fin M → ℝ) x t, (∑ α : Fin M, c α * v x t α) = c α₀ * φ x t :=
    fun c x t ↦ sum_euclid_mul_single c α₀ (φ x t)
  have hreduce : ∀ (δD : RateIndependentDualField M)
      (hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD)
      {res : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ},
      (∀ x t,
        (∑ α : Fin M,
          ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
            (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
            (U.r x t α - U.p x t α ^ 2) * δD.nu x t α)) = res x t * φ x t) →
      δD.gamma = 0 → δD.Phi = 0 → δD.Pi = 0 → δD.CapGamma = 0 →
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, res x t * φ x t) = 0 :=
    fun δD hadm res hres hg hPhi hPi hGam ↦ by
      have hPi0 : ∀ x, δD.Pi x 0 = 0 := fun x ↦ congrFun (congrFun hPi x) 0
      have hGam0 : ∀ x, δD.CapGamma x 0 = 0 := fun x ↦ congrFun (congrFun hGam x) 0
      refine test_spaceTime_single_residual hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar
        δD hadm (fun x _ t ↦ congrFun (congrFun hg x) t)
        (fun x _ t ↦ congrFun (congrFun hPhi x) t) hPi0 hGam0 fun x t ↦ ?_
      rw [← hres x t]
      simp only [hg, hPhi, hPi, hGam, Matrix.zero_apply, Pi.zero_apply, WithLp.ofLp_zero,
        mul_zero, Finset.sum_const_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · let δD : RateIndependentDualField M :=
      { gamma := 0, Phi := 0, Pi := 0, CapGamma := 0, mu := 0, rho := v, nu := 0 }
    refine hreduce δD
      (admissibleVariation_of_parts contDiff_const contDiff_const contDiff_const contDiff_const
        continuous_const hv_cont continuous_const
        (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      (fun x t ↦ ?_) rfl rfl rfl rfl
    simpa [δD] using hv_sum
      (fun α ↦ law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) x t
  · let δD : RateIndependentDualField M :=
      { gamma := 0, Phi := 0, Pi := 0, CapGamma := 0, mu := v, rho := 0, nu := 0 }
    refine hreduce δD
      (admissibleVariation_of_parts contDiff_const contDiff_const contDiff_const contDiff_const
        hv_cont continuous_const continuous_const
        (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      (fun x t ↦ ?_) rfl rfl rfl rfl
    simpa [δD] using hv_sum
      (fun α ↦ U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) x t
  · let δD : RateIndependentDualField M :=
      { gamma := 0, Phi := 0, Pi := 0, CapGamma := 0, mu := 0, rho := 0, nu := v }
    refine hreduce δD
      (admissibleVariation_of_parts contDiff_const contDiff_const contDiff_const contDiff_const
        continuous_const continuous_const hv_cont
        (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      (fun x t ↦ ?_) rfl rfl rfl rfl
    simpa [δD] using hv_sum (fun α ↦ U.r x t α - U.p x t α ^ 2) x t

/-- Converse Euler–Lagrange and initial-condition recovery: if $\Omega$ is open, $T > 0$, `U`
satisfies `RateIndependentRegularity`, and `rateIndependentFirstVariation` vanishes for every
admissible dual variation $\delta D$, then `U` satisfies all 7 interior equations of
rate-independent plasticity pointwise on $\Omega \times (0, T)$ and the initial conditions
$P(x, 0) = P^{(0)}(x)$ and $g(x, 0) = g^{(0)}(x)$ pointwise on $\Omega$. -/
theorem primalEqs_and_ic_of_rateIndependentFirstVariation_eq_zero {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0) :
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, riEquilibriumResidual law U x t i = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riPlasticFlowResidual law U x t i j = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, riHardeningResidual law U x t α = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riDeformationGradResidual U x t i j = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
        law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2 = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
        U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, U.r x t α - U.p x t α ^ 2 = 0) ∧
      (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
      (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) := by
  obtain ⟨hN_c1, hY_cont, hh_cont, hy_c1, hF_c1, hP_c1, hg_c1, hr_cont, hs_cont, hp_cont,
    _, _, hP0_cont, hg0_cont⟩ := (rateIndependentRegularity_iff law bc U).mp hreg
  have hmatElem : ∀ i j : Fin 3,
      ContDiff ℝ 1 (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := fun i j ↦ by
    have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
        frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
      ext Q; rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ ha; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).contDiff
  have hflow_bulk : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
      riPlasticFlowResidual law U x t i j = 0 := fun x hx t ht i j ↦ by
    have hP_ij_c1 : ContDiff ℝ 1 (uncurry fun x t ↦ U.P x t i j) := by
      have heq : (uncurry fun x t ↦ U.P x t i j) = (fun Q ↦ Q i j) ∘ uncurry U.P := rfl
      rw [heq]; exact (hmatElem i j).comp hP_c1
    have hfl_cont : Continuous (uncurry fun x t ↦ riPlasticFlowResidual law U x t i j) := by
      have heq : (uncurry fun x t ↦ riPlasticFlowResidual law U x t i j) =
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            timePartial (fun z s ↦ U.P z s i j) p.1 p.2 -
              ∑ α : Fin M, (U.r p.1 p.2).ofLp α * (law.slipDir α).ofLp i *
                ∑ k : Fin 3, (law.slipNormal α).ofLp k * U.P p.1 p.2 k j := by
        ext ⟨x, t⟩; simp [riPlasticFlowResidual_apply]
      rw [heq]
      exact (continuous_uncurry_timePartial hP_ij_c1).sub
        (continuous_finsetSum _ fun α _ ↦
          (((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp
            hr_cont).mul continuous_const).mul
          (continuous_finsetSum _ fun k _ ↦
            continuous_const.mul ((hmatElem k j).continuous.comp hP_c1.continuous)))
    exact eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT hfl_cont
      (fun φ hφ_sm _ hφ_sub ↦ by
        have hpair := test_Pi_pair hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar i j
          hφ_sm (tsupport_subset_T_eq_zero hφ_sub)
        have hi0 : (∫ x in Ω, (U.P x 0 i j - bc.P0 x i j) * φ x 0) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ by
            simp [tsupport_subset_zero_eq_zero hφ_sub y]
        linarith) x hx t ht
  have hhard_bulk : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
      riHardeningResidual law U x t α = 0 := fun x hx t ht α ↦ by
    have hg_a_c1 : ContDiff ℝ 1 (uncurry fun x t ↦ (U.g x t).ofLp α) := by
      have heq : (uncurry fun x t ↦ (U.g x t).ofLp α) =
          (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) ∘ uncurry U.g := rfl
      rw [heq]
      exact (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp hg_c1
    have hhr_cont : Continuous (uncurry fun x t ↦ riHardeningResidual law U x t α) := by
      have heq : (uncurry fun x t ↦ riHardeningResidual law U x t α) =
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            timePartial (fun z s ↦ (U.g z s).ofLp α) p.1 p.2 -
              ∑ β : Fin M, law.hardening α β (U.g p.1 p.2) * (U.r p.1 p.2).ofLp β := by
        ext ⟨x, t⟩; simp [riHardeningResidual_apply]
      rw [heq]
      exact (continuous_uncurry_timePartial hg_a_c1).sub
        (continuous_finsetSum _ fun β _ ↦ (hh_cont α β).mul
          ((EuclideanSpace.proj β : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp hr_cont))
    exact eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT hhr_cont
      (fun φ hφ_sm _ hφ_sub ↦ by
        have hpair := test_CapGamma_pair hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar α
          hφ_sm (tsupport_subset_T_eq_zero hφ_sub)
        have hi0 : (∫ x in Ω, (U.g x 0 α - bc.g0 x α) * φ x 0) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ by
            simp [tsupport_subset_zero_eq_zero hφ_sub y]
        linarith) x hx t ht
  refine ⟨fun x hx t ht i ↦ ?_, hflow_bulk, hhard_bulk, fun x hx t ht i j ↦ ?_,
    fun x hx t ht α ↦ ?_, fun x hx t ht α ↦ ?_, fun x hx t ht α ↦ ?_,
    fun x hx i j ↦ ?_, fun x hx α ↦ ?_⟩
  · have hN_ij_c1 : ∀ j : Fin 3,
        ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t) i j) := fun j ↦ by
      have heq : (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t) i j) =
          (fun Q ↦ Q i j) ∘ uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t) := rfl
      rw [heq]; exact (hmatElem i j).comp hN_c1
    have heq_cont : Continuous (uncurry fun x t ↦ riEquilibriumResidual law U x t i) := by
      have heq : (uncurry fun x t ↦ riEquilibriumResidual law U x t i) =
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            ∑ j : Fin 3,
              spatialPartial j (fun z ↦ law.stressN (U.F z p.2) (U.P z p.2) i j) p.1 := by
        ext ⟨x, t⟩; simp [riEquilibriumResidual_apply]
      rw [heq]
      exact continuous_finsetSum _ fun j _ ↦ continuous_uncurry_spatialPartial (hN_ij_c1 j) j
    exact eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT heq_cont
      (fun φ hφ_sm _ hφ_sub ↦
        test_gamma_spaceTime hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar i hφ_sm hφ_sub)
      x hx t ht
  · have hy_i_c1 : ContDiff ℝ 1 (uncurry fun x t ↦ (U.y x t).ofLp i) := by
      have heq : (uncurry fun x t ↦ (U.y x t).ofLp i) =
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ uncurry U.y := rfl
      rw [heq]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hy_c1
    have hdef_cont : Continuous (uncurry fun x t ↦ riDeformationGradResidual U x t i j) := by
      have heq : (uncurry fun x t ↦ riDeformationGradResidual U x t i j) =
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            spatialPartial j (fun z ↦ (U.y z p.2).ofLp i) p.1 - U.F p.1 p.2 i j := by
        ext ⟨x, t⟩; simp [riDeformationGradResidual_apply]
      rw [heq]
      exact (continuous_uncurry_spatialPartial hy_i_c1 j).sub
        ((hmatElem i j).continuous.comp hF_c1.continuous)
    exact eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT hdef_cont
      (fun φ hφ_sm _ hφ_sub ↦
        test_Phi_spaceTime hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar i j hφ_sm hφ_sub)
      x hx t ht
  · have hYs_cont : Continuous
        (uncurry fun x t ↦ law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) +
          (U.s x t).ofLp α ^ 2) := by
      have heq :
          (uncurry fun x t ↦ law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + (U.s x t).ofLp α ^ 2) =
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            law.yieldFunc α (U.F p.1 p.2) (U.P p.1 p.2) (U.g p.1 p.2) +
              ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) (U.s p.1 p.2)) ^ 2 := by
        ext ⟨x, t⟩; rfl
      rw [heq]
      exact (hY_cont α).add
        (((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp
          hs_cont).pow 2)
    exact eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT hYs_cont
      (fun φ hφ_sm _ _ ↦
        (test_slack_spaceTime hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar α hφ_sm).1)
      x hx t ht
  · have hrY_cont : Continuous
        (uncurry fun x t ↦ (U.r x t).ofLp α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) := by
      have heq :
          (uncurry fun x t ↦ (U.r x t).ofLp α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) =
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) (U.r p.1 p.2) *
              law.yieldFunc α (U.F p.1 p.2) (U.P p.1 p.2) (U.g p.1 p.2) := by
        ext ⟨x, t⟩; rfl
      rw [heq]
      exact ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp
        hr_cont).mul (hY_cont α)
    exact eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT hrY_cont
      (fun φ hφ_sm _ _ ↦
        (test_slack_spaceTime hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar α hφ_sm).2.1)
      x hx t ht
  · have hrp_cont : Continuous (uncurry fun x t ↦ (U.r x t).ofLp α - (U.p x t).ofLp α ^ 2) := by
      have heq : (uncurry fun x t ↦ (U.r x t).ofLp α - (U.p x t).ofLp α ^ 2) =
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) (U.r p.1 p.2) -
              ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) (U.p p.1 p.2)) ^ 2 := by
        ext ⟨x, t⟩; rfl
      rw [heq]
      exact ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp
        hr_cont).sub
        (((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp
          hp_cont).pow 2)
    exact eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT hrp_cont
      (fun φ hφ_sm _ _ ↦
        (test_slack_spaceTime hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar α hφ_sm).2.2)
      x hx t ht
  · have hP0_sub_cont : Continuous (fun x ↦ U.P x 0 i j - bc.P0 x i j) := by
      have heq : (fun x ↦ U.P x 0 i j - bc.P0 x i j) =
          (fun x ↦ U.P x 0 i j) - (fun x ↦ bc.P0 x i j) := rfl
      rw [heq]
      exact ((hmatElem i j).continuous.comp (contDiff_spaceSlice hP_c1 0).continuous).sub
        ((hmatElem i j).continuous.comp hP0_cont)
    have hinit := eq_zero_on_initial_of_integral_eq_zero hΩ hT hP0_sub_cont
      (fun φ hφ_sm _ hφ_T _ ↦ by
        have hpair := test_Pi_pair hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar i j
          hφ_sm hφ_T
        have hbulk0 :
            (∫ y in Ω, ∫ t in (0 : ℝ)..T, riPlasticFlowResidual law U y t i j * φ y t) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            intervalIntegral_eq_zero_of_forall_Ioo hT.le fun t ht ↦ by
              rw [hflow_bulk y hy t ht i j, zero_mul]
        rw [hbulk0, zero_add] at hpair
        exact hpair) x hx
    exact sub_eq_zero.mp hinit
  · have hg0_sub_cont : Continuous (fun x ↦ (U.g x 0).ofLp α - (bc.g0 x).ofLp α) := by
      have heq : (fun x ↦ (U.g x 0).ofLp α - (bc.g0 x).ofLp α) =
          (fun x ↦ (U.g x 0).ofLp α) - (fun x ↦ (bc.g0 x).ofLp α) := rfl
      rw [heq]
      exact ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp
        (contDiff_spaceSlice hg_c1 0).continuous).sub
        ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp hg0_cont)
    have hinit := eq_zero_on_initial_of_integral_eq_zero hΩ hT hg0_sub_cont
      (fun φ hφ_sm _ hφ_T _ ↦ by
        have hpair := test_CapGamma_pair hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar α
          hφ_sm hφ_T
        have hbulk0 :
            (∫ y in Ω, ∫ t in (0 : ℝ)..T, riHardeningResidual law U y t α * φ y t) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            intervalIntegral_eq_zero_of_forall_Ioo hT.le fun t ht ↦ by
              rw [hhard_bulk y hy t ht α, zero_mul]
        rw [hbulk0, zero_add] at hpair
        exact hpair) x hx
    exact sub_eq_zero.mp hinit

/-- Converse KKT yield and slip-rate recovery: under the regularity and stationarity hypotheses
of `primalEqs_and_ic_of_rateIndependentFirstVariation_eq_zero`, the slack-variable complementarity
equations imply the KKT conditions $Y^\alpha(F, P, g) \le 0$, $r^\alpha \ge 0$, and
$r^\alpha Y^\alpha(F, P, g) = 0$ pointwise on $\Omega \times (0, T)$ via `kktSlack_vec_iff`. -/
theorem kkt_inequalities_of_rateIndependentFirstVariation_eq_zero {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 < T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hvar : ∀ δD : RateIndependentDualField M,
      IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
      rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
      law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) ≤ 0 ∧
        0 ≤ U.r x t α ∧
        U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) = 0 := by
  obtain ⟨-, -, -, -, hYs, hrY, hrp, -, -⟩ :=
    primalEqs_and_ic_of_rateIndependentFirstVariation_eq_zero
      hΩ hDΩ hΩb hbt hbtm hbd hbdm hT law bc U hreg hvar
  intro x hx t ht
  exact (kktSlack_vec_iff
    (WithLp.toLp 2 fun α : Fin M ↦ law.yieldFunc α (U.F x t) (U.P x t) (U.g x t))
    (U.r x t)).mp ⟨U.s x t, U.p x t, fun α ↦ ⟨hYs x hx t ht α, hrY x hx t ht α, hrp x hx t ht α⟩⟩

/-- Dual existence at $D = 0$: if $\bar{U}$ is a regular strong solution of the rate-independent
plasticity IBVP (`IsRateIndependentPrimalSolution` + `RateIndependentRegularity`) and `uDtP`
satisfies `IsRateIndependentDtPStationary` at $\mathcal{D} = 0$ with strictly positive quadratic
weights, nonnegative power-law shifts, and $p > 2$, then `rateIndependentPrimalOfDual uDtP 0 = UBar`
and `rateIndependentFirstVariation` vanishes at $D = 0$ for every admissible variation. -/
theorem rateIndependentDual_zero_solution_of_primalSolution {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 ≤ T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) {W : RateIndependentWeights}
    (hay : 0 < W.ay) (haF : 0 < W.aF) (haP : 0 < W.aP) (hag : 0 < W.ag)
    (har : 0 < W.ar) (has : 0 < W.as_) (hap : 0 < W.ap)
    (hbF : 0 ≤ W.bF) (hbP : 0 ≤ W.bP) (hbg : 0 ≤ W.bg) (hp : 2 < W.p)
    (UBar : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc UBar)
    (hsol : IsRateIndependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc UBar)
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateIndependentPrimalPoint M)
    (hDtP : ∀ x t, IsRateIndependentDtPStationary law W UBar (uDtP 0 x t) 0 x t) :
    rateIndependentPrimalOfDual uDtP 0 = UBar ∧
      ∀ δD : RateIndependentDualField M,
        IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD →
        rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc
          (rateIndependentPrimalOfDual uDtP 0) δD = 0 := by
  have hpt : ∀ x t, uDtP (rateIndependentDualJetAt 0 x t) x t = UBar.atPoint x t :=
    fun x t ↦ by
      rw [rateIndependentDualJetAt_zero]
      exact (isRateIndependentDtPStationary_zero_jet_iff law hay haF haP hag har has hap
        hbF hbP hbg hp UBar (uDtP 0 x t) x t).mp (hDtP x t)
  have hrec : rateIndependentPrimalOfDual uDtP 0 = UBar := by
    rw [rateIndependentPrimalOfDual_def]
    ext x t i j
    · have h0 := congrArg (fun P : RateIndependentPrimalPoint M ↦ P.y i) (hpt x t)
      rw [RateIndependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateIndependentPrimalPoint M ↦ P.F i j) (hpt x t)
      rw [RateIndependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateIndependentPrimalPoint M ↦ P.P i j) (hpt x t)
      rw [RateIndependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateIndependentPrimalPoint M ↦ P.g i) (hpt x t)
      rw [RateIndependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateIndependentPrimalPoint M ↦ P.r i) (hpt x t)
      rw [RateIndependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateIndependentPrimalPoint M ↦ P.s i) (hpt x t)
      rw [RateIndependentPrimalField.atPoint_apply] at h0
      exact h0
    · have h0 := congrArg (fun P : RateIndependentPrimalPoint M ↦ P.p i) (hpt x t)
      rw [RateIndependentPrimalField.atPoint_apply] at h0
      exact h0
  refine ⟨hrec, fun δD hadm ↦ ?_⟩
  rw [hrec]
  exact rateIndependentFirstVariation_eq_zero_of_primalSolution hDΩ hΩb hΩm hbt hbtm hbd hbdm hT
    law bc UBar hreg hsol δD hadm

/-- Unconditional non-degenerate joint-hypothesis witness on the 3D unit ball $B(0, 1) \subset
\mathbb{R}^3$ with the canonical Schmid resolved shear stress yield law `schmidYieldResponse`:
there exist a constitutive law `law` with nontrivial slip direction and slip normal
(`law.slipDir 0 ≠ 0`, `law.slipNormal 0 ≠ 0`) and `law.yieldFunc = schmidYieldResponse law.stressN
law.slipDir law.slipNormal`, side conditions `bc`, positive weights `W` with `2 < W.p`, a
non-constant $C^1$ regular strong primal solution `UBar` with invertible deformation gradient
`IsUnit (UBar.F x t)` and invertible plastic distortion `IsUnit (UBar.P x t)` everywhere, and an
explicit closed-form DtP solution map `uDtP` solving `IsRateIndependentDtPStationary` on an open
neighborhood of $\mathcal{D} = 0$ such that `rateIndependentPrimalOfDual uDtP 0 = UBar` and
`rateIndependentFirstVariation` vanishes at $D = 0$ for every admissible variation. -/
theorem exists_nontrivial_rateIndependent_dual_zero_solution_on_unitBall3 :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let DΩ : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
    ∃ (law : RateIndependentConstitutiveLaw 1) (bc : RateIndependentSideConditions 1)
      (W : RateIndependentWeights) (UBar : RateIndependentPrimalField 1)
      (uDtP : RateIndependentDualJet 1 → EuclideanSpace ℝ (Fin 3) → ℝ →
        RateIndependentPrimalPoint 1),
      IsGaussGreenBoundaryDomain Ω DΩ ∧
        law.slipDir 0 ≠ 0 ∧ law.slipNormal 0 ≠ 0 ∧
        law.yieldFunc = schmidYieldResponse law.stressN law.slipDir law.slipNormal ∧
        0 < W.ay ∧ 0 < W.aF ∧ 0 < W.aP ∧ 0 < W.ag ∧
        0 < W.ar ∧ 0 < W.as_ ∧ 0 < W.ap ∧
        0 ≤ W.bF ∧ 0 ≤ W.bP ∧ 0 ≤ W.bg ∧ 2 < W.p ∧
        UBar.y 0 0 ≠ UBar.y 0 1 ∧
        (∀ x t, IsUnit (UBar.F x t)) ∧ (∀ x t, IsUnit (UBar.P x t)) ∧
        RateIndependentRegularity law bc UBar ∧
        IsRateIndependentPrimalSolution Ω (frontier Ω) (frontier Ω) DΩ 1 law bc UBar ∧
        (∀ 𝒟 : RateIndependentDualJet 1,
          (∑ j : Fin 3, 𝒟.Pi 0 j ^ 2) + 𝒟.mu 0 ^ 2 < 1 / 2 →
          ∀ x t, IsRateIndependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t) ∧
        rateIndependentPrimalOfDual uDtP 0 = UBar ∧
        ∀ δD : RateIndependentDualField 1,
          IsRateIndependentAdmissibleVariation Ω (frontier Ω) (frontier Ω) 1 δD →
          rateIndependentFirstVariation Ω (frontier Ω) (frontier Ω) DΩ 1 law bc
            (rateIndependentPrimalOfDual uDtP 0) δD = 0 := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let DΩ : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
  have hDΩ : IsGaussGreenBoundaryDomain Ω DΩ := isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  let m : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let n : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)
  let stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ _ ↦ 0
  let hardening : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
  let law : RateIndependentConstitutiveLaw 1 :=
    ⟨stressN, m, n, hardening, schmidYieldResponse stressN m n⟩
  let yBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x t ↦ x + (t + t * x 1) • EuclideanSpace.single 0 (1 : ℝ)
  let FBar : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ t ↦ 1 + t • Matrix.single 0 1 (1 : ℝ)
  let UBar : RateIndependentPrimalField 1 :=
    { y := yBar, F := FBar, P := fun _ _ ↦ 1, g := 0, r := 0, s := 0, p := 0 }
  let bc : RateIndependentSideConditions 1 :=
    { tractionBar := 0, yBdry := yBar, P0 := fun _ ↦ 1, g0 := 0 }
  let W : RateIndependentWeights := ⟨1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 4⟩
  let den : RateIndependentDualJet 1 → ℝ :=
    fun 𝒟 ↦ 1 - (∑ j : Fin 3, 𝒟.Pi 0 j ^ 2) - 𝒟.mu 0 ^ 2
  let num : RateIndependentDualJet 1 → ℝ := fun 𝒟 ↦
    (∑ j : Fin 3, 𝒟.Pi 0 j * ((1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j + 𝒟.dtPi 1 j)) +
      (𝒟.dtCapGamma 0 + 𝒟.rho 0) * 𝒟.mu 0 - 𝒟.nu 0
  let uDtP : RateIndependentDualJet 1 → EuclideanSpace ℝ (Fin 3) → ℝ →
      RateIndependentPrimalPoint 1 := fun 𝒟 x t ↦
    let r0 := num 𝒟 / den 𝒟
    { y := UBar.y x t + 𝒟.divPhi
      F := UBar.F x t + 𝒟.Phi
      P := UBar.P x t + 𝒟.dtPi + Matrix.of fun r s ↦ r0 * 𝒟.Pi 0 s * (if r = 1 then 1 else 0)
      g := WithLp.toLp 2 fun _ ↦ 𝒟.dtCapGamma 0 + 𝒟.rho 0 + r0 * 𝒟.mu 0
      r := WithLp.toLp 2 fun _ ↦ r0
      s := 0
      p := 0 }
  have hY_eval : ∀ F P g, law.yieldFunc 0 F P g = -g 0 := fun F P g ↦ by
    simp [law, schmidYieldResponse_apply, resolvedShearStress_apply, cauchyStress_apply, stressN]
  have hy_c1 : ContDiff ℝ 1 (uncurry yBar) := by
    have h1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        p.2 + p.2 * (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1) :=
      contDiff_snd.add (contDiff_snd.mul
        ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
          contDiff_fst))
    exact h1.add (h2.smul contDiff_const)
  have hF_c1 : ContDiff ℝ 1 (uncurry FBar) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have hF_unit : ∀ x t, IsUnit (UBar.F x t) := fun _ t ↦ by
    refine ⟨⟨1 + t • Matrix.single 0 1 (1 : ℝ), 1 - t • Matrix.single 0 1 (1 : ℝ), ?_, ?_⟩, rfl⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
  have hdy : ∀ x t i j, spatialPartial j (fun z ↦ yBar z t i) x = FBar x t i j := by
    intro x t i j
    have hy_fun : (fun z : EuclideanSpace ℝ (Fin 3) ↦ yBar z t i) =
        fun z ↦ z i + (if i = 0 then t + t * z 1 else 0) := by
      ext z; simp [yBar]
    rw [spatialPartial_apply, hy_fun]
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ if i = 0 then t + t * z 1 else 0)
        (if i = 0 then t • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          else 0) x := by
      by_cases hi : i = 0
      · subst hi; simp only [ite_true]
        have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ t + t * z 1)
            (0 + t • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
          (hasFDerivAt_const t x).add
            (((EuclideanSpace.proj (1 : Fin 3) :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul t)
        rw [zero_add] at h1
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp)
      · simp [hi, hasFDerivAt_const]
    have hfderiv_eq : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦
        z i + if i = 0 then t + t * z 1 else 0) x =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          (if i = 0 then t • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
            else 0) :=
      (hp0.add hp1).fderiv
    rw [hfderiv_eq]
    simp only [add_apply, FBar, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
  have hreg : RateIndependentRegularity law bc UBar := by
    rw [rateIndependentRegularity_iff]
    refine ⟨contDiff_const, fun α ↦ ?_, fun _ _ ↦ continuous_const, hy_c1, hF_c1,
      contDiff_const, contDiff_const, continuous_const, continuous_const, continuous_const,
      continuous_const, hy_c1.continuous, continuous_const, continuous_const⟩
    rw [Subsingleton.elim α 0]
    have heq : (uncurry fun x t ↦ law.yieldFunc 0 (UBar.F x t) (UBar.P x t) (UBar.g x t)) =
        fun _ ↦ (0 : ℝ) := by
      ext ⟨x, t⟩; simp [hY_eval, UBar]
    rw [heq]; exact continuous_const
  have hsol : IsRateIndependentPrimalSolution Ω (frontier Ω) (frontier Ω) DΩ 1 law bc UBar := by
    rw [isRateIndependentPrimalSolution_iff]
    refine ⟨fun x _ t _ i ↦ ?_, fun x _ t _ i j ↦ ?_, fun x _ t _ α ↦ ?_,
      fun x _ t _ i j ↦ ?_, fun x _ t _ α ↦ ?_, fun x _ t _ α ↦ ?_,
      fun x _ t _ α ↦ ?_, fun x _ t _ i ↦ ?_, fun _ _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ _ ↦ by simp [law, stressN],
      fun x _ t _ ↦ (contDiff_spaceSlice hy_c1 t).differentiable one_ne_zero x,
      fun _ _ _ _ _ _ ↦ differentiableAt_const _,
      fun _ _ _ _ ↦ differentiableAt_const _⟩
    · simp [riEquilibriumResidual_apply, law, stressN]
    · simp only [riPlasticFlowResidual_apply, UBar, WithLp.ofLp_zero, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, sub_zero]
      change timePartial (fun _ _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) x t = 0
      rw [timePartial_apply, deriv_const]
    · rw [Subsingleton.elim α 0]
      simp only [riHardeningResidual_apply, UBar, WithLp.ofLp_zero, Pi.zero_apply, law, hardening,
        mul_zero, Finset.sum_const_zero, sub_zero]
      exact timePartial_zero x t
    · simp only [riDeformationGradResidual_apply, UBar, hdy, sub_self]
    · rw [Subsingleton.elim α 0]; simp [hY_eval, UBar]
    · rw [Subsingleton.elim α 0]; simp [hY_eval, UBar]
    · rw [Subsingleton.elim α 0]; simp [UBar]
    · simp [riTractionBdryResidual_apply, law, stressN, bc]
  have hDtP_nbhd : ∀ 𝒟 : RateIndependentDualJet 1,
      (∑ j : Fin 3, 𝒟.Pi 0 j ^ 2) + 𝒟.mu 0 ^ 2 < 1 / 2 →
      ∀ x t, IsRateIndependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t := by
    intro 𝒟 hsmall x t
    have hden_pos : 0 < den 𝒟 := by dsimp only [den]; linarith
    have hden_ne : den 𝒟 ≠ 0 := hden_pos.ne'
    have hY_g : fderiv ℝ (fun g' ↦ law.yieldFunc 0 (uDtP 𝒟 x t).F (uDtP 𝒟 x t).P g')
        (uDtP 𝒟 x t).g (EuclideanSpace.single 0 1) = -1 := by
      have hd : HasFDerivAt (fun g' : EuclideanSpace ℝ (Fin 1) ↦ -g' 0)
          (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
          (uDtP 𝒟 x t).g :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.neg
      simp_rw [hY_eval]
      rw [hd.fderiv]
      simp
    have hs0 : ∀ i : Fin 3, (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp i =
        if i = 0 then 1 else 0 := fun i ↦ by
      simp
    have hs1 : ∀ k : Fin 3, (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp k =
        if k = 1 then 1 else 0 := fun k ↦ by
      simp
    rw [isRateIndependentDtPStationary_iff]
    refine ⟨fun i ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_, fun μ ↦ ?_, fun α ↦ ?_, fun α ↦ ?_,
      fun α ↦ ?_⟩
    · simp [uDtP, W]
    · simp [uDtP, law, stressN, W]
    · rw [Fin.sum_univ_one]
      have hP_sub : (uDtP 𝒟 x t).P r s - UBar.P x t r s =
          𝒟.dtPi r s + num 𝒟 / den 𝒟 * 𝒟.Pi 0 s * if r = 1 then (1 : ℝ) else 0 := by
        dsimp only [uDtP, UBar]
        simp only [Matrix.add_apply, Matrix.of_apply]
        ring
      rw [hP_sub]
      dsimp only [law, stressN, m, n, W, uDtP, UBar]
      simp only [fderiv_const_apply, zero_apply, hs0, hs1, zero_mul, mul_zero,
        add_zero, shiftedPowerScale_apply, one_mul]
      rw [Fin.sum_univ_three]
      fin_cases r <;> fin_cases s <;> norm_num <;> ring
    · rw [Subsingleton.elim μ 0, Fin.sum_univ_one, hY_g]
      simp [law, hardening, shiftedPowerScale_apply, W, uDtP, UBar]
      ring
    · rw [Subsingleton.elim α 0, Fin.sum_univ_one, hY_eval]
      set S0 : ℝ := 𝒟.Pi 0 0 * 𝒟.dtPi 1 0 + 𝒟.Pi 0 1 * (1 + 𝒟.dtPi 1 1) + 𝒟.Pi 0 2 * 𝒟.dtPi 1 2
      set S2 : ℝ := 𝒟.Pi 0 0 ^ 2 + 𝒟.Pi 0 1 ^ 2 + 𝒟.Pi 0 2 ^ 2
      have hsum_P : (∑ i : Fin 3, ∑ j : Fin 3,
          𝒟.Pi i j * (m 0).ofLp i * ∑ k : Fin 3, (n 0).ofLp k * (uDtP 𝒟 x t).P k j) =
          S0 + S2 * (num 𝒟 / den 𝒟) := by
        dsimp only [m, n, uDtP, UBar, S0, S2]
        rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp only [hs0, hs1, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
        norm_num
        ring
      have hnum_rw : num 𝒟 =
          S0 + (𝒟.dtCapGamma.ofLp 0 + 𝒟.rho.ofLp 0) * 𝒟.mu.ofLp 0 - 𝒟.nu.ofLp 0 := by
        dsimp only [num, S0]
        rw [Fin.sum_univ_three]
        simp only [Matrix.one_apply]
        norm_num
      have hden_rw : den 𝒟 = 1 - S2 - 𝒟.mu.ofLp 0 ^ 2 := by
        dsimp only [den, S2]
        rw [Fin.sum_univ_three]
      have hden_ne' : 1 - S2 - 𝒟.mu.ofLp 0 ^ 2 ≠ 0 := hden_rw ▸ hden_ne
      dsimp only [law, hardening, W, uDtP, UBar]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, one_mul]
      rw [hsum_P, hnum_rw, hden_rw]
      field_simp [hden_ne']
      ring
    · rw [Subsingleton.elim α 0]; simp [uDtP, UBar, W]
    · rw [Subsingleton.elim α 0]; simp [uDtP, UBar, W]
  have hdual := rateIndependentDual_zero_solution_of_primalSolution hDΩ isBounded_ball
    isOpen_ball.measurableSet Subset.rfl isClosed_frontier.measurableSet Subset.rfl
    isClosed_frontier.measurableSet zero_le_one law bc zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one le_rfl le_rfl le_rfl
    (by norm_num : (2 : ℝ) < 4) UBar hreg hsol uDtP
    (fun x t ↦ hDtP_nbhd 0 (by
      change (∑ j : Fin 3, (0 : ℝ) ^ 2) + (0 : ℝ) ^ 2 < 1 / 2
      norm_num) x t)
  refine ⟨law, bc, W, UBar, uDtP, hDΩ, ?_, ?_, rfl,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    le_rfl, le_rfl, le_rfl, by norm_num, ?_, hF_unit, fun _ _ ↦ isUnit_one, hreg, hsol,
    hDtP_nbhd, hdual.1, hdual.2⟩
  · intro hm0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hm0
    simp [law, m] at h0
  · intro hn0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hn0
    simp [law, n] at h0
  · intro heq
    have h0 : (UBar.y 0 0).ofLp 0 = (UBar.y 0 1).ofLp 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
    simp [UBar, yBar] at h0

end ConverseAndExistence

end Papers.arxiv_2310_03201
