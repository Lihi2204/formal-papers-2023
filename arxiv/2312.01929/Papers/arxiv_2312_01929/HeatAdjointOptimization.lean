module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.HeatAdjoint

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Adjoint 1D Heat Optimization: Gradients, $\kappa_1/\kappa_2$ Tests, and Flows

Formalizes the $L^2(0, T)$ and $H^1_0(0, T; \ell)$ Riesz gradients and normal elements for the
1D heat control problems, Gâteaux derivative identities, quadratic $\kappa_1, \kappa_2$ error
identities and limits, endpoint preservation along projected and retracted gradient flows, the
Algorithm 1 line-14 update erratum, and an explicit non-degenerate analytic heat-control witness
(`arXiv:2312.01929v2`, Sections 3.1, 3.2, 4.1, and 5.1) under standard Lean axioms.

## Main declarations

* `heatGradL2`, `heatNormalL2`, `heatObjective_add_smul_perturbation`,
  `heatAvgEnergy_add_smul_perturbation`, `hasDerivAt_heatObjective_perturbation`,
  `hasDerivAt_heatObjective_adjoint`, `hasDerivAt_heatAvgEnergy_perturbation`,
  `hasDerivAt_heatAvgEnergy_adjoint`, `one_sub_kappa1_eq`, `tendsto_kappa1_one`,
  `one_sub_kappa2_eq`, `tendsto_kappa2_one`: Gâteaux derivatives and $\kappa$-test formulas.
* `heatSobolevGradH10`, `heatSobolevNormalH10`, `heatClassicalGradH1`, `heatClassicalNormalH1`,
  `projGradFlow_endpoint_eq`, `retractedGradFlow_endpoint_zero`,
  `heatAvgEnergy_retractedGradFlow_eq`, `algo1_project_state_not_descent`: $H^1_0(0, T; \ell)$
  Riesz gradients, endpoint preservation, and Algorithm 1 erratum analysis.
* `heat_adjoint_control_analytic_witness`: analytic heat-control witness on $[0, 1] \times [0, 1]$.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  Sec. 3.1, Sec. 3.2, Sec. 4.1,
  Sec. 5.1.

## Formalization Notes

* Section 3.2 (`\label{algo1}`, line 14): the printed update projects the iterate $\phi^{(n)}$
  instead of $\nabla_{\phi} \mathcal{J}(\phi^{(n)})$, failing descent when
  $\langle \nabla_{\phi}\mathcal{J}(\phi), P_{\mathcal{T}\mathcal{M}_{\phi}}\phi \rangle \le 0$
  (`algo1_project_state_not_descent`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_01929
open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Matrix Pointwise Topology

private lemma continuousOn_slice_x' {a b T x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ Icc a b)) : ContinuousOn (fun t ↦ F (t, x₀)) (Icc 0 T) :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hx₀⟩

private lemma intervalIntegrable_uncurry_x' {a b T : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (F t) volume a b :=
  (hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦
    ⟨ht, hx⟩).intervalIntegrable_of_Icc hab

private lemma continuousOn_integral_x' {a b T : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ x in a..b, F t x) (Icc 0 T) :=
  intervalIntegral.continuousOn_integral_of_continuousOn
    (hF.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩) continuousOn_const
    continuousOn_const (fun _ _ ↦ left_mem_Icc.2 hab) (fun _ _ ↦ right_mem_Icc.2 hab)

private lemma intervalIntegrable_of_eqOn_Ioc' {T : ℝ} (hT : 0 ≤ T) {g gCont : ℝ → ℝ}
    (hgCont : ContinuousOn gCont (Icc 0 T)) (heq : ∀ t ∈ Ioc 0 T, g t = gCont t) :
    IntervalIntegrable g volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (hgCont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun t ht ↦ (heq t ht).symm) measurableSet_Ioc

private lemma vadd_neg_Icc_zero' (T : ℝ) : T +ᵥ -(Icc (0 : ℝ) T) = Icc 0 T := by
  ext y; simp only [Set.mem_vadd_set, Set.mem_neg, mem_Icc, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨_, _⟩, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨y - T, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma mapsTo_timeRev' (T : ℝ) : MapsTo (fun t : ℝ ↦ T - t) (Icc 0 T) (Icc 0 T) :=
  fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-! ### Section 1: $L^2$ Gradients, Gâteaux Derivatives, and Quadratic $\kappa_1, \kappa_2$ Laws -/

section L2GradientsAndKappa

/-- $L^2(0, T)$ gradient of the boundary-tracking objective. -/
def heatGradL2 (a : ℝ) (uStar : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := -uStar t a

/-- Definitional formula for `heatGradL2`. -/
theorem heatGradL2_def (a : ℝ) (uStar : ℝ → ℝ → ℝ) (t : ℝ) :
    heatGradL2 a uStar t = -uStar t a := by rfl

/-- $L^2(0, T)$ normal element of the time-averaged energy manifold. -/
def heatNormalL2 (a : ℝ) (vStar : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := -vStar t a

/-- Definitional formula for `heatNormalL2`. -/
theorem heatNormalL2_def (a : ℝ) (vStar : ℝ → ℝ → ℝ) (t : ℝ) :
    heatNormalL2 a vStar t = -vStar t a := by rfl

/-- Continuity on $[0, T]$ of the left-boundary trace $t \mapsto -v(t, a)$ ($a \le b$). -/
theorem SolvesHeatAdjointIBVP.continuousOn_neg_trace_left {a b T : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : SolvesHeatAdjointIBVP a b T f gR v) :
    ContinuousOn (fun t ↦ -v t a) (Icc 0 T) := by
  have hp := hv.contDiffParabolicOn; rw [contDiffParabolicOn_def] at hp
  exact (continuousOn_slice_x' (left_mem_Icc.2 hab) hp.1).neg

/-- Continuity of `heatGradL2 a uStar` on $[0, T]$ for any `SolvesHeatObjAdjoint` solution. -/
theorem continuousOn_heatGradL2 {a b T : ℝ} (hab : a ≤ b) {ub : ℝ → ℝ}
    {u uStar : ℝ → ℝ → ℝ} (huStar : SolvesHeatObjAdjoint a b T ub u uStar) :
    ContinuousOn (heatGradL2 a uStar) (Icc 0 T) := by
  rw [solvesHeatObjAdjoint_def] at huStar
  exact (huStar.continuousOn_neg_trace_left hab).congr fun t _ ↦ heatGradL2_def a uStar t

/-- Continuity of `heatNormalL2 a vStar` on $[0, T]$ for any `SolvesHeatEnergyAdjoint`. -/
theorem continuousOn_heatNormalL2 {a b T : ℝ} (hab : a ≤ b) {u vStar : ℝ → ℝ → ℝ}
    (hvStar : SolvesHeatEnergyAdjoint a b T u vStar) :
    ContinuousOn (heatNormalL2 a vStar) (Icc 0 T) := by
  rw [solvesHeatEnergyAdjoint_def] at hvStar
  exact (hvStar.continuousOn_neg_trace_left hab).congr fun t _ ↦ heatNormalL2_def a vStar t

/-- Exact quadratic expansion of `heatObjective` along $u + \epsilon u'$. -/
theorem heatObjective_add_smul_perturbation (b T : ℝ) (ub : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ) (ε : ℝ)
    (h1 : IntervalIntegrable (fun t ↦ (u t b - ub t) ^ 2) volume 0 T)
    (h2 : IntervalIntegrable (fun t ↦ (u t b - ub t) * u' t b) volume 0 T)
    (h3 : IntervalIntegrable (fun t ↦ u' t b ^ 2) volume 0 T) :
    heatObjective b T ub (u + ε • u') = heatObjective b T ub u +
      ε * (∫ t in (0 : ℝ)..T, (u t b - ub t) * u' t b) +
      ε ^ 2 * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, u' t b ^ 2) := by
  have hexp : (fun t ↦ ((u + ε • u') t b - ub t) ^ 2) =
      fun t ↦ (u t b - ub t) ^ 2 + 2 * ε * ((u t b - ub t) * u' t b) + ε ^ 2 * u' t b ^ 2 :=
    funext fun t ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heatObjective_def, heatObjective_def, hexp,
    intervalIntegral.integral_add (h1.add (h2.const_mul (2 * ε))) (h3.const_mul (ε ^ 2)),
    intervalIntegral.integral_add h1 (h2.const_mul (2 * ε)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- Exact quadratic expansion of `heatAvgEnergy` along $u + \epsilon u'$. -/
theorem heatAvgEnergy_add_smul_perturbation {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {u u' : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b))
    (hu' : ContinuousOn (Function.uncurry u') (Icc 0 T ×ˢ Icc a b)) (ε : ℝ) :
    heatAvgEnergy a b T (u + ε • u') = heatAvgEnergy a b T u +
      ε * (T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in a..b, u t x * u' t x) +
      ε ^ 2 * heatAvgEnergy a b T u' := by
  rw [heatAvgEnergy_eq_double_integral, heatAvgEnergy_eq_double_integral,
    heatAvgEnergy_eq_double_integral]
  have hu2 : ContinuousOn (Function.uncurry fun t x ↦ u t x ^ 2) (Icc 0 T ×ˢ Icc a b) :=
    (hu.pow 2).congr fun _ _ ↦ rfl
  have huu' : ContinuousOn (Function.uncurry fun t x ↦ u t x * u' t x) (Icc 0 T ×ˢ Icc a b) :=
    (hu.mul hu').congr fun _ _ ↦ rfl
  have hu'2 : ContinuousOn (Function.uncurry fun t x ↦ u' t x ^ 2) (Icc 0 T ×ˢ Icc a b) :=
    (hu'.pow 2).congr fun _ _ ↦ rfl
  have h1 := (continuousOn_integral_x' hab hu2).intervalIntegrable_of_Icc (μ := volume) hT
  have h2 := (continuousOn_integral_x' hab huu').intervalIntegrable_of_Icc (μ := volume) hT
  have h3 := (continuousOn_integral_x' hab hu'2).intervalIntegrable_of_Icc (μ := volume) hT
  have hin : ∀ t ∈ Icc 0 T, ∫ x in a..b, ((u + ε • u') t x) ^ 2 =
      (∫ x in a..b, u t x ^ 2) + 2 * ε * (∫ x in a..b, u t x * u' t x) +
        ε ^ 2 * (∫ x in a..b, u' t x ^ 2) := fun t ht ↦ by
    have i1 := intervalIntegrable_uncurry_x' hab hu2 ht
    have i2 := intervalIntegrable_uncurry_x' hab huu' ht
    have i3 := intervalIntegrable_uncurry_x' hab hu'2 ht
    rw [show (fun x ↦ ((u + ε • u') t x) ^ 2) = fun x ↦
        u t x ^ 2 + 2 * ε * (u t x * u' t x) + ε ^ 2 * u' t x ^ 2 from
        funext fun x ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _),
      intervalIntegral.integral_add i1 (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr fun t ht ↦ hin t (uIcc_of_le hT ▸ ht),
    intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
    intervalIntegral.integral_add h1 (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

private lemma hasDerivAt_quadratic (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) c₁ 0 :=
  (((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).mul_const c₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)).congr_deriv (by ring)

/-- Directional Gâteaux derivative of `heatObjective` along perturbation `u'`. -/
theorem hasDerivAt_heatObjective_perturbation (b T : ℝ) (ub : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ)
    (h1 : IntervalIntegrable (fun t ↦ (u t b - ub t) ^ 2) volume 0 T)
    (h2 : IntervalIntegrable (fun t ↦ (u t b - ub t) * u' t b) volume 0 T)
    (h3 : IntervalIntegrable (fun t ↦ u' t b ^ 2) volume 0 T) :
    HasDerivAt (fun ε : ℝ ↦ heatObjective b T ub (u + ε • u'))
      (∫ t in (0 : ℝ)..T, (u t b - ub t) * u' t b) 0 := by
  simpa only [funext fun ε ↦ heatObjective_add_smul_perturbation b T ub u u' ε h1 h2 h3] using
    hasDerivAt_quadratic (heatObjective b T ub u) (∫ t in (0 : ℝ)..T, (u t b - ub t) * u' t b)
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, u' t b ^ 2)

private lemma heatObj_intervalIntegrable_of_adjoint {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {ub φ' : ℝ → ℝ} {u u' uStar : ℝ → ℝ → ℝ}
    (hu' : SolvesHeatPerturbation a b T φ' u') (huStar : SolvesHeatObjAdjoint a b T ub u uStar) :
    IntervalIntegrable (fun t ↦ (u t b - ub t) ^ 2) volume 0 T ∧
      IntervalIntegrable (fun t ↦ (u t b - ub t) * u' t b) volume 0 T ∧
      IntervalIntegrable (fun t ↦ u' t b ^ 2) volume 0 T := by
  rw [solvesHeatPerturbation_def, solvesHeatIBVP_def] at hu'
  rw [solvesHeatObjAdjoint_def, solvesHeatAdjointIBVP_def] at huStar
  have hpu' := hu'.1; have hps := huStar.1; rw [contDiffParabolicOn_def] at hpu' hps
  have hg := continuousOn_slice_x' (right_mem_Icc.2 hab.le) hps.2.2.2.2.1
  have hu'b := continuousOn_slice_x' (right_mem_Icc.2 hab.le) hpu'.1
  exact ⟨intervalIntegrable_of_eqOn_Ioc' hT.le (hg.pow 2) fun t ht ↦ by simp [huStar.2.2.2.1 t ht],
    intervalIntegrable_of_eqOn_Ioc' hT.le (hg.mul hu'b) fun t ht ↦ by simp [huStar.2.2.2.1 t ht],
    (hu'b.pow 2).intervalIntegrable_of_Icc hT.le⟩

/-- Adjoint $L^2(0, T)$ Riesz representation of the Gâteaux derivative of `heatObjective`. -/
theorem hasDerivAt_heatObjective_adjoint {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {ub φ' : ℝ → ℝ} {u u' uStar : ℝ → ℝ → ℝ}
    (hu' : SolvesHeatPerturbation a b T φ' u') (huStar : SolvesHeatObjAdjoint a b T ub u uStar) :
    HasDerivAt (fun ε : ℝ ↦ heatObjective b T ub (u + ε • u'))
      (∫ t in (0 : ℝ)..T, heatGradL2 a uStar t * φ' t) 0 := by
  obtain ⟨h1, h2, h3⟩ := heatObj_intervalIntegrable_of_adjoint hab hT hu' huStar
  simpa [heatGradL2_def, heatObjective_duality hab hT hu' huStar] using
    hasDerivAt_heatObjective_perturbation b T ub u u' h1 h2 h3

/-- Directional Gâteaux derivative of `heatAvgEnergy` along perturbation `u'`. -/
theorem hasDerivAt_heatAvgEnergy_perturbation {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {u u' : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b))
    (hu' : ContinuousOn (Function.uncurry u') (Icc 0 T ×ˢ Icc a b)) :
    HasDerivAt (fun ε : ℝ ↦ heatAvgEnergy a b T (u + ε • u'))
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in a..b, u t x * u' t x) 0 := by
  simpa only [funext fun ε ↦ heatAvgEnergy_add_smul_perturbation hab hT hu hu' ε] using
    hasDerivAt_quadratic (heatAvgEnergy a b T u)
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in a..b, u t x * u' t x) (heatAvgEnergy a b T u')

/-- Adjoint $L^2(0, T)$ Riesz representation of the Gâteaux derivative of `heatAvgEnergy`. -/
theorem hasDerivAt_heatAvgEnergy_adjoint {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {φ' : ℝ → ℝ} {u u' vStar : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b))
    (hu' : SolvesHeatPerturbation a b T φ' u') (hvStar : SolvesHeatEnergyAdjoint a b T u vStar) :
    HasDerivAt (fun ε : ℝ ↦ heatAvgEnergy a b T (u + ε • u'))
      (∫ t in (0 : ℝ)..T, heatNormalL2 a vStar t * φ' t) 0 := by
  have hu'0 := hu'; rw [solvesHeatPerturbation_def, solvesHeatIBVP_def] at hu'0
  have hpu' := hu'0.1; rw [contDiffParabolicOn_def] at hpu'
  simpa [heatNormalL2_def, heatAvgEnergy_duality hab hT hu' hvStar] using
    hasDerivAt_heatAvgEnergy_perturbation hab.le hT.le hu hpu'.1

private lemma uSol_add_smul_eqOn {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ) {u₀ : ℝ → ℝ}
    (huSol : ∀ ψ : Y, SolvesHeatIBVP a b T u₀ (fluxMap ψ) (uSol ψ))
    (φ : Y) {φ' : Y} {u' : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T (fluxMap φ') u')
    (ε : ℝ) : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, uSol (φ + ε • φ') t x = (uSol φ + ε • u') t x := by
  have hadd := (huSol φ).add_smul_perturbation hab hT ε hu'
  rw [← map_smul, ← map_add] at hadd; exact SolvesHeatIBVP.unique hab hT (huSol (φ + ε • φ')) hadd

/-- Reduced-state superposition for `heatObjective` on a linear boundary-flux space `Y`. -/
theorem heatObjective_sol_add_smul {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ) {u₀ ub : ℝ → ℝ}
    (huSol : ∀ ψ : Y, SolvesHeatIBVP a b T u₀ (fluxMap ψ) (uSol ψ))
    {φ φ' : Y} {u' : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T (fluxMap φ') u') (ε : ℝ) :
    heatObjective b T ub (uSol (φ + ε • φ')) = heatObjective b T ub (uSol φ + ε • u') := by
  have heq := uSol_add_smul_eqOn hab hT fluxMap uSol huSol φ hu' ε
  rw [heatObjective_def, heatObjective_def, intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
    rw [heq t (Ioc_subset_Icc_self ht) b (right_mem_Icc.2 hab.le)]

/-- Reduced-state superposition for `heatAvgEnergy` on a linear boundary-flux space `Y`. -/
theorem heatAvgEnergy_sol_add_smul {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ) {u₀ : ℝ → ℝ}
    (huSol : ∀ ψ : Y, SolvesHeatIBVP a b T u₀ (fluxMap ψ) (uSol ψ))
    {φ φ' : Y} {u' : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T (fluxMap φ') u') (ε : ℝ) :
    heatAvgEnergy a b T (uSol (φ + ε • φ')) = heatAvgEnergy a b T (uSol φ + ε • u') := by
  have heq := uSol_add_smul_eqOn hab hT fluxMap uSol huSol φ hu' ε
  rw [heatAvgEnergy_eq_double_integral, heatAvgEnergy_eq_double_integral,
    intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
    rw [heq t (Ioc_subset_Icc_self ht) x (Ioc_subset_Icc_self hx)]

/-- Exact linear-in-$\epsilon$ error identity for $\kappa_1(\epsilon)$. -/
theorem one_sub_kappa1_eq {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ) {u₀ ub : ℝ → ℝ}
    (huSol : ∀ ψ : Y, SolvesHeatIBVP a b T u₀ (fluxMap ψ) (uSol ψ))
    {φ φ' : Y} {u' uStar : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T (fluxMap φ') u')
    (huStar : SolvesHeatObjAdjoint a b T ub (uSol φ) uStar) {ε : ℝ} (hε : ε ≠ 0)
    (hdJ : ∫ t in (0 : ℝ)..T, heatGradL2 a uStar t * fluxMap φ' t ≠ 0) :
    let dJ := ∫ t in (0 : ℝ)..T, heatGradL2 a uStar t * fluxMap φ' t
    1 - kappaRatio (fun ψ ↦ heatObjective b T ub (uSol ψ)) φ φ' dJ ε =
      -(((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, u' t b ^ 2) / dJ) * ε := by
  intro dJ; obtain ⟨h1, h2, h3⟩ := heatObj_intervalIntegrable_of_adjoint hab hT hu' huStar
  refine one_sub_kappaRatio_of_quadratic hε hdJ ?_
  rw [heatObjective_sol_add_smul hab hT fluxMap uSol huSol hu' ε,
    heatObjective_add_smul_perturbation b T ub (uSol φ) u' ε h1 h2 h3,
    heatObjective_duality hab hT hu' huStar]; simp [dJ, heatGradL2_def]

/-- Convergence $\kappa_1(\epsilon) \to 1$ as $\epsilon \to 0^+$. -/
theorem tendsto_kappa1_one {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ) {u₀ ub : ℝ → ℝ}
    (huSol : ∀ ψ : Y, SolvesHeatIBVP a b T u₀ (fluxMap ψ) (uSol ψ))
    {φ φ' : Y} {u' uStar : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T (fluxMap φ') u')
    (huStar : SolvesHeatObjAdjoint a b T ub (uSol φ) uStar)
    (hdJ : ∫ t in (0 : ℝ)..T, heatGradL2 a uStar t * fluxMap φ' t ≠ 0) :
    let dJ := ∫ t in (0 : ℝ)..T, heatGradL2 a uStar t * fluxMap φ' t
    Tendsto (kappaRatio (fun ψ ↦ heatObjective b T ub (uSol ψ)) φ φ' dJ) (𝓝[>] 0) (𝓝 1) := by
  intro dJ; refine tendsto_kappaRatio_one ?_ hdJ
  change HasDerivAt (fun ε : ℝ ↦ heatObjective b T ub (uSol (φ + ε • φ'))) dJ 0
  rw [funext (heatObjective_sol_add_smul hab hT fluxMap uSol huSol hu')]
  exact hasDerivAt_heatObjective_adjoint hab hT hu' huStar

/-- Exact linear-in-$\epsilon$ error identity for $\kappa_2(\epsilon)$. -/
theorem one_sub_kappa2_eq {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ) {u₀ : ℝ → ℝ}
    (huSol : ∀ ψ : Y, SolvesHeatIBVP a b T u₀ (fluxMap ψ) (uSol ψ))
    {φ φ' : Y} {u' vStar : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T (fluxMap φ') u')
    (hvStar : SolvesHeatEnergyAdjoint a b T (uSol φ) vStar) {ε : ℝ} (hε : ε ≠ 0)
    (hdE : ∫ t in (0 : ℝ)..T, heatNormalL2 a vStar t * fluxMap φ' t ≠ 0) :
    let dE := ∫ t in (0 : ℝ)..T, heatNormalL2 a vStar t * fluxMap φ' t
    1 - kappaRatio (fun ψ ↦ heatAvgEnergy a b T (uSol ψ)) φ φ' dE ε =
      -(heatAvgEnergy a b T u' / dE) * ε := by
  intro dE; have hu0 := huSol φ; rw [solvesHeatIBVP_def] at hu0
  have hu'0 := hu'; rw [solvesHeatPerturbation_def, solvesHeatIBVP_def] at hu'0
  have hpu := hu0.1; have hpu' := hu'0.1; rw [contDiffParabolicOn_def] at hpu hpu'
  refine one_sub_kappaRatio_of_quadratic hε hdE ?_
  rw [heatAvgEnergy_sol_add_smul hab hT fluxMap uSol huSol hu' ε,
    heatAvgEnergy_add_smul_perturbation hab.le hT.le hpu.1 hpu'.1 ε,
    heatAvgEnergy_duality hab hT hu' hvStar]; simp [dE, heatNormalL2_def]

/-- Convergence $\kappa_2(\epsilon) \to 1$ as $\epsilon \to 0^+$. -/
theorem tendsto_kappa2_one {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ) {u₀ : ℝ → ℝ}
    (huSol : ∀ ψ : Y, SolvesHeatIBVP a b T u₀ (fluxMap ψ) (uSol ψ))
    {φ φ' : Y} {u' vStar : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T (fluxMap φ') u')
    (hvStar : SolvesHeatEnergyAdjoint a b T (uSol φ) vStar)
    (hdE : ∫ t in (0 : ℝ)..T, heatNormalL2 a vStar t * fluxMap φ' t ≠ 0) :
    let dE := ∫ t in (0 : ℝ)..T, heatNormalL2 a vStar t * fluxMap φ' t
    Tendsto (kappaRatio (fun ψ ↦ heatAvgEnergy a b T (uSol ψ)) φ φ' dE) (𝓝[>] 0) (𝓝 1) := by
  intro dE; have hu0 := huSol φ; rw [solvesHeatIBVP_def] at hu0
  have hpu := hu0.1; rw [contDiffParabolicOn_def] at hpu
  refine tendsto_kappaRatio_one ?_ hdE
  change HasDerivAt (fun ε : ℝ ↦ heatAvgEnergy a b T (uSol (φ + ε • φ'))) dE 0
  rw [funext (heatAvgEnergy_sol_add_smul hab hT fluxMap uSol huSol hu')]
  exact hasDerivAt_heatAvgEnergy_adjoint hab hT hpu.1 hu' hvStar

end L2GradientsAndKappa

/-! ### Section 2: Sobolev $H^1_0(0, T; \ell)$ Gradients, Endpoints, and Algorithm 1 -/

section SobolevGradAndFlow

/-- Weak $H^1_0(0, T; \ell)$ Riesz gradient of the boundary-tracking objective. -/
def heatSobolevGradH10 (T ℓ : ℝ) [Fact (0 < ℓ)] (a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (heatGradL2 a uStar) (Icc 0 T)) : WeightedH10 T ℓ :=
  helmholtzDirichletRiesz T ℓ ((memLp_two_of_continuousOn_Icc hcont).toLp (heatGradL2 a uStar))

/-- Definitional formula for `heatSobolevGradH10`. -/
theorem heatSobolevGradH10_def (T ℓ : ℝ) [Fact (0 < ℓ)] (a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (heatGradL2 a uStar) (Icc 0 T)) :
    heatSobolevGradH10 T ℓ a uStar hcont = helmholtzDirichletRiesz T ℓ
      ((memLp_two_of_continuousOn_Icc hcont).toLp (heatGradL2 a uStar)) := by rfl

/-- Weak $H^1_0(0, T; \ell)$ Riesz normal element of the energy manifold. -/
def heatSobolevNormalH10 (T ℓ : ℝ) [Fact (0 < ℓ)] (a : ℝ) (vStar : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (heatNormalL2 a vStar) (Icc 0 T)) : WeightedH10 T ℓ :=
  helmholtzDirichletRiesz T ℓ ((memLp_two_of_continuousOn_Icc hcont).toLp (heatNormalL2 a vStar))

/-- Definitional formula for `heatSobolevNormalH10`. -/
theorem heatSobolevNormalH10_def (T ℓ : ℝ) [Fact (0 < ℓ)] (a : ℝ) (vStar : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (heatNormalL2 a vStar) (Icc 0 T)) :
    heatSobolevNormalH10 T ℓ a vStar hcont = helmholtzDirichletRiesz T ℓ
      ((memLp_two_of_continuousOn_Icc hcont).toLp (heatNormalL2 a vStar)) := by rfl

private lemma inner_toLp_wkpScalarDerivL_zero {T ℓ : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (φ' : WeightedH10 T ℓ) :
    ⟪(memLp_two_of_continuousOn_Icc hg).toLp g,
        wkpScalarDerivL 0 T 1 0 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ =
      ∫ t in (0 : ℝ)..T, g t * TauCeti.W1p.intervalRepresentativeL hT
        (φ' : WeightedH1 T ℓ).toWkp (projIcc 0 T hT.le t) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_of_continuousOn_Icc hg).coeFn_toLp,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT (φ' : WeightedH1 T ℓ).toWkp] with t hgt hφt
  rw [wkpScalarDerivL_zero_apply, TauCeti.Wkp.value_one, hgt, hφt, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Variational Riesz identity for `heatSobolevGradH10`. -/
theorem heatSobolevGradH10_inner {T ℓ : ℝ} [Fact (0 < ℓ)] {a : ℝ} {uStar : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (heatGradL2 a uStar) (Icc 0 T)) (φ' : WeightedH10 T ℓ) :
    ⟪heatSobolevGradH10 T ℓ a uStar hcont, φ'⟫_ℝ =
      ⟪(memLp_two_of_continuousOn_Icc hcont).toLp (heatGradL2 a uStar),
        wkpScalarDerivL 0 T 1 0 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ := by
  rw [heatSobolevGradH10_def, helmholtzDirichletRiesz_inner]

/-- Interval-integral form of `\label{eq:Riesz}` for `heatSobolevGradH10` ($T > 0$). -/
theorem heatSobolevGradH10_inner_integral {T ℓ : ℝ} (hT : 0 < T) [Fact (0 < ℓ)] {a : ℝ}
    {uStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatGradL2 a uStar) (Icc 0 T))
    (φ' : WeightedH10 T ℓ) :
    ⟪heatSobolevGradH10 T ℓ a uStar hcont, φ'⟫_ℝ = ∫ t in (0 : ℝ)..T, heatGradL2 a uStar t *
      TauCeti.W1p.intervalRepresentativeL hT (φ' : WeightedH1 T ℓ).toWkp
        (projIcc 0 T hT.le t) := by
  rw [heatSobolevGradH10_inner, inner_toLp_wkpScalarDerivL_zero hT hcont φ']

/-- Variational Riesz identity for `heatSobolevNormalH10`. -/
theorem heatSobolevNormalH10_inner {T ℓ : ℝ} [Fact (0 < ℓ)] {a : ℝ} {vStar : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (heatNormalL2 a vStar) (Icc 0 T)) (φ' : WeightedH10 T ℓ) :
    ⟪heatSobolevNormalH10 T ℓ a vStar hcont, φ'⟫_ℝ =
      ⟪(memLp_two_of_continuousOn_Icc hcont).toLp (heatNormalL2 a vStar),
        wkpScalarDerivL 0 T 1 0 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ := by
  rw [heatSobolevNormalH10_def, helmholtzDirichletRiesz_inner]

/-- Interval-integral form of `\label{eq:Riesz2}` for `heatSobolevNormalH10` ($T > 0$). -/
theorem heatSobolevNormalH10_inner_integral {T ℓ : ℝ} (hT : 0 < T) [Fact (0 < ℓ)] {a : ℝ}
    {vStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatNormalL2 a vStar) (Icc 0 T))
    (φ' : WeightedH10 T ℓ) :
    ⟪heatSobolevNormalH10 T ℓ a vStar hcont, φ'⟫_ℝ = ∫ t in (0 : ℝ)..T, heatNormalL2 a vStar t *
      TauCeti.W1p.intervalRepresentativeL hT (φ' : WeightedH1 T ℓ).toWkp
        (projIcc 0 T hT.le t) := by
  rw [heatSobolevNormalH10_inner, inner_toLp_wkpScalarDerivL_zero hT hcont φ']

/-- Any $C^1([0, T])$ function vanishing at $t = 0$ and $t = T$ embeds into `WeightedH10 T ℓ`. -/
theorem mem_weightedH10_of_contDiffOn {T ℓ : ℝ} (hT : 0 < T)
    {φ' : ℝ → ℝ} (hφ' : ContDiffOn ℝ 1 φ' (Icc 0 T)) (h0 : φ' 0 = 0) (hT0 : φ' T = 0) :
    ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] φ' (hφ'.of_le (by norm_num)) ∈
      WeightedH10 T ℓ := by
  rw [mem_weightedH10_iff_intervalTraceL_eq_zero hT]
  let uW1 : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 :=
    (ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] φ' (hφ'.of_le (by norm_num))).toWkp
  have hrep : TauCeti.W1p.intervalRepresentativeL hT uW1 =
      ⟨fun t ↦ φ' t.1, hφ'.continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hv := value_ofContDiffOnWeightedHp_ae (p := 1) hT ![1, ℓ] φ' (hφ'.of_le (by norm_num))
    rw [TauCeti.Wkp.value_one] at hv
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hT.le (Ioo_subset_Icc_self htI)]; rfl
  change TauCeti.W1p.intervalTraceL hT uW1 = 0
  rw [TauCeti.W1p.intervalTraceL_apply, hrep]; exact Prod.ext h0 hT0

private lemma inner_toLp_ofContDiffOn {T ℓ : ℝ} (hT : 0 < T) [Fact (0 < ℓ)]
    {g φ' : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hφ' : ContDiffOn ℝ 1 φ' (Icc 0 T))
    (hφ'0 : ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] φ' (hφ'.of_le (by norm_num)) ∈
      WeightedH10 T ℓ) :
    ⟪helmholtzDirichletRiesz T ℓ ((memLp_two_of_continuousOn_Icc hg).toLp g),
        (⟨ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] φ' (hφ'.of_le (by norm_num)),
          hφ'0⟩ : WeightedH10 T ℓ)⟫_ℝ = ∫ t in (0 : ℝ)..T, g t * φ' t := by
  rw [helmholtzDirichletRiesz_inner, L2.inner_def, intervalIntegral.integral_of_le hT.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_of_continuousOn_Icc hg).coeFn_toLp,
    value_ofContDiffOnWeightedHp_ae (p := 1) hT ![1, ℓ] φ'
      (hφ'.of_le (by norm_num))] with t hg' hφ
  rw [wkpScalarDerivL_zero_apply, hg', hφ, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Classical $C^1([0, T])$ perturbations vanishing at $t = 0, T$ satisfy the $H^1_0(0, T; \ell)$
Riesz Gâteaux identity for `heatObjective`. -/
theorem hasDerivAt_heatObjective_sobolevGrad {a b T ℓ : ℝ} (hab : a < b) (hT : 0 < T)
    [Fact (0 < ℓ)] {ub φ' : ℝ → ℝ} {u u' uStar : ℝ → ℝ → ℝ}
    (hu' : SolvesHeatPerturbation a b T φ' u') (huStar : SolvesHeatObjAdjoint a b T ub u uStar)
    (hφ' : ContDiffOn ℝ 1 φ' (Icc 0 T)) (h0 : φ' 0 = 0) (hT0 : φ' T = 0) :
    let hcont := continuousOn_heatGradL2 hab.le huStar
    let φ'H10 : WeightedH10 T ℓ :=
      ⟨ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] φ' (hφ'.of_le (by norm_num)),
        mem_weightedH10_of_contDiffOn hT hφ' h0 hT0⟩
    HasDerivAt (fun ε : ℝ ↦ heatObjective b T ub (u + ε • u'))
      ⟪heatSobolevGradH10 T ℓ a uStar hcont, φ'H10⟫_ℝ 0 := by
  intro hcont φ'H10
  rw [heatSobolevGradH10_def, inner_toLp_ofContDiffOn hT hcont hφ' _]
  exact hasDerivAt_heatObjective_adjoint hab hT hu' huStar

/-- Classical $C^1([0, T])$ perturbations vanishing at $t = 0, T$ satisfy the $H^1_0(0, T; \ell)$
Riesz Gâteaux identity for `heatAvgEnergy`. -/
theorem hasDerivAt_heatAvgEnergy_sobolevNormal {a b T ℓ : ℝ} (hab : a < b) (hT : 0 < T)
    [Fact (0 < ℓ)] {φ' : ℝ → ℝ} {u u' vStar : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b))
    (hu' : SolvesHeatPerturbation a b T φ' u') (hvStar : SolvesHeatEnergyAdjoint a b T u vStar)
    (hφ' : ContDiffOn ℝ 1 φ' (Icc 0 T)) (h0 : φ' 0 = 0) (hT0 : φ' T = 0) :
    let hcont := continuousOn_heatNormalL2 hab.le hvStar
    let φ'H10 : WeightedH10 T ℓ :=
      ⟨ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] φ' (hφ'.of_le (by norm_num)),
        mem_weightedH10_of_contDiffOn hT hφ' h0 hT0⟩
    HasDerivAt (fun ε : ℝ ↦ heatAvgEnergy a b T (u + ε • u'))
      ⟪heatSobolevNormalH10 T ℓ a vStar hcont, φ'H10⟫_ℝ 0 := by
  intro hcont φ'H10
  rw [heatSobolevNormalH10_def, inner_toLp_ofContDiffOn hT hcont hφ' _]
  exact hasDerivAt_heatAvgEnergy_adjoint hab hT hu hu' hvStar

/-- Classical $C^2([0, T])$ Sobolev gradient via Green's solution. -/
def heatClassicalGradH1 (T ℓ a : ℝ) (uStar : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  helmholtzDirichletGreenSol T ℓ (heatGradL2 a uStar)

/-- Definitional formula for `heatClassicalGradH1`. -/
theorem heatClassicalGradH1_def (T ℓ a : ℝ) (uStar : ℝ → ℝ → ℝ) :
    heatClassicalGradH1 T ℓ a uStar =
      helmholtzDirichletGreenSol T ℓ (heatGradL2 a uStar) := by rfl

/-- Classical $C^2([0, T])$ Sobolev normal element via Green's solution. -/
def heatClassicalNormalH1 (T ℓ a : ℝ) (vStar : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  helmholtzDirichletGreenSol T ℓ (heatNormalL2 a vStar)

/-- Definitional formula for `heatClassicalNormalH1`. -/
theorem heatClassicalNormalH1_def (T ℓ a : ℝ) (vStar : ℝ → ℝ → ℝ) :
    heatClassicalNormalH1 T ℓ a vStar =
      helmholtzDirichletGreenSol T ℓ (heatNormalL2 a vStar) := by rfl

/-- Classical $C^2([0, T])$ solvability and vanishing boundary conditions for
`heatClassicalGradH1`. -/
theorem heatClassicalGradH1_solves {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {a : ℝ}
    {uStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatGradL2 a uStar) (Icc 0 T)) :
    SolvesHelmholtzDirichletBVP T ℓ (heatGradL2 a uStar) (heatClassicalGradH1 T ℓ a uStar) ∧
      ContDiff ℝ 2 (heatClassicalGradH1 T ℓ a uStar) ∧
      heatClassicalGradH1 T ℓ a uStar 0 = 0 ∧ heatClassicalGradH1 T ℓ a uStar T = 0 := by
  obtain ⟨hsol, hcd⟩ := helmholtzDirichletGreenSol_solves hT hℓ hcont
  have hsol' := hsol; rw [solvesHelmholtzDirichletBVP_def] at hsol'
  exact ⟨hsol, hcd, hsol'.2.2.1, hsol'.2.2.2⟩

/-- Weak-classical equality: `heatClassicalGradH1` equals `heatSobolevGradH10`. -/
theorem heatClassicalGradH1_eq_sobolevGrad {T ℓ : ℝ} (hT : 0 < T) [hℓ : Fact (0 < ℓ)] {a : ℝ}
    {uStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatGradL2 a uStar) (Icc 0 T)) :
    let g := heatClassicalGradH1 T ℓ a uStar
    let hg := ((heatClassicalGradH1_solves hT hℓ.out hcont).1.contDiffOn.of_le (by norm_num))
    ∃ hg0 : ofContDiffOnWeightedHp hT ![1, ℓ] g hg ∈ WeightedH10 T ℓ,
      (⟨ofContDiffOnWeightedHp hT ![1, ℓ] g hg, hg0⟩ : WeightedH10 T ℓ) =
        heatSobolevGradH10 T ℓ a uStar hcont :=
  ofContDiffOnWeightedHp_eq_helmholtzDirichletRiesz hT hcont
    (heatClassicalGradH1_solves hT hℓ.out hcont).1

/-- Classical $H^1(0, T; \ell)$ Riesz identity for `heatClassicalGradH1`. -/
theorem heatClassicalGradH1_ibp {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {a : ℝ}
    {uStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatGradL2 a uStar) (Icc 0 T))
    {φ' : ℝ → ℝ} (hφ' : ContDiffOn ℝ 1 φ' (Icc 0 T)) (h0 : φ' 0 = 0) (hT0 : φ' T = 0) :
    ∫ t in (0 : ℝ)..T, heatGradL2 a uStar t * φ' t =
      (∫ t in (0 : ℝ)..T, heatClassicalGradH1 T ℓ a uStar t * φ' t) +
        ℓ ^ 2 * ∫ t in (0 : ℝ)..T, derivWithin (heatClassicalGradH1 T ℓ a uStar) (Icc 0 T) t *
          derivWithin φ' (Icc 0 T) t :=
  helmholtzDirichlet_ibp hT (heatClassicalGradH1_solves hT hℓ hcont).1 hφ' h0 hT0

/-- Classical $C^2([0, T])$ solvability and vanishing boundary conditions for
`heatClassicalNormalH1`. -/
theorem heatClassicalNormalH1_solves {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {a : ℝ}
    {vStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatNormalL2 a vStar) (Icc 0 T)) :
    SolvesHelmholtzDirichletBVP T ℓ (heatNormalL2 a vStar) (heatClassicalNormalH1 T ℓ a vStar) ∧
      ContDiff ℝ 2 (heatClassicalNormalH1 T ℓ a vStar) ∧
      heatClassicalNormalH1 T ℓ a vStar 0 = 0 ∧ heatClassicalNormalH1 T ℓ a vStar T = 0 := by
  obtain ⟨hsol, hcd⟩ := helmholtzDirichletGreenSol_solves hT hℓ hcont
  have hsol' := hsol; rw [solvesHelmholtzDirichletBVP_def] at hsol'
  exact ⟨hsol, hcd, hsol'.2.2.1, hsol'.2.2.2⟩

/-- Weak-classical equality for `heatClassicalNormalH1` and `heatSobolevNormalH10`. -/
theorem heatClassicalNormalH1_eq_sobolevNormal {T ℓ : ℝ} (hT : 0 < T) [hℓ : Fact (0 < ℓ)] {a : ℝ}
    {vStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatNormalL2 a vStar) (Icc 0 T)) :
    let n := heatClassicalNormalH1 T ℓ a vStar
    let hn := ((heatClassicalNormalH1_solves hT hℓ.out hcont).1.contDiffOn.of_le (by norm_num))
    ∃ hn0 : ofContDiffOnWeightedHp hT ![1, ℓ] n hn ∈ WeightedH10 T ℓ,
      (⟨ofContDiffOnWeightedHp hT ![1, ℓ] n hn, hn0⟩ : WeightedH10 T ℓ) =
        heatSobolevNormalH10 T ℓ a vStar hcont :=
  ofContDiffOnWeightedHp_eq_helmholtzDirichletRiesz hT hcont
    (heatClassicalNormalH1_solves hT hℓ.out hcont).1

/-- Classical $H^1(0, T; \ell)$ Riesz identity for `heatClassicalNormalH1`. -/
theorem heatClassicalNormalH1_ibp {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {a : ℝ}
    {vStar : ℝ → ℝ → ℝ} (hcont : ContinuousOn (heatNormalL2 a vStar) (Icc 0 T))
    {φ' : ℝ → ℝ} (hφ' : ContDiffOn ℝ 1 φ' (Icc 0 T)) (h0 : φ' 0 = 0) (hT0 : φ' T = 0) :
    ∫ t in (0 : ℝ)..T, heatNormalL2 a vStar t * φ' t =
      (∫ t in (0 : ℝ)..T, heatClassicalNormalH1 T ℓ a vStar t * φ' t) +
        ℓ ^ 2 * ∫ t in (0 : ℝ)..T, derivWithin (heatClassicalNormalH1 T ℓ a vStar) (Icc 0 T) t *
          derivWithin φ' (Icc 0 T) t :=
  helmholtzDirichlet_ibp hT (heatClassicalNormalH1_solves hT hℓ hcont).1 hφ' h0 hT0

/-- Endpoint preservation along `projGradFlow` (Problem 2.B): every iterate preserves the
initial guess's endpoint trace and representative values at $t = 0$ and $t = T$. -/
theorem projGradFlow_endpoint_eq {T ℓ : ℝ} (hT : 0 < T)
    (gradJ normalC : WeightedH1 T ℓ → WeightedH1 T ℓ)
    (hgrad : ∀ φ : WeightedH1 T ℓ, gradJ φ ∈ WeightedH10 T ℓ)
    (hnorm : ∀ φ : WeightedH1 T ℓ, normalC φ ∈ WeightedH10 T ℓ)
    (τ : ℕ → ℝ) (φ₀ : WeightedH1 T ℓ) (n : ℕ) :
    projGradFlow gradJ normalC τ φ₀ n - φ₀ ∈ WeightedH10 T ℓ ∧
      TauCeti.W1p.intervalTraceL hT (projGradFlow gradJ normalC τ φ₀ n).toWkp =
        TauCeti.W1p.intervalTraceL hT φ₀.toWkp ∧
      TauCeti.W1p.intervalRepresentativeL hT (projGradFlow gradJ normalC τ φ₀ n).toWkp
          ⟨0, left_mem_Icc.2 hT.le⟩ =
        TauCeti.W1p.intervalRepresentativeL hT φ₀.toWkp ⟨0, left_mem_Icc.2 hT.le⟩ ∧
      TauCeti.W1p.intervalRepresentativeL hT (projGradFlow gradJ normalC τ φ₀ n).toWkp
          ⟨T, right_mem_Icc.2 hT.le⟩ =
        TauCeti.W1p.intervalRepresentativeL hT φ₀.toWkp ⟨T, right_mem_Icc.2 hT.le⟩ := by
  have hsub : projGradFlow gradJ normalC τ φ₀ n - φ₀ ∈ WeightedH10 T ℓ := by
    induction n with
    | zero => rw [projGradFlow_zero, sub_self]; exact zero_mem _
    | succ k ih =>
        rw [projGradFlow_succ, projGradStep_def, tangentProj1_def, sub_right_comm]
        exact (WeightedH10 T ℓ).sub_mem ih ((WeightedH10 T ℓ).smul_mem _
          ((WeightedH10 T ℓ).sub_mem (hgrad _) ((WeightedH10 T ℓ).smul_mem _ (hnorm _))))
  let uN : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 :=
    (projGradFlow gradJ normalC τ φ₀ n).toWkp
  let u0 : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 := φ₀.toWkp
  have htr : TauCeti.W1p.intervalTraceL hT uN = TauCeti.W1p.intervalTraceL hT u0 :=
    (TauCeti.W1p.intervalTraceL_eq_iff_sub_mem_w1p0Submodule (by simp) hT uN u0).2 <| by
      have hs := (mem_weightedH10_iff _).1 hsub; rwa [WeightedHp.toWkp_sub] at hs
  have htr' := htr
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply, Prod.ext_iff] at htr'
  exact ⟨hsub, htr, htr'.1, htr'.2⟩

/-- Homogeneous endpoint preservation along `retractedGradFlow` (Problem 1.B). -/
theorem retractedGradFlow_endpoint_zero {T ℓ : ℝ} (hT : 0 < T)
    (E : WeightedH1 T ℓ → ℝ) (E₀ : ℝ) (gradJ normalC : WeightedH1 T ℓ → WeightedH1 T ℓ)
    (hgrad : ∀ φ : WeightedH1 T ℓ, gradJ φ ∈ WeightedH10 T ℓ)
    (hnorm : ∀ φ : WeightedH1 T ℓ, normalC φ ∈ WeightedH10 T ℓ)
    (τ : ℕ → ℝ) {φ₀ : WeightedH1 T ℓ} (hφ₀ : φ₀ ∈ WeightedH10 T ℓ) (n : ℕ) :
    retractedGradFlow E E₀ gradJ normalC τ φ₀ n ∈ WeightedH10 T ℓ ∧
      TauCeti.W1p.intervalTraceL hT (retractedGradFlow E E₀ gradJ normalC τ φ₀ n).toWkp = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hT (retractedGradFlow E E₀ gradJ normalC τ φ₀ n).toWkp
          ⟨0, left_mem_Icc.2 hT.le⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hT (retractedGradFlow E E₀ gradJ normalC τ φ₀ n).toWkp
          ⟨T, right_mem_Icc.2 hT.le⟩ = 0 := by
  have hmem : retractedGradFlow E E₀ gradJ normalC τ φ₀ n ∈ WeightedH10 T ℓ := by
    induction n with
    | zero => simpa using hφ₀
    | succ k ih =>
        rw [retractedGradFlow_succ, retractedGradStep_def, quadRetract_def, projGradStep_def,
          tangentProj1_def]
        exact (WeightedH10 T ℓ).smul_mem _ ((WeightedH10 T ℓ).sub_mem ih
          ((WeightedH10 T ℓ).smul_mem _
            ((WeightedH10 T ℓ).sub_mem (hgrad _) ((WeightedH10 T ℓ).smul_mem _ (hnorm _)))))
  let uN : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 :=
    (retractedGradFlow E E₀ gradJ normalC τ φ₀ n).toWkp
  have htr : TauCeti.W1p.intervalTraceL hT uN = 0 :=
    (mem_weightedH10_iff_intervalTraceL_eq_zero hT _).1 hmem
  have htr' := htr; rw [TauCeti.W1p.intervalTraceL_apply, Prod.ext_iff] at htr'
  exact ⟨hmem, htr, htr'.1, htr'.2⟩

/-- Exact constraint satisfaction $[E(\cdot; \phi^{(n)})]_T = E_0$ along `retractedGradFlow`
for Problem 1.B (`u₀ ≡ 0`). -/
theorem heatAvgEnergy_retractedGradFlow_eq {a b T ℓ E₀ : ℝ} (hab : a < b) (hT : 0 < T)
    (fluxMap : WeightedH1 T ℓ →ₗ[ℝ] (ℝ → ℝ))
    (uSol : WeightedH1 T ℓ → ℝ → ℝ → ℝ)
    (huSol : ∀ φ : WeightedH1 T ℓ, SolvesHeatIBVP a b T (fun _ ↦ 0) (fluxMap φ) (uSol φ))
    (hE₀ : 0 ≤ E₀) (gradJ normalC : WeightedH1 T ℓ → WeightedH1 T ℓ)
    (τ : ℕ → ℝ) {φ₀ : WeightedH1 T ℓ} (hφ₀ : heatAvgEnergy a b T (uSol φ₀) = E₀)
    (hpos : ∀ n : ℕ, 0 < heatAvgEnergy a b T (uSol (projGradStep gradJ normalC (τ n)
      (retractedGradFlow (fun φ ↦ heatAvgEnergy a b T (uSol φ)) E₀ gradJ normalC τ φ₀ n))))
    (n : ℕ) :
    heatAvgEnergy a b T
      (uSol (retractedGradFlow (fun φ ↦ heatAvgEnergy a b T (uSol φ)) E₀ gradJ normalC τ φ₀ n)) =
      E₀ :=
  retractedGradFlow_mem
    (isHomogeneousDeg2_heatAvgEnergy_of_zero_ic hab hT fluxMap uSol huSol) hE₀ hφ₀ hpos n

/-- Algorithm 1 line-14 update discrepancy: projecting $\phi$ instead of
$\nabla \mathcal{J}(\phi)$ fails descent whenever $\langle \nabla \mathcal{J}(\phi),
P_{\mathcal{T}\mathcal{M}_{\phi}} \phi \rangle \le 0$. -/
theorem algo1_project_state_not_descent {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {J E : Y → ℝ} {J' E' : Y →L[ℝ] ℝ}
    {E₀ : ℝ} {gradJ normalC : Y → Y} {φ : Y}
    (hE₀ : 0 < E₀) (hφ : E φ = E₀) (hJ : HasFDerivAt J J' φ) (hE : HasGateauxDerivAt E E' φ)
    (hgrad : gradJ φ = rieszRepresenter J') (hN : normalC φ = rieszRepresenter E')
    (hle : inner ℝ (gradJ φ) (tangentProj1 (normalC φ) φ) ≤ 0) :
    let d := tangentProj1 (normalC φ) φ
    HasDerivAt (fun τ : ℝ ↦ J (quadRetract E E₀ (φ - τ • d))) (-inner ℝ (gradJ φ) d) 0 ∧
      HasDerivAt (fun τ : ℝ ↦ J (φ - τ • d)) (-inner ℝ (gradJ φ) d) 0 ∧
      0 ≤ -inner ℝ (gradJ φ) d ∧
      (inner ℝ (gradJ φ) d < 0 → ∃ δ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ < δ →
        J φ < J (quadRetract E E₀ (φ - τ • d)) ∧ J φ < J (φ - τ • d)) := by
  intro d
  have hval : J' (-d) = -inner ℝ (gradJ φ) d := by
    rw [map_neg, ← inner_rieszRepresenter_left J' d, ← hgrad]
  have hret := hasDerivAt_quadRetract_add_smul hE₀ hφ (hE (-d)) <| by
    rw [map_neg, ← inner_rieszRepresenter_left E' d, ← hN, real_inner_comm,
      inner_tangentProj1_normal, neg_zero]
  rw [show (fun τ : ℝ ↦ quadRetract E E₀ (φ + τ • (-d))) =
      fun τ : ℝ ↦ quadRetract E E₀ (φ - τ • d) from by ext τ; simp [sub_eq_add_neg, smul_neg]]
    at hret
  have hJ0 : HasFDerivAt J J' (φ - (0 : ℝ) • d) := by simpa using hJ
  have hJ0r : HasFDerivAt J J' (quadRetract E E₀ (φ - (0 : ℝ) • d)) := by
    simpa [quadRetract_eq_self hE₀ hφ] using hJ
  have hlin : HasDerivAt (fun τ : ℝ ↦ φ - τ • d) (-d) 0 :=
    ((hasDerivAt_const (0 : ℝ) φ).sub ((hasDerivAt_id (0 : ℝ)).smul_const d)).congr_deriv
      (by simp)
  have hd_ret : HasDerivAt (fun τ : ℝ ↦ J (quadRetract E E₀ (φ - τ • d)))
      (-inner ℝ (gradJ φ) d) 0 := by
    simpa [Function.comp_def, hval] using hJ0r.comp_hasDerivAt 0 hret
  have hd_plain : HasDerivAt (fun τ : ℝ ↦ J (φ - τ • d)) (-inner ℝ (gradJ φ) d) 0 := by
    simpa [Function.comp_def, hval] using hJ0.comp_hasDerivAt 0 hlin
  refine ⟨hd_ret, hd_plain, neg_nonneg.2 hle, fun hlt ↦ ?_⟩
  have hlt_ev : ∀ {F : ℝ → ℝ}, F 0 = J φ → HasDerivAt F (-inner ℝ (gradJ φ) d) 0 →
      ∀ᶠ τ : ℝ in 𝓝[>] 0, J φ < F τ := fun {F} hF0 hFd ↦ by
    have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ⁻¹ * (F τ - J φ) := by
      simpa only [zero_add, smul_eq_mul, hF0] using
        hFd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (neg_pos.2 hlt))
    filter_upwards [hev, self_mem_nhdsWithin] with τ hτ hτ0
    have h1 := mul_pos (mem_Ioi.1 hτ0) hτ
    rw [← mul_assoc, mul_inv_cancel₀ (mem_Ioi.1 hτ0).ne', one_mul] at h1; linarith
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hlt_ev (by rw [zero_smul, sub_zero, quadRetract_eq_self hE₀ hφ]) hd_ret).and
      (hlt_ev (by rw [zero_smul, sub_zero]) hd_plain)))
  exact ⟨δ, hδ, fun τ hτ0 hτδ ↦ hmem (by simpa [Real.dist_eq, abs_of_pos hτ0] using hτδ) hτ0⟩

end SobolevGradAndFlow

/-! ### Section 3: Non-Degenerate Analytic Heat-Control Witness on $[0, 1] \times [0, 1]$ -/

section AnalyticControlWitness

private lemma solvesHeatIBVP_unit_cos10 :
    SolvesHeatIBVP 0 1 1 (fun x ↦ 10 * Real.cos (Real.pi * x)) (fun _ ↦ 0)
      ((10 : ℝ) • cosModeHeatSol 0 1) := by
  have hs := (solvesHeatIBVP_cosModeHeatSol zero_lt_one (T := 1) zero_lt_one).smul 10
  convert hs using 1 <;> ext y <;> simp [Pi.smul_apply, smul_eq_mul]

private lemma contDiffParabolicOn_cos_mul_timeDeriv (g g' : ℝ → ℝ)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s ↦ g s * Real.cos (Real.pi * x)) (Icc 0 1) t =
      g' t * Real.cos (Real.pi * x) :=
  ((hd t).mul_const _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma contDiffParabolicOn_cos_mul_xDeriv1 (g : ℝ → ℝ) {t x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun y ↦ g t * Real.cos (Real.pi * y)) (Icc 0 1) x =
      -Real.pi * g t * Real.sin (Real.pi * x) := by
  have hd_cos : HasDerivAt (fun y ↦ g t * Real.cos (Real.pi * y))
      (-Real.pi * g t * Real.sin (Real.pi * x)) x :=
    ((((hasDerivAt_id' x).const_mul Real.pi).cos).const_mul (g t)).congr_deriv (by ring)
  exact hd_cos.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma contDiffParabolicOn_cos_mul_xDeriv2 (g : ℝ → ℝ) {t x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (fun y ↦ g t * Real.cos (Real.pi * y)) (Icc 0 1) x =
      -(Real.pi ^ 2) * (g t * Real.cos (Real.pi * x)) := by
  have hs := uniqueDiffOn_Icc zero_lt_one
  have hcos2 : ContDiff ℝ 2 (fun y : ℝ ↦ g t * Real.cos (Real.pi * y)) := by fun_prop
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hcos2.contDiffAt hx,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y ↦ g t * Real.cos (Real.pi * y)) =
      fun y ↦ -Real.pi * g t * Real.sin (Real.pi * y) := funext fun y ↦
    (((((hasDerivAt_id' y).const_mul Real.pi).cos).const_mul (g t)).congr_deriv (by ring)).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun y ↦ -Real.pi * g t * Real.sin (Real.pi * y))
      (-(Real.pi ^ 2) * (g t * Real.cos (Real.pi * x))) x :=
    ((((hasDerivAt_id' x).const_mul Real.pi).sin).const_mul (-Real.pi * g t)).congr_deriv (by ring)
  exact hd2.deriv

private lemma contDiffParabolicOn_cos_mul (g g' : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hg' : Continuous g') (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) :
    ContDiffParabolicOn 0 1 1 (fun t x ↦ g t * Real.cos (Real.pi * x)) :=
  (contDiffParabolicOn_def 0 1 1 _).2
    ⟨((hg.continuous.comp continuous_fst).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).continuousOn,
      fun _ _ ↦ (hg.mul contDiff_const).contDiffOn,
      ((hg'.comp continuous_fst).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).continuousOn.congr
        fun _ hp ↦ contDiffParabolicOn_cos_mul_timeDeriv g g' hd hp.1,
      fun _ _ ↦ (contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffOn,
      ((continuous_const.mul (hg.continuous.comp continuous_fst)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).continuousOn.congr
        fun _ hp ↦ contDiffParabolicOn_cos_mul_xDeriv1 g hp.2,
      (continuous_const.mul ((hg.continuous.comp continuous_fst).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).continuousOn.congr
        fun _ hp ↦ contDiffParabolicOn_cos_mul_xDeriv2 g hp.2⟩

private lemma cosMode_explicit_on_unit {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    ((10 : ℝ) • cosModeHeatSol 0 1) t x =
      10 * Real.exp (-(Real.pi ^ 2) * t) * Real.cos (Real.pi * x) := by
  let g : ℝ → ℝ := fun s ↦ 10 * Real.exp (-(Real.pi ^ 2) * s)
  let g' : ℝ → ℝ := fun s ↦ -(Real.pi ^ 2) * g s
  have hg : ContDiff ℝ 1 g := (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).of_le le_top
  have hd : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    ((((hasDerivAt_id' s).const_mul (-(Real.pi ^ 2))).exp).const_mul 10).congr_deriv
      (by dsimp [g, g']; ring)
  have hpar := contDiffParabolicOn_cos_mul g g' hg (continuous_const.mul hg.continuous) hd
  have hsol_exp : SolvesHeatIBVP 0 1 1 (fun y ↦ 10 * Real.cos (Real.pi * y)) (fun _ ↦ 0)
      (fun s y ↦ g s * Real.cos (Real.pi * y)) := by
    rw [solvesHeatIBVP_def]
    refine ⟨hpar, fun s hs' y hy ↦ ?_,
      fun s _ ↦ by
        rw [contDiffParabolicOn_cos_mul_xDeriv1 g (left_mem_Icc.2 zero_le_one)]; simp,
      fun s _ ↦ by
        rw [contDiffParabolicOn_cos_mul_xDeriv1 g (right_mem_Icc.2 zero_le_one)]; simp,
      fun y _ ↦ by simp [g]⟩
    rw [heatOp_def, contDiffParabolicOn_cos_mul_timeDeriv g g' hd (Ioc_subset_Icc_self hs'),
      contDiffParabolicOn_cos_mul_xDeriv2 g (Ioo_subset_Icc_self hy)]; dsimp [g, g']; ring
  simpa [g] using
    SolvesHeatIBVP.unique zero_lt_one zero_lt_one solvesHeatIBVP_unit_cos10 hsol_exp t ht x hx

private lemma reflectedHeatFlux_unit_neg {t : ℝ} (ht : t ∈ Ioc 0 1) :
    reflectedHeatFlux 0 1 t < 0 := by
  rw [reflectedHeatFlux_eq zero_lt_one t]; simp only [ht.1, ↓reduceIte]
  have hexp : (3 : ℝ) < Real.exp (2 / t) := by
    have hq := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hq
    exact (by linarith : (3 : ℝ) < Real.exp 2).trans_le <| Real.exp_le_exp.2 <| by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ((one_le_inv₀ ht.1).2 ht.2) two_pos.le
  have hnum := mul_lt_mul_of_pos_right hexp (Real.exp_pos (-9 / (4 * t)))
  rw [← Real.exp_add, show 2 / t + -9 / (4 * t) = -1 / (4 * t) by field_simp [ht.1.ne']; ring]
    at hnum
  rw [show -((2 * (1 : ℝ) - 2 * 0 + 1) ^ 2) / (4 * t) = -9 / (4 * t) by ring,
    show (2 * (1 : ℝ) - 2 * 0 + 1) = 3 by norm_num]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _)) (by linarith)

private lemma hasDerivAt_unit_uStar_at_one :
    HasDerivAt (fun t ↦ -reflectedHeatPerturbation 0 1 (1 - t) 1) 0 1 := by
  have hterm : ∀ {y : ℝ}, 2 ≤ |y| → HasDerivAt (fun t ↦ shiftedHeatKernel1D (1 - t) y) 0 1 :=
    fun {y} hy ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : shiftedHeatKernel1D (1 - 1) y = 0 := by simp [shiftedHeatKernel1D_def]
    have hle : ∀ τ : ℝ, |τ| ≤ 1 / 2 →
        ‖τ⁻¹ • (shiftedHeatKernel1D (1 - (1 + τ)) y - shiftedHeatKernel1D (1 - 1) y)‖ ≤
          2 * Real.sqrt |τ| := fun τ _ ↦ by
      rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hτ : τ < 0
      · have hs : 0 < -τ := neg_pos.2 hτ
        simp only [show 1 - (1 + τ) = -τ by ring, shiftedHeatKernel1D_def, hs, ↓reduceIte,
          abs_of_neg hτ]
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
        have hinv : (-τ)⁻¹ ≤ y ^ 2 / (4 * (-τ)) := by
          have := div_le_div_of_nonneg_right (by nlinarith [sq_abs y] : (4 : ℝ) ≤ y ^ 2)
            (mul_pos (by norm_num : (0 : ℝ) < 4) hs).le
          rwa [show (4 : ℝ) / (4 * (-τ)) = (-τ)⁻¹ by field_simp [hs.ne']] at this
        have hexp2 : Real.exp (-(-τ)⁻¹) ≤ 2 * (-τ) ^ 2 := by
          have hpow := Real.pow_div_factorial_le_exp (-τ)⁻¹ (inv_nonneg.2 hs.le) 2
          simp only [Nat.factorial_two, Nat.cast_ofNat] at hpow; rw [Real.exp_neg]
          simpa [inv_div, inv_pow, inv_inv] using
            inv_anti₀ (div_pos (sq_pos_of_pos (inv_pos.2 hs)) two_pos) hpow
        have hrpow : (-τ)⁻¹ * (-τ) ^ (-1 / 2 : ℝ) * (2 * (-τ) ^ 2) = 2 * Real.sqrt (-τ) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
          have hsq := Real.mul_self_sqrt hs.le
          field_simp [hs.ne', (Real.sqrt_pos.2 hs).ne']; nlinarith
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((Real.exp_le_exp.2 (by rw [neg_div]; exact neg_le_neg hinv)).trans hexp2)
          (Real.rpow_nonneg hs.le _)) (inv_nonneg.2 hs.le)).trans_eq (by rw [← mul_assoc, hrpow])
      · simp only [shiftedHeatKernel1D_def, not_lt.2 (by linarith : 1 - (1 + τ) ≤ 0), ↓reduceIte,
          abs_zero, mul_zero]; positivity
    have hc : ContinuousAt (fun τ : ℝ ↦ 2 * Real.sqrt |τ|) 0 :=
      (continuous_const.mul continuous_abs.sqrt).continuousAt
    refine squeeze_zero_norm' ?_ (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ
    exact hle τ (by simpa [Real.dist_eq] using (Metric.mem_ball.1 hτ).le)
  rw [show (fun t ↦ -reflectedHeatPerturbation 0 1 (1 - t) 1) = fun t ↦ -(shiftedHeatKernel1D
      (1 - t) (1 - (0 - 1)) + shiftedHeatKernel1D (1 - t) ((2 * 1 - 0 + 1) - 1)) from
    funext fun t ↦ by rw [reflectedHeatPerturbation_def]]
  convert ((hterm (y := 1 - (0 - 1)) (by norm_num)).add
    (hterm (y := (2 * 1 - 0 + 1) - 1) (by norm_num))).neg using 1; norm_num

private lemma contDiffParabolicOn_unitFlip {u' : ℝ → ℝ → ℝ} (hu' : ContDiffParabolicOn 0 1 1 u') :
    let wFlip : ℝ → ℝ → ℝ := fun t x ↦ u' t (1 - x)
    ContDiffParabolicOn 0 1 1 wFlip ∧
      (∀ t y : ℝ, derivWithin (wFlip t) (Icc 0 1) y = -derivWithin (u' t) (Icc 0 1) (1 - y)) ∧
      (∀ t y : ℝ, iteratedDerivWithin 2 (wFlip t) (Icc 0 1) y =
        iteratedDerivWithin 2 (u' t) (Icc 0 1) (1 - y)) := by
  intro wFlip
  have hdx1 : ∀ t y : ℝ, derivWithin (wFlip t) (Icc 0 1) y =
      -derivWithin (u' t) (Icc 0 1) (1 - y) := fun t y ↦ by
    change derivWithin (fun z ↦ u' t (1 - z)) (Icc 0 1) y = _
    rw [derivWithin_comp_const_sub, vadd_neg_Icc_zero' 1]
  have hdx2 : ∀ t y : ℝ, iteratedDerivWithin 2 (wFlip t) (Icc 0 1) y =
      iteratedDerivWithin 2 (u' t) (Icc 0 1) (1 - y) := fun t y ↦ by
    change iteratedDerivWithin 2 (fun z ↦ u' t (1 - z)) (Icc 0 1) y = _
    rw [iteratedDerivWithin_comp_const_sub, vadd_neg_Icc_zero' 1]; simp
  rw [contDiffParabolicOn_def] at hu'; refine ⟨?_, hdx1, hdx2⟩; rw [contDiffParabolicOn_def]
  have hrev_x := mapsTo_timeRev' 1
  have hrev_px : MapsTo (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) (Icc 0 1 ×ˢ Icc 0 1)
      (Icc 0 1 ×ˢ Icc 0 1) := fun p hp ↦ ⟨hp.1, hrev_x hp.2⟩
  have hcx : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
  exact ⟨(hu'.1.comp hcx hrev_px).congr fun _ _ ↦ rfl, fun x hx ↦ hu'.2.1 (1 - x) (hrev_x hx),
    (hu'.2.2.1.comp hcx hrev_px).congr fun _ _ ↦ rfl, fun t ht ↦ (hu'.2.2.2.1 t ht).comp
      ((contDiff_const.sub contDiff_id).contDiffOn.of_le le_top) hrev_x,
    (hu'.2.2.2.2.1.comp hcx hrev_px).neg.congr fun p _ ↦ hdx1 p.1 p.2,
    (hu'.2.2.2.2.2.comp hcx hrev_px).congr fun p _ ↦ hdx2 p.1 p.2⟩

private lemma solvesHeatEnergyAdjoint_unit_witness :
    let u : ℝ → ℝ → ℝ := (10 : ℝ) • cosModeHeatSol 0 1
    let g : ℝ → ℝ := fun t ↦
      (5 / Real.pi ^ 2) * (Real.exp (-(Real.pi ^ 2) * t) - Real.exp (Real.pi ^ 2 * (t - 2)))
    let vStar : ℝ → ℝ → ℝ := fun t x ↦ g t * Real.cos (Real.pi * x)
    SolvesHeatEnergyAdjoint 0 1 1 u vStar ∧
      ∀ t : ℝ, HasDerivAt g (-5 * Real.exp (-(Real.pi ^ 2) * t) -
        5 * Real.exp (Real.pi ^ 2 * (t - 2))) t := by
  intro u g vStar
  let g' : ℝ → ℝ :=
    fun t ↦ -5 * Real.exp (-(Real.pi ^ 2) * t) - 5 * Real.exp (Real.pi ^ 2 * (t - 2))
  have hg_cd : ContDiff ℝ 1 g := (contDiff_const.mul ((Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id)).sub (Real.contDiff_exp.comp (contDiff_const.mul
    (contDiff_id.sub contDiff_const))))).of_le le_top
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    refine ((((hasDerivAt_id' t).const_mul (-(Real.pi ^ 2))).exp.sub
      (((hasDerivAt_id' t).sub_const 2).const_mul (Real.pi ^ 2)).exp).const_mul
      (5 / Real.pi ^ 2)).congr_deriv ?_
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero; dsimp [g']; field_simp [hpi]
  have hpar := contDiffParabolicOn_cos_mul g g' hg_cd (by continuity) hg_deriv
  rw [solvesHeatEnergyAdjoint_def, solvesHeatAdjointIBVP_def]
  refine ⟨⟨hpar, fun t ht x hx ↦ ?_,
    fun t _ ↦ by
      rw [contDiffParabolicOn_cos_mul_xDeriv1 g (left_mem_Icc.2 zero_le_one)]; simp,
    fun t _ ↦ by
      rw [contDiffParabolicOn_cos_mul_xDeriv1 g (right_mem_Icc.2 zero_le_one)]; simp,
    fun x _ ↦ by simp [vStar, g, show (1 : ℝ) - 2 = -1 by norm_num]⟩, hg_deriv⟩
  dsimp only [u]
  rw [heatAdjointOp_def,
    contDiffParabolicOn_cos_mul_timeDeriv g g' hg_deriv (Ioc_subset_Icc_self ht),
    contDiffParabolicOn_cos_mul_xDeriv2 g (Ioo_subset_Icc_self hx),
    cosMode_explicit_on_unit (Ioc_subset_Icc_self ht) (Ioo_subset_Icc_self hx)]
  dsimp only [g, g']; have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma eqOn_Icc_unit_of_ae {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hae : f₁ =ᵐ[volume.restrict (Ioo 0 1)] f₂) : EqOn f₁ f₂ (Icc 0 1) := by
  refine Set.EqOn.of_subset_closure (fun t ht ↦ ?_) hf₁.continuousOn hf₂.continuousOn
    Ioo_subset_Icc_self ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)) ▸ subset_rfl)
  by_contra hne
  have hU_pos : 0 < volume (Ioo 0 1 ∩ (fun s ↦ f₁ s - f₂ s) ⁻¹' {0}ᶜ) :=
    (isOpen_Ioo.inter ((hf₁.sub hf₂).isOpen_preimage _ isOpen_compl_singleton)).measure_pos
      volume ⟨t, ht, sub_ne_zero.2 hne⟩
  exact hU_pos.ne' (measure_mono_null (show _ ⊆ {s | f₁ s ≠ f₂ s} ∩ Ioo 0 1 from
    fun _ hs ↦ ⟨sub_ne_zero.1 hs.2, hs.1⟩) (by
      rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.1 hae))

private lemma unit_mul_reflectedHeatFlux_integral_pos {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hle : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 0) (hlt : f (1 / 2) < 0) :
    0 < ∫ t in (0 : ℝ)..1, f t * reflectedHeatFlux 0 1 t := by
  have hc : ContinuousOn (fun t ↦ f t * reflectedHeatFlux 0 1 t) (Icc 0 1) :=
    hf.mul (contDiff_reflectedHeatFlux zero_lt_one).1.continuous.continuousOn
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      continuousOn_const hc (fun t ht ↦ mul_nonneg_of_nonpos_of_nonpos
        (hle t (Ioc_subset_Icc_self ht)) (reflectedHeatFlux_unit_neg ht).le)
      ⟨1 / 2, by norm_num, mul_pos_of_neg_of_neg hlt
        (reflectedHeatFlux_unit_neg ⟨by norm_num, by norm_num⟩)⟩

/-- Complete non-degenerate analytic heat-control witness on $[0, 1] \times [0, 1]$ verifying
`SolvesHeatIBVP`, `SolvesHeatObjAdjoint`, `SolvesHeatEnergyAdjoint`, `heatClassicalGradH1`,
`heatClassicalNormalH1`, non-degeneracy of `tangentProj1`, and $\kappa_1(\epsilon) \to 1$,
$\kappa_2(\epsilon) \to 1$ along genuine PDE solutions. -/
theorem heat_adjoint_control_analytic_witness (ℓ : ℝ) [hℓ : Fact (0 < ℓ)] :
    let u : ℝ → ℝ → ℝ := (10 : ℝ) • cosModeHeatSol 0 1
    let uStar : ℝ → ℝ → ℝ := fun t x ↦ reflectedHeatPerturbation 0 1 (1 - t) (1 - x)
    let ub : ℝ → ℝ := fun t ↦ u t 1 + reflectedHeatFlux 0 1 (1 - t)
    let g : ℝ → ℝ := fun t ↦
      (5 / Real.pi ^ 2) * (Real.exp (-(Real.pi ^ 2) * t) - Real.exp (Real.pi ^ 2 * (t - 2)))
    let vStar : ℝ → ℝ → ℝ := fun t x ↦ g t * Real.cos (Real.pi * x)
    let φ' : ℝ → ℝ := reflectedHeatFlux 0 1
    let u' : ℝ → ℝ → ℝ := reflectedHeatPerturbation 0 1
    let uSol : ℝ → ℝ → ℝ → ℝ := fun s ↦ u + s • u'
    let dJ := ∫ t in (0 : ℝ)..1, heatGradL2 0 uStar t * φ' t
    let dE := ∫ t in (0 : ℝ)..1, heatNormalL2 0 vStar t * φ' t
    SolvesHeatIBVP 0 1 1 (fun x ↦ 10 * Real.cos (Real.pi * x)) (fun _ ↦ 0) u ∧
      SolvesHeatObjAdjoint 0 1 1 ub u uStar ∧ SolvesHeatEnergyAdjoint 0 1 1 u vStar ∧
      SolvesHelmholtzDirichletBVP 1 ℓ (heatGradL2 0 uStar) (heatClassicalGradH1 1 ℓ 0 uStar) ∧
      SolvesHelmholtzDirichletBVP 1 ℓ (heatNormalL2 0 vStar) (heatClassicalNormalH1 1 ℓ 0 vStar) ∧
      (∀ (hcg : ContinuousOn (heatGradL2 0 uStar) (Icc 0 1))
          (hcn : ContinuousOn (heatNormalL2 0 vStar) (Icc 0 1)),
        tangentProj1 (heatSobolevNormalH10 1 ℓ 0 vStar hcn : WeightedH1 1 ℓ)
          (heatSobolevGradH10 1 ℓ 0 uStar hcg : WeightedH1 1 ℓ) ≠ 0) ∧
      dJ ≠ 0 ∧ dE ≠ 0 ∧
      Tendsto (kappaRatio (fun s ↦ heatObjective 1 1 ub (uSol s)) 0 1 dJ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (kappaRatio (fun s ↦ heatAvgEnergy 0 1 1 (uSol s)) 0 1 dE) (𝓝[>] 0) (𝓝 1) := by
  dsimp only; set u : ℝ → ℝ → ℝ := (10 : ℝ) • cosModeHeatSol 0 1
  set uStar : ℝ → ℝ → ℝ := fun t x ↦ reflectedHeatPerturbation 0 1 (1 - t) (1 - x)
  set ub : ℝ → ℝ := fun t ↦ u t 1 + reflectedHeatFlux 0 1 (1 - t)
  set g : ℝ → ℝ := fun t ↦
    (5 / Real.pi ^ 2) * (Real.exp (-(Real.pi ^ 2) * t) - Real.exp (Real.pi ^ 2 * (t - 2)))
  set vStar : ℝ → ℝ → ℝ := fun t x ↦ g t * Real.cos (Real.pi * x)
  set φ' : ℝ → ℝ := reflectedHeatFlux 0 1; set u' : ℝ → ℝ → ℝ := reflectedHeatPerturbation 0 1
  let fluxMap : ℝ →ₗ[ℝ] (ℝ → ℝ) := LinearMap.smulRight (LinearMap.id (R := ℝ) (M := ℝ)) φ'
  let uSol : ℝ → ℝ → ℝ → ℝ := fun s ↦ u + s • u'
  have hu_sol := solvesHeatIBVP_unit_cos10
  have hu'_sol := solvesHeatPerturbation_reflectedHeatPerturbation zero_lt_one (T := 1) zero_lt_one
  have huStar_sol : SolvesHeatObjAdjoint 0 1 1 ub u uStar := by
    let wFlip : ℝ → ℝ → ℝ := fun t x ↦ u' t (1 - x)
    have hu'p := hu'_sol; rw [solvesHeatPerturbation_def, solvesHeatIBVP_def] at hu'p
    obtain ⟨hwFlip_par, hdx1_flip, hdx2_flip⟩ := contDiffParabolicOn_unitFlip hu'p.1
    have hgR_cont : ContinuousOn (fun t ↦ u t 1 - ub t) (Icc 0 1) := by
      rw [show (fun t ↦ u t 1 - ub t) = fun t ↦ -φ' (1 - t) from
        funext fun t ↦ by dsimp only [ub, φ']; ring]
      exact ((contDiff_reflectedHeatFlux zero_lt_one).1.continuous.comp
        (continuous_const.sub continuous_id)).neg.continuousOn
    rw [solvesHeatObjAdjoint_def, solvesHeatAdjointIBVP_iff_timeRev zero_lt_one zero_lt_one
      continuousOn_const hgR_cont uStar, show (fun t x ↦ uStar (1 - t) x) = wFlip from
        funext fun t ↦ funext fun x ↦ by simp [uStar, wFlip, u']]
    refine ⟨hwFlip_par, fun t ht x hx ↦ ?_,
      fun t ht ↦ by rw [hdx1_flip t 0, sub_zero, hu'p.2.2.2.1 t ht, neg_zero],
      fun t ht ↦ by
        rw [hdx1_flip t 1, sub_self, hu'p.2.2.1 t ht]; dsimp [ub, φ']; rw [sub_sub_cancel]; ring,
      fun x hx ↦ hu'p.2.2.2.2 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
    rw [show heatOp 0 1 1 wFlip t x = heatOp 0 1 1 u' t (1 - x) by
      rw [heatOp_def, heatOp_def, hdx2_flip t x]]
    exact (by rw [solvesHeatIBVP_def]; exact hu'p : SolvesHeatIBVP 0 1 1 (fun _ ↦ 0) φ' u'
      ).heatOp_eq_zero_on_Icc zero_lt_one zero_lt_one t (Ioc_subset_Icc_self ht) (1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hvStar_sol, hg_deriv⟩ := solvesHeatEnergyAdjoint_unit_witness
  have hcg := continuousOn_heatGradL2 zero_le_one huStar_sol
  have hcn := continuousOn_heatNormalL2 zero_le_one hvStar_sol
  have hsol_g := (heatClassicalGradH1_solves zero_lt_one hℓ.out hcg).1
  have hsol_n : SolvesHelmholtzDirichletBVP 1 ℓ (heatNormalL2 0 vStar)
      (heatClassicalNormalH1 1 ℓ 0 vStar) :=
    (heatClassicalNormalH1_solves zero_lt_one hℓ.out hcn).1
  have huSol_spec : ∀ s : ℝ, SolvesHeatIBVP 0 1 1 (fun x ↦ 10 * Real.cos (Real.pi * x))
      (fluxMap s) (uSol s) := fun s ↦ by
    convert hu_sol.add_smul_perturbation zero_lt_one zero_lt_one s hu'_sol using 1
    ext t; simp [fluxMap, φ']
  have hu'1_spec : SolvesHeatPerturbation 0 1 1 (fluxMap 1) u' := by
    convert hu'_sol using 1; ext t; simp [fluxMap, φ']
  have hdJ_pos : 0 < ∫ t in (0 : ℝ)..1, heatGradL2 0 uStar t * φ' t :=
    unit_mul_reflectedHeatFlux_integral_pos hcg (fun t _ ↦ by
      rw [heatGradL2_def]; dsimp only [uStar]; rw [sub_zero]
      exact neg_nonpos.2 (reflectedHeatPerturbation_nonneg 0 1 (1 - t) 1)) (by
      rw [heatGradL2_def]; dsimp only [uStar]; rw [sub_zero]
      exact neg_lt_zero.mpr (reflectedHeatPerturbation_pos 0 1 (by norm_num) 1))
  have hdE_pos : 0 < ∫ t in (0 : ℝ)..1, heatNormalL2 0 vStar t * φ' t := by
    refine unit_mul_reflectedHeatFlux_integral_pos hcn (fun t ht ↦ ?_) ?_ <;>
      rw [heatNormalL2_def] <;> dsimp only [vStar] <;> rw [mul_zero, Real.cos_zero, mul_one]
    · exact neg_nonpos.2 (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
        (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [ht.2, sq_pos_of_pos Real.pi_pos]))))
    · exact neg_lt_zero.2 (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
        (sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith [sq_pos_of_pos Real.pi_pos]))))
  have hproj_ne : ∀ (hcg' : ContinuousOn (heatGradL2 0 uStar) (Icc 0 1))
      (hcn' : ContinuousOn (heatNormalL2 0 vStar) (Icc 0 1)),
      tangentProj1 (heatSobolevNormalH10 1 ℓ 0 vStar hcn' : WeightedH1 1 ℓ)
        (heatSobolevGradH10 1 ℓ 0 uStar hcg' : WeightedH1 1 ℓ) ≠ 0 := by
    intro hcg' hcn' hzero; rw [tangentProj1_eq_zero_iff] at hzero; rcases hzero with ⟨c, hceq⟩
    obtain ⟨_, hgeq⟩ := heatClassicalGradH1_eq_sobolevGrad (ℓ := ℓ) zero_lt_one hcg'
    obtain ⟨_, hneq⟩ := heatClassicalNormalH1_eq_sobolevNormal (ℓ := ℓ) zero_lt_one hcn'
    have hg_s := heatClassicalGradH1_solves zero_lt_one hℓ.out hcg'
    have hn_s := heatClassicalNormalH1_solves zero_lt_one hℓ.out hcn'
    let gH := ofContDiffOnWeightedHp (p := 1) zero_lt_one ![1, ℓ]
      (heatClassicalGradH1 1 ℓ 0 uStar) (hg_s.1.contDiffOn.of_le (by norm_num))
    let nH := ofContDiffOnWeightedHp (p := 1) zero_lt_one ![1, ℓ]
      (heatClassicalNormalH1 1 ℓ 0 vStar) (hn_s.1.contDiffOn.of_le (by norm_num))
    have hval_eq : gH = c • nH := (congrArg Subtype.val hgeq).trans
      (hceq.trans (congrArg (c • ·) (congrArg Subtype.val hneq).symm))
    have hae : heatClassicalGradH1 1 ℓ 0 uStar =ᵐ[volume.restrict (Ioo 0 1)]
        fun t ↦ c * heatClassicalNormalH1 1 ℓ 0 vStar t := by
      have hvw := congrArg (fun z : WeightedH1 1 ℓ ↦ TauCeti.Wkp.valueL 1 z.toWkp) hval_eq
      rw [WeightedHp.toWkp_smul, map_smul, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply] at hvw
      filter_upwards [value_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, ℓ] _ _,
        value_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, ℓ] _ _,
        MeasureTheory.Lp.coeFn_smul c (TauCeti.Wkp.value 1 nH.toWkp)] with t ht1 ht2 hsm
      have ht_eq := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo 0 1)) ↦ (f : ℝ → ℝ) t) hvw
      rw [ht1, hsm, Pi.smul_apply, smul_eq_mul, ht2] at ht_eq; exact ht_eq
    have heq_cl : EqOn (heatClassicalGradH1 1 ℓ 0 uStar)
        (fun t ↦ c * heatClassicalNormalH1 1 ℓ 0 vStar t) (Icc 0 1) :=
      eqOn_Icc_unit_of_ae hg_s.2.1.continuous (continuous_const.mul hn_s.2.1.continuous) hae
    have hsrc_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1,
        heatGradL2 0 uStar t = c * heatNormalL2 0 vStar t := fun t ht ↦ by
      have hg_ode := hsol_g; have hn_ode := hsol_n
      rw [solvesHelmholtzDirichletBVP_def] at hg_ode hn_ode
      rw [← hg_ode.2.1 t ht, ← hn_ode.2.1 t ht, iteratedDerivWithin_congr heq_cl
        (Ioo_subset_Icc_self ht), iteratedDerivWithin_const_mul_field,
        heq_cl (Ioo_subset_Icc_self ht)]; ring
    have hsrc_Icc : EqOn (heatGradL2 0 uStar) (fun t ↦ c * heatNormalL2 0 vStar t) (Icc 0 1) :=
      Set.EqOn.of_subset_closure hsrc_Ioo hcg' (continuousOn_const.mul hcn')
        Ioo_subset_Icc_self ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)) ▸ subset_rfl)
    have hdg : HasDerivAt g (-10 * Real.exp (-(Real.pi ^ 2))) 1 := by
      convert hg_deriv 1 using 1
      rw [mul_one, show Real.pi ^ 2 * ((1 : ℝ) - 2) = -(Real.pi ^ 2) by ring]; ring
    have hd_rhs : HasDerivWithinAt (fun t ↦ c * heatNormalL2 0 vStar t)
        (c * (10 * Real.exp (-(Real.pi ^ 2)))) (Icc 0 1) 1 := by
      rw [show (fun t ↦ c * heatNormalL2 0 vStar t) = fun t ↦ c * (-g t) from
        funext fun t ↦ by simp [heatNormalL2_def, vStar]]
      exact (hdg.neg.const_mul c).congr_deriv (by ring) |>.hasDerivWithinAt
    have hc_eq : 0 = c * (10 * Real.exp (-(Real.pi ^ 2))) :=
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one)).eq_deriv _
        ((show heatGradL2 0 uStar = fun t ↦ -reflectedHeatPerturbation 0 1 (1 - t) 1 from
          funext fun t ↦ by rw [heatGradL2_def]; dsimp only [uStar]; rw [sub_zero]) ▸
          hasDerivAt_unit_uStar_at_one.hasDerivWithinAt)
        (hd_rhs.congr hsrc_Icc (hsrc_Icc (right_mem_Icc.2 zero_le_one)))
    have hc0 : c = 0 :=
      (mul_eq_zero.1 hc_eq.symm).resolve_right (mul_pos (by norm_num) (Real.exp_pos _)).ne'
    have hhalf := hsrc_Icc (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
    dsimp only [uStar] at hhalf; rw [hc0, zero_mul, heatGradL2_def] at hhalf
    linarith [reflectedHeatPerturbation_pos 0 1 (by norm_num : (0 : ℝ) < 1 - 1 / 2) (1 - 0)]
  have hu0_eq : uSol 0 = u := by ext t x; simp [uSol]
  refine ⟨hu_sol, huStar_sol, hvStar_sol, hsol_g, hsol_n, hproj_ne, hdJ_pos.ne', hdE_pos.ne',
    ?_, ?_⟩
  · simpa [fluxMap] using tendsto_kappa1_one zero_lt_one zero_lt_one fluxMap uSol huSol_spec
      hu'1_spec (by rwa [hu0_eq]) (by simpa [fluxMap] using hdJ_pos.ne')
  · simpa [fluxMap] using tendsto_kappa2_one zero_lt_one zero_lt_one fluxMap uSol huSol_spec
      hu'1_spec (by rwa [hu0_eq]) (by simpa [fluxMap] using hdE_pos.ne')

end AnalyticControlWitness
end Papers.arxiv_2312_01929
