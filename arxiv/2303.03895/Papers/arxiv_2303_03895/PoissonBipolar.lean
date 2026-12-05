module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2303_03895.ConditionalAoI
public import Papers.arxiv_2303_03895.RayleighSIR
public import Papers.arxiv_2303_03895.StochasticTools
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Age of Information in Poisson Bipolar Networks Under Frame Slotted ALOHA

Formalizes the stochastic-geometry analysis of the Age of Information (AoI) in homogeneous
Poisson bipolar networks under the Frame Slotted ALOHA (FSA) status updating protocol, including
the exact average AoI, the repaired exact variance of AoI (with an explicit counterexample to the
printed constant term), the slotted ALOHA (`F = 1`) specialization, and the analytical insights on
frame-size optimization, spatial throughput, and SA-to-FSA conversion.

## Main declarations

- `bipolarConst`, `bipolarAvgAoIFormula`, `bipolarSAAvgAoIFormula`, `bipolarQ1`,
  `bipolarOptFDeriv`, `bipolarVarSeriesExp`, `bipolarVarAoIFormula`,
  `bipolarVarAoIFormulaPrinted`, `bipolarSAVarAoIFormula`, `bipolarQ2`, `bipolarQ2Printed`:
  closed-form expressions for the Poisson bipolar network AoI statistics and comparison terms.
- `bipolar_mean_mu`, `bipolar_mean_inv_mu`, `bipolar_mean_inv_mu_sq`,
  `bipolarVarSeriesExp_eq_closed`: exact Poisson point process moments of the conditional
  transmission success probability `bipolarMuOfMeasure`.
- `bipolar_avg_aoi`: exact closed-form average AoI over a homogeneous Poisson bipolar network.
- `bipolar_var_aoi`, `bipolar_var_aoi_source_erratum_counterexample`: exact closed-form variance
  of AoI with the corrected constant term `(F² - 1) / 4`, together with an explicit counterexample
  on `(planeLebesgue 1).poissonLaw` showing strict disagreement with the printed constant term
  `(F² + 2F - 3) / 4`.
- `bipolar_sa_var_aoi`: specialization of the AoI variance to slotted ALOHA (`F = 1`).
- `bipolar_sa_avg_aoi`, `tendsto_bipolarSAAvgAoI_nhdsGT_zero`,
  `tendsto_bipolarSAAvgAoI_nhdsLT_one`, `bipolarAvgAoI_bounded_at_one`,
  `bipolar_avg_aoi_eq_sa_add_Q1`, `bipolarQ1_neg_case_a`, `bipolarQ1_neg_case_b`,
  `bipolar_avg_aoi_ge_amgm`, `hasDerivAt_bipolarAvgAoI_eq_y`, `bipolar_spatial_throughput`,
  `bipolar_spatial_throughput_max_at_inv_C`, `bipolar_throughput_max_not_aoi_min`,
  `bipolar_var_aoi_eq_sa_add_Q2`, `bipolar_var_Q2_source_erratum_counterexample`:
  analytical insights on SA limits, frame-size optimization, spatial throughput, and the
  variance comparison discrepancy.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### Bipolar Constant and Closed-Form Expressions -/

/-- Spatial interference constant `C = λ π r² θ^(2/α) Γ(1 - 2/α) Γ(1 + 2/α)` for a homogeneous
Poisson bipolar network. -/
def bipolarConst (lam r α θ : ℝ) : ℝ :=
  lam * Real.pi * r ^ 2 * θ ^ (2 / α) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + 2 / α)

/-- Definitional equation for `bipolarConst`. -/
theorem bipolarConst_def (lam r α θ : ℝ) :
    bipolarConst lam r α θ =
      lam * Real.pi * r ^ 2 * θ ^ (2 / α) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + 2 / α) := by
  rfl

/-- Strict positivity of `bipolarConst` for positive density, link distance, SIR threshold, and
path-loss exponent `α > 2`. -/
theorem bipolarConst_pos {lam r α θ : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ)
    (hα : 2 < α) : 0 < bipolarConst lam r α θ := by
  rw [bipolarConst_def]
  have hδ0 : 0 < 2 / α := div_pos two_pos (by linarith)
  have hδ1 : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have hG1 : 0 < Real.Gamma (1 - 2 / α) := Real.Gamma_pos_of_pos (sub_pos.mpr hδ1)
  have hG2 : 0 < Real.Gamma (1 + 2 / α) := Real.Gamma_pos_of_pos (by linarith)
  have hθδ : 0 < θ ^ (2 / α) := Real.rpow_pos_of_pos hθ (2 / α)
  positivity

/-- Closed-form average AoI formula in a Poisson bipolar network under FSA. -/
def bipolarAvgAoIFormula (C δ η F : ℝ) : ℝ :=
  (F / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
    ((F ^ 2 - 1) * η / (12 * F)) * Real.exp (-C * (η / F)) + (1 - F) / 2

/-- Definitional equation for `bipolarAvgAoIFormula`. -/
theorem bipolarAvgAoIFormula_def (C δ η F : ℝ) :
    bipolarAvgAoIFormula C δ η F =
      (F / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
        ((F ^ 2 - 1) * η / (12 * F)) * Real.exp (-C * (η / F)) + (1 - F) / 2 := by
  rfl

/-- Closed-form average AoI formula in a Poisson bipolar network under Slotted ALOHA (`F = 1`). -/
def bipolarSAAvgAoIFormula (C δ η : ℝ) : ℝ :=
  (1 / η) * Real.exp (C * η * (1 - η) ^ (δ - 1))

/-- Definitional equation for `bipolarSAAvgAoIFormula`. -/
theorem bipolarSAAvgAoIFormula_def (C δ η : ℝ) :
    bipolarSAAvgAoIFormula C δ η = (1 / η) * Real.exp (C * η * (1 - η) ^ (δ - 1)) := by
  rfl

/-- Difference term `Q₁` between FSA average AoI and SA average AoI at effective update rate
`β = η / F`. -/
def bipolarQ1 (C η F : ℝ) : ℝ :=
  ((F ^ 2 - 1) / 12) * (η / F) * Real.exp (-C * (η / F)) + (1 - F) / 2

/-- Definitional equation for `bipolarQ1`. -/
theorem bipolarQ1_def (C η F : ℝ) :
    bipolarQ1 C η F = ((F ^ 2 - 1) / 12) * (η / F) * Real.exp (-C * (η / F)) + (1 - F) / 2 := by
  rfl

/-- Derivative `y(F) = d(bipolarAvgAoIFormula C δ η F)/dF` with respect to relaxed frame size `F`.
-/
def bipolarOptFDeriv (C δ η F : ℝ) : ℝ :=
  (1 / η + C * (1 - η / F) ^ (δ - 2) / F ^ 2 * (η * δ - F)) *
      Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
    (((F ^ 2 + 1) * F + (F ^ 2 - 1) * C * η) / (12 * F ^ 3)) * η *
      Real.exp (-C * (η / F)) - 1 / 2

/-- Definitional equation for `bipolarOptFDeriv`. -/
theorem bipolarOptFDeriv_def (C δ η F : ℝ) :
    bipolarOptFDeriv C δ η F =
      (1 / η + C * (1 - η / F) ^ (δ - 2) / F ^ 2 * (η * δ - F)) *
          Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
        (((F ^ 2 + 1) * F + (F ^ 2 - 1) * C * η) / (12 * F ^ 3)) * η *
          Real.exp (-C * (η / F)) - 1 / 2 := by
  rfl

/-- Exponential of the negative scaled binomial variance series giving `𝔼[(μ₀^Φ)⁻²]`. -/
def bipolarVarSeriesExp (C δ β : ℝ) : ℝ :=
  Real.exp (-C * ∑' j : ℕ, ((j + 2 : ℝ) * realChoose (δ - 1) j * (-β) ^ (j + 1)))

/-- Definitional equation for `bipolarVarSeriesExp`. -/
theorem bipolarVarSeriesExp_def (C δ β : ℝ) :
    bipolarVarSeriesExp C δ β =
      Real.exp (-C * ∑' j : ℕ, ((j + 2 : ℝ) * realChoose (δ - 1) j * (-β) ^ (j + 1))) := by
  rfl

/-- Closed-form evaluation of `bipolarVarSeriesExp` for `0 < δ < 1` and `0 ≤ β < 1`. -/
theorem bipolarVarSeriesExp_eq_closed (C : ℝ) {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    bipolarVarSeriesExp C δ β =
      Real.exp (C * (2 * β * (1 - β) ^ (δ - 1) + (1 - δ) * β ^ 2 * (1 - β) ^ (δ - 2))) := by
  rw [bipolarVarSeriesExp_def, (hasSum_bipolar_var_series hδ0 hδ1 hβ0 hβ1).tsum_eq]
  congr 1; ring

/-- Exact closed-form variance of AoI in a Poisson bipolar network under FSA, with the corrected
constant term `(F² - 1) / 4`. -/
def bipolarVarAoIFormula (C δ η F : ℝ) : ℝ :=
  (2 * F ^ 2 / η ^ 2) * bipolarVarSeriesExp C δ (η / F) -
    (F ^ 2 / η ^ 2) * Real.exp (2 * C * (η / F) * (1 - η / F) ^ (δ - 1)) -
    ((F ^ 2 - 1) ^ 2 * η ^ 2 / (144 * F ^ 2)) * Real.exp (-2 * C * (η / F)) -
    ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) -
    (F ^ 2 / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
    ((F ^ 2 - 1) * η / 12) * Real.exp (-C * (η / F)) + (F ^ 2 - 1) / 4

/-- Definitional equation for `bipolarVarAoIFormula`. -/
theorem bipolarVarAoIFormula_def (C δ η F : ℝ) :
    bipolarVarAoIFormula C δ η F =
      (2 * F ^ 2 / η ^ 2) * bipolarVarSeriesExp C δ (η / F) -
        (F ^ 2 / η ^ 2) * Real.exp (2 * C * (η / F) * (1 - η / F) ^ (δ - 1)) -
        ((F ^ 2 - 1) ^ 2 * η ^ 2 / (144 * F ^ 2)) * Real.exp (-2 * C * (η / F)) -
        ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) -
        (F ^ 2 / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
        ((F ^ 2 - 1) * η / 12) * Real.exp (-C * (η / F)) + (F ^ 2 - 1) / 4 := by
  rfl

/-- Printed variance formula from the source with constant term `(F² + 2F - 3) / 4`, retained for
the explicit discrepancy counterexample. -/
def bipolarVarAoIFormulaPrinted (C δ η F : ℝ) : ℝ :=
  (2 * F ^ 2 / η ^ 2) * bipolarVarSeriesExp C δ (η / F) -
    (F ^ 2 / η ^ 2) * Real.exp (2 * C * (η / F) * (1 - η / F) ^ (δ - 1)) -
    ((F ^ 2 - 1) ^ 2 * η ^ 2 / (144 * F ^ 2)) * Real.exp (-2 * C * (η / F)) -
    ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) -
    (F ^ 2 / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
    ((F ^ 2 - 1) * η / 12) * Real.exp (-C * (η / F)) + (F ^ 2 + 2 * F - 3) / 4

/-- Definitional equation for `bipolarVarAoIFormulaPrinted`. -/
theorem bipolarVarAoIFormulaPrinted_def (C δ η F : ℝ) :
    bipolarVarAoIFormulaPrinted C δ η F =
      (2 * F ^ 2 / η ^ 2) * bipolarVarSeriesExp C δ (η / F) -
        (F ^ 2 / η ^ 2) * Real.exp (2 * C * (η / F) * (1 - η / F) ^ (δ - 1)) -
        ((F ^ 2 - 1) ^ 2 * η ^ 2 / (144 * F ^ 2)) * Real.exp (-2 * C * (η / F)) -
        ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) -
        (F ^ 2 / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
        ((F ^ 2 - 1) * η / 12) * Real.exp (-C * (η / F)) + (F ^ 2 + 2 * F - 3) / 4 := by
  rfl

/-- Exact closed-form variance of AoI in a Poisson bipolar network under Slotted ALOHA (`F = 1`). -/
def bipolarSAVarAoIFormula (C δ η : ℝ) : ℝ :=
  (2 / η ^ 2) * bipolarVarSeriesExp C δ η -
    (1 / η ^ 2) * Real.exp (2 * C * η * (1 - η) ^ (δ - 1)) -
    (1 / η) * Real.exp (C * η * (1 - η) ^ (δ - 1))

/-- Definitional equation for `bipolarSAVarAoIFormula`. -/
theorem bipolarSAVarAoIFormula_def (C δ η : ℝ) :
    bipolarSAVarAoIFormula C δ η =
      (2 / η ^ 2) * bipolarVarSeriesExp C δ η -
        (1 / η ^ 2) * Real.exp (2 * C * η * (1 - η) ^ (δ - 1)) -
        (1 / η) * Real.exp (C * η * (1 - η) ^ (δ - 1)) := by
  rfl

/-- Exact difference `Q₂` between the FSA bipolar AoI variance and the SA AoI variance evaluated
at the effective update rate `β = η / F`. -/
def bipolarQ2 (C δ η F : ℝ) : ℝ :=
  -(((F ^ 2 - 1) * η / (12 * F)) * Real.exp (-C * (η / F)) - F / 2) ^ 2 -
    ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) -
    ((F ^ 2 - F) / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
    (2 * F ^ 2 - 1) / 4

/-- Definitional equation for `bipolarQ2`. -/
theorem bipolarQ2_def (C δ η F : ℝ) :
    bipolarQ2 C δ η F =
      -(((F ^ 2 - 1) * η / (12 * F)) * Real.exp (-C * (η / F)) - F / 2) ^ 2 -
        ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) -
        ((F ^ 2 - F) / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
        (2 * F ^ 2 - 1) / 4 := by
  rfl

/-- Printed difference expression `Q₂` from the source, retained for the explicit discrepancy
counterexample. -/
def bipolarQ2Printed (C δ η F : ℝ) : ℝ :=
  -(((F ^ 2 - 1) / (12 * (η / F))) * Real.exp (-C / (η / F)) - F / 2) ^ 2 -
    ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) +
    (2 * F ^ 2 + 2 * F - 3) / 4

/-- Definitional equation for `bipolarQ2Printed`. -/
theorem bipolarQ2Printed_def (C δ η F : ℝ) :
    bipolarQ2Printed C δ η F =
      -(((F ^ 2 - 1) / (12 * (η / F))) * Real.exp (-C / (η / F)) - F / 2) ^ 2 -
        ((F ^ 2 - 1) / 6) * Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) +
        (2 * F ^ 2 + 2 * F - 3) / 4 := by
  rfl

/-! ### Change-of-Variables Helpers for Planar Radial Power Integrals -/

private lemma rpow_inv_image_Ioi {α : ℝ} (hα : 0 < α) :
    (fun u : ℝ ↦ u ^ (1 / α)) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext ρ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.rpow_pos_of_pos hu (1 / α)
  · intro hρ
    refine ⟨ρ ^ α, Real.rpow_pos_of_pos hρ α, ?_⟩
    dsimp only
    rw [← Real.rpow_mul (le_of_lt hρ), mul_one_div_cancel hα.ne', Real.rpow_one]

private lemma rpow_inv_injOn_Ioi {α : ℝ} (hα : 0 < α) :
    Set.InjOn (fun u : ℝ ↦ u ^ (1 / α)) (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  have h := congrArg (fun t : ℝ ↦ t ^ α) huv
  dsimp only at h
  rw [← Real.rpow_mul (le_of_lt hu), ← Real.rpow_mul (le_of_lt hv),
    one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one] at h
  exact h

private lemma rpow_inv_hasDerivWithinAt {α u : ℝ} (hu : 0 < u) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ (1 / α)) ((1 / α) * u ^ (1 / α - 1)) (Set.Ioi (0 : ℝ)) u :=
  (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).hasDerivWithinAt

private lemma radial_rpow_jac_pt {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (h : ℝ → ℝ) :
    |(1 / α) * u ^ (1 / α - 1)| • (u ^ (1 / α) * h ((u ^ (1 / α)) ^ α)) =
      (1 / α) * (u ^ (2 / α - 1) * h u) := by
  have habs : |(1 / α) * u ^ (1 / α - 1)| = (1 / α) * u ^ (1 / α - 1) :=
    abs_of_pos (mul_pos (div_pos one_pos hα) (Real.rpow_pos_of_pos hu _))
  have hpow : (u ^ (1 / α)) ^ α = u := by
    rw [← Real.rpow_mul hu.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hmul : u ^ (1 / α - 1) * u ^ (1 / α) = u ^ (2 / α - 1) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  rw [smul_eq_mul, habs, hpow, mul_assoc, ← mul_assoc (u ^ (1 / α - 1)), hmul]

private lemma radial_rpow_integrableOn_iff {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ} :
    IntegrableOn (fun ρ : ℝ ↦ ρ * h (ρ ^ α)) (Set.Ioi (0 : ℝ)) ↔
      IntegrableOn (fun u : ℝ ↦ (1 / α) * (u ^ (2 / α - 1) * h u)) (Set.Ioi (0 : ℝ)) := by
  conv_lhs => rw [← rpow_inv_image_Ioi hα]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu ↦ rpow_inv_hasDerivWithinAt hu) (rpow_inv_injOn_Ioi hα)]
  exact integrableOn_congr_fun (fun u hu ↦ radial_rpow_jac_pt hα hu h) measurableSet_Ioi

private lemma radial_rpow_integral {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ} :
    ∫ ρ in Set.Ioi (0 : ℝ), ρ * h (ρ ^ α) =
      (1 / α) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 / α - 1) * h u := by
  conv_lhs => rw [← rpow_inv_image_Ioi hα]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu ↦ rpow_inv_hasDerivWithinAt hu) (rpow_inv_injOn_Ioi hα), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ radial_rpow_jac_pt hα hu h

private lemma bipolarConst_eq_integral_factor {lam r α θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hα : 2 < α) :
    lam * (2 * Real.pi) * (1 / α) * ((θ * r ^ α) ^ (2 / α) *
      (Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α))) = bipolarConst lam r α θ := by
  have hδ0 : 0 < 2 / α := div_pos two_pos (by linarith)
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hpow : (θ * r ^ α) ^ (2 / α) = θ ^ (2 / α) * r ^ 2 := by
    rw [Real.mul_rpow hθ.le hrα.le, ← Real.rpow_mul hr.le, mul_div_cancel₀ 2 (by linarith),
      Real.rpow_two]
  have hG : Real.Gamma (1 + 2 / α) = (2 / α) * Real.Gamma (2 / α) := by
    rw [add_comm, Real.Gamma_add_one hδ0.ne']
  rw [bipolarConst_def, hpow, hG]
  ring

private lemma integrable_and_integral_planeLebesgue_rpow_div_add_pow
    {lam r α θ c m : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun x : Plane ↦ c / (m + ‖x‖ ^ α / (θ * r ^ α)) ^ k) (planeLebesgue lam) ∧
      ∫ x : Plane, c / (m + ‖x‖ ^ α / (θ * r ^ α)) ^ k ∂planeLebesgue lam =
        bipolarConst lam r α θ * c * ((-1 : ℝ) ^ (k + 1) * realChoose (2 / α - 1) (k - 1)) *
          m ^ (2 / α - k) := by
  have hα0 : 0 < α := by linarith
  have hδ0 : 0 < 2 / α := div_pos two_pos hα0
  have hδ1 : 2 / α < 1 := (div_lt_one hα0).mpr hα
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have htr_pos : 0 < θ * r ^ α := mul_pos hθ hrα
  have hM : 0 < m * (θ * r ^ α) := mul_pos hm htr_pos
  have hrew (u : ℝ) :
      c / (m + u / (θ * r ^ α)) ^ k = (c * (θ * r ^ α) ^ k) / (u + m * (θ * r ^ α)) ^ k := by
    have htr : θ * r ^ α ≠ 0 := htr_pos.ne'
    have hadd : m + u / (θ * r ^ α) = (u + m * (θ * r ^ α)) / (θ * r ^ α) := by
      field_simp [htr]; ring
    rw [hadd, div_pow, div_div_eq_mul_div]
  have hg_meas : Measurable (fun ρ : ℝ ↦ c / (m + ρ ^ α / (θ * r ^ α)) ^ k) := by fun_prop
  have hint_u : IntegrableOn
      (fun u : ℝ ↦ (1 / α) * (u ^ (2 / α - 1) * (c / (m + u / (θ * r ^ α)) ^ k)))
      (Set.Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_rpow_div_add_pow hδ0 hδ1 hM hk).const_mul ((1 / α) * (c * (θ * r ^ α) ^ k)))
      (fun u _ ↦ ?_) measurableSet_Ioi
    rw [hrew u]; ring
  have hint_ρ : IntegrableOn
      (fun ρ : ℝ ↦ ρ * (c / (m + ρ ^ α / (θ * r ^ α)) ^ k)) (Set.Ioi 0) :=
    (radial_rpow_integrableOn_iff hα0 (h := fun u ↦ c / (m + u / (θ * r ^ α)) ^ k)).mpr hint_u
  have hint_vol : Integrable (fun x : Plane ↦ c / (m + ‖x‖ ^ α / (θ * r ^ α)) ^ k) volume :=
    (integrable_radial_plane_iff hg_meas).mpr hint_ρ
  have hint_lam :
      Integrable (fun x : Plane ↦ c / (m + ‖x‖ ^ α / (θ * r ^ α)) ^ k) (planeLebesgue lam) := by
    rw [planeLebesgue_def]
    exact hint_vol.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_lam, ?_⟩
  rw [planeLebesgue_def, integral_smul_measure, ENNReal.toReal_ofReal hlam.le, smul_eq_mul,
    integral_radial_plane hg_meas hint_ρ,
    radial_rpow_integral hα0 (h := fun u ↦ c / (m + u / (θ * r ^ α)) ^ k)]
  have hint_eq :
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 / α - 1) * (c / (m + u / (θ * r ^ α)) ^ k) =
        (c * (θ * r ^ α) ^ k) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (2 / α - 1) / (u + m * (θ * r ^ α)) ^ k := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hrew u]; ring
  rw [hint_eq, integral_rpow_div_add_pow hδ0 hδ1 hM hk, Real.mul_rpow hm.le htr_pos.le]
  have htr_pow : (θ * r ^ α) ^ k * (θ * r ^ α) ^ (2 / α - k) = (θ * r ^ α) ^ (2 / α) := by
    rw [← Real.rpow_natCast (θ * r ^ α) k, ← Real.rpow_add htr_pos]
    congr 1; ring
  have hrefl : Real.pi / Real.sin (Real.pi * (2 / α)) =
      Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α) := (Real.Gamma_mul_Gamma_one_sub (2 / α)).symm
  calc lam * (2 * Real.pi * ((1 / α) * ((c * (θ * r ^ α) ^ k) *
        (m ^ (2 / α - k) * (θ * r ^ α) ^ (2 / α - k) *
          ((-1 : ℝ) ^ (k + 1) * Real.pi / Real.sin (Real.pi * (2 / α))) *
          realChoose (2 / α - 1) (k - 1)))))
      = (lam * (2 * Real.pi) * (1 / α) * (((θ * r ^ α) ^ k * (θ * r ^ α) ^ (2 / α - k)) *
          (Real.pi / Real.sin (Real.pi * (2 / α))))) * c *
          ((-1 : ℝ) ^ (k + 1) * realChoose (2 / α - 1) (k - 1)) * m ^ (2 / α - k) := by ring
    _ = (lam * (2 * Real.pi) * (1 / α) * ((θ * r ^ α) ^ (2 / α) *
          (Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α)))) * c *
          ((-1 : ℝ) ^ (k + 1) * realChoose (2 / α - 1) (k - 1)) * m ^ (2 / α - k) := by
        rw [htr_pow, hrefl]
    _ = bipolarConst lam r α θ * c * ((-1 : ℝ) ^ (k + 1) * realChoose (2 / α - 1) (k - 1)) *
          m ^ (2 / α - k) := by
        rw [bipolarConst_eq_integral_factor hr hθ hα]

private lemma integrable_and_integral_planeLebesgue_rpow_div_add
    {lam r α θ c m : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) :
    Integrable (fun x : Plane ↦ c / (m + ‖x‖ ^ α / (θ * r ^ α))) (planeLebesgue lam) ∧
      ∫ x : Plane, c / (m + ‖x‖ ^ α / (θ * r ^ α)) ∂planeLebesgue lam =
        bipolarConst lam r α θ * c * m ^ (2 / α - 1) := by
  have h := integrable_and_integral_planeLebesgue_rpow_div_add_pow
    (c := c) (m := m) hlam hr hθ hα hm (k := 1) le_rfl
  simpa [realChoose_zero] using h

private lemma integrable_and_integral_planeLebesgue_rpow_div_add_sq
    {lam r α θ c m : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) :
    Integrable (fun x : Plane ↦ c / (m + ‖x‖ ^ α / (θ * r ^ α)) ^ 2) (planeLebesgue lam) ∧
      ∫ x : Plane, c / (m + ‖x‖ ^ α / (θ * r ^ α)) ^ 2 ∂planeLebesgue lam =
        bipolarConst lam r α θ * c * (1 - 2 / α) * m ^ (2 / α - 2) := by
  have ⟨hint, hval⟩ := integrable_and_integral_planeLebesgue_rpow_div_add_pow
    (c := c) (m := m) hlam hr hθ hα hm (k := 2) (by decide)
  refine ⟨hint, hval.trans ?_⟩
  have hrc1 : realChoose (2 / α - 1) (2 - 1) = 2 / α - 1 := by simp [realChoose_def]
  rw [hrc1, Nat.cast_ofNat]; ring

/-! ### PPP Moments of `bipolarMuOfMeasure` -/

private lemma bipolarFactor_pos_all {F : ℕ} (hF : 1 ≤ F) {η r α θ : ℝ}
    (hηF : η < F) (hr : 0 < r) (hθ : 0 < θ) (x : Plane) :
    0 < bipolarFactor F η r α θ x := by
  rw [bipolarFactor_def]
  have hFpos : (0 : ℝ) < F := by positivity
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hq : 0 ≤ ‖x‖ ^ α / (θ * r ^ α) := by positivity
  have hβ1 : η / F < 1 := (div_lt_one hFpos).mpr hηF
  have hlt : (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma measurable_bipolarFactor (F : ℕ) (η r α θ : ℝ) :
    Measurable (bipolarFactor F η r α θ) := by
  have h : bipolarFactor F η r α θ = fun x ↦ 1 - (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) := by
    ext x; exact bipolarFactor_def F η r α θ x
  rw [h]; fun_prop

/-- First moment `𝔼[μ₀^Φ] = exp(-C η / F)` of the conditional transmission success probability
in a homogeneous Poisson bipolar network. -/
theorem bipolar_mean_mu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Plane}
    {lam r α θ η : ℝ} {F : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun ω ↦ bipolarMuOfMeasure F η r α θ (N ω)) P ∧
      ∫ ω, bipolarMuOfMeasure F η r α θ (N ω) ∂P =
        Real.exp (-bipolarConst lam r α θ * (η / F)) := by
  have h1sub : (fun x : Plane ↦ 1 - bipolarFactor F η r α θ x) =
      fun x : Plane ↦ (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) := by
    ext x; rw [bipolarFactor_def]; ring
  have ⟨hint, hval⟩ := integrable_and_integral_planeLebesgue_rpow_div_add
    (c := η / F) (m := 1) hlam hr hθ hα zero_lt_one
  rw [← h1sub] at hint hval
  have hpgfl := poisson_pgfl_le_one hN (measurable_bipolarFactor F η r α θ)
    (bipolarFactor_pos_all hF hηF hr hθ)
    (bipolarFactor_le_one hF α hη0.le hr hθ) hint
  have hfn : (fun ω ↦ bipolarMuOfMeasure F η r α θ (N ω)) =
      fun ω ↦ Real.exp (∫ x, Real.log (bipolarFactor F η r α θ x) ∂N ω) := by
    ext ω; exact bipolarMuOfMeasure_def F η r α θ (N ω)
  rw [hfn]
  refine ⟨hpgfl.2.1, ?_⟩
  rw [hpgfl.2.2, hval, Real.one_rpow, mul_one]
  congr 1; ring

/-- First inverse moment `𝔼[(μ₀^Φ)⁻¹] = exp(C (η/F) (1 - η/F)^(δ-1))` of the conditional
transmission success probability in a homogeneous Poisson bipolar network. -/
theorem bipolar_mean_inv_mu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Plane}
    {lam r α θ η : ℝ} {F : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun ω ↦ (bipolarMuOfMeasure F η r α θ (N ω))⁻¹) P ∧
      ∫ ω, (bipolarMuOfMeasure F η r α θ (N ω))⁻¹ ∂P =
        Real.exp (bipolarConst lam r α θ * (η / F) * (1 - η / F) ^ (2 / α - 1)) := by
  have hFpos : (0 : ℝ) < F := by positivity
  have hβ1 : η / F < 1 := (div_lt_one hFpos).mpr hηF
  have h1β : 0 < 1 - η / F := sub_pos.mpr hβ1
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  let v : Plane → ℝ := fun x ↦ (bipolarFactor F η r α θ x)⁻¹
  have hv_meas : Measurable v := (measurable_bipolarFactor F η r α θ).inv
  have hv_ge : ∀ x, 1 ≤ v x := fun x ↦
    (one_le_inv₀ (bipolarFactor_pos_all hF hηF hr hθ x)).mpr
      (bipolarFactor_le_one hF α hη0.le hr hθ x)
  have hv_sub : (fun x : Plane ↦ v x - 1) =
      fun x : Plane ↦ (η / F) / ((1 - η / F) + ‖x‖ ^ α / (θ * r ^ α)) := by
    ext x
    dsimp only [v]
    rw [bipolarFactor_def]
    have hq : 0 ≤ ‖x‖ ^ α / (θ * r ^ α) := by positivity
    have hden1 : 1 + ‖x‖ ^ α / (θ * r ^ α) ≠ 0 := by linarith
    have hden2 : (1 - η / F) + ‖x‖ ^ α / (θ * r ^ α) ≠ 0 := by linarith
    have hfac : 1 - (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) =
        ((1 - η / F) + ‖x‖ ^ α / (θ * r ^ α)) / (1 + ‖x‖ ^ α / (θ * r ^ α)) := by
      field_simp [hden1]; ring
    rw [hfac, inv_div]
    field_simp [hden2]; ring
  have ⟨hint, hval⟩ := integrable_and_integral_planeLebesgue_rpow_div_add
    (c := η / F) (m := 1 - η / F) hlam hr hθ hα h1β
  rw [← hv_sub] at hint hval
  have hpgfl := poisson_pgfl_ge_one hN hv_meas hv_ge hint
  have hfn : (fun ω ↦ (bipolarMuOfMeasure F η r α θ (N ω))⁻¹) =
      fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω) := by
    ext ω
    rw [bipolarMuOfMeasure_def, ← Real.exp_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [v]
    rw [Real.log_inv]
  rw [hfn]
  exact ⟨hpgfl.2.1, hpgfl.2.2.trans (congrArg Real.exp hval)⟩

/-- Second inverse moment `𝔼[(μ₀^Φ)⁻²] = bipolarVarSeriesExp C δ (η / F)` of the conditional
transmission success probability in a homogeneous Poisson bipolar network. -/
theorem bipolar_mean_inv_mu_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane} {lam r α θ η : ℝ} {F : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun ω ↦ ((bipolarMuOfMeasure F η r α θ (N ω))⁻¹) ^ 2) P ∧
      ∫ ω, ((bipolarMuOfMeasure F η r α θ (N ω))⁻¹) ^ 2 ∂P =
        bipolarVarSeriesExp (bipolarConst lam r α θ) (2 / α) (η / F) := by
  have hFpos : (0 : ℝ) < F := by positivity
  have hβ0 : 0 ≤ η / F := div_nonneg hη0.le hFpos.le
  have hβ1 : η / F < 1 := (div_lt_one hFpos).mpr hηF
  have h1β : 0 < 1 - η / F := sub_pos.mpr hβ1
  have hδ0 : 0 < 2 / α := div_pos two_pos (by linarith)
  have hδ1 : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  let v : Plane → ℝ := fun x ↦ ((bipolarFactor F η r α θ x)⁻¹) ^ 2
  have hv_meas : Measurable v := ((measurable_bipolarFactor F η r α θ).inv).pow_const 2
  have hv_ge : ∀ x, 1 ≤ v x := fun x ↦ by
    have h1 : 1 ≤ (bipolarFactor F η r α θ x)⁻¹ :=
      (one_le_inv₀ (bipolarFactor_pos_all hF hηF hr hθ x)).mpr
        (bipolarFactor_le_one hF α hη0.le hr hθ x)
    dsimp only [v]
    nlinarith
  have hv_sub : (fun x : Plane ↦ v x - 1) =
      fun x : Plane ↦
        (2 * (η / F)) / ((1 - η / F) + ‖x‖ ^ α / (θ * r ^ α)) +
          ((η / F) ^ 2) / ((1 - η / F) + ‖x‖ ^ α / (θ * r ^ α)) ^ 2 := by
    ext x
    dsimp only [v]
    rw [bipolarFactor_def]
    have hq : 0 ≤ ‖x‖ ^ α / (θ * r ^ α) := by positivity
    have hden1 : 1 + ‖x‖ ^ α / (θ * r ^ α) ≠ 0 := by linarith
    have hden2 : (1 - η / F) + ‖x‖ ^ α / (θ * r ^ α) ≠ 0 := by linarith
    have hfac : 1 - (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) =
        ((1 - η / F) + ‖x‖ ^ α / (θ * r ^ α)) / (1 + ‖x‖ ^ α / (θ * r ^ α)) := by
      field_simp [hden1]; ring
    rw [hfac, inv_div]
    field_simp [hden2]; ring
  have ⟨hint1, hval1⟩ := integrable_and_integral_planeLebesgue_rpow_div_add
    (c := 2 * (η / F)) (m := 1 - η / F) hlam hr hθ hα h1β
  have ⟨hint2, hval2⟩ := integrable_and_integral_planeLebesgue_rpow_div_add_sq
    (c := (η / F) ^ 2) (m := 1 - η / F) hlam hr hθ hα h1β
  have hint : Integrable (fun x : Plane ↦ v x - 1) (planeLebesgue lam) := by
    rw [hv_sub]; exact hint1.add hint2
  have hpgfl := poisson_pgfl_ge_one hN hv_meas hv_ge hint
  have hfn : (fun ω ↦ ((bipolarMuOfMeasure F η r α θ (N ω))⁻¹) ^ 2) =
      fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω) := by
    ext ω
    rw [bipolarMuOfMeasure_def, ← Real.exp_neg, sq, ← Real.exp_add,
      show -(∫ x, Real.log (bipolarFactor F η r α θ x) ∂N ω) +
          -(∫ x, Real.log (bipolarFactor F η r α θ x) ∂N ω) =
        (-2 : ℝ) * (∫ x, Real.log (bipolarFactor F η r α θ x) ∂N ω) by ring,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [v]
    rw [Real.log_pow, Real.log_inv]
    push_cast; ring
  rw [hfn]
  refine ⟨hpgfl.2.1, ?_⟩
  rw [hpgfl.2.2, hv_sub, integral_add hint1 hint2, hval1, hval2,
    bipolarVarSeriesExp_eq_closed (bipolarConst lam r α θ) hδ0 hδ1 hβ0 hβ1]
  congr 1; ring

/-! ### Main Theorems of Section IV -/

/-- Exact closed-form average AoI over a homogeneous Poisson bipolar network under FSA. -/
theorem bipolar_avg_aoi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Plane}
    {lam r α θ η : ℝ} {F : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ ω, conditionalAvgAoI F η (bipolarMuOfMeasure F η r α θ (N ω)) ∂P =
      bipolarAvgAoIFormula (bipolarConst lam r α θ) (2 / α) η F := by
  let := hN.isProbabilityMeasure
  have ⟨hmu_int, hmu_eq⟩ := bipolar_mean_mu hN hlam hr hθ hα hF hη0 hηF
  have ⟨hinv_int, hinv_eq⟩ := bipolar_mean_inv_mu hN hlam hr hθ hα hF hη0 hηF
  have hFpos : (0 : ℝ) < F := by positivity
  have hdecomp :
      (fun ω ↦ conditionalAvgAoI F η (bipolarMuOfMeasure F η r α θ (N ω))) =
        fun ω ↦
          (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) * bipolarMuOfMeasure F η r α θ (N ω) +
            ((F : ℝ) / η) * (bipolarMuOfMeasure F η r α θ (N ω))⁻¹ +
            (1 - (F : ℝ)) / 2 := by
    ext ω
    rw [conditionalAvgAoI_def]
    field_simp [hFpos.ne', hη0.ne']
  rw [hdecomp]
  have hint1 : Integrable (fun ω ↦ (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) *
      bipolarMuOfMeasure F η r α θ (N ω)) P := hmu_int.const_mul _
  have hint2 : Integrable (fun ω ↦ ((F : ℝ) / η) *
      (bipolarMuOfMeasure F η r α θ (N ω))⁻¹) P := hinv_int.const_mul _
  have hint12 : Integrable (fun ω ↦
      (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) * bipolarMuOfMeasure F η r α θ (N ω) +
        ((F : ℝ) / η) * (bipolarMuOfMeasure F η r α θ (N ω))⁻¹) P := hint1.add hint2
  rw [integral_add hint12 (integrable_const ((1 - (F : ℝ)) / 2)), integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hmu_eq, hinv_eq, bipolarAvgAoIFormula_def]
  ring

/-- Exact closed-form variance of AoI over a homogeneous Poisson bipolar network under FSA, with
the corrected constant term `(F² - 1) / 4`. -/
theorem bipolar_var_aoi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Plane}
    {lam r α θ η : ℝ} {F : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    (∫ ω, conditionalQuadAoI F η (bipolarMuOfMeasure F η r α θ (N ω)) ∂P) -
        (∫ ω, conditionalAvgAoI F η (bipolarMuOfMeasure F η r α θ (N ω)) ∂P) ^ 2 =
      bipolarVarAoIFormula (bipolarConst lam r α θ) (2 / α) η F := by
  let := hN.isProbabilityMeasure
  have ⟨hmu_int, hmu_eq⟩ := bipolar_mean_mu hN hlam hr hθ hα hF hη0 hηF
  have ⟨hinv_int, hinv_eq⟩ := bipolar_mean_inv_mu hN hlam hr hθ hα hF hη0 hηF
  have ⟨hinv2_int, hinv2_eq⟩ := bipolar_mean_inv_mu_sq hN hlam hr hθ hα hF hη0 hηF
  have havg_eq := bipolar_avg_aoi hN hlam hr hθ hα hF hη0 hηF
  have hFpos : (0 : ℝ) < F := by positivity
  have hdecomp :
      (fun ω ↦ conditionalQuadAoI F η (bipolarMuOfMeasure F η r α θ (N ω))) =
        fun ω ↦
          ((2 * (F : ℝ) ^ 2 / η ^ 2) * ((bipolarMuOfMeasure F η r α θ (N ω))⁻¹) ^ 2 +
            (-((F : ℝ) * (2 * (F : ℝ) - 1) / η)) * (bipolarMuOfMeasure F η r α θ (N ω))⁻¹) +
            ((((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) * bipolarMuOfMeasure F η r α θ (N ω) +
              (F : ℝ) * ((F : ℝ) - 1) / 2) := by
    ext ω
    have hμ : bipolarMuOfMeasure F η r α θ (N ω) ≠ 0 := by
      rw [bipolarMuOfMeasure_def]
      exact (Real.exp_pos _).ne'
    rw [conditionalQuadAoI_def]
    field_simp [hFpos.ne', hη0.ne', hμ]
    ring
  rw [hdecomp, havg_eq]
  have hint1 : Integrable (fun ω ↦ (2 * (F : ℝ) ^ 2 / η ^ 2) *
      ((bipolarMuOfMeasure F η r α θ (N ω))⁻¹) ^ 2) P := hinv2_int.const_mul _
  have hint2 : Integrable (fun ω ↦ (-((F : ℝ) * (2 * (F : ℝ) - 1) / η)) *
      (bipolarMuOfMeasure F η r α θ (N ω))⁻¹) P := hinv_int.const_mul _
  have hint3 : Integrable (fun ω ↦ (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) *
      bipolarMuOfMeasure F η r α θ (N ω)) P := hmu_int.const_mul _
  have hint12 : Integrable (fun ω ↦
      (2 * (F : ℝ) ^ 2 / η ^ 2) * ((bipolarMuOfMeasure F η r α θ (N ω))⁻¹) ^ 2 +
        (-((F : ℝ) * (2 * (F : ℝ) - 1) / η)) * (bipolarMuOfMeasure F η r α θ (N ω))⁻¹) P :=
    hint1.add hint2
  have hint34 : Integrable (fun ω ↦
      (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) * bipolarMuOfMeasure F η r α θ (N ω) +
        (F : ℝ) * ((F : ℝ) - 1) / 2) P :=
    hint3.add (integrable_const ((F : ℝ) * ((F : ℝ) - 1) / 2))
  rw [integral_add hint12 hint34, integral_add hint1 hint2,
    integral_add hint3 (integrable_const ((F : ℝ) * ((F : ℝ) - 1) / 2)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    hinv2_eq, hinv_eq, hmu_eq, bipolarAvgAoIFormula_def, bipolarVarAoIFormula_def]
  set C := bipolarConst lam r α θ
  set δ := (2 : ℝ) / α
  set A := Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1))
  set B := Real.exp (-C * (η / F))
  have hA2 : A ^ 2 = Real.exp (2 * C * (η / F) * (1 - η / F) ^ (δ - 1)) := by
    dsimp only [A]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hB2 : B ^ 2 = Real.exp (-2 * C * (η / F)) := by
    dsimp only [B]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hAB : A * B = Real.exp (C * (η / F) * ((1 - η / F) ^ (δ - 1) - 1)) := by
    dsimp only [A, B]; rw [← Real.exp_add]; congr 1; ring
  rw [← hA2, ← hB2, ← hAB]
  field_simp [hFpos.ne', hη0.ne']
  ring

/-- Canonical homogeneous planar Poisson random measure on `(planeLebesgue lam).poissonLaw`. -/
private lemma isPoissonRandomMeasure_planeLebesgue (lam : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (planeLebesgue lam).poissonLaw id (planeLebesgue lam) :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw (planeLebesgue lam) hf

/-- Explicit counterexample on the canonical homogeneous PPP `(planeLebesgue 1).poissonLaw`
(`λ = 1, r = 1, θ = 1, α = 4, F = 2, η = 1/2`) showing that the exact variance of AoI disagrees
strictly with the printed variance formula (`true_var - printed_var = -1/2 ≠ 0`). -/
theorem bipolar_var_aoi_source_erratum_counterexample :
    TauCeti.Probability.IsPoissonRandomMeasure
        (planeLebesgue 1).poissonLaw id (planeLebesgue 1) ∧
      ((∫ ω, conditionalQuadAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
            ∂(planeLebesgue 1).poissonLaw) -
          (∫ ω, conditionalAvgAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
            ∂(planeLebesgue 1).poissonLaw) ^ 2) -
        bipolarVarAoIFormulaPrinted (bipolarConst 1 1 4 1) (2 / 4) (1 / 2) 2 = -(1 / 2) ∧
      (∫ ω, conditionalQuadAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
            ∂(planeLebesgue 1).poissonLaw) -
          (∫ ω, conditionalAvgAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
            ∂(planeLebesgue 1).poissonLaw) ^ 2 ≠
        bipolarVarAoIFormulaPrinted (bipolarConst 1 1 4 1) (2 / 4) (1 / 2) 2 := by
  have hN := isPoissonRandomMeasure_planeLebesgue 1
  have hvar := bipolar_var_aoi (N := id) hN zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (2 : ℝ) < 4) (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < (2 : ℕ))
  have hdiff :
      bipolarVarAoIFormula (bipolarConst 1 1 4 1) (2 / 4) (1 / 2) 2 -
        bipolarVarAoIFormulaPrinted (bipolarConst 1 1 4 1) (2 / 4) (1 / 2) 2 = -(1 / 2) := by
    rw [bipolarVarAoIFormula_def, bipolarVarAoIFormulaPrinted_def]; ring
  have h1 :
      ((∫ ω, conditionalQuadAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
            ∂(planeLebesgue 1).poissonLaw) -
          (∫ ω, conditionalAvgAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
            ∂(planeLebesgue 1).poissonLaw) ^ 2) -
        bipolarVarAoIFormulaPrinted (bipolarConst 1 1 4 1) (2 / 4) (1 / 2) 2 = -(1 / 2) := by
    simpa only [id_eq, Nat.cast_ofNat] using hvar.symm ▸ hdiff
  exact ⟨hN, h1, fun heq ↦ by linarith⟩

/-- Specialization of the bipolar AoI variance to Slotted ALOHA (`F = 1`). -/
theorem bipolar_sa_var_aoi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane} {lam r α θ η : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hη0 : 0 < η) (hη1 : η < 1) :
    (∫ ω, conditionalQuadAoI 1 η (bipolarMuOfMeasure 1 η r α θ (N ω)) ∂P) -
        (∫ ω, conditionalAvgAoI 1 η (bipolarMuOfMeasure 1 η r α θ (N ω)) ∂P) ^ 2 =
      bipolarSAVarAoIFormula (bipolarConst lam r α θ) (2 / α) η := by
  have hvar := bipolar_var_aoi hN hlam hr hθ hα (F := 1) le_rfl hη0 (by simpa using hη1)
  rw [hvar, bipolarVarAoIFormula_def, bipolarSAVarAoIFormula_def]
  simp only [Nat.cast_one, div_one]; ring

/-! ### Section IV-B Analytical Insights -/

/-- Specialization of the bipolar average AoI formula to Slotted ALOHA (`F = 1`). -/
theorem bipolar_sa_avg_aoi (C δ η : ℝ) :
    bipolarAvgAoIFormula C δ η 1 = bipolarSAAvgAoIFormula C δ η := by
  rw [bipolarAvgAoIFormula_def, bipolarSAAvgAoIFormula_def]; simp only [div_one]; ring

/-- Under Slotted ALOHA (`F = 1`), the average AoI diverges to `+∞` as the update rate `η → 0⁺`. -/
theorem tendsto_bipolarSAAvgAoI_nhdsGT_zero {C δ : ℝ} (hC : 0 < C) :
    Tendsto (fun η ↦ bipolarSAAvgAoIFormula C δ η) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun η : ℝ ↦ 1 / η) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hinv
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η hη
  rw [bipolarSAAvgAoIFormula_def]
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hexp : 1 ≤ Real.exp (C * η * (1 - η) ^ (δ - 1)) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hC.le hη.1.le) (Real.rpow_pos_of_pos h1η _).le)
  have hpos : 0 ≤ 1 / η := div_nonneg zero_le_one hη.1.le
  nlinarith

/-- Under Slotted ALOHA (`F = 1`), the average AoI diverges to `+∞` as the update rate `η → 1⁻`
whenever `0 < δ < 1` (i.e. `α > 2`). -/
theorem tendsto_bipolarSAAvgAoI_nhdsLT_one {C δ : ℝ} (hC : 0 < C) (hδ1 : δ < 1) :
    Tendsto (fun η ↦ bipolarSAAvgAoIFormula C δ η) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun η : ℝ ↦ 1 - η) := by fun_prop
      have h0 : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝[<] 1) (𝓝 (1 - 1)) :=
        (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [sub_self] at h0
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact sub_pos.mpr hη
  have hpow : Tendsto (fun t : ℝ ↦ t ^ (δ - 1)) (𝓝[>] 0) atTop := by
    have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (1 - δ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ t ^ (1 - δ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 - δ))) :=
          (Real.continuousAt_rpow_const (0 : ℝ) (1 - δ) (Or.inr hpos.le)).tendsto.mono_left
            nhdsWithin_le_nhds
        rwa [Real.zero_rpow hpos.ne'] at h0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.rpow_pos_of_pos ht (1 - δ)
    have h2 : Tendsto (fun t : ℝ ↦ (t ^ (1 - δ))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← Real.rpow_neg (le_of_lt ht)]; congr 1; ring
  have harg : Tendsto (fun η : ℝ ↦ C * (1 / 2) * (1 - η) ^ (δ - 1)) (𝓝[<] 1) atTop :=
    (hpow.comp hsub).const_mul_atTop (by positivity)
  have hexp : Tendsto (fun η : ℝ ↦ Real.exp (C * (1 / 2) * (1 - η) ^ (δ - 1))) (𝓝[<] 1) atTop :=
    Real.tendsto_exp_atTop.comp harg
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hexp
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with η hη
  rw [bipolarSAAvgAoIFormula_def]
  have hη0 : 0 < η := by linarith [hη.1]
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hpow_pos : 0 < (1 - η) ^ (δ - 1) := Real.rpow_pos_of_pos h1η (δ - 1)
  have hle_arg : C * (1 / 2) * (1 - η) ^ (δ - 1) ≤ C * η * (1 - η) ^ (δ - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη.1.le hC.le) hpow_pos.le
  have h1inv : 1 ≤ 1 / η := (one_le_div hη0).mpr hη.2.le
  have hexp_le : Real.exp (C * (1 / 2) * (1 - η) ^ (δ - 1)) ≤
      Real.exp (C * η * (1 - η) ^ (δ - 1)) := Real.exp_le_exp.mpr hle_arg
  calc Real.exp (C * (1 / 2) * (1 - η) ^ (δ - 1))
      = 1 * Real.exp (C * (1 / 2) * (1 - η) ^ (δ - 1)) := (one_mul _).symm
    _ ≤ (1 / η) * Real.exp (C * η * (1 - η) ^ (δ - 1)) :=
        mul_le_mul h1inv hexp_le (Real.exp_nonneg _) (by positivity)

/-- For frame size `F ≥ 2`, the FSA average AoI is continuous at `η = 1` (in particular, it stays
bounded as `η → 1⁻`, eliminating the SA blow-up). -/
theorem bipolarAvgAoI_bounded_at_one (C δ : ℝ) {F : ℝ} (hF : 2 ≤ F) :
    ContinuousAt (fun η ↦ bipolarAvgAoIFormula C δ η F) 1 := by
  have hF0 : F ≠ 0 := by linarith
  have hbase : 1 - 1 / F ≠ 0 := by
    have : 1 / F < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hfn : (fun η ↦ bipolarAvgAoIFormula C δ η F) =
      fun η ↦ (F / η) * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
        ((F ^ 2 - 1) * η / (12 * F)) * Real.exp (-C * (η / F)) + (1 - F) / 2 := by
    ext η; exact bipolarAvgAoIFormula_def C δ η F
  rw [hfn]
  have hc1 : ContinuousAt (fun η : ℝ ↦ F / η) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hc_pow : ContinuousAt (fun η : ℝ ↦ (1 - η / F) ^ (δ - 1)) 1 :=
    ContinuousAt.rpow_const (continuousAt_const.sub (continuousAt_id.div_const F)) (Or.inl hbase)
  have hc2 : ContinuousAt (fun η : ℝ ↦ Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1))) 1 :=
    Real.continuous_exp.continuousAt.comp
      (((continuousAt_const.mul (continuousAt_id.div_const F)).mul hc_pow))
  have hc3 : ContinuousAt (fun η : ℝ ↦ ((F ^ 2 - 1) * η / (12 * F)) *
      Real.exp (-C * (η / F))) 1 :=
    ((continuousAt_const.mul continuousAt_id).div_const _).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.div_const F)))
  exact ((hc1.mul hc2).add hc3).add continuousAt_const

/-- Decomposition `Δ̄₀^B = Δ̄₀^SA(η / F) + Q₁` of FSA average AoI at effective update rate
`β = η / F`. -/
theorem bipolar_avg_aoi_eq_sa_add_Q1 (C δ η F : ℝ) :
    bipolarAvgAoIFormula C δ η F = bipolarSAAvgAoIFormula C δ (η / F) + bipolarQ1 C η F := by
  rw [bipolarAvgAoIFormula_def, bipolarSAAvgAoIFormula_def, bipolarQ1_def, one_div_div]; ring

/-- Conversion (a): converting SA at update rate `0 < η_SA ≤ 1 / 2` to FSA with `F = 2` and
`η_FSA = 2 η_SA` yields `Q₁ < 0`, strictly improving average AoI at the same effective rate. -/
theorem bipolarQ1_neg_case_a {C η_SA : ℝ} (hC : 0 < C) (hη0 : 0 < η_SA) (hη1 : η_SA ≤ 1 / 2) :
    bipolarQ1 C (2 * η_SA) 2 < 0 := by
  rw [bipolarQ1_def]
  have hexp : Real.exp (-C * (2 * η_SA / 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hcoeff : 0 < ((2 : ℝ) ^ 2 - 1) / 12 * (2 * η_SA / 2) := by positivity
  have h1 : ((2 : ℝ) ^ 2 - 1) / 12 * (2 * η_SA / 2) * Real.exp (-C * (2 * η_SA / 2)) <
      ((2 : ℝ) ^ 2 - 1) / 12 * (2 * η_SA / 2) * 1 :=
    mul_lt_mul_of_pos_left hexp hcoeff
  linarith

/-- Conversion (b): converting SA at update rate `1 / F` (`F ≥ 2`) to FSA with frame size `F` and
`η_FSA = 1` yields `Q₁ < 0`, strictly improving average AoI at the same effective rate. -/
theorem bipolarQ1_neg_case_b {C : ℝ} (hC : 0 < C) {F : ℕ} (hF : 2 ≤ F) :
    bipolarQ1 C 1 F < 0 := by
  rw [bipolarQ1_def]
  have hF2 : (2 : ℝ) ≤ F := by exact_mod_cast hF
  have hFpos : (0 : ℝ) < F := by linarith
  have hexp : Real.exp (-C * (1 / (F : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < C * (1 / (F : ℝ)) := by positivity
    linarith
  have hcoeff : 0 < (((F : ℝ) ^ 2 - 1) / 12) * (1 / (F : ℝ)) :=
    mul_pos (div_pos (by nlinarith) (by norm_num)) (div_pos one_pos hFpos)
  have h1 : (((F : ℝ) ^ 2 - 1) / 12) * (1 / (F : ℝ)) * Real.exp (-C * (1 / (F : ℝ))) <
      (((F : ℝ) ^ 2 - 1) / 12) * (1 / (F : ℝ)) * 1 :=
    mul_lt_mul_of_pos_left hexp hcoeff
  have h2 : (((F : ℝ) ^ 2 - 1) / 12) * (1 / (F : ℝ)) + (1 - (F : ℝ)) / 2 =
      -((5 * (F : ℝ) - 1) * ((F : ℝ) - 1)) / (12 * (F : ℝ)) := by
    field_simp [hFpos.ne']; ring
  have hneg : -((5 * (F : ℝ) - 1) * ((F : ℝ) - 1)) / (12 * (F : ℝ)) < 0 := by
    have hnum : 0 < (5 * (F : ℝ) - 1) * ((F : ℝ) - 1) := by nlinarith
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (by positivity)
  linarith

/-- AM-GM lower bound `2 √((F² - 1)/12) + (1 - F)/2 ≤ 𝔼[Δ̄₀]` for the average AoI over a
homogeneous Poisson bipolar network. -/
theorem bipolar_avg_aoi_ge_amgm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane} {lam r α θ η : ℝ} {F : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    2 * Real.sqrt (((F : ℝ) ^ 2 - 1) / 12) + (1 - (F : ℝ)) / 2 ≤
      ∫ ω, conditionalAvgAoI F η (bipolarMuOfMeasure F η r α θ (N ω)) ∂P := by
  let := hN.isProbabilityMeasure
  have ⟨hmu_int, _⟩ := bipolar_mean_mu hN hlam hr hθ hα hF hη0 hηF
  have ⟨hinv_int, _⟩ := bipolar_mean_inv_mu hN hlam hr hθ hα hF hη0 hηF
  have hFpos : (0 : ℝ) < F := by positivity
  have hint_avg :
      Integrable (fun ω ↦ conditionalAvgAoI F η (bipolarMuOfMeasure F η r α θ (N ω))) P := by
    have hdecomp :
        (fun ω ↦ conditionalAvgAoI F η (bipolarMuOfMeasure F η r α θ (N ω))) =
          fun ω ↦
            (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) * bipolarMuOfMeasure F η r α θ (N ω) +
              ((F : ℝ) / η) * (bipolarMuOfMeasure F η r α θ (N ω))⁻¹ +
              (1 - (F : ℝ)) / 2 := by
      ext ω; rw [conditionalAvgAoI_def]; field_simp [hFpos.ne', hη0.ne']
    rw [hdecomp]
    exact ((hmu_int.const_mul _).add (hinv_int.const_mul _)).add (integrable_const _)
  have hle :
      ∫ _ : Ω, (2 * Real.sqrt (((F : ℝ) ^ 2 - 1) / 12) + (1 - (F : ℝ)) / 2) ∂P ≤
        ∫ ω, conditionalAvgAoI F η (bipolarMuOfMeasure F η r α θ (N ω)) ∂P := by
    refine integral_mono (integrable_const _) hint_avg fun ω ↦ ?_
    have hμpos : 0 < bipolarMuOfMeasure F η r α θ (N ω) := by
      rw [bipolarMuOfMeasure_def]; exact Real.exp_pos _
    exact (conditionalAvgAoI_ge_amgm hF hη0 hμpos).le
  simpa [integral_const, probReal_univ] using hle

/-- Exact derivative `d(bipolarAvgAoIFormula C δ η F)/dF = bipolarOptFDeriv C δ η F` for relaxed
frame size `F > η > 0`. -/
theorem hasDerivAt_bipolarAvgAoI_eq_y (C δ : ℝ) {η F : ℝ} (hη : 0 < η) (hηF : η < F) :
    HasDerivAt (fun F' ↦ bipolarAvgAoIFormula C δ η F') (bipolarOptFDeriv C δ η F) F := by
  have hF0 : F ≠ 0 := by linarith
  have h1β : 0 < 1 - η / F := sub_pos.mpr ((div_lt_one (by linarith)).mpr hηF)
  have hfn : (fun F' ↦ bipolarAvgAoIFormula C δ η F') =
      fun F' ↦ (F' / η) * Real.exp (C * (η / F') * (1 - η / F') ^ (δ - 1)) +
        ((F' ^ 2 - 1) * η / (12 * F')) * Real.exp (-C * (η / F')) + (1 - F') / 2 := by
    ext F'; exact bipolarAvgAoIFormula_def C δ η F'
  rw [hfn, bipolarOptFDeriv_def]
  have hd_inv : HasDerivAt (fun F' : ℝ ↦ η / F') (-η / F ^ 2) F := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hF0).const_mul η
  have hd_sub : HasDerivAt (fun F' : ℝ ↦ 1 - η / F') (η / F ^ 2) F :=
    ((hasDerivAt_const F (1 : ℝ)).sub hd_inv).congr_deriv (by ring)
  have hd_pow :
      HasDerivAt (fun F' : ℝ ↦ (1 - η / F') ^ (δ - 1))
        ((δ - 1) * (1 - η / F) ^ (δ - 2) * (η / F ^ 2)) F := by
    refine ((Real.hasDerivAt_rpow_const (p := δ - 1) (Or.inl h1β.ne')).comp F hd_sub).congr_deriv ?_
    have hexp : δ - 1 - 1 = δ - 2 := by ring
    rw [hexp]
  have hd_g :
      HasDerivAt (fun F' : ℝ ↦ C * (η / F') * (1 - η / F') ^ (δ - 1))
        (C * (-η / F ^ 2) * (1 - η / F) ^ (δ - 1) +
          C * (η / F) * ((δ - 1) * (1 - η / F) ^ (δ - 2) * (η / F ^ 2))) F :=
    (hd_inv.const_mul C).mul hd_pow
  have hd_exp1 := hd_g.exp
  have hd_id_div : HasDerivAt (fun F' : ℝ ↦ F' / η) (1 / η) F := (hasDerivAt_id F).div_const η
  have hd_term1 := hd_id_div.mul hd_exp1
  have hd_poly : HasDerivAt (fun F' : ℝ ↦ (F' ^ 2 - 1) * η / (12 * F'))
      (((2 * F * η) * (12 * F) - ((F ^ 2 - 1) * η) * 12) / (12 * F) ^ 2) F := by
    have hnum : HasDerivAt (fun F' : ℝ ↦ (F' ^ 2 - 1) * η) (2 * F * η) F := by
      have hsq : HasDerivAt (fun F' : ℝ ↦ F' ^ 2) (2 * F) F := by
        simpa using (hasDerivAt_pow 2 F)
      simpa using (hsq.sub_const 1).mul_const η
    have hden : HasDerivAt (fun F' : ℝ ↦ 12 * F') 12 F := by
      simpa using (hasDerivAt_id F).const_mul (12 : ℝ)
    exact hnum.div hden (mul_ne_zero (by norm_num) hF0)
  have hd_exp2 : HasDerivAt (fun F' : ℝ ↦ Real.exp (-C * (η / F')))
      (Real.exp (-C * (η / F)) * (-C * (-η / F ^ 2))) F :=
    (hd_inv.const_mul (-C)).exp
  have hd_term2 := hd_poly.mul hd_exp2
  have hd_term3 : HasDerivAt (fun F' : ℝ ↦ (1 - F') / 2) (-(1 / 2)) F := by
    simpa [neg_div] using ((hasDerivAt_const F (1 : ℝ)).sub (hasDerivAt_id F)).div_const 2
  refine ((hd_term1.add hd_term2).add hd_term3).congr_deriv ?_
  have hrpow : (1 - η / F) ^ (δ - 1) = (1 - η / F) ^ (δ - 2) * (1 - η / F) := by
    have hexp : δ - 1 = (δ - 2) + 1 := by ring
    rw [hexp, Real.rpow_add h1β, Real.rpow_one]
  have h1 :
      1 / η * Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) +
          F / η * (Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) *
            (C * (-η / F ^ 2) * (1 - η / F) ^ (δ - 1) +
              C * (η / F) * ((δ - 1) * (1 - η / F) ^ (δ - 2) * (η / F ^ 2)))) =
        (1 / η + C * (1 - η / F) ^ (δ - 2) / F ^ 2 * (η * δ - F)) *
          Real.exp (C * (η / F) * (1 - η / F) ^ (δ - 1)) := by
    rw [hrpow]
    field_simp [hη.ne', hF0]
    ring
  have h2 :
      ((2 * F * η * (12 * F) - (F ^ 2 - 1) * η * 12) / (12 * F) ^ 2) *
          Real.exp (-C * (η / F)) +
        ((F ^ 2 - 1) * η / (12 * F)) * (Real.exp (-C * (η / F)) * (-C * (-η / F ^ 2))) =
      (((F ^ 2 + 1) * F + (F ^ 2 - 1) * C * η) / (12 * F ^ 3)) * η *
        Real.exp (-C * (η / F)) := by
    field_simp [hF0]
    ring
  linarith

/-- Spatial throughput `(η / F) 𝔼[μ₀^Φ] log(1 + θ)` over a homogeneous Poisson bipolar network. -/
theorem bipolar_spatial_throughput {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane} {lam r α θ η : ℝ} {F : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planeLebesgue lam))
    (hlam : 0 < lam) (hr : 0 < r) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    (η / F) * (∫ ω, bipolarMuOfMeasure F η r α θ (N ω) ∂P) * Real.log (1 + θ) =
      (η / F) * Real.exp (-bipolarConst lam r α θ * (η / F)) * Real.log (1 + θ) := by
  rw [(bipolar_mean_mu hN hlam hr hθ hα hF hη0 hηF).2]

/-- The spatial-throughput effective-rate factor `β ↦ β * exp(-C * β)` achieves its strict unique
global maximum at `β = 1 / C` for any `C > 0`. -/
theorem bipolar_spatial_throughput_max_at_inv_C {C β : ℝ} (hC : 0 < C) (hβ : β ≠ 1 / C) :
    β * Real.exp (-C * β) < (1 / C) * Real.exp (-C * (1 / C)) := by
  have hx : C * β - 1 ≠ 0 := fun h ↦ hβ ((eq_div_iff hC.ne').mpr (by linarith))
  have hmul : (C * β) * Real.exp (-C * β) < Real.exp (-1) := by
    calc (C * β) * Real.exp (-C * β)
        < Real.exp (C * β - 1) * Real.exp (-C * β) :=
          mul_lt_mul_of_pos_right (by linarith [Real.add_one_lt_exp hx]) (Real.exp_pos _)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have hexpC : Real.exp (-C * (1 / C)) = Real.exp (-1) := by
    congr 1; calc -C * (1 / C) = -(1 / C * C) := by ring
      _ = -1 := by rw [one_div_mul_cancel hC.ne']
  have hdiv := mul_lt_mul_of_pos_left hmul (div_pos one_pos hC)
  have hcancel : (1 / C) * (C * β * Real.exp (-C * β)) = β * Real.exp (-C * β) := by
    calc (1 / C) * (C * β * Real.exp (-C * β))
        = (1 / C * C) * (β * Real.exp (-C * β)) := by ring
      _ = β * Real.exp (-C * β) := by rw [one_div_mul_cancel hC.ne', one_mul]
  rw [hexpC]; linarith

/-- Jointly tuning the update rate `η` and frame size `F` to maximize spatial throughput does not
necessarily minimize average AoI: at `C = 9 / 8` and `δ = 1 / 2`, `(η₁, F₁) = (8 / 9, 1)` achieves
the global maximum spatial-throughput factor `β₁ = 1 / C`, strictly exceeding that of
`(η₂, F₂) = (7 / 8, 2)`, yet `(η₂, F₂)` achieves a strictly smaller average AoI. -/
theorem bipolar_throughput_max_not_aoi_min :
    ((7 / 8 : ℝ) / 2) * Real.exp (-(9 / 8 : ℝ) * ((7 / 8) / 2)) <
        ((8 / 9 : ℝ) / 1) * Real.exp (-(9 / 8 : ℝ) * ((8 / 9) / 1)) ∧
      bipolarAvgAoIFormula (9 / 8) (1 / 2) (7 / 8) 2 <
        bipolarAvgAoIFormula (9 / 8) (1 / 2) (8 / 9) 1 := by
  refine ⟨?_, ?_⟩
  · have hmax := bipolar_spatial_throughput_max_at_inv_C (C := 9 / 8) (β := (7 / 8) / 2)
      (by norm_num) (by norm_num)
    rwa [show (1 / (9 / 8 : ℝ)) = (8 / 9 : ℝ) / 1 by norm_num] at hmax
  · have hrpow : ∀ {a : ℝ}, 0 < a → (a ^ 2) ^ ((1 / 2 : ℝ) - 1) = a⁻¹ := fun {a} ha ↦ by
      rw [← Real.rpow_two, show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.rpow_mul ha.le, mul_one_div_cancel (by norm_num),
        Real.rpow_one]
    have hrpow1 : (1 - (8 / 9 : ℝ) / 1) ^ ((1 / 2 : ℝ) - 1) = 3 := by
      rw [show (1 - (8 / 9 : ℝ) / 1) = (1 / 3 : ℝ) ^ 2 by norm_num, hrpow (by norm_num)]; norm_num
    have hrpow2 : (1 - (7 / 8 : ℝ) / 2) ^ ((1 / 2 : ℝ) - 1) = 4 / 3 := by
      rw [show (1 - (7 / 8 : ℝ) / 2) = (3 / 4 : ℝ) ^ 2 by norm_num, hrpow (by norm_num)]; norm_num
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : 4 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    have hexp3 : 8 ≤ Real.exp 3 := by
      have : Real.exp 1 * (Real.exp 1 * Real.exp 1) = Real.exp 3 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    have hexp_neg : 11 / 32 ≤ Real.exp (-(21 / 32 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(21 / 32 : ℝ))]
    have hprod : Real.exp (21 / 32 : ℝ) * Real.exp (-(21 / 32 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_ub : Real.exp (21 / 32 : ℝ) ≤ 32 / 11 := by
      nlinarith [Real.exp_pos (21 / 32 : ℝ)]
    have hexp_le1 : Real.exp (-(63 / 128 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [bipolarAvgAoIFormula_def, bipolarAvgAoIFormula_def, hrpow1, hrpow2]
    norm_num
    linarith

/-- Exact algebraic decomposition `bipolarVarAoIFormula C δ η F = bipolarSAVarAoIFormula C δ (η/F) +
bipolarQ2 C δ η F` of the bipolar AoI variance at effective update rate `β = η / F`. -/
theorem bipolar_var_aoi_eq_sa_add_Q2 (C δ : ℝ) {η F : ℝ} (hη : η ≠ 0) (hF : F ≠ 0) :
    bipolarVarAoIFormula C δ η F =
      bipolarSAVarAoIFormula C δ (η / F) + bipolarQ2 C δ η F := by
  rw [bipolarVarAoIFormula_def, bipolarSAVarAoIFormula_def, bipolarQ2_def]
  have hB2 : Real.exp (-C * (η / F)) ^ 2 = Real.exp (-2 * C * (η / F)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : ((F ^ 2 - 1) * η / (12 * F) * Real.exp (-C * (η / F)) - F / 2) ^ 2 =
      ((F ^ 2 - 1) ^ 2 * η ^ 2 / (144 * F ^ 2)) * Real.exp (-2 * C * (η / F)) -
        ((F ^ 2 - 1) * η / 12) * Real.exp (-C * (η / F)) + F ^ 2 / 4 := by
    rw [← hB2]
    field_simp [hF]
    ring
  rw [h1]
  field_simp [hη, hF]
  ring

/-- Explicit counterexample (realized on the homogeneous PPP `(planeLebesgue 1).poissonLaw`, and
directly at `C = 1, δ = 1/2, η = 1/2, F = 2`) showing that the printed variance comparison term
`bipolarQ2Printed` fails to satisfy `σ²_SA(η / F) + Q₂_printed = σ²_B` against both the exact
variance `bipolarVarAoIFormula` and the printed variance `bipolarVarAoIFormulaPrinted`. -/
theorem bipolar_var_Q2_source_erratum_counterexample :
    (bipolarSAVarAoIFormula 1 (1 / 2) ((1 / 2) / 2) + bipolarQ2Printed 1 (1 / 2) (1 / 2) 2 ≠
        bipolarVarAoIFormula 1 (1 / 2) (1 / 2) 2) ∧
      (bipolarSAVarAoIFormula 1 (1 / 2) ((1 / 2) / 2) + bipolarQ2Printed 1 (1 / 2) (1 / 2) 2 ≠
        bipolarVarAoIFormulaPrinted 1 (1 / 2) (1 / 2) 2) ∧
      (let C := bipolarConst 1 1 4 1;
        TauCeti.Probability.IsPoissonRandomMeasure
          (planeLebesgue 1).poissonLaw id (planeLebesgue 1) ∧
        bipolarSAVarAoIFormula C (2 / 4) ((1 / 2) / 2) + bipolarQ2Printed C (2 / 4) (1 / 2) 2 ≠
          (∫ ω, conditionalQuadAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
              ∂(planeLebesgue 1).poissonLaw) -
            (∫ ω, conditionalAvgAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω)
              ∂(planeLebesgue 1).poissonLaw) ^ 2) := by
  have hQ2_pos_diff : ∀ {C : ℝ}, 0 < C →
      bipolarSAVarAoIFormula C (1 / 2) ((1 / 2) / 2) + bipolarQ2Printed C (1 / 2) (1 / 2) 2 >
        bipolarVarAoIFormula C (1 / 2) (1 / 2) 2 ∧
      bipolarSAVarAoIFormula C (1 / 2) ((1 / 2) / 2) + bipolarQ2Printed C (1 / 2) (1 / 2) 2 ≠
        bipolarVarAoIFormulaPrinted C (1 / 2) (1 / 2) 2 := by
    intro C hC
    have hdiff_exact :
        (bipolarSAVarAoIFormula C (1 / 2) ((1 / 2) / 2) + bipolarQ2Printed C (1 / 2) (1 / 2) 2) -
          bipolarVarAoIFormula C (1 / 2) (1 / 2) 2 =
        4 * Real.exp (C * (1 / 4) * (3 / 4) ^ (-(1 / 2) : ℝ)) +
          ((1 / 16) * Real.exp (-C / 4) - 1) ^ 2 -
          (Real.exp (-4 * C) - 1) ^ 2 + 1 / 2 := by
      have he1 : Real.exp (-C / ((1 / 2 : ℝ) / 2)) = Real.exp (-4 * C) := by congr 1; ring
      have he2 : Real.exp (-C * ((1 / 2 : ℝ) / 2)) = Real.exp (-C / 4) := by congr 1; ring
      rw [bipolar_var_aoi_eq_sa_add_Q2 C (1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (by norm_num : (2 : ℝ) ≠ 0), bipolarQ2Printed_def, bipolarQ2_def, he1, he2]
      norm_num; ring
    have hdiff_printed :
        (bipolarSAVarAoIFormula C (1 / 2) ((1 / 2) / 2) + bipolarQ2Printed C (1 / 2) (1 / 2) 2) -
          bipolarVarAoIFormulaPrinted C (1 / 2) (1 / 2) 2 =
        4 * Real.exp (C * (1 / 4) * (3 / 4) ^ (-(1 / 2) : ℝ)) +
          ((1 / 16) * Real.exp (-C / 4) - 1) ^ 2 -
          (Real.exp (-4 * C) - 1) ^ 2 := by
      have hpr : bipolarVarAoIFormulaPrinted C (1 / 2) (1 / 2) 2 =
          bipolarVarAoIFormula C (1 / 2) (1 / 2) 2 + 1 / 2 := by
        rw [bipolarVarAoIFormula_def, bipolarVarAoIFormulaPrinted_def]; ring
      rw [hpr]; linarith [hdiff_exact]
    have hexp_ge1 : 1 ≤ Real.exp (C * (1 / 4) * (3 / 4) ^ (-(1 / 2) : ℝ)) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hC.le (by norm_num))
        (Real.rpow_pos_of_pos (by norm_num) _).le)
    have hexp_neg_pos : 0 < Real.exp (-4 * C) := Real.exp_pos _
    have hexp_neg_lt1 : Real.exp (-4 * C) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsq_lt1 : (Real.exp (-4 * C) - 1) ^ 2 < 1 := by nlinarith
    have hsq_nonneg : 0 ≤ ((1 / 16) * Real.exp (-C / 4) - 1) ^ 2 := sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  have h1 := hQ2_pos_diff zero_lt_one
  have hN := isPoissonRandomMeasure_planeLebesgue 1
  have hCpos : 0 < bipolarConst 1 1 4 1 :=
    bipolarConst_pos zero_lt_one zero_lt_one zero_lt_one (by norm_num)
  have hC := hQ2_pos_diff hCpos
  have hvar := bipolar_var_aoi (N := id) hN zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (2 : ℝ) < 4) (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < (2 : ℕ))
  refine ⟨h1.1.ne', h1.2, ?_⟩
  dsimp only
  refine ⟨hN, ?_⟩
  have hhalf : (2 / 4 : ℝ) = 1 / 2 := by norm_num
  simp only [id_eq, Nat.cast_ofNat, hhalf] at hvar
  rw [hhalf, hvar]
  exact hC.1.ne'

end Papers.arxiv_2303_03895
