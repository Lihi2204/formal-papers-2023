module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2303_16251.MollifiedApprox
public import Papers.arxiv_2303_16251.UsefulRelations

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Parameter Sampling Densities, Unbiased Random Approximations, and Deviation Concentration

Formalizes parameter sampling densities on $\lambda$-expanded parameter sets, importance-sampled
random neural network approximations matching mollified approximations in expectation, and
McDiarmid concentration bounds for the sample $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ deviation
observable in `arXiv:2303.16251v1`.

## Main declarations

* Parameter sampling measure and expanded-set constants: `paramDensityMeasure`,
  `IsValidParamDensity`, `isValidParamDensity_const_inv_volumeReal`, `densityMin`, `paramNormMax`.
* Importance-sampled random approximations and expectation identity: `optRandomCoeff`,
  `abs_optRandomCoeff_le`, `importanceNeuron`, `baseApprox_optRandomCoeff_eq_sampleAvgFun`,
  `integral_importanceNeuron_eq_mollifiedApprox`,
  `integral_baseApprox_optRandomCoeff_eq_mollifiedApprox`,
  `integral_baseApprox_optRandomCoeff_eq_mollifiedApprox_on`,
  `exists_randomApprox_integral_eq_mollifiedApprox`.
* Sample deviation observable and McDiarmid concentration: `randomMollifiedDev`,
  `one_sub_lt_prob_randomMollifiedDev_le_of_isBoundedOscOn`,
  `one_sub_lt_prob_randomMollifiedDev_le_of_isLipschitzActOn`.

## Source correspondence

* Section V (`random.tex:40–99`): `paramDensityMeasure`, `IsValidParamDensity`,
  `densityMin`, `paramNormMax`, `optRandomCoeff` (Eq. (36)), `importanceNeuron`
  (Eq. (35)), and Lemma 1 (Eq. (20), Appendix C, `appendix.tex:522–576`).
* Appendix D (`appendix.tex:730–933`): `abs_optRandomCoeff_le` (Eq. (37)),
  `randomMollifiedDev` (Eq. (22), Eq. (38), Eq. (39), Eq. (40)),
  `one_sub_lt_prob_randomMollifiedDev_le_of_isBoundedOscOn`, and
  `one_sub_lt_prob_randomMollifiedDev_le_of_isLipschitzActOn`.

## Formalization notes

* In Appendix D (`appendix.tex:770–794, 854–871`), bounding
  $|\check{\sigma}(u) - \check{\sigma}(v)|$ on $\Upsilon_\lambda$ and
  $|\check{\sigma}(u) - \check{\sigma}(0)| = |\check{\sigma}(u)|$ requires activation growth on
  `insert 0 (feasibleInputSet Υlam B)` rather than `feasibleInputSet Υ B` or
  `feasibleInputSet Υlam B` without `0` (counterexamples proved in `RandomApprox.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2303_16251

/-! ### 1. Parameter Sampling Measure and Expanded-Set Constants -/

/-- Parameter sampling measure on `EuclideanSpace ℝ (Fin (n + 1))` with density `Plam` over
`Υlam`. -/
def paramDensityMeasure {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  (volume.restrict Υlam).withDensity fun φ ↦ ENNReal.ofReal (Plam φ)
theorem paramDensityMeasure_def {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : paramDensityMeasure Υlam Plam =
      (volume.restrict Υlam).withDensity fun φ ↦ ENNReal.ofReal (Plam φ) := by rfl

/-- Admissibility predicate for a parameter sampling density `Plam` over `Υlam`. -/
def IsValidParamDensity {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  MeasurableSet Υlam ∧ Measurable Plam ∧ (∀ φ ∈ Υlam, 0 < Plam φ) ∧ ∫ φ in Υlam, Plam φ = 1
theorem isValidParamDensity_def {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : IsValidParamDensity Υlam Plam =
      (MeasurableSet Υlam ∧ Measurable Plam ∧ (∀ φ ∈ Υlam, 0 < Plam φ) ∧
        ∫ φ in Υlam, Plam φ = 1) := by rfl
@[simp, grind =] theorem isValidParamDensity_iff {n : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    IsValidParamDensity Υlam Plam ↔ MeasurableSet Υlam ∧ Measurable Plam ∧
      (∀ φ ∈ Υlam, 0 < Plam φ) ∧ ∫ φ in Υlam, Plam φ = 1 := Iff.rfl

/-- Any domain supporting a valid parameter sampling density is nonempty. -/
theorem IsValidParamDensity.nonempty {n : ℕ} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hP : IsValidParamDensity Υlam Plam) :
    Υlam.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; rintro rfl; have h1 := hP.2.2.2; simp at h1

/-- Any valid parameter sampling density `Plam` is Lebesgue integrable on `Υlam`. -/
theorem IsValidParamDensity.integrableOn {n : ℕ} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hP : IsValidParamDensity Υlam Plam) :
    IntegrableOn Plam Υlam volume := by
  by_contra hnot; linarith [MeasureTheory.integral_undef hnot, hP.2.2.2]

/-- Under `IsValidParamDensity Υlam Plam`, `paramDensityMeasure Υlam Plam` is a probability
measure. -/
theorem IsValidParamDensity.isProbabilityMeasure {n : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hP : IsValidParamDensity Υlam Plam) :
    IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := by
  refine ⟨?_⟩; rw [paramDensityMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hP.integrableOn
      ((ae_restrict_mem hP.1).mono fun φ hφ ↦ (hP.2.2.1 φ hφ).le), hP.2.2.2, ENNReal.ofReal_one]

/-- Almost every draw from `paramDensityMeasure Υlam Plam` belongs to `Υlam`. -/
theorem IsValidParamDensity.ae_mem {n : ℕ} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hP : IsValidParamDensity Υlam Plam) :
    ∀ᵐ φ ∂paramDensityMeasure Υlam Plam, φ ∈ Υlam := by
  rw [paramDensityMeasure_def]
  exact withDensity_absolutelyContinuous (volume.restrict Υlam) _ (ae_restrict_mem hP.1)

/-- Intersecting an event with `{ω | ∀ j, ω j ∈ Υlam}` preserves its product probability. -/
theorem IsValidParamDensity.measureReal_inter_forall_mem {n R : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hP : IsValidParamDensity Υlam Plam) (E : Set (Fin R → EuclideanSpace ℝ (Fin (n + 1)))) :
    (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      (E ∩ {ω | ∀ j : Fin R, ω j ∈ Υlam}) =
    (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real E := by
  set νP := paramDensityMeasure Υlam Plam
  have : IsProbabilityMeasure νP := hP.isProbabilityMeasure
  set π := Measure.pi (fun _ : Fin R ↦ νP)
  set Ω_in : Set (Fin R → EuclideanSpace ℝ (Fin (n + 1))) := {ω | ∀ j : Fin R, ω j ∈ Υlam}
  have hae_in : ∀ᵐ ω ∂π, ω ∈ Ω_in := Filter.eventually_all.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin R ↦ νP) j).quasiMeasurePreserving.ae hP.ae_mem
  have hnull : π Ω_inᶜ = 0 := ae_iff.mp hae_in
  rw [Measure.real, Measure.real, (@Set.sdiff_compl _ E Ω_in).symm, measure_sdiff_null hnull]

/-- Constant uniform density `(volume.real Υlam)⁻¹` on positive finite volume satisfies
`IsValidParamDensity`. -/
theorem isValidParamDensity_const_inv_volumeReal {n : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΥ : MeasurableSet Υlam)
    (h0 : 0 < volume Υlam) (htop : volume Υlam ≠ ⊤) :
    IsValidParamDensity Υlam (fun _ ↦ (volume.real Υlam)⁻¹) := by
  have hreal : 0 < volume.real Υlam := ENNReal.toReal_pos h0.ne' htop
  refine ⟨hΥ, measurable_const, fun _ _ ↦ inv_pos.mpr hreal, ?_⟩
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hreal.ne']

/-- Infimum `sInf (Plam '' Υlam)` of the parameter sampling density `Plam` over `Υlam`. -/
def densityMin {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ := sInf (Plam '' Υlam)
theorem densityMin_def {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : densityMin Υlam Plam = sInf (Plam '' Υlam) := by
  rfl

/-- When `Plam` is nonnegative on `Υlam`, `densityMin Υlam Plam ≤ Plam φ₀` for `φ₀ ∈ Υlam`. -/
theorem densityMin_le_of_mem {n : ℕ} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {φ₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (h0 : ∀ φ ∈ Υlam, 0 ≤ Plam φ) (hφ₀ : φ₀ ∈ Υlam) : densityMin Υlam Plam ≤ Plam φ₀ := by
  rw [densityMin_def]; exact csInf_le ⟨0, by rintro _ ⟨φ, hφ, rfl⟩; exact h0 φ hφ⟩ ⟨φ₀, hφ₀, rfl⟩

/-- When `Plam` is nonnegative on `Υlam`, `densityMin Υlam Plam` is nonnegative. -/
theorem densityMin_nonneg {n : ℕ} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (h0 : ∀ φ ∈ Υlam, 0 ≤ Plam φ) :
    0 ≤ densityMin Υlam Plam := by
  rw [densityMin_def]; exact Real.sInf_nonneg fun _ ⟨φ, hφ, hEq⟩ ↦ hEq ▸ h0 φ hφ

/-- Supremum `sSup ((fun φ ↦ ‖φ‖) '' Υlam)` of Euclidean parameter norms over `Υlam`. -/
def paramNormMax {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  sSup ((fun φ ↦ ‖φ‖) '' Υlam)
theorem paramNormMax_def {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    paramNormMax Υlam = sSup ((fun φ ↦ ‖φ‖) '' Υlam) := by rfl

/-- Every point `φ` in a metrically bounded set `Υlam` satisfies `‖φ‖ ≤ paramNormMax Υlam`. -/
theorem norm_le_paramNormMax_of_mem {n : ℕ} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1))} (hbd : Bornology.IsBounded Υlam) (hφ : φ ∈ Υlam) :
    ‖φ‖ ≤ paramNormMax Υlam := by
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0; rw [paramNormMax_def]
  refine le_csSup ⟨R, ?_⟩ ⟨φ, hφ, rfl⟩
  rintro _ ⟨ψ, hψ, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hR hψ

/-- `paramNormMax Υlam` is always nonnegative. -/
theorem paramNormMax_nonneg {n : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    0 ≤ paramNormMax Υlam := by
  rw [paramNormMax_def]; exact Real.sSup_nonneg fun _ ⟨φ, _, hEq⟩ ↦ hEq ▸ norm_nonneg φ

/-! ### 2. Importance-Sampled Random Approximations and Expectation Identity -/

/-- Importance-sampled random output coefficients
`mollifiedCoeff lam θ γ (ω j) / (Plam (ω j) * R)`. -/
def optRandomCoeff {n N R : ℕ} (lam : ℝ) (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin R) : ℝ :=
  mollifiedCoeff lam θ γ (ω j) / (Plam (ω j) * R)
theorem optRandomCoeff_def {n N R : ℕ} (lam : ℝ) (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    optRandomCoeff (R := R) lam Plam θ γ =
      fun ω j ↦ mollifiedCoeff lam θ γ (ω j) / (Plam (ω j) * R) := by rfl
@[simp, grind =] theorem optRandomCoeff_apply {n N R : ℕ} (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin R) : optRandomCoeff lam Plam θ γ ω j =
      mollifiedCoeff lam θ γ (ω j) / (Plam (ω j) * R) := by rfl

/-- Magnitude bound on `optRandomCoeff` when `ω j ∈ Υlam` and `0 < densityMin Υlam Plam`. -/
theorem abs_optRandomCoeff_le {n N R : ℕ} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {lam : ℝ}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {θ : Fin N → ℝ}
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))}
    {j : Fin R} (hlam : 0 < lam) (hR : 0 < R) (hpmin : 0 < densityMin Υlam Plam)
    (hP_pos : ∀ φ ∈ Υlam, 0 < Plam φ) (hω : ω j ∈ Υlam) :
    |optRandomCoeff lam Plam θ γ ω j| ≤
      mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R) := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  rw [optRandomCoeff_apply, abs_div, abs_of_pos (mul_pos (hP_pos (ω j) hω) hR_pos)]
  exact div_le_div₀ (mollifiedCoeffMax_nonneg n hlam θ)
    (abs_mollifiedCoeff_le_mollifiedCoeffMax hlam θ γ (ω j)) (mul_pos hpmin hR_pos)
    (mul_le_mul_of_nonneg_right (densityMin_le_of_mem (fun φ hφ ↦ (hP_pos φ hφ).le) hω) hR_pos.le)

/-- Importance-weighted neuron `(mollifiedCoeff lam θ γ φ / Plam φ) * σ ⟪φ, augInput x⟫_ℝ`. -/
def importanceNeuron {n N : ℕ} (lam : ℝ) (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (σ : ℝ → ℝ)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (φ : EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (mollifiedCoeff lam θ γ φ / Plam φ) * σ ⟪φ, augInput x⟫_ℝ
theorem importanceNeuron_def {n N : ℕ} (lam : ℝ) (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (σ : ℝ → ℝ) (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    importanceNeuron lam Plam σ θ γ =
      fun φ x ↦ (mollifiedCoeff lam θ γ φ / Plam φ) * σ ⟪φ, augInput x⟫_ℝ := by rfl
@[simp, grind =] theorem importanceNeuron_apply {n N : ℕ} (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (φ : EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : importanceNeuron lam Plam σ θ γ φ x =
      (mollifiedCoeff lam θ γ φ / Plam φ) * σ ⟪φ, augInput x⟫_ℝ := by rfl

/-- `baseApprox` with `optRandomCoeff` equals `sampleAvgFun` of `importanceNeuron`. -/
theorem baseApprox_optRandomCoeff_eq_sampleAvgFun {n N R : ℕ} (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x =
      sampleAvgFun (importanceNeuron lam Plam σ θ γ) ω x := by
  rw [baseApprox_apply, sampleAvgFun_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [optRandomCoeff_apply, importanceNeuron_apply, div_mul_eq_div_div]; ring

/-- Single-draw expectation of `importanceNeuron` under `paramDensityMeasure Υlam Plam` equals
`mollifiedApprox Υlam lam σ θ γ x`. -/
theorem integral_importanceNeuron_eq_mollifiedApprox {n N : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {lam : ℝ}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hP : IsValidParamDensity Υlam Plam)
    (σ : ℝ → ℝ) (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ φ, importanceNeuron lam Plam σ θ γ φ x ∂paramDensityMeasure Υlam Plam =
      mollifiedApprox Υlam lam σ θ γ x := by
  rw [paramDensityMeasure_def, mollifiedApprox_apply,
    integral_withDensity_eq_integral_toReal_smul hP.2.1.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine MeasureTheory.integral_congr_ae ((ae_restrict_mem hP.1).mono fun φ hφ ↦ ?_)
  have hpos := hP.2.2.1 φ hφ
  simp only [importanceNeuron_apply, smul_eq_mul, ENNReal.toReal_ofReal hpos.le]
  field_simp [hpos.ne']

private lemma integrable_importanceNeuron_of_integrableOn {n N : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {lam : ℝ}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hP : IsValidParamDensity Υlam Plam)
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)}
    (hint : IntegrableOn (fun φ ↦ mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ) Υlam volume) :
    Integrable (fun φ ↦ importanceNeuron lam Plam σ θ γ φ x) (paramDensityMeasure Υlam Plam) := by
  rw [paramDensityMeasure_def, integrable_withDensity_iff_integrable_smul' hP.2.1.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine IntegrableOn.congr_fun hint (fun φ hφ ↦ ?_) hP.1
  have hpos := hP.2.2.1 φ hφ
  simp only [importanceNeuron_apply, smul_eq_mul, ENNReal.toReal_ofReal hpos.le]
  field_simp [hpos.ne']

/-- For `0 < R` independent draws from `paramDensityMeasure Υlam Plam`, the expected value of
`baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x` equals `mollifiedApprox Υlam lam σ θ γ x`. -/
theorem integral_baseApprox_optRandomCoeff_eq_mollifiedApprox {n N R : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {lam : ℝ}
    {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hR : 0 < R) (hP : IsValidParamDensity Υlam Plam)
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)}
    (hint : IntegrableOn (fun φ ↦ mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ) Υlam volume) :
    ∫ ω, baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x
        ∂Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam) =
      mollifiedApprox Υlam lam σ θ γ x := by
  set νP := paramDensityMeasure Υlam Plam
  have : IsProbabilityMeasure νP := hP.isProbabilityMeasure
  set π := Measure.pi (fun _ : Fin R ↦ νP)
  have hint_single := integrable_importanceNeuron_of_integrableOn hP hint
  have hcoord : ∀ j : Fin R, Integrable (fun ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) ↦
        importanceNeuron lam Plam σ θ γ (ω j) x) π ∧
      (∫ ω, importanceNeuron lam Plam σ θ γ (ω j) x ∂π) =
        ∫ φ, importanceNeuron lam Plam σ θ γ φ x ∂νP := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin R ↦ νP) j
    have haesm : AEStronglyMeasurable (fun φ ↦ importanceNeuron lam Plam σ θ γ φ x)
        (Measure.map (fun ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) ↦ ω j) π) := by
      rw [hmp.map_eq]; exact hint_single.aestronglyMeasurable
    exact ⟨hmp.integrable_comp_of_integrable hint_single, by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable haesm]⟩
  simp_rw [baseApprox_optRandomCoeff_eq_sampleAvgFun, sampleAvgFun_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hcoord j).1]
  simp_rw [(hcoord _).2]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hR.ne'),
    integral_importanceNeuron_eq_mollifiedApprox hP]

/-- Pointwise specialization of `integral_baseApprox_optRandomCoeff_eq_mollifiedApprox` on `x ∈ B`
under bounded oscillation or Lipschitz activation growth on `feasibleInputSet Υlam B`. -/
theorem integral_baseApprox_optRandomCoeff_eq_mollifiedApprox_on {n N R : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {lam Dσ Lσ : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
    {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin n)}
    (hR : 0 < R) (hlam : 0 < lam) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin N, γ i ∈ Υ) (hP : IsValidParamDensity Υlam Plam)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ) (hx : x ∈ B) :
    ∫ ω, baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x
        ∂Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam) =
      mollifiedApprox Υlam lam σ θ γ x :=
  integral_baseApprox_optRandomCoeff_eq_mollifiedApprox hR hP
    (integrableOn_mollifiedCoeff_mul_act hlam hσ hExp θ hγ hσ_growth hx)

/-- Existential form of the unbiased random-approximation identity over `x ∈ B`. -/
theorem exists_randomApprox_integral_eq_mollifiedApprox {n N R : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {lam Dσ Lσ : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (θ : Fin N → ℝ) {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hP : IsValidParamDensity Υlam Plam)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ) :
    ∃ ϑ : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → Fin R → ℝ,
      ∀ x ∈ B, ∫ ω, baseApprox σ (ϑ ω) ω x
          ∂Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam) =
        mollifiedApprox Υlam lam σ θ γ x :=
  ⟨optRandomCoeff lam Plam θ γ, fun _ hx ↦
    integral_baseApprox_optRandomCoeff_eq_mollifiedApprox_on hR hlam hσ hExp hγ hP hσ_growth hx⟩

/-! ### 3. Sample Deviation Observable and McDiarmid Concentration -/

/-- Sample `L²(uniformProb B)` deviation `h_B(ω)` between `mollifiedApprox` and
`baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω`. -/
def randomMollifiedDev {n N R : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  l2UnifNorm B fun x ↦
    mollifiedApprox Υlam lam σ θ γ x - baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x
theorem randomMollifiedDev_def {n N R : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    randomMollifiedDev (R := R) B Υlam lam Plam σ θ γ = fun ω ↦ l2UnifNorm B fun x ↦
      mollifiedApprox Υlam lam σ θ γ x -
        baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x := by rfl
@[simp, grind =] theorem randomMollifiedDev_apply {n N R : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))) :
    randomMollifiedDev B Υlam lam Plam σ θ γ ω = l2UnifNorm B fun x ↦
      mollifiedApprox Υlam lam σ θ γ x -
        baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x := by rfl

private def clampParam {E : Type*} (s : Set E) (d φ : E) : E := by
  classical exact if φ ∈ s then φ else d
private lemma clampParam_mem {E : Type*} {s : Set E} {d : E} (hd : d ∈ s) (φ : E) :
    clampParam s d φ ∈ s := by classical unfold clampParam; split_ifs with h; exacts [h, hd]
private lemma clampParam_of_mem {E : Type*} {s : Set E} {d φ : E} (hφ : φ ∈ s) :
    clampParam s d φ = φ := by
  classical unfold clampParam; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hφ hnot
private lemma measurable_clampParam {E : Type*} [MeasurableSpace E] {s : Set E}
    (hs : MeasurableSet s) (d : E) : Measurable (clampParam s d) := by
  classical
  exact Measurable.ite (f := id) (g := fun _ ↦ d) hs measurable_id measurable_const

section DeviationConcentration
variable {n N R : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
  {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {lam ν : ℝ}
  {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
  {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}

private lemma one_sub_lt_prob_mem_and_randomMollifiedDev_le {M_act S_diff S_0 : ℝ}
    (hB : MeasurableSet B) (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hS_diff0 : 0 ≤ S_diff) (hS0 : 0 ≤ S_0)
    (hact_bd : ∀ φ ∈ Υlam, ∀ x ∈ B, |σ ⟪φ, augInput x⟫_ℝ| ≤ M_act)
    (hdiff_le : ∀ φ₁ ∈ Υlam, ∀ φ₂ ∈ Υlam,
      l2UnifNorm B (fun x ↦ shiftedAct σ ⟪φ₁, augInput x⟫_ℝ - shiftedAct σ ⟪φ₂, augInput x⟫_ℝ) ≤
        S_diff)
    (hshift_le : ∀ φ ∈ Υlam, l2UnifNorm B (fun x ↦ shiftedAct σ ⟪φ, augInput x⟫_ℝ) ≤ S_0)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ j : Fin R, ω j ∈ Υlam) ∧ randomMollifiedDev B Υlam lam Plam σ θ γ ω ≤
        (mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * Real.sqrt R)) * ((S_0 + |σ 0|) +
          (S_diff + 2 * S_0 + 2 * |σ 0|) * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))} := by
  set νP := paramDensityMeasure Υlam Plam
  have : IsProbabilityMeasure νP := hP.isProbabilityMeasure
  set π := Measure.pi (fun _ : Fin R ↦ νP)
  set Cgl := mollifiedCoeffMax n lam θ; set pmin := densityMin Υlam Plam
  have hCgl0 : 0 ≤ Cgl := mollifiedCoeffMax_nonneg n hlam θ
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  set c := clampParam Υlam hP.nonempty.some
  have hc_mem : ∀ φ, c φ ∈ Υlam := clampParam_mem hP.nonempty.some_mem
  have hc_meas : Measurable c := measurable_clampParam hP.1 hP.nonempty.some
  set F_c : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun φ x ↦ importanceNeuron lam Plam σ θ γ (c φ) x
  have hFc_meas : Measurable (Function.uncurry F_c) :=
    ((((measurable_mollifiedCoeff lam θ γ).comp hc_meas).div (hP.2.1.comp hc_meas)).comp
      measurable_fst).mul <| hσ.comp <| continuous_inner.measurable.comp <|
        (hc_meas.comp measurable_fst).prodMk (measurable_augInput.comp measurable_snd)
  have hcoeff_bd : ∀ φ, |mollifiedCoeff lam θ γ (c φ) / Plam (c φ)| ≤ Cgl / pmin := fun φ ↦ by
    rw [abs_div, abs_of_pos (hP.2.2.1 (c φ) (hc_mem φ))]
    exact div_le_div₀ hCgl0 (abs_mollifiedCoeff_le_mollifiedCoeffMax hlam θ γ (c φ)) hpmin
      (densityMin_le_of_mem (fun ψ hψ ↦ (hP.2.2.1 ψ hψ).le) (hc_mem φ))
  have hFc_bd : ∀ φ, ∀ x ∈ B, |F_c φ x| ≤ (Cgl / pmin) * M_act := fun φ x hx ↦ by
    dsimp only [F_c]; rw [importanceNeuron_apply, abs_mul]
    exact mul_le_mul (hcoeff_bd φ) (hact_bd (c φ) (hc_mem φ) x hx) (abs_nonneg _)
      (div_nonneg hCgl0 hpmin.le)
  have hFc_int_eq : ∀ x, ∫ φ, F_c φ x ∂νP = mollifiedApprox Υlam lam σ θ γ x := fun x ↦ by
    have hae : (fun φ ↦ F_c φ x) =ᵐ[νP] fun φ ↦ importanceNeuron lam Plam σ θ γ φ x :=
      hP.ae_mem.mono fun φ hφ ↦ by dsimp only [F_c, c]; rw [clampParam_of_mem hφ]
    rw [MeasureTheory.integral_congr_ae hae, integral_importanceNeuron_eq_mollifiedApprox hP]
  set h_c : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → ℝ :=
    fun ω ↦ l2UnifNorm B fun x ↦ sampleAvgFun F_c ω x - ∫ φ, F_c φ x ∂νP
  have hhc_meas : Measurable h_c := measurable_l2UnifNorm_sampleAvgFun_sub νP B hFc_meas
  have hneuron_lp : ∀ φ ∈ Υlam, MemLp (neuronBasis σ φ) 2 (uniformProb B) := fun φ hφ ↦
    memLp_uniformProb_of_abs_le hB (measurable_neuronBasis hσ φ).aestronglyMeasurable
      fun x hx ↦ by rw [neuronBasis_apply]; exact hact_bd φ hφ x hx
  have hneuron_norm_le : ∀ φ ∈ Υlam, l2UnifNorm B (neuronBasis σ φ) ≤ S_0 + |σ 0| := fun φ hφ ↦ by
    have hshift_lp : MemLp (fun x ↦ shiftedAct σ ⟪φ, augInput x⟫_ℝ) 2 (uniformProb B) := by
      rw [show (fun x ↦ shiftedAct σ ⟪φ, augInput x⟫_ℝ) = fun x ↦ neuronBasis σ φ x - σ 0 from
        funext fun x ↦ by rw [shiftedAct_def, neuronBasis_apply]]
      exact (hneuron_lp φ hφ).sub (memLp_const (σ 0))
    rw [show neuronBasis σ φ = fun x ↦ shiftedAct σ ⟪φ, augInput x⟫_ℝ + σ 0 from
      funext fun x ↦ by rw [neuronBasis_apply, shiftedAct_def, sub_add_cancel]]
    exact (l2UnifNorm_add_le hshift_lp (memLp_const (σ 0))).trans (add_le_add (hshift_le φ hφ)
      (l2UnifNorm_le_of_abs_le hB (abs_nonneg (σ 0)) aestronglyMeasurable_const fun _ _ ↦ le_rfl))
  set A_raw := S_diff + 2 * S_0 + 2 * |σ 0|; set B_raw := S_0 + |σ 0|
  set k_const := (Cgl / (pmin * R)) * A_raw
  have hFc_eq : ∀ φ, F_c φ = fun x ↦ (mollifiedCoeff lam θ γ (c φ) / Plam (c φ)) *
      neuronBasis σ (c φ) x := fun φ ↦ funext fun x ↦ by
    dsimp only [F_c]; rw [importanceNeuron_apply, neuronBasis_apply]
  have hbd : ProbabilityTheory.HasBoundedDifferences h_c (fun _ : Fin R ↦ k_const) := by
    rw [ProbabilityTheory.hasBoundedDifferences_iff]; intro i ω ω' hω_eq
    have hg_lp : ∀ w : Fin R → EuclideanSpace ℝ (Fin (n + 1)),
        MemLp (fun x ↦ sampleAvgFun F_c w x - ∫ φ, F_c φ x ∂νP) 2 (uniformProb B) := fun w ↦ by
      have hsum_lp : MemLp (fun x ↦ ∑ j : Fin R, F_c (w j) x) 2 (uniformProb B) :=
        MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦ by
          rw [hFc_eq (w j)]; exact (hneuron_lp _ (hc_mem (w j))).const_mul _
      have hm_lp : MemLp (fun x ↦ ∫ φ, F_c φ x ∂νP) 2 (uniformProb B) :=
        memLp_uniformProb_of_abs_le (C := (Cgl / pmin) * M_act) hB
          hFc_meas.stronglyMeasurable.integral_prod_left.measurable.aestronglyMeasurable
          fun x hx ↦ by
            simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
              norm_integral_le_of_norm_le_const
                (ae_of_all νP fun φ ↦ (Real.norm_eq_abs _).trans_le (hFc_bd φ x hx))
      simp_rw [sampleAvgFun_apply]; exact (hsum_lp.const_mul (R : ℝ)⁻¹).sub hm_lp
    have hα_bd : ∀ φ, |mollifiedCoeff lam θ γ (c φ) / (Plam (c φ) * R)| ≤ Cgl / (pmin * R) :=
      fun φ ↦ by
        rw [div_mul_eq_div_div, abs_div, abs_of_pos hR_pos, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right (hcoeff_bd φ) hR_pos.le
    set φ₁ := c (ω i); set φ₂ := c (ω' i)
    set α₁ := mollifiedCoeff lam θ γ φ₁ / (Plam φ₁ * R)
    set α₂ := mollifiedCoeff lam θ γ φ₂ / (Plam φ₂ * R)
    have hdiff_fun : (fun x ↦ (sampleAvgFun F_c ω x - ∫ φ, F_c φ x ∂νP) -
        (sampleAvgFun F_c ω' x - ∫ φ, F_c φ x ∂νP)) =
        fun x ↦ α₁ * neuronBasis σ φ₁ x - α₂ * neuronBasis σ φ₂ x := funext fun x ↦ by
      rw [sub_sub_sub_cancel_right, sampleAvgFun_apply, sampleAvgFun_apply, ← mul_sub,
        ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · dsimp only [F_c, α₁, α₂, φ₁, φ₂]
        rw [importanceNeuron_apply, importanceNeuron_apply, neuronBasis_apply, neuronBasis_apply,
          div_mul_eq_div_div, div_mul_eq_div_div]; ring
      · intro j _ hji; rw [hω_eq j hji, sub_self]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    have hα_sub : |α₂ - α₁| ≤ 2 * (Cgl / (pmin * R)) :=
      (abs_sub α₂ α₁).trans ((add_le_add (hα_bd (ω' i)) (hα_bd (ω i))).trans_eq (two_mul _).symm)
    refine (abs_l2UnifNorm_sub_le (hg_lp ω) (hg_lp ω')).trans ?_; rw [hdiff_fun]
    refine (l2UnifNorm_smul_sub_smul_le (hneuron_lp φ₁ (hc_mem (ω i)))
      (hneuron_lp φ₂ (hc_mem (ω' i))) α₁ α₂).trans ?_
    rw [show (fun x ↦ neuronBasis σ φ₁ x - neuronBasis σ φ₂ x) =
      fun x ↦ shiftedAct σ ⟪φ₁, augInput x⟫_ℝ - shiftedAct σ ⟪φ₂, augInput x⟫_ℝ from
        funext fun x ↦ by rw [neuronBasis_apply, neuronBasis_apply, shiftedAct_sub_shiftedAct]]
    exact (add_le_add (mul_le_mul (hα_bd (ω i)) (hdiff_le φ₁ (hc_mem (ω i)) φ₂ (hc_mem (ω' i)))
      (l2UnifNorm_nonneg _ _) (div_nonneg hCgl0 (mul_pos hpmin hR_pos).le))
      (mul_le_mul hα_sub (hneuron_norm_le φ₂ (hc_mem (ω' i))) (l2UnifNorm_nonneg _ _)
        (by positivity))).trans_eq (by dsimp only [k_const, A_raw]; ring)
  set B_exp := (Cgl / (pmin * Real.sqrt R)) * B_raw
  have hexp_le : ∫ ω, h_c ω ∂π ≤ B_exp := by
    have hF_sq : ∀ φ, (l2UnifNorm B (F_c φ)) ^ 2 ≤ ((Cgl / pmin) * B_raw) ^ 2 := fun φ ↦
      pow_le_pow_left₀ (l2UnifNorm_nonneg _ _) (by
        rw [hFc_eq φ, l2UnifNorm_const_mul]
        exact mul_le_mul (hcoeff_bd φ) (hneuron_norm_le (c φ) (hc_mem φ))
          (l2UnifNorm_nonneg _ _) (div_nonneg hCgl0 hpmin.le)) 2
    have hint_sq : Integrable (fun φ ↦ (l2UnifNorm B (F_c φ)) ^ 2) νP :=
      (integrable_const (((Cgl / pmin) * B_raw) ^ 2)).mono'
        ((measurable_l2UnifNorm B hFc_meas).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun φ ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hF_sq φ))
    have hsqrt_le : Real.sqrt (∫ φ, (l2UnifNorm B (F_c φ)) ^ 2 ∂νP) ≤ (Cgl / pmin) * B_raw :=
      (Real.sqrt_le_sqrt
        ((MeasureTheory.integral_mono hint_sq (integrable_const _) hF_sq).trans_eq
          (by simp [probReal_univ]))).trans_eq (Real.sqrt_sq (by positivity))
    exact (integral_l2UnifNorm_sampleAvgFun_sub_le νP hR hB hFc_meas hFc_bd).trans
      ((mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq
        (by dsimp only [B_exp]; rw [div_mul_eq_div_div]; ring))
  have hmcd := one_sub_lt_measureReal_le_of_hasBoundedDifferences (fun _ : Fin R ↦ νP)
    hhc_meas hbd hexp_le hν
  have hsum_sq : (∑ _ : Fin R, k_const ^ 2) = ((Cgl / (pmin * Real.sqrt R)) * A_raw) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [k_const]
    field_simp [hpmin.ne', hR_pos.ne', (Real.sqrt_pos.mpr hR_pos).ne']
    rw [Real.sq_sqrt hR_pos.le]; ring
  have hrhs_eq : B_exp + Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν) * ∑ _ : Fin R, k_const ^ 2) =
      (Cgl / (pmin * Real.sqrt R)) *
        (B_raw + A_raw * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν))) := by
    rw [hsum_sq, mul_comm ((1 / 2 : ℝ) * Real.log (1 / ν)), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]; dsimp only [B_exp]; ring
  rw [hrhs_eq, ← hP.measureReal_inter_forall_mem] at hmcd
  refine hmcd.trans_le (measureReal_mono fun ω ⟨hE, hω_in⟩ ↦ ⟨hω_in, ?_⟩)
  refine (?_ : randomMollifiedDev B Υlam lam Plam σ θ γ ω = h_c ω).trans_le hE
  rw [randomMollifiedDev_apply, l2UnifNorm_sub_comm]; dsimp only [h_c]
  refine l2UnifNorm_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [hFc_int_eq x, baseApprox_optRandomCoeff_eq_sampleAvgFun, sampleAvgFun_apply,
    sampleAvgFun_apply, show (∑ j : Fin R, importanceNeuron lam Plam σ θ γ (ω j) x) =
      ∑ j : Fin R, F_c (ω j) x from Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [F_c, c]; rw [clampParam_of_mem (hω_in j)]]

/-- High-probability McDiarmid bound on `randomMollifiedDev` under bounded oscillation of `σ` on
`insert 0 (feasibleInputSet Υlam B)`. -/
theorem one_sub_lt_prob_randomMollifiedDev_le_of_isBoundedOscOn {Dσ : ℝ}
    (hB : MeasurableSet B) (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hOsc : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υlam B)) Dσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ j : Fin R, |optRandomCoeff lam Plam θ γ ω j| ≤
          mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        randomMollifiedDev B Υlam lam Plam σ θ γ ω ≤
          (Dσ * mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * Real.sqrt R)) *
            (1 + |σ 0| / Dσ + (3 + 2 * (|σ 0| / Dσ)) *
              Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))} := by
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  have hDσ : 0 < Dσ := (isBoundedOscOn_iff.mp hOsc).1
  have hcore := one_sub_lt_prob_mem_and_randomMollifiedDev_le (θ := θ) (γ := γ) hB hlam hR hσ hP
    hpmin (M_act := |σ 0| + Dσ) (S_diff := Dσ) (S_0 := Dσ) hDσ.le hDσ.le
    (fun φ hφ x hx ↦ by
      have h := abs_shiftedAct_le_of_isBoundedOscOn hOsc (Set.mem_insert 0 _)
        (Set.mem_insert_of_mem 0 (inner_augInput_mem_feasibleInputSet hφ hx))
      rw [shiftedAct_def] at h; linarith [abs_sub_abs_le_abs_sub (σ ⟪φ, augInput x⟫_ℝ) (σ 0)])
    (fun φ₁ hφ₁ φ₂ hφ₂ ↦ l2UnifNorm_le_of_abs_le hB hDσ.le
      (((measurable_shiftedAct hσ).comp (continuous_const.inner continuous_augInput).measurable).sub
        ((measurable_shiftedAct hσ).comp
          (continuous_const.inner continuous_augInput).measurable)).aestronglyMeasurable
      fun x hx ↦ by
        rw [shiftedAct_sub_shiftedAct]
        exact (isBoundedOscOn_iff.mp hOsc).2 _
          (Set.mem_insert_of_mem 0 (inner_augInput_mem_feasibleInputSet hφ₁ hx)) _
          (Set.mem_insert_of_mem 0 (inner_augInput_mem_feasibleInputSet hφ₂ hx)))
    (fun φ hφ ↦ l2UnifNorm_le_of_abs_le hB hDσ.le
      ((measurable_shiftedAct hσ).comp
        (continuous_const.inner continuous_augInput).measurable).aestronglyMeasurable
      fun x hx ↦
        abs_shiftedAct_le_of_isBoundedOscOn hOsc (Set.mem_insert 0 _)
          (Set.mem_insert_of_mem 0 (inner_augInput_mem_feasibleInputSet hφ hx))) hν
  refine hcore.trans_le (measureReal_mono fun ω ⟨hω_in, hdev⟩ ↦
    ⟨fun j ↦ abs_optRandomCoeff_le hlam hR hpmin hP.2.2.1 (hω_in j), hdev.trans_eq ?_⟩)
  field_simp [hDσ.ne', hpmin.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR)).ne']; ring

/-- High-probability McDiarmid bound on `randomMollifiedDev` under Lipschitz activation growth of
`σ` on `insert 0 (feasibleInputSet Υlam B)`. -/
theorem one_sub_lt_prob_randomMollifiedDev_le_of_isLipschitzActOn {Lσ : ℝ}
    (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) (hΥlam_bd : Bornology.IsBounded Υlam)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hP : IsValidParamDensity Υlam Plam)
    (hpmin : 0 < densityMin Υlam Plam)
    (hLip : IsLipschitzActOn σ (insert 0 (feasibleInputSet Υlam B)) Lσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ j : Fin R, |optRandomCoeff lam Plam θ γ ω j| ≤
          mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        randomMollifiedDev B Υlam lam Plam σ θ γ ω ≤
          (Lσ * mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * Real.sqrt R)) *
            (paramNormMax Υlam * augInputL2Norm B + |σ 0| / Lσ +
              ((Metric.diam Υlam + 2 * paramNormMax Υlam) * augInputL2Norm B +
                2 * (|σ 0| / Lσ)) * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))} := by
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  have hLσ : 0 < Lσ := (isLipschitzActOn_iff.mp hLip).1
  obtain ⟨U_bd, hU_sub⟩ := (isBounded_feasibleInputSet hΥlam_bd hB_bd).subset_closedBall 0
  set U₀ := max 0 U_bd; have haug_lp := memLp_augInputNorm_uniformProb hB hB_bd
  have hEB0 := augInputL2Norm_nonneg B; have hγmax0 := paramNormMax_nonneg Υlam
  have hdiam0 : 0 ≤ Metric.diam Υlam := Metric.diam_nonneg
  have hcore := one_sub_lt_prob_mem_and_randomMollifiedDev_le (θ := θ) (γ := γ) hB hlam hR hσ hP
    hpmin (M_act := |σ 0| + Lσ * U₀) (S_diff := Lσ * Metric.diam Υlam * augInputL2Norm B)
    (S_0 := Lσ * paramNormMax Υlam * augInputL2Norm B) (by positivity) (by positivity)
    (fun φ hφ x hx ↦ by
      have hu_mem := inner_augInput_mem_feasibleInputSet hφ hx
      have hu_le : |⟪φ, augInput x⟫_ℝ| ≤ U₀ :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hu_mem :
          |⟪φ, augInput x⟫_ℝ| ≤ U_bd).trans (le_max_right 0 U_bd)
      have h := abs_shiftedAct_le_of_isLipschitzActOn hLip (Set.mem_insert 0 _)
        (Set.mem_insert_of_mem 0 hu_mem)
      rw [shiftedAct_def] at h
      linarith [h.trans (mul_le_mul_of_nonneg_left hu_le hLσ.le),
        abs_sub_abs_le_abs_sub (σ ⟪φ, augInput x⟫_ℝ) (σ 0)])
    (fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
      rw [augInputL2Norm_def]
      refine l2UnifNorm_le_mul_of_abs_le hB (by positivity)
        (((measurable_shiftedAct hσ).comp
            (continuous_const.inner continuous_augInput).measurable).sub
          ((measurable_shiftedAct hσ).comp
            (continuous_const.inner continuous_augInput).measurable)).aestronglyMeasurable
        haug_lp fun x hx ↦ ?_
      rw [shiftedAct_sub_shiftedAct, augInputNorm_apply, abs_of_nonneg (norm_nonneg (augInput x))]
      have h1 := (isLipschitzActOn_iff.mp hLip).2 _
        (Set.mem_insert_of_mem 0 (inner_augInput_mem_feasibleInputSet hφ₁ hx)) _
        (Set.mem_insert_of_mem 0 (inner_augInput_mem_feasibleInputSet hφ₂ hx))
      have h2 : |⟪φ₁, augInput x⟫_ℝ - ⟪φ₂, augInput x⟫_ℝ| ≤ Metric.diam Υlam * ‖augInput x‖ := by
        rw [← inner_sub_left]
        exact (abs_real_inner_le_norm (φ₁ - φ₂) (augInput x)).trans (mul_le_mul_of_nonneg_right
          (by simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hΥlam_bd hφ₁ hφ₂)
          (norm_nonneg (augInput x)))
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 hLσ.le)).trans_eq (by ring))
    (fun φ hφ ↦ by
      rw [augInputL2Norm_def]
      refine l2UnifNorm_le_mul_of_abs_le hB (by positivity)
        ((measurable_shiftedAct hσ).comp
          (continuous_const.inner continuous_augInput).measurable).aestronglyMeasurable
        haug_lp fun x hx ↦ ?_
      rw [augInputNorm_apply, abs_of_nonneg (norm_nonneg (augInput x))]
      have h1 := abs_shiftedAct_le_of_isLipschitzActOn hLip (Set.mem_insert 0 _)
        (Set.mem_insert_of_mem 0 (inner_augInput_mem_feasibleInputSet hφ hx))
      have h2 : |⟪φ, augInput x⟫_ℝ| ≤ paramNormMax Υlam * ‖augInput x‖ :=
        (abs_real_inner_le_norm φ (augInput x)).trans (mul_le_mul_of_nonneg_right
          (norm_le_paramNormMax_of_mem hΥlam_bd hφ) (norm_nonneg (augInput x)))
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 hLσ.le)).trans_eq (by ring)) hν
  refine hcore.trans_le (measureReal_mono fun ω ⟨hω_in, hdev⟩ ↦
    ⟨fun j ↦ abs_optRandomCoeff_le hlam hR hpmin hP.2.2.1 (hω_in j), hdev.trans_eq ?_⟩)
  field_simp [hLσ.ne', hpmin.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR)).ne']

end DeviationConcentration

end Papers.arxiv_2303_16251

end
