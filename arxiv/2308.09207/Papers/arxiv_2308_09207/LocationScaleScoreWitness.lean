module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09207.IntegrationByParts
public import Papers.arxiv_2308_09207.LocationScaleScore

import PaperLib.Data.Nat.DoubleFactorial
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Errata Counterexamples and Location–Scale Score Non-Vacuity Witness

Compiling counterexamples for `README.md#formalization-notes` and a joint non-vacuity witness for
Theorems 6–8
(`LocationScaleScore.lean`) from Harvey Klyne and Rajen D. Shah, *Average partial effect estimation
using double machine learning* (`main_aos.tex`).

## Main declarations

- `exists_estResidual_jacobian_ne_one`: compiling witness verifying that the un-Jacobian-weighted
  change-of-variables integrand (`main_aos.tex` lines 1721–1726) fails to integrate to `1`.
- `exists_apeEfficiencyVar_1d_sq_counterexample`: compiling Gaussian counterexample showing
  `Var[f'(X, Z)^2] ≠ Var[f'(X, Z)]` (`main_aos.tex` line 2502).
- `exists_locScale_score_witness`: joint non-vacuity witness on a two-parameter Gaussian
  location–scale family satisfying `known_family_score_rate`, `subgaussian_locScale_score_rate`,
  and (when specialized to `σ ≡ 1`) `location_only_score_rate`.

## Source correspondence

- `main_aos.tex`:
  - Appendix C (lines 1721–1726): `exists_estResidual_jacobian_ne_one`.
  - Appendix E.1 (`\label{sec:var_bound}`, line 2502):
    `exists_apeEfficiencyVar_1d_sq_counterexample`.
  - Section 4.2 & 4.3: `exists_locScale_score_witness`.

## Formalization Notes

1. `exists_estResidual_jacobian_ne_one` demonstrates that omitting the `(1 + u_σ(z))` Jacobian
   factor yields integral `1 / 2 ≠ 1` even for a standard normal residual with `u_m ≡ 0, u_σ ≡ 1`.
2. `exists_apeEfficiencyVar_1d_sq_counterexample` demonstrates that `Var[f'(X, Z) ^ 2] = 2 ≠ 1`
   in line 2502 of `main_aos.tex`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

private lemma locScale_sq_add_two_le_wit (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma isProbabilityMeasure_withDensity_wit {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hint_p : Integrable p volume := by
    by_contra h; rw [integral_undef h] at hint; exact zero_ne_one hint
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun x ↦ (hpos x).le), hint,
    ENNReal.ofReal_one]

/-- **Errata Counterexample 1 (Omitted Jacobian Factor, `main_aos.tex` lines 1721–1726)**:
for `p_e = gaussianPDFReal 0 1`, `u_m ≡ 0`, and constant `u_σ ≡ 1` (`1 + u_σ = 2 > 0`), the
un-Jacobian-weighted density candidate `t ↦ ∫ z, p_e ((1 + u_σ z) * t + u_m z) dP_Z` integrates to
`1 / 2 ≠ 1`, demonstrating why the Jacobian factor `1 + u_σ(z)` in `estResidualDensity` is essential
for `integral_estResidualDensity_eq_one` and `map_estResidual_eq_withDensity`. -/
theorem exists_estResidual_jacobian_ne_one :
    let p_e : ℝ → ℝ := gaussianPDFReal 0 1
    let P_Z : Measure Unit := Measure.dirac ()
    let u_m : Unit → ℝ := fun _ ↦ 0
    let u_σ : Unit → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P_Z ∧
      (∀ z, 0 < 1 + u_σ z) ∧
      (∫ t : ℝ, ∫ z : Unit, p_e ((1 + u_σ z) * t + u_m z) ∂P_Z) = 1 / 2 ∧
      (∫ t : ℝ, ∫ z : Unit, p_e ((1 + u_σ z) * t + u_m z) ∂P_Z) ≠ 1 ∧
      ∫ t : ℝ, estResidualDensity P_Z p_e u_m u_σ t = 1 := by
  intro p_e P_Z u_m u_σ
  refine ⟨inferInstance, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · have heq : (fun t : ℝ ↦ ∫ z : Unit, p_e ((1 + u_σ z) * t + u_m z) ∂P_Z) =
        fun t ↦ p_e (2 * t) := by
      ext t; simp [P_Z, u_m, u_σ]; norm_num
    rw [heq, Measure.integral_comp_mul_left p_e 2]
    have hint : ∫ x, p_e x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hint, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul, mul_one, inv_eq_one_div]
  · have heq : (fun t : ℝ ↦ ∫ z : Unit, p_e ((1 + u_σ z) * t + u_m z) ∂P_Z) =
        fun t ↦ p_e (2 * t) := by
      ext t; simp [P_Z, u_m, u_σ]; norm_num
    rw [heq, Measure.integral_comp_mul_left p_e 2]
    have hint : ∫ x, p_e x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hint, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul, mul_one]
    norm_num
  · exact integral_estResidualDensity_eq_one (measurable_gaussianPDFReal 0 1)
      (fun x ↦ (gaussianPDFReal_pos 0 1 x one_ne_zero).le)
      (integral_gaussianPDFReal_eq_one 0 one_ne_zero) measurable_const measurable_const
      (fun _ ↦ by norm_num)

/-- **Errata Counterexample 2 (Appendix E.1 `Var[f'(X, Z)^2]` Typo, `main_aos.tex` line 2502)**:
for `(Y, X, Z)` with `X ~ N(0, 1)`, `f(x, z) = x ^ 2 / 2`, `Y = f(X, Z)` (so `f'(X, Z) = X`),
we have `E_P[ψ(Y, X, Z) ^ 2] = Var[f'(X, Z); P] = 1`, whereas `Var[f'(X, Z) ^ 2; P] = 2 ≠ 1`. -/
theorem exists_apeEfficiencyVar_1d_sq_counterexample :
    let P : Measure (ℝ × ℝ × Unit) :=
      (gaussianReal 0 1).map (fun x : ℝ ↦ (x ^ 2 / 2, x, ()))
    let f : ℝ → Unit → ℝ := fun x _ ↦ x ^ 2 / 2
    let ρ : ℝ → Unit → ℝ := fun x _ ↦ -x
    let θ : ℝ := avgPartialEffect1D P f
    IsProbabilityMeasure P ∧
      ∫ ω, (apeInfluence1D f ρ θ ω) ^ 2 ∂P = 1 ∧
      Var[fun ω : ℝ × ℝ × Unit ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1; P] = 1 ∧
      Var[fun ω : ℝ × ℝ × Unit ↦ (deriv (fun u ↦ f u ω.2.2) ω.2.1) ^ 2; P] = 2 := by
  intro P f ρ θ
  let ψφ : ℝ → ℝ × ℝ × Unit := fun x ↦ (x ^ 2 / 2, x, ())
  have hφ_meas : Measurable ψφ :=
    ((measurable_id.pow_const 2).div_const 2).prodMk (measurable_id.prodMk measurable_const)
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by dsimp only [P]; rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hf_deriv (x : ℝ) (_z : Unit) : deriv (fun u ↦ f u _z) x = x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x := by
      have h0 := (hasDerivAt_pow 2 x).div_const 2
      exact h0.congr_deriv (by ring)
    exact h1.deriv
  have hθ0 : θ = 0 := by
    have hderiv_eq : (fun ω : ℝ × ℝ × Unit ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1) =
        fun ω ↦ ω.2.1 := funext fun ω ↦ hf_deriv ω.2.1 ω.2.2
    rw [show θ = avgPartialEffect1D P f from rfl, avgPartialEffect1D_def, hderiv_eq]
    dsimp only [P]
    rw [integral_map hφ_meas.aemeasurable measurable_snd.fst.aestronglyMeasurable]
    exact integral_id_gaussianReal
  have hψ_val (x : ℝ) : apeInfluence1D f ρ θ (ψφ x) = x := by
    rw [apeInfluence1D_apply]
    simp_rw [hf_deriv]
    simp [ψφ, f, ρ, hθ0]
  have hE1 : ∫ ω, (apeInfluence1D f ρ θ ω) ^ 2 ∂P = 1 := by
    have hm : Measurable (fun ω : ℝ × ℝ × Unit ↦ (apeInfluence1D f ρ θ ω) ^ 2) := by
      have heq : (fun ω : ℝ × ℝ × Unit ↦ (apeInfluence1D f ρ θ ω) ^ 2) =
          fun ω ↦ (ω.2.1 - (ω.1 - ω.2.1 ^ 2 / 2) * (-ω.2.1) - θ) ^ 2 := by
        ext ω
        rw [apeInfluence1D_apply]
        simp_rw [hf_deriv]
        simp [f, ρ]
      rw [heq]; fun_prop
    dsimp only [P]
    rw [integral_map hφ_meas.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hψ_val]
    have h2 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (m := 0) (v := 1) 1
    simpa using h2
  have hV1 : Var[fun ω : ℝ × ℝ × Unit ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1; P] = 1 := by
    simp_rw [hf_deriv]
    have hm : Measurable (fun ω : ℝ × ℝ × Unit ↦ ω.2.1) := measurable_snd.fst
    have heq_map : P.map (fun ω : ℝ × ℝ × Unit ↦ ω.2.1) = gaussianReal 0 1 := by
      dsimp only [P]
      rw [Measure.map_map hm hφ_meas]
      have hcomp : (fun ω : ℝ × ℝ × Unit ↦ ω.2.1) ∘ ψφ = id := funext fun _ ↦ rfl
      rw [hcomp, Measure.map_id]
    rw [← variance_id_map hm.aemeasurable, heq_map, variance_id_gaussianReal]
    norm_num
  have hV2 : Var[fun ω : ℝ × ℝ × Unit ↦ (deriv (fun u ↦ f u ω.2.2) ω.2.1) ^ 2; P] = 2 := by
    simp_rw [hf_deriv]
    have hm : Measurable (fun ω : ℝ × ℝ × Unit ↦ ω.2.1 ^ 2) := measurable_snd.fst.pow_const 2
    have hm4_full : Measurable (fun ω : ℝ × ℝ × Unit ↦ (ω.2.1 ^ 2) ^ 2) := hm.pow_const 2
    have hsq_mem : MemLp (fun ω : ℝ × ℝ × Unit ↦ ω.2.1 ^ 2) 2 P := by
      rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
      have hgauss4 : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (gaussianReal 0 1) := by
        have h0 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow
          (by norm_num : (4 : ℕ) ≠ 0)
        refine h0.congr (.of_forall fun x ↦ ?_)
        simp only [id_eq, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      change Integrable (fun x : ℝ × ℝ × Unit ↦ (x.2.1 ^ 2) ^ 2) ((gaussianReal 0 1).map ψφ)
      exact (integrable_map_measure hm4_full.aestronglyMeasurable hφ_meas.aemeasurable).mpr hgauss4
    rw [variance_eq_sub hsq_mem]
    have hmap4 : ∫ ω : ℝ × ℝ × Unit, (ω.2.1 ^ 2) ^ 2 ∂P = 3 := by
      change ∫ ω : ℝ × ℝ × Unit, (ω.2.1 ^ 2) ^ 2 ∂((gaussianReal 0 1).map ψφ) = 3
      rw [integral_map hφ_meas.aemeasurable hm4_full.aestronglyMeasurable]
      have h4 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (m := 0) (v := 1) 2
      simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h4
      have heq : (fun x : ℝ ↦ ((ψφ x).2.1 ^ 2) ^ 2) = fun x ↦ x ^ (2 * 2) :=
        funext fun x ↦ by dsimp [ψφ]; ring
      rw [heq, h4]
      norm_num [Nat.doubleFactorial]
    have hmap2 : ∫ ω : ℝ × ℝ × Unit, ω.2.1 ^ 2 ∂P = 1 := by
      change ∫ ω : ℝ × ℝ × Unit, ω.2.1 ^ 2 ∂((gaussianReal 0 1).map ψφ) = 1
      rw [integral_map hφ_meas.aemeasurable hm.aestronglyMeasurable]
      have h2 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (m := 0) (v := 1) 1
      simpa [ψφ] using h2
    simp only [Pi.pow_apply]
    rw [hmap4, hmap2]
    norm_num
  exact ⟨hP_prob, hE1, hV1, hV2⟩

/-- **Joint Non-Vacuity Witness for Theorems 6, 7, and 8 (`known_family_score_rate`,
`subgaussian_locScale_score_rate`, `location_only_score_rate`)**:
exhibits a genuine two-parameter family (`κ = Bool`) with standard Gaussian residual `p_e`
(`C_ρ = 1`, `C_ε = 1`), heterogeneous conditional mean `m_P p z = (if p then 2 else 1) * z`
and scale `σ_P p z = (if p then 2 else 1)` (bounded below by `1`), and decaying nuisance estimators
`mHat p n ω z`, `σHat p n ω z`, `ρHatEps p n ω e = -e + (n + 1)⁻¹`, verifying all hypotheses and
conclusions of Theorems 6 and 7, and of Theorem 8 in the `σ ≡ 1` location-only specialization. -/
theorem exists_locScale_score_witness :
    let P : Bool → Measure Unit := fun _ ↦ Measure.dirac ()
    let P_Z : Bool → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let p_e : ℝ → ℝ := gaussianPDFReal 0 1
    let μ_e : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    let m_P : Bool → ℝ → ℝ := fun p z ↦ (if p then 2 else 1) * z
    let σ_P : Bool → ℝ → ℝ := fun p _ ↦ if p then 2 else 1
    let mHat : Bool → ℕ → Unit → ℝ → ℝ := fun p n _ z ↦ m_P p z + ((n : ℝ) + 1)⁻¹
    let σHat : Bool → ℕ → Unit → ℝ → ℝ :=
      fun p n _ z ↦ σ_P p z * (1 + (20 * ((n : ℝ) + 1))⁻¹)
    let ρHatEps : Bool → ℕ → Unit → ℝ → ℝ := fun _ n _ e ↦ -e + ((n : ℝ) + 1)⁻¹
    m_P false 1 ≠ m_P true 1 ∧
      IsBigORateUniformENNReal P
        (fun p n ω ↦ locScaleCondErrorA_rho μ_e (P_Z p) (univariateScore p_e)
          (m_P p) (σ_P p) (mHat p n ω) (σHat p n ω) (univariateScore p_e))
        (fun p n ω ↦ locScaleCondErrorA_m (P_Z p) (m_P p) (σ_P p) (mHat p n ω) +
          locScaleCondErrorA_sigma (P_Z p) (σ_P p) (σHat p n ω)) ∧
      IsBigORateUniformENNReal P
        (fun p n ω ↦ locScaleCondErrorA_rho μ_e (P_Z p) (univariateScore p_e)
          (m_P p) (σ_P p) (mHat p n ω) (σHat p n ω) (ρHatEps p n ω))
        (fun p n ω ↦ locScaleCondErrorA_m (P_Z p) (m_P p) (σ_P p) (mHat p n ω) +
          locScaleCondErrorA_sigma (P_Z p) (σ_P p) (σHat p n ω) +
          locScaleCondErrorA_epsHat μ_e (P_Z p) p_e
            (m_P p) (σ_P p) (mHat p n ω) (σHat p n ω) (ρHatEps p n ω)) ∧
      IsBigORateUniformENNReal P
        (fun p n ω ↦ locScaleCondErrorA_rho μ_e (P_Z p) (univariateScore p_e)
          (m_P p) (fun _ ↦ 1) (mHat p n ω) (fun _ ↦ 1) (ρHatEps p n ω))
        (fun p n ω ↦ locScaleCondErrorA_m (P_Z p) (m_P p) (fun _ ↦ 1) (mHat p n ω) +
          locScaleCondErrorA_epsHat μ_e (P_Z p) p_e
            (m_P p) (fun _ ↦ 1) (mHat p n ω) (fun _ ↦ 1) (ρHatEps p n ω)) := by
  intro P P_Z p_e μ_e m_P σ_P mHat σHat ρHatEps
  have hhp := exists_nontrivial_lipschitz_univariateScore_witness
  have hμe_eq : μ_e = gaussianReal 0 1 := by
    dsimp only [μ_e, p_e]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_wit hhp.2.2.1 hhp.2.2.2.1
  have hsub_e : HasSubgaussianMGF (id : ℝ → ℝ) ⟨1 ^ 2, sq_nonneg 1⟩ μ_e := by
    have h1 : (⟨1 ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by ext; norm_num
    have hneg : HasSubgaussianMGF (fun x : ℝ ↦ -x) 1 (gaussianReal 0 1) := by
      have hsc : univariateScore p_e = fun x : ℝ ↦ -x :=
        funext univariateScore_gaussianPDFReal_zero_one
      have h0 := hhp.2.2.2.2.2.2.1
      change HasSubgaussianMGF (univariateScore p_e) 1 (gaussianReal 0 1) at h0
      rwa [hsc] at h0
    have hpos_id : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
      have hneg_neg := hneg.neg
      have heq : (-fun x : ℝ ↦ -x) = (id : ℝ → ℝ) := funext fun x ↦ neg_neg x
      rwa [heq] at hneg_neg
    rw [h1, hμe_eq]
    exact hpos_id
  have hε_sq : Integrable (fun e : ℝ ↦ e ^ 2) μ_e := by
    rw [hμe_eq]
    exact (memLp_id_gaussianReal 2).integrable_sq
  have hρ_sq : Integrable (fun e : ℝ ↦ univariateScore p_e e ^ 2) μ_e := by
    simp_rw [show univariateScore p_e = fun e ↦ -e from
      funext univariateScore_gaussianPDFReal_zero_one, neg_sq]
    exact hε_sq
  have he8_int : Integrable (fun t : ℝ ↦ t ^ 8) μ_e := by
    rw [hμe_eq]
    have h0 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 8 (by simp)).integrable_norm_pow
      (by norm_num : (8 : ℕ) ≠ 0)
    refine h0.congr (.of_forall fun t ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs]
  have he8_le : ∫ t : ℝ, t ^ 8 ∂μ_e ≤ (2 : ℝ) ^ 8 := by
    rw [hμe_eq]
    have h0 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (m := 0) (v := 1) 4
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h0
    rw [show (8 : ℕ) = 2 * 4 by rfl, h0]
    norm_num [Nat.doubleFactorial]
  have hσ_ge (p : Bool) (z : ℝ) : (1 : ℝ) ≤ σ_P p z := by
    cases p <;> simp [σ_P]
  have hhatσ_pos (p : Bool) (n : ℕ) (ω : Unit) (z : ℝ) : 0 < σHat p n ω z := by
    have h1 : (0 : ℝ) < σ_P p z := lt_of_lt_of_le zero_lt_one (hσ_ge p z)
    have h2 : (0 : ℝ) < 1 + (20 * ((n : ℝ) + 1))⁻¹ := by positivity
    exact mul_pos h1 h2
  have hmP (p : Bool) : Measurable (m_P p) := measurable_const.mul measurable_id
  have hσP (p : Bool) : Measurable (σ_P p) := measurable_const
  have hmHat (p : Bool) (n : ℕ) (ω : Unit) : Measurable (mHat p n ω) :=
    (hmP p).add measurable_const
  have hσHat (p : Bool) (n : ℕ) (ω : Unit) : Measurable (σHat p n ω) := by
    change Measurable (fun z : ℝ ↦ σ_P p z * (1 + (20 * ((n : ℝ) + 1))⁻¹))
    exact (hσP p).mul measurable_const
  have hρHat (p : Bool) (n : ℕ) (ω : Unit) : Measurable (ρHatEps p n ω) :=
    measurable_id.neg.add measurable_const
  have hum_bdd (p : Bool) (n : ℕ) (ω : Unit) (z : ℝ) :
      |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z| ≤ 1 := by
    have hσ1 := hσ_ge p z
    rw [locScaleRelMeanErr_apply, show mHat p n ω z - m_P p z = ((n : ℝ) + 1)⁻¹ by
      simp [mHat], abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹),
      abs_of_pos (lt_of_lt_of_le zero_lt_one hσ1)]
    exact div_le_one_of_le₀ (by
      calc ((n : ℝ) + 1)⁻¹ ≤ 1⁻¹ := inv_anti₀ zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
        _ = 1 := inv_one
        _ ≤ σ_P p z := hσ1) (by linarith)
  have huσ_bdd (p : Bool) (n : ℕ) (ω : Unit) (z : ℝ) :
      |locScaleRelScaleErr (σ_P p) (σHat p n ω) z| ≤ (18 * Real.sqrt 1 * 1)⁻¹ := by
    have hσ_pos : 0 < σ_P p z := lt_of_lt_of_le zero_lt_one (hσ_ge p z)
    have heq : locScaleRelScaleErr (σ_P p) (σHat p n ω) z = (20 * ((n : ℝ) + 1))⁻¹ := by
      rw [locScaleRelScaleErr_apply]
      dsimp only [σHat]
      field_simp [hσ_pos.ne']
      ring
    rw [heq, abs_of_pos (by positivity), Real.sqrt_one, mul_one, mul_one]
    exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hAm_fin (p : Bool) (n : ℕ) (ω : Unit) :
      locScaleCondErrorA_m (P_Z p) (m_P p) (σ_P p) (mHat p n ω) ≠ ⊤ := by
    rw [locScaleCondErrorA_m_def]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ z, ENNReal.ofReal (locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z ^ 2) ∂(P_Z p)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(P_Z p) := lintegral_mono fun z ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by
            have h1 := hum_bdd p n ω z
            rw [← sq_abs]
            nlinarith [abs_nonneg (locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z)])
      _ = 1 := by simp
  have hAm1_fin (p : Bool) (n : ℕ) (ω : Unit) :
      locScaleCondErrorA_m (P_Z p) (m_P p) (fun _ ↦ 1) (mHat p n ω) ≠ ⊤ := by
    rw [locScaleCondErrorA_m_def]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ z, ENNReal.ofReal
          (locScaleRelMeanErr (m_P p) (fun _ ↦ 1) (mHat p n ω) z ^ 2) ∂(P_Z p)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(P_Z p) := lintegral_mono fun z ↦ by
          rw [← ENNReal.ofReal_one]
          simp only [locScaleRelMeanErr_apply, mHat, add_sub_cancel_left, div_one]
          exact ENNReal.ofReal_le_ofReal (by
            have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
              (inv_anti₀ zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq inv_one
            nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])
      _ = 1 := by simp
  have hAσ_fin (p : Bool) (n : ℕ) (ω : Unit) :
      locScaleCondErrorA_sigma (P_Z p) (σ_P p) (σHat p n ω) ≠ ⊤ := by
    rw [locScaleCondErrorA_sigma_def]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ z, ENNReal.ofReal (locScaleRelScaleErr (σ_P p) (σHat p n ω) z ^ 2) ∂(P_Z p)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(P_Z p) := lintegral_mono fun z ↦ by
          rw [← ENNReal.ofReal_one]
          have h1 := (huσ_bdd p n ω z).trans (by norm_num : (18 * Real.sqrt 1 * 1)⁻¹ ≤ 1)
          rw [← sq_abs]
          exact ENNReal.ofReal_le_ofReal (by
            nlinarith [abs_nonneg (locScaleRelScaleErr (σ_P p) (σHat p n ω) z)])
      _ = 1 := by simp
  have hAeps_fin_gen (s_P : Bool → ℝ → ℝ) (sHat : Bool → ℕ → Unit → ℝ → ℝ)
      (hs_ge : ∀ p z, 1 ≤ s_P p z)
      (hs_bdd : ∀ p n ω z, |locScaleRelScaleErr (s_P p) (sHat p n ω) z| ≤ 1 / 18)
      (hm_s : ∀ p, Measurable (s_P p)) (hm_shat : ∀ p n ω, Measurable (sHat p n ω))
      (p : Bool) (n : ℕ) (ω : Unit) :
      locScaleCondErrorA_epsHat μ_e (P_Z p) p_e (m_P p) (s_P p) (mHat p n ω) (sHat p n ω)
        (ρHatEps p n ω) ≠ ⊤ := by
    set u_m := locScaleRelMeanErr (m_P p) (s_P p) (mHat p n ω)
    set u_σ := locScaleRelScaleErr (s_P p) (sHat p n ω)
    set ρ_hat := estResidualScore (P_Z p) p_e u_m u_σ
    have hum_meas : Measurable u_m := by
      have heq : u_m = (mHat p n ω - m_P p) / s_P p := by
        ext z; exact locScaleRelMeanErr_apply _ _ _ _
      rw [heq]
      exact ((hmHat p n ω).sub (hmP p)).div (hm_s p)
    have huσ_meas : Measurable u_σ := by
      have heq : u_σ = (sHat p n ω - s_P p) / s_P p := by
        ext z; exact locScaleRelScaleErr_apply _ _ _
      rw [heq]
      exact ((hm_shat p n ω).sub (hm_s p)).div (hm_s p)
    have hum_z (z : ℝ) : |u_m z| ≤ 1 := by
      rw [show u_m z = ((n : ℝ) + 1)⁻¹ / s_P p z by simp [u_m, locScaleRelMeanErr_apply, mHat],
        abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹),
        abs_of_pos (lt_of_lt_of_le zero_lt_one (hs_ge p z))]
      exact div_le_one_of_le₀ (by
        calc ((n : ℝ) + 1)⁻¹ ≤ 1⁻¹ :=
              inv_anti₀ zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
          _ = 1 := inv_one
          _ ≤ s_P p z := hs_ge p z) (by linarith [hs_ge p z])
    have hp_bdd : ∀ x, |p_e x| ≤ 2 * Real.sqrt (2 * 1) := fun x ↦ by
      rw [abs_of_pos (hhp.2.2.1 x)]
      exact le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hhp.1 hhp.2.1 hhp.2.2.1
        hhp.2.2.2.1 hhp.2.2.2.2.2.1 x
    have hrho_hat_diff : Differentiable ℝ ρ_hat :=
      differentiable_estResidualScore hhp.1 hhp.2.1 hhp.2.2.1 hp_bdd
        (abs_deriv_le_of_abs_deriv_univariateScore_le hhp.1 hhp.2.1 hhp.2.2.1
          hhp.2.2.2.1 hhp.2.2.2.2.2.1)
        (abs_deriv_deriv_le_of_abs_deriv_univariateScore_le hhp.1 hhp.2.1 hhp.2.2.1
          hhp.2.2.2.1 hhp.2.2.2.2.2.1)
        hum_meas huσ_meas (hs_bdd p n ω) (by norm_num)
    have hT : Measurable (fun ez : ℝ × ℝ ↦ (ez.1 - u_m ez.2) / (1 + u_σ ez.2)) :=
      (measurable_fst.sub (hum_meas.comp measurable_snd)).div
        (measurable_const.add (huσ_meas.comp measurable_snd))
    have happrox := estResidualScore_approx_sq_le (μZ := P_Z p) hhp.1 hhp.2.1 hhp.2.2.1
      hhp.2.2.2.1 hhp.2.2.2.2.2.1 (C_ε := 1) zero_lt_one hsub_e hum_meas huσ_meas hum_z
      (hs_bdd p n ω) (by norm_num : Real.sqrt 1 * (1 / 18) * 1 ≤ 1 / 18)
    have hshift := estResidualScore_shift_sq_le (μZ := P_Z p) hhp.1 hhp.2.1 hhp.2.2.1
      hhp.2.2.2.1 hhp.2.2.2.2.2.1 (C_ε := 2) zero_le_two he8_int he8_le hum_meas huσ_meas
      hum_z (hs_bdd p n ω) (by norm_num)
    have h1_int : Integrable (fun ez : ℝ × ℝ ↦
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) - ρ_hat ez.1) ^ 2) (μ_e.prod (P_Z p)) :=
      hshift.1.congr (.of_forall fun ez ↦ by dsimp only; ring)
    have h2_int : Integrable (fun ez : ℝ × ℝ ↦
        (ρ_hat ez.1 - univariateScore p_e ez.1) ^ 2) (μ_e.prod (P_Z p)) := by
      dsimp only [μ_e, p_e, ρ_hat]
      have h1 := happrox.1.congr (.of_forall fun e ↦ show
        (univariateScore (gaussianPDFReal 0 1) e -
          estResidualScore (P_Z p) (gaussianPDFReal 0 1) u_m u_σ e) ^ 2 =
        (estResidualScore (P_Z p) (gaussianPDFReal 0 1) u_m u_σ e -
          univariateScore (gaussianPDFReal 0 1) e) ^ 2 from sub_sq_comm _ _)
      exact h1.comp_fst (P_Z p)
    have h3_maj : Integrable (fun ez : ℝ × ℝ ↦
        3 * (ez.1 ^ 2 + ((18 / 17 : ℝ) ^ 2 * (2 * ez.1 ^ 2 + 2)) + 1)) (μ_e.prod (P_Z p)) :=
      (((hε_sq.comp_fst (P_Z p)).add (((hε_sq.comp_fst (P_Z p)).const_mul 2 |>.add
        (integrable_const 2)).const_mul ((18 / 17 : ℝ) ^ 2))).add (integrable_const 1)).const_mul 3
    have h3_meas : Measurable (fun ez : ℝ × ℝ ↦
        (univariateScore p_e ez.1 - ρHatEps p n ω ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) :=
      (((continuous_univariateScore hhp.1 hhp.2.1 hhp.2.2.1).measurable.comp measurable_fst).sub
        ((hρHat p n ω).comp hT)).pow_const 2
    have h3_int : Integrable (fun ez : ℝ × ℝ ↦
        (univariateScore p_e ez.1 - ρHatEps p n ω ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2)
        (μ_e.prod (P_Z p)) := by
      refine h3_maj.mono' h3_meas.aestronglyMeasurable (.of_forall fun ez ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), univariateScore_gaussianPDFReal_zero_one]
      have heHat_sq : ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) ^ 2 ≤
          (18 / 17 : ℝ) ^ 2 * (2 * ez.1 ^ 2 + 2) := by
        have hu1 : (17 / 18 : ℝ) ≤ 1 + u_σ ez.2 := by
          linarith [neg_le_of_abs_le (hs_bdd p n ω ez.2)]
        have hum1 : u_m ez.2 ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [hum_z ez.2, abs_nonneg (u_m ez.2)]
        have hnum : (ez.1 - u_m ez.2) ^ 2 ≤ 2 * ez.1 ^ 2 + 2 := by
          nlinarith [sq_nonneg (ez.1 + u_m ez.2)]
        rw [div_pow]
        calc (ez.1 - u_m ez.2) ^ 2 / (1 + u_σ ez.2) ^ 2
            ≤ (2 * ez.1 ^ 2 + 2) / (17 / 18 : ℝ) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by norm_num) (pow_le_pow_left₀ (by norm_num) hu1 2)
          _ = (18 / 17 : ℝ) ^ 2 * (2 * ez.1 ^ 2 + 2) := by ring
      have hinv_sq : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          (inv_anti₀ zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq inv_one
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]
      have hsplit : -ez.1 - ρHatEps p n ω ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) =
          -ez.1 + (ez.1 - u_m ez.2) / (1 + u_σ ez.2) + (-((n : ℝ) + 1)⁻¹) := by
        dsimp only [ρHatEps]; ring
      rw [hsplit]
      exact (locScale_sq_add_two_le_wit _ _ _).trans (by nlinarith)
    have htot_meas : Measurable (fun ez : ℝ × ℝ ↦
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps p n ω ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) :=
      ((hrho_hat_diff.continuous.measurable.comp hT).sub ((hρHat p n ω).comp hT)).pow_const 2
    have htot_int : Integrable (fun ez : ℝ × ℝ ↦
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps p n ω ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod (P_Z p)) := by
      refine (((h1_int.add h2_int).add h3_int).const_mul 3).mono' htot_meas.aestronglyMeasurable
        (.of_forall fun ez ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsplit : ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
            ρHatEps p n ω ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) =
          (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) - ρ_hat ez.1) +
            (ρ_hat ez.1 - univariateScore p_e ez.1) +
            (univariateScore p_e ez.1 - ρHatEps p n ω ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) := by
        ring
      rw [hsplit]
      exact locScale_sq_add_two_le_wit _ _ _
    rw [locScaleCondErrorA_epsHat_def]
    have hfin := htot_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)] at hfin
    exact hfin.ne
  have hσ_ratio_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : ℝ, ENNReal.ofReal (σ_P p z / σHat p n ω z)) := by
    rw [isBigOUniformENNReal_iff]
    intro ε hε
    refine ⟨2, by norm_num, 0, fun n _ p ↦ ?_⟩
    have hempty : {ω : Unit | ENNReal.ofReal 2 <
        ⨆ z : ℝ, ENNReal.ofReal (σ_P p z / σHat p n ω z)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup_le fun z ↦ ENNReal.ofReal_le_ofReal ?_
      have hσ_pos : 0 < σ_P p z := lt_of_lt_of_le zero_lt_one (hσ_ge p z)
      have heq : σ_P p z / σHat p n ω z = (1 + (20 * ((n : ℝ) + 1))⁻¹)⁻¹ := by
        dsimp only [σHat]; field_simp [hσ_pos.ne']
      rw [heq]
      have hnonneg : (0 : ℝ) ≤ (20 * ((n : ℝ) + 1))⁻¹ := by positivity
      exact (inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num)
    rw [hempty, measureReal_empty]; exact hε
  have hum_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : ℝ, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|) := by
    rw [isBigOUniformENNReal_iff]
    intro ε hε
    refine ⟨2, by norm_num, 0, fun n _ p ↦ ?_⟩
    have hempty : {ω : Unit | ENNReal.ofReal 2 <
        ⨆ z : ℝ, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal ((hum_bdd p n ω z).trans (by norm_num))
    rw [hempty, measureReal_empty]; exact hε
  have hum1_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : ℝ, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (fun _ ↦ 1) (mHat p n ω) z|) := by
    rw [isBigOUniformENNReal_iff]
    intro ε hε
    refine ⟨2, by norm_num, 0, fun n _ p ↦ ?_⟩
    have hempty : {ω : Unit | ENNReal.ofReal 2 <
        ⨆ z : ℝ, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (fun _ ↦ 1) (mHat p n ω) z|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup_le fun z ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [locScaleRelMeanErr_apply, mHat, add_sub_cancel_left, div_one]
      rw [abs_of_pos (by positivity)]
      exact (inv_anti₀ zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by norm_num)
    rw [hempty, measureReal_empty]; exact hε
  have huσ_small : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : Bool,
      (P p).real {ω | ENNReal.ofReal (18 * Real.sqrt 1 * 1)⁻¹ <
        ⨆ z : ℝ, ENNReal.ofReal |locScaleRelScaleErr (σ_P p) (σHat p n ω) z|} < δ := by
    intro δ hδ
    refine ⟨0, fun n _ p ↦ ?_⟩
    have hempty : {ω : Unit | ENNReal.ofReal (18 * Real.sqrt 1 * 1)⁻¹ <
        ⨆ z : ℝ, ENNReal.ofReal |locScaleRelScaleErr (σ_P p) (σHat p n ω) z|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (huσ_bdd p n ω z)
    rw [hempty, measureReal_empty]; exact hδ
  have h6 := known_family_score_rate hhp.1 hhp.2.1 hhp.2.2.1 hhp.2.2.2.1 hhp.2.2.2.2.2.1
    hρ_sq hε_sq (c_σ := (1 : ℝ)) zero_lt_one hσ_ge hmP hσP hmHat hσHat hhatσ_pos
    hAm_fin hAσ_fin hσ_ratio_O hum_O
  have h7 := subgaussian_locScale_score_rate (fun _ ↦ hhp.1) (fun _ ↦ hhp.2.1)
    (fun _ ↦ hhp.2.2.1) (fun _ ↦ hhp.2.2.2.1) zero_lt_one
    (fun _ ↦ hhp.2.2.2.2.2.1) (C_ε := 1) zero_lt_one (fun _ ↦ hsub_e) (c_σ := (1 : ℝ))
    zero_lt_one hσ_ge hmP hσP hmHat hσHat hρHat hhatσ_pos hAm_fin hAσ_fin
    (hAeps_fin_gen σ_P σHat hσ_ge (fun p n ω z ↦ (huσ_bdd p n ω z).trans (by norm_num)) hσP hσHat)
    hσ_ratio_O hum_O huσ_small
  have h8 := location_only_score_rate (fun _ ↦ hhp.1) (fun _ ↦ hhp.2.1)
    (fun _ ↦ hhp.2.2.1) (fun _ ↦ hhp.2.2.2.1) zero_lt_one (fun _ ↦ hhp.2.2.2.2.2.1)
    hmP hmHat hρHat hAm1_fin
    (hAeps_fin_gen (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (fun _ _ ↦ le_rfl)
      (fun _ _ _ _ ↦ by simp) (fun _ ↦ measurable_const) (fun _ _ _ ↦ measurable_const))
    hum1_O
  refine ⟨by simp [m_P], h6, h7, h8⟩

end Papers.arxiv_2308_09207
