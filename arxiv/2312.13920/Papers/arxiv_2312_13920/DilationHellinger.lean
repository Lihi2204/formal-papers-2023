module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.Defs
public import Papers.arxiv_2312_13920.DilationAutocorr
public import Papers.arxiv_2312_13920.Kakutani
public import Papers.arxiv_2312_13920.ProductMeasures
public import Papers.arxiv_2312_13920.ShiftOrthogonality

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dilation Hellinger Function, `RCLike` Scaling, and `lp` Product-Measure Bridges

Formalizes the dilation Hellinger correlation $\Psi$, Fact `Psi`, Fact `F1prime`, the `RCLike`
cluster-point scaling theorem of Section 6.4, $\ell_p$ absolutely continuous invariant product
bridges, and the symmetric dilation self-correlation $\Theta$ (including Section 5.4 Remark 1) of
Grivaux, Matheron, and Menet (*arXiv:2312.13920v1*) under standard Lean axioms.

## Main declarations

- `dilationHellinger`, `dilationHellinger_eq_hellingerAffinity`,
  `hellingerAffinity_shiftInvariantFactor_eq_dilationHellinger` (Fact `Psi`),
  `dilationHellinger_nonneg`, `dilationHellinger_le_one`, `dilationHellinger_eq_one_iff_map_eq`,
  `dilationHellinger_eq_one_iff_ae_eq`, `continuousOn_dilationHellinger`: dilation Hellinger
  function $\Psi$ over `RCLike 𝕜`.
- `exists_ne_zero_scaling_of_areSimilarCLM_of_not_mutuallySingular`,
  `exists_ne_zero_scaling_of_not_mutuallySingular_lp_ac`: cluster-point scaling theorem over
  `RCLike 𝕜` (used for Corollary `bien2`).
- `eq_of_ae_eq_mul_comp_mul_real`, `eq_of_dilationHellinger_eq_one_real`: Fact `F1prime`
  uniqueness on $(0, \infty)$.
- `shiftInvariantProduct_of_isProductMeasureOnLp`, `map_apply_eq_shiftInvariantFactor`,
  `forall_map_apply_absolutelyContinuous_volume_iff`,
  `mutuallySingular_lp_iff_shiftInvariantProduct`, `measure_coordZeroKer_eq_zero_of_ac`,
  `areSimilarCLM_of_not_mutuallySingular_ac`, `exists_nonneg_measurable_withDensity_of_ac`:
  $\ell_p$ invariant product measure bridges.
- `dilationSelfHellinger`, `dilationSelfHellinger_one_div`, `deriv_dilationSelfHellinger_one`,
  `dilationSelfHellinger_pos_of_ae_pos_Ioo`, `dilationSelfHellinger_pos_of_ae_pos`:
  dilation self-correlation $\Theta$, Remark 1, and positivity criteria near $0$.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`), Section 5.4 Fact `Psi` (lines 1003–1018), Fact `F1prime` (lines
1035–1049), $\Theta$-identities and Remark 1 (lines 1057–1086, 1123–1126), and the `RCLike`
scaling step in Section 6.4 (line 1472).
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2312_13920

/-! ### 1. Dilation Hellinger Function, Fact `Psi`, Fact `F1prime`, and `RCLike` Scaling -/

/-- The dilation Hellinger function
$\Psi(\lambda) = \|\lambda\|^{\dim_{\mathbb{R}} \mathbb{K} / 2} \int_{\mathbb{K}} f(\lambda t)
g(t)\,dt$ over an `RCLike` scalar field $\mathbb{K}$. -/
@[expose] def dilationHellinger {𝕜 : Type*} [RCLike 𝕜] (f g : 𝕜 → ℝ) (lam : 𝕜) : ℝ :=
  ‖lam‖ ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) * ∫ t : 𝕜, f (lam * t) * g t

/-- Unfolding formula for `dilationHellinger`. -/
theorem dilationHellinger_def {𝕜 : Type*} [RCLike 𝕜] (f g : 𝕜 → ℝ) (lam : 𝕜) :
    dilationHellinger f g lam =
      ‖lam‖ ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) * ∫ t : 𝕜, f (lam * t) * g t := rfl

/-- Real specialization of `dilationHellinger` for $\lambda \ge 0$. -/
theorem dilationHellinger_real_of_nonneg (f g : ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    dilationHellinger f g lam = √lam * ∫ t : ℝ, f (lam * t) * g t := by
  rw [dilationHellinger_def, Module.finrank_self, Nat.cast_one, Real.norm_of_nonneg hlam,
    Real.sqrt_eq_rpow]

/-- Real specialization of `dilationHellinger` for $\lambda > 0$. -/
theorem dilationHellinger_real_of_pos (f g : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    dilationHellinger f g lam = √lam * ∫ t : ℝ, f (lam * t) * g t :=
  dilationHellinger_real_of_nonneg f g hlam.le

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (h1 : ∫ t, p t ∂μ = 1) : Integrable p μ := by
  by_contra h; exact one_ne_zero (h1.symm.trans (integral_undef h))

private lemma isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → ℝ} (hp_nn : ∀ t, 0 ≤ p t) (hp_one : ∫ t, p t ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun t ↦ ENNReal.ofReal (p t))) := ⟨by
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hp_one)
      (Eventually.of_forall hp_nn), hp_one, ENNReal.ofReal_one]⟩

private lemma integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (μ.withDensity (fun t ↦ ENNReal.ofReal (p t)))] :
    Integrable p μ ∧ ∫ t, p t ∂μ = 1 := by
  have hlint : ∫⁻ t, ENNReal.ofReal (p t) ∂μ = 1 := by
    simpa [withDensity_apply _ .univ] using
      (measure_univ : μ.withDensity (fun t ↦ ENNReal.ofReal (p t)) univ = 1)
  refine ⟨⟨hp_meas.aestronglyMeasurable, ?_⟩, ?_⟩
  · refine (lintegral_congr fun t ↦ ?_).trans_lt (hlint ▸ ENNReal.one_lt_top)
    rw [← ofReal_norm, Real.norm_of_nonneg (hp_nn t)]
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nn)
      hp_meas.aestronglyMeasurable, hlint, ENNReal.toReal_one]

private lemma memLp_two_sqrt_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (hp_nn : ∀ t, 0 ≤ p t) (hp_int : Integrable p μ) :
    MemLp (fun t ↦ √(p t)) 2 μ :=
  (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hp_int.aestronglyMeasurable)).mpr
    (hp_int.congr (Eventually.of_forall fun t ↦ (Real.sq_sqrt (hp_nn t)).symm))

private lemma integral_comp_mul_left_rclike {𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0)
    (h : 𝕜 → ℝ) :
    (∫ t : 𝕜, h (c * t)) = (‖c‖ ^ Module.finrank ℝ 𝕜)⁻¹ * ∫ s : 𝕜, h s := by
  let e : 𝕜 ≃ᵐ 𝕜 := (Homeomorph.mulLeft₀ c hc).toMeasurableEquiv
  have heq : (∫ t : 𝕜, h (c * t)) = ∫ s : 𝕜, h s ∂((volume : Measure 𝕜).map e) :=
    (MeasureTheory.integral_map_equiv e h).symm
  rw [heq, show (⇑e : 𝕜 → 𝕜) = (c • ·) from rfl, map_smul_volume_rclike hc, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma integrable_comp_mul_left_rclike {𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0)
    {p : 𝕜 → ℝ} (hp : Integrable p volume) : Integrable (fun t : 𝕜 ↦ p (c * t)) volume := by
  let e : 𝕜 ≃ᵐ 𝕜 := (Homeomorph.mulLeft₀ c hc).toMeasurableEquiv
  change Integrable (p ∘ e) volume
  rw [← e.measurableEmbedding.integrable_map_iff, show (⇑e : 𝕜 → 𝕜) = (c • ·) from rfl,
    map_smul_volume_rclike hc]
  exact hp.smul_measure ENNReal.ofReal_ne_top

private lemma map_inv_mul_withDensity_ofReal {𝕜 : Type*} [RCLike 𝕜] {lam : 𝕜} (hlam : lam ≠ 0)
    {p : 𝕜 → ℝ} (hp_meas : Measurable p) :
    ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p t))).map (fun t ↦ lam⁻¹ * t) =
      (volume : Measure 𝕜).withDensity
        (fun t ↦ ENNReal.ofReal (‖lam‖ ^ Module.finrank ℝ 𝕜 * p (lam * t))) := by
  have h1 := shiftInvariantFactor_withDensity (w := fun _ : ℕ ↦ lam) (fun _ ↦ hlam)
    hp_meas.ennreal_ofReal 1
  rw [shiftInvariantFactor_def, weightProd_succ, weightProd_zero, one_mul] at h1
  exact h1.trans (withDensity_congr_ae (Eventually.of_forall fun _ ↦
    (ENNReal.ofReal_mul (by positivity)).symm))

private lemma hellingerAffinity_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {ξ : Measure α} [SigmaFinite ξ] {p q : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ t, 0 ≤ p t) (hp_int : Integrable p ξ)
    (hq_meas : Measurable q) (hq_nn : ∀ t, 0 ≤ q t) (hq_int : Integrable q ξ) :
    hellingerAffinity (ξ.withDensity (fun t ↦ ENNReal.ofReal (p t)))
        (ξ.withDensity (fun t ↦ ENNReal.ofReal (q t))) = ∫ t, √(p t) * √(q t) ∂ξ := by
  have _ : IsFiniteMeasure (ξ.withDensity (fun t ↦ ENNReal.ofReal (p t))) :=
    isFiniteMeasure_withDensity_ofReal hp_int.2
  have _ : IsFiniteMeasure (ξ.withDensity (fun t ↦ ENNReal.ofReal (q t))) :=
    isFiniteMeasure_withDensity_ofReal hq_int.2
  rw [hellingerAffinity_eq_integral_of_ac (withDensity_absolutelyContinuous ξ _)
    (withDensity_absolutelyContinuous ξ _)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ ξ hp_meas.ennreal_ofReal.aemeasurable,
    Measure.rnDeriv_withDensity₀ ξ hq_meas.ennreal_ofReal.aemeasurable] with t hpt hqt
  rw [hpt, hqt, ENNReal.toReal_ofReal (hp_nn t), ENNReal.toReal_ofReal (hq_nn t),
    Real.sqrt_mul (hp_nn t)]

private lemma withDensity_ofReal_eq_iff_ae_eq {α : Type*} [MeasurableSpace α]
    {ξ : Measure α} [SigmaFinite ξ] {p q : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ t, 0 ≤ p t)
    (hq_meas : Measurable q) (hq_nn : ∀ t, 0 ≤ q t) :
    ξ.withDensity (fun t ↦ ENNReal.ofReal (p t)) =
      ξ.withDensity (fun t ↦ ENNReal.ofReal (q t)) ↔ p =ᵐ[ξ] q := by
  refine ⟨fun heq ↦ ?_, fun hae ↦
    withDensity_congr_ae (hae.mono fun _ ht ↦ congrArg ENNReal.ofReal ht)⟩
  have hrn : (ξ.withDensity (fun t ↦ ENNReal.ofReal (p t))).rnDeriv ξ =
      (ξ.withDensity (fun t ↦ ENNReal.ofReal (q t))).rnDeriv ξ := by rw [heq]
  filter_upwards [Measure.rnDeriv_withDensity₀ ξ hp_meas.ennreal_ofReal.aemeasurable,
    Measure.rnDeriv_withDensity₀ ξ hq_meas.ennreal_ofReal.aemeasurable] with t hpt hqt
  have htr := congrArg ENNReal.toReal (hpt.symm.trans ((congrFun hrn t).trans hqt))
  rwa [ENNReal.toReal_ofReal (hp_nn t), ENNReal.toReal_ofReal (hq_nn t)] at htr

private lemma sqrt_pow_eq_rpow_half {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    √(x ^ d) = x ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x d, ← Real.rpow_mul hx]; congr 1; ring

/-- Representation of `dilationHellinger` as the Hellinger affinity between the dilated measure
$\mu_p.\mathrm{map}(t \mapsto \lambda^{-1} t)$ and $\mu_q$ for $\lambda \neq 0$. -/
theorem dilationHellinger_eq_hellingerAffinity {𝕜 : Type*} [RCLike 𝕜]
    {p_dens q_dens : 𝕜 → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hp_int : Integrable p_dens volume) (hq_meas : Measurable q_dens)
    (hq_nn : ∀ t, 0 ≤ q_dens t) (hq_int : Integrable q_dens volume)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) lam =
      hellingerAffinity
        (((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))).map
          (fun t ↦ lam⁻¹ * t))
        ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (q_dens t))) := by
  let d := Module.finrank ℝ 𝕜
  rw [map_inv_mul_withDensity_ofReal hlam hp_meas,
    hellingerAffinity_withDensity_ofReal
      (p := fun t ↦ ‖lam‖ ^ Module.finrank ℝ 𝕜 * p_dens (lam * t)) (by fun_prop)
      (fun _ ↦ mul_nonneg (by positivity) (hp_nn _))
      ((integrable_comp_mul_left_rclike hlam hp_int).const_mul (‖lam‖ ^ Module.finrank ℝ 𝕜))
      hq_meas hq_nn hq_int,
    dilationHellinger_def, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.sqrt_mul (by positivity), sqrt_pow_eq_rpow_half (norm_nonneg lam) d, mul_assoc]

/-- **Fact `Psi`** over `RCLike` scalar fields: the Hellinger affinity between the $n$-th rescaled
marginals `shiftInvariantFactor u μ_p n` and `shiftInvariantFactor v μ_q n` equals
`dilationHellinger f g (weightProd u n / weightProd v n)`. -/
theorem hellingerAffinity_shiftInvariantFactor_eq_dilationHellinger {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0)
    {p_dens q_dens : 𝕜 → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hp_int : Integrable p_dens volume) (hq_meas : Measurable q_dens)
    (hq_nn : ∀ t, 0 ≤ q_dens t) (hq_int : Integrable q_dens volume) (n : ℕ) :
    hellingerAffinity
        (shiftInvariantFactor u
          ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))) n)
        (shiftInvariantFactor v
          ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (q_dens t))) n) =
      dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t))
        (weightProd u n / weightProd v n) := by
  let d := Module.finrank ℝ 𝕜
  set a := weightProd u n; set b := weightProd v n
  have ha : a ≠ 0 := weightProd_ne_zero fun k _ ↦ hu k
  have hb : b ≠ 0 := weightProd_ne_zero fun k _ ↦ hv k
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [shiftInvariantFactor_def, shiftInvariantFactor_def,
    map_inv_mul_withDensity_ofReal ha hp_meas, map_inv_mul_withDensity_ofReal hb hq_meas,
    hellingerAffinity_withDensity_ofReal
      (p := fun t ↦ ‖a‖ ^ Module.finrank ℝ 𝕜 * p_dens (a * t))
      (q := fun t ↦ ‖b‖ ^ Module.finrank ℝ 𝕜 * q_dens (b * t))
      (by fun_prop) (fun _ ↦ mul_nonneg (by positivity) (hp_nn _))
      ((integrable_comp_mul_left_rclike ha hp_int).const_mul (‖a‖ ^ Module.finrank ℝ 𝕜))
      (by fun_prop) (fun _ ↦ mul_nonneg (by positivity) (hq_nn _))
      ((integrable_comp_mul_left_rclike hb hq_int).const_mul (‖b‖ ^ Module.finrank ℝ 𝕜))]
  have hrew : (fun t : 𝕜 ↦ √(‖a‖ ^ Module.finrank ℝ 𝕜 * p_dens (a * t)) *
        √(‖b‖ ^ Module.finrank ℝ 𝕜 * q_dens (b * t))) =
      fun t : 𝕜 ↦ (√(‖a‖ ^ d) * √(‖b‖ ^ d)) *
        (√(p_dens ((a / b) * (b * t))) * √(q_dens (b * t))) := by
    ext t
    rw [show (a / b) * (b * t) = a * t by rw [← mul_assoc, div_mul_cancel₀ a hb],
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    dsimp [d]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
    integral_comp_mul_left_rclike hb (fun s ↦ √(p_dens ((a / b) * s)) * √(q_dens s)),
    ← mul_assoc, dilationHellinger_def]
  congr 1
  have hsq_b : ‖b‖ ^ d = ‖b‖ ^ ((d : ℝ) / 2) * ‖b‖ ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hb_pos, add_halves, Real.rpow_natCast]
  have hb_half_ne : ‖b‖ ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
  rw [sqrt_pow_eq_rpow_half ha_pos.le d, sqrt_pow_eq_rpow_half hb_pos.le d, hsq_b, norm_div,
    Real.div_rpow ha_pos.le hb_pos.le]
  dsimp [d] at hb_half_ne ⊢; field_simp [hb_half_ne]

/-- Nonnegativity of `dilationHellinger` for non-negative functions `f` and `g`. -/
theorem dilationHellinger_nonneg {𝕜 : Type*} [RCLike 𝕜] {f g : 𝕜 → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (lam : 𝕜) : 0 ≤ dilationHellinger f g lam :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg lam) _)
    (integral_nonneg fun _ ↦ mul_nonneg (hf _) (hg _))

/-- Upper bound `dilationHellinger f g lam ≤ 1` for probability densities and $\lambda \neq 0$. -/
theorem dilationHellinger_le_one {𝕜 : Type*} [RCLike 𝕜] {p_dens q_dens : 𝕜 → ℝ}
    (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_one : ∫ t, p_dens t = 1)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t) (hq_one : ∫ t, q_dens t = 1)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) lam ≤ 1 := by
  have _ := isProbabilityMeasure_withDensity_ofReal hp_nn hp_one
  have _ := isProbabilityMeasure_withDensity_ofReal hq_nn hq_one
  have _ : IsProbabilityMeasure
      (((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))).map
        (fun t ↦ lam⁻¹ * t)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  rw [dilationHellinger_eq_hellingerAffinity hp_meas hp_nn (integrable_of_integral_eq_one hp_one)
    hq_meas hq_nn (integrable_of_integral_eq_one hq_one) hlam]
  exact hellingerAffinity_le_one _ _

/-- Equality rigidity of `dilationHellinger` in pushforward form: for probability densities
`p_dens, q_dens` and $\lambda \neq 0$, $\Psi(\lambda) = 1$ iff
$\mu_p.\mathrm{map}(t \mapsto \lambda^{-1} t) = \mu_q$. -/
theorem dilationHellinger_eq_one_iff_map_eq {𝕜 : Type*} [RCLike 𝕜] {p_dens q_dens : 𝕜 → ℝ}
    (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_one : ∫ t, p_dens t = 1)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t) (hq_one : ∫ t, q_dens t = 1)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) lam = 1 ↔
      ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))).map
        (fun t ↦ lam⁻¹ * t) =
        (volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)) := by
  have _ := isProbabilityMeasure_withDensity_ofReal hp_nn hp_one
  have _ := isProbabilityMeasure_withDensity_ofReal hq_nn hq_one
  have _ : IsProbabilityMeasure
      (((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))).map
        (fun t ↦ lam⁻¹ * t)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  rw [dilationHellinger_eq_hellingerAffinity hp_meas hp_nn (integrable_of_integral_eq_one hp_one)
    hq_meas hq_nn (integrable_of_integral_eq_one hq_one) hlam, hellingerAffinity_eq_one_iff]

/-- Equality rigidity of `dilationHellinger` in almost-everywhere density form: for probability
densities `p_dens, q_dens` and $\lambda \neq 0$, $\Psi(\lambda) = 1$ iff
$q(t) = \|\lambda\|^{\dim_{\mathbb{R}} \mathbb{K}} p(\lambda t)$ almost everywhere. -/
theorem dilationHellinger_eq_one_iff_ae_eq {𝕜 : Type*} [RCLike 𝕜] {p_dens q_dens : 𝕜 → ℝ}
    (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_one : ∫ t, p_dens t = 1)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t) (hq_one : ∫ t, q_dens t = 1)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) lam = 1 ↔
      q_dens =ᵐ[volume] fun t ↦ ‖lam‖ ^ Module.finrank ℝ 𝕜 * p_dens (lam * t) := by
  rw [dilationHellinger_eq_one_iff_map_eq hp_meas hp_nn hp_one hq_meas hq_nn hq_one hlam,
    map_inv_mul_withDensity_ofReal hlam hp_meas,
    withDensity_ofReal_eq_iff_ae_eq
      (p := fun t ↦ ‖lam‖ ^ Module.finrank ℝ 𝕜 * p_dens (lam * t)) (by fun_prop)
      (fun _ ↦ mul_nonneg (by positivity) (hp_nn _)) hq_meas hq_nn]
  exact ⟨EventuallyEq.symm, EventuallyEq.symm⟩

private lemma quasiMeasurePreserving_mulLeft_rclike {𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun t : 𝕜 ↦ c * t) volume volume := by
  refine ⟨(continuous_const.mul continuous_id).measurable.aemeasurable, ?_⟩
  change (volume : Measure 𝕜).map (c • ·) ≪ volume
  rw [map_smul_volume_rclike hc]; exact Measure.AbsolutelyContinuous.rfl.smul_left _

private lemma memLp_dilation_rclike {𝕜 : Type*} [RCLike 𝕜] {h : 𝕜 → ℝ}
    (hh : MemLp h 2 (volume : Measure 𝕜)) {lam : 𝕜} (hlam : lam ≠ 0) :
    MemLp (fun t : 𝕜 ↦ ‖lam‖ ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) * h (lam * t)) 2 volume ∧
      (∫ t : 𝕜, (‖lam‖ ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) * h (lam * t)) ^ 2) =
        ∫ s : 𝕜, h s ^ 2 := by
  let d := Module.finrank ℝ 𝕜
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hsq_pt : (fun t : 𝕜 ↦ (‖lam‖ ^ ((d : ℝ) / 2) * h (lam * t)) ^ 2) =
      fun t : 𝕜 ↦ ‖lam‖ ^ d * (h (lam * t)) ^ 2 := by
    ext t
    rw [mul_pow, ← Real.rpow_natCast (‖lam‖ ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hlam_pos.le,
      show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine ⟨(memLp_two_iff_integrable_sq ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_mulLeft_rclike hlam)).const_mul _)).mpr
      (hsq_pt ▸ (integrable_comp_mul_left_rclike hlam hh.integrable_sq).const_mul (‖lam‖ ^ d)), ?_⟩
  rw [hsq_pt, MeasureTheory.integral_const_mul,
    integral_comp_mul_left_rclike hlam (fun s ↦ h s ^ 2), ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hlam_pos d).ne', one_mul]

private lemma norm_toLp_two_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) : ‖hh.toLp h‖ = √(∫ s, h s ^ 2 ∂μ) := by
  have hsq : ‖hh.toLp h‖ ^ 2 = ∫ s, h s ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq (hh.toLp h), L2.inner_def]
    exact integral_congr_ae (hh.coeFn_toLp.mono fun s hs ↦ by
      dsimp only; rw [hs, RCLike.inner_apply, conj_trivial, sq])
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma abs_dilationHellinger_sub_le {𝕜 : Type*} [RCLike 𝕜] {f₁ f₂ g : 𝕜 → ℝ}
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) (hg : MemLp g 2 volume)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    |dilationHellinger f₁ g lam - dilationHellinger f₂ g lam| ≤
      √(∫ s : 𝕜, (f₁ s - f₂ s) ^ 2) * √(∫ s : 𝕜, g s ^ 2) := by
  let c : ℝ := ‖lam‖ ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2)
  obtain ⟨hS₁, _⟩ := memLp_dilation_rclike hf₁ hlam
  obtain ⟨hS₂, _⟩ := memLp_dilation_rclike hf₂ hlam
  obtain ⟨hSdiff, hnorm_diff⟩ := memLp_dilation_rclike (hf₁.sub hf₂) hlam
  have hval : ∀ h : 𝕜 → ℝ, dilationHellinger h g lam = ∫ t : 𝕜, (c * h (lam * t)) * g t := fun h ↦
    (dilationHellinger_def h g lam).trans <| (MeasureTheory.integral_const_mul c _).symm.trans <|
      integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have hi₁ : Integrable (fun t : 𝕜 ↦ c * f₁ (lam * t) * g t) volume := hS₁.integrable_mul hg
  have hi₂ : Integrable (fun t : 𝕜 ↦ c * f₂ (lam * t) * g t) volume := hS₂.integrable_mul hg
  have hdiff_eq : dilationHellinger f₁ g lam - dilationHellinger f₂ g lam =
      ∫ t : 𝕜, (c * (f₁ - f₂) (lam * t)) * g t := by
    rw [hval f₁, hval f₂, ← integral_sub hi₁ hi₂]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp; ring)
  set U := hSdiff.toLp (fun t : 𝕜 ↦ c * (f₁ - f₂) (lam * t)); set V := hg.toLp g
  have hinner : (∫ t : 𝕜, (c * (f₁ - f₂) (lam * t)) * g t) = ⟪U, V⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hSdiff.coeFn_toLp, hg.coeFn_toLp] with t hUt hVt
    rw [hUt, hVt, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hdiff_eq, hinner]
  refine (abs_real_inner_le_norm U V).trans_eq ?_
  rw [norm_toLp_two_eq_sqrt_integral_sq hSdiff, norm_toLp_two_eq_sqrt_integral_sq hg, hnorm_diff]
  rfl

private lemma continuousAt_dilationHellinger_of_hasCompactSupport {𝕜 : Type*} [RCLike 𝕜]
    {φ g : 𝕜 → ℝ} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hg : MemLp g 2 volume) {lam₀ : 𝕜} (hlam₀ : lam₀ ≠ 0) :
    ContinuousAt (dilationHellinger φ g) lam₀ := by
  let r₀ : ℝ := ‖lam₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hlam₀
  obtain ⟨R₀, hKR₀⟩ := hφ_cs.isBounded.subset_closedBall (0 : 𝕜)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hKR : tsupport φ ⊆ Metric.closedBall (0 : 𝕜) R :=
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨C₀, hC₀⟩ := hφ_cs.exists_bound_of_continuous hφ_cont
  let M : ℝ := max C₀ 0
  have hM : ∀ x : 𝕜, ‖φ x‖ ≤ M := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  let B : Set 𝕜 := Metric.closedBall (0 : 𝕜) (2 * R / r₀)
  have hdom_int : Integrable (B.indicator fun t : 𝕜 ↦ M * ‖g t‖) volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact ((hg.norm.locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_closedBall _ _)).const_mul M
  have hint_tendsto : Tendsto (fun z : 𝕜 ↦ ∫ t : 𝕜, φ (z * t) * g t)
      (𝓝 lam₀) (𝓝 (∫ t : 𝕜, φ (lam₀ * t) * g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun t : 𝕜 ↦ M * ‖g t‖)
      (Eventually.of_forall fun z ↦
        ((hφ_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
          hg.aestronglyMeasurable)
      ?_ hdom_int (Eventually.of_forall fun t ↦
        ((hφ_cont.continuousAt.comp (continuousAt_id.mul continuousAt_const)).mul
          continuousAt_const))
    filter_upwards [Metric.ball_mem_nhds lam₀ (half_pos hr₀)] with z hz
    refine Eventually.of_forall fun t ↦ ?_
    by_cases htB : t ∈ B
    · rw [indicator_of_mem htB, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM (z * t)) (norm_nonneg (g t))
    · rw [indicator_of_notMem htB]
      have ht_gt : 2 * R / r₀ < ‖t‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using htB
      have hz_gt : r₀ / 2 < ‖z‖ := by
        have hdist : ‖z - lam₀‖ < r₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        rw [norm_sub_rev] at hdist; linarith [norm_le_insert' lam₀ z]
      have hzt_gt : R < ‖z * t‖ := by
        rw [norm_mul]
        calc R = (r₀ / 2) * (2 * R / r₀) := by field_simp [hr₀.ne']
          _ < ‖z‖ * ‖t‖ := mul_lt_mul'' hz_gt ht_gt (by positivity) (by positivity)
      have hnot_supp : z * t ∉ tsupport φ := fun hmem ↦ by
        have hb := hKR hmem; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
      rw [image_eq_zero_of_notMem_tsupport hnot_supp, zero_mul, norm_zero]
  exact (continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt.mul hint_tendsto

/-- For $f, g \in L^2(\mathbb{K})$, `dilationHellinger f g` is continuous on
$\{\lambda \in \mathbb{K} \mid \lambda \neq 0\}$. -/
theorem continuousOn_dilationHellinger {𝕜 : Type*} [RCLike 𝕜] {f g : 𝕜 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ContinuousOn (dilationHellinger f g) {lam : 𝕜 | lam ≠ 0} := by
  intro lam₀ hlam₀
  have hlam₀_ne : lam₀ ≠ 0 := hlam₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  let Ng : ℝ := √(∫ s : 𝕜, g s ^ 2) + 1
  have hNg_pos : 0 < Ng := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  let δ : ℝ := ε / (3 * Ng)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hf_ofReal : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  obtain ⟨φ, hφ_cs, hφ_int, hφ_cont, hφ_lp0⟩ :=
    hf_ofReal.exists_hasCompactSupport_integral_rpow_sub_le zero_lt_two (sq_pos_of_pos hδ_pos)
  have hφ_lp : MemLp φ 2 volume := by simpa using hφ_lp0
  have hsqrt_le : √(∫ s : 𝕜, (f s - φ s) ^ 2) ≤ δ :=
    (Real.sqrt_le_sqrt <| (integral_congr_ae (Eventually.of_forall fun s ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])).trans_le hφ_int).trans_eq
      (Real.sqrt_sq hδ_pos.le)
  have herr_lt : ∀ z : 𝕜, z ≠ 0 → |dilationHellinger f g z - dilationHellinger φ g z| < ε / 3 :=
    fun z hz ↦ calc |dilationHellinger f g z - dilationHellinger φ g z|
      _ ≤ √(∫ s : 𝕜, (f s - φ s) ^ 2) * √(∫ s : 𝕜, g s ^ 2) :=
          abs_dilationHellinger_sub_le hf hφ_lp hg hz
      _ ≤ δ * √(∫ s : 𝕜, g s ^ 2) := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ < δ * Ng := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
      _ = ε / 3 := by simp only [δ]; field_simp [hNg_pos.ne']
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp
    (continuousAt_dilationHellinger_of_hasCompactSupport hφ_cont hφ_cs hg hlam₀_ne) (ε / 3)
    (by linarith)
  refine ⟨min η₀ (‖lam₀‖ / 2), lt_min hη₀_pos (half_pos (norm_pos_iff.mpr hlam₀_ne)),
    fun z hz ↦ ?_⟩
  have hz_ne : z ≠ 0 := by
    rintro rfl
    have hlt : ‖lam₀‖ < ‖lam₀‖ / 2 := by simpa using lt_of_lt_of_le hz (min_le_right _ _)
    linarith [norm_pos_iff.mpr hlam₀_ne]
  have hmid : |dilationHellinger φ g z - dilationHellinger φ g lam₀| < ε / 3 := by
    simpa [Real.dist_eq] using hη₀ (lt_of_lt_of_le hz (min_le_left _ _))
  have h3 := herr_lt lam₀ hlam₀_ne; rw [abs_sub_comm] at h3; rw [Real.dist_eq]
  linarith [herr_lt z hz_ne,
    abs_sub_le (dilationHellinger f g z) (dilationHellinger φ g z) (dilationHellinger f g lam₀),
    abs_sub_le (dilationHellinger φ g z) (dilationHellinger φ g lam₀) (dilationHellinger f g lam₀)]

/-- **`RCLike` cluster-point scaling theorem** (`arXiv:2312.13920v1`, proof of Corollary `bien2`,
line 1472): if $B_{\pmb u}$ and $B_{\pmb v}$ are similar on $\ell_p(\mathbb{N}, \mathbb{K})$ and the
shift-invariant product measures with densities `p_dens` and `q_dens` are not mutually singular,
then there exists $a \in \mathbb{K} \setminus \{0\}$ such that
$\mu_q = \mu_p.\mathrm{map}(t \mapsto a^{-1} t)$, equivalently $\mu_q(A) = \mu_p(a A)$ for all
Borel sets $A$ and $q(t) = \|a\|^{\dim_{\mathbb{R}} \mathbb{K}} p(a t)$ almost everywhere. -/
theorem exists_ne_zero_scaling_of_areSimilarCLM_of_not_mutuallySingular
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {p_dens q_dens : 𝕜 → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hp_one : ∫ t, p_dens t = 1) (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hq_one : ∫ t, q_dens t = 1)
    (hsim : AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv))
    (hnot : ¬ (shiftInvariantProduct u
        ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))) ⟂ₘ
      shiftInvariantProduct v
        ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (q_dens t))))) :
    let μ_p := (volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))
    let μ_q := (volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (q_dens t))
    ∃ a : 𝕜, a ≠ 0 ∧ μ_q = μ_p.map (fun t ↦ a⁻¹ * t) ∧
      (∀ A : Set 𝕜, MeasurableSet A → μ_q A = μ_p ((a * ·) '' A)) ∧
      (q_dens =ᵐ[volume] fun t ↦ ‖a‖ ^ Module.finrank ℝ 𝕜 * p_dens (a * t)) := by
  intro μ_p μ_q
  have _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_withDensity_ofReal hp_nn hp_one
  have _ : IsProbabilityMeasure μ_q := isProbabilityMeasure_withDensity_ofReal hq_nn hq_one
  have hp_int := integrable_of_integral_eq_one hp_one
  have hq_int := integrable_of_integral_eq_one hq_one
  obtain ⟨r, R, hr_pos, hbounds⟩ := (areSimilarCLM_weightedShift_iff hu hv).mp hsim
  have hK_compact : IsCompact {z : 𝕜 | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (isBounded_iff_forall_norm_le.mpr ⟨R, fun _ hz ↦ hz.2⟩)
  obtain ⟨a, haK, φ, hφ_mono, hφ_tend⟩ :=
    hK_compact.tendsto_subseq (x := fun n ↦ weightProd u n / weightProd v n) hbounds
  have ha_ne : a ≠ 0 := by rintro rfl; have := haK.1; simp only [norm_zero] at this; linarith
  rw [shiftInvariantProduct_def, shiftInvariantProduct_def,
    not_mutuallySingular_infinitePi_iff_hellingerProd_pos, hellingerProd_pos_iff_summable] at hnot
  have htend_psi : Tendsto (fun n ↦ dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t))
      (weightProd u n / weightProd v n)) atTop (𝓝 1) := by
    have hsum := hnot.2.congr fun n ↦ by
      rw [hellingerAffinity_shiftInvariantFactor_eq_dilationHellinger hu.ne_zero hv.ne_zero
        hp_meas hp_nn hp_int hq_meas hq_nn hq_int n]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum.tendsto_atTop_zero
  have hpsi_a : dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) a = 1 :=
    tendsto_nhds_unique
      (((continuousOn_dilationHellinger (memLp_two_sqrt_of_integrable hp_nn hp_int)
        (memLp_two_sqrt_of_integrable hq_nn hq_int)).continuousAt
          (isOpen_compl_singleton.mem_nhds ha_ne)).tendsto.comp hφ_tend)
      (htend_psi.comp hφ_mono.tendsto_atTop)
  have hmap_eq : μ_q = μ_p.map (fun t ↦ a⁻¹ * t) :=
    ((dilationHellinger_eq_one_iff_map_eq hp_meas hp_nn hp_one hq_meas hq_nn hq_one ha_ne).mp
      hpsi_a).symm
  refine ⟨a, ha_ne, hmap_eq, fun A hA ↦ ?_,
    (dilationHellinger_eq_one_iff_ae_eq hp_meas hp_nn hp_one hq_meas hq_nn hq_one ha_ne).mp hpsi_a⟩
  rw [hmap_eq, Measure.map_apply (by fun_prop : Measurable fun t : 𝕜 ↦ a⁻¹ * t) hA]
  congr 1; ext t; simp only [mem_preimage, mem_image]
  exact ⟨fun ht ↦ ⟨a⁻¹ * t, ht, mul_inv_cancel_left₀ ha_ne t⟩,
    fun ⟨s, hs, hts⟩ ↦ hts ▸ (inv_mul_cancel_left₀ ha_ne s).symm ▸ hs⟩

private lemma measure_Ioi_zero_of_map_mul_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 1 < c) (hmap_c : μ.map (fun t ↦ c * t) = μ) : μ (Ioi 0) = 0 := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hmeas : ∀ a : ℝ, Measurable (fun t : ℝ ↦ a * t) :=
    fun _ ↦ (continuous_const.mul continuous_id).measurable
  have hmap_cinv : μ.map (fun t ↦ c⁻¹ * t) = μ := by
    have h := congrArg (fun ν : Measure ℝ ↦ ν.map (fun t ↦ c⁻¹ * t)) hmap_c
    rw [Measure.map_map (hmeas _) (hmeas _),
      show (fun t : ℝ ↦ c⁻¹ * t) ∘ (fun t : ℝ ↦ c * t) = id from
        funext fun t ↦ inv_mul_cancel_left₀ hc_pos.ne' t, Measure.map_id] at h
    exact h.symm
  have hmap_nat : ∀ {a : ℝ}, μ.map (fun t ↦ a * t) = μ →
      ∀ n : ℕ, μ.map (fun t ↦ a ^ n * t) = μ := fun {a} ha n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (fun t : ℝ ↦ a ^ (n + 1) * t) = (fun t ↦ a * t) ∘ (fun t ↦ a ^ n * t) from
        funext fun t ↦ by dsimp; ring, ← Measure.map_map (hmeas _) (hmeas _), ih, ha]
  have hmap_zpow : ∀ k : ℤ, μ.map (fun t ↦ c ^ k * t) = μ := by
    rintro (n | n)
    · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hmap_nat hmap_c n
    · rw [zpow_negSucc, ← inv_pow]; exact hmap_nat hmap_cinv (n + 1)
  have hIoc_eq : ∀ k : ℤ, μ (Ioc (c ^ k) (c ^ (k + 1))) = μ (Ioc 1 c) := fun k ↦ by
    have hck : 0 < c ^ k := zpow_pos hc_pos k
    conv_lhs => rw [← hmap_zpow k]
    rw [Measure.map_apply (hmeas _) measurableSet_Ioc]; congr 1; ext t
    simp only [mem_preimage, mem_Ioc, zpow_add_one₀ hc_pos.ne']
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(lt_mul_iff_one_lt_right hck).mp h1, le_of_mul_le_mul_left h2 hck⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(lt_mul_iff_one_lt_right hck).mpr h1, mul_le_mul_of_nonneg_left h2 hck.le⟩⟩
  have hIoc_zero : μ (Ioc 1 c) = 0 := by
    by_contra hm0
    have hm_pos : 0 < (μ (Ioc 1 c)).toReal := ENNReal.toReal_pos hm0 (measure_ne_top μ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ (Ioc 1 c)).toReal)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
        (fun n : ℕ ↦ Ioc (c ^ (n : ℤ)) (c ^ ((n : ℤ) + 1))) := by
      have hlt_disj : ∀ {i j : ℕ}, i < j →
          Disjoint (Ioc (c ^ (i : ℤ)) (c ^ ((i : ℤ) + 1)))
            (Ioc (c ^ (j : ℤ)) (c ^ ((j : ℤ) + 1))) := fun hij ↦
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have hle := zpow_le_zpow_right₀ hc.le (Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr hij))
          linarith [hx1.2, hx2.1]
      intro i _ j _ hij
      rcases hij.lt_or_gt with h | h
      · exact hlt_disj h
      · exact (hlt_disj h).symm
    have hsum_le : (∑ n ∈ Finset.range N, μ (Ioc (c ^ (n : ℤ)) (c ^ ((n : ℤ) + 1)))) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]; exact prob_le_one
    simp_rw [hIoc_eq, Finset.sum_const, Finset.card_range] at hsum_le
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
    rw [ENNReal.toReal_nsmul, ENNReal.toReal_one, nsmul_eq_mul] at htr
    linarith [(div_lt_iff₀ hm_pos).mp hN]
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ k : ℤ, Ioc (c ^ k) (c ^ (k + 1)) := fun x hx ↦ by
    have hlogc : 0 < Real.log c := Real.log_pos hc
    let q : ℝ := Real.log x / Real.log c
    let k : ℤ := ⌈q⌉ - 1
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · rw [← Real.rpow_intCast c k, Real.rpow_def_of_pos hc_pos, mul_comm (Real.log c),
        ← Real.exp_log hx]
      have hk_lt : (k : ℝ) < q := by
        have hk_eq : (k : ℝ) = (⌈q⌉ : ℝ) - 1 := by push_cast [k]; ring
        linarith [Int.ceil_lt_add_one q]
      exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hlogc).mp hk_lt)
    · rw [← Real.rpow_intCast c (k + 1), Real.rpow_def_of_pos hc_pos, mul_comm (Real.log c),
        ← Real.exp_log hx]
      have hk_le : q ≤ ((k + 1 : ℤ) : ℝ) := by
        have hk_eq : ((k + 1 : ℤ) : ℝ) = (⌈q⌉ : ℝ) := by push_cast [k]; ring
        linarith [Int.le_ceil q]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hlogc).mp hk_le)
  exact measure_mono_null hcover (measure_iUnion_null fun k ↦ (hIoc_eq k).trans hIoc_zero)

private lemma not_lt_of_ae_eq_mul_comp_mul_real {p_dens : ℝ → ℝ}
    (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_one : ∫ t, p_dens t = 1)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (h12 : lam₁ < lam₂)
    (hae : (fun t ↦ lam₁ * p_dens (lam₁ * t)) =ᵐ[volume] fun t ↦ lam₂ * p_dens (lam₂ * t)) :
    False := by
  let μ_p : Measure ℝ := (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))
  have _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_withDensity_ofReal hp_nn hp_one
  have hlam₂ : 0 < lam₂ := hlam₁.trans h12
  have hmeas : ∀ a : ℝ, Measurable (fun t : ℝ ↦ a * t) :=
    fun _ ↦ (continuous_const.mul continuous_id).measurable
  have hmap12 : μ_p.map (fun t ↦ lam₁⁻¹ * t) = μ_p.map (fun t ↦ lam₂⁻¹ * t) := by
    rw [map_inv_mul_withDensity_ofReal hlam₁.ne' hp_meas,
      map_inv_mul_withDensity_ofReal hlam₂.ne' hp_meas]
    exact withDensity_congr_ae (hae.mono fun t ht ↦ by
      dsimp only at ht ⊢
      rw [Module.finrank_self, pow_one, pow_one, Real.norm_of_nonneg hlam₁.le,
        Real.norm_of_nonneg hlam₂.le, ht])
  let c : ℝ := lam₂ / lam₁
  have hc : 1 < c := (one_lt_div hlam₁).mpr h12
  have hmap_c : μ_p.map (fun t ↦ c * t) = μ_p := by
    have h := congrArg (fun ν : Measure ℝ ↦ ν.map (fun t ↦ lam₂ * t)) hmap12
    rw [Measure.map_map (hmeas _) (hmeas _), Measure.map_map (hmeas _) (hmeas _),
      show (fun t : ℝ ↦ lam₂ * t) ∘ (fun t : ℝ ↦ lam₁⁻¹ * t) = fun t ↦ c * t from
        funext fun t ↦ by dsimp [c]; ring,
      show (fun t : ℝ ↦ lam₂ * t) ∘ (fun t : ℝ ↦ lam₂⁻¹ * t) = id from
        funext fun t ↦ mul_inv_cancel_left₀ hlam₂.ne' t, Measure.map_id] at h
    exact h
  have hneg_null : μ_p (Iio 0) = 0 := by
    have _ : IsProbabilityMeasure (μ_p.map Neg.neg) :=
      ⟨by rw [Measure.map_apply measurable_neg .univ, preimage_univ, measure_univ]⟩
    have hmap_neg : (μ_p.map Neg.neg).map (fun t ↦ c * t) = μ_p.map Neg.neg := by
      rw [Measure.map_map (hmeas _) measurable_neg,
        show (fun t : ℝ ↦ c * t) ∘ Neg.neg = Neg.neg ∘ (fun t : ℝ ↦ c * t) from
          funext fun t ↦ by simp,
        ← Measure.map_map measurable_neg (hmeas _), hmap_c]
    have h0 := measure_Ioi_zero_of_map_mul_eq hc hmap_neg
    rw [Measure.map_apply measurable_neg measurableSet_Ioi] at h0
    simpa [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext; simp] using h0
  have huniv_sub : (univ : Set ℝ) ⊆ (Iio 0 ∪ {0}) ∪ Ioi 0 := fun x _ ↦ by
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  exact one_ne_zero (measure_univ.symm.trans (measure_mono_null huniv_sub
    (measure_union_null (measure_union_null hneg_null
      (withDensity_absolutelyContinuous _ _ (measure_singleton (0 : ℝ))))
      (measure_Ioi_zero_of_map_mul_eq hc hmap_c))))

/-- Scaling uniqueness on $(0, \infty)$ for probability densities on $\mathbb{R}$. -/
theorem eq_of_ae_eq_mul_comp_mul_real {p_dens : ℝ → ℝ}
    (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_one : ∫ t, p_dens t = 1)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hae : (fun t ↦ lam₁ * p_dens (lam₁ * t)) =ᵐ[volume] fun t ↦ lam₂ * p_dens (lam₂ * t)) :
    lam₁ = lam₂ := by
  rcases lt_trichotomy lam₁ lam₂ with hlt | heq | hgt
  · exact (not_lt_of_ae_eq_mul_comp_mul_real hp_meas hp_nn hp_one hlam₁ hlt hae).elim
  · exact heq
  · exact (not_lt_of_ae_eq_mul_comp_mul_real hp_meas hp_nn hp_one hlam₂ hgt hae.symm).elim

/-- **Fact `F1prime` uniqueness** on $(0, \infty)$ (`arXiv:2312.13920v1`, Section 5.4): for
real probability densities `p_dens` and `q_dens`, there is at most one $\lambda \in (0, \infty)$
such that `dilationHellinger f g lam = 1`. -/
theorem eq_of_dilationHellinger_eq_one_real {p_dens q_dens : ℝ → ℝ}
    (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_one : ∫ t, p_dens t = 1)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t) (hq_one : ∫ t, q_dens t = 1)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (h₁ : dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) lam₁ = 1)
    (h₂ : dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) lam₂ = 1) :
    lam₁ = lam₂ := by
  have hae₁ := (dilationHellinger_eq_one_iff_ae_eq hp_meas hp_nn hp_one
    hq_meas hq_nn hq_one hlam₁.ne').mp h₁
  have hae₂ := (dilationHellinger_eq_one_iff_ae_eq hp_meas hp_nn hp_one
    hq_meas hq_nn hq_one hlam₂.ne').mp h₂
  exact eq_of_ae_eq_mul_comp_mul_real hp_meas hp_nn hp_one hlam₁ hlam₂
    ((hae₁.symm.trans hae₂).mono fun _ ht ↦ by
      simpa [Module.finrank_self, Real.norm_of_nonneg hlam₁.le,
        Real.norm_of_nonneg hlam₂.le] using ht)

/-! ### 2. `lp` Product-Measure Bridges, `≪ volume` Scaling, and Dilation Symmetry (Remark 1) -/

private lemma measurable_eval_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    Measurable (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ x n) :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ 𝕜) p n).continuous.measurable

private lemma isProb_map_coord0 {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} [IsProbabilityMeasure m] :
    IsProbabilityMeasure (m.map (fun x ↦ x 0)) :=
  ⟨(Measure.map_apply (measurable_eval_lp 0) .univ).trans (by simp)⟩

private lemma mutuallySingular_map_iff_of_measurableEmbedding {Y Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Ω] {i : Y → Ω} (hi : MeasurableEmbedding i)
    (m₁ m₂ : Measure Y) : m₁.map i ⟂ₘ m₂.map i ↔ m₁ ⟂ₘ m₂ := by
  refine ⟨fun ⟨s, hs, h1, h2⟩ ↦ ⟨i ⁻¹' s, hs.preimage hi.measurable,
      by rwa [Measure.map_apply hi.measurable hs] at h1,
      by rwa [Measure.map_apply hi.measurable hs.compl] at h2⟩,
    fun ⟨t, ht, h1, h2⟩ ↦ ⟨i '' t, hi.measurableSet_image.mpr ht,
      by rw [Measure.map_apply hi.measurable (hi.measurableSet_image.mpr ht),
        hi.injective.preimage_image, h1],
      by rw [Measure.map_apply hi.measurable (hi.measurableSet_image.mpr ht).compl,
        preimage_compl, hi.injective.preimage_image, h2]⟩⟩

/-- Canonical identification of a `weightedShiftCLM w hw`-invariant product measure $m$ on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) with `shiftInvariantProduct w μ₀`. -/
theorem shiftInvariantProduct_of_isProductMeasureOnLp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm_prod : IsProductMeasureOnLp m)
    (hm_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m)
    {μ₀ : Measure 𝕜} (hμ₀ : m.map (fun x ↦ x 0) = μ₀) :
    m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = shiftInvariantProduct w μ₀ ∧
      shiftInvariantProduct w μ₀ (lpSet 𝕜 p) = 1 ∧
      m = (shiftInvariantProduct w μ₀).comap
        (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := by
  obtain ⟨ν, hν_prob, hlp1, hm_eq⟩ := hm_prod
  have := hν_prob; have hemb := measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top
  have hcompl : Measure.infinitePi ν (lpSet 𝕜 p)ᶜ = 0 := by
    rw [measure_compl (measurableSet_lpSet hp_top) (measure_ne_top _ _), measure_univ, hlp1,
      tsub_self]
  have hmap_pi : m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = Measure.infinitePi ν := by
    rw [hm_eq, hemb.map_comap, range_lpCoe]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)
  have hpi_eq : Measure.infinitePi ν = shiftInvariantProduct w (ν 0) :=
    (measurePreserving_weightedShiftSeq_infinitePi_iff_eq_shiftInvariantProduct hw.ne_zero).mp
      ((isInvariantProbMeasure_weightedShiftCLM_iff_of_comap hp_top hw hlp1 hm_eq).mp
        hm_inv).measurePreserving
  have hν0 : ν 0 = μ₀ := by
    rw [← hμ₀, ← Measure.infinitePi_map_eval ν 0, ← hmap_pi,
      Measure.map_map (measurable_pi_apply 0) hemb.measurable]; rfl
  rw [hν0] at hpi_eq
  exact ⟨hmap_pi.trans hpi_eq, hpi_eq ▸ hlp1, hpi_eq ▸ hm_eq⟩

/-- The $n$-th coordinate marginal of a `weightedShiftCLM w hw`-invariant product measure $m$ on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) equals `shiftInvariantFactor w μ₀ n`. -/
theorem map_apply_eq_shiftInvariantFactor {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm_prod : IsProductMeasureOnLp m)
    (hm_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m) (n : ℕ) :
    m.map (fun x ↦ x n) = shiftInvariantFactor w (m.map (fun x ↦ x 0)) n := by
  obtain ⟨hmap, _, _⟩ :=
    shiftInvariantProduct_of_isProductMeasureOnLp hp_top hw hm_prod hm_inv rfl
  have := hm_inv.isProbabilityMeasure
  have _ : IsProbabilityMeasure (m.map (fun x ↦ x 0)) := isProb_map_coord0
  change m.map ((fun y : ℕ → 𝕜 ↦ y n) ∘ (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) = _
  rw [← Measure.map_map (measurable_pi_apply n) (measurableEmbedding_lpCoe hp_top).measurable,
    hmap, shiftInvariantProduct_def, Measure.infinitePi_map_eval]

/-- For a `weightedShiftCLM w hw`-invariant product measure on $\ell_p(\mathbb{N}, \mathbb{K})$,
every coordinate marginal is absolutely continuous with respect to Lebesgue measure iff the zeroth
coordinate marginal is. -/
theorem forall_map_apply_absolutelyContinuous_volume_iff {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm_prod : IsProductMeasureOnLp m)
    (hm_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m) :
    (∀ n : ℕ, m.map (fun x ↦ x n) ≪ (volume : Measure 𝕜)) ↔
      m.map (fun x ↦ x 0) ≪ (volume : Measure 𝕜) := by
  refine ⟨fun h ↦ h 0, fun h0 n ↦ ?_⟩
  rw [map_apply_eq_shiftInvariantFactor hp_top hw hm_prod hm_inv n, shiftInvariantFactor_def]
  have hmul : Measurable (fun t : 𝕜 ↦ (weightProd w n)⁻¹ * t) := by fun_prop
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [Measure.map_apply hmul hs]
  exact h0 ((Measure.map_apply hmul hs).symm ▸
    (quasiMeasurePreserving_mulLeft_rclike
      (inv_ne_zero (hw.weightProd_ne_zero n))).absolutelyContinuous hs0)

/-- Mutual singularity equivalence between invariant product measures on $\ell_p(\mathbb{N},
\mathbb{K})$ ($1 \le p < \infty$) and their corresponding `shiftInvariantProduct` measures. -/
theorem mutuallySingular_lp_iff_shiftInvariantProduct {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {μ_u μ_v : Measure 𝕜} (hmu0 : m_u.map (fun x ↦ x 0) = μ_u)
    (hmv0 : m_v.map (fun x ↦ x 0) = μ_v) :
    m_u ⟂ₘ m_v ↔ shiftInvariantProduct u μ_u ⟂ₘ shiftInvariantProduct v μ_v := by
  obtain ⟨hmap_u, _, _⟩ :=
    shiftInvariantProduct_of_isProductMeasureOnLp hp_top hu hmu_prod hmu_inv hmu0
  obtain ⟨hmap_v, _, _⟩ :=
    shiftInvariantProduct_of_isProductMeasureOnLp hp_top hv hmv_prod hmv_inv hmv0
  rw [← mutuallySingular_map_iff_of_measurableEmbedding (measurableEmbedding_lpCoe hp_top),
    hmap_u, hmap_v]

/-- Any Borel measure on $\ell_p(\mathbb{N}, \mathbb{K})$ whose zeroth marginal is absolutely
continuous with respect to Lebesgue measure assigns mass $0$ to $\ker(e_0^*)$. -/
theorem measure_coordZeroKer_eq_zero_of_ac {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hac : m.map (fun x ↦ x 0) ≪ (volume : Measure 𝕜)) : m (coordZeroKer 𝕜 p) = 0 := by
  have hmap : (m.map (fun x ↦ x 0)) {(0 : 𝕜)} = m (coordZeroKer 𝕜 p) :=
    Measure.map_apply (measurable_eval_lp 0) (measurableSet_singleton 0)
  exact hmap.symm.trans (hac (measure_singleton (0 : 𝕜)))

/-- Non-singular invariant probability measures on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p <
\infty$) with Lebesgue-absolutely-continuous zeroth marginals force $B_{\pmb u}$ and $B_{\pmb v}$ to
be similar. -/
theorem areSimilarCLM_of_not_mutuallySingular_ac {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hmu_ac : m_u.map (fun x ↦ x 0) ≪ (volume : Measure 𝕜))
    (hmv_ac : m_v.map (fun x ↦ x 0) ≪ (volume : Measure 𝕜)) (hnot : ¬ (m_u ⟂ₘ m_v)) :
    AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv) := by
  by_contra hnsim
  exact hnot (areOrthogonalWRT_coordZeroKer_of_not_areSimilarCLM hp_top hu hv hnsim
    m_u m_v hmu_inv hmv_inv (measure_coordZeroKer_eq_zero_of_ac hmu_ac)
    (measure_coordZeroKer_eq_zero_of_ac hmv_ac))

/-- Radon–Nikodym density extraction for a probability measure $\mu \ll \mathrm{volume}$ on an
`RCLike` scalar field $\mathbb{K}$. -/
theorem exists_nonneg_measurable_withDensity_of_ac {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure 𝕜) [IsProbabilityMeasure μ] (hac : μ ≪ (volume : Measure 𝕜)) :
    ∃ p_dens : 𝕜 → ℝ, Measurable p_dens ∧ (∀ t, 0 ≤ p_dens t) ∧
      Integrable p_dens volume ∧ (∫ t, p_dens t = 1) ∧
      μ = (volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)) := by
  let p_dens : 𝕜 → ℝ := fun t ↦ (μ.rnDeriv volume t).toReal
  have hp_meas : Measurable p_dens := (μ.measurable_rnDeriv volume).ennreal_toReal
  have hp_nn : ∀ t, 0 ≤ p_dens t := fun _ ↦ ENNReal.toReal_nonneg
  have hμ_eq : μ = (volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
    exact withDensity_congr_ae ((Measure.rnDeriv_ne_top μ volume).mono fun _ ht ↦
      (ENNReal.ofReal_toReal ht).symm)
  have _ : IsProbabilityMeasure
      ((volume : Measure 𝕜).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))) :=
    hμ_eq ▸ inferInstance
  obtain ⟨hp_int, hp_one⟩ :=
    integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity (μ := (volume : Measure 𝕜))
      hp_meas hp_nn
  exact ⟨p_dens, hp_meas, hp_nn, hp_int, hp_one, hμ_eq⟩

/-- **`RCLike` $\ell_p$ scaling theorem** (`arXiv:2312.13920v1`, proof of Corollary `bien2`, line
1472). -/
theorem exists_ne_zero_scaling_of_not_mutuallySingular_lp_ac {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hmu_ac : m_u.map (fun x ↦ x 0) ≪ (volume : Measure 𝕜))
    (hmv_ac : m_v.map (fun x ↦ x 0) ≪ (volume : Measure 𝕜)) (hnot : ¬ (m_u ⟂ₘ m_v)) :
    AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv) ∧
      ∃ a : 𝕜, a ≠ 0 ∧
        m_v.map (fun x ↦ x 0) = (m_u.map (fun x ↦ x 0)).map (fun t ↦ a⁻¹ * t) ∧
        ∀ A : Set 𝕜, MeasurableSet A →
          m_v.map (fun x ↦ x 0) A = m_u.map (fun x ↦ x 0) ((a * ·) '' A) := by
  have hsim := areSimilarCLM_of_not_mutuallySingular_ac hp_top hu hv hmu_inv hmv_inv hmu_ac
    hmv_ac hnot
  have := hmu_inv.isProbabilityMeasure; have := hmv_inv.isProbabilityMeasure
  let μ_u := m_u.map (fun x ↦ x 0); let μ_v := m_v.map (fun x ↦ x 0)
  have _ : IsProbabilityMeasure μ_u := isProb_map_coord0
  have _ : IsProbabilityMeasure μ_v := isProb_map_coord0
  obtain ⟨p_dens, hp_meas, hp_nn, _, hp_one, hμu_eq⟩ :=
    exists_nonneg_measurable_withDensity_of_ac μ_u hmu_ac
  obtain ⟨q_dens, hq_meas, hq_nn, _, hq_one, hμv_eq⟩ :=
    exists_nonneg_measurable_withDensity_of_ac μ_v hmv_ac
  have hnot_prod : ¬ (shiftInvariantProduct u μ_u ⟂ₘ shiftInvariantProduct v μ_v) :=
    mt (mutuallySingular_lp_iff_shiftInvariantProduct hp_top hu hv hmu_prod hmu_inv hmv_prod
      hmv_inv rfl rfl).mpr hnot
  rw [hμu_eq, hμv_eq] at hnot_prod
  obtain ⟨a, ha_ne, hmap_eq, hA_eq, _⟩ :=
    exists_ne_zero_scaling_of_areSimilarCLM_of_not_mutuallySingular hu hv hp_meas hp_nn hp_one
      hq_meas hq_nn hq_one hsim hnot_prod
  exact ⟨hsim, a, ha_ne, by rwa [← hμu_eq, ← hμv_eq] at hmap_eq,
    fun A hA ↦ by simpa only [← hμu_eq, ← hμv_eq] using hA_eq A hA⟩

/-- The symmetric dilation self-correlation function
$\Theta(\lambda) = \sqrt{\lambda} \int_{\mathbb{R}} f(t) f(\lambda t)\,dt$ on $\mathbb{R}$
(`arXiv:2312.13920v1`, Section 5.4, line 1058 and Remark 1, line 1123). -/
@[expose] def dilationSelfHellinger (f : ℝ → ℝ) (lam : ℝ) : ℝ := √lam * ∫ t : ℝ, f t * f (lam * t)

/-- Unfolding formula for `dilationSelfHellinger`. -/
theorem dilationSelfHellinger_def (f : ℝ → ℝ) (lam : ℝ) :
    dilationSelfHellinger f lam = √lam * ∫ t : ℝ, f t * f (lam * t) := rfl

/-- For $\lambda \ge 0$, `dilationSelfHellinger f lam` coincides with `dilationHellinger f f lam`.
-/
theorem dilationSelfHellinger_eq_dilationHellinger_self (f : ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    dilationSelfHellinger f lam = dilationHellinger f f lam := by
  rw [dilationSelfHellinger_def, dilationHellinger_real_of_nonneg f f hlam]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))

/-- Representation of `dilationSelfHellinger` as a sum of half-line autocorrelations for
$f \in L^2(\mathbb{R})$ and $\lambda > 0$. -/
theorem dilationSelfHellinger_eq_autocorr_add_autocorr {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    {lam : ℝ} (hlam : 0 < lam) :
    dilationSelfHellinger f lam =
      autocorr (expHalfPos f) (Real.log lam) + autocorr (expHalfNeg f) (Real.log lam) :=
  sqrt_mul_integral_mul_comp_mul_eq_autocorr_add_autocorr hf hlam

/-- When $q(t) = a p(a t)$ almost everywhere with $a > 0$ and $\lambda > 0$,
$\Psi(\lambda) = \Theta(a^{-1} \lambda)$ (`arXiv:2312.13920v1`, line 1061). -/
theorem dilationHellinger_eq_dilationSelfHellinger_of_ae_eq {p_dens q_dens : ℝ → ℝ}
    {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) :
    dilationHellinger (fun t ↦ √(p_dens t)) (fun t ↦ √(q_dens t)) lam =
      dilationSelfHellinger (fun t ↦ √(p_dens t)) (a⁻¹ * lam) := by
  set f : ℝ → ℝ := fun t ↦ √(p_dens t)
  rw [dilationHellinger_real_of_pos f _ hlam, dilationSelfHellinger_def]
  have hcongr : (∫ t : ℝ, f (lam * t) * √(q_dens t)) =
      √a * ∫ t : ℝ, f ((a⁻¹ * lam) * (a * t)) * f (a * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (hq.mono fun t ht ↦ ?_)
    dsimp only [f]
    rw [ht, Real.sqrt_mul ha.le, show (a⁻¹ * lam) * (a * t) = lam * t by field_simp [ha.ne']]; ring
  rw [hcongr, integral_comp_mul_left_rclike ha.ne' (fun s ↦ f ((a⁻¹ * lam) * s) * f s),
    Module.finrank_self, pow_one, Real.norm_of_nonneg ha.le,
    integral_congr_ae (Eventually.of_forall fun s ↦ mul_comm (f ((a⁻¹ * lam) * s)) (f s)),
    Real.sqrt_mul (inv_nonneg.mpr ha.le), Real.sqrt_inv, ← mul_assoc, ← mul_assoc]
  congr 1
  have hsqrt_ne : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  calc √lam * √a * a⁻¹ = √lam * √a * (√a * √a)⁻¹ := by rw [Real.mul_self_sqrt ha.le]
    _ = (√a)⁻¹ * √lam := by field_simp [hsqrt_ne]

/-- **Remark 1 (symmetry)** (`arXiv:2312.13920v1`, lines 1123–1126): for every $\lambda > 0$,
$\Theta(1 / \lambda) = \Theta(\lambda)$. -/
theorem dilationSelfHellinger_one_div (f : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    dilationSelfHellinger f (1 / lam) = dilationSelfHellinger f lam := by
  rw [dilationSelfHellinger_def, dilationSelfHellinger_def, one_div]
  have hchg := integral_comp_mul_left_rclike (inv_ne_zero hlam.ne') (fun t ↦ f t * f (lam * t))
  rw [Module.finrank_self, pow_one, norm_inv, Real.norm_of_nonneg hlam.le, inv_inv] at hchg
  have hsimp : (∫ t : ℝ, f (lam⁻¹ * t) * f (lam * (lam⁻¹ * t))) =
      ∫ t : ℝ, f t * f (lam⁻¹ * t) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [mul_inv_cancel_left₀ hlam.ne', mul_comm])
  rw [← hsimp, hchg, Real.sqrt_inv, ← mul_assoc]
  congr 1
  calc (√lam)⁻¹ * lam = (√lam)⁻¹ * (√lam * √lam) := by rw [Real.mul_self_sqrt hlam.le]
    _ = √lam := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hlam).ne' _

/-- **Remark 1 (vanishing derivative at $1$)** (`arXiv:2312.13920v1`, lines 1123–1126): if
`dilationSelfHellinger f` is differentiable at $\lambda = 1$, then its derivative at $1$ is $0$. -/
theorem deriv_dilationSelfHellinger_one {f : ℝ → ℝ}
    (hd : DifferentiableAt ℝ (dilationSelfHellinger f) 1) :
    deriv (dilationSelfHellinger f) 1 = 0 := by
  have hd1 := hd.hasDerivAt
  have hinv : HasDerivAt (fun lam : ℝ ↦ 1 / lam) (-1) 1 := by
    simpa [one_div] using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hcomp := (show HasDerivAt (dilationSelfHellinger f) (deriv (dilationSelfHellinger f) 1)
    (1 / (1 : ℝ)) by simpa using hd1).comp 1 hinv
  have hneg := hcomp.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds zero_lt_one)
    fun lam hlam ↦ (dilationSelfHellinger_one_div f hlam).symm)
  linarith [hd1.unique hneg]

/-- Positivity criterion for `dilationSelfHellinger`: if `p_dens` is non-negative, integrable, and
a.e. strictly positive on `(0, δ)` or `(-δ, 0)` ($\delta > 0$), then
`0 < dilationSelfHellinger (fun t ↦ √(p_dens t)) r` for all $r > 0$. -/
theorem dilationSelfHellinger_pos_of_ae_pos_Ioo {p_dens : ℝ → ℝ}
    (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_int : Integrable p_dens volume) {δ : ℝ} (hδ : 0 < δ)
    (hpos : (∀ᵐ t ∂volume.restrict (Ioo 0 δ), 0 < p_dens t) ∨
      (∀ᵐ t ∂volume.restrict (Ioo (-δ) 0), 0 < p_dens t))
    {r : ℝ} (hr : 0 < r) : 0 < dilationSelfHellinger (fun t ↦ √(p_dens t)) r := by
  have hpos_right : ∀ {q : ℝ → ℝ}, (∀ t, 0 ≤ q t) → Integrable q volume →
      (∀ᵐ t ∂volume.restrict (Ioo 0 δ), 0 < q t) →
      0 < dilationSelfHellinger (fun t ↦ √(q t)) r := fun {q} hq_nn hq_int hq_pos ↦ by
    have hf := memLp_two_sqrt_of_integrable hq_nn hq_int
    obtain ⟨h1, _⟩ := memLp_dilation_rclike hf hr.ne'
    have hc : ‖r‖ ^ ((Module.finrank ℝ ℝ : ℝ) / 2) ≠ 0 := by
      rw [Real.norm_of_nonneg hr.le]; exact (Real.rpow_pos_of_pos hr _).ne'
    have hfr : MemLp (fun t ↦ √(q (r * t))) 2 volume :=
      (h1.const_mul (‖r‖ ^ ((Module.finrank ℝ ℝ : ℝ) / 2))⁻¹).ae_eq
        (Eventually.of_forall fun _ ↦ inv_mul_cancel_left₀ hc _)
    rw [dilationSelfHellinger_def]; refine mul_pos (Real.sqrt_pos.mpr hr) ?_
    by_contra hle; push Not at hle
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (hf.integrable_mul hfr)).mp (le_antisymm hle
        (integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hae2_comp : ∀ᵐ t ∂volume, r * t ∈ Ioo 0 δ → 0 < q (r * t) :=
      (quasiMeasurePreserving_mulLeft_rclike hr.ne').ae
        ((ae_restrict_iff' measurableSet_Ioo).mp hq_pos)
    have hae_false : ∀ᵐ t ∂volume.restrict (Ioo 0 (min δ (δ / r))), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_left _ _))
        hq_pos, ae_restrict_of_ae hae2_comp, ae_restrict_of_ae hae0,
        ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht0 htm
      have hrt : r * t ∈ Ioo 0 δ := ⟨mul_pos hr htm.1, (mul_lt_mul_of_pos_left htm.2 hr).trans_le
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans_eq
          (mul_div_cancel₀ δ hr.ne'))⟩
      exact (mul_pos (Real.sqrt_pos.mpr ht1) (Real.sqrt_pos.mpr (ht2 hrt))).ne' ht0
    rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo]
      at hae_false
    exact (ENNReal.ofReal_pos.mpr (by linarith [lt_min hδ (div_pos hδ hr)])).ne' hae_false
  rcases hpos with hpos_gt | hpos_lt
  · exact hpos_right hp_nn hp_int hpos_gt
  · have hpres : MeasurePreserving Neg.neg (volume.restrict (Ioo 0 δ))
        (volume.restrict (Ioo (-δ) 0)) := by
      rw [show Ioo (0 : ℝ) δ = Neg.neg ⁻¹' Ioo (-δ) 0 by ext x; simp]
      exact (Measure.measurePreserving_neg volume).restrict_preimage_emb measurableEmbedding_neg _
    have hneg_pos := hpos_right (fun t ↦ hp_nn (-t)) hp_int.comp_neg
      (hpres.quasiMeasurePreserving.ae hpos_lt)
    have heq : dilationSelfHellinger (fun t ↦ √(p_dens (-t))) r =
        dilationSelfHellinger (fun t ↦ √(p_dens t)) r := by
      rw [dilationSelfHellinger_def, dilationSelfHellinger_def]
      congr 1
      have hchg := integral_comp_mul_left_rclike (c := (-1 : ℝ)) (by norm_num)
        (fun t ↦ √(p_dens t) * √(p_dens (r * t)))
      simp only [Module.finrank_self, pow_one, norm_neg, norm_one, inv_one, one_mul,
        neg_one_mul, mul_neg] at hchg
      exact hchg
    rwa [heq] at hneg_pos

/-- If `p_dens` is non-negative, integrable, and strictly positive a.e. on $\mathbb{R}$, then
`0 < dilationSelfHellinger (fun t ↦ √(p_dens t)) r` for all $r > 0$. -/
theorem dilationSelfHellinger_pos_of_ae_pos {p_dens : ℝ → ℝ}
    (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_int : Integrable p_dens volume)
    (hpos : ∀ᵐ t ∂volume, 0 < p_dens t) {r : ℝ} (hr : 0 < r) :
    0 < dilationSelfHellinger (fun t ↦ √(p_dens t)) r :=
  dilationSelfHellinger_pos_of_ae_pos_Ioo hp_nn hp_int zero_lt_one
    (Or.inl (ae_restrict_of_ae hpos)) hr

end Papers.arxiv_2312_13920
