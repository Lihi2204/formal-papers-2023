module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Joint Coding-Modulation for Digital Semantic Communications via Variational
   Autoencoder", arXiv:2310.06690 (v2), https://arxiv.org/abs/2310.06690. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2310_06690.Modulation
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gumbel.PDF

/-!
# Score-Function Gradient Estimator and Exact Gumbel-Max Constellation Sampling

This module formalizes the score-function (REINFORCE) gradient identity and the exact Gumbel-Max
categorical and constellation sampling laws from Section III-D (`Differentiable Constellation Symbol
Generation`, Eqs. (14)–(16)) of `arXiv:2310.06690v2` under standard Lean
axioms:

1. **Score-function (REINFORCE) gradient identity**: log-derivative trick and Fréchet derivative
   interchange across discrete codeword sums and joint source-semantic expectations.
2. **Exact Gumbel-Max constellation sampling**: under i.i.d. `TauCeti.Probability.gumbelMeasure 0 1`
   noise, ties have measure zero, strict and weak argmax events have probability `p.weights m₀`,
   and `gumbelSeqSample` pushes `stdGumbelMatMeasure n M` forward to `encoderModulatorMeasure c q`.

## Main declarations

* `Papers.arxiv_2310_06690.fderiv_eq_smul_fderiv_log`, `hasFDerivAt_sum_score`,
  `fderiv_integral_sum_score`: score-function (REINFORCE) gradient identities.
* `Papers.arxiv_2310_06690.stdGumbelVecMeasure`, `stdGumbelMatMeasure`, `oneHot`,
  `stdGumbelVecMeasure_ties_eq_zero`, `stdGumbelMatMeasure_ties_eq_zero`,
  `stdGumbelVecMeasure_strictArgmax`, `stdGumbelVecMeasure_real_strictArgmax`, `gumbelMaxIndex`,
  `gumbelOneHot`, `gumbelSymbolSample`, `gumbelSeqSample`, `map_gumbelMaxIndex_stdGumbelVecMeasure`,
  `map_gumbelSymbolSample_stdGumbelVecMeasure`, `map_gumbelSeqSample_stdGumbelMatMeasure`,
  `integral_encoderModulatorMeasure_eq_gumbelSeqSample`: Gumbel-Max sampling laws.
* `Papers.arxiv_2310_06690.map_bpskGumbelSeqSample`, `bpskScoreEstimator_witness`: concrete BPSK
  sampling and score-function witnesses.

## Source correspondence

* Section III-D, Eq. (14) (`conference_101719.tex`, lines 551–556): `fderiv_eq_smul_fderiv_log`,
  `hasFDerivAt_sum_score`, `fderiv_integral_sum_score`, `bpskScoreEstimator_witness`.
* Section III-D, Eqs. (15)–(16) (`\label{ourSampling}`, lines 573–627): `oneHot`,
  `stdGumbelVecMeasure_ties_eq_zero`, `stdGumbelVecMeasure_real_strictArgmax`, `gumbelMaxIndex`,
  `gumbelOneHot`, `gumbelSymbolSample`, `gumbelSeqSample`, `map_gumbelMaxIndex_stdGumbelVecMeasure`,
  `map_gumbelSymbolSample_stdGumbelVecMeasure`, `map_gumbelSeqSample_stdGumbelMatMeasure`,
  `integral_encoderModulatorMeasure_eq_gumbelSeqSample`, `map_bpskGumbelSeqSample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_06690

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Score-Function (REINFORCE) Gradient Identity -/

/-- Pointwise log-derivative identity $\nabla_\theta p(\theta_0) = p(\theta_0) \nabla_\theta \log
p(\theta_0)$ for a strictly positive Fréchet-differentiable scalar probability `p`. -/
theorem fderiv_eq_smul_fderiv_log {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Θ → ℝ} {θ₀ : Θ} (hp_diff : DifferentiableAt ℝ p θ₀) (hp_pos : 0 < p θ₀) :
    fderiv ℝ p θ₀ = p θ₀ • fderiv ℝ (fun θ ↦ Real.log (p θ)) θ₀ := by
  rw [(hp_diff.hasFDerivAt.log hp_pos.ne').fderiv, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]

/-- Single-input discrete expectation score-function identity: differentiating
$\theta \mapsto \sum_z p_{en}(\theta, x, z) h(z)$ yields
$\sum_z p_{en}(\theta_0, x, z) h(z) \nabla_\theta \log p_{en}(\theta_0, x, z)$. -/
theorem hasFDerivAt_sum_score {Θ X Z : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype Z] (pEn : Θ → X → Z → ℝ) (h : Z → ℝ) {θ₀ : Θ} (x : X)
    (hp_pos : ∀ z : Z, 0 < pEn θ₀ x z)
    (hp_diff : ∀ z : Z, DifferentiableAt ℝ (fun θ ↦ pEn θ x z) θ₀) :
    HasFDerivAt (fun θ ↦ ∑ z : Z, pEn θ x z * h z)
      (∑ z : Z, (pEn θ₀ x z * h z) • fderiv ℝ (fun θ ↦ Real.log (pEn θ x z)) θ₀) θ₀ := by
  have hterm : ∀ z ∈ (Finset.univ : Finset Z), HasFDerivAt (fun θ ↦ pEn θ x z * h z)
      ((pEn θ₀ x z * h z) • fderiv ℝ (fun θ ↦ Real.log (pEn θ x z)) θ₀) θ₀ := fun z _ ↦ by
    have hd := (hp_diff z).hasFDerivAt.const_smul (h z)
    have hfun : (h z • fun θ ↦ pEn θ x z) = fun θ ↦ pEn θ x z * h z := by ext θ; simp [mul_comm]
    rwa [hfun, fderiv_eq_smul_fderiv_log (hp_diff z) (hp_pos z), smul_smul, mul_comm] at hd
  simpa only [Finset.sum_fn] using HasFDerivAt.sum hterm

/-- Score-function (REINFORCE) gradient identity for joint source-semantic expectations:
$\nabla_\theta \mathbb{E}_{p(x, s)} \mathbb{E}_{p_{en}(z \mid x, \theta)}[h(z)] =
\mathbb{E}_{p(x, s)} \mathbb{E}_{p_{en}(z \mid x, \theta)}[h(z) \nabla_\theta \log
p_{en}(z \mid x, \theta)]$. -/
theorem fderiv_integral_sum_score {Θ X S Z : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace X] [MeasurableSpace S] [Fintype Z]
    (μXS : Measure (X × S)) (pEn : Θ → X → Z → ℝ) (h : Z → ℝ) {θ₀ : Θ} {u : Set Θ}
    {bound : X × S → ℝ} (hu : u ∈ 𝓝 θ₀)
    (hp_meas : ∀ᶠ θ in 𝓝 θ₀, ∀ z : Z, AEStronglyMeasurable (fun xs : X × S ↦ pEn θ xs.1 z) μXS)
    (hp_int : Integrable (fun xs : X × S ↦ ∑ z : Z, pEn θ₀ xs.1 z * h z) μXS)
    (hd_meas : ∀ z : Z,
      AEStronglyMeasurable (fun xs : X × S ↦ fderiv ℝ (fun θ ↦ pEn θ xs.1 z) θ₀) μXS)
    (hp_pos : ∀ᵐ xs ∂μXS, ∀ z : Z, 0 < pEn θ₀ xs.1 z)
    (hp_diff : ∀ᵐ xs ∂μXS, ∀ θ ∈ u, ∀ z : Z, DifferentiableAt ℝ (fun θ' ↦ pEn θ' xs.1 z) θ)
    (h_bound : ∀ᵐ xs ∂μXS, ∀ θ ∈ u, ∀ z : Z, ‖fderiv ℝ (fun θ' ↦ pEn θ' xs.1 z) θ‖ ≤ bound xs)
    (hbound_int : Integrable bound μXS) :
    fderiv ℝ (fun θ ↦ ∫ xs, (∑ z : Z, pEn θ xs.1 z * h z) ∂μXS) θ₀ =
      ∫ xs, (∑ z : Z, (pEn θ₀ xs.1 z * h z) •
        fderiv ℝ (fun θ ↦ Real.log (pEn θ xs.1 z)) θ₀) ∂μXS := by
  let F : Θ → X × S → ℝ := fun θ xs ↦ ∑ z : Z, pEn θ xs.1 z * h z
  let F' : Θ → X × S → Θ →L[ℝ] ℝ :=
    fun θ xs ↦ ∑ z : Z, h z • fderiv ℝ (fun θ' ↦ pEn θ' xs.1 z) θ
  let B : X × S → ℝ := fun xs ↦ (∑ z : Z, |h z|) * |bound xs|
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) μXS :=
    hp_meas.mono fun θ hθ ↦ by
      simpa only [F, Finset.sum_fn] using
        Finset.aestronglyMeasurable_sum Finset.univ fun z _ ↦ (hθ z).mul_const (h z)
  have hF'_meas : AEStronglyMeasurable (F' θ₀) μXS := by
    simpa only [F', Finset.sum_fn, Pi.smul_apply] using
      Finset.aestronglyMeasurable_sum Finset.univ fun z _ ↦ (hd_meas z).const_smul (h z)
  have h_le : ∀ᵐ xs ∂μXS, ∀ θ ∈ u, ‖F' θ xs‖ ≤ B xs := by
    filter_upwards [h_bound] with xs hxs θ hθ
    refine (norm_sum_le (Finset.univ : Finset Z) _).trans ?_
    rw [show B xs = ∑ z : Z, |h z| * |bound xs| by simp [B, Finset.sum_mul]]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hxs θ hθ z).trans (le_abs_self _)) (abs_nonneg _)
  have h_has : ∀ᵐ xs ∂μXS, ∀ θ ∈ u, HasFDerivAt (F · xs) (F' θ xs) θ := by
    filter_upwards [hp_diff] with xs hxs θ hθ
    have hterm : ∀ z ∈ (Finset.univ : Finset Z), HasFDerivAt (fun θ' ↦ pEn θ' xs.1 z * h z)
        (h z • fderiv ℝ (fun θ' ↦ pEn θ' xs.1 z) θ) θ := fun z _ ↦ by
      have hd := (hxs θ hθ z).hasFDerivAt.const_smul (h z)
      rwa [show (h z • fun θ' ↦ pEn θ' xs.1 z) = fun θ' ↦ pEn θ' xs.1 z * h z by
        ext θ'; simp [mul_comm]] at hd
    simpa only [F, F', Finset.sum_fn] using HasFDerivAt.sum hterm
  rw [(hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (bound := B)
    hu hF_meas hp_int hF'_meas h_le (hbound_int.norm.const_mul _) h_has).fderiv]
  refine integral_congr_ae ?_
  filter_upwards [hp_pos, hp_diff] with xs hpos hdiff
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [fderiv_eq_smul_fderiv_log (hdiff θ₀ (mem_of_mem_nhds hu) z) (hpos z), smul_smul, mul_comm]

/-! ### Gumbel-Max Categorical and Constellation Sampling -/

/-- Standard `Gumbel(0, 1)` i.i.d. vector product law on `Fin M → ℝ`. -/
def stdGumbelVecMeasure (M : ℕ) : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ gumbelMeasure 0 1

theorem stdGumbelVecMeasure_def (M : ℕ) :
    stdGumbelVecMeasure M = Measure.pi fun _ ↦ gumbelMeasure 0 1 := rfl

/-- `stdGumbelVecMeasure M` is a probability measure for every `M : ℕ`. -/
instance isProbabilityMeasure_stdGumbelVecMeasure (M : ℕ) :
    IsProbabilityMeasure (stdGumbelVecMeasure M) := by
  let _ : IsProbabilityMeasure (gumbelMeasure 0 1) := isProbabilityMeasure_gumbelMeasure one_pos 0
  rw [stdGumbelVecMeasure_def]; infer_instance

/-- Standard `Gumbel(0, 1)` i.i.d. matrix product law on `Fin n → Fin M → ℝ`. -/
def stdGumbelMatMeasure (n M : ℕ) : Measure (Fin n → Fin M → ℝ) :=
    Measure.pi fun _ ↦ stdGumbelVecMeasure M

theorem stdGumbelMatMeasure_def (n M : ℕ) :
    stdGumbelMatMeasure n M = Measure.pi fun _ ↦ stdGumbelVecMeasure M := rfl

/-- `stdGumbelMatMeasure n M` is a probability measure for all `n, M : ℕ`. -/
instance isProbabilityMeasure_stdGumbelMatMeasure (n M : ℕ) :
    IsProbabilityMeasure (stdGumbelMatMeasure n M) := by
  rw [stdGumbelMatMeasure_def]; infer_instance

/-- Standard basis one-hot vector on `Fin M` placing `1` at index `m` and `0` elsewhere. -/
def oneHot {M : ℕ} (m : Fin M) : Fin M → ℝ := Pi.single m 1

theorem oneHot_def {M : ℕ} (m : Fin M) : oneHot m = Pi.single m 1 := rfl

@[simp, grind =]
theorem oneHot_apply {M : ℕ} (m k : Fin M) : oneHot m k = if k = m then 1 else 0 :=
  Pi.single_apply m (1 : ℝ) k

/-- Distinct category indices produce distinct one-hot vectors. -/
theorem oneHot_injective {M : ℕ} : Function.Injective (@oneHot M) := fun m₁ m₂ h ↦ by
  simpa [oneHot_apply] using congr_fun h m₁

/-- Coordinates of any one-hot vector sum to `1`. -/
theorem sum_oneHot {M : ℕ} (m : Fin M) : ∑ k : Fin M, oneHot m k = 1 := by
  simp [oneHot_apply]

/-- Complex inner product of `oneHot m` with a constellation vector `c` selects `c m`. -/
theorem sum_oneHot_mul_complex {M : ℕ} (c : Fin M → ℂ) (m : Fin M) :
    ∑ k : Fin M, (oneHot m k : ℂ) * c k = c m := by
  rw [Finset.sum_eq_single m]
  · simp [oneHot_apply]
  · intro k _ hkm; simp [oneHot_apply, hkm]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

private lemma gumbelMeasure_zero_one_singleton (x : ℝ) : gumbelMeasure 0 1 {x} = 0 := by
  rw [gumbelMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

private lemma gumbelMeasure_zero_one_Iio (x : ℝ) :
    gumbelMeasure 0 1 (Iio x) = ENNReal.ofReal (Real.exp (-Real.exp (-x))) := by
  rw [measure_congr (Iio_ae_eq_Iic' (gumbelMeasure_zero_one_singleton x)),
    gumbelMeasure_Iic one_pos 0 x]; simp

private lemma stdGumbelVecMeasure_pair_tie_eq_zero {M : ℕ} (a : Fin M → ℝ) {m₁ m₂ : Fin M}
    (hne : m₁ ≠ m₂) :
    stdGumbelVecMeasure M {τ : Fin M → ℝ | τ m₁ + a m₁ = τ m₂ + a m₂} = 0 := by
  let _ : IsProbabilityMeasure (gumbelMeasure 0 1) := isProbabilityMeasure_gumbelMeasure one_pos 0
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ m₁))
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) m₁
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ gumbelMeasure 0 1) m₁).symm
  let S : Set (Fin (K + 1) → ℝ) := {τ | τ m₁ + a m₁ = τ m₂ + a m₂}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((measurable_pi_apply m₁).add_const _) ((measurable_pi_apply m₂).add_const _)
  rw [stdGumbelVecMeasure_def, ← hmp.map_eq, Measure.map_apply e.symm.measurable hS,
    Measure.prod_apply_symm (e.symm.measurable hS)]
  have hfibre : ∀ w : Fin K → ℝ,
      gumbelMeasure 0 1 ((fun t ↦ (t, w)) ⁻¹' (e.symm ⁻¹' S)) = 0 := fun w ↦ by
    have hsub : (fun t ↦ (t, w)) ⁻¹' (e.symm ⁻¹' S) = {w j + a m₂ - a m₁} := by
      ext t; simp only [mem_preimage, S, mem_ofPred_eq, mem_singleton_iff, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same, ← hj, Fin.insertNth_apply_succAbove]
      constructor <;> intro h <;> linarith
    rw [hsub, gumbelMeasure_zero_one_singleton]
  simp [hfibre]

/-- Under `stdGumbelVecMeasure M`, ties between shifted coordinates `τ m₁ + a m₁ = τ m₂ + a m₂`
(`m₁ ≠ m₂`) occur with measure zero. -/
theorem stdGumbelVecMeasure_ties_eq_zero {M : ℕ} (a : Fin M → ℝ) :
    stdGumbelVecMeasure M {τ : Fin M → ℝ | ∃ m₁ m₂, m₁ ≠ m₂ ∧ τ m₁ + a m₁ = τ m₂ + a m₂} = 0 := by
  have heq : {τ : Fin M → ℝ | ∃ m₁ m₂, m₁ ≠ m₂ ∧ τ m₁ + a m₁ = τ m₂ + a m₂} =
      ⋃ p : {p : Fin M × Fin M // p.1 ≠ p.2}, {τ | τ p.1.1 + a p.1.1 = τ p.1.2 + a p.1.2} := by
    ext τ; simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, Prod.exists]; tauto
  rw [heq]; exact measure_iUnion_null fun p ↦ stdGumbelVecMeasure_pair_tie_eq_zero a p.2

/-- Under `stdGumbelMatMeasure n M`, ties in any symbol slot `i : Fin n` occur with measure zero. -/
theorem stdGumbelMatMeasure_ties_eq_zero {n M : ℕ} (a : Fin n → Fin M → ℝ) :
    stdGumbelMatMeasure n M
      {τ : Fin n → Fin M → ℝ | ∃ i m₁ m₂, m₁ ≠ m₂ ∧ τ i m₁ + a i m₁ = τ i m₂ + a i m₂} = 0 := by
  have heq : {τ : Fin n → Fin M → ℝ | ∃ i m₁ m₂, m₁ ≠ m₂ ∧ τ i m₁ + a i m₁ = τ i m₂ + a i m₂} =
      ⋃ i : Fin n, (fun τ : Fin n → Fin M → ℝ ↦ τ i) ⁻¹'
        {v : Fin M → ℝ | ∃ m₁ m₂, m₁ ≠ m₂ ∧ v m₁ + a i m₁ = v m₂ + a i m₂} := by ext τ; simp
  rw [heq]; refine measure_iUnion_null fun i ↦ ?_
  have hmeas : MeasurableSet
      {v : Fin M → ℝ | ∃ m₁ m₂, m₁ ≠ m₂ ∧ v m₁ + a i m₁ = v m₂ + a i m₂} := by
    rw [show {v : Fin M → ℝ | ∃ m₁ m₂, m₁ ≠ m₂ ∧ v m₁ + a i m₁ = v m₂ + a i m₂} =
        ⋃ p : {p : Fin M × Fin M // p.1 ≠ p.2},
          {v : Fin M → ℝ | v p.1.1 + a i p.1.1 = v p.1.2 + a i p.1.2} by
      ext v; simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, Prod.exists]; tauto]
    exact MeasurableSet.iUnion fun p ↦ measurableSet_eq_fun
      ((measurable_pi_apply p.1.1).add_const _) ((measurable_pi_apply p.1.2).add_const _)
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ stdGumbelVecMeasure M) i
  rw [← stdGumbelMatMeasure_def] at hmp
  rw [← Measure.map_apply (measurable_pi_apply i) hmeas, hmp.map_eq,
    stdGumbelVecMeasure_ties_eq_zero]

/-- Exact Gumbel-Max strict-argmax probability: for strictly positive simplex weights `p`, the event
`{τ | ∀ m ≠ m₀, τ m + Real.log (p.weights m) < τ m₀ + Real.log (p.weights m₀)}` has
`stdGumbelVecMeasure M`-measure `p.weights m₀`. -/
theorem stdGumbelVecMeasure_strictArgmax {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M))
    (hp : ∀ m, 0 < p.weights m) (m₀ : Fin M) :
    stdGumbelVecMeasure M
      {τ : Fin M → ℝ | ∀ m ≠ m₀,
        τ m + Real.log (p.weights m) < τ m₀ + Real.log (p.weights m₀)} = p.weights m₀ := by
  let _ : IsProbabilityMeasure (gumbelMeasure 0 1) := isProbabilityMeasure_gumbelMeasure one_pos 0
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  let q : Fin (K + 1) → ℝ := fun m ↦ (p.weights m : ℝ)
  have hq_pos : ∀ m, 0 < q m := fun m ↦ NNReal.coe_pos.mpr (hp m)
  have hq_sum : ∑ j : Fin K, q (m₀.succAbove j) = 1 - q m₀ := by
    have htot : ∑ m : Fin (K + 1), q m = 1 := by
      simpa only [q, NNReal.coe_sum, NNReal.coe_one] using
        congr_arg ((↑) : ℝ≥0 → ℝ) p.total_of_fintype
    linarith [m₀.sum_univ_succAbove q]
  let S : Set (Fin (K + 1) → ℝ) :=
    {τ | ∀ m ≠ m₀, τ m + Real.log (q m) < τ m₀ + Real.log (q m₀)}
  have hS_open : IsOpen S := by
    rw [show S = ⋂ j : Fin K, {τ : Fin (K + 1) → ℝ |
        τ (m₀.succAbove j) + Real.log (q (m₀.succAbove j)) < τ m₀ + Real.log (q m₀)} by
      ext τ; simp only [S, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j ↦ h _ (m₀.succAbove_ne j), fun h m hm ↦ by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm; exact h j⟩]
    exact isOpen_iInter_of_finite fun _ ↦
      isOpen_lt ((continuous_apply _).add continuous_const)
        ((continuous_apply _).add continuous_const)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) m₀
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ gumbelMeasure 0 1) m₀).symm
  change stdGumbelVecMeasure (K + 1) S = p.weights m₀
  rw [stdGumbelVecMeasure_def, ← hmp.map_eq,
    Measure.map_apply e.symm.measurable hS_open.measurableSet,
    Measure.prod_apply (e.symm.measurable hS_open.measurableSet)]
  have hslice : ∀ t : ℝ,
      (Measure.pi fun _ : Fin K ↦ gumbelMeasure 0 1) (Prod.mk t ⁻¹' (e.symm ⁻¹' S)) =
        ENNReal.ofReal (Real.exp (-(((1 - q m₀) / q m₀) * Real.exp (-t)))) := fun t ↦ by
    have hpre : Prod.mk t ⁻¹' (e.symm ⁻¹' S) =
        Set.univ.pi fun j : Fin K ↦ Iio (t + Real.log (q m₀) - Real.log (q (m₀.succAbove j))) := by
      ext w; simp only [mem_preimage, S, mem_ofPred_eq, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, mem_univ_pi, mem_Iio]
      refine ⟨fun h j ↦ ?_, fun h m hm ↦ ?_⟩
      · have hj := h (m₀.succAbove j) (m₀.succAbove_ne j)
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hj; linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]; linarith [h j]
    rw [hpre, Measure.pi_pi]
    simp_rw [gumbelMeasure_zero_one_Iio]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
    congr 2
    have hterm : ∀ j : Fin K,
        -Real.exp (-(t + Real.log (q m₀) - Real.log (q (m₀.succAbove j)))) =
          -(q (m₀.succAbove j) / q m₀ * Real.exp (-t)) := fun j ↦ by
      rw [show -(t + Real.log (q m₀) - Real.log (q (m₀.succAbove j))) =
          (Real.log (q (m₀.succAbove j)) - Real.log (q m₀)) + (-t) by ring,
        Real.exp_add, Real.exp_sub, Real.exp_log (hq_pos _), Real.exp_log (hq_pos m₀)]
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div, hq_sum]
  simp_rw [hslice]
  have hmeas_rhs : Measurable
      (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(((1 - q m₀) / q m₀) * Real.exp (-t))))) := by
    fun_prop
  rw [gumbelMeasure_eq_withDensity 0 1,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gumbelPDF 0 1).aemeasurable
      hmeas_rhs.aemeasurable]
  have hpoint : ∀ t : ℝ,
      gumbelPDF 0 1 t * ENNReal.ofReal (Real.exp (-(((1 - q m₀) / q m₀) * Real.exp (-t)))) =
        (p.weights m₀ : ℝ≥0∞) * gumbelPDF (-Real.log (q m₀)) 1 t := fun t ↦ by
    have hq0_ne : q m₀ ≠ 0 := (hq_pos m₀).ne'
    have hpdf : gumbelPDFReal 0 1 t * Real.exp (-(((1 - q m₀) / q m₀) * Real.exp (-t))) =
        q m₀ * gumbelPDFReal (-Real.log (q m₀)) 1 t := by
      rw [gumbelPDFReal_of_pos one_pos 0 t, gumbelPDFReal_of_pos one_pos (-Real.log (q m₀)) t]
      simp only [sub_zero, div_one, sub_neg_eq_add]
      have h1 : Real.exp (-(t + Real.log (q m₀))) = Real.exp (-t) / q m₀ := by
        simp only [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (hq_pos m₀), div_eq_mul_inv]
      rw [h1, mul_assoc (Real.exp (-t)), ← Real.exp_add, ← mul_assoc, mul_div_cancel₀ _ hq0_ne]
      congr 2; field_simp [hq0_ne]; ring
    rw [gumbelPDF_eq_ofReal, gumbelPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (gumbelPDFReal_nonneg 0 1 t), hpdf,
      ENNReal.ofReal_mul (hq_pos m₀).le, ENNReal.ofReal_coe_nnreal]
  refine (lintegral_congr hpoint).trans ?_
  rw [lintegral_const_mul _ (measurable_gumbelPDF _ 1),
    lintegral_gumbelPDF_eq_one one_pos (-Real.log (q m₀)), mul_one]

/-- Real-valued probability mass of the Gumbel-Max strict-argmax event for category `m₀`. -/
theorem stdGumbelVecMeasure_real_strictArgmax {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M))
    (hp : ∀ m, 0 < p.weights m) (m₀ : Fin M) :
    (stdGumbelVecMeasure M).real
      {τ : Fin M → ℝ | ∀ m ≠ m₀,
        τ m + Real.log (p.weights m) < τ m₀ + Real.log (p.weights m₀)} = p.weights m₀ := by
  rw [measureReal_def, stdGumbelVecMeasure_strictArgmax p hp m₀, ENNReal.coe_toReal]

/-- Exact Gumbel-Max weak-argmax (`≤`) probability for category `m₀`. -/
theorem stdGumbelVecMeasure_weakArgmax {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M))
    (hp : ∀ m, 0 < p.weights m) (m₀ : Fin M) :
    stdGumbelVecMeasure M
      {τ : Fin M → ℝ | ∀ m ≠ m₀,
        τ m + Real.log (p.weights m) ≤ τ m₀ + Real.log (p.weights m₀)} = p.weights m₀ := by
  let a : Fin M → ℝ := fun m ↦ Real.log (p.weights m)
  let S : Set (Fin M → ℝ) := {τ | ∀ m ≠ m₀, τ m + a m < τ m₀ + a m₀}
  let W : Set (Fin M → ℝ) := {τ | ∀ m ≠ m₀, τ m + a m ≤ τ m₀ + a m₀}
  have hdiff : W \ S ⊆ {τ | ∃ m₁ m₂, m₁ ≠ m₂ ∧ τ m₁ + a m₁ = τ m₂ + a m₂} := by
    intro τ ⟨hW, hS⟩; simp only [S, mem_ofPred_eq] at hS; push Not at hS
    obtain ⟨m, hm, hle⟩ := hS; exact ⟨m, m₀, hm, le_antisymm (hW m hm) hle⟩
  have hnull : stdGumbelVecMeasure M (W \ S) = 0 :=
    measure_mono_null hdiff (stdGumbelVecMeasure_ties_eq_zero a)
  have hcov : W ⊆ S ∪ W \ S := fun τ hτ ↦ by
    by_cases h : τ ∈ S; exacts [Or.inl h, Or.inr ⟨hτ, h⟩]
  have hle : stdGumbelVecMeasure M W ≤ stdGumbelVecMeasure M S := by
    simpa only [hnull, add_zero] using
      (measure_mono (μ := stdGumbelVecMeasure M) hcov).trans (measure_union_le S (W \ S))
  exact (le_antisymm hle
    (measure_mono (μ := stdGumbelVecMeasure M) fun τ hτ m hm ↦ (hτ m hm).le)).trans
    (stdGumbelVecMeasure_strictArgmax p hp m₀)

/-- Measurable Gumbel-Max category selector returning the least index in `Fin M` maximizing
`m ↦ τ m + Real.log (p.weights m)`. -/
def gumbelMaxIndex {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M)) (τ : Fin M → ℝ) : Fin M :=
  let s := Finset.univ.filter fun m : Fin M ↦
    Finset.univ.sup' Finset.univ_nonempty (fun k ↦ τ k + Real.log (p.weights k)) ≤
      τ m + Real.log (p.weights m)
  have hs : s.Nonempty := by
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin M ↦ τ k + Real.log (p.weights k))
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hsup.le⟩⟩
  s.min' hs

/-- Exact tie-breaking characterization of `gumbelMaxIndex`. -/
theorem gumbelMaxIndex_eq_iff {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M))
    (τ : Fin M → ℝ) (m₀ : Fin M) :
    gumbelMaxIndex p τ = m₀ ↔
      (∀ k : Fin M, τ k + Real.log (p.weights k) ≤ τ m₀ + Real.log (p.weights m₀)) ∧
        ∀ k < m₀, τ k + Real.log (p.weights k) < τ m₀ + Real.log (p.weights m₀) := by
  let f : Fin M → ℝ := fun k ↦ τ k + Real.log (p.weights k)
  simp only [gumbelMaxIndex, Finset.min'_eq_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm₀, hmin⟩
    have hle : ∀ k : Fin M, f k ≤ f m₀ :=
      fun k ↦ (Finset.le_sup' f (Finset.mem_univ k)).trans hm₀
    exact ⟨hle, fun k hk ↦ lt_of_le_of_ne (hle k) fun heq ↦
      (not_le_of_gt hk) (hmin k (hm₀.trans heq.symm.le))⟩
  · rintro ⟨hle, hlt⟩
    refine ⟨Finset.sup'_le Finset.univ_nonempty f fun k _ ↦ hle k, ?_⟩
    exact fun k hk ↦ not_lt.mp fun hkm ↦
      not_lt_of_ge ((Finset.le_sup' f (Finset.mem_univ m₀)).trans hk) (hlt k hkm)

/-- Whenever `m₀` strictly maximizes `k ↦ τ k + Real.log (p.weights k)`,
`gumbelMaxIndex p τ = m₀`. -/
theorem gumbelMaxIndex_eq_of_strict_max {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M))
    {τ : Fin M → ℝ} {m₀ : Fin M}
    (hmax : ∀ k ≠ m₀, τ k + Real.log (p.weights k) < τ m₀ + Real.log (p.weights m₀)) :
    gumbelMaxIndex p τ = m₀ :=
  (gumbelMaxIndex_eq_iff p τ m₀).mpr ⟨fun k ↦ by
    rcases eq_or_ne k m₀ with rfl | hne; exacts [le_rfl, (hmax k hne).le],
    fun k hk ↦ hmax k hk.ne⟩

/-- Measurability of the category selector `gumbelMaxIndex p`. -/
@[fun_prop]
theorem measurable_gumbelMaxIndex {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M)) :
    Measurable (gumbelMaxIndex p) := by
  refine measurable_to_countable' fun m₀ ↦ ?_
  rw [show gumbelMaxIndex p ⁻¹' {m₀} =
      (⋂ k : Fin M,
        {τ : Fin M → ℝ | τ k + Real.log (p.weights k) ≤ τ m₀ + Real.log (p.weights m₀)}) ∩
      ⋂ k : {k : Fin M // k < m₀},
        {τ : Fin M → ℝ | τ k.1 + Real.log (p.weights k.1) < τ m₀ + Real.log (p.weights m₀)} by
    ext τ; simp [gumbelMaxIndex_eq_iff]]
  exact (MeasurableSet.iInter fun k ↦ measurableSet_le
      ((measurable_pi_apply k).add_const _) ((measurable_pi_apply m₀).add_const _)).inter
    (MeasurableSet.iInter fun k ↦ measurableSet_lt
      ((measurable_pi_apply k.1).add_const _) ((measurable_pi_apply m₀).add_const _))

/-- One-hot Gumbel-Max categorical sampler `oneHot (gumbelMaxIndex p τ)` on `Fin M → ℝ`. -/
def gumbelOneHot {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M)) (τ : Fin M → ℝ) : Fin M → ℝ :=
  oneHot (gumbelMaxIndex p τ)

theorem gumbelOneHot_def {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M)) (τ : Fin M → ℝ) :
    gumbelOneHot p τ = oneHot (gumbelMaxIndex p τ) := rfl

@[simp, grind =]
theorem sum_gumbelOneHot {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M)) (τ : Fin M → ℝ) :
    ∑ m : Fin M, gumbelOneHot p τ m = 1 := sum_oneHot (gumbelMaxIndex p τ)

/-- Single-symbol Gumbel-Max constellation sampler
$\mathbf{c}^T \cdot \mathrm{one\text{-}hot}(\mathrm{argmax}_m [\tau_m + \log p_m])$. -/
def gumbelSymbolSample {M : ℕ} [NeZero M] (c : Fin M → ℂ) (p : StdSimplex ℝ≥0 (Fin M))
    (τ : Fin M → ℝ) : ℂ := ∑ m : Fin M, (gumbelOneHot p τ m : ℂ) * c m

theorem gumbelSymbolSample_def {M : ℕ} [NeZero M] (c : Fin M → ℂ) (p : StdSimplex ℝ≥0 (Fin M))
    (τ : Fin M → ℝ) : gumbelSymbolSample c p τ = ∑ m : Fin M, (gumbelOneHot p τ m : ℂ) * c m := rfl

@[simp, grind =]
theorem gumbelSymbolSample_eq {M : ℕ} [NeZero M] (c : Fin M → ℂ) (p : StdSimplex ℝ≥0 (Fin M))
    (τ : Fin M → ℝ) : gumbelSymbolSample c p τ = c (gumbelMaxIndex p τ) :=
  sum_oneHot_mul_complex c (gumbelMaxIndex p τ)

/-- Measurability of `gumbelSymbolSample c p`. -/
@[fun_prop]
theorem measurable_gumbelSymbolSample {M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (p : StdSimplex ℝ≥0 (Fin M)) : Measurable (gumbelSymbolSample c p) := by
  have heq : gumbelSymbolSample c p = c ∘ gumbelMaxIndex p := funext (gumbelSymbolSample_eq c p)
  rw [heq]; exact (measurable_of_finite c).comp (measurable_gumbelMaxIndex p)

/-- Multi-symbol `n`-codeword Gumbel-Max constellation sampler on `Fin n → ℂ`. -/
def gumbelSeqSample {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) (τ : Fin n → Fin M → ℝ) : Fin n → ℂ :=
  fun i ↦ gumbelSymbolSample c (q i) (τ i)

theorem gumbelSeqSample_def {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) (τ : Fin n → Fin M → ℝ) :
    gumbelSeqSample c q τ = fun i ↦ gumbelSymbolSample c (q i) (τ i) := rfl

@[simp, grind =]
theorem gumbelSeqSample_apply {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) (τ : Fin n → Fin M → ℝ) (i : Fin n) :
    gumbelSeqSample c q τ i = gumbelSymbolSample c (q i) (τ i) := rfl

/-- Measurability of `gumbelSeqSample c q`. -/
@[fun_prop]
theorem measurable_gumbelSeqSample {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) : Measurable (gumbelSeqSample c q) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_gumbelSymbolSample c (q i)).comp (measurable_pi_apply i)

/-- Gumbel-Max categorical theorem: for strictly positive simplex weights `p`, pushing
`stdGumbelVecMeasure M` forward along `gumbelMaxIndex p` yields `categoricalMeasure p`. -/
theorem map_gumbelMaxIndex_stdGumbelVecMeasure {M : ℕ} [NeZero M] (p : StdSimplex ℝ≥0 (Fin M))
    (hp : ∀ m, 0 < p.weights m) :
    (stdGumbelVecMeasure M).map (gumbelMaxIndex p) = categoricalMeasure p := by
  refine Measure.ext_of_singleton fun m₀ ↦ ?_
  rw [Measure.map_apply (measurable_gumbelMaxIndex p) (measurableSet_singleton m₀),
    categoricalMeasure_singleton]
  have hlow : {τ : Fin M → ℝ | ∀ m ≠ m₀,
      τ m + Real.log (p.weights m) < τ m₀ + Real.log (p.weights m₀)} ⊆
      gumbelMaxIndex p ⁻¹' {m₀} := fun _ hτ ↦ gumbelMaxIndex_eq_of_strict_max p hτ
  have hhigh : gumbelMaxIndex p ⁻¹' {m₀} ⊆ {τ : Fin M → ℝ | ∀ m ≠ m₀,
      τ m + Real.log (p.weights m) ≤ τ m₀ + Real.log (p.weights m₀)} :=
    fun τ hτ m _ ↦ ((gumbelMaxIndex_eq_iff p τ m₀).mp hτ).1 m
  exact le_antisymm ((measure_mono hhigh).trans_eq (stdGumbelVecMeasure_weakArgmax p hp m₀))
    ((stdGumbelVecMeasure_strictArgmax p hp m₀).symm.trans_le (measure_mono hlow))

/-- Single-symbol Gumbel-Max law: pushing `stdGumbelVecMeasure M` forward along
`gumbelSymbolSample c p` yields `symbolModulatorMeasure c p`. -/
theorem map_gumbelSymbolSample_stdGumbelVecMeasure {M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (p : StdSimplex ℝ≥0 (Fin M)) (hp : ∀ m, 0 < p.weights m) :
    (stdGumbelVecMeasure M).map (gumbelSymbolSample c p) = symbolModulatorMeasure c p := by
  have heq : gumbelSymbolSample c p = c ∘ gumbelMaxIndex p := funext (gumbelSymbolSample_eq c p)
  rw [heq, ← Measure.map_map (measurable_of_finite c) (measurable_gumbelMaxIndex p),
    map_gumbelMaxIndex_stdGumbelVecMeasure p hp, symbolModulatorMeasure_def]

/-- Exact multi-symbol Gumbel-Max constellation distribution match: pushing `stdGumbelMatMeasure`
forward along `gumbelSeqSample c q` equals `encoderModulatorMeasure c q`. -/
theorem map_gumbelSeqSample_stdGumbelMatMeasure {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) (hq : ∀ i m, 0 < (q i).weights m) :
    (stdGumbelMatMeasure n M).map (gumbelSeqSample c q) = encoderModulatorMeasure c q := by
  rw [stdGumbelMatMeasure_def, funext (gumbelSeqSample_def c q), encoderModulatorMeasure_def]
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin n ↦ stdGumbelVecMeasure M)
    (f := fun i ↦ gumbelSymbolSample c (q i))
    fun i ↦ (measurable_gumbelSymbolSample c (q i)).aemeasurable
  simpa only [fun i ↦ map_gumbelSymbolSample_stdGumbelVecMeasure c (q i) (hq i)] using hmap

/-- Expectation reparameterization under Gumbel-Max constellation sampling: for any function
`h : (Fin n → ℂ) → ℝ`, its expectation under `encoderModulatorMeasure c q` equals its expectation
under `stdGumbelMatMeasure n M` composed with `gumbelSeqSample c q`. -/
theorem integral_encoderModulatorMeasure_eq_gumbelSeqSample {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) (hq : ∀ i m, 0 < (q i).weights m)
    (h : (Fin n → ℂ) → ℝ) :
    ∫ z, h z ∂encoderModulatorMeasure c q =
      ∫ τ, h (gumbelSeqSample c q τ) ∂stdGumbelMatMeasure n M := by
  have hm : AEStronglyMeasurable h (encoderModulatorMeasure c q) := by
    rw [encoderModulatorMeasure_eq_sum_dirac, ← Measure.sum_fintype,
      aestronglyMeasurable_sum_measure_iff]
    exact fun m ↦ ((stronglyMeasurable_const
      (b := h (fun i ↦ c (m i)))).aestronglyMeasurable.congr
      (by simp [EventuallyEq, ae_dirac_eq])).smul_measure _
  rw [← map_gumbelSeqSample_stdGumbelMatMeasure c q hq] at hm ⊢
  exact integral_map (measurable_gumbelSeqSample c q).aemeasurable hm

/-! ### Concrete Non-Degenerate BPSK Sampling and Score-Function Witnesses -/

/-- For interior BPSK `+1` probabilities `q i ∈ (0, 1)`, Gumbel-Max sampling on
`bpskConstellation = ![1, -1]` pushes `stdGumbelMatMeasure n 2` forward to `bpskEncoderMeasure`. -/
theorem map_bpskGumbelSeqSample {n : ℕ} (q : Fin n → ℝ)
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) :
    (stdGumbelMatMeasure n 2).map
      (gumbelSeqSample bpskConstellation
        (fun i ↦ bernoulliSimplex (q i) (hq0 i).le (hq1 i).le)) =
      bpskEncoderMeasure q (fun i ↦ (hq0 i).le) (fun i ↦ (hq1 i).le) := by
  refine map_gumbelSeqSample_stdGumbelMatMeasure bpskConstellation _ fun i ↦ ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [← NNReal.coe_pos, coe_weights_bernoulliSimplex_zero]; exact hq0 i
  · rw [← NNReal.coe_pos, coe_weights_bernoulliSimplex_one]; linarith [hq1 i]

private lemma bpskParam_diff_and_norm (θ : ℝ) :
    (∀ m : Fin 2, DifferentiableAt ℝ (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) m) θ) ∧
      ∀ m : Fin 2, ‖fderiv ℝ (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) m) θ‖ ≤ 1 := by
  have hd0 : HasFDerivAt (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) 0)
      (ContinuousLinearMap.id ℝ ℝ) θ := hasFDerivAt_id θ
  have hd1 : HasFDerivAt (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) 1)
      (0 - ContinuousLinearMap.id ℝ ℝ) θ := (hasFDerivAt_const (1 : ℝ) θ).sub (hasFDerivAt_id θ)
  refine ⟨Fin.forall_fin_two.mpr ⟨hd0.differentiableAt, hd1.differentiableAt⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [hd0.fderiv]; exact ContinuousLinearMap.norm_id_le
  · rw [hd1.fderiv, zero_sub, norm_neg]; exact ContinuousLinearMap.norm_id_le

/-- Concrete non-uniform BPSK (`θ₀ = 1 / 3`) witness for the score-function estimator: the
REINFORCE identity holds on `Ioo (1 / 6) (5 / 6)` and evaluates to the nonzero slope `2`. -/
theorem bpskScoreEstimator_witness :
    let μXS : Measure (Unit × Unit) := Measure.dirac ((), ())
    let pEn : ℝ → Unit → Fin 2 → ℝ := fun θ _ ↦ ![θ, 1 - θ]
    let h : Fin 2 → ℝ := ![1, -1]
    fderiv ℝ (fun θ ↦ ∫ xs, (∑ m : Fin 2, pEn θ xs.1 m * h m) ∂μXS) (1 / 3) =
        ∫ xs, (∑ m : Fin 2, (pEn (1 / 3) xs.1 m * h m) •
          fderiv ℝ (fun θ ↦ Real.log (pEn θ xs.1 m)) (1 / 3)) ∂μXS ∧
      fderiv ℝ (fun θ ↦ ∫ xs, (∑ m : Fin 2, pEn θ xs.1 m * h m) ∂μXS) (1 / 3) 1 = 2 := by
  intro μXS pEn h
  have hu : Ioo (1 / 6 : ℝ) (5 / 6) ∈ 𝓝 (1 / 3 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hid := fderiv_integral_sum_score μXS pEn h (u := Ioo (1 / 6) (5 / 6)) (bound := fun _ ↦ 1)
    hu (Eventually.of_forall fun θ m ↦
      (stronglyMeasurable_const (b := pEn θ () m)).aestronglyMeasurable)
    Integrable.of_finite
    (fun m ↦ (stronglyMeasurable_const
      (b := fderiv ℝ (fun θ ↦ pEn θ () m) (1 / 3))).aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ Fin.forall_fin_two.mpr ⟨by norm_num [pEn], by norm_num [pEn]⟩)
    (ae_of_all _ fun _ θ _ m ↦ (bpskParam_diff_and_norm θ).1 m)
    (ae_of_all _ fun _ θ _ m ↦ (bpskParam_diff_and_norm θ).2 m)
    Integrable.of_finite
  refine ⟨hid, ?_⟩
  have hint : (fun θ : ℝ ↦ ∫ xs, (∑ m : Fin 2, pEn θ xs.1 m * h m) ∂μXS) =
      fun θ ↦ 2 * θ - 1 := by ext θ; simp [μXS, pEn, h, Fin.sum_univ_two]; ring
  have hd : HasFDerivAt (fun θ : ℝ ↦ 2 * θ - 1) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 / 3) :=
    (((hasFDerivAt_id (1 / 3 : ℝ)).const_smul (2 : ℝ)).sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ by simp)
  rw [hint, hd.fderiv]; simp

end Papers.arxiv_2310_06690
