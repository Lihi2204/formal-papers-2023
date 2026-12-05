module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.MultiMarginalOT

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Entropic Multi-Marginal Kantorovich Duality and the Schrödinger System

This module formalizes the entropic Kantorovich dual (`entropicDual`), its log-sum-exp
reformulation (`entropicDualLSE`), their equivalence (`entropicDual_eq_entropicDualLSE`),
entropic weak duality (`entropicDualLSEValue_le_of_isMultiCoupling`, `entropicDualLSE_le_motEps`),
the Gibbs plan (`gibbsPlan`), the Schrödinger potential condition (`IsSchroedingerPotential`),
equivalence with the Schrödinger system (`isSchroedingerPotential_iff_schroedingerSystem`), and
primal-dual optimality of Schrödinger potentials (`isSchroedingerPotential_optimality`) from
Section 2 of Nenna and Pegon (2024), formalized under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2307.03023».entropicDualValue`, `Papers.«arxiv-2307.03023».entropicDual`: the
  entropic Kantorovich dual objective and value.
* `Papers.«arxiv-2307.03023».entropicDualLSEValue`, `Papers.«arxiv-2307.03023».entropicDualLSE`:
  the log-sum-exp entropic Kantorovich dual objective and value.
* `Papers.«arxiv-2307.03023».gibbsPlan`: the Gibbs density coupling associated with potentials.
* `Papers.«arxiv-2307.03023».IsSchroedingerPotential`: the marginal constraint characterizing
  Schrödinger potentials.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2307_03023

/-! ### Entropic Dual, Log-Sum-Exp Equivalence, and Schrödinger System -/

section EntropicDual

variable {m : ℕ} {X : Fin m → Type*}

/-- The entropic dual objective value (`\label{pb:dual_meot}`). -/
def entropicDualValue [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) : ℝ :=
  ε + ∑ i, ∫ x, φ i x ∂μ i -
    ε * ∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ

/-- Definitional unfolding of `entropicDualValue`. -/
theorem entropicDualValue_def [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) :
    entropicDualValue c ε μ φ = ε + ∑ i, ∫ x, φ i x ∂μ i -
      ε * ∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ :=
  rfl

/-- The entropic Kantorovich dual value `(MD_ε)` (`\label{pb:dual_meot}`). -/
def entropicDual [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) : ℝ :=
  sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
    (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
    v = entropicDualValue c ε μ φ}

/-- Definitional unfolding of `entropicDual`. -/
theorem entropicDual_def [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) :
    entropicDual c ε μ = sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      v = entropicDualValue c ε μ φ} :=
  rfl

/-- The log-sum-exp entropic dual objective value (`\label{pb:dual_meot_lse}`). -/
def entropicDualLSEValue [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) : ℝ :=
  ∑ i, ∫ x, φ i x ∂μ i -
    ε * Real.log (∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ)

/-- Definitional unfolding of `entropicDualLSEValue`. -/
theorem entropicDualLSEValue_def [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) :
    entropicDualLSEValue c ε μ φ = ∑ i, ∫ x, φ i x ∂μ i -
      ε * Real.log (∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ) :=
  rfl

/-- The log-sum-exp entropic Kantorovich dual value `(MD_ε')` (`\label{pb:dual_meot_lse}`). -/
def entropicDualLSE [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) : ℝ :=
  sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
    (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
    v = entropicDualLSEValue c ε μ φ}

/-- Definitional unfolding of `entropicDualLSE`. -/
theorem entropicDualLSE_def [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) :
    entropicDualLSE c ε μ = sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      v = entropicDualLSEValue c ε μ φ} :=
  rfl

/-- Shift invariance of `(MD_ε)` under additive constants summing to zero. -/
theorem entropicDualValue_add_const [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {ε : ℝ} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ∀ i, X i → ℝ} (hφ : ∀ i, Integrable (φ i) (μ i))
    {lam : Fin m → ℝ} (hlam : ∑ i, lam i = 0) :
    entropicDualValue c ε μ (fun i x ↦ φ i x + lam i) = entropicDualValue c ε μ φ := by
  simp only [entropicDualValue_def]
  have hsum_int : ∑ i, ∫ x, (φ i x + lam i) ∂μ i = ∑ i, ∫ x, φ i x ∂μ i := by
    have h1 : ∀ i, ∫ x, (φ i x + lam i) ∂μ i = ∫ x, φ i x ∂μ i + lam i := fun i ↦ by
      rw [integral_add (hφ i) (integrable_const _), integral_const]
      simp
    simp_rw [h1, Finset.sum_add_distrib, hlam, add_zero]
  have hsum_pt : ∀ x : ∀ i, X i, ∑ i, (φ i (x i) + lam i) = ∑ i, φ i (x i) := fun x ↦ by
    rw [Finset.sum_add_distrib, hlam, add_zero]
  simp_rw [hsum_pt]
  rw [hsum_int]

/-- Shift invariance of `(MD_ε')` under arbitrary additive constants. -/
theorem entropicDualLSEValue_add_const [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ∀ i, X i → ℝ} (hφ : ∀ i, Integrable (φ i) (μ i))
    (hexp : Integrable (fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε)) (Measure.pi μ))
    (lam : Fin m → ℝ) :
    entropicDualLSEValue c ε μ (fun i x ↦ φ i x + lam i) = entropicDualLSEValue c ε μ φ := by
  simp only [entropicDualLSEValue_def]
  set L : ℝ := ∑ i, lam i
  have hsum_int : ∑ i, ∫ x, (φ i x + lam i) ∂μ i = ∑ i, ∫ x, φ i x ∂μ i + L := by
    have h1 : ∀ i, ∫ x, (φ i x + lam i) ∂μ i = ∫ x, φ i x ∂μ i + lam i := fun i ↦ by
      rw [integral_add (hφ i) (integrable_const _), integral_const]
      simp
    simp_rw [h1, Finset.sum_add_distrib]
    rfl
  have hexp_shift : (fun x : ∀ i, X i ↦ Real.exp ((∑ i, (φ i (x i) + lam i) - c x) / ε)) =
      fun x ↦ Real.exp (L / ε) * Real.exp ((∑ i, φ i (x i) - c x) / ε) := by
    ext x
    have harg : (∑ i, (φ i (x i) + lam i) - c x) / ε =
        L / ε + (∑ i, φ i (x i) - c x) / ε := by
      rw [Finset.sum_add_distrib]
      ring
    rw [harg, Real.exp_add]
  rw [hsum_int, hexp_shift, integral_const_mul,
    Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hexp).ne', Real.log_exp]
  have hmul : ε * (L / ε) = L := mul_div_cancel₀ L hε.ne'
  linarith

private theorem integrable_exp_gibbs_of_bounded [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i) :
    Integrable (fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε)) (Measure.pi μ) := by
  have hm : Measurable (fun x : ∀ i, X i ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε)) := by
    refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_ hc) ε)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hφm i).comp (measurable_pi_apply i)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Real.exp ((∑ i, C i) / ε)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
  have hsum : ∑ i, φ i (x i) ≤ ∑ i, C i :=
    Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hC i (x i))
  linarith [hc0 x]

private theorem integrable_eval_of_coup [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {φ : ∀ i, X i → ℝ}
    (hφ : ∀ i, Integrable (φ i) (μ i)) (i : Fin m) :
    Integrable (fun x : ∀ j, X j ↦ φ i (x i)) γ := by
  have h1 : Integrable (φ i) (γ.map (Function.eval i)) := hγ.marginal_eq i ▸ hφ i
  exact (integrable_map_measure h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 h1

/-- Entropic weak duality against a single multi-marginal coupling via
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`. -/
theorem entropicDualLSEValue_le_of_isMultiCoupling [NeZero m] [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ∀ i, X i → ℝ} (hφ : ∀ i, Integrable (φ i) (μ i))
    (hexp : Integrable (fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε)) (Measure.pi μ))
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hcγ : Integrable c γ) (hkl : InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤) :
    entropicDualLSEValue c ε μ φ ≤
      ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  let f : (∀ i, X i) → ℝ := fun x ↦ (∑ i, φ i (x i) - c x) / ε
  have hint_comp := integrable_eval_of_coup hγ hφ
  have hf_int : Integrable f γ :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i).sub hcγ).div_const ε
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hexp
  have hdv_real : ∫ x, f x ∂γ - Real.log (∫ x, Real.exp (f x) ∂Measure.pi μ) ≤
      (InformationTheory.klDiv γ (Measure.pi μ)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hkl).1 hdv
  have hf_eq : ∫ x, f x ∂γ = (∑ i, ∫ y, φ i y ∂μ i - ∫ x, c x ∂γ) / ε := by
    simp only [f]
    rw [integral_div, integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i) hcγ,
      integral_finsetSum Finset.univ fun i _ ↦ hint_comp i]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hγ.integral_comp_eval i (hφ i).aestronglyMeasurable
  rw [hf_eq] at hdv_real
  have hmul := mul_le_mul_of_nonneg_left hdv_real hε.le
  rw [mul_sub, mul_div_cancel₀ _ hε.ne'] at hmul
  dsimp [entropicDualLSEValue]
  linarith

private theorem entropicDualLSEValue_le_motEps_of_bounded [NeZero m] [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ))
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i) :
    entropicDualLSEValue c ε μ φ ≤ motEps c ε μ := by
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
    Integrable.of_bound (hφm i).aestronglyMeasurable (C i) (ae_of_all _ (hC i))
  have hexp := integrable_exp_gibbs_of_bounded (μ := μ) hc hc0 hε hφm hC
  rw [motEps_of_pos hε]
  refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
    TauCeti.Measure.isMultiCoupling_pi μ, hint_pi, by simp, by simp⟩ ?_
  rintro w ⟨γ, hγ, hcγ, hkl, rfl⟩
  exact entropicDualLSEValue_le_of_isMultiCoupling hε hφ_int hexp hγ hcγ hkl

private theorem entropicDualValue_le_entropicDualLSEValue_of_bounded
    [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i) :
    entropicDualValue c ε μ φ ≤ entropicDualLSEValue c ε μ φ := by
  have hexp := integrable_exp_gibbs_of_bounded (μ := μ) hc hc0 hε hφm hC
  have hZ : 0 < ∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ :=
    integral_exp_pos hexp
  have hlog := Real.log_le_sub_one_of_pos hZ
  simp only [entropicDualValue_def, entropicDualLSEValue_def]
  nlinarith

private theorem entropicDualValue_eq_of_ae_eq [∀ i, MeasurableSpace (X i)]
    {c c' : (∀ i, X i) → ℝ} {ε : ℝ} {μ : ∀ i, Measure (X i)}
    (hcc' : c =ᵐ[Measure.pi μ] c') (φ : ∀ i, X i → ℝ) :
    entropicDualValue c ε μ φ = entropicDualValue c' ε μ φ := by
  simp only [entropicDualValue_def]
  have hint : ∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ =
      ∫ x, Real.exp ((∑ i, φ i (x i) - c' x) / ε) ∂Measure.pi μ := by
    refine integral_congr_ae ?_
    filter_upwards [hcc'] with x hx
    rw [hx]
  rw [hint]

private theorem entropicDualLSEValue_eq_of_ae_eq [∀ i, MeasurableSpace (X i)]
    {c c' : (∀ i, X i) → ℝ} {ε : ℝ} {μ : ∀ i, Measure (X i)}
    (hcc' : c =ᵐ[Measure.pi μ] c') (φ : ∀ i, X i → ℝ) :
    entropicDualLSEValue c ε μ φ = entropicDualLSEValue c' ε μ φ := by
  simp only [entropicDualLSEValue_def]
  have hint : ∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ =
      ∫ x, Real.exp ((∑ i, φ i (x i) - c' x) / ε) ∂Measure.pi μ := by
    refine integral_congr_ae ?_
    filter_upwards [hcc'] with x hx
    rw [hx]
  rw [hint]

private theorem motEps_eq_of_ae_eq [∀ i, MeasurableSpace (X i)]
    {c c' : (∀ i, X i) → ℝ} {ε : ℝ} (hε : 0 < ε) {μ : ∀ i, Measure (X i)}
    (hcc' : c =ᵐ[Measure.pi μ] c') :
    motEps c' ε μ = motEps c ε μ := by
  simp only [motEps_of_pos hε]
  congr 1
  ext v
  constructor <;> rintro ⟨γ, hγ, hcγ, hkl, rfl⟩
  · have hac : γ ≪ Measure.pi μ := (InformationTheory.klDiv_ne_top_iff.1 hkl).1
    have hγcc' : c =ᵐ[γ] c' := hac hcc'
    exact ⟨γ, hγ, hcγ.congr hγcc'.symm, hkl, by rw [integral_congr_ae hγcc'.symm]⟩
  · have hac : γ ≪ Measure.pi μ := (InformationTheory.klDiv_ne_top_iff.1 hkl).1
    have hγcc' : c =ᵐ[γ] c' := hac hcc'
    exact ⟨γ, hγ, hcγ.congr hγcc', hkl, by rw [integral_congr_ae hγcc']⟩

private lemma exists_measurable_nonneg_ae_eq [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {μ : ∀ i, Measure (X i)} (hint_pi : Integrable c (Measure.pi μ)) :
    ∃ c' : (∀ i, X i) → ℝ, Measurable c' ∧ (∀ x, 0 ≤ c' x) ∧ c =ᵐ[Measure.pi μ] c' := by
  refine ⟨fun x ↦ max 0 (hint_pi.aemeasurable.mk c x),
    measurable_const.max hint_pi.aemeasurable.measurable_mk,
    fun _ ↦ le_max_left 0 _, ?_⟩
  filter_upwards [hint_pi.aemeasurable.ae_eq_mk] with x hx
  simp [← hx, max_eq_right (hc0 x)]

/-- Entropic weak duality: `entropicDualLSE c ε μ ≤ motEps c ε μ`. -/
theorem entropicDualLSE_le_motEps [NeZero m] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ)) :
    entropicDualLSE c ε μ ≤ motEps c ε μ := by
  obtain ⟨c', hc'_meas, hc'_nonneg, hcc'⟩ := exists_measurable_nonneg_ae_eq hc0 hint_pi
  have hnonempty : {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      v = entropicDualLSEValue c ε μ φ}.Nonempty :=
    ⟨entropicDualLSEValue c ε μ (fun _ _ ↦ 0), fun _ _ ↦ 0,
      fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩, rfl⟩
  refine csSup_le hnonempty ?_
  rintro v ⟨φ, hφc, hC_ex, rfl⟩
  choose C hC using hC_ex
  rw [entropicDualLSEValue_eq_of_ae_eq hcc', ← motEps_eq_of_ae_eq hε hcc']
  exact entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε (hint_pi.congr hcc')
    (fun i ↦ (hφc i).measurable) hC

/-- Equivalence between the two entropic dual formulations `(MD_ε)` and `(MD_ε')`
(`\label{pb:dual_meot}` and `\label{pb:dual_meot_lse}`). -/
theorem entropicDual_eq_entropicDualLSE [NeZero m] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ)) :
    entropicDual c ε μ = entropicDualLSE c ε μ := by
  obtain ⟨c', hc'_meas, hc'_nonneg, hcc'⟩ := exists_measurable_nonneg_ae_eq hc0 hint_pi
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hbdd_lse : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      v = entropicDualLSEValue c ε μ φ} := by
    refine ⟨motEps c ε μ, ?_⟩
    rintro v ⟨φ, hφc, hC_ex, rfl⟩
    choose C hC using hC_ex
    rw [entropicDualLSEValue_eq_of_ae_eq hcc', ← motEps_eq_of_ae_eq hε hcc']
    exact entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε (hint_pi.congr hcc')
      (fun i ↦ (hφc i).measurable) hC
  have hne_std : {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      v = entropicDualValue c ε μ φ}.Nonempty :=
    ⟨entropicDualValue c ε μ (fun _ _ ↦ 0), fun _ _ ↦ 0,
      fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩, rfl⟩
  have hne_lse : {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      v = entropicDualLSEValue c ε μ φ}.Nonempty :=
    ⟨entropicDualLSEValue c ε μ (fun _ _ ↦ 0), fun _ _ ↦ 0,
      fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_std ?_
    rintro v ⟨φ, hφc, hC_ex, rfl⟩
    choose C hC using hC_ex
    rw [entropicDualValue_eq_of_ae_eq hcc']
    exact (entropicDualValue_le_entropicDualLSEValue_of_bounded hc'_meas hc'_nonneg hε
      (fun i ↦ (hφc i).measurable) hC).trans
      (by
        rw [← entropicDualLSEValue_eq_of_ae_eq hcc']
        exact le_csSup hbdd_lse ⟨φ, hφc, fun i ↦ ⟨C i, hC i⟩, rfl⟩)
  · refine csSup_le hne_lse ?_
    rintro v ⟨φ, hφc, hC_ex, rfl⟩
    choose C hC using hC_ex
    have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
      Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hC i))
    have hexp := integrable_exp_gibbs_of_bounded (μ := μ) hc'_meas hc'_nonneg hε
      (fun i ↦ (hφc i).measurable) hC
    set Z : ℝ := ∫ x, Real.exp ((∑ i, φ i (x i) - c' x) / ε) ∂Measure.pi μ
    have hZ : 0 < Z := integral_exp_pos hexp
    let shift : ℝ := -(ε / (m : ℝ)) * Real.log Z
    let φ' : ∀ i, X i → ℝ := fun i x ↦ φ i x + shift
    have hsum_shift : ∑ _ : Fin m, shift = -ε * Real.log Z := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, shift]
      field_simp [hm_pos.ne']
    have hZ' : ∫ x, Real.exp ((∑ i, φ' i (x i) - c' x) / ε) ∂Measure.pi μ = 1 := by
      have hexp' : (fun x : ∀ i, X i ↦ Real.exp ((∑ i, φ' i (x i) - c' x) / ε)) =
          fun x ↦ Z⁻¹ * Real.exp ((∑ i, φ i (x i) - c' x) / ε) := by
        ext x
        have harg : (∑ i, φ' i (x i) - c' x) / ε =
            -Real.log Z + (∑ i, φ i (x i) - c' x) / ε := by
          simp only [φ', Finset.sum_add_distrib, hsum_shift]
          field_simp [hε.ne']
          ring
        rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hZ]
      rw [hexp', integral_const_mul, inv_mul_cancel₀ hZ.ne']
    have heq_val : entropicDualValue c ε μ φ' = entropicDualLSEValue c ε μ φ := by
      rw [entropicDualValue_eq_of_ae_eq hcc', entropicDualLSEValue_eq_of_ae_eq hcc']
      have h1 : entropicDualValue c' ε μ φ' = entropicDualLSEValue c' ε μ φ' := by
        simp only [entropicDualValue_def, entropicDualLSEValue_def, hZ', Real.log_one]
        ring
      rw [h1, entropicDualLSEValue_add_const hε hφ_int hexp (fun _ ↦ shift)]
    refine le_csSup ⟨motEps c ε μ, ?_⟩ ⟨φ', fun i ↦ (hφc i).add continuous_const,
      fun i ↦ ⟨C i + |shift|, fun x ↦ by
        have := hC i x
        have := abs_add_le (φ i x) shift
        linarith⟩,
      heq_val.symm⟩
    rintro w ⟨ψ, hψc, hC'_ex, rfl⟩
    choose C' hC' using hC'_ex
    rw [entropicDualValue_eq_of_ae_eq hcc']
    exact (entropicDualValue_le_entropicDualLSEValue_of_bounded hc'_meas hc'_nonneg hε
      (fun i ↦ (hψc i).measurable) hC').trans
      (by
        rw [← motEps_eq_of_ae_eq hε hcc']
        exact entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε
          (hint_pi.congr hcc') (fun i ↦ (hψc i).measurable) hC')

/-- The key lower bound from entropic duality used in Section 4:
`motZero c μ - ε * Real.log (∫ x, Real.exp (-dualityGap c φ x / ε) ∂Measure.pi μ) ≤ motEps c ε μ`
for `0 < ε` and optimal Kantorovich potentials `φ`. -/
theorem motZero_sub_mul_log_integral_le_motEps [NeZero m] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ))
    {φ : ∀ i, X i → ℝ} (hφc : ∀ i, Continuous (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i)
    (hopt : dualValue μ φ = motZero c μ) :
    motZero c μ - ε * Real.log (∫ x, Real.exp (-dualityGap c φ x / ε) ∂Measure.pi μ) ≤
      motEps c ε μ := by
  obtain ⟨c', hc'_meas, hc'_nonneg, hcc'⟩ := exists_measurable_nonneg_ae_eq hc0 hint_pi
  have hgap : (fun x : ∀ i, X i ↦ Real.exp (-dualityGap c φ x / ε)) =
      fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε) := by
    ext x
    simp only [dualityGap_def]
    ring_nf
  rw [hgap, ← hopt, dualValue_def, ← entropicDualLSEValue_def,
    entropicDualLSEValue_eq_of_ae_eq hcc', ← motEps_eq_of_ae_eq hε hcc']
  exact entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε (hint_pi.congr hcc')
    (fun i ↦ (hφc i).measurable) hC

/-- The Gibbs plan associated with potentials `φ` (`\label{eq:structure}`). -/
def gibbsPlan [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) :
    Measure (∀ i, X i) :=
  (Measure.pi μ).withDensity fun x ↦ ENNReal.ofReal (Real.exp ((∑ i, φ i (x i) - c x) / ε))

/-- Definitional unfolding of `gibbsPlan`. -/
theorem gibbsPlan_def [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) :
    gibbsPlan c ε μ φ =
      (Measure.pi μ).withDensity fun x ↦ ENNReal.ofReal (Real.exp ((∑ i, φ i (x i) - c x) / ε)) :=
  rfl

/-- A tuple of potentials `φ` is a Schrödinger potential tuple when its Gibbs plan
is a multi-marginal coupling of `μ` (`\label{eq:structure}`). -/
def IsSchroedingerPotential [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) : Prop :=
  TauCeti.Measure.IsMultiCoupling (gibbsPlan c ε μ φ) μ

/-- Definitional unfolding of `IsSchroedingerPotential`. -/
theorem isSchroedingerPotential_iff [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) (φ : ∀ i, X i → ℝ) :
    IsSchroedingerPotential c ε μ φ ↔
      TauCeti.Measure.IsMultiCoupling (gibbsPlan c ε μ φ) μ :=
  Iff.rfl

/-- Combine a coordinate `x_i : X i` at index `i` with `y_{-i} : ∀ j : {j // j ≠ i}, X j.1`. -/
def spliceCoord (i : Fin m) (x_i : X i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    ∀ j : Fin m, X j :=
  fun j ↦ if h : j = i then h ▸ x_i else y_minus ⟨j, h⟩

private def spliceCoordEquiv {m : ℕ} (X : Fin m → Type*) [∀ i, MeasurableSpace (X i)]
    (i : Fin m) :
    X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ≃ᵐ ∀ j : Fin m, X j :=
  let _ : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  ((MeasurableEquiv.piUnique (fun x : Subtype (· = i) ↦ X x.1)).symm.prodCongr
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd X (fun j ↦ j = i)).symm

private theorem spliceCoordEquiv_apply {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (i : Fin m) (x_i : X i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    spliceCoordEquiv X i (x_i, y_minus) = spliceCoord i x_i y_minus := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [spliceCoordEquiv, spliceCoord, MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique, uniqueElim]
  · simp [spliceCoordEquiv, spliceCoord, MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, hji]

private theorem measurable_spliceCoord {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (i : Fin m) :
    Measurable (fun q : X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ↦
      spliceCoord i q.1 q.2) := by
  have heq : (fun q : X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ↦ spliceCoord i q.1 q.2) =
      spliceCoordEquiv X i :=
    funext fun ⟨x_i, y_minus⟩ ↦ (spliceCoordEquiv_apply i x_i y_minus).symm
  rw [heq]
  exact (spliceCoordEquiv X i).measurable

private theorem measurePreserving_spliceCoordEquiv {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin m) :
    MeasurePreserving (spliceCoordEquiv X i)
      ((μ i).prod (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1))
      (Measure.pi μ) := by
  let u : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  let _ := u
  have hmp1 := measurePreserving_piEquivPiSubtypeProd μ (fun j ↦ j = i)
  have hmp2 := measurePreserving_piUnique (fun x : Subtype (· = i) ↦ μ x.1)
  have hpi_eq : @Measure.pi (Subtype (· = i)) (fun x ↦ X x.1)
      (Fintype.subtypeEq i) _ (fun x ↦ μ x.1) =
      @Measure.pi (Subtype (· = i)) (fun x ↦ X x.1)
      (Subtype.fintype _) _ (fun x ↦ μ x.1) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hpi_eq] at hmp2
  exact hmp1.symm.comp (hmp2.symm.prod
    (MeasurePreserving.id (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)))

private theorem sum_spliceCoord {m : ℕ} {X : Fin m → Type*} (φ : ∀ i, X i → ℝ)
    (i : Fin m) (x_i : X i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    ∑ j : Fin m, φ j (spliceCoord i x_i y_minus j) =
      φ i x_i + ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [spliceCoord, ↓reduceDIte]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (fun j ↦ by simp)
    (fun j ↦ φ j (if h : j = i then h ▸ x_i else y_minus ⟨j, h⟩))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2]

/-- Equivalence with the Schrödinger system (`\label{eq:Ssystem}`): `IsSchroedingerPotential`
holds if and only if for each `i` and `μ i`-a.e. `x_i`,
`φ i x_i = -ε * Real.log (∫ y_{-i}, Real.exp ((∑_{j ≠ i} φ j (y_j) - c(x_i, y_{-i})) / ε) d⊗ μ)`. -/
theorem isSchroedingerPotential_iff_schroedingerSystem [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i) :
    IsSchroedingerPotential c ε μ φ ↔
      ∀ i : Fin m, ∀ᵐ x_i ∂μ i,
        φ i x_i = -ε * Real.log
          (∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
            Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c (spliceCoord i x_i y_minus)) / ε)
            ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_⟩⟩
  · have hmarg : (gibbsPlan c ε μ φ).map (Function.eval i) = μ i := h.marginal_eq i
    let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
    have hsplice_meas := measurable_spliceCoord (X := X) i
    let Z_minus : X i → ℝ := fun x_i ↦
      ∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          c (spliceCoord i x_i y_minus)) / ε) ∂μ_minus
    have hZ_meas : Measurable Z_minus := by
      have hm_joint : Measurable (fun q : X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ↦
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (q.2 j) -
            c (spliceCoord i q.1 q.2)) / ε)) := by
        refine Real.measurable_exp.comp
          (Measurable.div_const (Measurable.sub ?_ (hc.comp hsplice_meas)) ε)
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          (hφm j.1).comp ((measurable_pi_apply j).comp measurable_snd)
      have hsm : StronglyMeasurable (fun q : X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ↦
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (q.2 j) -
            c (spliceCoord i q.1 q.2)) / ε)) := hm_joint.stronglyMeasurable
      exact hsm.integral_prod_right'.measurable
    have hZ_int : ∀ x_i, Integrable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          c (spliceCoord i x_i y_minus)) / ε)) μ_minus := by
      intro x_i
      have hm1 : Measurable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c (spliceCoord i x_i y_minus)) / ε)) := by
        refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_
          (hc.comp (hsplice_meas.comp (measurable_const.prodMk measurable_id)))) ε)
        exact Finset.measurable_sum Finset.univ fun j _ ↦ (hφm j.1).comp (measurable_pi_apply j)
      refine Integrable.of_bound hm1.aestronglyMeasurable
        (Real.exp ((∑ j : {j : Fin m // j ≠ i}, C j.1) / ε)) (ae_of_all _ fun y_minus ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
      have hsum : ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) ≤
          ∑ j : {j : Fin m // j ≠ i}, C j.1 :=
        Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hC j.1 (y_minus j))
      linarith [hc0 (spliceCoord i x_i y_minus)]
    have hZ_pos : ∀ x_i, 0 < Z_minus x_i := fun x_i ↦ integral_exp_pos (hZ_int x_i)
    let dens : X i → ℝ≥0∞ := fun x_i ↦
      ENNReal.ofReal (Real.exp (φ i x_i / ε) * Z_minus x_i)
    have hdens_meas : Measurable dens :=
      ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((hφm i).div_const ε)).mul hZ_meas)
    have hdens_eq : (μ i).withDensity dens = μ i := by
      suffices h_eq : (μ i).withDensity dens = (gibbsPlan c ε μ φ).map (Function.eval i) from
        h_eq.trans hmarg
      refine Measure.ext fun A hA ↦ ?_
      rw [withDensity_apply _ hA, Measure.map_apply (measurable_pi_apply i) hA,
        gibbsPlan_def, withDensity_apply _ (measurable_pi_apply i hA)]
      have hcomp_mp := measurePreserving_spliceCoordEquiv μ i
      rw [← hcomp_mp.setLIntegral_comp_preimage_emb
        (spliceCoordEquiv X i).measurableEmbedding
        (fun x ↦ ENNReal.ofReal (Real.exp ((∑ j, φ j (x j) - c x) / ε)))
        (Function.eval i ⁻¹' A)]
      have hpre : spliceCoordEquiv X i ⁻¹' (Function.eval i ⁻¹' A) = A ×ˢ Set.univ := by
        ext ⟨x_i, y_minus⟩
        simp [spliceCoordEquiv_apply, spliceCoord]
      rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod]
      swap
      · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (Measurable.div_const (Measurable.sub
            (Finset.measurable_sum Finset.univ fun j _ ↦
              (hφm j).comp ((measurable_pi_apply j).comp (spliceCoordEquiv X i).measurable))
            (hc.comp (spliceCoordEquiv X i).measurable)) ε))).aemeasurable
      refine setLIntegral_congr_fun hA fun x_i _ ↦ ?_
      have hfactor : ∀ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
          ENNReal.ofReal (Real.exp ((∑ j, φ j (spliceCoordEquiv X i (x_i, y_minus) j) -
            c (spliceCoordEquiv X i (x_i, y_minus))) / ε)) =
          ENNReal.ofReal (Real.exp (φ i x_i / ε)) *
            ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c (spliceCoord i x_i y_minus)) / ε)) := fun y_minus ↦ by
        rw [spliceCoordEquiv_apply, sum_spliceCoord]
        have harg : (φ i x_i + ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c (spliceCoord i x_i y_minus)) / ε =
            φ i x_i / ε + (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c (spliceCoord i x_i y_minus)) / ε := by ring
        rw [harg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (hZ_int x_i)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hae_dens : dens =ᵐ[μ i] 1 :=
      (withDensity_eq_iff_of_sigmaFinite hdens_meas.aemeasurable
        aemeasurable_const).1 (by simpa using hdens_eq)
    filter_upwards [hae_dens] with x_i hx_i
    simp only [dens, Pi.one_apply] at hx_i
    have hprod1 : Real.exp (φ i x_i / ε) * Z_minus x_i = 1 := by
      have hpos_prod : 0 < Real.exp (φ i x_i / ε) * Z_minus x_i :=
        mul_pos (Real.exp_pos _) (hZ_pos x_i)
      have := congr_arg ENNReal.toReal hx_i
      simpa [ENNReal.toReal_ofReal hpos_prod.le] using this
    have hlog0 := congr_arg Real.log hprod1
    rw [Real.log_mul (Real.exp_pos _).ne' (hZ_pos x_i).ne', Real.log_exp, Real.log_one] at hlog0
    have hdiv : φ i x_i / ε = -Real.log (Z_minus x_i) := by linarith
    calc φ i x_i = ε * (φ i x_i / ε) := (mul_div_cancel₀ _ hε.ne').symm
      _ = -ε * Real.log (Z_minus x_i) := by rw [hdiv]; ring
  · have hi := h i
    let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
    have hsplice_meas := measurable_spliceCoord (X := X) i
    let Z_minus : X i → ℝ := fun x_i ↦
      ∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          c (spliceCoord i x_i y_minus)) / ε) ∂μ_minus
    have hZ_int : ∀ x_i, Integrable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          c (spliceCoord i x_i y_minus)) / ε)) μ_minus := by
      intro x_i
      have hm1 : Measurable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c (spliceCoord i x_i y_minus)) / ε)) := by
        refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_
          (hc.comp (hsplice_meas.comp (measurable_const.prodMk measurable_id)))) ε)
        exact Finset.measurable_sum Finset.univ fun j _ ↦ (hφm j.1).comp (measurable_pi_apply j)
      refine Integrable.of_bound hm1.aestronglyMeasurable
        (Real.exp ((∑ j : {j : Fin m // j ≠ i}, C j.1) / ε)) (ae_of_all _ fun y_minus ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
      have hsum : ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) ≤
          ∑ j : {j : Fin m // j ≠ i}, C j.1 :=
        Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hC j.1 (y_minus j))
      linarith [hc0 (spliceCoord i x_i y_minus)]
    have hZ_pos : ∀ x_i, 0 < Z_minus x_i := fun x_i ↦ integral_exp_pos (hZ_int x_i)
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply i) hA,
      gibbsPlan_def, withDensity_apply _ (measurable_pi_apply i hA)]
    have hcomp_mp := measurePreserving_spliceCoordEquiv μ i
    rw [← hcomp_mp.setLIntegral_comp_preimage_emb
      (spliceCoordEquiv X i).measurableEmbedding
      (fun x ↦ ENNReal.ofReal (Real.exp ((∑ j, φ j (x j) - c x) / ε)))
      (Function.eval i ⁻¹' A)]
    have hpre : spliceCoordEquiv X i ⁻¹' (Function.eval i ⁻¹' A) = A ×ˢ Set.univ := by
      ext ⟨x_i, y_minus⟩
      simp [spliceCoordEquiv_apply, spliceCoord]
    rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod]
    swap
    · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (Measurable.div_const (Measurable.sub
          (Finset.measurable_sum Finset.univ fun j _ ↦
            (hφm j).comp ((measurable_pi_apply j).comp (spliceCoordEquiv X i).measurable))
          (hc.comp (spliceCoordEquiv X i).measurable)) ε))).aemeasurable
    have hae_one : ∀ᵐ x_i ∂μ i,
        ∫⁻ y_minus, ENNReal.ofReal (Real.exp ((∑ j, φ j (spliceCoordEquiv X i (x_i, y_minus) j) -
          c (spliceCoordEquiv X i (x_i, y_minus))) / ε)) ∂μ_minus = 1 := by
      filter_upwards [hi] with x_i hx_i
      have hfactor : ∀ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
          ENNReal.ofReal (Real.exp ((∑ j, φ j (spliceCoordEquiv X i (x_i, y_minus) j) -
            c (spliceCoordEquiv X i (x_i, y_minus))) / ε)) =
          ENNReal.ofReal (Real.exp (φ i x_i / ε)) *
            ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c (spliceCoord i x_i y_minus)) / ε)) := fun y_minus ↦ by
        rw [spliceCoordEquiv_apply, sum_spliceCoord]
        have harg : (φ i x_i + ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c (spliceCoord i x_i y_minus)) / ε =
            φ i x_i / ε + (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c (spliceCoord i x_i y_minus)) / ε := by ring
        rw [harg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (hZ_int x_i)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hdiv_eq : φ i x_i / ε = -Real.log (Z_minus x_i) := by
        rw [hx_i]
        field_simp [hε.ne']
        rfl
      rw [hdiv_eq, Real.exp_neg, Real.exp_log (hZ_pos x_i), inv_mul_cancel₀ (hZ_pos x_i).ne',
        ENNReal.ofReal_one]
    calc ∫⁻ x_i in A, ∫⁻ y_minus, _ ∂μ_minus ∂μ i
        = ∫⁻ _ in A, 1 ∂μ i := lintegral_congr_ae (ae_restrict_of_ae hae_one)
      _ = μ i A := by simp

/-- Optimality of Schrödinger potentials (`\label{eq:veps-rewritten}`): if `φ` is a
bounded measurable Schrödinger potential tuple, then `gibbsPlan c ε μ φ` attains `motEps c ε μ`
and `motEps c ε μ = ∑ i, ∫ x, φ i x ∂μ i`. -/
theorem isSchroedingerPotential_optimality [NeZero m] [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ))
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i)
    (hschr : IsSchroedingerPotential c ε μ φ) :
    let γ_ε := gibbsPlan c ε μ φ
    Integrable c γ_ε ∧
    InformationTheory.klDiv γ_ε (Measure.pi μ) ≠ ⊤ ∧
    ∫ x, c x ∂γ_ε + ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal = dualValue μ φ ∧
    motEps c ε μ = dualValue μ φ := by
  intro γ_ε
  have : IsProbabilityMeasure γ_ε := hschr.isProbabilityMeasure 0
  let ρ : (∀ i, X i) → ℝ := fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε)
  have hρ_meas : Measurable ρ := by
    refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_ hc) ε)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hφm i).comp (measurable_pi_apply i)
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ Real.exp_pos _
  have hρ_bdd : ∀ x, ρ x ≤ Real.exp ((∑ i, C i) / ε) := fun x ↦ by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
    have hsum : ∑ i, φ i (x i) ≤ ∑ i, C i :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hC i (x i))
    linarith [hc0 x]
  have hρ_int : Integrable ρ (Measure.pi μ) :=
    integrable_exp_gibbs_of_bounded (μ := μ) hc hc0 hε hφm hC
  have hint_c_γ : Integrable c γ_ε := by
    have hle_meas : γ_ε ≤ ENNReal.ofReal (Real.exp ((∑ i, C i) / ε)) • Measure.pi μ := by
      refine Measure.le_iff.2 fun A _ ↦ ?_
      dsimp only [γ_ε]
      rw [gibbsPlan_def, withDensity_apply' _ A, smul_apply, smul_eq_mul,
        ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun x _ ↦ ?_
      exact ENNReal.ofReal_le_ofReal (hρ_bdd x)
    exact (hint_pi.smul_measure ENNReal.ofReal_ne_top).mono_measure hle_meas
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
    Integrable.of_bound (hφm i).aestronglyMeasurable (C i) (ae_of_all _ (hC i))
  have hint_comp := integrable_eval_of_coup hschr hφ_int
  have hac : γ_ε ≪ Measure.pi μ := withDensity_absolutelyContinuous _ _
  have hrn : γ_ε.rnDeriv (Measure.pi μ) =ᵐ[Measure.pi μ] fun x ↦ ENNReal.ofReal (ρ x) :=
    Measure.rnDeriv_withDensity (Measure.pi μ) (ENNReal.measurable_ofReal.comp hρ_meas)
  have hllr_ae : MeasureTheory.llr γ_ε (Measure.pi μ) =ᵐ[γ_ε]
      fun x ↦ (∑ i, φ i (x i) - c x) / ε := by
    filter_upwards [hac hrn] with x hx
    simp only [MeasureTheory.llr_def, hx, ENNReal.toReal_ofReal (hρ_pos x).le, ρ, Real.log_exp]
  have hllr_int : Integrable (MeasureTheory.llr γ_ε (Measure.pi μ)) γ_ε := by
    refine Integrable.congr ?_ hllr_ae.symm
    exact ((integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i).sub hint_c_γ).div_const ε
  have hkl_ne : InformationTheory.klDiv γ_ε (Measure.pi μ) ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hac hllr_int
  have hkl_val : (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal =
      (dualValue μ φ - ∫ x, c x ∂γ_ε) / ε := by
    rw [InformationTheory.toReal_klDiv hac hllr_int, integral_congr_ae hllr_ae]
    simp only [probReal_univ, add_sub_cancel_right]
    rw [integral_div,
      integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i) hint_c_γ,
      integral_finsetSum Finset.univ fun i _ ↦ hint_comp i]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦
      hschr.integral_comp_eval i (hφ_int i).aestronglyMeasurable
  have hobj_eq : ∫ x, c x ∂γ_ε + ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal =
      dualValue μ φ := by
    rw [hkl_val, mul_div_cancel₀ _ hε.ne']
    ring
  have hZ1 : ∫ x, ρ x ∂Measure.pi μ = 1 := by
    have h1 : (γ_ε Set.univ).toReal = 1 := by simp
    dsimp only [γ_ε] at h1
    rw [gibbsPlan_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun x ↦ (hρ_pos x).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hρ_pos x).le)] at h1
    exact h1
  have hlse_eq : entropicDualLSEValue c ε μ φ = dualValue μ φ := by
    simp only [entropicDualLSEValue_def, dualValue_def]
    change ∑ i, ∫ x, φ i x ∂μ i - ε * Real.log (∫ x, ρ x ∂Measure.pi μ) = ∑ i, ∫ x, φ i x ∂μ i
    rw [hZ1, Real.log_one, mul_zero, sub_zero]
  have hmot_eq : motEps c ε μ = dualValue μ φ := by
    refine le_antisymm ?_ ?_
    · rw [← hobj_eq]
      exact motEps_le_of_isMultiCoupling hc0 hε.le hschr hint_c_γ hkl_ne
    · rw [← hlse_eq, motEps_of_pos hε]
      refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
        TauCeti.Measure.isMultiCoupling_pi μ, hint_pi, by simp, by simp⟩ ?_
      rintro w ⟨γ, hγ, hcγ, hkl, rfl⟩
      exact entropicDualLSEValue_le_of_isMultiCoupling hε hφ_int hρ_int hγ hcγ hkl
  exact ⟨hint_c_γ, hkl_ne, hobj_eq, hmot_eq⟩

end EntropicDual

/-! ### Compact-Support / `ContinuousOn` Generalizations of Entropic Duality -/

section CompactSupportEntropic

variable {m : ℕ} {X : Fin m → Type*}

private theorem sSup_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    (a : ℝ) :
    sSup ((fun v ↦ v + a) '' S) = sSup S + a := by
  have hbdd1 : BddAbove ((fun v ↦ v + a) '' S) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b + a, by rintro _ ⟨w, hw, rfl⟩; linarith [hb hw]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    linarith [le_csSup hbdd hw]
  · have hle : sSup S ≤ sSup ((fun v ↦ v + a) '' S) - a := by
      refine csSup_le hne fun w hw ↦ ?_
      linarith [show w + a ≤ sSup ((fun v ↦ v + a) '' S) from le_csSup hbdd1 ⟨w, hw, rfl⟩]
    linarith

/-- Shifting `c` by a constant `a` shifts `entropicDual c ε μ` by `a` when the dual feasible set
is bounded above. -/
theorem entropicDual_add_const [NeZero m] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {ε : ℝ}
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hbdd : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualValue c ε μ φ})
    (a : ℝ) :
    entropicDual (fun x ↦ c x + a) ε μ = entropicDual c ε μ + a := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  let s : ℝ := a / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = a := by
    simp [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_ne]
  have hshift_val : ∀ φ : ∀ i, X i → ℝ, (∀ i, Integrable (φ i) (μ i)) →
      entropicDualValue (fun x ↦ c x + a) ε μ (fun i x ↦ φ i x + s) =
        entropicDualValue c ε μ φ + a := fun φ hφ ↦ by
    simp only [entropicDualValue_def]
    have hsum_int : ∑ i, ∫ x, (φ i x + s) ∂μ i = ∑ i, ∫ x, φ i x ∂μ i + a := by
      have h1 : ∀ i, ∫ x, (φ i x + s) ∂μ i = ∫ x, φ i x ∂μ i + s := fun i ↦ by
        rw [integral_add (hφ i) (integrable_const _), integral_const]; simp
      simp_rw [h1, Finset.sum_add_distrib, hsum_s]
    have hsum_pt : ∀ x : ∀ i, X i, ∑ i, (φ i (x i) + s) - (c x + a) = ∑ i, φ i (x i) - c x :=
      fun x ↦ by rw [Finset.sum_add_distrib, hsum_s]; ring
    simp_rw [hsum_pt]; rw [hsum_int]; ring
  let S₁ : Set ℝ := {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
    (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualValue (fun x ↦ c x + a) ε μ φ}
  let S₀ : Set ℝ := {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
    (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualValue c ε μ φ}
  have hset : S₁ = (fun v ↦ v + a) '' S₀ := by
    ext v; simp only [S₁, S₀, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨φ, hφc, hC, rfl⟩
      choose C hCb using hC
      let ψ : ∀ i, X i → ℝ := fun i x ↦ φ i x - s
      have hψc : ∀ i, Continuous (ψ i) := fun i ↦ (hφc i).sub continuous_const
      have hψ_int : ∀ i, Integrable (ψ i) (μ i) := fun i ↦
        Integrable.of_bound (hψc i).aestronglyMeasurable (C i + |s|) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          have := hCb i x; have := abs_sub (φ i x) s; linarith)
      refine ⟨entropicDualValue c ε μ ψ, ⟨ψ, hψc, fun i ↦ ⟨C i + |s|, fun x ↦ by
        have := hCb i x; have := abs_sub (φ i x) s; linarith⟩, rfl⟩, ?_⟩
      have hback : (fun i x ↦ ψ i x + s) = φ := by ext i x; simp [ψ]
      have hs1 := hshift_val ψ hψ_int
      rw [hback] at hs1; exact hs1.symm
    · rintro ⟨_, ⟨φ, hφc, hC, rfl⟩, rfl⟩
      choose C hCb using hC
      have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
        Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hCb i))
      refine ⟨fun i x ↦ φ i x + s, fun i ↦ (hφc i).add continuous_const,
        fun i ↦ ⟨C i + |s|, fun x ↦ by
          have := hCb i x; have := abs_add_le (φ i x) s; linarith⟩,
        (hshift_val φ hφ_int).symm⟩
  have hne : S₀.Nonempty := ⟨entropicDualValue c ε μ (fun _ _ ↦ 0), fun _ _ ↦ 0,
    fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩, rfl⟩
  rw [entropicDual_def, entropicDual_def]
  change sSup S₁ = sSup S₀ + a
  rw [hset]
  exact sSup_image_add_const hne hbdd a

/-- Shifting `c` by a constant `a` shifts `entropicDualLSE c ε μ` by `a` when the dual
feasible set is bounded above. -/
theorem entropicDualLSE_add_const [NeZero m] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {ε : ℝ}
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hbdd : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualLSEValue c ε μ φ})
    (a : ℝ) :
    entropicDualLSE (fun x ↦ c x + a) ε μ = entropicDualLSE c ε μ + a := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  let s : ℝ := a / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = a := by
    simp [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_ne]
  have hshift_val : ∀ φ : ∀ i, X i → ℝ, (∀ i, Integrable (φ i) (μ i)) →
      entropicDualLSEValue (fun x ↦ c x + a) ε μ (fun i x ↦ φ i x + s) =
        entropicDualLSEValue c ε μ φ + a := fun φ hφ ↦ by
    simp only [entropicDualLSEValue_def]
    have hsum_int : ∑ i, ∫ x, (φ i x + s) ∂μ i = ∑ i, ∫ x, φ i x ∂μ i + a := by
      have h1 : ∀ i, ∫ x, (φ i x + s) ∂μ i = ∫ x, φ i x ∂μ i + s := fun i ↦ by
        rw [integral_add (hφ i) (integrable_const _), integral_const]; simp
      simp_rw [h1, Finset.sum_add_distrib, hsum_s]
    have hsum_pt : ∀ x : ∀ i, X i, ∑ i, (φ i (x i) + s) - (c x + a) = ∑ i, φ i (x i) - c x :=
      fun x ↦ by rw [Finset.sum_add_distrib, hsum_s]; ring
    simp_rw [hsum_pt]; rw [hsum_int]; ring
  let S₁ : Set ℝ := {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
    (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualLSEValue (fun x ↦ c x + a) ε μ φ}
  let S₀ : Set ℝ := {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
    (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualLSEValue c ε μ φ}
  have hset : S₁ = (fun v ↦ v + a) '' S₀ := by
    ext v; simp only [S₁, S₀, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨φ, hφc, hC, rfl⟩
      choose C hCb using hC
      let ψ : ∀ i, X i → ℝ := fun i x ↦ φ i x - s
      have hψc : ∀ i, Continuous (ψ i) := fun i ↦ (hφc i).sub continuous_const
      have hψ_int : ∀ i, Integrable (ψ i) (μ i) := fun i ↦
        Integrable.of_bound (hψc i).aestronglyMeasurable (C i + |s|) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          have := hCb i x; have := abs_sub (φ i x) s; linarith)
      refine ⟨entropicDualLSEValue c ε μ ψ, ⟨ψ, hψc, fun i ↦ ⟨C i + |s|, fun x ↦ by
        have := hCb i x; have := abs_sub (φ i x) s; linarith⟩, rfl⟩, ?_⟩
      have hback : (fun i x ↦ ψ i x + s) = φ := by ext i x; simp [ψ]
      have hs1 := hshift_val ψ hψ_int
      rw [hback] at hs1; exact hs1.symm
    · rintro ⟨_, ⟨φ, hφc, hC, rfl⟩, rfl⟩
      choose C hCb using hC
      have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
        Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hCb i))
      refine ⟨fun i x ↦ φ i x + s, fun i ↦ (hφc i).add continuous_const,
        fun i ↦ ⟨C i + |s|, fun x ↦ by
          have := hCb i x; have := abs_add_le (φ i x) s; linarith⟩,
        (hshift_val φ hφ_int).symm⟩
  have hne : S₀.Nonempty := ⟨entropicDualLSEValue c ε μ (fun _ _ ↦ 0), fun _ _ ↦ 0,
    fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩, rfl⟩
  rw [entropicDualLSE_def, entropicDualLSE_def]
  change sSup S₁ = sSup S₀ + a
  rw [hset]
  exact sSup_image_add_const hne hbdd a

/-- If two costs agree `(Measure.pi μ)`-almost everywhere, then `entropicDual` coincides. -/
theorem entropicDual_congr_ae [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {c c' : (∀ i, X i) → ℝ} {ε : ℝ} {μ : ∀ i, Measure (X i)}
    (hcc' : c =ᵐ[Measure.pi μ] c') :
    entropicDual c ε μ = entropicDual c' ε μ := by
  simp only [entropicDual_def]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, entropicDualValue_eq_of_ae_eq hcc']

/-- If two costs agree `(Measure.pi μ)`-almost everywhere, then `entropicDualLSE` coincides. -/
theorem entropicDualLSE_congr_ae [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {c c' : (∀ i, X i) → ℝ} {ε : ℝ} {μ : ∀ i, Measure (X i)}
    (hcc' : c =ᵐ[Measure.pi μ] c') :
    entropicDualLSE c ε μ = entropicDualLSE c' ε μ := by
  simp only [entropicDualLSE_def]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, entropicDualLSEValue_eq_of_ae_eq hcc']

private theorem ae_eq_extension_of_continuousOn
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c c_ext : (∀ i, X i) → ℝ} {M : ℝ}
    (hceq : ∀ x ∈ Set.univ.pi K, c_ext x = c x + M) :
    (fun x ↦ c x + M) =ᵐ[Measure.pi μ] c_ext := by
  have hpiK : (Measure.pi μ) (Set.univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling (TauCeti.Measure.isMultiCoupling_pi μ)
      (fun i ↦ (hK i).measurableSet) hμK
  exact (ae_iff.2 hpiK).mono fun x hx ↦ (hceq x hx).symm

private theorem sum_div_card_fin (m : ℕ) [NeZero m] (M : ℝ) :
    ∑ _ : Fin m, (M / (m : ℝ)) = M := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hm_ne]

private theorem exists_nonneg_measurable_shift_of_continuousOn [NeZero m]
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    ∃ (c' : (∀ i, X i) → ℝ) (M : ℝ),
      Measurable c' ∧ (∀ x, 0 ≤ c' x) ∧ Integrable c' (Measure.pi μ) ∧
        (fun x ↦ c x + M) =ᵐ[Measure.pi μ] c' := by
  obtain ⟨c_ext, M, -, hc_ext, hc_ext0, -, hceq⟩ :=
    exists_continuous_nonneg_extension_of_continuousOn hK hc
  have hint_ext : Integrable c_ext (Measure.pi μ) :=
    integrable_of_continuousOn_support hK hμK hc_ext.continuousOn
      (TauCeti.Measure.isMultiCoupling_pi μ)
  obtain ⟨c', hc'_meas, hc'_nonneg, hcc'⟩ := exists_measurable_nonneg_ae_eq hc_ext0 hint_ext
  exact ⟨c', M, hc'_meas, hc'_nonneg, hint_ext.congr hcc',
    (ae_eq_extension_of_continuousOn hK hμK hceq).trans hcc'⟩

/-- Entropic weak duality when `c` is continuous on compact support `Set.univ.pi K`. -/
theorem entropicDualLSE_le_motEps_of_continuousOn [NeZero m]
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) :
    entropicDualLSE c ε μ ≤ motEps c ε μ := by
  obtain ⟨c', M, hc'_meas, hc'_nonneg, hint_c', hae⟩ :=
    exists_nonneg_measurable_shift_of_continuousOn hK hμK hc
  have hbdd_c' : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualLSEValue c' ε μ φ} := by
    refine ⟨motEps c' ε μ, ?_⟩
    rintro v ⟨φ, hφc, hC, rfl⟩
    choose C hCb using hC
    exact entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε hint_c'
      (fun i ↦ (hφc i).measurable) hCb
  let s : ℝ := M / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = M := sum_div_card_fin m M
  have hbdd_c : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualLSEValue c ε μ φ} := by
    refine ⟨motEps c' ε μ - M, ?_⟩
    rintro v ⟨φ, hφc, hC, rfl⟩
    choose C hCb using hC
    have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
      Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hCb i))
    have heq_s : entropicDualLSEValue (fun x ↦ c x + M) ε μ (fun i x ↦ φ i x + s) =
        entropicDualLSEValue c ε μ φ + M := by
      simp only [entropicDualLSEValue_def]
      have h1 : ∀ i, ∫ x, (φ i x + s) ∂μ i = ∫ x, φ i x ∂μ i + s := fun i ↦ by
        rw [integral_add (hφ_int i) (integrable_const _), integral_const]; simp
      have h2 : ∑ i, ∫ x, (φ i x + s) ∂μ i = ∑ i, ∫ x, φ i x ∂μ i + M := by
        simp_rw [h1, Finset.sum_add_distrib, hsum_s]
      have h3 : ∀ x : ∀ i, X i, ∑ i, (φ i (x i) + s) - (c x + M) = ∑ i, φ i (x i) - c x :=
        fun x ↦ by rw [Finset.sum_add_distrib, hsum_s]; ring
      simp_rw [h3]; rw [h2]; ring
    have hle1 :
        entropicDualLSEValue (fun x ↦ c x + M) ε μ (fun i x ↦ φ i x + s) ≤ motEps c' ε μ := by
      rw [entropicDualLSEValue_eq_of_ae_eq hae]
      exact entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε hint_c'
        (C := fun i ↦ C i + |s|) (fun i ↦ ((hφc i).add continuous_const).measurable)
        (fun i x ↦ by have := hCb i x; have := abs_add_le (φ i x) s; linarith)
    linarith
  have h1 := entropicDualLSE_add_const hbdd_c M
  rw [entropicDualLSE_congr_ae hae] at h1
  have h2 := entropicDualLSE_le_motEps hc'_nonneg hε hint_c'
  have h3 : motEps c' ε μ = motEps c ε μ + M := by
    rw [motEps_eq_of_ae_eq hε hae, motEps_add_const_of_continuousOn hK hμK hc hε.le M]
  linarith

/-- Equivalence of `(MD_ε)` and `(MD_ε')` when `c` is continuous on compact support
`Set.univ.pi K`. -/
theorem entropicDual_eq_entropicDualLSE_of_continuousOn [NeZero m]
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) :
    entropicDual c ε μ = entropicDualLSE c ε μ := by
  obtain ⟨c', M, hc'_meas, hc'_nonneg, hint_c', hae⟩ :=
    exists_nonneg_measurable_shift_of_continuousOn hK hμK hc
  have h_ext_eq : entropicDual c' ε μ = entropicDualLSE c' ε μ :=
    entropicDual_eq_entropicDualLSE hc'_nonneg hε hint_c'
  have hle_ext : ∀ v ∈ {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualValue c' ε μ φ},
      v ≤ motEps c' ε μ := by
    rintro v ⟨φ, hφc, hC, rfl⟩
    choose C hCb using hC
    exact (entropicDualValue_le_entropicDualLSEValue_of_bounded hc'_meas hc'_nonneg hε
      (fun i ↦ (hφc i).measurable) hCb).trans
      (entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε hint_c'
        (fun i ↦ (hφc i).measurable) hCb)
  let s : ℝ := M / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = M := sum_div_card_fin m M
  have hbdd_dual : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualValue c ε μ φ} := by
    refine ⟨motEps c' ε μ - M, ?_⟩
    rintro v ⟨φ, hφc, hC, rfl⟩
    choose C hCb using hC
    have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
      Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hCb i))
    have heq_s : entropicDualValue (fun x ↦ c x + M) ε μ (fun i x ↦ φ i x + s) =
        entropicDualValue c ε μ φ + M := by
      simp only [entropicDualValue_def]
      have h1 : ∀ i, ∫ x, (φ i x + s) ∂μ i = ∫ x, φ i x ∂μ i + s := fun i ↦ by
        rw [integral_add (hφ_int i) (integrable_const _), integral_const]; simp
      have h2 : ∑ i, ∫ x, (φ i x + s) ∂μ i = ∑ i, ∫ x, φ i x ∂μ i + M := by
        simp_rw [h1, Finset.sum_add_distrib, hsum_s]
      have h3 : ∀ x : ∀ i, X i, ∑ i, (φ i (x i) + s) - (c x + M) = ∑ i, φ i (x i) - c x :=
        fun x ↦ by rw [Finset.sum_add_distrib, hsum_s]; ring
      simp_rw [h3]; rw [h2]; ring
    have hle1 := hle_ext (entropicDualValue c' ε μ (fun i x ↦ φ i x + s))
      ⟨fun i x ↦ φ i x + s, fun i ↦ (hφc i).add continuous_const,
        fun i ↦ ⟨C i + |s|, fun x ↦ by
          have := hCb i x; have := abs_add_le (φ i x) s; linarith⟩, rfl⟩
    rw [← entropicDualValue_eq_of_ae_eq hae, heq_s] at hle1
    linarith
  have hbdd_lse : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualLSEValue c ε μ φ} := by
    refine ⟨motEps c' ε μ - M, ?_⟩
    rintro v ⟨φ, hφc, hC, rfl⟩
    choose C hCb using hC
    have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
      Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hCb i))
    have heq_s : entropicDualLSEValue (fun x ↦ c x + M) ε μ (fun i x ↦ φ i x + s) =
        entropicDualLSEValue c ε μ φ + M := by
      simp only [entropicDualLSEValue_def]
      have h1 : ∀ i, ∫ x, (φ i x + s) ∂μ i = ∫ x, φ i x ∂μ i + s := fun i ↦ by
        rw [integral_add (hφ_int i) (integrable_const _), integral_const]; simp
      have h2 : ∑ i, ∫ x, (φ i x + s) ∂μ i = ∑ i, ∫ x, φ i x ∂μ i + M := by
        simp_rw [h1, Finset.sum_add_distrib, hsum_s]
      have h3 : ∀ x : ∀ i, X i, ∑ i, (φ i (x i) + s) - (c x + M) = ∑ i, φ i (x i) - c x :=
        fun x ↦ by rw [Finset.sum_add_distrib, hsum_s]; ring
      simp_rw [h3]; rw [h2]; ring
    have hle1 : entropicDualLSEValue c' ε μ (fun i x ↦ φ i x + s) ≤ motEps c' ε μ :=
      entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε hint_c'
        (C := fun i ↦ C i + |s|) (fun i ↦ ((hφc i).add continuous_const).measurable)
        (fun i x ↦ by have := hCb i x; have := abs_add_le (φ i x) s; linarith)
    rw [← entropicDualLSEValue_eq_of_ae_eq hae, heq_s] at hle1
    linarith
  have h1 := entropicDual_add_const hbdd_dual M
  have h2 := entropicDualLSE_add_const hbdd_lse M
  rw [entropicDual_congr_ae hae, h_ext_eq, ← entropicDualLSE_congr_ae hae, h2] at h1
  linarith

/-- Lower bound from entropic duality (`motZero_sub_mul_log_integral_le_motEps`) under only
`ContinuousOn c (Set.univ.pi K)` and `∀ i, Continuous (φ i)` (without global continuity, global
potential bounds, or `hc0`). -/
theorem motZero_sub_mul_log_integral_le_motEps_of_continuousOn [NeZero m]
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) {φ : ∀ i, X i → ℝ} (hφc : ∀ i, Continuous (φ i))
    (hopt : dualValue μ φ = motZero c μ) :
    motZero c μ - ε * Real.log (∫ x, Real.exp (-dualityGap c φ x / ε) ∂Measure.pi μ) ≤
      motEps c ε μ := by
  obtain ⟨c', M, hc'_meas, hc'_nonneg, hint_c', hae⟩ :=
    exists_nonneg_measurable_shift_of_continuousOn hK hμK hc
  have hBφ_ex : ∀ i, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ y ∈ K i, |φ i y| ≤ B_i := fun i ↦ by
    obtain ⟨B₀, hB₀⟩ := (hK i).exists_bound_of_continuousOn (hφc i).continuousOn
    exact ⟨max B₀ 0, le_max_right B₀ 0, fun y hy ↦ (hB₀ y hy).trans (le_max_left B₀ 0)⟩
  choose Bφ hBφ0 hBφ using hBφ_ex
  let s : ℝ := M / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = M := sum_div_card_fin m M
  let φ_ext : ∀ i, X i → ℝ := fun i x ↦ max (-Bφ i) (min (Bφ i) (φ i x)) + s
  have hφ_ext_cont : ∀ i, Continuous (φ_ext i) := fun i ↦
    (continuous_const.max (continuous_const.min (hφc i))).add continuous_const
  have hφ_ext_bdd : ∀ i x, |φ_ext i x| ≤ Bφ i + |s| := fun i x ↦ by
    have hclamp : |max (-Bφ i) (min (Bφ i) (φ i x))| ≤ Bφ i := abs_le.2
      ⟨le_max_left _ _, max_le (by linarith [hBφ0 i]) (min_le_left _ _)⟩
    have := abs_add_le (max (-Bφ i) (min (Bφ i) (φ i x))) s
    linarith
  have hφ_eqK : ∀ i, ∀ y ∈ K i, φ_ext i y = φ i y + s := fun i y hy ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.1 (hBφ i y hy)
    simp only [φ_ext, min_eq_right hhi, max_eq_right hlo]
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hμK i))]
    refine Integrable.of_bound (hφc i).aestronglyMeasurable (Bφ i) ?_
    exact (ae_restrict_mem (hK i).measurableSet).mono fun y hy ↦ hBφ i y hy
  have hφ_ext_int : ∀ i, Integrable (φ_ext i) (μ i) := fun i ↦
    Integrable.of_bound (hφ_ext_cont i).aestronglyMeasurable (Bφ i + |s|)
      (ae_of_all _ (hφ_ext_bdd i))
  have hφ_ext_val_sum : dualValue μ φ_ext = dualValue μ φ + M := by
    rw [dualValue_def, dualValue_def]
    have hterm : ∀ i, ∫ x, φ_ext i x ∂μ i = ∫ x, φ i x ∂μ i + s := fun i ↦ by
      rw [integral_congr_ae ((ae_iff.2 (hμK i)).mono fun y hy ↦ hφ_eqK i y hy),
        integral_add (hφ_int i) (integrable_const _), integral_const]
      simp [s]
    simp_rw [hterm, Finset.sum_add_distrib, hsum_s]
  have hexp_eq : ∫ x, Real.exp ((∑ i, φ_ext i (x i) - c' x) / ε) ∂Measure.pi μ =
      ∫ x, Real.exp (-dualityGap c φ x / ε) ∂Measure.pi μ := by
    have hpiK : (Measure.pi μ) (Set.univ.pi K)ᶜ = 0 :=
      measure_compl_univ_pi_eq_zero_of_isMultiCoupling (TauCeti.Measure.isMultiCoupling_pi μ)
        (fun i ↦ (hK i).measurableSet) hμK
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 hpiK, hae] with x hx hc'x
    have hsum_eq : ∑ i, φ_ext i (x i) = ∑ i, φ i (x i) + M := by
      rw [Finset.sum_congr rfl fun i _ ↦ hφ_eqK i (x i) (hx i (Set.mem_univ i)),
        Finset.sum_add_distrib, hsum_s]
    simp only [dualityGap_def, ← hc'x, hsum_eq]
    ring_nf
  have hexp_int : Integrable (fun x ↦ Real.exp ((∑ i, φ_ext i (x i) - c' x) / ε))
      (Measure.pi μ) :=
    integrable_exp_gibbs_of_bounded (μ := μ) hc'_meas hc'_nonneg hε
      (fun i ↦ (hφ_ext_cont i).measurable) hφ_ext_bdd
  have hle_c' : entropicDualLSEValue c' ε μ φ_ext ≤ motEps c' ε μ :=
    entropicDualLSEValue_le_motEps_of_bounded hc'_meas hc'_nonneg hε hint_c'
      (fun i ↦ (hφ_ext_cont i).measurable) hφ_ext_bdd
  have heps_eq : motEps c' ε μ = motEps c ε μ + M := by
    rw [motEps_eq_of_ae_eq hε hae, motEps_add_const_of_continuousOn hK hμK hc hε.le M]
  simp only [entropicDualLSEValue_def, ← dualValue_def, hφ_ext_val_sum, hopt, hexp_eq] at hle_c'
  linarith

end CompactSupportEntropic

end Papers.arxiv_2307_03023
