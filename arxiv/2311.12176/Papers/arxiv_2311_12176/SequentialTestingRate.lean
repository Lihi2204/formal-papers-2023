module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.BlochDivergence
public import Papers.arxiv_2311_12176.ModelConstraints

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Minimax Optimization Rate and Active-Arm Weights for Covert Sequential Testing (P1)

This module formalizes the minimax divergence-to-`χ²` rate functional `p1OptValue` and simplex
weight optimization of Section 4.1 and Section 6.1 of Chang–Bloch (`arXiv:2311.12176v1`) under
standard Lean axioms:

* `Papers.«arxiv-2311.12176».klMixRate`, `Papers.«arxiv-2311.12176».pairRatio` (explicitly guarded
  when `chiSqDiv = ∞`), `Papers.«arxiv-2311.12176».thetaWeightVal`,
  `Papers.«arxiv-2311.12176».thetaOptVal`, and `Papers.«arxiv-2311.12176».p1OptValue`.
* `Papers.«arxiv-2311.12176».unifNonNullWeights`, `Papers.«arxiv-2311.12176».mixWeights`, and
  convexity of `w ↦ √(χ²(nonNullMix w q ‖ q 0))` (`sqrt_chiSqDiv_nonNullMix_mix_le`).
* Compactness-based attainment of `thetaOptVal` (`exists_thetaOpt_weights`), positivity
  (`p1OptValue_pos`), and interior-weight `δ`-approximation (`exists_glr_weights_ge`).
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section GLROptimizationAndWeights

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]

lemma alt_nonempty [Fintype Θ] [DecidableEq Θ] (hΘ : 2 ≤ Fintype.card Θ) (θ : Θ) :
    (Finset.univ.filter (fun θ' ↦ θ' ≠ θ)).Nonempty := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Θ)
  by_cases ha : a = θ
  · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hb ↦ hab (ha.trans hb.symm)⟩⟩
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩

/-- Weighted non-null KL rate `∑ x ≠ 0, w x * D(ν_θ^x ‖ ν_{θ'}^x)`. -/
noncomputable def klMixRate (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ)
    (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), (w x : ℝ) * (klDiv (ν θ x) (ν θ' x)).toReal

lemma klMixRate_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) (w : Fin (K + 1) → ℝ≥0) :
    klMixRate ν θ θ' w =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), (w x : ℝ) * (klDiv (ν θ x) (ν θ' x)).toReal := by
  rfl

lemma klMixRate_nonneg (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) (w : Fin (K + 1) → ℝ≥0) :
    0 ≤ klMixRate ν θ θ' w :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (w x).coe_nonneg ENNReal.toReal_nonneg

/-- Covert testing ratio `klMixRate ν θ θ' w / √(χ²(nonNullMix w (q θ) ‖ q θ 0))`, explicitly
evaluating to `0` when `chiSqDiv (nonNullMix w (q θ)) (q θ 0) = ∞`. -/
noncomputable def pairRatio (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (θ : Θ) (w : Fin (K + 1) → ℝ≥0) (θ' : Θ) : ℝ :=
  if chiSqDiv (nonNullMix w (q θ)) (q θ 0) = ∞ then 0
  else klMixRate ν θ θ' w / Real.sqrt (chiSqDiv (nonNullMix w (q θ)) (q θ 0)).toReal

lemma pairRatio_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (θ : Θ) (w : Fin (K + 1) → ℝ≥0) (θ' : Θ) :
    pairRatio ν q θ w θ' =
      if chiSqDiv (nonNullMix w (q θ)) (q θ 0) = ∞ then 0
      else klMixRate ν θ θ' w / Real.sqrt (chiSqDiv (nonNullMix w (q θ)) (q θ 0)).toReal := by
  rfl

lemma pairRatio_of_ne_top (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (θ : Θ) (w : Fin (K + 1) → ℝ≥0) (θ' : Θ)
    (hfin : chiSqDiv (nonNullMix w (q θ)) (q θ 0) ≠ ∞) :
    pairRatio ν q θ w θ' =
      klMixRate ν θ θ' w / Real.sqrt (chiSqDiv (nonNullMix w (q θ)) (q θ 0)).toReal := by
  rw [pairRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin]

lemma pairRatio_nonneg (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (θ : Θ) (w : Fin (K + 1) → ℝ≥0) (θ' : Θ) : 0 ≤ pairRatio ν q θ w θ' := by
  rw [pairRatio_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (klMixRate_nonneg ν θ θ' w) (Real.sqrt_nonneg _)

/-- Worst-case pairwise ratio `inf_{θ' ≠ θ} pairRatio ν q θ w θ'` for weights `w`. -/
noncomputable def thetaWeightVal (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵) (θ : Θ) (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  sInf {r : ℝ | ∃ θ' : Θ, θ' ≠ θ ∧ r = pairRatio ν q θ w θ'}

lemma thetaWeightVal_def (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵) (θ : Θ) (w : Fin (K + 1) → ℝ≥0) :
    thetaWeightVal ν q θ w = sInf {r : ℝ | ∃ θ' : Θ, θ' ≠ θ ∧ r = pairRatio ν q θ w θ'} := by
  rfl

lemma thetaWeightVal_le_pairRatio (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵) (θ : Θ) (w : Fin (K + 1) → ℝ≥0) {θ' : Θ}
    (hθ' : θ' ≠ θ) : thetaWeightVal ν q θ w ≤ pairRatio ν q θ w θ' :=
  csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact pairRatio_nonneg ν q θ w t⟩ ⟨θ', hθ', rfl⟩

lemma le_thetaWeightVal_iff (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (θ : Θ) (w : Fin (K + 1) → ℝ≥0) (h2 : ∃ θ', θ' ≠ θ) {c : ℝ} :
    c ≤ thetaWeightVal ν q θ w ↔ ∀ θ' ≠ θ, c ≤ pairRatio ν q θ w θ' :=
  ⟨fun h θ' hθ' ↦ h.trans (thetaWeightVal_le_pairRatio ν q θ w hθ'),
   fun h ↦ let ⟨θ', hθ'⟩ := h2; le_csInf ⟨_, θ', hθ', rfl⟩
     (by rintro _ ⟨θ', hθ', rfl⟩; exact h θ' hθ')⟩

/-- Optimal covert testing rate `sup_{w : IsNonNullWeights} thetaWeightVal ν q θ w`. -/
noncomputable def thetaOptVal (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (θ : Θ) : ℝ :=
  sSup {r : ℝ | ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ r = thetaWeightVal ν q θ w}

lemma thetaOptVal_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (θ : Θ) :
    thetaOptVal ν q θ =
      sSup {r : ℝ | ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ r = thetaWeightVal ν q θ w} := by
  rfl

/-- Optimal `(P1)` covert testing minimax value divided by `√(2η)`. -/
noncomputable def p1OptValue [Fintype Θ] [Nonempty Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun θ ↦ thetaOptVal ν q θ

lemma p1OptValue_def [Fintype Θ] [Nonempty Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵) :
    p1OptValue ν q = Finset.univ.inf' Finset.univ_nonempty fun θ ↦ thetaOptVal ν q θ := by
  rfl

lemma p1OptValue_le_thetaOptVal [Fintype Θ] [Nonempty Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵) (θ : Θ) :
    p1OptValue ν q ≤ thetaOptVal ν q θ := Finset.inf'_le _ (Finset.mem_univ θ)

/-- Uniform active-arm probability weights `1 / K` on `x ≠ 0` and `0` on `0`. -/
noncomputable def unifNonNullWeights (K : ℕ) : Fin (K + 1) → ℝ≥0 :=
  fun x ↦ if x = 0 then 0 else (K : ℝ≥0)⁻¹

lemma unifNonNullWeights_def (K : ℕ) (x : Fin (K + 1)) :
    unifNonNullWeights K x = if x = 0 then 0 else (K : ℝ≥0)⁻¹ := by
  rfl

lemma unifNonNullWeights_pos (hK : 1 ≤ K) {x : Fin (K + 1)} (hx : x ≠ 0) :
    0 < unifNonNullWeights K x := by
  simp only [unifNonNullWeights, hx, ↓reduceIte, inv_pos, Nat.cast_pos]; omega

lemma unifNonNullWeights_isNonNullWeights (hK : 1 ≤ K) :
    IsNonNullWeights (unifNonNullWeights K) := by
  refine ⟨by simp [unifNonNullWeights], ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [unifNonNullWeights, ↓reduceIte, Fin.succ_ne_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Convex combination `(1 - ε) • w₁ + ε • w₂` of active-arm weights. -/
noncomputable def mixWeights (w₁ w₂ : Fin (K + 1) → ℝ≥0) (ε : ℝ≥0) : Fin (K + 1) → ℝ≥0 :=
  fun x ↦ (1 - ε) * w₁ x + ε * w₂ x

lemma mixWeights_def (w₁ w₂ : Fin (K + 1) → ℝ≥0) (ε : ℝ≥0) (x : Fin (K + 1)) :
    mixWeights w₁ w₂ ε x = (1 - ε) * w₁ x + ε * w₂ x := by
  rfl

lemma mixWeights_isNonNullWeights {w₁ w₂ : Fin (K + 1) → ℝ≥0}
    (hw₁ : IsNonNullWeights w₁) (hw₂ : IsNonNullWeights w₂) {ε : ℝ≥0} (hε : ε ≤ 1) :
    IsNonNullWeights (mixWeights w₁ w₂ ε) := by
  refine ⟨by simp [mixWeights, hw₁.1, hw₂.1], ?_⟩
  simp only [mixWeights, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one]
  exact tsub_add_cancel_of_le hε

lemma nonNullMix_mixWeights (w₁ w₂ : Fin (K + 1) → ℝ≥0) (ε : ℝ≥0)
    (q₀ : Fin (K + 1) → Measure 𝒵) :
    nonNullMix (mixWeights w₁ w₂ ε) q₀ = (1 - ε) • nonNullMix w₁ q₀ + ε • nonNullMix w₂ q₀ := by
  simp only [nonNullMix_def, mixWeights, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]

/-- Convexity of `w ↦ √(χ²(nonNullMix w q₀ ‖ q₀ 0))` along convex combinations of simplex
weights. -/
theorem sqrt_chiSqDiv_nonNullMix_mix_le {q₀ : Fin (K + 1) → Measure 𝒵}
    [∀ x, IsProbabilityMeasure (q₀ x)] (hχ : ∀ x ≠ 0, chiSqDiv (q₀ x) (q₀ 0) ≠ ∞)
    {w₁ w₂ : Fin (K + 1) → ℝ≥0} (hw₁ : IsNonNullWeights w₁) (hw₂ : IsNonNullWeights w₂)
    {ε : ℝ≥0} (hε : ε ≤ 1) :
    Real.sqrt (chiSqDiv (nonNullMix (mixWeights w₁ w₂ ε) q₀) (q₀ 0)).toReal ≤
      (1 - (ε : ℝ)) * Real.sqrt (chiSqDiv (nonNullMix w₁ q₀) (q₀ 0)).toReal +
        (ε : ℝ) * Real.sqrt (chiSqDiv (nonNullMix w₂ q₀) (q₀ 0)).toReal := by
  let μ₁ := nonNullMix w₁ q₀; let μ₂ := nonNullMix w₂ q₀
  let w_m := mixWeights w₁ w₂ ε; let μ_m := nonNullMix w_m q₀
  have : IsProbabilityMeasure μ₁ := hw₁.isProbabilityMeasure q₀
  have : IsProbabilityMeasure μ₂ := hw₂.isProbabilityMeasure q₀
  have hχ₁ := chiSqDiv_nonNullMix_ne_top hχ w₁; have hχ₂ := chiSqDiv_nonNullMix_ne_top hχ w₂
  have hχ_m := chiSqDiv_nonNullMix_ne_top hχ w_m
  let g₁ : 𝒵 → ℝ := fun z ↦ (μ₁.rnDeriv (q₀ 0) z).toReal - 1
  let g₂ : 𝒵 → ℝ := fun z ↦ (μ₂.rnDeriv (q₀ 0) z).toReal - 1
  have hg₁ := memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ₁
  have hg₂ := memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ₂
  have hfg : Integrable (fun z ↦ g₁ z * g₂ z) (q₀ 0) := hg₁.integrable_mul hg₂
  have hrn_ae : (fun z ↦ (μ_m.rnDeriv (q₀ 0) z).toReal - 1) =ᵐ[q₀ 0]
      fun z ↦ (1 - (ε : ℝ)) * g₁ z + (ε : ℝ) * g₂ z := by
    filter_upwards [Measure.rnDeriv_add' ((1 - ε) • μ₁) (ε • μ₂) (q₀ 0),
      Measure.rnDeriv_smul_left' μ₁ (q₀ 0) (1 - ε), Measure.rnDeriv_smul_left' μ₂ (q₀ 0) ε,
      Measure.rnDeriv_lt_top μ₁ (q₀ 0), Measure.rnDeriv_lt_top μ₂ (q₀ 0)] with
      z hadd hsm1 hsm2 hlt1 hlt2
    rw [show μ_m = (1 - ε) • μ₁ + ε • μ₂ from nonNullMix_mixWeights w₁ w₂ ε q₀,
      hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt1.ne)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt2.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      NNReal.coe_sub hε, NNReal.coe_one]
    dsimp only [g₁, g₂]; ring
  have hsq1 := integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ₁
  have hsq2 := integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ₂
  have hcs' : ∫ z, g₁ z * g₂ z ∂(q₀ 0) ≤
      Real.sqrt (chiSqDiv μ₁ (q₀ 0)).toReal * Real.sqrt (chiSqDiv μ₂ (q₀ 0)).toReal := by
    have hshift : ∫ z, g₁ z * g₂ z ∂(q₀ 0) = ∫ z, g₁ z ∂μ₂ - ∫ z, g₁ z ∂(q₀ 0) := by
      have h1 := integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top (f := g₁) hχ₂
      have h2 : ∫ z, (((μ₂.rnDeriv (q₀ 0) z).toReal * g₁ z) - g₁ z) ∂(q₀ 0) =
          (∫ z, (μ₂.rnDeriv (q₀ 0) z).toReal * g₁ z ∂(q₀ 0)) - ∫ z, g₁ z ∂(q₀ 0) :=
        integral_sub ((memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ₂).integrable_mul hg₁)
          (hg₁.integrable one_le_two)
      rw [h1, ← h2]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [g₁, g₂]; ring)
    rw [hshift]
    exact (le_abs_self _).trans ((abs_integral_sub_integral_le_sqrt_integral_sq_mul_sqrt_chiSqDiv
      hg₁ hχ₂).trans_eq (by rw [hsq1]))
  have hsqm : (chiSqDiv μ_m (q₀ 0)).toReal =
      ∫ z, ((1 - (ε : ℝ)) * g₁ z + (ε : ℝ) * g₂ z) ^ 2 ∂(q₀ 0) := by
    rw [← integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ_m]
    exact integral_congr_ae (hrn_ae.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  have h1ε : 0 ≤ 1 - (ε : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hε)
  have hmix_le : (chiSqDiv μ_m (q₀ 0)).toReal ≤
      ((1 - (ε : ℝ)) * Real.sqrt (chiSqDiv μ₁ (q₀ 0)).toReal +
        (ε : ℝ) * Real.sqrt (chiSqDiv μ₂ (q₀ 0)).toReal) ^ 2 := by
    have ha1 : Integrable (fun z ↦ (1 - (ε : ℝ)) ^ 2 * g₁ z ^ 2 +
        2 * (1 - (ε : ℝ)) * (ε : ℝ) * (g₁ z * g₂ z)) (q₀ 0) :=
      (hg₁.integrable_sq.const_mul _).add (hfg.const_mul _)
    rw [hsqm, show (fun z ↦ ((1 - (ε : ℝ)) * g₁ z + (ε : ℝ) * g₂ z) ^ 2) =
        fun z ↦ ((1 - (ε : ℝ)) ^ 2 * g₁ z ^ 2 +
          2 * (1 - (ε : ℝ)) * (ε : ℝ) * (g₁ z * g₂ z)) + (ε : ℝ) ^ 2 * g₂ z ^ 2 from by
        ext z; ring,
      integral_add ha1 (hg₂.integrable_sq.const_mul _),
      integral_add (hg₁.integrable_sq.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hsq1, hsq2]
    have hA_sq : Real.sqrt (chiSqDiv μ₁ (q₀ 0)).toReal ^ 2 = (chiSqDiv μ₁ (q₀ 0)).toReal :=
      Real.sq_sqrt ENNReal.toReal_nonneg
    have hB_sq : Real.sqrt (chiSqDiv μ₂ (q₀ 0)).toReal ^ 2 = (chiSqDiv μ₂ (q₀ 0)).toReal :=
      Real.sq_sqrt ENNReal.toReal_nonneg
    nlinarith [mul_nonneg h1ε ε.coe_nonneg]
  exact (Real.sqrt_le_sqrt hmix_le).trans_eq (Real.sqrt_sq (add_nonneg
    (mul_nonneg h1ε (Real.sqrt_nonneg _)) (mul_nonneg ε.coe_nonneg (Real.sqrt_nonneg _))))

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def simplexWeightsLocal (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  {w | w 0 = 0 ∧ (∀ x, 0 ≤ w x) ∧ ∑ x : Fin (K + 1), w x = 1}

private lemma isCompact_simplexWeightsLocal (K : ℕ) : IsCompact (simplexWeightsLocal K) := by
  have hsub : simplexWeightsLocal K ⊆ Set.univ.pi fun _ : Fin (K + 1) ↦ Set.Icc (0 : ℝ) 1 :=
    fun w hw x _ ↦ ⟨hw.2.1 x, by
      have := Finset.single_le_sum (fun y _ ↦ hw.2.1 y) (Finset.mem_univ x); linarith [hw.2.2]⟩
  have h0 : IsClosed {w : Fin (K + 1) → ℝ | w 0 = 0} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have h1 : IsClosed {w : Fin (K + 1) → ℝ | ∀ x, 0 ≤ w x} := by
    rw [show {w : Fin (K + 1) → ℝ | ∀ x, 0 ≤ w x} = ⋂ x, {w | 0 ≤ w x} from by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {w : Fin (K + 1) → ℝ | ∑ x : Fin (K + 1), w x = 1} :=
    isClosed_eq (continuous_finset_sum' Finset.univ fun x _ ↦ continuous_apply x) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (h0.inter (h1.inter h2)) hsub

private lemma continuousOn_finset_inf' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ s.inf' hs (fun i ↦ f i a)) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_insert_self i ∅)
    · rw [show (fun a ↦ (insert i s).inf' hs (fun j ↦ f j a)) =
          fun a ↦ f i a ⊓ s.inf' hs' (fun j ↦ f j a) from
        funext fun a ↦ Finset.inf'_insert hs' (fun j ↦ f j a)]
      exact (hf i (Finset.mem_insert_self i s)).inf
        (ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Existence of optimal simplex weights `w_opt θ` attaining `thetaOptVal ν q θ`. -/
theorem exists_thetaOpt_weights [Fintype Θ] (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (θ : Θ) :
    ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧
      thetaWeightVal ν q θ w = thetaOptVal ν q θ := by
  classical
  let alt : Finset Θ := Finset.univ.filter (fun θ' ↦ θ' ≠ θ)
  have halt : alt.Nonempty := alt_nonempty hΘ θ
  have h2 : ∃ θ', θ' ≠ θ := ⟨halt.choose, (Finset.mem_filter.mp halt.choose_spec).2⟩
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
  let a_cov : Fin (K + 1) → Fin (K + 1) → ℝ := fun x y ↦
    ∫ z, (((q θ x).rnDeriv (q θ 0) z).toReal - 1) *
      (((q θ y).rnDeriv (q θ 0) z).toReal - 1) ∂(q θ 0)
  let chiR : (Fin (K + 1) → ℝ) → ℝ := fun w ↦
    ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), w x * w y * a_cov x y
  have hchiR_cont : Continuous chiR := continuous_finset_sum' _ fun x _ ↦
    continuous_finset_sum' _ fun y _ ↦
      ((continuous_apply x).mul (continuous_apply y)).mul continuous_const
  have hchiR_eq : ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      chiR (fun x ↦ (w x : ℝ)) = (chiSqDiv (nonNullMix w (q θ)) (q θ 0)).toReal := fun w hw ↦
    (toReal_chiSqDiv_nonNullMix_eq (hχ θ) hw.2).symm
  let valR : (Fin (K + 1) → ℝ) → ℝ := fun w ↦ alt.inf' halt fun θ' ↦
    (∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), w x * (klDiv (ν θ x) (ν θ' x)).toReal) /
      Real.sqrt (chiR w)
  have hchi_pos : ∀ w ∈ simplexWeightsLocal K, 0 < Real.sqrt (chiR w) := fun w hw ↦ by
    let w_nn : Fin (K + 1) → ℝ≥0 := fun x ↦ ⟨w x, hw.2.1 x⟩
    have hwnn : IsNonNullWeights w_nn :=
      ⟨Subtype.ext hw.1, NNReal.coe_injective (by rw [NNReal.coe_sum]; exact hw.2.2)⟩
    have hge := hc₀_le w_nn hwnn; rw [← hchiR_eq w_nn hwnn] at hge
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀_pos hge)
  have hvalR_cont : ContinuousOn valR (simplexWeightsLocal K) := continuousOn_finset_inf' alt halt _
    fun θ' _ ↦ ContinuousOn.div
      (continuous_finset_sum' _ fun x _ ↦ (continuous_apply x).mul continuous_const).continuousOn
      hchiR_cont.continuousOn.sqrt fun w hw ↦ (hchi_pos w hw).ne'
  let w₁ : Fin (K + 1) → ℝ := fun x ↦ (unifNonNullWeights K x : ℝ)
  have hw₁_nn := unifNonNullWeights_isNonNullWeights hK
  have hw₁_mem : w₁ ∈ simplexWeightsLocal K :=
    ⟨by simpa [w₁] using congrArg NNReal.toReal hw₁_nn.1, fun x ↦ (unifNonNullWeights K x).2,
      by simpa [w₁] using congrArg NNReal.toReal hw₁_nn.2⟩
  obtain ⟨w_opt, hw_mem, hw_max⟩ :=
    (isCompact_simplexWeightsLocal K).exists_isMaxOn ⟨w₁, hw₁_mem⟩ hvalR_cont
  let w_nn : Fin (K + 1) → ℝ≥0 := fun x ↦ ⟨w_opt x, hw_mem.2.1 x⟩
  have hwnn : IsNonNullWeights w_nn :=
    ⟨Subtype.ext hw_mem.1, NNReal.coe_injective (by rw [NNReal.coe_sum]; exact hw_mem.2.2)⟩
  have hval_eq : ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      valR (fun x ↦ (w x : ℝ)) = thetaWeightVal ν q θ w := fun w hw ↦ by
    have hfin := chiSqDiv_nonNullMix_ne_top (hχ θ) w
    refine le_antisymm ?_ ?_
    · rw [le_thetaWeightVal_iff _ _ _ _ h2]; intro θ' hθ'
      have hmem : θ' ∈ alt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ'⟩
      exact (Finset.inf'_le (s := alt) (fun t' ↦ (∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0),
        (w x : ℝ) * (klDiv (ν θ x) (ν t' x)).toReal) / Real.sqrt (chiR fun x ↦ (w x : ℝ)))
        hmem).trans_eq (by rw [pairRatio_of_ne_top _ _ _ _ _ hfin, klMixRate_def, hchiR_eq w hw])
    · rw [Finset.le_inf'_iff]; intro θ' hθ'
      exact (thetaWeightVal_le_pairRatio ν q θ w (Finset.mem_filter.mp hθ').2).trans_eq
        (by rw [pairRatio_of_ne_top _ _ _ _ _ hfin, klMixRate_def, hchiR_eq w hw])
  have hbd_all : ∀ w', IsNonNullWeights w' →
      thetaWeightVal ν q θ w' ≤ thetaWeightVal ν q θ w_nn := fun w' hw' ↦ by
    rw [← hval_eq w' hw', ← hval_eq w_nn hwnn]
    exact hw_max ⟨congrArg NNReal.toReal hw'.1, fun x ↦ (w' x).2,
      by simpa using congrArg NNReal.toReal hw'.2⟩
  refine ⟨w_nn, hwnn, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨thetaWeightVal ν q θ w_nn, by rintro _ ⟨w', hw', rfl⟩; exact hbd_all w' hw'⟩
      ⟨w_nn, hwnn, rfl⟩
  · exact csSup_le ⟨thetaWeightVal ν q θ w_nn, w_nn, hwnn, rfl⟩
      (by rintro _ ⟨w', hw', rfl⟩; exact hbd_all w' hw')

theorem thetaWeightVal_le_thetaOptVal [Fintype Θ] (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (θ : Θ) {w : Fin (K + 1) → ℝ≥0} (hw : IsNonNullWeights w) :
    thetaWeightVal ν q θ w ≤ thetaOptVal ν q θ := by
  classical
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
  have halt := alt_nonempty hΘ θ
  let θ' := halt.choose
  have hθ' : θ' ≠ θ := (Finset.mem_filter.mp halt.choose_spec).2
  refine le_csSup ⟨(∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0),
      (klDiv (ν θ x) (ν θ' x)).toReal) / Real.sqrt c₀, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', hw', rfl⟩
  refine (thetaWeightVal_le_pairRatio ν q θ w' hθ').trans ?_
  rw [pairRatio_of_ne_top _ _ _ _ _ (chiSqDiv_nonNullMix_ne_top (hχ θ) w')]
  have hnum : klMixRate ν θ θ' w' ≤
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), (klDiv (ν θ x) (ν θ' x)).toReal := by
    rw [klMixRate_def]; refine Finset.sum_le_sum fun x _ ↦ ?_
    have hw1 : ∑ y : Fin (K + 1), (w' y : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw'.2
    have hwx : (w' x : ℝ) ≤ 1 := by
      have := Finset.single_le_sum (fun y _ ↦ (w' y).coe_nonneg) (Finset.mem_univ x); linarith
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hwx
  exact (div_le_div_of_nonneg_left (klMixRate_nonneg _ _ _ _) (Real.sqrt_pos.mpr hc₀_pos)
    (Real.sqrt_le_sqrt (hc₀_le w' hw'))).trans
    (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))

lemma thetaOptVal_nonneg (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (hK : 1 ≤ K) (θ : Θ) : 0 ≤ thetaOptVal ν q θ := by
  by_cases hbdd : BddAbove
      {r : ℝ | ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ r = thetaWeightVal ν q θ w}
  · have hwu := unifNonNullWeights_isNonNullWeights hK
    have h0 : 0 ≤ thetaWeightVal ν q θ (unifNonNullWeights K) := by
      rw [thetaWeightVal_def]
      exact Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ pairRatio_nonneg _ _ _ _ _
    exact h0.trans (le_csSup hbdd ⟨unifNonNullWeights K, hwu, rfl⟩)
  · rw [thetaOptVal_def, Real.sSup_of_not_bddAbove hbdd]

lemma p1OptValue_nonneg [Fintype Θ] [Nonempty Θ] (hK : 1 ≤ K)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵) :
    0 ≤ p1OptValue ν q := by
  rw [p1OptValue_def, Finset.le_inf'_iff]
  exact fun θ _ ↦ thetaOptVal_nonneg ν q hK θ

theorem p1OptValue_pos [Fintype Θ] [Nonempty Θ] (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    [∀ θ x, IsProbabilityMeasure (q θ x)] :
    0 < p1OptValue ν q := by
  classical
  rw [p1OptValue_def, Finset.lt_inf'_iff]; intro θ _
  let w_u := unifNonNullWeights K; have hwu := unifNonNullWeights_isNonNullWeights hK
  let alt : Finset Θ := Finset.univ.filter (fun θ' ↦ θ' ≠ θ)
  have halt : alt.Nonempty := alt_nonempty hΘ θ
  have h2 : ∃ θ', θ' ≠ θ := ⟨halt.choose, (Finset.mem_filter.mp halt.choose_spec).2⟩
  have hr_pos : 0 < alt.inf' halt fun θ' ↦ pairRatio ν q θ w_u θ' := by
    rw [Finset.lt_inf'_iff]; intro θ' hθ'
    obtain ⟨x₀, hx₀, hkl₀⟩ := hdist θ θ' (Finset.mem_filter.mp hθ').2.symm
    have hnum : 0 < klMixRate ν θ θ' w_u := by
      rw [klMixRate_def]
      have hterm_pos : 0 < (w_u x₀ : ℝ) * (klDiv (ν θ x₀) (ν θ' x₀)).toReal :=
        mul_pos (NNReal.coe_pos.mpr (unifNonNullWeights_pos hK hx₀))
          (ENNReal.toReal_pos hkl₀.ne' (hkl_fin θ θ' x₀))
      have hmem : x₀ ∈ Finset.univ.filter (fun x : Fin (K + 1) ↦ x ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (f := fun x : Fin (K + 1) ↦ (w_u x : ℝ) * (klDiv (ν θ x) (ν θ' x)).toReal)
        (fun x _ ↦ mul_nonneg (w_u x).coe_nonneg ENNReal.toReal_nonneg) hmem)
    obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
    rw [pairRatio_of_ne_top _ _ _ _ _ (chiSqDiv_nonNullMix_ne_top (hχ θ) w_u)]
    exact div_pos hnum (Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀_pos (hc₀_le w_u hwu)))
  have hle_tv : (alt.inf' halt fun θ' ↦ pairRatio ν q θ w_u θ') ≤ thetaWeightVal ν q θ w_u :=
    (le_thetaWeightVal_iff ν q θ w_u h2).mpr fun θ' hθ' ↦ Finset.inf'_le (s := alt)
      (fun t' ↦ pairRatio ν q θ w_u t') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ'⟩)
  exact lt_of_lt_of_le (lt_of_lt_of_le hr_pos hle_tv)
    (thetaWeightVal_le_thetaOptVal hK hΘ ν q hχ hno θ hwu)

/-- Existence of strictly positive active-arm weights `w θ` within `δ` of `p1OptValue ν q`. -/
theorem exists_glr_weights_ge [Fintype Θ] [Nonempty Θ] (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Θ → Fin (K + 1) → ℝ≥0,
      (∀ θ, IsNonNullWeights (w θ)) ∧ (∀ θ x, x ≠ 0 → 0 < w θ x) ∧
      ∀ θ, p1OptValue ν q - δ ≤ thetaWeightVal ν q θ (w θ) := by
  classical
  choose w_opt hw_opt hopt_eq using fun θ ↦ exists_thetaOpt_weights hK hΘ ν q hχ hno θ
  choose c_lo hc_pos hc_le using
    fun θ ↦ exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
  let w_u := unifNonNullWeights K; have hwu := unifNonNullWeights_isNonNullWeights hK
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c_lo
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun θ _ ↦ hc_pos θ
  let chi_u_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun θ ↦
    Real.sqrt (chiSqDiv (nonNullMix w_u (q θ)) (q θ 0)).toReal
  let kl_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun θ ↦
    Finset.univ.sup' Finset.univ_nonempty fun θ' ↦ klMixRate ν θ θ' (w_opt θ)
  have hchi_u_nn : 0 ≤ chi_u_max := le_trans (Real.sqrt_nonneg _)
    (Finset.le_sup' (f := fun θ ↦ Real.sqrt (chiSqDiv (nonNullMix w_u (q θ)) (q θ 0)).toReal)
      (Finset.mem_univ (Classical.arbitrary Θ)))
  have hkl_max_nn : 0 ≤ kl_max := le_trans (klMixRate_nonneg _ _ _ _)
    (le_trans (Finset.le_sup' (fun θ' ↦ klMixRate ν (Classical.arbitrary Θ) θ'
        (w_opt (Classical.arbitrary Θ))) (Finset.mem_univ (Classical.arbitrary Θ)))
      (Finset.le_sup' (fun θ ↦ Finset.univ.sup' Finset.univ_nonempty fun θ' ↦
        klMixRate ν θ θ' (w_opt θ)) (Finset.mem_univ (Classical.arbitrary Θ))))
  let epsR : ℝ := min (1 / 2) (δ * c_min / (2 * (chi_u_max * kl_max + 1)))
  have heps_pos : 0 < epsR := lt_min (by norm_num) (by positivity)
  have heps_le : epsR ≤ 1 / 2 := min_le_left _ _
  let ε : ℝ≥0 := ⟨epsR, heps_pos.le⟩
  have hε1 : ε ≤ 1 := by exact_mod_cast heps_le.trans (by norm_num)
  have hε_pos : (0 : ℝ≥0) < ε := by exact_mod_cast heps_pos
  refine ⟨fun θ ↦ mixWeights (w_opt θ) w_u ε,
    fun θ ↦ mixWeights_isNonNullWeights (hw_opt θ) hwu hε1,
    fun θ x hx ↦ add_pos_of_nonneg_of_pos zero_le
      (mul_pos hε_pos (unifNonNullWeights_pos hK hx)),
    fun θ ↦ ?_⟩
  have halt := alt_nonempty hΘ θ
  have h2 : ∃ θ', θ' ≠ θ := ⟨halt.choose, (Finset.mem_filter.mp halt.choose_spec).2⟩
  rw [le_thetaWeightVal_iff _ _ _ _ h2]; intro θ' hθ'
  have hpr_ge : p1OptValue ν q ≤ pairRatio ν q θ (w_opt θ) θ' :=
    ((p1OptValue_le_thetaOptVal ν q θ).trans_eq (hopt_eq θ).symm).trans
      (thetaWeightVal_le_pairRatio ν q θ (w_opt θ) hθ')
  let A := klMixRate ν θ θ' (w_opt θ)
  let B₁ := Real.sqrt (chiSqDiv (nonNullMix (w_opt θ) (q θ)) (q θ 0)).toReal
  let B₂ := Real.sqrt (chiSqDiv (nonNullMix w_u (q θ)) (q θ 0)).toReal
  let B_m := Real.sqrt (chiSqDiv (nonNullMix (mixWeights (w_opt θ) w_u ε) (q θ)) (q θ 0)).toReal
  have hBm_le : B_m ≤ (1 - epsR) * B₁ + epsR * B₂ :=
    sqrt_chiSqDiv_nonNullMix_mix_le (hχ θ) (hw_opt θ) hwu hε1
  have hBm_pos : 0 < B_m := Real.sqrt_pos.mpr
    (lt_of_lt_of_le (hc_pos θ) (hc_le θ _ (mixWeights_isNonNullWeights (hw_opt θ) hwu hε1)))
  have hB1_ge : Real.sqrt c_min ≤ B₁ := Real.sqrt_le_sqrt
    ((Finset.inf'_le c_lo (Finset.mem_univ θ)).trans (hc_le θ _ (hw_opt θ)))
  have hB1_pos : 0 < B₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr hc_min_pos) hB1_ge
  have hkl_ge : (1 - epsR) * A ≤ klMixRate ν θ θ' (mixWeights (w_opt θ) w_u ε) := by
    simp only [klMixRate_def, mixWeights, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hε1,
      NNReal.coe_one, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg heps_pos.le (klMixRate_nonneg ν θ θ' w_u))
  have hratio_ge : (1 - epsR) * A / ((1 - epsR) * B₁ + epsR * B₂) ≤
      pairRatio ν q θ (mixWeights (w_opt θ) w_u ε) θ' := by
    rw [pairRatio_of_ne_top _ _ _ _ _ (chiSqDiv_nonNullMix_ne_top (hχ θ) _)]
    exact (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (klMixRate_nonneg ν θ θ' _))
      hBm_pos hBm_le).trans (div_le_div_of_nonneg_right hkl_ge hBm_pos.le)
  have hdiff : A / B₁ - (1 - epsR) * A / ((1 - epsR) * B₁ + epsR * B₂) ≤ δ := by
    have hden2_pos : 0 < (1 - epsR) * B₁ + epsR * B₂ :=
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) hB1_pos)
        (mul_nonneg heps_pos.le (Real.sqrt_nonneg _))
    have hden_pos : 0 < B₁ * ((1 - epsR) * B₁ + epsR * B₂) := mul_pos hB1_pos hden2_pos
    have hsub_eq : A / B₁ - (1 - epsR) * A / ((1 - epsR) * B₁ + epsR * B₂) =
        (epsR * B₂ * A) / (B₁ * ((1 - epsR) * B₁ + epsR * B₂)) := by
      have h1 : B₁ ≠ 0 := hB1_pos.ne'
      have h2' : (1 - epsR) * B₁ + epsR * B₂ ≠ 0 := hden2_pos.ne'
      rw [div_sub_div _ _ h1 h2']; congr 1; ring
    rw [hsub_eq, div_le_iff₀ hden_pos]
    have hc_den : c_min / 2 ≤ B₁ * ((1 - epsR) * B₁ + epsR * B₂) := by
      have hcB1 : c_min ≤ B₁ * B₁ :=
        (Real.mul_self_sqrt hc_min_pos.le).symm.trans_le
          (mul_le_mul hB1_ge hB1_ge (Real.sqrt_nonneg _) hB1_pos.le)
      nlinarith [mul_nonneg heps_pos.le (Real.sqrt_nonneg
        (chiSqDiv (nonNullMix w_u (q θ)) (q θ 0)).toReal),
        mul_pos hB1_pos (by linarith : (0 : ℝ) < 1 - epsR)]
    have hB2_le : B₂ ≤ chi_u_max := Finset.le_sup'
      (fun t ↦ Real.sqrt (chiSqDiv (nonNullMix w_u (q t)) (q t 0)).toReal) (Finset.mem_univ θ)
    have hA_le : A ≤ kl_max := (Finset.le_sup' (fun t' ↦ klMixRate ν θ t' (w_opt θ))
      (Finset.mem_univ θ')).trans (Finset.le_sup' (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
        fun t' ↦ klMixRate ν t t' (w_opt t)) (Finset.mem_univ θ))
    have hnum_le : epsR * B₂ * A ≤ epsR * (chi_u_max * kl_max + 1) := calc
      epsR * B₂ * A ≤ epsR * chi_u_max * kl_max := mul_le_mul
          (mul_le_mul_of_nonneg_left hB2_le heps_pos.le) hA_le (klMixRate_nonneg _ _ _ _)
          (mul_nonneg heps_pos.le hchi_u_nn)
      _ ≤ epsR * (chi_u_max * kl_max + 1) := by nlinarith [heps_pos]
    have heps_bd : epsR * (chi_u_max * kl_max + 1) ≤ δ * c_min / 2 := calc
      epsR * (chi_u_max * kl_max + 1)
          ≤ (δ * c_min / (2 * (chi_u_max * kl_max + 1))) * (chi_u_max * kl_max + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = δ * c_min / 2 := by field_simp [show chi_u_max * kl_max + 1 ≠ 0 by positivity]
    calc epsR * B₂ * A ≤ δ * c_min / 2 := hnum_le.trans heps_bd
      _ = δ * (c_min / 2) := by ring
      _ ≤ δ * (B₁ * ((1 - epsR) * B₁ + epsR * B₂)) := mul_le_mul_of_nonneg_left hc_den hδ.le
  rw [pairRatio_of_ne_top _ _ _ _ _ (chiSqDiv_nonNullMix_ne_top (hχ θ) (w_opt θ))] at hpr_ge
  linarith [hpr_ge, hratio_ge, hdiff]

end GLROptimizationAndWeights

end Papers.arxiv_2311_12176
