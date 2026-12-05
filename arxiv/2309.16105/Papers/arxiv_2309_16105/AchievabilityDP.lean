module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_16105.Defs
public import Papers.arxiv_2309_16105.SNR
public import Papers.arxiv_2309_16105.LayeredScheme
public import Papers.arxiv_2309_16105.Achievability
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Achievability: Differential Privacy (Corollary 2.2.1) and Real-Valued BGW (Remark 1)

Formalization of the `t`-node `ε`-DP analysis of `layeredScheme`, repaired Corollary 2.2.1
(`cor:achievability`, with the standing hypothesis `t < N`), and Remark 1 (`eq:remark5`,
real-valued BGW / Shamir secret sharing for `N ≥ 2t + 1`) from `arXiv:2309.16105v1` under
standard Lean axioms.

## Source correspondence

* `model.tex`: Corollary 2.2.1 (`cor:achievability`),
  Remark 1 (`eq:remark5`).
* `achievable.tex`: Section 3.4 (`app:DP`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology Papers.arxiv_2309_16105

namespace Papers.arxiv_2309_16105

/-! ### 5. Differential Privacy Analysis and Repaired Corollary 2.2.1 (`cor:achievability`) -/

section DPAnalysis

/-- Uniform `ℓ₁` sensitivity constant of the inverse Vandermonde submatrices `(G_kᵀ)⁻¹`
entering the differential privacy loss bound (`achievable.tex:204-210`). -/
noncomputable def dpConst {t : ℕ} (ht : 0 < t) : ℝ :=
  ∑ k₀ : Fin t, ∑ m : Fin (t - 1),
    |((vandermondeG_sub ht k₀)ᵀ⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) m|

private lemma dpConst_nonneg {t : ℕ} (ht : 0 < t) : 0 ≤ dpConst ht :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `t`-node `ε`-differential privacy for `layeredScheme` (`achievable.tex:193-211`). -/
theorem layeredScheme_isTNodeDP {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x α₁ α₂ ε' ε : ℝ} (hx : 0 < x) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε' : 0 ≤ ε')
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁]
    (hDP1 : IsSingleNodeDP ε' (μ₁.map (fun r ↦ x * r)))
    (hε : ε' + Real.sqrt 2 * (α₁ / (α₂ * x)) * dpConst ht ≤ ε) :
    IsTNodeDP (layeredScheme N t x α₁ α₂ μ₁) t ε := by
  let C := layeredScheme N t x α₁ α₂ μ₁
  let ν : Fin N → Measure ℝ := fun k ↦ if k.1 = 0 then μ₁ else unitLaplace
  have : ∀ k : Fin N, IsProbabilityMeasure (ν k) := isProbabilityMeasure_layeredCoord μ₁
  have hε_nn : 0 ≤ ε := le_trans (add_nonneg hε' (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
    (by positivity)) (dpConst_nonneg ht))) hε
  have hviewA (T : Finset (Fin N)) (hT : T.card = t) (A₀ A₁ : ℝ) (hA : |A₀ - A₁| ≤ 1) :
      InformationTheory.IsApproxIndistinguishable ε 0 (C.viewA T A₀) (C.viewA T A₁) := by
    have hmapA (A : ℝ) : C.viewA T A = (Measure.pi ν).map (fun r (i : T) ↦
        C.a i.1 * A + (layeredMatrix N t x α₁ α₂ *ᵥ r) i.1) := by
      have hm1 : Measurable (fun (r : Fin N → ℝ) (i : T) ↦ C.a i.1 * A + r i.1) :=
        Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i.1)
      rw [CodingScheme.viewA_def, layeredScheme_μR, layeredNoisePi_def]
      exact Measure.map_map hm1 (measurable_layeredMatrix_mulVec N t x α₁ α₂)
    have hmul_row (r : Fin N → ℝ) (i : Fin N) :
        (layeredMatrix N t x α₁ α₂ *ᵥ r) i =
          if hi : i.1 < t then (x + α₁) * r ⟨0, lt_trans ht htN⟩ +
            α₂ * ∑ m : Fin (t - 1), vandermondeG t m ⟨i.1, hi⟩ * r ⟨m.1 + 1, by omega⟩
          else if i.1 = t then x * r ⟨0, lt_trans ht htN⟩ else r i := by
      simp only [Matrix.mulVec, dotProduct]
      by_cases hi1 : i.1 < t
      · rw [sum_finN_zero_mid ht htN (fun k hk ↦ by
            rw [layeredMatrix_le_ge ht x α₁ α₂ hi1.le hk, zero_mul])]
        simp only [hi1, ↓reduceDIte, Finset.mul_sum]
        congr 1
        · have h := layeredMatrix_lt_zero ht htN x α₁ α₂ ⟨i.1, hi1⟩
          rw [show (⟨i.1, lt_trans hi1 htN⟩ : Fin N) = i from Fin.ext rfl] at h; rw [h]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          have h := layeredMatrix_lt_mid htN x α₁ α₂ ⟨i.1, hi1⟩ m
          rw [show (⟨i.1, lt_trans hi1 htN⟩ : Fin N) = i from Fin.ext rfl] at h; rw [h]; ring
      · by_cases hi2 : i.1 = t
        · simp only [hi2, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨0, lt_trans ht htN⟩]
          · rw [layeredMatrix_apply_eq x α₁ α₂ hi2]; simp
          · intro k _ hk; rw [layeredMatrix_apply_eq x α₁ α₂ hi2]
            simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hi1, ↓reduceDIte, hi2, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · rw [layeredMatrix_apply_gt x α₁ α₂ (by omega)]; simp
          · intro k _ hk; rw [layeredMatrix_apply_gt x α₁ α₂ (by omega)]; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
    by_cases hmemt : (⟨t, htN⟩ : Fin N) ∈ T
    · have hcard_lt : (T.filter fun i : Fin N ↦ i.1 < t).card < t := by
        have hle := Finset.card_le_card (show T.filter (fun i : Fin N ↦ i.1 < t) ⊆
            T.erase ⟨t, htN⟩ from fun i hi ↦ by
              rcases Finset.mem_filter.mp hi with ⟨hiT, hilt⟩
              exact Finset.mem_erase.mpr ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega, hiT⟩)
        rw [Finset.card_erase_of_mem hmemt, hT] at hle; omega
      obtain ⟨k₀, hk₀⟩ := exists_missing_lt_of_card_lt htN hcard_lt
      let Gsub := vandermondeG_sub ht k₀
      let c : Fin (t - 1) → ℝ := Gsubᵀ⁻¹ *ᵥ (fun _ ↦ 1)
      have hc_id : Gsubᵀ *ᵥ c = fun _ ↦ 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (IsUnit.mk0 _ (by rw [Matrix.det_transpose]; exact det_vandermondeG_sub_ne_zero ht k₀)),
          Matrix.one_mulVec]
      let f (A : ℝ) (k : Fin N) (y : ℝ) : ℝ :=
        if k.1 = 0 then A + x * y
        else if hk : 1 ≤ k.1 ∧ k.1 < t then y + (-(α₁ / (α₂ * x)) * A * c ⟨k.1 - 1, by omega⟩)
        else y
      have hf_meas (A : ℝ) (k : Fin N) : Measurable (f A k) := by
        dsimp only [f]; split_ifs
        · exact measurable_const.add (measurable_const.mul measurable_id)
        · exact measurable_id.add measurable_const
        · exact measurable_id
      let Ψ (z : Fin N → ℝ) (i : T) : ℝ :=
        if hi : i.1.1 < t then ((x + α₁) / x) * z ⟨0, lt_trans ht htN⟩ +
          α₂ * ∑ m : Fin (t - 1), vandermondeG t m ⟨i.1.1, hi⟩ * z ⟨m.1 + 1, by omega⟩
        else if i.1.1 = t then z ⟨0, lt_trans ht htN⟩ else z i.1
      have hΨ_meas : Measurable Ψ := Measurable.of_eval fun i ↦ by
        dsimp only [Ψ]; split_ifs
        · exact (measurable_const.mul (measurable_pi_apply _)).add
            (measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦
              measurable_const.mul (measurable_pi_apply _)))
        · exact measurable_pi_apply _
        · exact measurable_pi_apply _
      have hcomp (A : ℝ) (r : Fin N → ℝ) (i : T) :
          Ψ (fun k ↦ f A k (r k)) i = C.a i.1 * A + (layeredMatrix N t x α₁ α₂ *ᵥ r) i.1 := by
        rw [hmul_row]; dsimp only [Ψ]
        by_cases hi1 : i.1.1 < t
        · simp only [hi1, ↓reduceDIte, C, layeredScheme_a, hi1.le, ↓reduceIte, one_mul]
          have hne : (⟨i.1.1, hi1⟩ : Fin t) ≠ k₀ := fun h ↦
            hk₀ ((Fin.ext (congrArg (fun a : Fin t ↦ a.1) h.symm) :
              (⟨k₀.1, lt_trans k₀.2 htN⟩ : Fin N) = i.1) ▸ i.2)
          obtain ⟨j, hj⟩ := exists_colSkip_eq ht hne
          have hsum_c : ∑ m : Fin (t - 1), vandermondeG t m ⟨i.1.1, hi1⟩ * c m = 1 := by
            have h1 := congrFun hc_id j
            simpa [Matrix.mulVec, dotProduct, Gsub, vandermondeG_sub_apply, vandermondeG_apply,
              hj] using h1
          have hsum_f : ∑ m : Fin (t - 1), vandermondeG t m ⟨i.1.1, hi1⟩ *
              f A ⟨m.1 + 1, by omega⟩ (r ⟨m.1 + 1, by omega⟩) =
              (∑ m : Fin (t - 1), vandermondeG t m ⟨i.1.1, hi1⟩ * r ⟨m.1 + 1, by omega⟩) -
                (α₁ / (α₂ * x)) * A := by
            have hterm (m : Fin (t - 1)) : vandermondeG t m ⟨i.1.1, hi1⟩ *
                f A ⟨m.1 + 1, by omega⟩ (r ⟨m.1 + 1, by omega⟩) =
                vandermondeG t m ⟨i.1.1, hi1⟩ * r ⟨m.1 + 1, by omega⟩ +
                  (-(α₁ / (α₂ * x)) * A) * (vandermondeG t m ⟨i.1.1, hi1⟩ * c m) := by
              have hm : 1 ≤ m.1 + 1 ∧ m.1 + 1 < t := ⟨by omega, by omega⟩
              simp only [f, Nat.succ_ne_zero, hm, and_self, ↓reduceIte, ↓reduceDIte,
                Nat.add_sub_cancel]
              ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c]; ring
          have hf0 : f A ⟨0, lt_trans ht htN⟩ (r ⟨0, lt_trans ht htN⟩) =
              A + x * r ⟨0, lt_trans ht htN⟩ := by simp [f]
          rw [hf0, hsum_f]; field_simp [hx.ne', hα₂.ne']; ring
        · by_cases hi2 : i.1.1 = t
          · simp [hi2, C, f]
          · simp only [hi1, ↓reduceDIte, hi2, ↓reduceIte, C, layeredScheme_a,
              show ¬ i.1.1 ≤ t by omega, zero_mul, zero_add]
            simp [f, show i.1.1 ≠ 0 by omega, show ¬ i.1.1 < t by omega]
      have hview_eq (A : ℝ) : C.viewA T A =
          (Measure.pi fun k : Fin N ↦ (ν k).map (f A k)).map Ψ := by
        have hfm : Measurable (fun (r : Fin N → ℝ) (k : Fin N) ↦ f A k (r k)) :=
          Measurable.of_eval fun k ↦ (hf_meas A k).comp (measurable_pi_apply k)
        rw [hmapA A, ← Measure.pi_map_pi (fun k ↦ (hf_meas A k).aemeasurable),
          Measure.map_map hΨ_meas hfm]
        congr 1; ext r i; exact (hcomp A r i).symm
      rw [hview_eq A₀, hview_eq A₁]
      let α_k : Fin N → ℝ := fun k ↦
        if k.1 = 0 then ε'
        else if hk : 1 ≤ k.1 ∧ k.1 < t then Real.sqrt 2 * (α₁ / (α₂ * x)) * |c ⟨k.1 - 1, by omega⟩|
        else 0
      have hind_k (k : Fin N) : InformationTheory.IsApproxIndistinguishable (α_k k) 0
          ((ν k).map (f A₀ k)) ((ν k).map (f A₁ k)) := by
        by_cases hk0 : k.1 = 0
        · simp only [α_k, hk0, ↓reduceIte, ν, f]
          have hm (A : ℝ) : μ₁.map (fun y ↦ A + x * y) =
              (μ₁.map (fun r ↦ x * r)).map (fun y ↦ A + y) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
          rw [hm A₀, hm A₁]; exact ((isSingleNodeDP_iff _ _).mp hDP1).2.2 A₀ A₁ hA
        · by_cases hkt : 1 ≤ k.1 ∧ k.1 < t
          · simp only [α_k, hk0, hkt, and_self, ↓reduceIte, ↓reduceDIte, ν, f, unitLaplace_def]
            rw [TauCeti.Probability.laplaceMeasure_map_add_const,
              TauCeti.Probability.laplaceMeasure_map_add_const]
            refine (InformationTheory.isApproxIndistinguishable_laplaceMeasure
              (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) _ _).mono ?_ le_rfl
            have hdiff : |(0 + -(α₁ / (α₂ * x)) * A₀ * c ⟨k.1 - 1, by omega⟩) -
                (0 + -(α₁ / (α₂ * x)) * A₁ * c ⟨k.1 - 1, by omega⟩)| =
                (α₁ / (α₂ * x)) * |c ⟨k.1 - 1, by omega⟩| * |A₀ - A₁| := by
              rw [show (0 + -(α₁ / (α₂ * x)) * A₀ * c ⟨k.1 - 1, by omega⟩) -
                  (0 + -(α₁ / (α₂ * x)) * A₁ * c ⟨k.1 - 1, by omega⟩) =
                  -((α₁ / (α₂ * x)) * c ⟨k.1 - 1, by omega⟩ * (A₀ - A₁)) by ring,
                abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α₁ / (α₂ * x))]
            rw [hdiff, div_div_eq_mul_div, div_one, mul_comm _ (Real.sqrt 2)]
            calc Real.sqrt 2 * (α₁ / (α₂ * x) * |c ⟨k.1 - 1, by omega⟩| * |A₀ - A₁|)
                ≤ Real.sqrt 2 * (α₁ / (α₂ * x) * |c ⟨k.1 - 1, by omega⟩| * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity))
                    (Real.sqrt_nonneg 2)
              _ = Real.sqrt 2 * (α₁ / (α₂ * x)) * |c ⟨k.1 - 1, by omega⟩| := by ring
          · simp only [α_k, hk0, hkt, ↓reduceIte, ↓reduceDIte, ν, f]
            rw [Measure.map_id']
            exact InformationTheory.isApproxIndistinguishable_zero_zero_refl unitLaplace
      have hsum_le : ∑ k : Fin N, α_k k ≤ ε := by
        rw [sum_finN_zero_mid ht htN (fun k hk ↦ by
          simp [α_k, show k.1 ≠ 0 by omega, show ¬ k.1 < t by omega])]
        have h0 : α_k ⟨0, lt_trans ht htN⟩ = ε' := by simp [α_k]
        have hmid : ∑ m : Fin (t - 1), α_k ⟨m.1 + 1, by omega⟩ =
            Real.sqrt 2 * (α₁ / (α₂ * x)) * ∑ m : Fin (t - 1), |c m| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hm : 1 ≤ m.1 + 1 ∧ m.1 + 1 < t := ⟨by omega, by omega⟩
          simp only [α_k, Nat.succ_ne_zero, hm, and_self, ↓reduceIte, ↓reduceDIte,
            Nat.add_sub_cancel]
        have hc_le : ∑ m : Fin (t - 1), |c m| ≤ dpConst ht :=
          Finset.single_le_sum
            (f := fun k : Fin t ↦ ∑ m : Fin (t - 1),
              |((vandermondeG_sub ht k)ᵀ⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) m|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k₀)
        rw [h0, hmid]
        have hmul := mul_le_mul_of_nonneg_left hc_le
          (by positivity : 0 ≤ Real.sqrt 2 * (α₁ / (α₂ * x)))
        linarith
      exact
        ((InformationTheory.IsApproxIndistinguishable.pi hind_k).mono hsum_le le_rfl).map hΨ_meas
    · let f (A : ℝ) (k : Fin N) (y : ℝ) : ℝ := if k.1 = 0 then A + (x + α₁) * y else y
      have hf_meas (A : ℝ) (k : Fin N) : Measurable (f A k) := by
        dsimp only [f]; split_ifs
        · exact measurable_const.add (measurable_const.mul measurable_id)
        · exact measurable_id
      let Ψ (z : Fin N → ℝ) (i : T) : ℝ :=
        if hi : i.1.1 < t then z ⟨0, lt_trans ht htN⟩ +
          α₂ * ∑ m : Fin (t - 1), vandermondeG t m ⟨i.1.1, hi⟩ * z ⟨m.1 + 1, by omega⟩
        else z i.1
      have hΨ_meas : Measurable Ψ := Measurable.of_eval fun i ↦ by
        dsimp only [Ψ]; split_ifs
        · exact (measurable_pi_apply _).add (measurable_const.mul
            (Finset.measurable_sum Finset.univ fun m _ ↦
              measurable_const.mul (measurable_pi_apply _)))
        · exact measurable_pi_apply _
      have hview_eq (A : ℝ) : C.viewA T A =
          (Measure.pi fun k : Fin N ↦ (ν k).map (f A k)).map Ψ := by
        have hfm : Measurable (fun (r : Fin N → ℝ) (k : Fin N) ↦ f A k (r k)) :=
          Measurable.of_eval fun k ↦ (hf_meas A k).comp (measurable_pi_apply k)
        rw [hmapA A, ← Measure.pi_map_pi (fun k ↦ (hf_meas A k).aemeasurable),
          Measure.map_map hΨ_meas hfm]
        congr 1; ext r i; dsimp only [Ψ]; rw [hmul_row]
        by_cases hi1 : i.1.1 < t
        · simp [hi1, hi1.le, C, f]; ring
        · have hi2 : i.1.1 ≠ t := fun h ↦ hmemt ((Fin.ext h.symm : (⟨t, htN⟩ : Fin N) = i.1) ▸ i.2)
          simp [hi1, hi2, show ¬ i.1.1 ≤ t by omega, show i.1.1 ≠ 0 by omega, C, f]
      rw [hview_eq A₀, hview_eq A₁]
      let α_k : Fin N → ℝ := fun k ↦ if k.1 = 0 then ε' else 0
      have hind_k (k : Fin N) : InformationTheory.IsApproxIndistinguishable (α_k k) 0
          ((ν k).map (f A₀ k)) ((ν k).map (f A₁ k)) := by
        by_cases hk0 : k.1 = 0
        · simp only [α_k, hk0, ↓reduceIte, ν, f]
          have hscale : 1 ≤ |(x + α₁) / x| := by
            rw [abs_of_pos (by positivity), one_le_div hx]; linarith
          have hDP2 := isSingleNodeDP_map_mul hscale hDP1
          have hm (A : ℝ) : μ₁.map (fun y ↦ A + (x + α₁) * y) =
              ((μ₁.map (fun r ↦ x * r)).map (fun y ↦ (x + α₁) / x * y)).map (fun z ↦ A + z) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop),
              Measure.map_map (by fun_prop) (by fun_prop)]
            congr 1; ext r; dsimp; field_simp [hx.ne']
          rw [hm A₀, hm A₁]; exact ((isSingleNodeDP_iff _ _).mp hDP2).2.2 A₀ A₁ hA
        · simp only [α_k, hk0, ↓reduceIte, ν, f]
          rw [Measure.map_id']
          exact InformationTheory.isApproxIndistinguishable_zero_zero_refl unitLaplace
      have hsum_eq : ∑ k : Fin N, α_k k = ε' := by
        rw [Finset.sum_eq_single ⟨0, lt_trans ht htN⟩]
        · simp [α_k]
        · intro k _ hne; simp [α_k, show k.1 ≠ 0 from fun h ↦ hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact ((InformationTheory.IsApproxIndistinguishable.pi hind_k).mono
        (by rw [hsum_eq]; linarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
          (by positivity : 0 ≤ α₁ / (α₂ * x))) (dpConst_nonneg ht)]) le_rfl).map hΨ_meas
  rw [isTNodeDP_iff]
  refine ⟨hε_nn, fun T hT ↦ ⟨hviewA T hT, fun B₀ B₁ hB ↦ ?_⟩⟩
  have hB_eq (y : ℝ) : C.viewB T y = C.viewA T y := by
    rw [CodingScheme.viewB_def, CodingScheme.viewA_def]; simp [C]
  rw [hB_eq B₀, hB_eq B₁]; exact hviewA T hT B₀ B₁ hB

/-- **Repaired Corollary 2.2.1 (`cor:achievability`, `model.tex:194-198`, adding `t < N`)**:
for `0 < t < N`, `ε > 0`, `η > 0`, and `δ > 0`, there exists a zero-mean finite-second-moment
`t`-node `ε`-DP coding scheme achieving LMSE within `δ` of the optimal bound
`η² (σ*(ε))⁴ / (η + (σ*(ε))²)²` simultaneously for all input distributions satisfying
Assumption 2.1. -/
theorem cor_achievability {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ C : CodingScheme N, C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧ IsTNodeDP C t ε ∧
      ∀ μA μB : Measure ℝ, IsInputDist η μA → IsInputDist η μB →
        C.lmse μA μB ≤ η ^ 2 * (optimalDPVar ε) ^ 2 / (η + optimalDPVar ε) ^ 2 + δ := by
  let vStar : ℝ := optimalDPVar ε
  have hvStar_pos : 0 < vStar := optimalDPVar_pos hε
  let g : ℝ → ℝ := fun v ↦ η ^ 2 * v ^ 2 / (η + v) ^ 2
  have hg_cont : ContinuousAt g vStar :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).div
      ((continuousAt_const.add continuousAt_id).pow 2) (by positivity)
  have hev_v := hg_cont.tendsto.eventually (Iio_mem_nhds (by linarith : g vStar < g vStar + δ / 2))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_v
  let v₀ : ℝ := vStar + r / 2
  have hv₀_gt : vStar < v₀ := by dsimp only [v₀]; linarith
  have hgv₀ : g v₀ < g vStar + δ / 2 := hr_sub (by
    rw [Real.dist_eq, show v₀ - vStar = r / 2 by dsimp only [v₀]; ring, abs_of_pos (by linarith)]
    linarith)
  obtain ⟨ε', hε'_pos, hε'_lt, μ, hμ_DP, hμ_Mem, hμ_mean, hμ_var_pos, hμ_var_lt⟩ :=
    exists_singleNodeDP_lt_var hε hv₀_gt
  have _ : IsProbabilityMeasure μ := ((isSingleNodeDP_iff _ _).mp hμ_DP).2.1
  let x : ℝ := Real.sqrt (variance id μ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hμ_var_pos
  have hx_sq : x ^ 2 = variance id μ := Real.sq_sqrt hμ_var_pos.le
  let μ₁ : Measure ℝ := μ.map (fun r ↦ r / x)
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hμ₁_Mem : MemLp id 2 μ₁ := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr ?_
    have hmul : MemLp (fun r ↦ x⁻¹ * r) 2 μ := hμ_Mem.const_mul x⁻¹
    exact hmul.ae_eq (Filter.Eventually.of_forall fun r ↦ by simp [div_eq_mul_inv, mul_comm])
  have hμ₁_zero : ∫ y, y ∂μ₁ = 0 := by
    change ∫ y, id y ∂(μ.map (fun r ↦ r / x)) = 0
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    simp [integral_div, hμ_mean]
  have hμ₁_sq : ∫ y, y ^ 2 ∂μ₁ = 1 := by
    have hmd : AEMeasurable (fun r : ℝ ↦ r / x) μ := (measurable_id.div_const x).aemeasurable
    change ∫ y, y ^ 2 ∂(μ.map (fun r ↦ r / x)) = 1
    rw [integral_map hmd (continuous_pow 2).aestronglyMeasurable]
    have hvar : ∫ r, r ^ 2 ∂μ = variance id μ := by
      have h := variance_eq_sub hμ_Mem; simp [hμ_mean] at h; exact h.symm
    simp_rw [div_pow]; rw [integral_div, hvar, hx_sq, div_self hμ_var_pos.ne']
  have hμ₁_DP : IsSingleNodeDP ε' (μ₁.map (fun r ↦ x * r)) := by
    have heq : μ₁.map (fun r ↦ x * r) = μ := by
      dsimp only [μ₁]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : (fun r ↦ x * r) ∘ (fun r ↦ r / x) = id :=
        funext fun r ↦ mul_div_cancel₀ r hx_pos.ne'
      rw [hid, Measure.map_id]
    rwa [heq]
  have hdp_tend :
      Tendsto (fun n ↦ ε' + Real.sqrt 2 * (seqAlpha1 n / (seqAlpha2 n * x)) * dpConst ht)
      atTop (𝓝 ε') := by
    have hq : Tendsto (fun n ↦ seqAlpha1 n / (seqAlpha2 n * x)) atTop (𝓝 0) := by
      rw [show (fun n ↦ seqAlpha1 n / (seqAlpha2 n * x)) =
          fun n ↦ (seqAlpha1 n / seqAlpha2 n) / x from
        funext fun n ↦ (div_div _ _ _).symm]
      simpa using tendsto_seqAlpha1_div_seqAlpha2.div_const x
    simpa using (tendsto_const_nhds (x := ε')).add
      (((tendsto_const_nhds (x := Real.sqrt 2)).mul hq).mul (tendsto_const_nhds (x := dpConst ht)))
  have hgx_lt : g (x ^ 2) < g vStar + δ := by
    have hmono : g (x ^ 2) ≤ g v₀ := by
      dsimp only [g]
      have ha : x ^ 2 / (η + x ^ 2) ≤ v₀ / (η + v₀) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_left (hx_sq ▸ hμ_var_lt.le) hη.le, mul_comm (x ^ 2) v₀]
      have hsq := sq_le_sq'
        (by linarith [div_nonneg (sq_nonneg x) (by positivity : 0 ≤ η + x ^ 2)]) ha
      rw [div_pow, div_pow] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
      simpa only [mul_div_assoc] using hmul
    linarith
  let rhs : ℕ → ℝ := fun n ↦ η ^ 2 * (x ^ 4 / (η + x ^ 2) ^ 2 +
    2 * seqAlpha1 n * η * x ^ 3 / (η + x ^ 2) ^ 3 + seqAlpha1 n ^ 2 * x ^ 2 / (η + x ^ 2) ^ 2 +
    x ^ 2 / (η + x ^ 2) ^ 2 * (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht)
  have hrhs_tend : Tendsto rhs atTop (𝓝 (g (x ^ 2))) := by
    have h1 : Tendsto (fun n ↦ 2 * seqAlpha1 n * η * x ^ 3 / (η + x ^ 2) ^ 3) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds.mul tendsto_seqAlpha1).mul tendsto_const_nhds).mul
        tendsto_const_nhds).div_const _
    have h2 : Tendsto (fun n ↦ seqAlpha1 n ^ 2 * x ^ 2 / (η + x ^ 2) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_seqAlpha1.pow 2).mul tendsto_const_nhds).div_const _
    have h3 : Tendsto (fun n ↦ x ^ 2 / (η + x ^ 2) ^ 2 *
        (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (tendsto_seqAlpha2_sq_div_seqAlpha1.pow 2)).mul
        tendsto_const_nhds)
    have hsum := ((tendsto_const_nhds (x := x ^ 4 / (η + x ^ 2) ^ 2)).add h1).add h2 |>.add h3
    simpa [rhs, g, mul_div_assoc, show (x ^ 2) ^ 2 = x ^ 4 by ring] using
      (tendsto_const_nhds (x := η ^ 2)).mul hsum
  obtain ⟨n, hn_dp, hn_lmse⟩ := ((hdp_tend.eventually (Iio_mem_nhds hε'_lt)).and
    (hrhs_tend.eventually (Iio_mem_nhds hgx_lt))).exists
  let C := layeredScheme N t x (seqAlpha1 n) (seqAlpha2 n) μ₁
  have hZm := layeredScheme_isZeroMean (N := N) (t := t) (x := x) (α₁ := seqAlpha1 n)
    (α₂ := seqAlpha2 n) hμ₁_Mem hμ₁_zero hμ₁_sq
  have hSm := layeredScheme_hasFiniteSecondMoment (N := N) (t := t) (x := x) (α₁ := seqAlpha1 n)
    (α₂ := seqAlpha2 n) hμ₁_Mem hμ₁_zero hμ₁_sq
  have hPos := layeredScheme_posDef_accNoiseCov ht htN hx_pos (seqAlpha1_pos n) (seqAlpha2_pos n)
    hη hμ₁_Mem hμ₁_zero hμ₁_sq
  have hDP := layeredScheme_isTNodeDP ht htN hx_pos (seqAlpha1_pos n) (seqAlpha2_pos n)
    hε'_pos.le hμ₁_DP hn_dp.le
  let wStar : Fin N → ℝ := (C.accFullCov η)⁻¹ *ᵥ (η ^ 2 • fun i ↦ C.a i * C.b i)
  refine ⟨C.withDecoder wStar 0, by simpa using hZm, by simpa using hSm, by simpa using hDP,
    fun μA μB hμA hμB ↦ ?_⟩
  have hlmse := (C.lmse_withDecoder_optimal_le_of_posDef hZm hSm hη hPos hμA hμB).1
  have hinv := layeredScheme_inv_one_add_accSNR_le ht htN hx_pos (seqAlpha1_pos n) (seqAlpha2_pos n)
    hη hμ₁_Mem hμ₁_zero hμ₁_sq
  have hbound : η ^ 2 / (1 + C.accSNR η) ≤ rhs n := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (sq_nonneg η)
  exact le_trans hlmse (le_trans hbound hn_lmse.le)

end DPAnalysis

/-! ### 6. Remark 1: Real-Valued BGW / Shamir Secret Sharing for `N ≥ 2t + 1` (`eq:remark5`) -/

section RealBGW

/-- `N × t` Vandermonde evaluation matrix with `(i, j)` entry `(i + 1)^(j + 1)`
(`model.tex:204-212`). -/
def bgwMatrix (N t : ℕ) : Matrix (Fin N) (Fin t) ℝ :=
  Matrix.of fun i j ↦ ((i.1 : ℝ) + 1) ^ (j.1 + 1)

@[simp] lemma bgwMatrix_apply (N t : ℕ) (i : Fin N) (j : Fin t) :
    bgwMatrix N t i j = ((i.1 : ℝ) + 1) ^ (j.1 + 1) := by rfl

/-- Exact Lagrange constant-term interpolation weights on the first `2t + 1` evaluation points
`1, 2, ..., 2t + 1` (`model.tex:204`). -/
noncomputable def bgwWeights (N t : ℕ) : Fin N → ℝ :=
  let V : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℝ := augVandermonde (2 * t + 1)
  fun i ↦ if hi : i.1 < 2 * t + 1 then V⁻¹ ⟨i.1, hi⟩ ⟨0, Nat.zero_lt_succ _⟩ else 0

lemma bgwWeights_sum_pow {N t : ℕ} (hN : 2 * t + 1 ≤ N) {d : ℕ} (hd : d < 2 * t + 1) :
    ∑ i : Fin N, bgwWeights N t i * ((i.1 : ℝ) + 1) ^ d = if d = 0 then 1 else 0 := by
  let V : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℝ := augVandermonde (2 * t + 1)
  have hdet : V.det ≠ 0 := det_augVandermonde_ne_zero (2 * t + 1)
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv V (IsUnit.mk0 _ hdet)) ⟨d, hd⟩)
    ⟨0, Nat.zero_lt_succ _⟩
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin N ↦ i.1 < 2 * t + 1)
    (fun i _ h ↦ by by_contra hlt; apply h; simp only [bgwWeights, hlt, ↓reduceDIte, zero_mul])]
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < 2 * t + 1),
      bgwWeights N t i * ((i.1 : ℝ) + 1) ^ d =
      ∑ j : Fin (2 * t + 1), V ⟨d, hd⟩ j * V⁻¹ j ⟨0, Nat.zero_lt_succ _⟩ :=
    Finset.sum_bij (fun (i : Fin N) hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun a : Fin (2 * t + 1) ↦ a.1) h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩)
      fun i hi ↦ by
        have hilt := (Finset.mem_filter.mp hi).2
        simp only [bgwWeights, hilt, ↓reduceDIte, V, augVandermonde_apply]
        ring
  rw [hbij]; rw [Matrix.mul_apply] at hmul; rw [hmul, Matrix.one_apply]
  by_cases hd0 : d = 0
  · simp [hd0]
  · simp [hd0]

lemma measurable_bgwMatrix_mulVec (N t : ℕ) :
    Measurable (fun r : Fin t → ℝ ↦ bgwMatrix N t *ᵥ r) :=
  Measurable.of_eval fun _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_pi_apply k)

/-- Real-valued BGW / Shamir secret sharing scheme (`model.tex:204-212`) with i.i.d.
`Laplace(0, σ / √2)` (variance `σ²`) polynomial coefficients and exact degree-`2t` decoder. -/
noncomputable def bgwScheme (N t : ℕ) (σ : ℝ) (hσ : 0 < σ) : CodingScheme N where
  μR := (InformationTheory.laplacePiMeasure (fun _ : Fin t ↦ (0 : ℝ)) (σ / Real.sqrt 2)).map
    (fun r ↦ bgwMatrix N t *ᵥ r)
  μS := (InformationTheory.laplacePiMeasure (fun _ : Fin t ↦ (0 : ℝ)) (σ / Real.sqrt 2)).map
    (fun r ↦ bgwMatrix N t *ᵥ r)
  a := fun _ ↦ 1
  b := fun _ ↦ 1
  w := bgwWeights N t
  w₀ := 0
  isProbR := by
    have _ := InformationTheory.isProbabilityMeasure_laplacePiMeasure
      (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)) (fun _ : Fin t ↦ (0 : ℝ))
    exact (Measure.isProbabilityMeasure_map_iff (measurable_bgwMatrix_mulVec N t).aemeasurable).mpr
      inferInstance
  isProbS := by
    have _ := InformationTheory.isProbabilityMeasure_laplacePiMeasure
      (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)) (fun _ : Fin t ↦ (0 : ℝ))
    exact (Measure.isProbabilityMeasure_map_iff (measurable_bgwMatrix_mulVec N t).aemeasurable).mpr
      inferInstance

lemma bgwScheme_decodedOutput_eq {N t : ℕ} (hN : 2 * t + 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (A B : ℝ) (r s : Fin t → ℝ) :
    (bgwScheme N t σ hσ).decodedOutput ((A, B), (bgwMatrix N t *ᵥ r, bgwMatrix N t *ᵥ s)) =
      A * B := by
  simp only [CodingScheme.decodedOutput_apply, bgwScheme, one_mul, add_zero, Matrix.mulVec,
    dotProduct, bgwMatrix_apply]
  have hexp (i : Fin N) : bgwWeights N t i *
      ((A + ∑ j : Fin t, ((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j) *
       (B + ∑ k : Fin t, ((i.1 : ℝ) + 1) ^ (k.1 + 1) * s k)) =
      A * B * (bgwWeights N t i * ((i.1 : ℝ) + 1) ^ 0) +
      (∑ k : Fin t, (A * s k) * (bgwWeights N t i * ((i.1 : ℝ) + 1) ^ (k.1 + 1))) +
      (∑ j : Fin t, (B * r j) * (bgwWeights N t i * ((i.1 : ℝ) + 1) ^ (j.1 + 1))) +
      ∑ j : Fin t, ∑ k : Fin t,
        (r j * s k) * (bgwWeights N t i * ((i.1 : ℝ) + 1) ^ (j.1 + k.1 + 2)) := by
    have hmul : (A + ∑ j : Fin t, ((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j) *
        (B + ∑ k : Fin t, ((i.1 : ℝ) + 1) ^ (k.1 + 1) * s k) =
        A * B + (∑ k : Fin t, A * (((i.1 : ℝ) + 1) ^ (k.1 + 1) * s k)) +
        (∑ j : Fin t, B * (((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j)) +
        ∑ j : Fin t, ∑ k : Fin t,
          (((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j) * (((i.1 : ℝ) + 1) ^ (k.1 + 1) * s k) := by
      rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      have hcross : ∑ j : Fin t, ((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j *
          ∑ k : Fin t, ((i.1 : ℝ) + 1) ^ (k.1 + 1) * s k =
          ∑ j : Fin t, ∑ k : Fin t,
            (((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j) * (((i.1 : ℝ) + 1) ^ (k.1 + 1) * s k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have hmulB : ∑ j : Fin t, ((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j * B =
          ∑ j : Fin t, B * (((i.1 : ℝ) + 1) ^ (j.1 + 1) * r j) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ B
      rw [hcross, hmulB]; abel
    rw [hmul, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · rw [pow_zero]; ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show j.1 + k.1 + 2 = (j.1 + 1) + (k.1 + 1) by omega, pow_add]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [bgwWeights_sum_pow hN (Nat.zero_lt_succ _)]; simp only [↓reduceIte, mul_one]
  have h1 : ∑ i : Fin N, ∑ k : Fin t,
      (A * s k) * (bgwWeights N t i * ((i.1 : ℝ) + 1) ^ (k.1 + 1)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, bgwWeights_sum_pow hN (by omega : k.1 + 1 < 2 * t + 1)]; simp
  have h2 : ∑ i : Fin N, ∑ j : Fin t,
      (B * r j) * (bgwWeights N t i * ((i.1 : ℝ) + 1) ^ (j.1 + 1)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, bgwWeights_sum_pow hN (by omega : j.1 + 1 < 2 * t + 1)]; simp
  have h3 : ∑ i : Fin N, ∑ j : Fin t, ∑ k : Fin t,
      (r j * s k) * (bgwWeights N t i * ((i.1 : ℝ) + 1) ^ (j.1 + k.1 + 2)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, bgwWeights_sum_pow hN (by omega : j.1 + k.1 + 2 < 2 * t + 1)]; simp
  linarith

/-- For `N ≥ 2t + 1`, `bgwScheme` achieves exact zero LMSE on all valid input distributions
(`model.tex:204`). -/
theorem bgwScheme_lmse_eq_zero {N t : ℕ} (hN : 2 * t + 1 ≤ N) {σ η : ℝ} (hσ : 0 < σ)
    {μA μB : Measure ℝ} (hμA : IsInputDist η μA) (hμB : IsInputDist η μB) :
    (bgwScheme N t σ hσ).lmse μA μB = 0 := by
  have _ : IsProbabilityMeasure μA := (isInputDist_iff η μA).mp hμA |>.1
  have _ : IsProbabilityMeasure μB := (isInputDist_iff η μB).mp hμB |>.1
  let π := InformationTheory.laplacePiMeasure (fun _ : Fin t ↦ (0 : ℝ)) (σ / Real.sqrt 2)
  have _ : IsProbabilityMeasure π := InformationTheory.isProbabilityMeasure_laplacePiMeasure
    (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)) (fun _ : Fin t ↦ (0 : ℝ))
  let M : (Fin t → ℝ) → (Fin N → ℝ) := fun r ↦ bgwMatrix N t *ᵥ r
  have hM : Measurable M := measurable_bgwMatrix_mulVec N t
  have hprod : (bgwScheme N t σ hσ).jointMeasure μA μB =
      ((μA.prod μB).prod (π.prod π)).map (Prod.map id (Prod.map M M)) := by
    rw [CodingScheme.jointMeasure_def]
    have h1 : (π.map M).prod (π.map M) = (π.prod π).map (Prod.map M M) :=
      Measure.map_prod_map π π hM hM
    have h2 : (μA.prod μB).prod ((π.prod π).map (Prod.map M M)) =
        ((μA.prod μB).map id).prod ((π.prod π).map (Prod.map M M)) := by rw [Measure.map_id]
    change (μA.prod μB).prod ((π.map M).prod (π.map M)) = _
    rw [h1, h2, Measure.map_prod_map (μA.prod μB) (π.prod π) measurable_id (hM.prodMap hM)]
  have hf_meas : Measurable (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦
      (ω.1.1 * ω.1.2 - (bgwScheme N t σ hσ).decodedOutput ω) ^ 2) := by
    refine ((measurable_fst.fst.mul measurable_fst.snd).sub ?_).pow_const 2
    have hdec : (bgwScheme N t σ hσ).decodedOutput = fun ω ↦
        (∑ i : Fin N, (bgwScheme N t σ hσ).w i *
          (((bgwScheme N t σ hσ).a i * ω.1.1 + ω.2.1 i) *
           ((bgwScheme N t σ hσ).b i * ω.1.2 + ω.2.2 i))) + (bgwScheme N t σ hσ).w₀ := by
      ext ω; simp [CodingScheme.decodedOutput_apply]
    rw [hdec]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_).add
      measurable_const
    have hm1 : Measurable (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦
        (bgwScheme N t σ hσ).a i * ω.1.1 + ω.2.1 i) :=
      (measurable_const.mul measurable_fst.fst).add
        ((measurable_pi_apply i).comp measurable_snd.fst)
    have hm2 : Measurable (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦
        (bgwScheme N t σ hσ).b i * ω.1.2 + ω.2.2 i) :=
      (measurable_const.mul measurable_fst.snd).add
        ((measurable_pi_apply i).comp measurable_snd.snd)
    exact hm1.mul hm2
  rw [CodingScheme.lmse_def, hprod,
    integral_map (measurable_id.prodMap (hM.prodMap hM)).aemeasurable hf_meas.aestronglyMeasurable]
  rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (Filter.Eventually.of_forall fun ⟨⟨A, B⟩, ⟨r, s⟩⟩ ↦ by
    dsimp only [Prod.map, id_eq]
    rw [bgwScheme_decodedOutput_eq hN hσ A B r s, sub_self, zero_pow two_ne_zero])]
  exact integral_zero _ _

/-- **Remark 1 (`eq:remark5`, `model.tex:204-214`)**: when `N ≥ 2t + 1`, for any `ε, η, δ > 0`,
real-valued BGW / Shamir secret sharing with sufficiently large Laplace variance achieves
exact zero LMSE, `t`-node `ε`-DP, positive-definite privacy noise covariances, and `privSNR < δ`. -/
theorem remark1_real_bgw {N t : ℕ} (ht : 0 < t) (hN : 2 * t + 1 ≤ N)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ C : CodingScheme N, C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧ IsTNodeDP C t ε ∧
      (∀ T : Finset (Fin N), T.card = t →
        (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) ∧
      C.privSNR t η < δ ∧
      ∀ μA μB : Measure ℝ, IsInputDist η μA → IsInputDist η μB → C.lmse μA μB = 0 := by
  let S : Finset { T : Finset (Fin N) // T.card = t } := Finset.univ
  have hVT_det (T : { T : Finset (Fin N) // T.card = t }) :
      let e : Fin t ≃ T.1 := (Fintype.equivFinOfCardEq (by simp [T.2])).symm
      (Matrix.of fun a j : Fin t ↦ (((e a).1.1 : ℝ) + 1) ^ (j.1 + 1)).det ≠ 0 := by
    intro e
    let c : Fin t → ℝ := fun a ↦ (((e a).1.1 : ℝ) + 1)
    have hfac : (Matrix.of fun a j : Fin t ↦ (((e a).1.1 : ℝ) + 1) ^ (j.1 + 1)) =
        Matrix.diagonal c * Matrix.vandermonde c := by
      ext a j; simp [c, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ, mul_comm]
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ by positivity) ?_
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact fun a₁ a₂ h ↦ e.injective (Subtype.ext (Fin.ext (Nat.cast_injective (by linarith :
      (((e a₁).1.1 : ℝ)) = (((e a₂).1.1 : ℝ))))))
  let uT (T : { T : Finset (Fin N) // T.card = t }) : Fin t → ℝ :=
    let e : Fin t ≃ T.1 := (Fintype.equivFinOfCardEq (by simp [T.2])).symm
    (Matrix.of fun a j : Fin t ↦ (((e a).1.1 : ℝ) + 1) ^ (j.1 + 1))⁻¹ *ᵥ (fun _ ↦ 1)
  let M_dp : ℝ := ∑ T ∈ S, ∑ j : Fin t, |uT T j|
  let M_snr : ℝ := ∑ T ∈ S, ((∑ j : Fin t, (uT T j) ^ 2) + 1)
  have hMdp_nn : 0 ≤ M_dp := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMsnr_nn : 0 ≤ M_snr := Finset.sum_nonneg fun T _ ↦
    add_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg (uT T j)) zero_le_one
  let σ : ℝ := max 1 (max (Real.sqrt 2 * M_dp / ε + 1) (Real.sqrt (η * M_snr / δ) + 1))
  have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hσ_dp : Real.sqrt 2 * M_dp / ε < σ :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hσ_snr : Real.sqrt (η * M_snr / δ) < σ :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let C := bgwScheme N t σ hσ
  have hb : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hlap_prob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (σ / Real.sqrt 2)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hlap_mem : MemLp id 2 (TauCeti.Probability.laplaceMeasure 0 (σ / Real.sqrt 2)) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa [sub_zero, sq_abs] using
      TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := σ / Real.sqrt 2) 0 2
  have hlap_zero : ∫ y, y ∂TauCeti.Probability.laplaceMeasure 0 (σ / Real.sqrt 2) = 0 :=
    TauCeti.Probability.integral_id_laplaceMeasure hb 0
  have hlap_sq : ∫ y, y ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (σ / Real.sqrt 2) = σ ^ 2 := by
    have h := InformationTheory.integral_sq_sub_laplaceMeasure hb 0
    simp only [sub_zero] at h
    rw [h, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  obtain ⟨_, hLp, hMean, hCov⟩ := pi_linear_moments
    (fun _ : Fin t ↦ TauCeti.Probability.laplaceMeasure 0 (σ / Real.sqrt 2)) (σ ^ 2)
    (fun _ ↦ hlap_mem) (fun _ ↦ hlap_zero) (fun _ ↦ hlap_sq) (bgwMatrix N t)
  have hSm : C.HasFiniteSecondMoment := by
    rw [CodingScheme.hasFiniteSecondMoment_iff]
    exact ⟨by simpa [C, bgwScheme, InformationTheory.laplacePiMeasure_def] using hLp,
      by simpa [C, bgwScheme, InformationTheory.laplacePiMeasure_def] using hLp⟩
  have hZm : C.IsZeroMean := by
    rw [CodingScheme.isZeroMean_iff]
    exact ⟨by simpa [C, bgwScheme, InformationTheory.laplacePiMeasure_def] using hMean,
      by simpa [C, bgwScheme, InformationTheory.laplacePiMeasure_def] using hMean⟩
  have hCovR : C.noiseCovR = σ ^ 2 • (bgwMatrix N t * (bgwMatrix N t)ᵀ) := by
    ext i j
    rw [C.noiseCovR_eq_integral_mul hZm hSm i j]
    simpa [C, bgwScheme, InformationTheory.laplacePiMeasure_def] using hCov i j
  have hquad_T (T : Finset (Fin N)) (w : T → ℝ) :
      w ⬝ᵥ (C.subNoiseCovR T *ᵥ w) =
        σ ^ 2 * ∑ j : Fin t, (∑ i : T, w i * bgwMatrix N t i.1 j) ^ 2 := by
    rw [← sum_quad_gram (fun (i : T) (j : Fin t) ↦ w i * bgwMatrix N t i.1 j), Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, CodingScheme.subNoiseCovR_apply, hCovR, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hPosR (T : Finset (Fin N)) (hT : T.card = t) : (C.subNoiseCovR T).PosDef := by
    have hPSD := C.posSemidef_subNoiseCovR hSm T
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hPSD.isHermitian fun w hw ↦
      lt_of_le_of_ne (by simpa using hPSD.dotProduct_mulVec_nonneg w) fun hzero ↦ hw ?_
    rw [star_trivial, hquad_T T w] at hzero
    have hsum0 : ∑ j : Fin t, (∑ i : T, w i * bgwMatrix N t i.1 j) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero.symm).resolve_left (sq_pos_of_pos hσ).ne'
    let e : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
    let V : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun a j ↦ (((e a).1.1 : ℝ) + 1) ^ (j.1 + 1)
    have hVTw : Vᵀ *ᵥ (w ∘ e) = 0 := by
      ext j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hj := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp hsum0 j (Finset.mem_univ j))
      rw [← hj]
      exact (e.sum_comp fun i : T ↦ bgwMatrix N t i.1 j * w i).trans
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    have hwe0 : w ∘ e = 0 := by
      have h := congrArg (Vᵀ⁻¹ *ᵥ ·) hVTw
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        (IsUnit.mk0 _ (by rw [Matrix.det_transpose]; exact hVT_det ⟨T, hT⟩)),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
    ext i; simpa using congrFun hwe0 (e.symm i)
  have hPosS (T : Finset (Fin N)) (hT : T.card = t) : (C.subNoiseCovS T).PosDef := by
    have heq : C.subNoiseCovS T = C.subNoiseCovR T := by ext i j; simp [C, bgwScheme]
    rw [heq]; exact hPosR T hT
  have hDP_view (T : Finset (Fin N)) (hT : T.card = t) (A₀ A₁ : ℝ) (hA : |A₀ - A₁| ≤ 1) :
      InformationTheory.IsApproxIndistinguishable ε 0 (C.viewA T A₀) (C.viewA T A₁) := by
    let e : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
    let V : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun a j ↦ (((e a).1.1 : ℝ) + 1) ^ (j.1 + 1)
    let u : Fin t → ℝ := uT ⟨T, hT⟩
    have hVu : V *ᵥ u = fun _ ↦ 1 := by
      dsimp only [u, uT]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (hVT_det ⟨T, hT⟩)), Matrix.one_mulVec]
    let Ψ (z : Fin t → ℝ) (i : T) : ℝ := (V *ᵥ z) (e.symm i)
    have hΨ_meas : Measurable Ψ := Measurable.of_eval fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hview_eq (A : ℝ) : C.viewA T A =
        (InformationTheory.laplacePiMeasure (A • u) (σ / Real.sqrt 2)).map Ψ := by
      rw [CodingScheme.viewA_def]
      change ((InformationTheory.laplacePiMeasure (fun _ : Fin t ↦ (0 : ℝ)) (σ / Real.sqrt 2)).map
        (fun r ↦ bgwMatrix N t *ᵥ r)).map (fun r (i : T) ↦ 1 * A + r i.1) = _
      have hshift : InformationTheory.laplacePiMeasure (A • u) (σ / Real.sqrt 2) =
          (InformationTheory.laplacePiMeasure (fun _ : Fin t ↦ (0 : ℝ)) (σ / Real.sqrt 2)).map
            (fun x : Fin t → ℝ ↦ x + A • u) := by
        rw [InformationTheory.laplacePiMeasure_map_add_const]
        congr 1; ext j; simp
      have hfm : Measurable (fun (r : Fin N → ℝ) (i : T) ↦ 1 * A + r i.1) :=
        Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i.1)
      have hadd : Measurable (fun x : Fin t → ℝ ↦ x + A • u) := measurable_id.add_const (A • u)
      rw [hshift, Measure.map_map hfm (measurable_bgwMatrix_mulVec N t),
        Measure.map_map hΨ_meas hadd]
      congr 1; ext r i; dsimp only [Function.comp_apply, Ψ]
      rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, hVu]
      simp only [smul_eq_mul, mul_one, one_mul, add_comm A]
      congr 1; simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, bgwMatrix_apply,
        Equiv.apply_symm_apply]
    rw [hview_eq A₀, hview_eq A₁]
    refine ((InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb (A₀ • u) (A₁ • u)).mono
      ?_ le_rfl).map hΨ_meas
    have hsum_le : ∑ j : Fin t, |(A₀ • u) j - (A₁ • u) j| ≤ M_dp := by
      calc ∑ j : Fin t, |A₀ * u j - A₁ * u j|
          = ∑ j : Fin t, |A₀ - A₁| * |u j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [← sub_mul, abs_mul]
        _ ≤ ∑ j : Fin t, 1 * |u j| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right hA (abs_nonneg _)
        _ = ∑ j : Fin t, |uT ⟨T, hT⟩ j| := by simp [u]
        _ ≤ M_dp := Finset.single_le_sum (s := S) (f := fun T' ↦ ∑ j : Fin t, |uT T' j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ (⟨T, hT⟩ : { T : Finset (Fin N) // T.card = t }))
    rw [div_div_eq_mul_div, mul_comm _ (Real.sqrt 2)]
    rw [div_le_iff₀ hσ]
    have h1 := (div_lt_iff₀ hε).mp hσ_dp
    have h2 := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg 2)
    linarith
  have hDP : IsTNodeDP C t ε := by
    rw [isTNodeDP_iff]; refine ⟨hε.le, fun T hT ↦ ⟨hDP_view T hT, fun B₀ B₁ hB ↦ ?_⟩⟩
    have hBeq (y : ℝ) : C.viewB T y = C.viewA T y := by
      rw [CodingScheme.viewB_def, CodingScheme.viewA_def]; rfl
    rw [hBeq B₀, hBeq B₁]; exact hDP_view T hT B₀ B₁ hB
  have hpriv_lt : C.privSNR t η < δ := by
    have hT_le (T : Finset (Fin N)) (hT : T.card = t) : C.privSNRA T η ≤ η * M_snr / σ ^ 2 := by
      let e : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
      let V : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun a j ↦ (((e a).1.1 : ℝ) + 1) ^ (j.1 + 1)
      let u : Fin t → ℝ := uT ⟨T, hT⟩
      have hVu : V *ᵥ u = fun _ ↦ 1 := by
        dsimp only [u, uT]; rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (hVT_det ⟨T, hT⟩)), Matrix.one_mulVec]
      let cT : ℝ := (∑ j : Fin t, (u j) ^ 2) + 1
      have hcT_pos : 0 < cT := by
        have : 0 ≤ ∑ j : Fin t, (u j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        dsimp only [cT]; linarith
      have hcT_le : cT ≤ M_snr := Finset.single_le_sum (s := S)
        (f := fun T' ↦ (∑ j : Fin t, (uT T' j) ^ 2) + 1)
        (fun T' _ ↦ add_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg (uT T' j)) zero_le_one)
        (Finset.mem_univ (⟨T, hT⟩ : { T : Finset (Fin N) // T.card = t }))
      have hquad_le (w : T → ℝ) : (σ ^ 2 / cT) * (w ⬝ᵥ (fun i : T ↦ C.a i.1)) ^ 2 ≤
          w ⬝ᵥ (C.subNoiseCovR T *ᵥ w) := by
        rw [hquad_T T w]
        have hdot : w ⬝ᵥ (fun i : T ↦ C.a i.1) =
            ∑ j : Fin t, u j * (∑ i : T, w i * bgwMatrix N t i.1 j) := by
          have h1 : w ⬝ᵥ (fun i : T ↦ C.a i.1) = ∑ a : Fin t, w (e a) * (V *ᵥ u) a := by
            simp only [dotProduct, C, bgwScheme, hVu]
            exact (e.sum_comp fun i : T ↦ w i * 1).symm
          rw [h1]
          calc ∑ a : Fin t, w (e a) * (V *ᵥ u) a
              = ∑ a : Fin t, ∑ j : Fin t, w (e a) * (V a j * u j) :=
                Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
            _ = ∑ j : Fin t, ∑ a : Fin t, u j * (w (e a) * bgwMatrix N t (e a).1 j) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦
                  Finset.sum_congr rfl fun a _ ↦ by simp [V]; ring
            _ = ∑ j : Fin t, u j * (∑ i : T, w i * bgwMatrix N t i.1 j) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [← Finset.mul_sum, e.sum_comp fun i : T ↦ w i * bgwMatrix N t i.1 j]
        have hcs : (w ⬝ᵥ (fun i : T ↦ C.a i.1)) ^ 2 ≤
            cT * ∑ j : Fin t, (∑ i : T, w i * bgwMatrix N t i.1 j) ^ 2 := by
          rw [hdot]
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u
            (fun j ↦ ∑ i : T, w i * bgwMatrix N t i.1 j)
          have hnn : 0 ≤ ∑ j : Fin t, (∑ i : T, w i * bgwMatrix N t i.1 j) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          dsimp only [cT]; nlinarith [h1, hnn]
        rw [div_mul_eq_mul_div, div_le_iff₀ hcT_pos]
        calc σ ^ 2 * (w ⬝ᵥ (fun i : T ↦ C.a i.1)) ^ 2
            ≤ σ ^ 2 * (cT * ∑ j : Fin t, (∑ i : T, w i * bgwMatrix N t i.1 j) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg σ)
          _ = σ ^ 2 * (∑ j : Fin t, (∑ i : T, w i * bgwMatrix N t i.1 j) ^ 2) * cT := by ring
      have hmm_ge := mmseQuad_ge_of_quad_ge hη (div_pos (sq_pos_of_pos hσ) hcT_pos) hquad_le
      have hmm_eq := mmseQuad_eq_of_posDef (fun i : T ↦ C.a i.1) (hPosR T hT) hη.le
      dsimp only at hmm_eq; rw [← privSNRA_eq_snr] at hmm_eq; rw [hmm_eq] at hmm_ge
      have hsnr_nn : 0 ≤ C.privSNRA T η := by
        rw [privSNRA_eq_snr, snr_posDef_eq (hPosR T hT)]
        exact mul_nonneg hη.le ((hPosR T hT).inv.posSemidef.dotProduct_mulVec_nonneg _)
      have h1 := (div_le_div_iff₀ (by positivity : 0 < 1 + η / (σ ^ 2 / cT))
        (by positivity : 0 < 1 + C.privSNRA T η)).mp hmm_ge
      have h2 : C.privSNRA T η ≤ η * cT / σ ^ 2 := by
        have : C.privSNRA T η ≤ η / (σ ^ 2 / cT) := by nlinarith [hη]
        rwa [div_div_eq_mul_div] at this
      exact le_trans h2
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcT_le hη.le) (sq_nonneg σ))
    have hsup_le : C.privSNR t η ≤ η * M_snr / σ ^ 2 := by
      rw [CodingScheme.privSNR_def]
      obtain ⟨T₀, hT₀, _⟩ := exists_finset_card_with_t ht (by omega : t < N)
      refine csSup_le ⟨_, ⟨T₀, hT₀, rfl⟩⟩ ?_
      rintro r ⟨T, hT, rfl⟩
      rw [privSNRB_eq_privSNRA_of_symm rfl rfl T η, max_self]; exact hT_le T hT
    have hlt : η * M_snr / σ ^ 2 < δ := by
      have hsq : η * M_snr / δ < σ ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (η * M_snr / δ)]) hσ_snr
        rwa [Real.sq_sqrt (by positivity)] at h1
      rw [div_lt_iff₀ (sq_pos_of_pos hσ)]
      linarith [(div_lt_iff₀ hδ).mp hsq]
    exact lt_of_le_of_lt hsup_le hlt
  exact ⟨C, hZm, hSm, hDP, fun T hT ↦ ⟨hPosR T hT, hPosS T hT⟩, hpriv_lt,
    fun μA μB hμA hμB ↦ bgwScheme_lmse_eq_zero hN hσ hμA hμB⟩

end RealBGW


end Papers.arxiv_2309_16105
