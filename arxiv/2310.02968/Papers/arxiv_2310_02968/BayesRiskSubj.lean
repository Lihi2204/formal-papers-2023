module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v1), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.BayesRisk

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Subject-Specific Bayes Risk, Posterior Optimality, and Sampling-Depth Rate Trade-Offs

Exact integrated Bayes risk identity, $L^2$ posterior-mean optimality, and two-sided asymptotic
Bayes risk rate bounds for the subject-specific function $f^{(1)}$ (Theorem 5), together with
single-subject vs. multi-subject sampling-depth trade-off comparisons in `arXiv:2310.02968v1`,
under standard Lean axioms.

## Source correspondence
From `bodytext.tex` and `proofs_v5.tex`:
- Theorem 5 (`\label{thm:lbbayesriskf}`, `bodytext.tex:197-205`, Sec. S.1 `proofs_v5.tex:9-240`):
  `TwoLevelBayesSetup.bayesRisk_postMeanF`, `TwoLevelBayesSetup.bayesRisk_postMeanF_le`,
  `TwoLevelBayesSetup.iInf_bayesRisk_subjOneFunc_eq`, `bayesRisk_subjOneFunc_rate`, and
  `iInf_bayesRisk_subjOneFunc_rate`.
- Sampling-depth rate trade-off comparisons (`bodytext.tex:130` and `bodytext.tex:208-215`):
  `popFunc_rate_parametric_iff`, `popFunc_rate_le_two_mul_inv_of_rpow_le`,
  `subjOneFunc_rate_eq_single_of_ge`, `subjOneFunc_rate_lt_single_of_lt`,
  `subjOneFunc_multi_lt_self_iff_rpow`, and `subjOneFunc_multi_lt_self_iff_delta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Exact Bayes Risk and Posterior Mean Optimality for Subject $f^{(1)}$ (Theorem 5) -/

namespace TwoLevelBayesSetup

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def subjOneResidualAtom (B : TwoLevelBayesSetup m Ω P) (n k : ℕ) (ω : Ω) : ℝ :=
  let w : ℝ := (n : ℝ) * (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1)
  let s : ℝ := (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) /
    ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))
  let v : ℝ := (1 - w) * s / (m : ℝ)
  (w + (m : ℝ) * v - 1) * √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
    ∑ j : Fin m,
      (if j.1 = 0 then (w + v - 1) * √(B.tlam k : ℝ) else v * √(B.tlam k : ℝ)) *
        bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω +
    ∑ j : Fin m,
      (if j.1 = 0 then (w + v) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
        else v * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) *
        bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω

private def subjOneAtomCoeff (B : TwoLevelBayesSetup m Ω P) (n k : ℕ) :
    ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ :=
  let w : ℝ := (n : ℝ) * (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1)
  let s : ℝ := (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) /
    ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))
  let v : ℝ := (1 - w) * s / (m : ℝ)
  fun a ↦ match a with
  | Sum.inl r => if r = k then (w + (m : ℝ) * v - 1) * √(B.lam k : ℝ) else 0
  | Sum.inr (Sum.inl p) =>
      if p.2 = k then
        (if p.1.1 = 0 then (w + v - 1) * √(B.tlam k : ℝ) else v * √(B.tlam k : ℝ))
      else 0
  | Sum.inr (Sum.inr p) =>
      if p.2 = k then
        (if p.1.1 = 0 then (w + v) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
          else v * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
      else 0

private lemma subjOneResidualAtom_eq_sum (B : TwoLevelBayesSetup m Ω P) (n k : ℕ) (ω : Ω) :
    subjOneResidualAtom B n k ω =
      ∑ a ∈ modeAtomFinset m k, subjOneAtomCoeff B n k a * bayesBaseAtoms B a ω := by
  rw [sum_modeAtomFinset]
  dsimp [subjOneResidualAtom, subjOneAtomCoeff]
  simp only [↓reduceIte]

private lemma subjOneResidualAtom_eq_sub (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (k : ℕ) (ω : Ω) :
    postMeanFCoord B.lam B.tlam m n k (bayesObsAtomMat B n ω) -
      (√(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
        √(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (⟨0, hm⟩, k))) ω) =
      subjOneResidualAtom B n k ω := by
  have hm0 : 0 < m := hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let j₀ : Fin m := ⟨0, hm0⟩
  let w : ℝ := (n : ℝ) * (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1)
  let s : ℝ := (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) /
    ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))
  let v : ℝ := (1 - w) * s / (m : ℝ)
  dsimp [subjOneResidualAtom]
  rw [postMeanFCoord_def, postMeanGCoord_def, subjOneObs_apply_of_pos hm0, allSubjMean_def]
  simp_rw [bayesObsAtomMat_def]
  have hobs_sum : (∑ j : Fin m,
      (√(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
        √(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω +
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω)) =
      (m : ℝ) * (√(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω) +
        (√(B.tlam k : ℝ) * (bayesBaseAtoms B (Sum.inr (Sum.inl (j₀, k))) ω +
          ∑ j : Fin m, if j.1 = 0 then 0 else
            bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω)) +
        (((n : ℝ) ^ (-(1 / 2 : ℝ))) * (bayesBaseAtoms B (Sum.inr (Sum.inr (j₀, k))) ω +
          ∑ j : Fin m, if j.1 = 0 then 0 else
            bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_fin_split_zero hm0 (fun j ↦ bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω),
      sum_fin_split_zero hm0 (fun j ↦ bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω)]
  rw [hobs_sum,
    sum_fin_split_zero hm0 (fun j : Fin m ↦
      (if j.1 = 0 then (w + v - 1) * √(B.tlam k : ℝ) else v * √(B.tlam k : ℝ)) *
        bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω),
    sum_fin_split_zero hm0 (fun j : Fin m ↦
      (if j.1 = 0 then (w + v) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
        else v * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) *
        bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω)]
  have hξ_rest :
      (∑ j : Fin m, if j.1 = 0 then 0 else
        (if j.1 = 0 then (w + v - 1) * √(B.tlam k : ℝ) else v * √(B.tlam k : ℝ)) *
          bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω) =
      v * √(B.tlam k : ℝ) *
        ∑ j : Fin m, if j.1 = 0 then 0 else bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hw_rest :
      (∑ j : Fin m, if j.1 = 0 then 0 else
        (if j.1 = 0 then (w + v) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
          else v * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) *
          bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω) =
      v * ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
        ∑ j : Fin m, if j.1 = 0 then 0 else bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hξ_rest, hw_rest]
  simp only [j₀, ↓reduceIte]
  dsimp [w, v, s]
  have hd1 : (n : ℝ) * (B.tlam k : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) ≠ 0 := by
    positivity
  field_simp [hm_pos.ne', hd1, hd2]
  ring

private lemma subjOneResidual_hasLaw (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (k : ℕ) :
    HasLaw (subjOneResidualAtom B n k)
      (gaussianReal 0
        (NNReal.mk
          ((B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1) +
            (B.lam k : ℝ) / (((n : ℝ) * (B.tlam k : ℝ) + 1) *
              ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))))
          (by positivity))) P := by
  have := B.isProbabilityMeasure
  have hm0 : 0 < m := hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hsum_eq : subjOneResidualAtom B n k =
      fun ω ↦ ∑ a ∈ modeAtomFinset m k, subjOneAtomCoeff B n k a * bayesBaseAtoms B a ω :=
    funext (subjOneResidualAtom_eq_sum B n k)
  have hlaw0 := hasLaw_finset_sum_mul_stdGaussian (bayesBaseAtoms_iIndepFun B)
    (bayesBaseAtoms_hasLaw B) (modeAtomFinset m k) (subjOneAtomCoeff B n k)
  have hvar : ((∑ a ∈ modeAtomFinset m k, NNReal.mk (subjOneAtomCoeff B n k a ^ 2) (sq_nonneg _) :
      ℝ≥0) : ℝ) =
      (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1) +
        (B.lam k : ℝ) / (((n : ℝ) * (B.tlam k : ℝ) + 1) *
          ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))) := by
    rw [NNReal.coe_sum, sum_modeAtomFinset]
    let w : ℝ := (n : ℝ) * (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1)
    let s : ℝ := (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) /
      ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))
    let v : ℝ := (1 - w) * s / (m : ℝ)
    have hterm1 : (∑ j : Fin m, (subjOneAtomCoeff B n k (Sum.inr (Sum.inl (j, k)))) ^ 2) =
        (w + v - 1) ^ 2 * (B.tlam k : ℝ) + ((m - 1 : ℕ) : ℝ) * (v ^ 2 * (B.tlam k : ℝ)) := by
      have hite : (fun j : Fin m ↦ (subjOneAtomCoeff B n k (Sum.inr (Sum.inl (j, k)))) ^ 2) =
          fun j : Fin m ↦ if j.1 = 0 then (w + v - 1) ^ 2 * (B.tlam k : ℝ)
            else v ^ 2 * (B.tlam k : ℝ) := by
        ext j; dsimp [subjOneAtomCoeff]; simp only [↓reduceIte, w, s, v]
        split_ifs <;> simp [mul_pow, Real.sq_sqrt (B.tlam k).coe_nonneg]
      rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
    have hterm2 : (∑ j : Fin m, (subjOneAtomCoeff B n k (Sum.inr (Sum.inr (j, k)))) ^ 2) =
        (w + v) ^ 2 * (n : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ) * (v ^ 2 * (n : ℝ)⁻¹) := by
      have hite : (fun j : Fin m ↦ (subjOneAtomCoeff B n k (Sum.inr (Sum.inr (j, k)))) ^ 2) =
          fun j : Fin m ↦ if j.1 = 0 then (w + v) ^ 2 * (n : ℝ)⁻¹ else v ^ 2 * (n : ℝ)⁻¹ := by
        ext j; dsimp [subjOneAtomCoeff]; simp only [↓reduceIte, w, s, v]
        split_ifs
        · simp only [mul_pow, rpow_neg_half_sq_eq_inv hn]
        · simp only [mul_pow, rpow_neg_half_sq_eq_inv hn]
      rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
    have hhead : (subjOneAtomCoeff B n k (Sum.inl k)) ^ 2 =
        (w + (m : ℝ) * v - 1) ^ 2 * (B.lam k : ℝ) := by
      dsimp [subjOneAtomCoeff, w, s, v]
      simp only [↓reduceIte, mul_pow, Real.sq_sqrt (B.lam k).coe_nonneg]
    simp only [NNReal.coe_mk]
    rw [hhead, hterm1, hterm2, hm_cast]
    dsimp [w, v, s]
    have hden1 : (n : ℝ) * (B.tlam k : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : (n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) ≠ 0 := by
      positivity
    field_simp [hm_pos.ne', hn_pos.ne', hden1, hden2]
    ring
  rw [hsum_eq]
  refine ⟨hlaw0.aemeasurable, hlaw0.map_eq.trans ?_⟩
  congr 1; ext; exact hvar

private lemma subjOneResidual_ae_eq (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (∀ᵐ ω ∂P, ∀ k : ℕ,
      ⟪B.ψ k, postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) -
        B.bayesSubjFunc ⟨0, hm⟩ ω⟫_ℝ =
        subjOneResidualAtom B n k ω) := by
  have := B.isProbabilityMeasure
  have hm0 : 0 < m := hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let j₀ : Fin m := ⟨0, hm0⟩
  let targetTerm : ℕ → ℝ := fun k ↦
    (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1) +
      (B.lam k : ℝ) / (((n : ℝ) * (B.tlam k : ℝ) + 1) *
        ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)))
  have htarget_sum : Summable targetTerm := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) B.summable_tlam).add
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) B.summable_lam)
    · exact div_le_self (B.tlam k).coe_nonneg
        (by linarith [mul_nonneg hn_pos.le (B.tlam k).coe_nonneg])
    · have hden : 1 ≤ ((n : ℝ) * (B.tlam k : ℝ) + 1) *
          ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)) := by
        have h1 : 1 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 := by
          linarith [mul_nonneg hn_pos.le (B.tlam k).coe_nonneg]
        have h2 : 1 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) := by
          linarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (B.lam k).coe_nonneg]
        nlinarith
      exact div_le_self (B.lam k).coe_nonneg hden
  let c : ℕ → Ω → ℝ := fun k ω ↦ postMeanFCoord B.lam B.tlam m n k (B.bayesObsMatrix n ω)
  have hc_meas : ∀ k : ℕ, AEMeasurable (c k) P := by
    intro k
    have hm_coord : Measurable (fun Y : Fin m → ℕ → ℝ ↦ postMeanFCoord B.lam B.tlam m n k Y) := by
      have heq : (fun Y : Fin m → ℕ → ℝ ↦ postMeanFCoord B.lam B.tlam m n k Y) =
          fun Y ↦ ((n : ℝ) * (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1)) * subjOneObs Y k +
            (1 / ((n : ℝ) * (B.tlam k : ℝ) + 1)) *
              (((n : ℝ) * (m : ℝ) * (B.lam k : ℝ) /
                ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))) *
                allSubjMean Y k) := by
        funext Y; rw [postMeanFCoord_def, postMeanGCoord_def]
      rw [heq]
      exact (measurable_const.mul (measurable_subjOneObs k)).add
        (measurable_const.mul (measurable_const.mul (measurable_allSubjMean k)))
    exact hm_coord.comp_aemeasurable (B.aemeasurable_bayesObsMatrix n)
  let atomSubj : ℕ → Ω → ℝ := fun k ω ↦
    √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
      √(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j₀, k))) ω
  have hsubj_law : ∀ k : ℕ, HasLaw (atomSubj k) (gaussianReal 0 (B.lam k + B.tlam k)) P := by
    intro k
    have hind_pair :
        IndepFun (bayesBaseAtoms B (Sum.inl k))
          (bayesBaseAtoms B (Sum.inr (Sum.inl (j₀, k)))) P :=
      (bayesBaseAtoms_iIndepFun B).indepFun Sum.inl_ne_inr
    have hind_scaled :
        IndepFun (fun ω ↦ √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω)
          (fun ω ↦ √(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j₀, k))) ω) P :=
      hind_pair.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    have h1 := gaussianReal_const_mul (bayesBaseAtoms_hasLaw B (Sum.inl k)) √(B.lam k : ℝ)
    have h2 :=
      gaussianReal_const_mul (bayesBaseAtoms_hasLaw B (Sum.inr (Sum.inl (j₀, k))))
        √(B.tlam k : ℝ)
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind_scaled h1 h2
    have hvar : NNReal.mk (√(B.lam k : ℝ) ^ 2) (sq_nonneg _) * 1 +
        NNReal.mk (√(B.tlam k : ℝ) ^ 2) (sq_nonneg _) * 1 = B.lam k + B.tlam k := by
      ext; simp [Real.sq_sqrt (B.lam k).coe_nonneg, Real.sq_sqrt (B.tlam k).coe_nonneg]
    refine ⟨h1.aemeasurable.add h2.aemeasurable, hsum.trans ?_⟩
    rw [show √(B.lam k : ℝ) * 0 + √(B.tlam k : ℝ) * 0 = 0 by ring, hvar]
  have hc_int_val : ∀ k : ℕ, Integrable (fun ω ↦ c k ω ^ 2) P ∧
      ∫ ω, c k ω ^ 2 ∂P ≤ 2 * targetTerm k + 2 * ((B.lam k : ℝ) + (B.tlam k : ℝ)) := by
    intro k
    have hres := integrable_and_integral_sq_of_hasLaw_centered_gaussian
      (subjOneResidual_hasLaw B hm hn k)
    have hsub := integrable_and_integral_sq_of_hasLaw_centered_gaussian (hsubj_law k)
    have hae_c : c k =ᵐ[P] fun ω ↦ subjOneResidualAtom B n k ω + atomSubj k ω := by
      filter_upwards [bayesObsMatrix_ae_eq_atomMat B n] with ω hY
      dsimp only [c, atomSubj, j₀]
      rw [hY, ← subjOneResidualAtom_eq_sub B hm k ω]; ring
    have hc_int : Integrable (fun ω ↦ c k ω ^ 2) P := by
      refine Integrable.mono' ((hres.1.const_mul 2).add (hsub.1.const_mul 2))
        ((hc_meas k).aestronglyMeasurable.pow 2) ?_
      filter_upwards [hae_c] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), hω]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (subjOneResidualAtom B n k ω - atomSubj k ω)]
    refine ⟨hc_int, ?_⟩
    have hint_le : ∫ ω, c k ω ^ 2 ∂P ≤
        ∫ ω, (2 * subjOneResidualAtom B n k ω ^ 2 + 2 * atomSubj k ω ^ 2) ∂P := by
      refine integral_mono_ae hc_int ((hres.1.const_mul 2).add (hsub.1.const_mul 2)) ?_
      filter_upwards [hae_c] with ω hω; rw [hω]
      nlinarith [sq_nonneg (subjOneResidualAtom B n k ω - atomSubj k ω)]
    rw [integral_add (hres.1.const_mul 2) (hsub.1.const_mul 2), integral_const_mul,
      integral_const_mul, hres.2, hsub.2, NNReal.coe_add] at hint_le
    exact hint_le
  have hc_sum_int : Summable (fun k : ℕ ↦ ∫ ω, c k ω ^ 2 ∂P) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (hc_int_val k).2)
      ((htarget_sum.mul_left 2).add ((B.summable_lam.add B.summable_tlam).mul_left 2))
  have hc_ae_sum : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ c k ω ^ 2) :=
    ae_summable_sq_of_summable_integral_sq hc_meas (fun k ↦ (hc_int_val k).1) hc_sum_int
  filter_upwards [hc_ae_sum, B.bayes_coords_ae_eq n, bayesObsMatrix_ae_eq_atomMat B n]
    with ω hcsum hω hY k
  rw [real_inner_comm, inner_sub_left, postMeanF_def, inner_hilbertSeries_right B.ψ hcsum k]
  change c k ω - ⟪B.bayesSubjFunc j₀ ω, B.ψ k⟫_ℝ = _
  dsimp only [c]
  rw [hY, hω.2.1 j₀ k]
  have hsub := subjOneResidualAtom_eq_sub (n := n) B hm k ω
  simp only [bayesBaseAtoms_def, Sum.elim_inl, Sum.elim_inr] at hsub
  exact hsub

private lemma subjOneResidual_cov_obsAtom_eq_zero (B : TwoLevelBayesSetup m Ω P) {n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℕ) (j : Fin m) (r : ℕ) :
    cov[subjOneResidualAtom B n k, fun ω ↦ bayesObsAtomMat B n ω j r; P] = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [funext (subjOneResidualAtom_eq_sum B n k), cov_modeAtom_obsAtom]
  by_cases hrk : r = k
  · subst hrk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [subjOneAtomCoeff, ↓reduceIte]
    have hd1 : (n : ℝ) * (B.tlam r : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (n : ℝ) * (B.tlam r : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam r : ℝ) ≠ 0 := by
      positivity
    have h1 : ∀ a b : ℝ, (a * b) * b = a * b ^ 2 := fun a b ↦ by ring
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      rw [h1 _ √(B.lam r : ℝ), h1 _ √(B.tlam r : ℝ), h1 _ ((n : ℝ) ^ (-(1 / 2 : ℝ))),
        Real.sq_sqrt (B.lam r).coe_nonneg, Real.sq_sqrt (B.tlam r).coe_nonneg,
        rpow_neg_half_sq_eq_inv hn]
      field_simp [hm_pos.ne', hn_pos.ne', hd1, hd2]; ring
    · simp only [hj, ↓reduceIte]
      rw [h1 _ √(B.lam r : ℝ), h1 _ √(B.tlam r : ℝ), h1 _ ((n : ℝ) ^ (-(1 / 2 : ℝ))),
        Real.sq_sqrt (B.lam r).coe_nonneg, Real.sq_sqrt (B.tlam r).coe_nonneg,
        rpow_neg_half_sq_eq_inv hn]
      field_simp [hm_pos.ne', hn_pos.ne', hd1, hd2]; ring
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hrk

/-- **Exact Integrated Bayes Risk of the Subject-Specific Posterior Mean**
(`\label{thm:lbbayesriskf}`). -/
theorem bayesRisk_postMeanF (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Integrable
      (fun ω ↦ ‖postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) -
        B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P ∧
      ∫ ω, ‖postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) -
          B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P =
        ∑' k : ℕ,
          ((B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1) +
            (B.lam k : ℝ) / (((n : ℝ) * (B.tlam k : ℝ) + 1) *
              ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)))) := by
  have := B.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let targetTerm : ℕ → ℝ := fun k ↦
    (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1) +
      (B.lam k : ℝ) / (((n : ℝ) * (B.tlam k : ℝ) + 1) *
        ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)))
  have htarget_sum : Summable targetTerm := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) B.summable_tlam).add
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) B.summable_lam)
    · exact div_le_self (B.tlam k).coe_nonneg
        (by linarith [mul_nonneg hn_pos.le (B.tlam k).coe_nonneg])
    · have hden : 1 ≤ ((n : ℝ) * (B.tlam k : ℝ) + 1) *
          ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)) := by
        have h1 : 1 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 := by
          linarith [mul_nonneg hn_pos.le (B.tlam k).coe_nonneg]
        have h2 : 1 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) := by
          linarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (B.lam k).coe_nonneg]
        nlinarith
      exact div_le_self (B.lam k).coe_nonneg hden
  let u : Ω → L2Unit :=
    fun ω ↦ postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω
  have hsubj_aem : AEStronglyMeasurable (B.bayesSubjFunc ⟨0, hm⟩) P := by
    have heq : B.bayesSubjFunc ⟨0, hm⟩ = B.bayesSubjOneFunc := by
      funext ω; exact (B.bayesSubjOneFunc_eq_of_pos hm ω).symm
    rw [heq]; exact B.aestronglyMeasurable_bayesSubjOneFunc
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_postMeanF B.ψ B.lam B.tlam n).aestronglyMeasurable.comp_aemeasurable
      (B.aemeasurable_bayesObsMatrix n)).sub hsubj_aem
  have hcoord : ∀ k : ℕ,
      Integrable (fun ω ↦ ⟪u ω, B.ψ k⟫_ℝ ^ 2) P ∧
        ∫ ω, ⟪u ω, B.ψ k⟫_ℝ ^ 2 ∂P = targetTerm k := by
    intro k
    have hae : (fun ω ↦ ⟪u ω, B.ψ k⟫_ℝ) =ᵐ[P] subjOneResidualAtom B n k := by
      filter_upwards [subjOneResidual_ae_eq B hm hn] with ω hω
      rw [real_inner_comm]; exact hω k
    exact integrable_and_integral_sq_of_hasLaw_centered_gaussian
      ((subjOneResidual_hasLaw B hm hn k).congr hae)
  have hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, B.ψ k⟫_ℝ ^ 2 ∂P) :=
    htarget_sum.congr fun k ↦ ((hcoord k).2).symm
  obtain ⟨hu_int, hu_val⟩ :=
    integrable_and_integral_norm_sq_of_coord_sq B.ψ hu (fun k ↦ (hcoord k).1) hsum
  exact ⟨hu_int, hu_val.trans (tsum_congr fun k ↦ (hcoord k).2)⟩

/-- **Bayes Optimality of the Subject-Specific Posterior Mean**
(`\label{thm:lbbayesriskf}`). -/
theorem bayesRisk_postMeanF_le (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {fhat : (Fin m → ℕ → ℝ) → L2Unit} (hfhat_meas : StronglyMeasurable fhat)
    (hfhat_int :
      Integrable
        (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P) :
    ∫ ω, ‖postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) -
        B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P := by
  have := B.isProbabilityMeasure
  have hsubj_aem : AEStronglyMeasurable (B.bayesSubjFunc ⟨0, hm⟩) P := by
    have heq : B.bayesSubjFunc ⟨0, hm⟩ = B.bayesSubjOneFunc := by
      funext ω; exact (B.bayesSubjOneFunc_eq_of_pos hm ω).symm
    rw [heq]; exact B.aestronglyMeasurable_bayesSubjOneFunc
  exact bayesRisk_le_of_atom_residual B hsubj_aem
    (stronglyMeasurable_postMeanF B.ψ B.lam B.tlam n) (bayesRisk_postMeanF B hm hn).1
    (subjOneResidualAtom_eq_sum B n) (subjOneResidual_ae_eq B hm hn)
    (fun k ↦ (subjOneResidual_hasLaw B hm hn k).hasGaussianLaw.integrable)
    (subjOneResidual_cov_obsAtom_eq_zero B hm hn) hfhat_meas hfhat_int

/-- Exact infimum characterization of the subject-specific Bayes risk
(`\label{thm:lbbayesriskf}`). -/
theorem iInf_bayesRisk_subjOneFunc_eq (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (⨅ fhat : {fhat : (Fin m → ℕ → ℝ) → L2Unit //
        StronglyMeasurable fhat ∧
          Integrable
            (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P},
      ∫ ω, ‖fhat.1 (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P) =
      ∫ ω, ‖postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) -
        B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P := by
  let f₀ : {fhat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable fhat ∧
        Integrable
          (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P} :=
    ⟨postMeanF B.ψ B.lam B.tlam n, stronglyMeasurable_postMeanF B.ψ B.lam B.tlam n,
      (bayesRisk_postMeanF B hm hn).1⟩
  have hne : Nonempty {fhat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable fhat ∧
        Integrable
          (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P} := ⟨f₀⟩
  have hbdd : BddBelow (Set.range fun fhat : {fhat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable fhat ∧
        Integrable
          (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P} ↦
      ∫ ω, ‖fhat.1 (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P) :=
    ⟨0, by rintro _ ⟨fhat, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  exact le_antisymm (ciInf_le hbdd f₀)
    (le_ciInf fun fhat ↦ bayesRisk_postMeanF_le B hm hn fhat.2.1 fhat.2.2)

end TwoLevelBayesSetup

private lemma subjOne_ico_term_ge {c₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hd₂ : 0 < d₂)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {lam tlam : ℝ} (hlam_lo : c₁ * (((n * m : ℕ) : ℝ))⁻¹ ≤ lam)
    (htlam_bd : (n : ℝ) * tlam ≤ d₂) (htlam_nn : 0 ≤ tlam) :
    (c₁ / ((d₂ + 1) * (d₂ + 1 + c₁))) * (((n * m : ℕ) : ℝ))⁻¹ ≤
      lam / (((n : ℝ) * tlam + 1) * ((n : ℝ) * tlam + 1 + (n : ℝ) * (m : ℝ) * lam)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  rw [← one_div (((n * m : ℕ) : ℝ)), div_mul_div_comm, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at hlam_lo ⊢
  have hnm_lam : c₁ ≤ (n : ℝ) * (m : ℝ) * lam := by
    calc c₁ = ((n : ℝ) * (m : ℝ)) * (c₁ * (((n : ℝ) * (m : ℝ))⁻¹)) := by
            field_simp [hn_pos.ne', hm_pos.ne']
      _ ≤ (n : ℝ) * (m : ℝ) * lam :=
            mul_le_mul_of_nonneg_left hlam_lo (by positivity)
  have h1 : (n : ℝ) * tlam + 1 ≤ d₂ + 1 := by linarith
  have h2 : c₁ * ((n : ℝ) * tlam + 1 + (n : ℝ) * (m : ℝ) * lam) ≤
      (d₂ + 1 + c₁) * ((n : ℝ) * (m : ℝ) * lam) := by
    have h1' : c₁ * ((n : ℝ) * tlam + 1) ≤ c₁ * (d₂ + 1) :=
      mul_le_mul_of_nonneg_left h1 hc₁.le
    nlinarith
  have hprod : c₁ * (((n : ℝ) * tlam + 1) * ((n : ℝ) * tlam + 1 + (n : ℝ) * (m : ℝ) * lam)) ≤
      (d₂ + 1) * ((d₂ + 1 + c₁) * ((n : ℝ) * (m : ℝ) * lam)) := by
    calc c₁ * (((n : ℝ) * tlam + 1) * ((n : ℝ) * tlam + 1 + (n : ℝ) * (m : ℝ) * lam))
        = ((n : ℝ) * tlam + 1) * (c₁ * ((n : ℝ) * tlam + 1 + (n : ℝ) * (m : ℝ) * lam)) := by
            ring
      _ ≤ (d₂ + 1) * ((d₂ + 1 + c₁) * ((n : ℝ) * (m : ℝ) * lam)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
  calc c₁ * (((n : ℝ) * tlam + 1) * ((n : ℝ) * tlam + 1 + (n : ℝ) * (m : ℝ) * lam))
      ≤ (d₂ + 1) * ((d₂ + 1 + c₁) * ((n : ℝ) * (m : ℝ) * lam)) := hprod
    _ = lam * (((d₂ + 1) * (d₂ + 1 + c₁)) * ((n : ℝ) * (m : ℝ))) := by ring

private lemma subjOne_branch_lower {α c₁ αtilde d₂ d_lo : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hαtilde : 0 < αtilde) (hd₂ : 0 < d₂) (hd_lo : 0 < d_lo)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {lam tlam : ℕ → ℝ}
    (hlam_lo : ∀ k : ℕ, c₁ * (k + 1 : ℝ) ^ (-1 - 2 * α) ≤ lam k)
    (htlam_hi : ∀ k : ℕ, tlam k ≤ d₂ * (k + 1 : ℝ) ^ (-1 - 2 * αtilde))
    (htlam_nn : ∀ k : ℕ, 0 ≤ tlam k)
    (hterm1_ge : d_lo * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
      ∑' k : ℕ, tlam k / ((n : ℝ) * tlam k + 1))
    (hterm1_nn : ∀ k : ℕ, 0 ≤ tlam k / ((n : ℝ) * tlam k + 1))
    (hsum2 : Summable (fun k : ℕ ↦
      lam k / (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k))))
    (hterm2_nn : ∀ k : ℕ,
      0 ≤ lam k / (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k))) :
    min (d_lo / 3) (c₁ / (4 * (d₂ + 1) * (d₂ + 1 + c₁))) *
        ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (∑' k : ℕ, tlam k / ((n : ℝ) * tlam k + 1)) +
        (∑' k : ℕ, lam k /
          (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnm_ge1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by push_cast; nlinarith
  let c_branch : ℝ := c₁ / (4 * (d₂ + 1) * (d₂ + 1 + c₁))
  let K : ℕ := Nat.floor (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)))
  let Kt : ℕ := Nat.floor ((n : ℝ) ^ (1 / (1 + 2 * αtilde)))
  have hK_ge1 : 1 ≤ K :=
    Nat.le_floor (by exact_mod_cast Real.one_le_rpow hnm_ge1 (by positivity))
  have hK_le : (K : ℝ) ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) := Nat.floor_le (by positivity)
  have hlt_K : ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hKt_ge1 : 1 ≤ Kt :=
    Nat.le_floor (by exact_mod_cast Real.one_le_rpow hn_ge1 (by positivity))
  have hKt_le : (Kt : ℝ) ≤ (n : ℝ) ^ (1 / (1 + 2 * αtilde)) := Nat.floor_le (by positivity)
  have hlt_Kt : (n : ℝ) ^ (1 / (1 + 2 * αtilde)) < (Kt : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnm_rate_eq : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) =
      (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) * (((n * m : ℕ) : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; field_simp; ring
  have hn_rate_eq : (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) =
      ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; field_simp; ring
  have hinv_le : (((n * m : ℕ) : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ := by
    refine inv_anti₀ hn_pos ?_; push_cast; nlinarith
  by_cases hK_small : K ≤ 2 * Kt
  · have hKt_real_ge1 : (1 : ℝ) ≤ Kt := Nat.one_le_cast.mpr hKt_ge1
    have hK_real_le : (K : ℝ) ≤ 2 * (Kt : ℝ) := by exact_mod_cast hK_small
    have hpow_le3 : ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) ≤
        3 * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) := by linarith
    have hrate_le3 : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        3 * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
      rw [hnm_rate_eq, hn_rate_eq]
      calc (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) * (((n * m : ℕ) : ℝ))⁻¹
          ≤ (3 * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) * (n : ℝ)⁻¹ :=
              mul_le_mul hpow_le3 hinv_le (by positivity) (by positivity)
        _ = 3 * (((n : ℝ) ^ (1 / (1 + 2 * αtilde))) * (n : ℝ)⁻¹) := by ring
    calc min (d_lo / 3) c_branch * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
        ≤ (d_lo / 3) * (3 * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
            mul_le_mul (min_le_left _ _) hrate_le3 (by positivity) (by positivity)
      _ = d_lo * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by ring
      _ ≤ (∑' k : ℕ, tlam k / ((n : ℝ) * tlam k + 1)) +
            (∑' k : ℕ, lam k /
              (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k))) :=
            le_add_of_le_of_nonneg hterm1_ge (tsum_nonneg hterm2_nn)
  · have hKt_lt_K : Kt ≤ K := by omega
    have hcard_ge : (1 / 4 : ℝ) * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) ≤
        ((Finset.Ico Kt K).card : ℝ) := by
      rw [Nat.card_Ico]
      have hsub_ge : K ≤ 2 * (K - Kt) := by omega
      have hsub_real : (K : ℝ) ≤ 2 * ((K - Kt : ℕ) : ℝ) := by exact_mod_cast hsub_ge
      have hK_real_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_ge1
      linarith
    have hterm2_ico : ∀ k ∈ Finset.Ico Kt K,
        (4 * c_branch) * (((n * m : ℕ) : ℝ))⁻¹ ≤
          lam k / (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 +
            (n : ℝ) * (m : ℝ) * lam k)) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hKt_k, hk_K⟩
      have hk_ge_Kt : (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ (k + 1 : ℝ) := by
        have h1 : ((Kt + 1 : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hKt_k
        push_cast at h1; linarith
      have htlam_k_bd : (n : ℝ) * tlam k ≤ d₂ := by
        have hpow : (k + 1 : ℝ) ^ (-1 - 2 * αtilde) ≤
            ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ^ (-1 - 2 * αtilde) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hk_ge_Kt (by linarith)
        have hpow_eq : ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ^ (-1 - 2 * αtilde) =
            (n : ℝ)⁻¹ := by
          rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_neg_one]; congr 1; field_simp; ring
        calc (n : ℝ) * tlam k
            ≤ (n : ℝ) * (d₂ * (k + 1 : ℝ) ^ (-1 - 2 * αtilde)) :=
                mul_le_mul_of_nonneg_left (htlam_hi k) hn_pos.le
          _ ≤ (n : ℝ) * (d₂ * (n : ℝ)⁻¹) := by
                rw [hpow_eq] at hpow
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow hd₂.le) hn_pos.le
          _ = d₂ := by field_simp [hn_pos.ne']
      have hk_le_K : (k + 1 : ℝ) ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) :=
        (show (k + 1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hk_K).trans hK_le
      have hlam_k_ge : c₁ * (((n * m : ℕ) : ℝ))⁻¹ ≤ lam k := by
        have hpow : (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ^ (-1 - 2 * α) ≤
            (k + 1 : ℝ) ^ (-1 - 2 * α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hk_le_K (by linarith)
        have hpow_eq : (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ^ (-1 - 2 * α) =
            (((n * m : ℕ) : ℝ))⁻¹ := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]; congr 1; field_simp; ring
        rw [hpow_eq] at hpow
        exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans (hlam_lo k)
      have h4c : 4 * c_branch = c₁ / ((d₂ + 1) * (d₂ + 1 + c₁)) := by
        dsimp [c_branch]; field_simp [hd₂.ne', hc₁.ne']
      rw [h4c]
      exact subjOne_ico_term_ge hc₁ hd₂ hm hn hlam_k_ge htlam_k_bd (htlam_nn k)
    have hsum2_ge : c_branch * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        ∑' k : ℕ, lam k /
          (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k)) := by
      calc c_branch * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
          = ((1 / 4 : ℝ) * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) *
              ((4 * c_branch) * (((n * m : ℕ) : ℝ))⁻¹) := by
              rw [hnm_rate_eq]; ring
        _ ≤ ((Finset.Ico Kt K).card : ℝ) * ((4 * c_branch) * (((n * m : ℕ) : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _k ∈ Finset.Ico Kt K, (4 * c_branch) * (((n * m : ℕ) : ℝ))⁻¹ := by
              simp [nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico Kt K, lam k /
              (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k)) :=
              Finset.sum_le_sum hterm2_ico
        _ ≤ ∑' k : ℕ, lam k /
              (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k)) :=
              hsum2.sum_le_tsum _ fun k _ ↦ hterm2_nn k
    calc min (d_lo / 3) c_branch * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
        ≤ c_branch * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ ∑' k : ℕ, lam k /
            (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k)) :=
            hsum2_ge
      _ ≤ (∑' k : ℕ, tlam k / ((n : ℝ) * tlam k + 1)) +
            (∑' k : ℕ, lam k /
              (((n : ℝ) * tlam k + 1) * ((n : ℝ) * tlam k + 1 + (n : ℝ) * (m : ℝ) * lam k))) :=
            le_add_of_nonneg_left (tsum_nonneg hterm1_nn)

/-- **Two-Sided Asymptotic Bayes Risk Rate for Subject Function $f^{(1)}$**
(`\label{thm:lbbayesriskf}`). -/
theorem bayesRisk_subjOneFunc_rate {α c₁ c₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {m n : ℕ} (hm : 1 ≤ m), 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (B : TwoLevelBayesSetup m Ω P),
      B.α = α → B.c₁ = c₁ → B.c₂ = c₂ →
        B.αtilde = αtilde → B.d₁ = d₁ → B.d₂ = d₂ →
        C₁ * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          ∫ ω, ‖postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) -
            B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P ∧
        ∫ ω, ‖postMeanF B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) -
            B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P ≤
          C₂ * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁ hd₂
  obtain ⟨c_hi, hc_hi, hharm_hi⟩ := Real.tsum_weighted_rpow_div_le hα hc₁ hc₂_pos.le
  obtain ⟨d_lo, hd_lo, htharm_lo⟩ := Real.le_tsum_weighted_rpow_div (c₂ := d₂) hαtilde hd₁
  obtain ⟨d_hi, hd_hi, htharm_hi⟩ := Real.tsum_weighted_rpow_div_le hαtilde hd₁ hd₂_pos.le
  let c_branch : ℝ := c₁ / (4 * (d₂ + 1) * (d₂ + 1 + c₁))
  have hc_branch : 0 < c_branch := by dsimp [c_branch]; positivity
  let C_lo : ℝ := (1 / 2) * min (d_lo / 3) c_branch
  have hC_lo : 0 < C_lo := by dsimp [C_lo]; positivity
  refine ⟨C_lo, hC_lo, max d_hi c_hi, by positivity, ?_⟩
  intro m n hm hn Ω _ P B hBα hBc₁ hBc₂ hBαt hBd₁ hBd₂
  subst hBα hBc₁ hBc₂ hBαt hBd₁ hBd₂
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnm_ge1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by push_cast; nlinarith
  rw [(B.bayesRisk_postMeanF hm hn).2]
  let term1 : ℕ → ℝ := fun k ↦ (B.tlam k : ℝ) / ((n : ℝ) * (B.tlam k : ℝ) + 1)
  let term2 : ℕ → ℝ := fun k ↦
    (B.lam k : ℝ) / (((n : ℝ) * (B.tlam k : ℝ) + 1) *
      ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)))
  have hlam_bd := ((isPolyDecay_iff B.lam B.α B.c₁ B.c₂).mp B.hlam).2.2
  have htlam_bd := ((isPolyDecay_iff B.tlam B.αtilde B.d₁ B.d₂).mp B.htlam).2.2
  have htharm_hi_b := htharm_hi (fun k ↦ (B.tlam k).coe_nonneg)
    (fun k ↦ (htlam_bd k).1) (fun k ↦ (htlam_bd k).2) hn_ge1
  have htharm_lo_b := htharm_lo (fun k ↦ (htlam_bd k).1) (fun k ↦ (htlam_bd k).2) hn_ge1
  have hharm_hi_b := hharm_hi (fun k ↦ (B.lam k).coe_nonneg)
    (fun k ↦ (hlam_bd k).1) (fun k ↦ (hlam_bd k).2) hnm_ge1
  have hsum1 : Summable term1 := by
    refine htharm_hi_b.1.congr fun k ↦ ?_; dsimp [term1]; ring_nf
  have hsum2 : Summable term2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hharm_hi_b.1
    dsimp [term2]
    have h1 : 1 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 := by
      linarith [mul_nonneg hn_pos.le (B.tlam k).coe_nonneg]
    have h2 : 1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ) ≤
        ((n : ℝ) * (B.tlam k : ℝ) + 1) *
          ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)) := by
      push_cast
      have hpos2 : 0 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) := by
        positivity
      nlinarith
    exact div_le_div_of_nonneg_left (B.lam k).coe_nonneg (by positivity) h2
  have htsum1_ge : d_lo * (n : ℝ) ^ (-(2 * B.αtilde) / (1 + 2 * B.αtilde)) ≤ ∑' k : ℕ, term1 k := by
    have heq : (fun k : ℕ ↦ (B.tlam k : ℝ) / (1 + (n : ℝ) * (B.tlam k : ℝ))) = term1 := by
      ext k; dsimp [term1]; ring_nf
    rw [← heq]; exact htharm_lo_b
  have htsum1_le : (∑' k : ℕ, term1 k) ≤
      d_hi * (n : ℝ) ^ (-(2 * B.αtilde) / (1 + 2 * B.αtilde)) := by
    have heq : (fun k : ℕ ↦ (B.tlam k : ℝ) / (1 + (n : ℝ) * (B.tlam k : ℝ))) = term1 := by
      ext k; dsimp [term1]; ring_nf
    rw [← heq]; exact htharm_hi_b.2
  have htsum2_le : (∑' k : ℕ, term2 k) ≤
      c_hi * ((n * m : ℕ) : ℝ) ^ (-(2 * B.α) / (1 + 2 * B.α)) := by
    refine (hsum2.tsum_le_tsum (fun k ↦ ?_) hharm_hi_b.1).trans hharm_hi_b.2
    dsimp [term2]
    have h1 : 1 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 := by
      linarith [mul_nonneg hn_pos.le (B.tlam k).coe_nonneg]
    have h2 : 1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ) ≤
        ((n : ℝ) * (B.tlam k : ℝ) + 1) *
          ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)) := by
      push_cast
      have hpos2 : 0 ≤ (n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) := by
        positivity
      nlinarith
    exact div_le_div_of_nonneg_left (B.lam k).coe_nonneg (by positivity) h2
  rw [hsum1.tsum_add hsum2]
  refine ⟨?_, ?_⟩
  · have hbranch := subjOne_branch_lower hα hc₁ hαtilde hd₂_pos hd_lo hm hn
      (fun k ↦ (hlam_bd k).1) (fun k ↦ (htlam_bd k).2) (fun k ↦ (B.tlam k).coe_nonneg)
      htsum1_ge (fun _ ↦ by positivity) hsum2 (fun _ ↦ by positivity)
    have h1 : C_lo * (n : ℝ) ^ (-(2 * B.αtilde) / (1 + 2 * B.αtilde)) ≤
        (1 / 2) * ((∑' k : ℕ, term1 k) + (∑' k : ℕ, term2 k)) := by
      have hmin1 : C_lo ≤ d_lo / 2 := by
        dsimp [C_lo]
        have hm1 : min (d_lo / 3) c_branch ≤ d_lo / 3 := min_le_left _ _
        linarith
      calc C_lo * (n : ℝ) ^ (-(2 * B.αtilde) / (1 + 2 * B.αtilde))
          ≤ (d_lo / 2) * (n : ℝ) ^ (-(2 * B.αtilde) / (1 + 2 * B.αtilde)) :=
              mul_le_mul_of_nonneg_right hmin1 (by positivity)
        _ = (1 / 2) * (d_lo * (n : ℝ) ^ (-(2 * B.αtilde) / (1 + 2 * B.αtilde))) := by ring
        _ ≤ (1 / 2) * ((∑' k : ℕ, term1 k) + (∑' k : ℕ, term2 k)) :=
              mul_le_mul_of_nonneg_left
                (le_add_of_le_of_nonneg htsum1_ge (tsum_nonneg fun _ ↦ by positivity)) (by norm_num)
    have h2 : C_lo * ((n * m : ℕ) : ℝ) ^ (-(2 * B.α) / (1 + 2 * B.α)) ≤
        (1 / 2) * ((∑' k : ℕ, term1 k) + (∑' k : ℕ, term2 k)) := by
      dsimp [C_lo]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbranch (by norm_num)
    linarith
  · have h1 : (∑' k : ℕ, term1 k) ≤
        max d_hi c_hi * (n : ℝ) ^ (-(2 * B.αtilde) / (1 + 2 * B.αtilde)) :=
      htsum1_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : (∑' k : ℕ, term2 k) ≤
        max d_hi c_hi * ((n * m : ℕ) : ℝ) ^ (-(2 * B.α) / (1 + 2 * B.α)) :=
      htsum2_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [mul_add]
    exact add_le_add h1 h2

/-- **Two-Sided Asymptotic Minimax Bayes Risk Rate for Subject Function $f^{(1)}$**
(`\label{thm:lbbayesriskf}`). -/
theorem iInf_bayesRisk_subjOneFunc_rate {α c₁ c₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {m n : ℕ} (hm : 1 ≤ m), 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (B : TwoLevelBayesSetup m Ω P),
      B.α = α → B.c₁ = c₁ → B.c₂ = c₂ →
        B.αtilde = αtilde → B.d₁ = d₁ → B.d₂ = d₂ →
        C₁ * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          (⨅ fhat : {fhat : (Fin m → ℕ → ℝ) → L2Unit //
              StronglyMeasurable fhat ∧
                Integrable
                  (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P},
            ∫ ω, ‖fhat.1 (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P) ∧
        (⨅ fhat : {fhat : (Fin m → ℕ → ℝ) → L2Unit //
            StronglyMeasurable fhat ∧
              Integrable
                (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2) P},
          ∫ ω, ‖fhat.1 (B.bayesObsMatrix n ω) - B.bayesSubjFunc ⟨0, hm⟩ ω‖ ^ 2 ∂P) ≤
          C₂ * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hrate⟩ := bayesRisk_subjOneFunc_rate hα hc₁ hc₂ hαtilde hd₁ hd₂
  refine ⟨C₁, hC₁, C₂, hC₂, fun hm hn Ω _ P B h1 h2 h3 h4 h5 h6 ↦ ?_⟩
  rw [B.iInf_bayesRisk_subjOneFunc_eq hm hn]
  exact hrate hm hn B h1 h2 h3 h4 h5 h6

/-! ### 2. Single-Subject vs. Multi-Subject Sampling-Depth Rate Trade-Offs -/

/-- Parametric-rate threshold for estimating the population function $g$ (`bodytext.tex:130`):
for `0 < α` and `1 ≤ m, n`, `(n * m) ^ (-2 * α / (1 + 2 * α)) ≤ m⁻¹` iff `m ^ (1 / (2 * α)) ≤ n`. -/
theorem popFunc_rate_parametric_iff {α : ℝ} (hα : 0 < α) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤ (m : ℝ)⁻¹ ↔
      (m : ℝ) ^ (1 / (2 * α)) ≤ (n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1a : 0 < 1 + 2 * α := by linarith
  have h2a : 0 < 2 * α := by linarith
  have hneg : -(2 * α) / (1 + 2 * α) < 0 := by
    rw [neg_div, neg_lt_zero]; exact div_pos h2a h1a
  have hpow_eq :
      (m : ℝ)⁻¹ = ((m : ℝ) ^ ((1 + 2 * α) / (2 * α))) ^ (-(2 * α) / (1 + 2 * α)) := by
    rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_neg_one]
    congr 1; field_simp [h1a.ne', h2a.ne']
  have hmul_eq : (m : ℝ) ^ ((1 + 2 * α) / (2 * α)) = (m : ℝ) ^ (1 / (2 * α)) * (m : ℝ) := by
    have hsplit : (1 + 2 * α) / (2 * α) = 1 / (2 * α) + 1 := by
      field_simp [h2a.ne']
    rw [hsplit, Real.rpow_add hm_pos, Real.rpow_one]
  push_cast
  constructor
  · intro h
    rw [hpow_eq] at h
    have hbase : (m : ℝ) ^ ((1 + 2 * α) / (2 * α)) ≤ (n : ℝ) * (m : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hstrict := Real.rpow_lt_rpow_of_neg (by positivity) hlt hneg
      linarith
    rw [hmul_eq] at hbase
    exact le_of_mul_le_mul_right hbase hm_pos
  · intro h
    rw [hpow_eq]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hneg.le
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right h hm_pos.le

/-- When `m ^ (1 / (2 * α)) ≤ n`, the population Bayes risk rate
`m⁻¹ + (n * m) ^ (-2 * α / (1 + 2 * α))` is at most `2 * m⁻¹` (`bodytext.tex:130`). -/
theorem popFunc_rate_le_two_mul_inv_of_rpow_le {α : ℝ} (hα : 0 < α) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (h : (m : ℝ) ^ (1 / (2 * α)) ≤ (n : ℝ)) :
    (m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤ 2 * (m : ℝ)⁻¹ := by
  have hle := (popFunc_rate_parametric_iff hα hm hn).mpr h
  linarith

/-- No-gain regime `α ≥ αtilde` for subject-specific estimation (`bodytext.tex:209`): when
`0 < αtilde ≤ α`, the multi-subject Bayes risk rate has the same order as the single-subject rate
`n ^ (-2 * min α αtilde / (1 + 2 * min α αtilde))`. -/
theorem subjOneFunc_rate_eq_single_of_ge {α αtilde : ℝ} (hαtilde : 0 < αtilde) (hge : αtilde ≤ α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) ≤
        (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ∧
      (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        2 * (n : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  rw [min_eq_right hge]
  have hα : 0 < α := lt_of_lt_of_le hαtilde hge
  have hexp_le : -(2 * α) / (1 + 2 * α) ≤ -(2 * αtilde) / (1 + 2 * αtilde) := by
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hnm_ge : (n : ℝ) ≤ ((n * m : ℕ) : ℝ) := by push_cast; nlinarith
  have hterm_le : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
    calc ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
        ≤ (n : ℝ) ^ (-(2 * α) / (1 + 2 * α)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hnm_ge
              (by rw [neg_div, neg_nonpos]; positivity)
      _ ≤ (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

/-- Multi-subject improvement regime `α < αtilde` (`bodytext.tex:210`): when `0 < α < αtilde` and
`2 ≤ m, n`, the single-subject rate `n ^ (-2 * min α αtilde / (1 + 2 * min α αtilde))` is strictly
larger than both terms of the multi-subject Bayes risk rate. -/
theorem subjOneFunc_rate_lt_single_of_lt {α αtilde : ℝ} (hα : 0 < α) (hlt : α < αtilde)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) <
        (n : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) ∧
      ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) <
        (n : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) := by
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [min_eq_left hlt.le]
  have hαtilde : 0 < αtilde := lt_trans hα hlt
  have hexp_lt : -(2 * αtilde) / (1 + 2 * αtilde) < -(2 * α) / (1 + 2 * α) := by
    rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hnm_gt : (n : ℝ) < ((n * m : ℕ) : ℝ) := by push_cast; nlinarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hexp_lt, ?_⟩
  exact Real.rpow_lt_rpow_of_neg (by positivity) hnm_gt (by rw [neg_div, neg_lt_zero]; positivity)

/-- Saturation threshold in the number of subjects `m` (`bodytext.tex:214`): for `0 < α < αtilde`,
`1 ≤ m`, and `2 ≤ n`, `(n * m) ^ (-2 * α / (1 + 2 * α)) < n ^ (-2 * αtilde / (1 + 2 * αtilde))`
holds if and only if `n ^ ((αtilde / α - 1) / (1 + 2 * αtilde)) < m`. -/
theorem subjOneFunc_multi_lt_self_iff_rpow {α αtilde : ℝ} (hα : 0 < α) (hlt : α < αtilde)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) <
        (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ↔
      (n : ℝ) ^ ((αtilde / α - 1) / (1 + 2 * αtilde)) < (m : ℝ) := by
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn_gt1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hαtilde : 0 < αtilde := lt_trans hα hlt
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have h1a : 0 < 1 + 2 * α := by linarith
  have h1at : 0 < 1 + 2 * αtilde := by linarith
  have heq : (αtilde / α - 1) / (1 + 2 * αtilde) = (αtilde - α) / (α * (1 + 2 * αtilde)) := by
    field_simp [hα.ne', h1at.ne']
  push_cast
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    ← Real.log_lt_log_iff (by positivity) hm_pos,
    Real.log_rpow (by positivity), Real.log_rpow hn_pos, Real.log_rpow hn_pos,
    Real.log_mul hn_pos.ne' hm_pos.ne', heq]
  constructor
  · intro h
    have h2 : (2 * αtilde * Real.log n) / (1 + 2 * αtilde) <
        (2 * α * (Real.log n + Real.log m)) / (1 + 2 * α) := by
      have h' : (-(2 * α) / (1 + 2 * α)) * (Real.log n + Real.log m) <
          (-(2 * αtilde) / (1 + 2 * αtilde)) * Real.log n := h
      have hneg1 : (-(2 * α) / (1 + 2 * α)) * (Real.log n + Real.log m) =
          -((2 * α * (Real.log n + Real.log m)) / (1 + 2 * α)) := by ring
      have hneg2 : (-(2 * αtilde) / (1 + 2 * αtilde)) * Real.log n =
          -((2 * αtilde * Real.log n) / (1 + 2 * αtilde)) := by ring
      linarith
    rw [div_lt_div_iff₀ h1at h1a] at h2
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  · intro h
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h
    have h2 : (2 * αtilde * Real.log n) / (1 + 2 * αtilde) <
        (2 * α * (Real.log n + Real.log m)) / (1 + 2 * α) := by
      rw [div_lt_div_iff₀ h1at h1a]; linarith
    have hneg1 : (-(2 * α) / (1 + 2 * α)) * (Real.log n + Real.log m) =
        -((2 * α * (Real.log n + Real.log m)) / (1 + 2 * α)) := by ring
    have hneg2 : (-(2 * αtilde) / (1 + 2 * αtilde)) * Real.log n =
        -((2 * αtilde * Real.log n) / (1 + 2 * αtilde)) := by ring
    linarith

/-- Exponent-ratio `δ = log m / log n` criterion for subject-specific rate improvement
(`bodytext.tex:212-213`). -/
theorem subjOneFunc_multi_lt_self_iff_delta {α αtilde : ℝ} (hα : 0 < α) (hlt : α < αtilde)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    let δ : ℝ := Real.log (m : ℝ) / Real.log (n : ℝ)
    ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) <
        (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ↔
      αtilde < α * (1 + δ + 2 * αtilde * δ) := by
  dsimp only
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn_gt1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hαtilde : 0 < αtilde := lt_trans hα hlt
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have h1at : 0 < 1 + 2 * αtilde := by linarith
  rw [subjOneFunc_multi_lt_self_iff_rpow hα hlt hm hn,
    ← Real.log_lt_log_iff (by positivity) hm_pos, Real.log_rpow hn_pos]
  constructor
  · intro h
    have h1 : (αtilde / α - 1) / (1 + 2 * αtilde) < Real.log (m : ℝ) / Real.log (n : ℝ) :=
      (lt_div_iff₀ hlog_n).mpr h
    rw [div_lt_iff₀ h1at] at h1
    have h2 : αtilde / α < 1 + Real.log (m : ℝ) / Real.log (n : ℝ) +
        2 * αtilde * (Real.log (m : ℝ) / Real.log (n : ℝ)) := by linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hα).mp h2
  · intro h
    rw [mul_comm] at h
    have h1 : αtilde / α < 1 + Real.log (m : ℝ) / Real.log (n : ℝ) +
        2 * αtilde * (Real.log (m : ℝ) / Real.log (n : ℝ)) := (div_lt_iff₀ hα).mpr h
    have h2 : (αtilde / α - 1) / (1 + 2 * αtilde) < Real.log (m : ℝ) / Real.log (n : ℝ) := by
      rw [div_lt_iff₀ h1at]; linarith
    exact (lt_div_iff₀ hlog_n).mp h2

end Papers.arxiv_2310_02968
