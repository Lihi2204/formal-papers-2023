module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Li, Tianjiao Feng, Xiudeng Zheng,
   Sabin Lessard, Yi Tao, "Noise-induced stochastic Nash equilibrium", arXiv:2310.16501 (v1),
   https://arxiv.org/abs/2310.16501v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16501.Calculus

import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stochastic Nash Equilibrium: Weak Equilibria, Stability Index $D$, and Third-Order Indices

Analysis of Case 1 in `arXiv:2310.16501v1`: characterization of weak stochastic Nash equilibria
(weak SNE) by the almost-sure indifference condition $\mathbb{P}((\mathbf{A}\hat{\mathbf{v}})_1 =
(\mathbf{A}\hat{\mathbf{v}})_2) = 1$, uniqueness under the non-degeneracy hypothesis, the
four-way classification of solutions to Eq. (A7), reduction of the invasion payoff ratio to
$-(v - u)^2 D$, stochastic evolutionary stability of weak SNE iff $D < 0$, and evaluation of
$\partial F/\partial v$ and $\partial^2 F/\partial v^2$ at a weak SNE.

## Main declarations

- `isWeakSNE_iff_ae_strategyDiff_eq_zero`: $\hat{v} \in [0, 1]$ is a weak SNE iff
  $\mathbb{P}((\mathbf{A}\hat{\mathbf{v}})_1 = (\mathbf{A}\hat{\mathbf{v}})_2) = 1$ (Eq. A6).
- `weakSNE_unique`: uniqueness of the weak SNE when
  $\mathbb{P}(a_{11} = a_{21} \land a_{22} = a_{12}) < 1$.
- `weakSNE_classification`, `ratio_unique_of_ae_prop`: four-way classification of solutions
  to Eq. (A7) and uniqueness of the proportionality constant $r > 0$ in Case 1(iv).
- `isWeakSNE_one_of_ae_col1`, `isWeakSNE_zero_of_ae_col2`, `isWeakSNE_ratio_of_ae_prop`:
  explicit weak SNE and stability index $D$ formulas in the three non-degenerate subcases
  (Eq. 9–11).
- `expected_invasion_ratio_eq_neg_sq_mul_D`: Eq. (A13) expressing the expected relative invasion
  payoff as $-(v - u)^2 D$.
- `isSES_of_isWeakSNE_iff_D_neg`: a weak SNE is SES iff $D < 0$ (Eq. A8, A14).
- `dFdv_at_weakSNE`, `d2Fdv2_at_weakSNE`, `thirdOrderIndexG_sub_H`,
  `criticalThresholdU_eq_H_div_H_sub_G`: derivative identities (A20)–(A24) at a weak SNE.
- `isSNE_const_iff`, `isStrongSNE_const_iff`, `not_isStrongSNE_const_of_mem_Ioo`: deterministic
  specialization recovering classical NE and proving no completely mixed strategy is a strong NE
  in a constant game.

## Source correspondence

- `Li_etal_Stochastic_Nash_arXiv.tex`, `arXiv:2310.16501v1`:
  - Eq. (9)–(12) (lines 231–270): weak SNE uniqueness, pure and interior weak SNE formulas,
    SES criterion $D < 0$, and $\hat{u}$.
  - Conclusion (line 356): deterministic specialization covering classical NE and impossibility of
    completely mixed strict/strong NE in constant games.
  - Case 1, Eq. (A6)–(A14) (lines 417–498): four-case classification, algebraic determinant
    reduction, invasion ratio $-(v - u)^2 D$, and SES vs. non-SES dichotomy.
  - Eq. (A20)–(A24) (lines 571–575, 600–635): $\partial F(u, \hat{v})/\partial v = D$,
    $\partial^2 F(u, \hat{v})/\partial v^2 = -2(u G + (1 - u) H)$, and $G - H > 0$.

## Formalization Notes

- In Eq. (11) (line 251), the paper omits the positive factor $(1 + r)^2$ in the formula for
  $D$; `isWeakSNE_ratio_of_ae_prop` proves the exact identity
  $D = (1 + r)^2 \langle (a_{22} - a_{12}) / (r a_{22} + a_{21}) \rangle$, which preserves the
  sign equivalence $D < 0 \iff \langle (a_{22} - a_{12}) / (r a_{22} + a_{21}) \rangle < 0$.
-/

public section

namespace Papers.arxiv_2310_16501

open MeasureTheory

section PointwiseIdentities

lemma strategyDiff_eq_zero_iff (M : PayoffMatrix2) (v : ℝ) :
    strategyDiff M v = 0 ↔ (M 0 0 - M 1 0) * v = (M 1 1 - M 0 1) * (1 - v) := by
  rw [strategyDiff_eq, sub_eq_zero]

lemma contrastPayoff_mul_left_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) :
    contrastPayoff M * v = M 1 1 - M 0 1 := by
  have h1 := (strategyDiff_eq_zero_iff M v).mp hv
  rw [contrastPayoff_def]
  linear_combination h1

lemma contrastPayoff_mul_right_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) :
    contrastPayoff M * (1 - v) = M 0 0 - M 1 0 := by
  have h1 := (strategyDiff_eq_zero_iff M v).mp hv
  rw [contrastPayoff_def]
  linear_combination -h1

lemma invasion_diff_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) (u : ℝ) :
    strategyPayoff M v u - strategyPayoff M u u = -(v - u) ^ 2 * contrastPayoff M := by
  have h1 := (strategyDiff_eq_zero_iff M v).mp hv
  simp only [strategyPayoff_eq, contrastPayoff_def]
  linear_combination (v - u) * h1

lemma contrastPayoff_sq_mul_self_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) :
    (contrastPayoff M) ^ 2 * strategyPayoff M v v = contrastPayoff M * M.det := by
  have hc1 := contrastPayoff_mul_left_of_strategyDiff_eq_zero hv
  have hc2 := contrastPayoff_mul_right_of_strategyDiff_eq_zero hv
  calc (contrastPayoff M) ^ 2 * strategyPayoff M v v
    _ = (contrastPayoff M * v) ^ 2 * M 0 0 +
          (contrastPayoff M * v) * (contrastPayoff M * (1 - v)) * (M 0 1 + M 1 0) +
          (contrastPayoff M * (1 - v)) ^ 2 * M 1 1 := by
        simp only [strategyPayoff_eq]
        ring
    _ = (M 1 1 - M 0 1) ^ 2 * M 0 0 +
          (M 1 1 - M 0 1) * (M 0 0 - M 1 0) * (M 0 1 + M 1 0) +
          (M 0 0 - M 1 0) ^ 2 * M 1 1 := by
        rw [hc1, hc2]
    _ = contrastPayoff M * M.det := by
        simp only [contrastPayoff_def, Matrix.det_fin_two]
        ring

lemma det_eq_zero_of_strategyDiff_eq_zero_of_contrast_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) (hc : contrastPayoff M = 0) :
    M.det = 0 := by
  have h1 : M 1 1 - M 0 1 = 0 := by
    rw [← contrastPayoff_mul_left_of_strategyDiff_eq_zero hv, hc, zero_mul]
  have h2 : M 0 0 - M 1 0 = 0 := by
    rw [← contrastPayoff_mul_right_of_strategyDiff_eq_zero hv, hc, zero_mul]
  rw [Matrix.det_fin_two]
  linear_combination M 1 1 * h2 + M 1 0 * h1

lemma contrastPayoff_mul_self_eq_det_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) :
    contrastPayoff M * strategyPayoff M v v = M.det := by
  by_cases hc : contrastPayoff M = 0
  · rw [hc, zero_mul, det_eq_zero_of_strategyDiff_eq_zero_of_contrast_eq_zero hv hc]
  · have hsq := contrastPayoff_sq_mul_self_of_strategyDiff_eq_zero hv
    have hmul : contrastPayoff M * (contrastPayoff M * strategyPayoff M v v) =
        contrastPayoff M * M.det := by
      linarith [show contrastPayoff M * (contrastPayoff M * strategyPayoff M v v) =
        (contrastPayoff M) ^ 2 * strategyPayoff M v v by ring]
    exact mul_left_cancel₀ hc hmul

lemma det_eq_zero_iff_contrast_eq_zero_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) (hpay : strategyPayoff M v v ≠ 0) :
    M.det = 0 ↔ contrastPayoff M = 0 := by
  rw [← contrastPayoff_mul_self_eq_det_of_strategyDiff_eq_zero hv, mul_eq_zero]
  exact or_iff_left hpay

lemma contrast_sq_div_det_eq_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) (hpay : strategyPayoff M v v ≠ 0) :
    (contrastPayoff M) ^ 2 / M.det = contrastPayoff M / strategyPayoff M v v := by
  by_cases hc : contrastPayoff M = 0
  · simp [hc]
  · rw [← contrastPayoff_mul_self_eq_det_of_strategyDiff_eq_zero hv]
    field_simp

lemma contrast_cube_div_det_sq_eq_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) (hpay : strategyPayoff M v v ≠ 0) :
    (contrastPayoff M) ^ 3 / (M.det) ^ 2 = contrastPayoff M / (strategyPayoff M v v) ^ 2 := by
  by_cases hc : contrastPayoff M = 0
  · simp [hc]
  · rw [← contrastPayoff_mul_self_eq_det_of_strategyDiff_eq_zero hv]
    field_simp

lemma contrast_pow_four_div_det_sq_eq_of_strategyDiff_eq_zero {M : PayoffMatrix2} {v : ℝ}
    (hv : strategyDiff M v = 0) (hpay : strategyPayoff M v v ≠ 0) :
    (contrastPayoff M) ^ 4 / (M.det) ^ 2 =
      (contrastPayoff M) ^ 2 / (strategyPayoff M v v) ^ 2 := by
  by_cases hc : contrastPayoff M = 0
  · simp [hc]
  · rw [← contrastPayoff_mul_self_eq_det_of_strategyDiff_eq_zero hv]
    field_simp

end PointwiseIdentities

section WeakEquilibriumAnalysis

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
  {A : Ω → PayoffMatrix2} {lo hi : ℝ}

lemma prob_strategyDiff_eq_one_iff_ae (hAm : MeasurablePayoff A) (v : ℝ) :
    ℙ {ω | strategyDiff (A ω) v = 0} = 1 ↔ ∀ᵐ ω ∂ℙ, strategyDiff (A ω) v = 0 := by
  have hset : {ω | strategyDiff (A ω) v = 0} = (fun ω ↦ strategyDiff (A ω) v) ⁻¹' {0} := rfl
  rw [ae_iff, ← Set.compl_ofPred, hset,
    prob_compl_eq_zero_iff (hAm.measurable_strategyDiff v (measurableSet_singleton 0))]

/-- Characterization of weak SNE (Eq. A6): $\hat{v} \in [0, 1]$ is a weak SNE if and only if
$\mathbb{P}\big((\mathbf{A}\hat{\mathbf{v}})_1 = (\mathbf{A}\hat{\mathbf{v}})_2\big) = 1$. -/
theorem isWeakSNE_iff_ae_strategyDiff_eq_zero (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat : ℝ} (hvHat : vHat ∈ Set.Icc (0 : ℝ) 1) :
    IsWeakSNE ℙ A vHat ↔ ℙ {ω | strategyDiff (A ω) vHat = 0} = 1 := by
  rw [isWeakSNE_iff_expectedLogPayoff]
  constructor
  · rintro ⟨_, heq⟩
    by_contra hne1
    have hlt1 : ℙ {ω | strategyDiff (A ω) vHat = 0} < 1 :=
      lt_of_le_of_ne prob_le_one hne1
    have hconc := strictConcaveOn_expectedLogPayoff ℙ hAm hAb hvHat hlt1
    have hex : ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, u₀ ≠ vHat := by
      by_cases hv0 : vHat = 0
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by linarith⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Ne.symm hv0⟩
    obtain ⟨u₀, hu₀, hne⟩ := hex
    have ha : (0 : ℝ) < 1 / 2 := by norm_num
    have hb : (0 : ℝ) < 1 / 2 := by norm_num
    have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hstrict := hconc.2 hu₀ hvHat hne ha hb hab
    have hmid : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • vHat ∈ Set.Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) hu₀ hvHat ha.le hb.le hab
    have hq1 := heq u₀ hu₀
    have hq2 := heq ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • vHat) hmid
    simp only [smul_eq_mul] at hstrict hq2
    linarith
  · intro hprob
    refine ⟨hvHat, fun u hu ↦ ?_⟩
    have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp hprob
    simp only [expectedLogPayoff_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hmul0 : (u - vHat) * strategyDiff (A ω) vHat = 0 := by rw [hω, mul_zero]
    have hpay : strategyPayoff (A ω) u vHat = strategyPayoff (A ω) vHat vHat := by
      linarith [strategyPayoff_sub_self (A ω) u vHat, hmul0]
    rw [hpay]

/-- Uniqueness of weak SNE under the standing non-degeneracy hypothesis
$\mathbb{P}(a_{11} = a_{21},\, a_{22} = a_{12}) < 1$. -/
theorem weakSNE_unique (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {v₁ v₂ : ℝ} (hv₁ : IsWeakSNE ℙ A v₁) (hv₂ : IsWeakSNE ℙ A v₂) :
    v₁ = v₂ := by
  by_contra hne
  have hae₁ := (prob_strategyDiff_eq_one_iff_ae ℙ hAm v₁).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hv₁.mem_Icc).mp hv₁)
  have hae₂ := (prob_strategyDiff_eq_one_iff_ae ℙ hAm v₂).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hv₂.mem_Icc).mp hv₂)
  have hae_deg : ∀ᵐ ω ∂ℙ, A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1 := by
    filter_upwards [hae₁, hae₂] with ω h1 h2
    have hc : contrastPayoff (A ω) = 0 := by
      have hdiff : (v₁ - v₂) * contrastPayoff (A ω) = 0 := by
        linarith [strategyDiff_sub_strategyDiff (A ω) v₁ v₂]
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have h11 : A ω 1 1 - A ω 0 1 = 0 := by
      rw [← contrastPayoff_mul_left_of_strategyDiff_eq_zero h1, hc, zero_mul]
    have h00 : A ω 0 0 - A ω 1 0 = 0 := by
      rw [← contrastPayoff_mul_right_of_strategyDiff_eq_zero h1, hc, zero_mul]
    exact ⟨sub_eq_zero.mp h00, sub_eq_zero.mp h11⟩
  have hmeas_deg : MeasurableSet {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} :=
    (measurableSet_eq_fun (hAm.measurable_entry 0 0) (hAm.measurable_entry 1 0)).inter
      (measurableSet_eq_fun (hAm.measurable_entry 1 1) (hAm.measurable_entry 0 1))
  have hp1 : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} = 1 := by
    rw [← prob_compl_eq_zero_iff hmeas_deg, Set.compl_ofPred]
    exact ae_iff.mp hae_deg
  exact absurd hp1 (ne_of_lt hnondeg)

/-- Four-way classification of solutions $\hat{v} \in [0, 1]$ to Eq. (A7). -/
theorem weakSNE_classification (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    (ℙ {ω | A ω 0 0 = A ω 1 0} = 1 ∧ ℙ {ω | A ω 1 1 = A ω 0 1} = 1) ∨
    (ℙ {ω | A ω 0 0 = A ω 1 0} = 1 ∧ ℙ {ω | A ω 1 1 = A ω 0 1} < 1 ∧ vHat = 1) ∨
    (ℙ {ω | A ω 0 0 = A ω 1 0} < 1 ∧ ℙ {ω | A ω 1 1 = A ω 0 1} = 1 ∧ vHat = 0) ∨
    (ℙ {ω | A ω 0 0 = A ω 1 0} < 1 ∧ ℙ {ω | A ω 1 1 = A ω 0 1} < 1 ∧
      ∃ r > 0, vHat = 1 / (1 + r) ∧
        ℙ {ω | A ω 0 0 - A ω 1 0 = r * (A ω 1 1 - A ω 0 1)} = 1) := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  have hm1 : MeasurableSet {ω | A ω 0 0 = A ω 1 0} :=
    measurableSet_eq_fun (hAm.measurable_entry 0 0) (hAm.measurable_entry 1 0)
  have hm2 : MeasurableSet {ω | A ω 1 1 = A ω 0 1} :=
    measurableSet_eq_fun (hAm.measurable_entry 1 1) (hAm.measurable_entry 0 1)
  by_cases hp1 : ℙ {ω | A ω 0 0 = A ω 1 0} = 1
  · by_cases hp2 : ℙ {ω | A ω 1 1 = A ω 0 1} = 1
    · exact Or.inl ⟨hp1, hp2⟩
    · refine Or.inr (Or.inl ⟨hp1, lt_of_le_of_ne prob_le_one hp2, ?_⟩)
      have hae1 : ∀ᵐ ω ∂ℙ, A ω 0 0 = A ω 1 0 := by
        rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm1]
        exact hp1
      by_contra hv1
      have h1v : 1 - vHat ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
      have hae2 : ∀ᵐ ω ∂ℙ, A ω 1 1 = A ω 0 1 := by
        filter_upwards [hae, hae1] with ω hω h0
        have heq := (strategyDiff_eq_zero_iff (A ω) vHat).mp hω
        rw [h0, sub_self, zero_mul] at heq
        have hsub : A ω 1 1 - A ω 0 1 = 0 :=
          (mul_eq_zero.mp heq.symm).resolve_right h1v
        exact sub_eq_zero.mp hsub
      have hp2' : ℙ {ω | A ω 1 1 = A ω 0 1} = 1 := by
        rw [← prob_compl_eq_zero_iff hm2, Set.compl_ofPred]
        exact ae_iff.mp hae2
      exact hp2 hp2'
  · by_cases hp2 : ℙ {ω | A ω 1 1 = A ω 0 1} = 1
    · refine Or.inr (Or.inr (Or.inl ⟨lt_of_le_of_ne prob_le_one hp1, hp2, ?_⟩))
      have hae2 : ∀ᵐ ω ∂ℙ, A ω 1 1 = A ω 0 1 := by
        rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm2]
        exact hp2
      by_contra hv0
      have hae1 : ∀ᵐ ω ∂ℙ, A ω 0 0 = A ω 1 0 := by
        filter_upwards [hae, hae2] with ω hω h0
        have heq := (strategyDiff_eq_zero_iff (A ω) vHat).mp hω
        rw [h0, sub_self, zero_mul] at heq
        have hsub : A ω 0 0 - A ω 1 0 = 0 := (mul_eq_zero.mp heq).resolve_right hv0
        exact sub_eq_zero.mp hsub
      have hp1' : ℙ {ω | A ω 0 0 = A ω 1 0} = 1 := by
        rw [← prob_compl_eq_zero_iff hm1, Set.compl_ofPred]
        exact ae_iff.mp hae1
      exact hp1 hp1'
    · refine Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne prob_le_one hp1,
        lt_of_le_of_ne prob_le_one hp2, ?_⟩))
      have hv0 : vHat ≠ 0 := by
        intro h0
        have hae2 : ∀ᵐ ω ∂ℙ, A ω 1 1 = A ω 0 1 := by
          filter_upwards [hae] with ω hω
          have heq := (strategyDiff_eq_zero_iff (A ω) vHat).mp hω
          rw [h0, mul_zero, sub_zero, mul_one] at heq
          exact sub_eq_zero.mp heq.symm
        have hp2' : ℙ {ω | A ω 1 1 = A ω 0 1} = 1 := by
          rw [← prob_compl_eq_zero_iff hm2, Set.compl_ofPred]
          exact ae_iff.mp hae2
        exact hp2 hp2'
      have hv1 : vHat ≠ 1 := by
        intro h1
        have hae1 : ∀ᵐ ω ∂ℙ, A ω 0 0 = A ω 1 0 := by
          filter_upwards [hae] with ω hω
          have heq := (strategyDiff_eq_zero_iff (A ω) vHat).mp hω
          rw [h1, mul_one, sub_self, mul_zero] at heq
          exact sub_eq_zero.mp heq
        have hp1' : ℙ {ω | A ω 0 0 = A ω 1 0} = 1 := by
          rw [← prob_compl_eq_zero_iff hm1, Set.compl_ofPred]
          exact ae_iff.mp hae1
        exact hp1 hp1'
      have hv_pos : 0 < vHat := lt_of_le_of_ne hvHat.mem_Icc.1 (Ne.symm hv0)
      have hv_lt1 : vHat < 1 := lt_of_le_of_ne hvHat.mem_Icc.2 hv1
      refine ⟨(1 - vHat) / vHat, by positivity, ?_, ?_⟩
      · field_simp
        ring
      · have hmr : MeasurableSet {ω | A ω 0 0 - A ω 1 0 =
            (1 - vHat) / vHat * (A ω 1 1 - A ω 0 1)} :=
          measurableSet_eq_fun ((hAm.measurable_entry 0 0).sub (hAm.measurable_entry 1 0))
            (((hAm.measurable_entry 1 1).sub (hAm.measurable_entry 0 1)).const_mul _)
        rw [← prob_compl_eq_zero_iff hmr, Set.compl_ofPred, ← ae_iff]
        filter_upwards [hae] with ω hω
        have heq := (strategyDiff_eq_zero_iff (A ω) vHat).mp hω
        field_simp
        linarith

/-- Uniqueness of the proportionality ratio $r > 0$ in Case 1(iv) when
$\mathbb{P}(a_{22} = a_{12}) < 1$. -/
theorem ratio_unique_of_ae_prop (hAm : MeasurablePayoff A)
    (hp2 : ℙ {ω | A ω 1 1 = A ω 0 1} < 1) {r₁ r₂ : ℝ}
    (hpr₁ : ℙ {ω | A ω 0 0 - A ω 1 0 = r₁ * (A ω 1 1 - A ω 0 1)} = 1)
    (hpr₂ : ℙ {ω | A ω 0 0 - A ω 1 0 = r₂ * (A ω 1 1 - A ω 0 1)} = 1) :
    r₁ = r₂ := by
  by_contra hne
  have hm1 : MeasurableSet {ω | A ω 0 0 - A ω 1 0 = r₁ * (A ω 1 1 - A ω 0 1)} :=
    measurableSet_eq_fun ((hAm.measurable_entry 0 0).sub (hAm.measurable_entry 1 0))
      (((hAm.measurable_entry 1 1).sub (hAm.measurable_entry 0 1)).const_mul r₁)
  have hm2 : MeasurableSet {ω | A ω 0 0 - A ω 1 0 = r₂ * (A ω 1 1 - A ω 0 1)} :=
    measurableSet_eq_fun ((hAm.measurable_entry 0 0).sub (hAm.measurable_entry 1 0))
      (((hAm.measurable_entry 1 1).sub (hAm.measurable_entry 0 1)).const_mul r₂)
  have hm_col : MeasurableSet {ω | A ω 1 1 = A ω 0 1} :=
    measurableSet_eq_fun (hAm.measurable_entry 1 1) (hAm.measurable_entry 0 1)
  have hae1 : ∀ᵐ ω ∂ℙ, A ω 0 0 - A ω 1 0 = r₁ * (A ω 1 1 - A ω 0 1) := by
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm1]; exact hpr₁
  have hae2 : ∀ᵐ ω ∂ℙ, A ω 0 0 - A ω 1 0 = r₂ * (A ω 1 1 - A ω 0 1) := by
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm2]; exact hpr₂
  have hae_col : ∀ᵐ ω ∂ℙ, A ω 1 1 = A ω 0 1 := by
    filter_upwards [hae1, hae2] with ω h1 h2
    rw [h1] at h2
    have hdiff : (r₁ - r₂) * (A ω 1 1 - A ω 0 1) = 0 := by
      have h0 := sub_eq_zero.mpr h2
      linarith [show (r₁ - r₂) * (A ω 1 1 - A ω 0 1) =
        r₁ * (A ω 1 1 - A ω 0 1) - r₂ * (A ω 1 1 - A ω 0 1) by ring]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
  have hp2' : ℙ {ω | A ω 1 1 = A ω 0 1} = 1 := by
    rw [← prob_compl_eq_zero_iff hm_col, Set.compl_ofPred]; exact ae_iff.mp hae_col
  exact absurd hp2' (ne_of_lt hp2)

/-- Case 1(i) converse (line 435): when $\mathbb{P}(a_{11} = a_{21}) = 1$ and
$\mathbb{P}(a_{22} = a_{12}) = 1$, every mixed strategy $v \in [0, 1]$ is a weak SNE. -/
theorem isWeakSNE_of_ae_col1_col2 (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    (hp1 : ℙ {ω | A ω 0 0 = A ω 1 0} = 1) (hp2 : ℙ {ω | A ω 1 1 = A ω 0 1} = 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    IsWeakSNE ℙ A v := by
  have hm1 : MeasurableSet {ω | A ω 0 0 = A ω 1 0} :=
    measurableSet_eq_fun (hAm.measurable_entry 0 0) (hAm.measurable_entry 1 0)
  have hm2 : MeasurableSet {ω | A ω 1 1 = A ω 0 1} :=
    measurableSet_eq_fun (hAm.measurable_entry 1 1) (hAm.measurable_entry 0 1)
  have hae1 : ∀ᵐ ω ∂ℙ, A ω 0 0 = A ω 1 0 := by
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm1]; exact hp1
  have hae2 : ∀ᵐ ω ∂ℙ, A ω 1 1 = A ω 0 1 := by
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm2]; exact hp2
  have hae_diff : ∀ᵐ ω ∂ℙ, strategyDiff (A ω) v = 0 := by
    filter_upwards [hae1, hae2] with ω h1 h2
    simp [strategyDiff_eq, h1, h2]
  exact (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hv).mpr
    ((prob_strategyDiff_eq_one_iff_ae ℙ hAm v).mpr hae_diff)

/-- Eq. (5) / Eq. (A8) linearity: the expected relative invasion payoff equals the difference of
expectations $\left\langle \frac{\hat{\mathbf{v}} \cdot \mathbf{A}\mathbf{u}}
{\hat{\mathbf{v}} \cdot \mathbf{A}\hat{\mathbf{v}}} \right\rangle -
\left\langle \frac{\mathbf{u} \cdot \mathbf{A}\mathbf{u}}
{\hat{\mathbf{v}} \cdot \mathbf{A}\hat{\mathbf{v}}} \right\rangle$. -/
theorem expected_invasion_ratio_eq_sub (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat u : ℝ}
    (hvHat : vHat ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, ((strategyPayoff (A ω) vHat u - strategyPayoff (A ω) u u) /
        strategyPayoff (A ω) vHat vHat) ∂ℙ =
      (∫ ω, (strategyPayoff (A ω) vHat u / strategyPayoff (A ω) vHat vHat) ∂ℙ) -
        ∫ ω, (strategyPayoff (A ω) u u / strategyPayoff (A ω) vHat vHat) ∂ℙ := by
  have hint1 : Integrable
      (fun ω ↦ strategyPayoff (A ω) vHat u / strategyPayoff (A ω) vHat vHat) ℙ := by
    refine Integrable.of_bound
      ((hAm.measurable_strategyPayoff vHat u).div
        (hAm.measurable_strategyPayoff vHat vHat)).aestronglyMeasurable
      (hi / lo) (ae_of_all _ fun ω ↦ ?_)
    have hpos := hAb.strategyPayoff_pos ω hvHat hvHat
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hAb.strategyPayoff_pos ω hvHat hu),
      abs_of_pos hpos]
    exact div_le_div₀ (le_of_lt (lt_of_lt_of_le hAb.lo_pos (hAb.lo_le_hi ω)))
      (hAb.strategyPayoff_le ω hvHat hu) hAb.lo_pos (hAb.strategyPayoff_ge ω hvHat hvHat)
  have hint2 : Integrable
      (fun ω ↦ strategyPayoff (A ω) u u / strategyPayoff (A ω) vHat vHat) ℙ := by
    refine Integrable.of_bound
      ((hAm.measurable_strategyPayoff u u).div
        (hAm.measurable_strategyPayoff vHat vHat)).aestronglyMeasurable
      (hi / lo) (ae_of_all _ fun ω ↦ ?_)
    have hpos := hAb.strategyPayoff_pos ω hvHat hvHat
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hAb.strategyPayoff_pos ω hu hu), abs_of_pos hpos]
    exact div_le_div₀ (le_of_lt (lt_of_lt_of_le hAb.lo_pos (hAb.lo_le_hi ω)))
      (hAb.strategyPayoff_le ω hu hu) hAb.lo_pos (hAb.strategyPayoff_ge ω hvHat hvHat)
  rw [← integral_sub hint1 hint2]
  congr 1
  ext ω
  ring

/-- Expected invasion ratio identity (Eq. A13): at a weak SNE $\hat{v}$,
$\left\langle \frac{(\hat{\mathbf{v}} - \mathbf{u}) \cdot \mathbf{A}\mathbf{u}}
{\hat{\mathbf{v}} \cdot \mathbf{A}\hat{\mathbf{v}}} \right\rangle = -(\hat{v} - u)^2 D$. -/
theorem expected_invasion_ratio_eq_neg_sq_mul_D (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat)
    (u : ℝ) :
    ∫ ω, ((strategyPayoff (A ω) vHat u - strategyPayoff (A ω) u u) /
      strategyPayoff (A ω) vHat vHat) ∂ℙ =
      -(vHat - u) ^ 2 * stabilityIndexD ℙ A := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  have hcongr1 : ∫ ω, ((strategyPayoff (A ω) vHat u - strategyPayoff (A ω) u u) /
      strategyPayoff (A ω) vHat vHat) ∂ℙ =
      ∫ ω, (-(vHat - u) ^ 2 * (contrastPayoff (A ω) / strategyPayoff (A ω) vHat vHat)) ∂ℙ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [invasion_diff_of_strategyDiff_eq_zero hω u]
    ring
  have hcongr2 : stabilityIndexD ℙ A =
      ∫ ω, (contrastPayoff (A ω) / strategyPayoff (A ω) vHat vHat) ∂ℙ := by
    rw [stabilityIndexD_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    exact contrast_sq_div_det_eq_of_strategyDiff_eq_zero hω
      (ne_of_gt (hAb.strategyPayoff_pos ω hvHat.mem_Icc hvHat.mem_Icc))
  rw [hcongr1, hcongr2, integral_const_mul]

/-- A weak SNE $\hat{v}$ is stochastically evolutionarily stable (SES) if and only if $D < 0$
(Eq. A8, A14). -/
theorem isSES_of_isWeakSNE_iff_D_neg (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    IsSES ℙ A vHat ↔ stabilityIndexD ℙ A < 0 := by
  have hq := (isWeakSNE_iff_expectedLogPayoff ℙ A vHat).mp hvHat
  rw [isSES_iff_expectedLogPayoff]
  constructor
  · rintro ⟨_, hses⟩
    have hex : ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, u₀ ≠ vHat := by
      by_cases hv0 : vHat = 0
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by linarith⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Ne.symm hv0⟩
    obtain ⟨u₀, hu₀, hne⟩ := hex
    rcases hses u₀ hu₀ hne with hlt | ⟨_, hpos⟩
    · linarith [hq.2 u₀ hu₀]
    · rw [expected_invasion_ratio_eq_neg_sq_mul_D ℙ hAm hAb hvHat u₀] at hpos
      have hsq : 0 < (vHat - u₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
      nlinarith
  · intro hD
    refine ⟨hvHat.mem_Icc, fun u hu hne ↦ Or.inr ⟨hq.2 u hu, ?_⟩⟩
    rw [expected_invasion_ratio_eq_neg_sq_mul_D ℙ hAm hAb hvHat u]
    have hsq : 0 < (vHat - u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
    nlinarith

/-- Pure strategy $\hat{v} = 1$ as unique weak SNE when
$\mathbb{P}(a_{11} = a_{21}) = 1$ (Eq. 9). -/
theorem isWeakSNE_one_of_ae_col1 (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hp1 : ℙ {ω | A ω 0 0 = A ω 1 0} = 1) :
    IsWeakSNE ℙ A 1 ∧
      stabilityIndexD ℙ A = ∫ ω, ((A ω 1 1 - A ω 0 1) / A ω 0 0) ∂ℙ := by
  have hm1 : MeasurableSet {ω | A ω 0 0 = A ω 1 0} :=
    measurableSet_eq_fun (hAm.measurable_entry 0 0) (hAm.measurable_entry 1 0)
  have hae1 : ∀ᵐ ω ∂ℙ, A ω 0 0 = A ω 1 0 := by
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm1]
    exact hp1
  have hae_diff : ∀ᵐ ω ∂ℙ, strategyDiff (A ω) 1 = 0 := by
    filter_upwards [hae1] with ω h0
    simp [strategyDiff_eq, h0]
  have hw : IsWeakSNE ℙ A 1 :=
    (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb ⟨zero_le_one, le_rfl⟩).mpr
      ((prob_strategyDiff_eq_one_iff_ae ℙ hAm 1).mpr hae_diff)
  refine ⟨hw, ?_⟩
  rw [stabilityIndexD_def]
  refine integral_congr_ae ?_
  filter_upwards [hae1, hae_diff] with ω h0 hd
  have h1 := contrast_sq_div_det_eq_of_strategyDiff_eq_zero hd
    (ne_of_gt (hAb.strategyPayoff_pos ω ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩))
  have hc : contrastPayoff (A ω) = A ω 1 1 - A ω 0 1 := by
    rw [contrastPayoff_def, h0]
    ring
  have hp : strategyPayoff (A ω) 1 1 = A ω 0 0 := by
    simp [strategyPayoff_eq]
  rw [h1, hc, hp]

/-- Pure strategy $\hat{v} = 0$ as unique weak SNE when
$\mathbb{P}(a_{22} = a_{12}) = 1$ (Eq. 10). -/
theorem isWeakSNE_zero_of_ae_col2 (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hp2 : ℙ {ω | A ω 1 1 = A ω 0 1} = 1) :
    IsWeakSNE ℙ A 0 ∧
      stabilityIndexD ℙ A = ∫ ω, ((A ω 0 0 - A ω 1 0) / A ω 1 1) ∂ℙ := by
  have hm2 : MeasurableSet {ω | A ω 1 1 = A ω 0 1} :=
    measurableSet_eq_fun (hAm.measurable_entry 1 1) (hAm.measurable_entry 0 1)
  have hae2 : ∀ᵐ ω ∂ℙ, A ω 1 1 = A ω 0 1 := by
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hm2]
    exact hp2
  have hae_diff : ∀ᵐ ω ∂ℙ, strategyDiff (A ω) 0 = 0 := by
    filter_upwards [hae2] with ω h0
    simp [strategyDiff_eq, h0]
  have hw : IsWeakSNE ℙ A 0 :=
    (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb ⟨le_rfl, zero_le_one⟩).mpr
      ((prob_strategyDiff_eq_one_iff_ae ℙ hAm 0).mpr hae_diff)
  refine ⟨hw, ?_⟩
  rw [stabilityIndexD_def]
  refine integral_congr_ae ?_
  filter_upwards [hae2, hae_diff] with ω h0 hd
  have h1 := contrast_sq_div_det_eq_of_strategyDiff_eq_zero hd
    (ne_of_gt (hAb.strategyPayoff_pos ω ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩))
  have hc : contrastPayoff (A ω) = A ω 0 0 - A ω 1 0 := by
    rw [contrastPayoff_def, h0]
    ring
  have hp : strategyPayoff (A ω) 0 0 = A ω 1 1 := by
    simp [strategyPayoff_eq]
  rw [h1, hc, hp]

/-- Interior weak SNE $\hat{v} = 1/(1 + r) \in (0, 1)$ when
$\mathbb{P}(a_{11} - a_{21} = r(a_{22} - a_{12})) = 1$ with $r > 0$, together with the exact
formula $D = (1 + r)^2 \langle (a_{22} - a_{12}) / (r a_{22} + a_{21}) \rangle$. -/
theorem isWeakSNE_ratio_of_ae_prop (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {r : ℝ} (hr : 0 < r)
    (hpr : ℙ {ω | A ω 0 0 - A ω 1 0 = r * (A ω 1 1 - A ω 0 1)} = 1) :
    IsWeakSNE ℙ A (1 / (1 + r)) ∧
      stabilityIndexD ℙ A =
        (1 + r) ^ 2 * ∫ ω, ((A ω 1 1 - A ω 0 1) / (r * A ω 1 1 + A ω 1 0)) ∂ℙ := by
  have hmr : MeasurableSet {ω | A ω 0 0 - A ω 1 0 = r * (A ω 1 1 - A ω 0 1)} :=
    measurableSet_eq_fun ((hAm.measurable_entry 0 0).sub (hAm.measurable_entry 1 0))
      (((hAm.measurable_entry 1 1).sub (hAm.measurable_entry 0 1)).const_mul r)
  have haer : ∀ᵐ ω ∂ℙ, A ω 0 0 - A ω 1 0 = r * (A ω 1 1 - A ω 0 1) := by
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hmr]
    exact hpr
  have hvmem : (1 / (1 + r)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one (by linarith)]
      linarith
  have hae_diff : ∀ᵐ ω ∂ℙ, strategyDiff (A ω) (1 / (1 + r)) = 0 := by
    filter_upwards [haer] with ω h0
    rw [strategyDiff_eq, h0]
    have h1r : 1 + r ≠ 0 := by linarith
    field_simp
    ring
  have hw : IsWeakSNE ℙ A (1 / (1 + r)) :=
    (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvmem).mpr
      ((prob_strategyDiff_eq_one_iff_ae ℙ hAm (1 / (1 + r))).mpr hae_diff)
  refine ⟨hw, ?_⟩
  have hcongr : stabilityIndexD ℙ A =
      ∫ ω, ((1 + r) ^ 2 * ((A ω 1 1 - A ω 0 1) / (r * A ω 1 1 + A ω 1 0))) ∂ℙ := by
    rw [stabilityIndexD_def]
    refine integral_congr_ae ?_
    filter_upwards [haer, hae_diff] with ω h0 hd
    have h1 := contrast_sq_div_det_eq_of_strategyDiff_eq_zero hd
      (ne_of_gt (hAb.strategyPayoff_pos ω hvmem hvmem))
    have hc : contrastPayoff (A ω) = (1 + r) * (A ω 1 1 - A ω 0 1) := by
      rw [contrastPayoff_def]
      linear_combination h0
    have hp : strategyPayoff (A ω) (1 / (1 + r)) (1 / (1 + r)) =
        (r * A ω 1 1 + A ω 1 0) / (1 + r) := by
      have hsub := strategyPayoff_sub_self (A ω) 0 (1 / (1 + r))
      have h00 : (0 - 1 / (1 + r)) * strategyDiff (A ω) (1 / (1 + r)) = 0 := by rw [hd, mul_zero]
      have h10 : strategyPayoff (A ω) 0 (1 / (1 + r)) =
          (r * A ω 1 1 + A ω 1 0) / (1 + r) := by
        simp only [strategyPayoff_pure_zero]
        have h1r : 1 + r ≠ 0 := by linarith
        field_simp
        ring
      linarith
    rw [h1, hc, hp]
    have h1r : 1 + r ≠ 0 := by linarith
    field_simp
  rw [hcongr, integral_const_mul]

/-- First-order $v$-derivative of $F(u, v) = \partial Q/\partial u$ at a weak SNE $\hat{v}$:
$\frac{\partial F(u, \hat{v})}{\partial v} = D$ for all $u \in [0, 1]$ (Eq. A20). -/
theorem dFdv_at_weakSNE (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {vHat u : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    dFdv ℙ A u vHat = stabilityIndexD ℙ A := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  rw [dFdv_def, stabilityIndexD_def]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hmul0 : (u - vHat) * strategyDiff (A ω) vHat = 0 := by rw [hω, mul_zero]
  have hpay_eq : strategyPayoff (A ω) u vHat = strategyPayoff (A ω) vHat vHat := by
    linarith [strategyPayoff_sub_self (A ω) u vHat, hmul0]
  have hpay_ne : strategyPayoff (A ω) vHat vHat ≠ 0 :=
    ne_of_gt (hAb.strategyPayoff_pos ω hvHat.mem_Icc hvHat.mem_Icc)
  have hdet := contrastPayoff_mul_self_eq_det_of_strategyDiff_eq_zero hω
  have hdiv := contrast_sq_div_det_eq_of_strategyDiff_eq_zero hω hpay_ne
  rw [hpay_eq, hdiv, ← hdet]
  field_simp

private lemma integrable_thirdOrderG_of_weakSNE (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    Integrable
      (fun ω ↦ (contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 0 0 - A ω 0 1)) ℙ := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  have hm : Measurable
      (fun ω ↦ (contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 0 0 - A ω 0 1)) :=
    ((hAm.measurable_contrastPayoff.pow_const 3).div
      (hAm.measurable_det.pow_const 2)).mul
        ((hAm.measurable_entry 0 0).sub (hAm.measurable_entry 0 1))
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * (hi - lo) ^ 2 / lo ^ 2) ?_
  filter_upwards [hae] with ω hω
  have hpay_pos := hAb.strategyPayoff_pos ω hvHat.mem_Icc hvHat.mem_Icc
  have hpay_ge := hAb.strategyPayoff_ge ω hvHat.mem_Icc hvHat.mem_Icc
  rw [contrast_cube_div_det_sq_eq_of_strategyDiff_eq_zero hω (ne_of_gt hpay_pos)]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hpay_pos)]
  have hc := hAb.abs_contrastPayoff_le ω
  have hr := hAb.abs_rowDiff_le ω (u := 1) ⟨zero_le_one, le_rfl⟩
  simp only [rowDiff_eq, one_mul, sub_self, zero_mul, add_zero] at hr
  have hlo : 0 < lo := hAb.lo_pos
  have hlohi := hAb.lo_le_hi ω
  have hnum : |contrastPayoff (A ω)| * |A ω 0 0 - A ω 0 1| ≤ 2 * (hi - lo) ^ 2 := by
    nlinarith [abs_nonneg (contrastPayoff (A ω)), abs_nonneg (A ω 0 0 - A ω 0 1)]
  have hden : lo ^ 2 ≤ (strategyPayoff (A ω) vHat vHat) ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlo) hden

private lemma integrable_thirdOrderH_of_weakSNE (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    Integrable
      (fun ω ↦ (contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 1 0 - A ω 1 1)) ℙ := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  have hm : Measurable
      (fun ω ↦ (contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 1 0 - A ω 1 1)) :=
    ((hAm.measurable_contrastPayoff.pow_const 3).div
      (hAm.measurable_det.pow_const 2)).mul
        ((hAm.measurable_entry 1 0).sub (hAm.measurable_entry 1 1))
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * (hi - lo) ^ 2 / lo ^ 2) ?_
  filter_upwards [hae] with ω hω
  have hpay_pos := hAb.strategyPayoff_pos ω hvHat.mem_Icc hvHat.mem_Icc
  have hpay_ge := hAb.strategyPayoff_ge ω hvHat.mem_Icc hvHat.mem_Icc
  rw [contrast_cube_div_det_sq_eq_of_strategyDiff_eq_zero hω (ne_of_gt hpay_pos)]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hpay_pos)]
  have hc := hAb.abs_contrastPayoff_le ω
  have hr := hAb.abs_rowDiff_le ω (u := 0) ⟨le_rfl, zero_le_one⟩
  simp only [rowDiff_eq, zero_mul, sub_zero, one_mul, zero_add] at hr
  have hlo : 0 < lo := hAb.lo_pos
  have hlohi := hAb.lo_le_hi ω
  have hnum : |contrastPayoff (A ω)| * |A ω 1 0 - A ω 1 1| ≤ 2 * (hi - lo) ^ 2 := by
    nlinarith [abs_nonneg (contrastPayoff (A ω)), abs_nonneg (A ω 1 0 - A ω 1 1)]
  have hden : lo ^ 2 ≤ (strategyPayoff (A ω) vHat vHat) ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlo) hden

/-- Second-order $v$-derivative of $F(u, v)$ at a weak SNE $\hat{v}$:
$\frac{\partial^2 F(u, \hat{v})}{\partial v^2} = -2 \big(u G + (1 - u) H\big)$ (Eq. A24). -/
theorem d2Fdv2_at_weakSNE (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (u : ℝ) :
    d2Fdv2 ℙ A u vHat = -2 * (u * thirdOrderIndexG ℙ A + (1 - u) * thirdOrderIndexH ℙ A) := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  have hG_int := integrable_thirdOrderG_of_weakSNE ℙ hAm hAb hvHat
  have hH_int := integrable_thirdOrderH_of_weakSNE ℙ hAm hAb hvHat
  have hcongr : ∫ ω, ((A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u vHat) ^ 3) ∂ℙ =
      ∫ ω, (u * ((contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 0 0 - A ω 0 1)) +
        (1 - u) * ((contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 1 0 - A ω 1 1))) ∂ℙ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hmul0 : (u - vHat) * strategyDiff (A ω) vHat = 0 := by rw [hω, mul_zero]
    have hpay_eq : strategyPayoff (A ω) u vHat = strategyPayoff (A ω) vHat vHat := by
      linarith [strategyPayoff_sub_self (A ω) u vHat, hmul0]
    have hpay_ne : strategyPayoff (A ω) vHat vHat ≠ 0 :=
      ne_of_gt (hAb.strategyPayoff_pos ω hvHat.mem_Icc hvHat.mem_Icc)
    have hdet := contrastPayoff_mul_self_eq_det_of_strategyDiff_eq_zero hω
    have hcube := contrast_cube_div_det_sq_eq_of_strategyDiff_eq_zero hω hpay_ne
    rw [hpay_eq, hcube, ← hdet, rowDiff_eq]
    by_cases hc : contrastPayoff (A ω) = 0
    · simp [hc]
    · field_simp
  rw [d2Fdv2_def, thirdOrderIndexG_def, thirdOrderIndexH_def, hcongr,
    integral_add (hG_int.const_mul u) (hH_int.const_mul (1 - u)),
    integral_const_mul, integral_const_mul]

/-- Positivity of $G - H = \left\langle \frac{(\mathbf{z} \cdot \mathbf{A}\mathbf{z})^4}
{(\det \mathbf{A})^2} \right\rangle > 0$ at a non-degenerate weak SNE (Eq. A23). -/
theorem thirdOrderIndexG_sub_H (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    thirdOrderIndexG ℙ A - thirdOrderIndexH ℙ A =
      ∫ ω, ((contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2) ∂ℙ ∧
      0 < thirdOrderIndexG ℙ A - thirdOrderIndexH ℙ A := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  have h4_int : Integrable (fun ω ↦ (contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2) ℙ := by
    have hm : Measurable (fun ω ↦ (contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2) :=
      (hAm.measurable_contrastPayoff.pow_const 4).div (hAm.measurable_det.pow_const 2)
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * (hi - lo)) ^ 2 / lo ^ 2) ?_
    filter_upwards [hae] with ω hω
    have hpay_pos := hAb.strategyPayoff_pos ω hvHat.mem_Icc hvHat.mem_Icc
    have hpay_ge := hAb.strategyPayoff_ge ω hvHat.mem_Icc hvHat.mem_Icc
    rw [contrast_pow_four_div_det_sq_eq_of_strategyDiff_eq_zero hω (ne_of_gt hpay_pos)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hpay_pos)]
    have hc := hAb.abs_contrastPayoff_le ω
    have hlo : 0 < lo := hAb.lo_pos
    have hlohi := hAb.lo_le_hi ω
    have hnum : |(contrastPayoff (A ω)) ^ 2| ≤ (2 * (hi - lo)) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (contrastPayoff (A ω))]
    have hden : lo ^ 2 ≤ (strategyPayoff (A ω) vHat vHat) ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlo) hden
  have hcongr : thirdOrderIndexG ℙ A - thirdOrderIndexH ℙ A =
      ∫ ω, ((contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2) ∂ℙ := by
    have hG_int := integrable_thirdOrderG_of_weakSNE ℙ hAm hAb hvHat
    have hH_int := integrable_thirdOrderH_of_weakSNE ℙ hAm hAb hvHat
    rw [thirdOrderIndexG_def, thirdOrderIndexH_def, ← integral_sub hG_int hH_int]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω _
    rw [contrastPayoff_def]
    ring
  refine ⟨hcongr, ?_⟩
  rw [hcongr]
  have hnonneg : 0 ≤ ∫ ω, ((contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2) ∂ℙ :=
    integral_nonneg fun ω ↦ by positivity
  refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
  intro hzero
  rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity) h4_int] at hzero
  have hae_deg : ∀ᵐ ω ∂ℙ, A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1 := by
    filter_upwards [hae, hzero] with ω hω h4
    change (contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2 = 0 at h4
    have hpay_ne := ne_of_gt (hAb.strategyPayoff_pos ω hvHat.mem_Icc hvHat.mem_Icc)
    rw [contrast_pow_four_div_det_sq_eq_of_strategyDiff_eq_zero hω hpay_ne, div_eq_zero_iff] at h4
    have hc : contrastPayoff (A ω) = 0 := by
      rcases h4 with hsq | hp2
      · exact sq_eq_zero_iff.mp hsq
      · exact absurd (sq_eq_zero_iff.mp hp2) hpay_ne
    have h11 : A ω 1 1 - A ω 0 1 = 0 := by
      rw [← contrastPayoff_mul_left_of_strategyDiff_eq_zero hω, hc, zero_mul]
    have h00 : A ω 0 0 - A ω 1 0 = 0 := by
      rw [← contrastPayoff_mul_right_of_strategyDiff_eq_zero hω, hc, zero_mul]
    exact ⟨sub_eq_zero.mp h00, sub_eq_zero.mp h11⟩
  have hmeas_deg : MeasurableSet {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} :=
    (measurableSet_eq_fun (hAm.measurable_entry 0 0) (hAm.measurable_entry 1 0)).inter
      (measurableSet_eq_fun (hAm.measurable_entry 1 1) (hAm.measurable_entry 0 1))
  have hp1 : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} = 1 := by
    rw [← prob_compl_eq_zero_iff hmeas_deg, Set.compl_ofPred]
    exact ae_iff.mp hae_deg
  exact absurd hp1 (ne_of_lt hnondeg)

/-- Identity $\hat{u} = \frac{H}{H - G}$ connecting Eq. (12) and the third-order indices $G, H$. -/
theorem criticalThresholdU_eq_H_div_H_sub_G (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    criticalThresholdU ℙ A =
      thirdOrderIndexH ℙ A / (thirdOrderIndexH ℙ A - thirdOrderIndexG ℙ A) := by
  have hGH := (thirdOrderIndexG_sub_H ℙ hAm hAb hnondeg hvHat).1
  have hnum : (∫ ω, ((contrastPayoff (A ω)) ^ 3 * (A ω 1 1 - A ω 1 0) / ((A ω).det) ^ 2) ∂ℙ) =
      -thirdOrderIndexH ℙ A := by
    rw [thirdOrderIndexH_def, ← integral_neg]
    congr 1
    ext ω
    ring
  rw [criticalThresholdU_def, hnum, ← hGH,
    show thirdOrderIndexG ℙ A - thirdOrderIndexH ℙ A =
      -(thirdOrderIndexH ℙ A - thirdOrderIndexG ℙ A) by ring,
    neg_div_neg_eq]

private lemma const_isUniformlyBoundedPos {M : PayoffMatrix2} (hM : ∀ i j, 0 < M i j) :
    IsUniformlyBoundedPos (fun (_ : Unit) ↦ M)
      (min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)))
      (max (max (M 0 0) (M 0 1)) (max (M 1 0) (M 1 1))) := by
  rw [isUniformlyBoundedPos_iff]
  refine ⟨lt_min (lt_min (hM 0 0) (hM 0 1)) (lt_min (hM 1 0) (hM 1 1)), fun _ i j ↦ ?_⟩
  have h00_l : min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) ≤ M 0 0 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h01_l : min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) ≤ M 0 1 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h10_l : min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) ≤ M 1 0 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h11_l : min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) ≤ M 1 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h00_u : M 0 0 ≤ max (max (M 0 0) (M 0 1)) (max (M 1 0) (M 1 1)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h01_u : M 0 1 ≤ max (max (M 0 0) (M 0 1)) (max (M 1 0) (M 1 1)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h10_u : M 1 0 ≤ max (max (M 0 0) (M 0 1)) (max (M 1 0) (M 1 1)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h11_u : M 1 1 ≤ max (max (M 0 0) (M 0 1)) (max (M 1 0) (M 1 1)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  fin_cases i <;> fin_cases j
  · exact ⟨h00_l, h00_u⟩
  · exact ⟨h01_l, h01_u⟩
  · exact ⟨h10_l, h10_u⟩
  · exact ⟨h11_l, h11_u⟩

/-- Deterministic specialization (Conclusion, line 356): for a constant positive payoff matrix
$\mathbf{M}$, $\hat{x} \in [0, 1]$ is a SNE if and only if it is a classical Nash equilibrium
($\mathbf{x} \cdot \mathbf{M}\hat{\mathbf{x}} \le \hat{\mathbf{x}} \cdot \mathbf{M}\hat{\mathbf{x}}$
for all $x \in [0, 1]$). -/
theorem isSNE_const_iff {M : PayoffMatrix2}
    (hM : ∀ i j, 0 < M i j) (xHat : ℝ) :
    IsSNE ℙ (fun _ ↦ M) xHat ↔
      xHat ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, strategyPayoff M x xHat ≤ strategyPayoff M xHat xHat := by
  have hbd := const_isUniformlyBoundedPos hM
  rw [isSNE_iff_expectedLogPayoff]
  refine and_congr_right fun hxHat ↦ forall₂_congr fun x hx ↦ ?_
  have hpos1 : 0 < strategyPayoff M x xHat := hbd.strategyPayoff_pos () hx hxHat
  have hpos2 : 0 < strategyPayoff M xHat xHat := hbd.strategyPayoff_pos () hxHat hxHat
  simp only [expectedLogPayoff_def, integral_const, probReal_univ, one_smul,
    Real.log_le_log_iff hpos1 hpos2]

/-- Deterministic specialization (Conclusion, line 356): for a constant positive payoff matrix
$\mathbf{M}$, $\hat{x} \in [0, 1]$ is a strong SNE iff it is a classical strict NE, and
consequently no completely mixed strategy $\hat{x} \in (0, 1)$ can be a strong SNE in a
deterministic game. -/
theorem isStrongSNE_const_iff {M : PayoffMatrix2}
    (hM : ∀ i j, 0 < M i j) (xHat : ℝ) :
    IsStrongSNE ℙ (fun _ ↦ M) xHat ↔
      xHat ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xHat →
          strategyPayoff M x xHat < strategyPayoff M xHat xHat := by
  have hbd := const_isUniformlyBoundedPos hM
  rw [isStrongSNE_iff_expectedLogPayoff]
  refine and_congr_right fun hxHat ↦ forall₃_congr fun x hx _ ↦ ?_
  have hpos1 : 0 < strategyPayoff M x xHat := hbd.strategyPayoff_pos () hx hxHat
  have hpos2 : 0 < strategyPayoff M xHat xHat := hbd.strategyPayoff_pos () hxHat hxHat
  simp only [expectedLogPayoff_def, integral_const, probReal_univ, one_smul,
    Real.log_lt_log_iff hpos1 hpos2]

/-- In a deterministic positive $2 \times 2$ game, no completely mixed strategy
$\hat{x} \in (0, 1)$ can be a strong SNE (contrasting with noise-induced completely mixed
strong SNE). -/
theorem not_isStrongSNE_const_of_mem_Ioo {M : PayoffMatrix2}
    (hM : ∀ i j, 0 < M i j) {xHat : ℝ} (hx : xHat ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsStrongSNE ℙ (fun _ ↦ M) xHat := by
  rw [isStrongSNE_const_iff ℙ hM]
  rintro ⟨_, hstrict⟩
  have h0 := hstrict 0 ⟨le_rfl, zero_le_one⟩ (ne_of_lt hx.1)
  have h1 := hstrict 1 ⟨zero_le_one, le_rfl⟩ (ne_of_gt hx.2)
  have hlin : xHat * strategyPayoff M 1 xHat + (1 - xHat) * strategyPayoff M 0 xHat =
      strategyPayoff M xHat xHat := by
    simp only [strategyPayoff_eq]
    ring
  have hx0 : 0 < xHat := hx.1
  have hx1 : 0 < 1 - xHat := sub_pos.mpr hx.2
  nlinarith

end WeakEquilibriumAnalysis

end Papers.arxiv_2310_16501

end
