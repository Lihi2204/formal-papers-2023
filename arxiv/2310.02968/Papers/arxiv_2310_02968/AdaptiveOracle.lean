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


public import Papers.arxiv_2310_02968.UpperBounds

/-!
# Adaptive Concentration Inequality and Oracle Threshold Bounds

Concentration inequality for weighted centered chi-squared sums (Lemma S.1) and oracle threshold
definitions and polynomial rate bounds for `oracleThreshF2`, `oracleThreshF1`, and `oracleThreshG`
from Sections S.12 and S.13 of `arXiv:2310.02968v1` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Concentration for weighted centered chi-squared sums (Lemma S.1) -/

/-- Sub-gamma upper tail inequality for $\sum_{i=1}^n \gamma_i (Z_i^2 - 1) \ge t$ with independent
standard normal random variables $Z_i \sim \mathcal{N}(0, 1)$ and a non-increasing positive weight
sequence $\gamma_1 \ge \cdots \ge \gamma_n > 0$. -/
theorem lemma_S1_concent {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P)
    {γ : Fin n → ℝ} (hγ_anti : Antitone γ) (hγ_pos : ∀ i : Fin n, 0 < γ i)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∑ i : Fin n, γ i * (Z i ω ^ 2 - 1) ≥ t} ≤
      Real.exp (-t ^ 2 / (4 * (∑ i : Fin n, γ i ^ 2 + t * γ ⟨0, hn⟩))) := by
  have hnorm_eq : ‖γ‖ = γ ⟨0, hn⟩ := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (hγ_pos ⟨0, hn⟩).le]
      intro i
      rw [Real.norm_of_nonneg (hγ_pos i).le]
      exact hγ_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
    · calc γ ⟨0, hn⟩ = ‖γ ⟨0, hn⟩‖ := (Real.norm_of_nonneg (hγ_pos ⟨0, hn⟩).le).symm
        _ ≤ ‖γ‖ := norm_le_pi_norm γ ⟨0, hn⟩
  have htail := hind.measureReal_sum_mul_gaussianReal_sq_sub_one_ge_le hZ
    (fun i ↦ (hγ_pos i).le) ht (hnorm_eq ▸ hγ_pos ⟨0, hn⟩)
  simpa only [hnorm_eq] using htail

/-- Strict-inequality variant of `lemma_S1_concent`. -/
theorem lemma_S1_concent_gt {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P)
    {γ : Fin n → ℝ} (hγ_anti : Antitone γ) (hγ_pos : ∀ i : Fin n, 0 < γ i)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∑ i : Fin n, γ i * (Z i ω ^ 2 - 1) > t} ≤
      Real.exp (-t ^ 2 / (4 * (∑ i : Fin n, γ i ^ 2 + t * γ ⟨0, hn⟩))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsub : {ω | ∑ i : Fin n, γ i * (Z i ω ^ 2 - 1) > t} ⊆
      {ω | ∑ i : Fin n, γ i * (Z i ω ^ 2 - 1) ≥ t} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hω ⊢
    exact le_of_lt hω
  exact (measureReal_mono hsub).trans (lemma_S1_concent hn hind hZ hγ_anti hγ_pos ht)

/-- Weighted centered chi-squared upper tail over a finite interval `Finset.Ico a b`. -/
theorem measureReal_sum_Ico_mul_gaussianReal_sq_sub_one_gt_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P) {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {a b : ℕ} (hab : a < b) {γ_max t : ℝ} (hγ_max : 0 < γ_max)
    (hγ_le : ∀ k ∈ Finset.Ico a b, γ k ≤ γ_max) (ht : 0 < t) :
    P.real {ω | ∑ k ∈ Finset.Ico a b, γ k * (Z k ω ^ 2 - 1) > t} ≤
      Real.exp (-t ^ 2 / (4 * (((b - a : ℕ) : ℝ) * γ_max ^ 2 + t * γ_max))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let L : ℕ := b - a
  let emb : Fin L → ℕ := fun i ↦ a + i.1
  have hemb_inj : Function.Injective emb := fun i j h ↦ Fin.ext (by dsimp [emb] at h; omega)
  let Z' : Fin L → Ω → ℝ := fun i ω ↦ Z (emb i) ω
  let γ' : Fin L → ℝ := fun i ↦ γ (emb i)
  have hZ'_ind : iIndepFun Z' P := hind.precomp hemb_inj
  have hZ'_law : ∀ i : Fin L, HasLaw (Z' i) (gaussianReal 0 1) P := fun i ↦ hZ (emb i)
  have hγ'_mem : ∀ i : Fin L, emb i ∈ Finset.Ico a b := fun i ↦ by
    rw [Finset.mem_Ico]
    have hi := i.2
    dsimp [emb, L] at hi ⊢
    omega
  have hnorm_le : ‖γ'‖ ≤ γ_max := by
    rw [pi_norm_le_iff_of_nonneg hγ_max.le]
    intro i
    rw [Real.norm_of_nonneg (hγ (emb i))]
    exact hγ_le (emb i) (hγ'_mem i)
  have hsum_eq : ∀ ω : Ω,
      (∑ k ∈ Finset.Ico a b, γ k * (Z k ω ^ 2 - 1)) =
        ∑ i : Fin L, γ' i * (Z' i ω ^ 2 - 1) := by
    intro ω
    rw [Finset.sum_Ico_eq_sum_range]
    dsimp only [γ', Z', emb, L]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ γ (a + k) * (Z (a + k) ω ^ 2 - 1)) (b - a)]
  by_cases hnorm_zero : ‖γ'‖ = 0
  · have hγ'_zero : ∀ i : Fin L, γ' i = 0 := fun i ↦ by
      have h1 : ‖γ' i‖ ≤ 0 := hnorm_zero ▸ norm_le_pi_norm γ' i
      exact norm_le_zero_iff.mp h1
    have hemp : {ω | ∑ k ∈ Finset.Ico a b, γ k * (Z k ω ^ 2 - 1) > t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hsum_eq ω, hγ'_zero, zero_mul, Finset.sum_const_zero,
        Set.mem_empty_iff_false, iff_false]
      linarith
    rw [hemp, measureReal_empty]
    exact Real.exp_nonneg _
  · have hnorm_pos : 0 < ‖γ'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm_zero)
    have htail := hZ'_ind.measureReal_sum_mul_gaussianReal_sq_sub_one_gt_le hZ'_law
      (fun i ↦ hγ (emb i)) ht hnorm_pos
    have hset_eq : {ω | ∑ k ∈ Finset.Ico a b, γ k * (Z k ω ^ 2 - 1) > t} =
        {ω | ∑ i : Fin L, γ' i * (Z' i ω ^ 2 - 1) > t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hsum_eq ω]
    rw [hset_eq]
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have hsum_sq : ∑ i : Fin L, γ' i ^ 2 ≤ (L : ℝ) * γ_max ^ 2 := by
      calc ∑ i : Fin L, γ' i ^ 2
          ≤ ∑ _i : Fin L, γ_max ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (hγ (emb i)) (hγ_le (emb i) (hγ'_mem i)) 2
        _ = (L : ℝ) * γ_max ^ 2 := by simp
    have hden1 : 0 < 4 * (∑ i : Fin L, γ' i ^ 2 + t * ‖γ'‖) := by positivity
    have hden2 : 4 * (∑ i : Fin L, γ' i ^ 2 + t * ‖γ'‖) ≤
        4 * ((L : ℝ) * γ_max ^ 2 + t * γ_max) := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm_le ht.le]
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) hden1 hden2

/-! ### 2. Oracle thresholds and rate bounds -/

section OracleThresholds

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Subject-specific tail bias-plus-deviation functional
$B_g'(k_2) = \sum_{k \ge k_2} (\langle \psi_k, g^* \rangle^2 + \tilde\lambda_k)$
from `(S.34)` in `proofs_v5.tex`. -/
def oracleBiasF (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (k₂ : ℕ) : ℝ :=
  ∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ))

/-- Definitional unfolding of `oracleBiasF`. -/
theorem oracleBiasF_def (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (k₂ : ℕ) :
    oracleBiasF M gStar k₂ =
      ∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ)) := by
  rfl

/-- Subject-specific double-thresholding variance functional
$V_g'(k_1, k_2) = \frac{k_1}{n} + \sum_{k=k_1}^{k_2-1} \left\{\tilde\lambda_k(1 + (m-1)^{-1})
+ (n(m-1))^{-1}\right\}$ for $m \ge 2$ subjects. -/
def oracleVarF (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (k₁ k₂ : ℕ) : ℝ :=
  (k₁ : ℝ) / (n : ℝ) +
    ∑ k ∈ Finset.Ico k₁ k₂,
      ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) + (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))

/-- Definitional unfolding of `oracleVarF`. -/
theorem oracleVarF_def (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (k₁ k₂ : ℕ) :
    oracleVarF M n k₁ k₂ =
      (k₁ : ℝ) / (n : ℝ) +
        ∑ k ∈ Finset.Ico k₁ k₂,
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)) := by
  rfl

private lemma summable_oracleBiasF_terms (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) :
    Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ)) := by
  have hg : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  exact hg.add M.summable_tlam

/-- Nonnegativity of `oracleBiasF`. -/
theorem oracleBiasF_nonneg (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (k₂ : ℕ) :
    0 ≤ oracleBiasF M gStar k₂ :=
  tsum_nonneg fun _ ↦ by positivity

/-- Antitonicity of `oracleBiasF` in the upper threshold `k₂`. -/
theorem oracleBiasF_antitone (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) :
    Antitone (oracleBiasF M gStar) := by
  intro k₁ k₂ hk
  have hs := summable_oracleBiasF_terms M gStar
  have h1 := hs.sum_add_tsum_nat_add k₁
  have h2 := hs.sum_add_tsum_nat_add k₂
  rw [← Finset.sum_range_add_sum_Ico _ hk] at h2
  have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico k₁ k₂, (⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [oracleBiasF_def, oracleBiasF_def]
  linarith

/-- Polynomial tail upper bound for `∑' j, M.tlam (j + k)`. -/
theorem tsum_tlam_drop_le (M : TwoLevelFreqSetup m Ω P) (k : ℕ) :
    (∑' j : ℕ, (M.tlam (j + k) : ℝ)) ≤
      (max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹)) * ((k + 1 : ℝ) ^ (-2 * M.αtilde)) := by
  have hαt := M.hαtilde
  have htlam_b := ((isPolyDecay_iff _ _ _ _).mp M.htlam).2.2
  have hsum_t : Summable (fun j : ℕ ↦ (M.tlam (j + k) : ℝ)) :=
    (summable_nat_add_iff k).mpr M.summable_tlam
  have hsum_r : Summable (fun j : ℕ ↦ ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde)))) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      (summable_nat_add_iff k).mpr
        (Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * M.αtilde))
  have hpt : ∀ j : ℕ,
      (M.tlam (j + k) : ℝ) ≤ max 1 M.d₂ * ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde))) := by
    intro j
    have h1 := (htlam_b (j + k)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 M.d₂) (by positivity))
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
      show -1 - 2 * M.αtilde = -(1 + 2 * M.αtilde) by ring] using h1
  have hrpow := Real.tsum_nat_add_rpow_neg_le (by linarith : 1 < 1 + 2 * M.αtilde) k
  rw [show (1 + 2 * M.αtilde - 1 : ℝ) = 2 * M.αtilde by ring,
    show (1 - (1 + 2 * M.αtilde) : ℝ) = -2 * M.αtilde by ring] at hrpow
  calc (∑' j : ℕ, (M.tlam (j + k) : ℝ))
      ≤ ∑' j : ℕ, max 1 M.d₂ * ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde))) :=
        hsum_t.tsum_le_tsum hpt (hsum_r.mul_left _)
    _ = max 1 M.d₂ * (∑' j : ℕ, ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde)))) := tsum_mul_left
    _ ≤ (max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹)) * ((k + 1 : ℝ) ^ (-2 * M.αtilde)) := by
        have hD : 0 ≤ max 1 M.d₂ := le_trans zero_le_one (le_max_left 1 M.d₂)
        nlinarith [mul_le_mul_of_nonneg_left hrpow hD]

private lemma le_tsum_tlam_drop (M : TwoLevelFreqSetup m Ω P) (k : ℕ) :
    (M.d₁ * (2 * M.αtilde)⁻¹) * ((k + 1 : ℝ) ^ (-2 * M.αtilde)) ≤
      ∑' j : ℕ, (M.tlam (j + k) : ℝ) := by
  have hαt := M.hαtilde
  have htlam_p := (isPolyDecay_iff _ _ _ _).mp M.htlam
  have hd₁ : 0 < M.d₁ := htlam_p.1
  have hsum_t : Summable (fun j : ℕ ↦ (M.tlam (j + k) : ℝ)) :=
    (summable_nat_add_iff k).mpr M.summable_tlam
  have hsum_r : Summable (fun j : ℕ ↦ ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde)))) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      (summable_nat_add_iff k).mpr
        (Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * M.αtilde))
  have hpt : ∀ j : ℕ,
      M.d₁ * ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde))) ≤ (M.tlam (j + k) : ℝ) := by
    intro j
    have h1 := (htlam_p.2.2 (j + k)).1
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
      show -1 - 2 * M.αtilde = -(1 + 2 * M.αtilde) by ring] using h1
  have hrpow := Real.le_tsum_nat_add_rpow_neg (by linarith : 1 < 1 + 2 * M.αtilde) k
  rw [show (1 + 2 * M.αtilde - 1 : ℝ) = 2 * M.αtilde by ring,
    show (1 - (1 + 2 * M.αtilde) : ℝ) = -2 * M.αtilde by ring] at hrpow
  calc (M.d₁ * (2 * M.αtilde)⁻¹) * ((k + 1 : ℝ) ^ (-2 * M.αtilde))
      = M.d₁ * ((2 * M.αtilde)⁻¹ * ((k + 1 : ℝ) ^ (-2 * M.αtilde))) := by ring
    _ ≤ M.d₁ * (∑' j : ℕ, ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde)))) :=
        mul_le_mul_of_nonneg_left hrpow hd₁.le
    _ = ∑' j : ℕ, M.d₁ * ((j + k + 1 : ℝ) ^ (-(1 + 2 * M.αtilde))) := tsum_mul_left.symm
    _ ≤ ∑' j : ℕ, (M.tlam (j + k) : ℝ) := (hsum_r.mul_left _).tsum_le_tsum hpt hsum_t

/-- Sobolev polynomial decay upper bound on `oracleBiasF`. -/
theorem oracleBiasF_le_of_mem_sobolev (M : TwoLevelFreqSetup m Ω P) {α R : ℝ}
    (hα : 0 < α) {gStar : L2Unit} (hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R) (k₂ : ℕ) :
    oracleBiasF M gStar k₂ ≤
      (R ^ 2 + max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹)) *
        ((k₂ + 1 : ℝ) ^ (-2 * min α M.αtilde)) := by
  have hαt := M.hαtilde
  have hs1 := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar k₂).1
  have hs2 : Summable (fun k : ℕ ↦ (M.tlam (k + k₂) : ℝ)) :=
    (summable_nat_add_iff k₂).mpr M.summable_tlam
  have hsob := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar k₂).2
  have htlam := tsum_tlam_drop_le M k₂
  have hk1 : (1 : ℝ) ≤ (k₂ + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k₂]
  have ha_le1 : -2 * α ≤ -2 * min α M.αtilde := by
    linarith [min_le_left α M.αtilde]
  have ha_le2 : -2 * M.αtilde ≤ -2 * min α M.αtilde := by
    linarith [min_le_right α M.αtilde]
  have hp1 : (k₂ + 1 : ℝ) ^ (-2 * α) ≤ (k₂ + 1 : ℝ) ^ (-2 * min α M.αtilde) :=
    Real.rpow_le_rpow_of_exponent_le hk1 ha_le1
  have hp2 : (k₂ + 1 : ℝ) ^ (-2 * M.αtilde) ≤ (k₂ + 1 : ℝ) ^ (-2 * min α M.αtilde) :=
    Real.rpow_le_rpow_of_exponent_le hk1 ha_le2
  rw [oracleBiasF_def, hs1.tsum_add hs2]
  have h1 : (∑' k : ℕ, ⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2) ≤
      R ^ 2 * ((k₂ + 1 : ℝ) ^ (-2 * min α M.αtilde)) := by
    calc (∑' k : ℕ, ⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2)
        ≤ ((k₂ + 1 : ℝ) ^ (-2 * α)) * R ^ 2 := hsob
      _ ≤ ((k₂ + 1 : ℝ) ^ (-2 * min α M.αtilde)) * R ^ 2 :=
          mul_le_mul_of_nonneg_right hp1 (sq_nonneg R)
      _ = R ^ 2 * ((k₂ + 1 : ℝ) ^ (-2 * min α M.αtilde)) := by ring
  have h2 : (∑' k : ℕ, (M.tlam (k + k₂) : ℝ)) ≤
      (max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹)) * ((k₂ + 1 : ℝ) ^ (-2 * min α M.αtilde)) :=
    htlam.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
  linarith

private lemma le_oracleBiasF (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (k₂ : ℕ) :
    (M.d₁ * (2 * M.αtilde)⁻¹) * ((k₂ + 1 : ℝ) ^ (-2 * M.αtilde)) ≤
      oracleBiasF M gStar k₂ := by
  have hg0 : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
      M.ψ.summable_inner_mul_inner gStar gStar
  have hg : Summable (fun k : ℕ ↦ ⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2) :=
    (summable_nat_add_iff k₂).mpr hg0
  have ht : Summable (fun k : ℕ ↦ (M.tlam (k + k₂) : ℝ)) :=
    (summable_nat_add_iff k₂).mpr M.summable_tlam
  rw [oracleBiasF_def, hg.tsum_add ht]
  exact (le_tsum_tlam_drop M k₂).trans
    (le_add_of_nonneg_left (tsum_nonneg fun _ ↦ sq_nonneg _))

private lemma exists_oracleThreshF2 (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) :
    ∃ k₂ : ℕ, 1 ≤ k₂ ∧ oracleBiasF M gStar k₂ ≤ (k₂ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
  have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (oracleBiasF M gStar 0 * ((n : ℝ) * (m : ℝ)))
  refine ⟨K + 1, by omega, ?_⟩
  have hmono : oracleBiasF M gStar (K + 1) ≤ oracleBiasF M gStar 0 :=
    oracleBiasF_antitone M gStar (Nat.zero_le _)
  have hK1 : oracleBiasF M gStar 0 ≤ ((K + 1 : ℕ) : ℝ) / ((n : ℝ) * (m : ℝ)) := by
    rw [le_div_iff₀ hnm_pos]
    push_cast
    linarith
  exact hmono.trans hK1

/-- Subject-specific upper oracle threshold
$k_2^* = \min \{k_2 \ge 1 : B_g'(k_2) \le k_2 / (nm)\}$ from `(S.34)` in `proofs_v5.tex`. -/
def oracleThreshF2 (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) : ℕ := by
  classical
  exact if h : 1 ≤ m ∧ 1 ≤ n then
    Nat.find (exists_oracleThreshF2 M h.1 h.2 gStar)
  else 0

/-- Minimality and defining inequality of `oracleThreshF2` when `1 ≤ m` and `1 ≤ n`. -/
theorem oracleThreshF2_spec (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) :
    1 ≤ oracleThreshF2 M n gStar ∧
    oracleBiasF M gStar (oracleThreshF2 M n gStar) ≤
      (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) ∧
    ∀ k₂ : ℕ, 1 ≤ k₂ → oracleBiasF M gStar k₂ ≤ (k₂ : ℝ) / ((n : ℝ) * (m : ℝ)) →
      oracleThreshF2 M n gStar ≤ k₂ := by
  classical
  have h : 1 ≤ m ∧ 1 ≤ n := ⟨hm, hn⟩
  have heq : oracleThreshF2 M n gStar = Nat.find (exists_oracleThreshF2 M hm hn gStar) := by
    simp [oracleThreshF2, h]
  rw [heq]
  obtain ⟨h1, h2⟩ := Nat.find_spec (exists_oracleThreshF2 M hm hn gStar)
  exact ⟨h1, h2, fun k₂ hk₁ hk₂ ↦ Nat.find_min' (exists_oracleThreshF2 M hm hn gStar) ⟨hk₁, hk₂⟩⟩

/-- Upper and lower polynomial bounds on `oracleThreshF2` over `M.ψ.sobolevEllipsoid α R`. -/
theorem oracleThreshF2_bounds {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (_hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) :
    ∃ C_lo > 0, ∃ C_hi > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        C_lo * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (oracleThreshF2 M n gStar : ℝ) ∧
        (oracleThreshF2 M n gStar : ℝ) ≤
          C_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde))) := by
  let a : ℝ := min α αtilde
  have ha : 0 < a := lt_min hα hαtilde
  let C_B : ℝ := max 1 (R ^ 2 + max 1 d₂ * (1 + (2 * αtilde)⁻¹))
  have hCB_ge1 : 1 ≤ C_B := le_max_left 1 _
  have hCB_pos : 0 < C_B := lt_of_lt_of_le zero_lt_one hCB_ge1
  let C_hi : ℝ := 2 * C_B ^ (1 / (1 + 2 * a))
  let C_lo : ℝ := (1 / 2 : ℝ) * (d₁ * (2 * αtilde)⁻¹) ^ (1 / (1 + 2 * αtilde))
  refine ⟨C_lo, by positivity, C_hi, by positivity,
    fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn gStar hgStar ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hn hm
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  obtain ⟨hk₂_ge1, hk₂_bias, hk₂_min⟩ := oracleThreshF2_spec M hm hn gStar
  refine ⟨?_, ?_⟩
  · have hlow := le_oracleBiasF M gStar (oracleThreshF2 M n gStar)
    rw [hαt, hd₁_eq] at hlow
    have hk₂_cast : (oracleThreshF2 M n gStar : ℝ) ≤ (oracleThreshF2 M n gStar : ℝ) + 1 := by
      linarith
    have hcomb : (d₁ * (2 * αtilde)⁻¹) * ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (-2 * αtilde)) ≤
        ((oracleThreshF2 M n gStar + 1 : ℝ)) / ((n * m : ℕ) : ℝ) := by
      calc (d₁ * (2 * αtilde)⁻¹) * ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (-2 * αtilde))
          ≤ oracleBiasF M gStar (oracleThreshF2 M n gStar) := hlow
        _ ≤ (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) := hk₂_bias
        _ ≤ ((oracleThreshF2 M n gStar + 1 : ℝ)) / ((n * m : ℕ) : ℝ) := by
            rw [hN_cast]
            exact div_le_div_of_nonneg_right hk₂_cast (by positivity)
    have hkp1_pos : (0 : ℝ) < (oracleThreshF2 M n gStar : ℝ) + 1 := by positivity
    have hmul : (d₁ * (2 * αtilde)⁻¹) * ((n * m : ℕ) : ℝ) ≤
        ((oracleThreshF2 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
      have h1 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hcomb hN_pos.le))
        (by positivity : 0 ≤ ((oracleThreshF2 M n gStar + 1 : ℝ)) ^ (2 * αtilde))
      have hcancel_N : ((n * m : ℕ) : ℝ) *
          (((oracleThreshF2 M n gStar + 1 : ℝ)) / ((n * m : ℕ) : ℝ)) =
          (oracleThreshF2 M n gStar : ℝ) + 1 := mul_div_cancel₀ _ hN_pos.ne'
      have hcancel_k : ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (-2 * αtilde)) *
          ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (2 * αtilde)) = 1 := by
        rw [← Real.rpow_add hkp1_pos, show -2 * αtilde + 2 * αtilde = (0 : ℝ) by ring,
          Real.rpow_zero]
      have hpow_rhs : ((oracleThreshF2 M n gStar + 1 : ℝ)) *
          ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (2 * αtilde)) =
          ((oracleThreshF2 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
        nth_rw 1 [← Real.rpow_one ((oracleThreshF2 M n gStar : ℝ) + 1)]
        rw [← Real.rpow_add hkp1_pos]
      calc (d₁ * (2 * αtilde)⁻¹) * ((n * m : ℕ) : ℝ)
          = ((n * m : ℕ) : ℝ) * (d₁ * (2 * αtilde)⁻¹) *
              (((oracleThreshF2 M n gStar + 1 : ℝ) ^ (-2 * αtilde)) *
                ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (2 * αtilde))) := by
              rw [hcancel_k]; ring
        _ = ((n * m : ℕ) : ℝ) *
              ((d₁ * (2 * αtilde)⁻¹) * ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (-2 * αtilde))) *
              ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (2 * αtilde)) := by ring
        _ ≤ ((n * m : ℕ) : ℝ) *
              (((oracleThreshF2 M n gStar + 1 : ℝ)) / ((n * m : ℕ) : ℝ)) *
              ((oracleThreshF2 M n gStar + 1 : ℝ) ^ (2 * αtilde)) := h1
        _ = ((oracleThreshF2 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
              rw [hcancel_N, hpow_rhs]
    have hrp := Real.rpow_le_rpow (by positivity) hmul (by positivity : 0 ≤ 1 / (1 + 2 * αtilde))
    have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
    have hrp_rhs :
        (((oracleThreshF2 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde)) ^ (1 / (1 + 2 * αtilde)) =
          (oracleThreshF2 M n gStar : ℝ) + 1 := by
      rw [← Real.rpow_mul hkp1_pos.le, mul_one_div_cancel h12at, Real.rpow_one]
    have hrp_lhs : ((d₁ * (2 * αtilde)⁻¹) * ((n * m : ℕ) : ℝ)) ^ (1 / (1 + 2 * αtilde)) =
        (d₁ * (2 * αtilde)⁻¹) ^ (1 / (1 + 2 * αtilde)) *
          ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
      Real.mul_rpow (by positivity) hN_pos.le
    rw [hrp_rhs, hrp_lhs] at hrp
    have hk₂_one : (1 : ℝ) ≤ (oracleThreshF2 M n gStar : ℝ) := Nat.one_le_cast.mpr hk₂_ge1
    dsimp only [C_lo]
    linarith
  · let X : ℝ := C_B ^ (1 / (1 + 2 * a)) * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * a))
    have hX_ge1 : 1 ≤ X :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hCB_ge1 (by positivity))
        (Real.one_le_rpow hN1 (by positivity))
    let K₀ : ℕ := Nat.ceil X
    have hK₀_ge1 : 1 ≤ K₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hX_le_K₀ : X ≤ (K₀ : ℝ) := Nat.le_ceil X
    have hK₀_le : (K₀ : ℝ) ≤ C_hi * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde)) := by
      have hlt : (K₀ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      change (K₀ : ℝ) ≤ C_hi * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * a))
      dsimp only [C_hi, X] at hlt ⊢
      linarith
    have hbias_K₀ : oracleBiasF M gStar K₀ ≤ (K₀ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
      have hb := oracleBiasF_le_of_mem_sobolev M hα hgStar K₀
      rw [hαt, hd₂_eq] at hb
      have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
      have hk_le_kp1 : (K₀ : ℝ) ≤ (K₀ : ℝ) + 1 := by linarith
      have hrp_le : ((K₀ + 1 : ℝ) ^ (-2 * a)) ≤ (K₀ : ℝ) ^ (-2 * a) :=
        Real.rpow_le_rpow_of_nonpos hK₀_pos hk_le_kp1 (by linarith)
      have h12a : 1 + 2 * a ≠ 0 := by linarith
      have hX_eq : C_B * X ^ (-2 * a) = X / ((n * m : ℕ) : ℝ) := by
        dsimp only [X]
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hCB_pos.le, ← Real.rpow_mul hN_pos.le]
        have hCB_pow : C_B * C_B ^ (1 / (1 + 2 * a) * (-2 * a)) = C_B ^ (1 / (1 + 2 * a)) := by
          nth_rw 1 [← Real.rpow_one C_B]
          rw [← Real.rpow_add hCB_pos]
          congr 1
          field_simp [h12a]
          ring
        have hN_pow : ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * a) * (-2 * a)) =
            ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * a)) / ((n * m : ℕ) : ℝ) := by
          rw [div_eq_mul_inv _ ((n * m : ℕ) : ℝ), ← Real.rpow_neg_one ((n * m : ℕ) : ℝ),
            ← Real.rpow_add hN_pos]
          congr 1
          field_simp [h12a]
          ring
        calc C_B * (C_B ^ (1 / (1 + 2 * a) * (-2 * a)) *
              ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * a) * (-2 * a)))
            = (C_B * C_B ^ (1 / (1 + 2 * a) * (-2 * a))) *
                ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * a) * (-2 * a)) := by ring
          _ = (C_B ^ (1 / (1 + 2 * a)) * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * a))) /
                ((n * m : ℕ) : ℝ) := by rw [hCB_pow, hN_pow]; ring
      calc oracleBiasF M gStar K₀
          ≤ (R ^ 2 + max 1 d₂ * (1 + (2 * αtilde)⁻¹)) * ((K₀ + 1 : ℝ) ^ (-2 * a)) := hb
        _ ≤ C_B * ((K₀ : ℝ) ^ (-2 * a)) :=
            mul_le_mul (le_max_right 1 _) hrp_le (by positivity) hCB_pos.le
        _ ≤ C_B * (X ^ (-2 * a)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith) hX_le_K₀ (by linarith)) hCB_pos.le
        _ = X / ((n * m : ℕ) : ℝ) := hX_eq
        _ ≤ (K₀ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
            rw [hN_cast]
            exact div_le_div_of_nonneg_right hX_le_K₀ (by positivity)
    exact (Nat.cast_le.mpr (hk₂_min K₀ hK₀_ge1 hbias_K₀)).trans hK₀_le

private lemma exists_oracleThreshF1 (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ oracleThreshF2 M n gStar ∧
      oracleBiasF M gStar (oracleThreshF2 M n gStar) +
        oracleVarF M n k₁ (oracleThreshF2 M n gStar) ≤ 2 * (k₁ : ℝ) / (n : ℝ) := by
  obtain ⟨hk₂_ge1, hk₂_bias, _⟩ := oracleThreshF2_spec M (by omega) hn gStar
  refine ⟨oracleThreshF2 M n gStar, hk₂_ge1, le_rfl, ?_⟩
  rw [oracleVarF_def, Finset.Ico_self, Finset.sum_empty, add_zero]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h1 : (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) ≤
      (oracleThreshF2 M n gStar : ℝ) / (n : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
    calc (oracleThreshF2 M n gStar : ℝ) * ((n : ℝ)⁻¹ * (m : ℝ)⁻¹)
        = ((oracleThreshF2 M n gStar : ℝ) * (n : ℝ)⁻¹) * (m : ℝ)⁻¹ := by ring
      _ ≤ ((oracleThreshF2 M n gStar : ℝ) * (n : ℝ)⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (oracleThreshF2 M n gStar : ℝ) * (n : ℝ)⁻¹ := mul_one _
  rw [mul_div_assoc]
  linarith

/-- Subject-specific lower oracle threshold
$k_1^* = \min \{k_1 \le k_2^* : B_g'(k_2^*) + V_g'(k_1, k_2^*) \le 2 k_1 / n\}$
from `(S.34)` in `proofs_v5.tex`. -/
def oracleThreshF1 (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) : ℕ := by
  classical
  exact if h : 2 ≤ m ∧ 1 ≤ n then
    Nat.find (exists_oracleThreshF1 M h.1 h.2 gStar)
  else 0

/-- Minimality and defining inequality of `oracleThreshF1` when `2 ≤ m` and `1 ≤ n`. -/
theorem oracleThreshF1_spec (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) :
    1 ≤ oracleThreshF1 M n gStar ∧
    oracleThreshF1 M n gStar ≤ oracleThreshF2 M n gStar ∧
    oracleBiasF M gStar (oracleThreshF2 M n gStar) +
      oracleVarF M n (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar) ≤
      2 * (oracleThreshF1 M n gStar : ℝ) / (n : ℝ) ∧
    ∀ k₁ : ℕ, 1 ≤ k₁ → k₁ ≤ oracleThreshF2 M n gStar →
      oracleBiasF M gStar (oracleThreshF2 M n gStar) +
        oracleVarF M n k₁ (oracleThreshF2 M n gStar) ≤ 2 * (k₁ : ℝ) / (n : ℝ) →
      oracleThreshF1 M n gStar ≤ k₁ := by
  classical
  have h : 2 ≤ m ∧ 1 ≤ n := ⟨hm, hn⟩
  have heq : oracleThreshF1 M n gStar = Nat.find (exists_oracleThreshF1 M hm hn gStar) := by
    simp [oracleThreshF1, h]
  rw [heq]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec (exists_oracleThreshF1 M hm hn gStar)
  exact ⟨h1, h2, h3, fun k₁ hk₁ hk₁₂ hprop ↦
    Nat.find_min' (exists_oracleThreshF1 M hm hn gStar) ⟨hk₁, hk₁₂, hprop⟩⟩

/-- Tail eigenvalue sum bound above `oracleThreshF1`. -/
theorem oracleThreshF1_tail_tlam_le (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (gStar : L2Unit) :
    (∑' k : ℕ, (M.tlam (k + oracleThreshF1 M n gStar) : ℝ)) ≤
      (oracleThreshF1 M n gStar : ℝ) / (n : ℝ) := by
  obtain ⟨_, hk₁₂, hrisk, _⟩ := oracleThreshF1_spec M hm hn gStar
  have hs_t := M.summable_tlam
  have hsplit := hs_t.sum_add_tsum_nat_add (oracleThreshF2 M n gStar)
  rw [← Finset.sum_range_add_sum_Ico _ hk₁₂, ← hs_t.sum_add_tsum_nat_add (oracleThreshF1 M n gStar)]
    at hsplit
  have htail_eq : (∑' k : ℕ, (M.tlam (k + oracleThreshF1 M n gStar) : ℝ)) =
      (∑ k ∈ Finset.Ico (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar), (M.tlam k : ℝ)) +
        ∑' k : ℕ, (M.tlam (k + oracleThreshF2 M n gStar) : ℝ) := by
    linarith
  have hIco_le : (∑ k ∈ Finset.Ico (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar),
      (M.tlam k : ℝ)) ≤
      oracleVarF M n (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar) -
        (oracleThreshF1 M n gStar : ℝ) / (n : ℝ) := by
    rw [oracleVarF_def]
    have hsum_le : (∑ k ∈ Finset.Ico (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar),
        (M.tlam k : ℝ)) ≤
        ∑ k ∈ Finset.Ico (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar),
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : (M.tlam k : ℝ) ≤ (M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) :=
        le_mul_of_one_le_right (M.tlam k).coe_nonneg
          (by linarith [show (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ)⁻¹ by positivity])
      linarith [show (0 : ℝ) ≤ (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) by positivity]
    linarith
  have hdrop_le : (∑' k : ℕ, (M.tlam (k + oracleThreshF2 M n gStar) : ℝ)) ≤
      oracleBiasF M gStar (oracleThreshF2 M n gStar) := by
    have hg0 : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
      simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
        M.ψ.summable_inner_mul_inner gStar gStar
    have hg : Summable (fun k : ℕ ↦ ⟪M.ψ (k + oracleThreshF2 M n gStar), gStar⟫_ℝ ^ 2) :=
      (summable_nat_add_iff (oracleThreshF2 M n gStar)).mpr hg0
    have ht : Summable (fun k : ℕ ↦ (M.tlam (k + oracleThreshF2 M n gStar) : ℝ)) :=
      (summable_nat_add_iff _).mpr M.summable_tlam
    rw [oracleBiasF_def, hg.tsum_add ht]
    exact le_add_of_nonneg_left (tsum_nonneg fun _ ↦ sq_nonneg _)
  rw [mul_div_assoc] at hrisk
  linarith

private lemma sum_Ico_le_tsum_nat_add {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∑ k ∈ Finset.Ico k₁ k₂, f k) ≤ ∑' k : ℕ, f (k + k₁) := by
  have h1 : (∑ k ∈ Finset.range k₂, f k) ≤ ∑' k : ℕ, f k :=
    hf.sum_le_tsum (Finset.range k₂) (fun k _ ↦ hf0 k)
  rw [← Finset.sum_range_add_sum_Ico f hk, ← hf.sum_add_tsum_nat_add k₁] at h1
  linarith

private lemma oracleThreshF1_lower_bound {αtilde d₁ : ℝ} (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁)
    {n : ℕ} (M : TwoLevelFreqSetup m Ω P)
    (hαt : M.αtilde = αtilde) (hd₁_eq : M.d₁ = d₁) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) :
    ((1 / 2 : ℝ) * (d₁ * (2 * αtilde)⁻¹) ^ (1 / (1 + 2 * αtilde))) *
        ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤
      (oracleThreshF1 M n gStar : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hk₁_ge1, _, _, _⟩ := oracleThreshF1_spec M hm hn gStar
  have hlow := (le_tsum_tlam_drop M (oracleThreshF1 M n gStar)).trans
    (oracleThreshF1_tail_tlam_le M hm hn gStar)
  rw [hαt, hd₁_eq] at hlow
  have hcomb : (d₁ * (2 * αtilde)⁻¹) * ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (-2 * αtilde)) ≤
      ((oracleThreshF1 M n gStar + 1 : ℝ)) / (n : ℝ) :=
    hlow.trans (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
  have hkp1_pos : (0 : ℝ) < (oracleThreshF1 M n gStar : ℝ) + 1 := by positivity
  have hmul : (d₁ * (2 * αtilde)⁻¹) * (n : ℝ) ≤
      ((oracleThreshF1 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hn_pos.le)
      (by positivity : 0 ≤ ((oracleThreshF1 M n gStar + 1 : ℝ)) ^ (2 * αtilde))
    have hcancel_n : (n : ℝ) * (((oracleThreshF1 M n gStar + 1 : ℝ)) / (n : ℝ)) =
        (oracleThreshF1 M n gStar : ℝ) + 1 := mul_div_cancel₀ _ hn_pos.ne'
    have hcancel_k : ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (-2 * αtilde)) *
        ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (2 * αtilde)) = 1 := by
      rw [← Real.rpow_add hkp1_pos, show -2 * αtilde + 2 * αtilde = (0 : ℝ) by ring, Real.rpow_zero]
    have hpow_rhs : ((oracleThreshF1 M n gStar + 1 : ℝ)) *
        ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (2 * αtilde)) =
        ((oracleThreshF1 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
      nth_rw 1 [← Real.rpow_one ((oracleThreshF1 M n gStar : ℝ) + 1)]
      rw [← Real.rpow_add hkp1_pos]
    calc (d₁ * (2 * αtilde)⁻¹) * (n : ℝ)
        = (n : ℝ) * (d₁ * (2 * αtilde)⁻¹) *
            (((oracleThreshF1 M n gStar + 1 : ℝ) ^ (-2 * αtilde)) *
              ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (2 * αtilde))) := by
            rw [hcancel_k]; ring
      _ = (n : ℝ) * ((d₁ * (2 * αtilde)⁻¹) *
            ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (-2 * αtilde))) *
            ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (2 * αtilde)) := by ring
      _ ≤ (n : ℝ) * (((oracleThreshF1 M n gStar + 1 : ℝ)) / (n : ℝ)) *
            ((oracleThreshF1 M n gStar + 1 : ℝ) ^ (2 * αtilde)) := h1
      _ = ((oracleThreshF1 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
            rw [hcancel_n, hpow_rhs]
  have hrp := Real.rpow_le_rpow (by positivity) hmul (by positivity : 0 ≤ 1 / (1 + 2 * αtilde))
  have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
  have hrp_rhs :
      (((oracleThreshF1 M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde)) ^ (1 / (1 + 2 * αtilde)) =
        (oracleThreshF1 M n gStar : ℝ) + 1 := by
    rw [← Real.rpow_mul hkp1_pos.le, mul_one_div_cancel h12at, Real.rpow_one]
  have hrp_lhs : ((d₁ * (2 * αtilde)⁻¹) * (n : ℝ)) ^ (1 / (1 + 2 * αtilde)) =
      (d₁ * (2 * αtilde)⁻¹) ^ (1 / (1 + 2 * αtilde)) * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
    Real.mul_rpow (by positivity) hn_pos.le
  rw [hrp_rhs, hrp_lhs] at hrp
  have hk₁_one : (1 : ℝ) ≤ (oracleThreshF1 M n gStar : ℝ) := Nat.one_le_cast.mpr hk₁_ge1
  linarith

private lemma oracleThreshF2_div_rate_le {α αtilde C₂_hi : ℝ} (hα : 0 < α) (hαtilde : 0 < αtilde)
    (hC₂_hi : 0 < C₂_hi) {n : ℕ}
    (M : TwoLevelFreqSetup m Ω P) (hm : 1 ≤ m) (hn : 1 ≤ n) (gStar : L2Unit)
    (hk₂_up : (oracleThreshF2 M n gStar : ℝ) ≤
      C₂_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde)))) :
    (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) ≤
      C₂_hi * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by
  have hm0 : 0 < m := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  have ha_pos : 0 < min α αtilde := lt_min hα hαtilde
  have h12a : 1 + 2 * min α αtilde ≠ 0 := by linarith
  have hdiv_eq : ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde)) / ((n : ℝ) * (m : ℝ)) =
      ((n * m : ℕ) : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) := by
    rw [← hN_cast, div_eq_mul_inv _ ((n * m : ℕ) : ℝ),
      ← Real.rpow_neg_one ((n * m : ℕ) : ℝ), ← Real.rpow_add hN_pos]
    congr 1
    field_simp [h12a]
    ring
  have hrate_le : ((n * m : ℕ) : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) ≤
      (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
    rcases le_total α αtilde with hle | hge
    · have hmin : min α αtilde = α := min_eq_left hle
      rw [hmin]
      exact le_add_of_nonneg_left (by positivity)
    · have hmin : min α αtilde = αtilde := min_eq_right hge
      rw [hmin]
      have hn_le_N : (n : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hm0
      have hp : ((n * m : ℕ) : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
          (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
        Real.rpow_le_rpow_of_nonpos hn_pos hn_le_N
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      exact hp.trans (le_add_of_nonneg_right (by positivity))
  calc (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ))
      ≤ (C₂_hi * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde))) / ((n : ℝ) * (m : ℝ)) :=
        div_le_div_of_nonneg_right hk₂_up (by positivity)
    _ = C₂_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde)) / ((n : ℝ) * (m : ℝ))) := by ring
    _ = C₂_hi * ((n * m : ℕ) : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) := by
        rw [hdiv_eq]
    _ ≤ C₂_hi * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
          (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) :=
        mul_le_mul_of_nonneg_left hrate_le hC₂_hi.le

private lemma oracleThreshF1_upper_bound {α αtilde d₂ C₂_hi : ℝ} (hα : 0 < α)
    (hαtilde : 0 < αtilde) (hC₂_hi : 0 < C₂_hi) {n : ℕ}
    (M : TwoLevelFreqSetup m Ω P) (hαt : M.αtilde = αtilde) (hd₂_eq : M.d₂ = d₂)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (gStar : L2Unit)
    (hk₂_up : (oracleThreshF2 M n gStar : ℝ) ≤
      C₂_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde)))) :
    (oracleThreshF1 M n gStar : ℝ) ≤
      (2 * max (max 1 ((4 * max 1 d₂ * (1 + (2 * αtilde)⁻¹)) ^ (1 / (2 * αtilde))))
          (8 * C₂_hi)) *
        ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) +
          (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by
  let C_t : ℝ := 4 * max 1 d₂ * (1 + (2 * αtilde)⁻¹)
  let C_a : ℝ := max 1 (C_t ^ (1 / (2 * αtilde)))
  let C_b : ℝ := 8 * C₂_hi
  let C_hi : ℝ := 2 * max C_a C_b
  change (oracleThreshF1 M n gStar : ℝ) ≤
    C_hi * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) +
      (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  obtain ⟨_, hk₁_le_k₂, _, hk₁_min⟩ := oracleThreshF1_spec M hm hn gStar
  obtain ⟨_, hk₂_bias, _⟩ := oracleThreshF2_spec M (by omega) hn gStar
  have hk₂_div_rate := oracleThreshF2_div_rate_le hα hαtilde hC₂_hi M (by omega) hn gStar hk₂_up
  let R_sum : ℝ := (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
    (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))
  let X_target : ℝ := max (C_a * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) (C_b * ((n : ℝ) * R_sum))
  have hX_ge1 : 1 ≤ X_target := by
    have h1 : 1 ≤ C_a * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (Real.one_le_rpow hn1 (by positivity))
    exact h1.trans (le_max_left _ _)
  let K_cand : ℕ := Nat.ceil X_target
  have hK_ge1 : 1 ≤ K_cand := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hK_le_bound : (K_cand : ℝ) ≤
      C_hi * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) +
        (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by
    have hlt : (K_cand : ℝ) < X_target + 1 := Nat.ceil_lt_add_one (by linarith)
    have hnR_eq : (n : ℝ) * R_sum =
        (n : ℝ) ^ (1 / (1 + 2 * αtilde)) +
          (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
      dsimp only [R_sum]
      have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
      have hn_eq : (n : ℝ) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) =
          (n : ℝ) ^ (1 / (1 + 2 * αtilde)) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1
        field_simp [h12at]
        ring
      rw [mul_add, hn_eq]
    have hX_le : X_target ≤ max C_a C_b * ((n : ℝ) * R_sum) := by
      refine max_le ?_ ?_
      · have hle : (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ (n : ℝ) * R_sum := by
          rw [hnR_eq]
          exact le_add_of_nonneg_right (by positivity)
        exact mul_le_mul (le_max_left C_a C_b) hle (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_max_right C_a C_b) (by positivity)
    have hnR_ge1 : 1 ≤ (n : ℝ) * R_sum := by
      rw [hnR_eq]
      exact (Real.one_le_rpow hn1 (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have hmax_ge1 : 1 ≤ max C_a C_b := (le_max_left 1 _).trans (le_max_left C_a C_b)
    have h1_le : (1 : ℝ) ≤ max C_a C_b * ((n : ℝ) * R_sum) := by
      simpa only [one_mul] using mul_le_mul hmax_ge1 hnR_ge1 zero_le_one (by positivity)
    dsimp only [C_hi]
    rw [← hnR_eq]
    linarith
  rcases le_or_gt (oracleThreshF2 M n gStar) K_cand with hk₂_le | hK_lt
  · exact (Nat.cast_le.mpr (hk₁_le_k₂.trans hk₂_le)).trans hK_le_bound
  · have hK_prop : oracleBiasF M gStar (oracleThreshF2 M n gStar) +
        oracleVarF M n K_cand (oracleThreshF2 M n gStar) ≤ 2 * (K_cand : ℝ) / (n : ℝ) := by
      have hX_le_K : X_target ≤ (K_cand : ℝ) := Nat.le_ceil X_target
      have hCa_le : C_a * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ (K_cand : ℝ) :=
        (le_max_left _ _).trans hX_le_K
      have hCb_le : C_b * ((n : ℝ) * R_sum) ≤ (K_cand : ℝ) :=
        (le_max_right _ _).trans hX_le_K
      have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        have : 1 ≤ m - 1 := by omega
        exact_mod_cast this
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith
      have hcoeff_le2 : 1 + ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
        linarith [inv_le_one_of_one_le₀ hm1_ge1]
      have hinv_le : ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * ((n : ℝ) * (m : ℝ))⁻¹ := by
        have hm1_inv : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ := by
          have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          rw [show 2 * (m : ℝ)⁻¹ = 2 / (m : ℝ) by ring, inv_eq_one_div,
            div_le_div_iff₀ hm1_pos hm_pos]
          linarith
        calc ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹
            = (n : ℝ)⁻¹ * ((m - 1 : ℕ) : ℝ)⁻¹ := mul_inv _ _
          _ ≤ (n : ℝ)⁻¹ * (2 * (m : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hm1_inv (by positivity)
          _ = 2 * ((n : ℝ) * (m : ℝ))⁻¹ := by rw [mul_inv]; ring
      have hIco_le : (∑ k ∈ Finset.Ico K_cand (oracleThreshF2 M n gStar),
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) ≤
          2 * (∑' k : ℕ, (M.tlam (k + K_cand) : ℝ)) +
            2 * (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul]
        have h1 : (∑ k ∈ Finset.Ico K_cand (oracleThreshF2 M n gStar), (M.tlam k : ℝ)) *
            (1 + ((m - 1 : ℕ) : ℝ)⁻¹) ≤
            2 * (∑' k : ℕ, (M.tlam (k + K_cand) : ℝ)) := by
          have hsum_ico := sum_Ico_le_tsum_nat_add M.summable_tlam
            (fun k ↦ (M.tlam k).coe_nonneg) hK_lt.le
          calc (∑ k ∈ Finset.Ico K_cand (oracleThreshF2 M n gStar), (M.tlam k : ℝ)) *
                (1 + ((m - 1 : ℕ) : ℝ)⁻¹)
              ≤ (∑' k : ℕ, (M.tlam (k + K_cand) : ℝ)) * 2 :=
                mul_le_mul hsum_ico hcoeff_le2 (by positivity)
                  (tsum_nonneg fun _ ↦ (M.tlam _).coe_nonneg)
            _ = 2 * (∑' k : ℕ, (M.tlam (k + K_cand) : ℝ)) := by ring
        have h2 : ((oracleThreshF2 M n gStar - K_cand : ℕ) : ℝ) *
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) ≤
            2 * (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) := by
          have hsub : ((oracleThreshF2 M n gStar - K_cand : ℕ) : ℝ) ≤
              (oracleThreshF2 M n gStar : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          calc ((oracleThreshF2 M n gStar - K_cand : ℕ) : ℝ) *
                (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
              ≤ (oracleThreshF2 M n gStar : ℝ) * (2 * ((n : ℝ) * (m : ℝ))⁻¹) :=
                mul_le_mul hsub hinv_le (by positivity) (Nat.cast_nonneg _)
            _ = 2 * (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) := by
                rw [div_eq_mul_inv]; ring
        linarith
      have htlam_K : 2 * (∑' k : ℕ, (M.tlam (k + K_cand) : ℝ)) ≤
          (1 / 2 : ℝ) * ((K_cand : ℝ) / (n : ℝ)) := by
        have hd := tsum_tlam_drop_le M K_cand
        rw [hαt, hd₂_eq] at hd
        have hK_pos : (0 : ℝ) < (K_cand : ℝ) := by positivity
        have hrp1 : ((K_cand + 1 : ℝ) ^ (-2 * αtilde)) ≤ (K_cand : ℝ) ^ (-2 * αtilde) :=
          Real.rpow_le_rpow_of_nonpos hK_pos (by linarith) (by linarith)
        have hrp2 : (K_cand : ℝ) ^ (-2 * αtilde) ≤
            (C_a * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) ^ (-2 * αtilde) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hCa_le (by linarith)
        have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
        have hCa_pos : 0 < C_a := by positivity
        have hCa_pow : C_a ^ (-2 * αtilde) ≤ C_t⁻¹ := by
          rw [show (-2 * αtilde : ℝ) = -(2 * αtilde) by ring, Real.rpow_neg hCa_pos.le]
          refine inv_anti₀ (by positivity) ?_
          calc C_t = (C_t ^ (1 / (2 * αtilde))) ^ (2 * αtilde) := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith),
                  Real.rpow_one]
            _ ≤ C_a ^ (2 * αtilde) :=
                Real.rpow_le_rpow (by positivity) (le_max_right 1 _) (by linarith)
        have hpow_n : ((C_a * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) ^ (-2 * αtilde)) ≤
            C_t⁻¹ * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) / (n : ℝ)) := by
          rw [Real.mul_rpow hCa_pos.le (by positivity),
            ← Real.rpow_mul hn_pos.le, div_eq_mul_inv _ (n : ℝ), ← Real.rpow_neg_one (n : ℝ),
            ← Real.rpow_add hn_pos]
          have hexp : 1 / (1 + 2 * αtilde) * (-2 * αtilde) = 1 / (1 + 2 * αtilde) + -1 := by
            field_simp [h12at]; ring
          rw [hexp]
          exact mul_le_mul_of_nonneg_right hCa_pow (by positivity)
        have hn_le_K : (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ (K_cand : ℝ) := by
          calc (n : ℝ) ^ (1 / (1 + 2 * αtilde))
              = 1 * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) := (one_mul _).symm
            _ ≤ C_a * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
                mul_le_mul_of_nonneg_right (le_max_left 1 _) (by positivity)
            _ ≤ (K_cand : ℝ) := hCa_le
        calc 2 * (∑' k : ℕ, (M.tlam (k + K_cand) : ℝ))
            ≤ 2 * ((max 1 d₂ * (1 + (2 * αtilde)⁻¹)) * ((K_cand + 1 : ℝ) ^ (-2 * αtilde))) :=
              mul_le_mul_of_nonneg_left hd (by norm_num)
          _ = (1 / 2 : ℝ) * C_t * ((K_cand + 1 : ℝ) ^ (-2 * αtilde)) := by
              dsimp only [C_t]; ring
          _ ≤ (1 / 2 : ℝ) * C_t *
                (C_t⁻¹ * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (hrp1.trans (hrp2.trans hpow_n)) (by positivity)
          _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) / (n : ℝ)) := by
              have hCt_ne : C_t ≠ 0 := by positivity
              field_simp [hCt_ne]
          _ ≤ (1 / 2 : ℝ) * ((K_cand : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn_le_K hn_pos.le)
                (by norm_num)
      have hbias_term : oracleBiasF M gStar (oracleThreshF2 M n gStar) +
          2 * (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) ≤
          (1 / 2 : ℝ) * ((K_cand : ℝ) / (n : ℝ)) := by
        have h3 : oracleBiasF M gStar (oracleThreshF2 M n gStar) +
            2 * (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) ≤
            3 * ((oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ))) := by
          rw [mul_div_assoc (2 : ℝ) (oracleThreshF2 M n gStar : ℝ)]
          linarith
        calc oracleBiasF M gStar (oracleThreshF2 M n gStar) +
              2 * (oracleThreshF2 M n gStar : ℝ) / ((n : ℝ) * (m : ℝ))
            ≤ 3 * (C₂_hi * R_sum) := h3.trans (mul_le_mul_of_nonneg_left hk₂_div_rate (by norm_num))
          _ ≤ (1 / 2 : ℝ) * ((C_b * ((n : ℝ) * R_sum)) / (n : ℝ)) := by
              have hcancel : (n : ℝ) * R_sum / (n : ℝ) = R_sum := mul_div_cancel_left₀ _ hn_pos.ne'
              rw [show C_b * ((n : ℝ) * R_sum) / (n : ℝ) =
                C_b * ((n : ℝ) * R_sum / (n : ℝ)) by ring,
                hcancel]
              dsimp only [C_b]
              nlinarith [show 0 ≤ R_sum by positivity]
          _ ≤ (1 / 2 : ℝ) * ((K_cand : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCb_le hn_pos.le)
                (by norm_num)
      rw [oracleVarF_def, mul_div_assoc (2 : ℝ)]
      linarith
    exact (Nat.cast_le.mpr (hk₁_min K_cand hK_ge1 hK_lt.le hK_prop)).trans hK_le_bound

/-- Lower bound, upper bound, and oracle risk bound for `oracleThreshF1` over
`M.ψ.sobolevEllipsoid α R`. -/
theorem oracleThreshF1_bounds {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) :
    ∃ C_lo > 0, ∃ C_hi > 0, ∃ C_risk > 0,
      ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P),
        M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
        ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
          C_lo * ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (oracleThreshF1 M n gStar : ℝ) ∧
          (oracleThreshF1 M n gStar : ℝ) ≤
            C_hi * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) +
              (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) ∧
          oracleBiasF M gStar (oracleThreshF2 M n gStar) +
            oracleVarF M n (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar) ≤
            C_risk * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
              (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by
  obtain ⟨_, _, C₂_hi, hC₂_hi, hk₂_bnds⟩ := oracleThreshF2_bounds hα hR hαtilde hd₁
  let C_lo : ℝ := (1 / 2 : ℝ) * (d₁ * (2 * αtilde)⁻¹) ^ (1 / (1 + 2 * αtilde))
  let C_t : ℝ := 4 * max 1 d₂ * (1 + (2 * αtilde)⁻¹)
  let C_a : ℝ := max 1 (C_t ^ (1 / (2 * αtilde)))
  let C_b : ℝ := 8 * C₂_hi
  let C_hi : ℝ := 2 * max C_a C_b
  let C_risk : ℝ := 2 * C_hi
  refine ⟨C_lo, by positivity, C_hi, by positivity, C_risk, by positivity,
    fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn gStar hgStar ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨_, _, hk₁_risk, _⟩ := oracleThreshF1_spec M hm hn gStar
  have hk₂_up := (hk₂_bnds M hαt hd₁_eq hd₂_eq (by omega) hn gStar hgStar).2
  have hlo : C_lo * ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (oracleThreshF1 M n gStar : ℝ) :=
    oracleThreshF1_lower_bound hαtilde hd₁ M hαt hd₁_eq hm hn gStar
  have hup : (oracleThreshF1 M n gStar : ℝ) ≤
      C_hi * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) +
        (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) :=
    oracleThreshF1_upper_bound hα hαtilde hC₂_hi M hαt hd₂_eq hm hn gStar hk₂_up
  have hrisk : oracleBiasF M gStar (oracleThreshF2 M n gStar) +
      oracleVarF M n (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar) ≤
      C_risk * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by
    have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
    have hdiv_up : (oracleThreshF1 M n gStar : ℝ) / (n : ℝ) ≤
        C_hi * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
          (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by
      have hn_div : (n : ℝ) ^ (1 / (1 + 2 * αtilde)) / (n : ℝ) =
          (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
        rw [div_eq_mul_inv _ (n : ℝ), ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
        congr 1
        field_simp [h12at]
        ring
      have hn_cancel : (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) / (n : ℝ) =
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := mul_div_cancel_left₀ _ hn_pos.ne'
      calc (oracleThreshF1 M n gStar : ℝ) / (n : ℝ)
          ≤ (C_hi * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) +
              (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))))) / (n : ℝ) :=
            div_le_div_of_nonneg_right hup hn_pos.le
        _ = C_hi * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) / (n : ℝ) +
              (n : ℝ) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) / (n : ℝ)) := by ring
        _ = C_hi * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
              (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by rw [hn_div, hn_cancel]
    calc oracleBiasF M gStar (oracleThreshF2 M n gStar) +
          oracleVarF M n (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar)
        ≤ 2 * ((oracleThreshF1 M n gStar : ℝ) / (n : ℝ)) := by
          rw [← mul_div_assoc]; exact hk₁_risk
      _ ≤ 2 * (C_hi * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))))) :=
          mul_le_mul_of_nonneg_left hdiv_up (by norm_num)
      _ = C_risk * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) := by dsimp only [C_risk]; ring
  exact ⟨hlo, hup, hrisk⟩

/-- Population Sobolev-tail bias functional
$B_g(K) = \sum_{k \ge K} \langle \psi_k, g^* \rangle^2$. -/
def oracleBiasG (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (K : ℕ) : ℝ :=
  ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2

/-- Definitional unfolding of `oracleBiasG`. -/
theorem oracleBiasG_def (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (K : ℕ) :
    oracleBiasG M gStar K = ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 := by
  rfl

/-- Nonnegativity of `oracleBiasG`. -/
theorem oracleBiasG_nonneg (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (K : ℕ) :
    0 ≤ oracleBiasG M gStar K :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- Antitonicity of `oracleBiasG` in the threshold `K`. -/
theorem oracleBiasG_antitone (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) :
    Antitone (oracleBiasG M gStar) := by
  intro K₁ K₂ hK
  have hg : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  have h1 := hg.sum_add_tsum_nat_add K₁
  have h2 := hg.sum_add_tsum_nat_add K₂
  rw [← Finset.sum_range_add_sum_Ico _ hK] at h2
  have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico K₁ K₂, ⟪M.ψ k, gStar⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [oracleBiasG_def, oracleBiasG_def]
  linarith

private lemma exists_oracleThreshG (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) :
    ∃ K : ℕ, 1 ≤ K ∧
      oracleBiasG M gStar K ≤ (K : ℝ) / ((n : ℝ) * (m : ℝ)) ∧
      (∑' k : ℕ, (M.tlam (k + K) : ℝ)) ≤ (K : ℝ) / (n : ℝ) := by
  have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let B₀ : ℝ := max (oracleBiasG M gStar 0 * ((n : ℝ) * (m : ℝ)))
    ((∑' k : ℕ, (M.tlam k : ℝ)) * (n : ℝ))
  obtain ⟨K, hK⟩ := exists_nat_gt B₀
  refine ⟨K + 1, by omega, ?_, ?_⟩
  · have hmono : oracleBiasG M gStar (K + 1) ≤ oracleBiasG M gStar 0 :=
      oracleBiasG_antitone M gStar (Nat.zero_le _)
    have hK1 : oracleBiasG M gStar 0 ≤ ((K + 1 : ℕ) : ℝ) / ((n : ℝ) * (m : ℝ)) := by
      rw [le_div_iff₀ hnm_pos]
      have hB : oracleBiasG M gStar 0 * ((n : ℝ) * (m : ℝ)) ≤ B₀ := le_max_left _ _
      push_cast
      linarith
    exact hmono.trans hK1
  · have hmono : (∑' k : ℕ, (M.tlam (k + (K + 1)) : ℝ)) ≤ ∑' k : ℕ, (M.tlam k : ℝ) := by
      have hs := M.summable_tlam
      have h1 := hs.sum_add_tsum_nat_add (K + 1)
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range (K + 1), (M.tlam j : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ (M.tlam _).coe_nonneg
      linarith
    have hK1 : (∑' k : ℕ, (M.tlam k : ℝ)) ≤ ((K + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hB : (∑' k : ℕ, (M.tlam k : ℝ)) * (n : ℝ) ≤ B₀ := le_max_right _ _
      push_cast
      linarith
    exact hmono.trans hK1

/-- Population oracle threshold
$K^* = \min \{K \ge 1 : B_g(K) \le K / (nm) \text{ and } \sum_{k \ge K} \tilde\lambda_k \le K / n\}$
for adaptive population estimation. -/
def oracleThreshG (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) : ℕ := by
  classical
  exact if h : 1 ≤ m ∧ 1 ≤ n then
    Nat.find (exists_oracleThreshG M h.1 h.2 gStar)
  else 0

/-- Defining properties and rate bounds of `oracleThreshG` over `M.ψ.sobolevEllipsoid α R`. -/
theorem oracleThreshG_spec {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (_hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) :
    ∃ C_lo > 0, ∃ C_hi > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        1 ≤ oracleThreshG M n gStar ∧
        oracleBiasG M gStar (oracleThreshG M n gStar) ≤
          (oracleThreshG M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)) ∧
        (∑' k : ℕ, (M.tlam (k + oracleThreshG M n gStar) : ℝ)) ≤
          (oracleThreshG M n gStar : ℝ) / (n : ℝ) ∧
        C_lo * ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (oracleThreshG M n gStar : ℝ) ∧
        (oracleThreshG M n gStar : ℝ) ≤
          C_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) +
            (n : ℝ) ^ (1 / (1 + 2 * αtilde))) := by
  classical
  let C_R : ℝ := max 1 (R ^ 2)
  have hCR_ge1 : 1 ≤ C_R := le_max_left 1 _
  have hCR_pos : 0 < C_R := lt_of_lt_of_le zero_lt_one hCR_ge1
  let C_T : ℝ := max 1 (max 1 d₂ * (1 + (2 * αtilde)⁻¹))
  have hCT_ge1 : 1 ≤ C_T := le_max_left 1 _
  have hCT_pos : 0 < C_T := lt_of_lt_of_le zero_lt_one hCT_ge1
  let C_lo : ℝ := (1 / 2 : ℝ) * (d₁ * (2 * αtilde)⁻¹) ^ (1 / (1 + 2 * αtilde))
  let C_hi : ℝ := 2 * max (C_R ^ (1 / (1 + 2 * α))) (C_T ^ (1 / (1 + 2 * αtilde)))
  refine ⟨C_lo, by positivity, C_hi, by positivity,
    fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn gStar hgStar ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hn hm
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hcond : 1 ≤ m ∧ 1 ≤ n := ⟨hm, hn⟩
  have heq : oracleThreshG M n gStar = Nat.find (exists_oracleThreshG M hm hn gStar) := by
    simp [oracleThreshG, hcond]
  obtain ⟨hge1, hbias, htlam_tail⟩ := Nat.find_spec (exists_oracleThreshG M hm hn gStar)
  have hmin : ∀ K : ℕ, 1 ≤ K →
      oracleBiasG M gStar K ≤ (K : ℝ) / ((n : ℝ) * (m : ℝ)) →
      (∑' k : ℕ, (M.tlam (k + K) : ℝ)) ≤ (K : ℝ) / (n : ℝ) →
      oracleThreshG M n gStar ≤ K := by
    intro K h1 h2 h3
    rw [heq]
    exact Nat.find_min' (exists_oracleThreshG M hm hn gStar) ⟨h1, h2, h3⟩
  rw [← heq] at hge1 hbias htlam_tail
  have hlo : C_lo * ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (oracleThreshG M n gStar : ℝ) := by
    have hlow := (le_tsum_tlam_drop M (oracleThreshG M n gStar)).trans htlam_tail
    rw [hαt, hd₁_eq] at hlow
    have hcomb : (d₁ * (2 * αtilde)⁻¹) * ((oracleThreshG M n gStar + 1 : ℝ) ^ (-2 * αtilde)) ≤
        ((oracleThreshG M n gStar + 1 : ℝ)) / (n : ℝ) :=
      hlow.trans (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    have hkp1_pos : (0 : ℝ) < (oracleThreshG M n gStar : ℝ) + 1 := by positivity
    have hmul : (d₁ * (2 * αtilde)⁻¹) * (n : ℝ) ≤
        ((oracleThreshG M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hn_pos.le)
        (by positivity : 0 ≤ ((oracleThreshG M n gStar + 1 : ℝ)) ^ (2 * αtilde))
      have hcancel_n : (n : ℝ) * (((oracleThreshG M n gStar + 1 : ℝ)) / (n : ℝ)) =
          (oracleThreshG M n gStar : ℝ) + 1 := mul_div_cancel₀ _ hn_pos.ne'
      have hcancel_k : ((oracleThreshG M n gStar + 1 : ℝ) ^ (-2 * αtilde)) *
          ((oracleThreshG M n gStar + 1 : ℝ) ^ (2 * αtilde)) = 1 := by
        rw [← Real.rpow_add hkp1_pos, show -2 * αtilde + 2 * αtilde =
          (0 : ℝ) by ring, Real.rpow_zero]
      have hpow_rhs : ((oracleThreshG M n gStar + 1 : ℝ)) *
          ((oracleThreshG M n gStar + 1 : ℝ) ^ (2 * αtilde)) =
          ((oracleThreshG M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
        nth_rw 1 [← Real.rpow_one ((oracleThreshG M n gStar : ℝ) + 1)]
        rw [← Real.rpow_add hkp1_pos]
      calc (d₁ * (2 * αtilde)⁻¹) * (n : ℝ)
          = (n : ℝ) * (d₁ * (2 * αtilde)⁻¹) *
              (((oracleThreshG M n gStar + 1 : ℝ) ^ (-2 * αtilde)) *
                ((oracleThreshG M n gStar + 1 : ℝ) ^ (2 * αtilde))) := by
              rw [hcancel_k]; ring
        _ = (n : ℝ) * ((d₁ * (2 * αtilde)⁻¹) *
              ((oracleThreshG M n gStar + 1 : ℝ) ^ (-2 * αtilde))) *
              ((oracleThreshG M n gStar + 1 : ℝ) ^ (2 * αtilde)) := by ring
        _ ≤ (n : ℝ) * (((oracleThreshG M n gStar + 1 : ℝ)) / (n : ℝ)) *
              ((oracleThreshG M n gStar + 1 : ℝ) ^ (2 * αtilde)) := h1
        _ = ((oracleThreshG M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde) := by
              rw [hcancel_n, hpow_rhs]
    have hrp := Real.rpow_le_rpow (by positivity) hmul (by positivity : 0 ≤ 1 / (1 + 2 * αtilde))
    have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
    have hrp_rhs : (((oracleThreshG M n gStar + 1 : ℝ)) ^ (1 + 2 * αtilde)) ^ (1 / (1 +
      2 * αtilde)) =
        (oracleThreshG M n gStar : ℝ) + 1 := by
      rw [← Real.rpow_mul hkp1_pos.le, mul_one_div_cancel h12at, Real.rpow_one]
    have hrp_lhs : ((d₁ * (2 * αtilde)⁻¹) * (n : ℝ)) ^ (1 / (1 + 2 * αtilde)) =
        (d₁ * (2 * αtilde)⁻¹) ^ (1 / (1 + 2 * αtilde)) * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
      Real.mul_rpow (by positivity) hn_pos.le
    rw [hrp_rhs, hrp_lhs] at hrp
    have hK_one : (1 : ℝ) ≤ (oracleThreshG M n gStar : ℝ) := Nat.one_le_cast.mpr hge1
    dsimp only [C_lo]
    linarith
  let X₁ : ℝ := C_R ^ (1 / (1 + 2 * α)) * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))
  let X₂ : ℝ := C_T ^ (1 / (1 + 2 * αtilde)) * (n : ℝ) ^ (1 / (1 + 2 * αtilde))
  let X : ℝ := max X₁ X₂
  have hX₁_ge1 : 1 ≤ X₁ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hCR_ge1 (by positivity))
      (Real.one_le_rpow hN1 (by positivity))
  have hX_ge1 : 1 ≤ X := hX₁_ge1.trans (le_max_left _ _)
  let K₀ : ℕ := Nat.ceil X
  have hK₀_ge1 : 1 ≤ K₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hX_le_K₀ : X ≤ (K₀ : ℝ) := Nat.le_ceil X
  have hbias_K₀ : oracleBiasG M gStar K₀ ≤ (K₀ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
    have hsob := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar K₀).2
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
    have hrp_le : ((K₀ + 1 : ℝ) ^ (-2 * α)) ≤ (K₀ : ℝ) ^ (-2 * α) :=
      Real.rpow_le_rpow_of_nonpos hK₀_pos (by linarith) (by linarith)
    have h12a : 1 + 2 * α ≠ 0 := by linarith
    have hX₁_le : X₁ ≤ (K₀ : ℝ) := (le_max_left _ _).trans hX_le_K₀
    have hX₁_eq : C_R * X₁ ^ (-2 * α) = X₁ / ((n * m : ℕ) : ℝ) := by
      dsimp only [X₁]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hCR_pos.le, ← Real.rpow_mul hN_pos.le]
      have hCR_pow : C_R * C_R ^ (1 / (1 + 2 * α) * (-2 * α)) = C_R ^ (1 / (1 + 2 * α)) := by
        nth_rw 1 [← Real.rpow_one C_R]
        rw [← Real.rpow_add hCR_pos]
        congr 1
        field_simp [h12a]
        ring
      have hN_pow : ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α) * (-2 * α)) =
          ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) / ((n * m : ℕ) : ℝ) := by
        rw [div_eq_mul_inv _ ((n * m : ℕ) : ℝ), ← Real.rpow_neg_one ((n * m : ℕ) : ℝ),
          ← Real.rpow_add hN_pos]
        congr 1
        field_simp [h12a]
        ring
      calc C_R * (C_R ^ (1 / (1 + 2 * α) * (-2 * α)) *
            ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α) * (-2 * α)))
          = (C_R * C_R ^ (1 / (1 + 2 * α) * (-2 * α))) *
              ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α) * (-2 * α)) := by ring
        _ = (C_R ^ (1 / (1 + 2 * α)) * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) /
              ((n * m : ℕ) : ℝ) := by rw [hCR_pow, hN_pow]; ring
    rw [oracleBiasG_def]
    calc (∑' k : ℕ, ⟪M.ψ (k + K₀), gStar⟫_ℝ ^ 2)
        ≤ ((K₀ + 1 : ℝ) ^ (-2 * α)) * R ^ 2 := hsob
      _ = R ^ 2 * ((K₀ + 1 : ℝ) ^ (-2 * α)) := by ring
      _ ≤ C_R * ((K₀ : ℝ) ^ (-2 * α)) :=
          mul_le_mul (le_max_right 1 _) hrp_le (by positivity) hCR_pos.le
      _ ≤ C_R * (X₁ ^ (-2 * α)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) hX₁_le (by linarith)) hCR_pos.le
      _ = X₁ / ((n * m : ℕ) : ℝ) := hX₁_eq
      _ ≤ (K₀ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
          rw [hN_cast]
          exact div_le_div_of_nonneg_right hX₁_le (by positivity)
  have htlam_K₀ : (∑' k : ℕ, (M.tlam (k + K₀) : ℝ)) ≤ (K₀ : ℝ) / (n : ℝ) := by
    have hd := tsum_tlam_drop_le M K₀
    rw [hαt, hd₂_eq] at hd
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
    have hrp_le : ((K₀ + 1 : ℝ) ^ (-2 * αtilde)) ≤ (K₀ : ℝ) ^ (-2 * αtilde) :=
      Real.rpow_le_rpow_of_nonpos hK₀_pos (by linarith) (by linarith)
    have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
    have hX₂_le : X₂ ≤ (K₀ : ℝ) := (le_max_right _ _).trans hX_le_K₀
    have hX₂_eq : C_T * X₂ ^ (-2 * αtilde) = X₂ / (n : ℝ) := by
      dsimp only [X₂]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hCT_pos.le, ← Real.rpow_mul hn_pos.le]
      have hCT_pow : C_T * C_T ^ (1 / (1 + 2 * αtilde) * (-2 * αtilde)) =
          C_T ^ (1 / (1 + 2 * αtilde)) := by
        nth_rw 1 [← Real.rpow_one C_T]
        rw [← Real.rpow_add hCT_pos]
        congr 1
        field_simp [h12at]
        ring
      have hn_pow : (n : ℝ) ^ (1 / (1 + 2 * αtilde) * (-2 * αtilde)) =
          (n : ℝ) ^ (1 / (1 + 2 * αtilde)) / (n : ℝ) := by
        rw [div_eq_mul_inv _ (n : ℝ), ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
        congr 1
        field_simp [h12at]
        ring
      calc C_T * (C_T ^ (1 / (1 + 2 * αtilde) * (-2 * αtilde)) *
            (n : ℝ) ^ (1 / (1 + 2 * αtilde) * (-2 * αtilde)))
          = (C_T * C_T ^ (1 / (1 + 2 * αtilde) * (-2 * αtilde))) *
              (n : ℝ) ^ (1 / (1 + 2 * αtilde) * (-2 * αtilde)) := by ring
        _ = (C_T ^ (1 / (1 + 2 * αtilde)) * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) / (n : ℝ) := by
            rw [hCT_pow, hn_pow]; ring
    calc (∑' k : ℕ, (M.tlam (k + K₀) : ℝ))
        ≤ (max 1 d₂ * (1 + (2 * αtilde)⁻¹)) * ((K₀ + 1 : ℝ) ^ (-2 * αtilde)) := hd
      _ ≤ C_T * ((K₀ : ℝ) ^ (-2 * αtilde)) :=
          mul_le_mul (le_max_right 1 _) hrp_le (by positivity) hCT_pos.le
      _ ≤ C_T * (X₂ ^ (-2 * αtilde)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < X₂) hX₂_le (by linarith)) hCT_pos.le
      _ = X₂ / (n : ℝ) := hX₂_eq
      _ ≤ (K₀ : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hX₂_le hn_pos.le
  have hup : (oracleThreshG M n gStar : ℝ) ≤
      C_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) + (n : ℝ) ^ (1 / (1 + 2 * αtilde))) := by
    have hlt : (K₀ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have h1 : (oracleThreshG M n gStar : ℝ) ≤ (K₀ : ℝ) :=
      Nat.cast_le.mpr (hmin K₀ hK₀_ge1 hbias_K₀ htlam_K₀)
    let M_c : ℝ := max (C_R ^ (1 / (1 + 2 * α))) (C_T ^ (1 / (1 + 2 * αtilde)))
    have hMc_ge1 : 1 ≤ M_c :=
      (Real.one_le_rpow hCR_ge1 (by positivity)).trans (le_max_left _ _)
    have hX_le : X ≤
      M_c * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) + (n : ℝ) ^ (1 / (1 + 2 * αtilde))) := by
      refine max_le ?_ ?_
      · exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
          (by positivity) (by positivity)
      · exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (by positivity))
          (by positivity) (by positivity)
    have hsum_ge1 : 1 ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) + (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
      (Real.one_le_rpow hN1 (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    dsimp only [C_hi]
    have hprod_ge1 : 1 ≤ M_c *
        (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) + (n : ℝ) ^ (1 / (1 + 2 * αtilde))) := by
      simpa only [one_mul] using mul_le_mul hMc_ge1 hsum_ge1 zero_le_one (by positivity)
    nlinarith [h1, hlt, hX_le, hprod_ge1]
  exact ⟨hge1, hbias, htlam_tail, hlo, hup⟩

end OracleThresholds

end Papers.arxiv_2310_02968
