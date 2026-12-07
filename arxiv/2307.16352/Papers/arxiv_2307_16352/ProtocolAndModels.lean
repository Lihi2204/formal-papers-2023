module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananthan Nambiar, Chao Pan, Vishal Rana,
   Mahdi Cheraghchi, João Ribeiro, Sergei Maslov, Olgica Milenkovic, "Semi-Quantitative Group
   Testing for Efficient and Accurate qPCR Screening of Pathogens with a Wide Range of Loads",
   arXiv:2307.16352 (v2), https://arxiv.org/abs/2307.16352v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16352.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main-Text Protocols, Dilution Models, and Calibration Curves

Formalization of the main-text algorithms, deterministic zero-false-negative guarantees, dilution
sensitivity limits, linear-logarithmic viral-load $Ct$ calibration properties, and logistic
false-negative rate (FNR) curve from Nambiar et al. (`arXiv:2307.16352v2`), proved under standard
Lean axioms.

## Main declarations

- **Three-bin $Ct$ quantization**: `quantizeCt_trichotomy`, `quantizeCt_antitone`.
- **Two-stage SQGT vs. binary double pooling**: `relaxedSqgtIndividualTest_iff_doublePool`,
  `relaxedSqgt_zero_false_negatives`, `sqgt_zero_false_negatives`, `sqgt_concrete_witness`.
- **Hwang dilution sensitivity**: `hwangTPR_pos_and_le_one`, `tendsto_hwangTPR_full_dilution`.
- **Linear-logarithmic $Ct$ calibration**: `groupCt_single_lt_iff`, `groupCt_antitone`.
- **Logistic FNR curve**: `sigmoidFNR_symm`, `sigmoidFNR_strictMono`,
  `tendsto_sigmoidFNR_atTop`, `tendsto_sigmoidFNR_atBot`.

## Source correspondence

- **Algorithms and Results (Semi-Quantitative Group Testing)**: two-threshold $Ct$ quantization,
  equivalence of relaxed SQGT with binary double pooling, zero-false-negative guarantee under
  error-free qPCR, and concrete witness showing standard SQGT avoids retesting `(2, 0)`
  uninfected individuals.
- **Algorithms and Results (Dilution Effects & Controlling and Modelling FNRs) and Methods**:
  bounds and full-dilution asymptotic limit of Hwang's true positive rate, threshold shift and
  monotonicity of the linear-log pooled $Ct$ calibration curve, and symmetry, strict monotonicity,
  and limiting behavior of the logistic FNR function.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16352

/-! ### Three-Bin $Ct$ Quantization -/

section Quantization

/-- For ordered thresholds `τ₁ < τ₂`, `quantizeCt τ₁ τ₂ ct` partitions `ℝ` into three mutually
exclusive regimes: `τ₂ ≤ ct` (score `0`), `τ₁ < ct < τ₂` (score `1`), and `ct ≤ τ₁`
(score `2`). -/
theorem quantizeCt_trichotomy {τ₁ τ₂ : ℝ} (hτ : τ₁ < τ₂) (ct : ℝ) :
    (quantizeCt τ₁ τ₂ ct = 0 ∧ τ₂ ≤ ct) ∨
    (quantizeCt τ₁ τ₂ ct = 1 ∧ τ₁ < ct ∧ ct < τ₂) ∨
    (quantizeCt τ₁ τ₂ ct = 2 ∧ ct ≤ τ₁) := by
  by_cases h₁ : ct ≤ τ₁
  · have hlt₂ : ct < τ₂ := lt_of_le_of_lt h₁ hτ
    exact Or.inr (Or.inr ⟨quantizeCt_of_lt_of_le hlt₂ h₁, h₁⟩)
  · have hgt₁ : τ₁ < ct := lt_of_not_ge h₁
    by_cases h₂ : τ₂ ≤ ct
    · exact Or.inl ⟨quantizeCt_of_ge h₂, h₂⟩
    · have hlt₂ : ct < τ₂ := lt_of_not_ge h₂
      exact Or.inr (Or.inl ⟨quantizeCt_of_lt_of_lt hgt₁ hlt₂, hgt₁, hlt₂⟩)

/-- For ordered thresholds `τ₁ ≤ τ₂`, `quantizeCt τ₁ τ₂` is antitone in the $Ct$ value: larger
$Ct$ values yield smaller or equal quantized scores. -/
theorem quantizeCt_antitone {τ₁ τ₂ ct₁ ct₂ : ℝ} (hτ : τ₁ ≤ τ₂) (hct : ct₁ ≤ ct₂) :
    quantizeCt τ₁ τ₂ ct₂ ≤ quantizeCt τ₁ τ₂ ct₁ := by
  by_cases h₂ : τ₂ ≤ ct₂
  · rw [quantizeCt_of_ge h₂]
    exact Fin.zero_le _
  · have hlt₂ : ct₂ < τ₂ := lt_of_not_ge h₂
    by_cases hct₁ : ct₁ ≤ τ₁
    · have hEq2 : quantizeCt τ₁ τ₂ ct₁ = 2 := by
        by_cases hlt : ct₁ < τ₁
        · exact quantizeCt_of_lt_of_le (lt_of_lt_of_le hlt hτ) hct₁
        · exact quantizeCt_of_lt_of_le (lt_of_le_of_lt hct hlt₂) hct₁
      rw [hEq2]
      exact Fin.is_le _
    · have hgt₁ : τ₁ < ct₁ := lt_of_not_ge hct₁
      rw [quantizeCt_of_lt_of_lt (lt_of_lt_of_le hgt₁ hct) hlt₂,
        quantizeCt_of_lt_of_lt hgt₁ (lt_of_le_of_lt hct hlt₂)]

end Quantization

/-! ### Two-Stage SQGT vs. Binary Double Pooling -/

section TestingProtocols

/-- Under error-free qPCR (each group receives score `0` iff it contains no infected individuals),
relaxed SQGT makes the exact same Stage-2 individual retesting decisions and uses the exact same
total number of tests as binary double pooling. -/
theorem relaxedSqgtIndividualTest_iff_doublePool (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3)
    (infected : Finset (Fin (m * g)))
    (h₁ : ∀ i : Fin m, s₁ i = 0 ↔ permGroup m g π₁ i ∩ infected = ∅)
    (h₂ : ∀ j : Fin m, s₂ j = 0 ↔ permGroup m g π₂ j ∩ infected = ∅) :
    (∀ u : Fin (m * g),
      relaxedSqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u =
        doublePoolIndividualTest m g hg π₁ π₂
          (fun i ↦ decide (permGroup m g π₁ i ∩ infected).Nonempty)
          (fun j ↦ decide (permGroup m g π₂ j ∩ infected).Nonempty) u) ∧
    relaxedSqgtTotalTests m g hg π₁ π₂ s₁ s₂ = doublePoolTestCount m g hg π₁ π₂ infected := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [Bool.eq_iff_iff, relaxedSqgtIndividualTest_iff, doublePoolIndividualTest_iff]
    simp only [decide_eq_true_eq, Finset.nonempty_iff_ne_empty, ne_eq, ← h₁, ← h₂]
  · rw [doublePoolTestCount_def]
    refine relaxedSqgtTotalTests_eq_doublePoolTotalTests m g hg π₁ π₂ s₁ s₂ _ _ ?_ ?_
    · intro i
      simp [Finset.nonempty_iff_ne_empty, h₁ i]
    · intro j
      simp [Finset.nonempty_iff_ne_empty, h₂ j]

/-- Under error-free qPCR (every group containing an infected individual receives a nonzero
score), relaxed SQGT retests every infected individual (zero false negatives). -/
theorem relaxedSqgt_zero_false_negatives (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3)
    (infected : Finset (Fin (m * g)))
    (h₁ : ∀ i : Fin m, (permGroup m g π₁ i ∩ infected).Nonempty → s₁ i ≠ 0)
    (h₂ : ∀ j : Fin m, (permGroup m g π₂ j ∩ infected).Nonempty → s₂ j ≠ 0)
    {u : Fin (m * g)} (hu : u ∈ infected) :
    relaxedSqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = true := by
  rw [relaxedSqgtIndividualTest_iff]
  refine ⟨h₁ _ ⟨u, Finset.mem_inter.mpr ⟨mem_permGroup_self hg π₁ u, hu⟩⟩,
    h₂ _ ⟨u, Finset.mem_inter.mpr ⟨mem_permGroup_self hg π₂ u, hu⟩⟩⟩

/-- Under error-free qPCR (every group containing an infected individual receives a nonzero
score), standard two-stage SQGT retests every infected individual (zero false negatives). -/
theorem sqgt_zero_false_negatives (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3)
    (infected : Finset (Fin (m * g)))
    (h₁ : ∀ i : Fin m, (permGroup m g π₁ i ∩ infected).Nonempty → s₁ i ≠ 0)
    (h₂ : ∀ j : Fin m, (permGroup m g π₂ j ∩ infected).Nonempty → s₂ j ≠ 0)
    {u : Fin (m * g)} (hu : u ∈ infected) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = true :=
  relaxedSqgtIndividualTest_imp_sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u
    (relaxedSqgt_zero_false_negatives m g hg π₁ π₂ s₁ s₂ infected h₁ h₂ hu)

/-- Concrete non-degenerate instantiation on `m = 2, g = 3` (`n = 6`) with non-identity
permutations `π₁, π₂` and infected set `{0, 3}`: standard SQGT tests every infected individual
while classifying the `(2, 0)` uninfected individual `2` as negative, using strictly fewer
tests than retesting all `(2, 0)` (or `(0, 2)`) individuals. -/
theorem sqgt_concrete_witness :
    let π₁ : Equiv.Perm (Fin (2 * 3)) := Equiv.swap 1 3
    let π₂ : Equiv.Perm (Fin (2 * 3)) := Equiv.swap 2 3
    let s₁ : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 2 else 0
    let s₂ : Fin 2 → Fin 3 := fun j ↦ if j = 0 then 2 else 0
    let infected : Finset (Fin (2 * 3)) := {0, 3}
    π₁ ≠ 1 ∧ π₂ ≠ 1 ∧
    (∀ i, s₁ i = 0 ↔ permGroup 2 3 π₁ i ∩ infected = ∅) ∧
    (∀ j, s₂ j = 0 ↔ permGroup 2 3 π₂ j ∩ infected = ∅) ∧
    (∀ u ∈ infected, sqgtIndividualTest 2 3 (by decide) π₁ π₂ s₁ s₂ u = true) ∧
    (∃ u ∉ infected,
      s₁ (permGroupIndex 2 3 (by decide) π₁ u) = 2 ∧
      s₂ (permGroupIndex 2 3 (by decide) π₂ u) = 0 ∧
      sqgtIndividualTest 2 3 (by decide) π₁ π₂ s₁ s₂ u = false) ∧
    sqgtTotalTests 2 3 (by decide) π₁ π₂ s₁ s₂ <
      relaxedSqgtTotalTests 2 3 (by decide) π₁ π₂ s₁ s₂ + 2 := by
  decide

end TestingProtocols

/-! ### Hwang Dilution Sensitivity, Calibration Curves, and Sigmoid FNR -/

section DilutionAndCtModels

/-- For infection rate `p ∈ (0, 1]`, group size `g ≥ 1`, and dilution exponent `d ≥ 0`,
Hwang's true positive rate lies in `(0, 1]`. -/
theorem hwangTPR_pos_and_le_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {g : ℕ} (hg : 1 ≤ g) {d : ℝ} (hd : 0 ≤ d) :
    0 < hwangTPR p g d ∧ hwangTPR p g d ≤ 1 := by
  have hgd : 1 ≤ (g : ℝ) ^ d := Real.one_le_rpow (Nat.one_le_cast.mpr hg) hd
  have hpow : (1 - p) ^ ((g : ℝ) ^ d) ≤ 1 - p := by
    by_cases hp : p = 1
    · subst hp
      have hne : (g : ℝ) ^ d ≠ 0 := by linarith
      rw [sub_self, Real.zero_rpow hne]
    · have hlt : p < 1 := lt_of_le_of_ne hp₁ hp
      calc (1 - p) ^ ((g : ℝ) ^ d)
          ≤ (1 - p) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hlt) (sub_le_self 1 hp₀.le) hgd
        _ = 1 - p := Real.rpow_one (1 - p)
  have hle : p ≤ 1 - (1 - p) ^ ((g : ℝ) ^ d) := by linarith
  have hden : 0 < 1 - (1 - p) ^ ((g : ℝ) ^ d) := by linarith
  rw [hwangTPR_def]
  refine ⟨mul_pos hp₀ (inv_pos.mpr hden), ?_⟩
  rw [← div_eq_mul_inv, div_le_one hden]
  exact hle

/-- Under full dilution (`d = 1`) and `p ∈ (0, 1)`, Hwang's true positive rate converges to `p`
as the group size `g` tends to infinity. -/
theorem tendsto_hwangTPR_full_dilution {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Filter.Tendsto (fun g : ℕ ↦ hwangTPR p g 1) Filter.atTop (nhds p) := by
  simp_rw [hwangTPR_def, Real.rpow_one, Real.rpow_natCast]
  have hPow : Filter.Tendsto (fun g : ℕ ↦ (1 - p) ^ g) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hLim : Filter.Tendsto (fun g : ℕ ↦ p * (1 - (1 - p) ^ g)⁻¹) Filter.atTop
      (nhds (p * (1 - (0 : ℝ))⁻¹)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub hPow).inv₀ (by norm_num))
  simpa using hLim

private lemma individualCt_lt_iff {M B v : ℝ} (hM : 0 < M) (τ : ℝ) :
    individualCt M B v < τ ↔ (B - τ) / M < Real.logb 10 v := by
  rw [individualCt_def, div_lt_iff₀ hM, mul_comm (Real.logb 10 v) M]
  constructor <;> intro h <;> linarith

/-- Shifting the group $Ct$ threshold by `M * log₁₀(g)` compensates for dilution when a group of
size `g > 0` contains a single infected individual with viral load `v₀ > 0`. -/
theorem groupCt_single_lt_iff {M B v₀ : ℝ} (hM : 0 < M) (hv : 0 < v₀)
    {g : ℕ} (hg : 0 < g) (i₀ : Fin g) (τ : ℝ) :
    groupCt M B (fun i : Fin g ↦ if i = i₀ then v₀ else 0) < τ + M * Real.logb 10 g ↔
      individualCt M B v₀ < τ := by
  have hEq : groupCt M B (fun i : Fin g ↦ if i = i₀ then v₀ else 0) =
      individualCt M B (v₀ / g) := by
    rw [groupCt_single hg i₀ hv, individualCt_def, individualCt_def,
      Real.logb_div hv.ne' (Nat.cast_ne_zero.mpr hg.ne')]
    ring
  rw [hEq, individualCt_lt_iff hM, individualCt_lt_iff hM,
    Real.logb_div hv.ne' (Nat.cast_ne_zero.mpr hg.ne')]
  have hSub : (B - (τ + M * Real.logb 10 g)) / M = (B - τ) / M - Real.logb 10 g := by
    field_simp [hM.ne']
    ring
  rw [hSub, sub_lt_sub_iff_right]

/-- For calibration slope `M ≥ 0` and group size `g > 0`, `groupCt M B` is antitone with respect
to pointwise viral loads on positive-total-load configurations. -/
theorem groupCt_antitone {M B : ℝ} (hM : 0 ≤ M) {g : ℕ} (hg : 0 < g)
    {v₁ v₂ : Fin g → ℝ} (hv₁ : ∀ i, 0 ≤ v₁ i) (hsum : 0 < ∑ i, v₁ i)
    (hle : ∀ i, v₁ i ≤ v₂ i) :
    groupCt M B v₂ ≤ groupCt M B v₁ := by
  rw [groupCt_def, groupCt_def, add_le_add_iff_right, neg_mul, neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hM
  simp only [Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  have hPos : ∃ i : Fin g, 0 < v₁ i := by
    by_contra hNo
    push Not at hNo
    have hLe : ∑ i : Fin g, v₁ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hNo i
    linarith
  obtain ⟨i₀, hi₀⟩ := hPos
  have hsum₂ : 0 < ∑ i, v₂ i :=
    Finset.sum_pos' (fun i _ ↦ (hv₁ i).trans (hle i))
      ⟨i₀, Finset.mem_univ i₀, lt_of_lt_of_le hi₀ (hle i₀)⟩
  exact (Real.log_le_log_iff (div_pos hsum (Nat.cast_pos.mpr hg))
    (div_pos hsum₂ (Nat.cast_pos.mpr hg))).mpr
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hle i) (Nat.cast_nonneg g))

/-- Odd symmetry of the logistic FNR curve around `ct = a`:
`sigmoidFNR a b (a + x) + sigmoidFNR a b (a - x) = 1`. -/
theorem sigmoidFNR_symm (a b x : ℝ) :
    sigmoidFNR a b (a + x) + sigmoidFNR a b (a - x) = 1 := by
  rw [sigmoidFNR_def, sigmoidFNR_def]
  have h1 : (a - (a + x)) / b = -(x / b) := by
    rw [sub_add_cancel_left, neg_div]
  have h2 : (a - (a - x)) / b = x / b := by
    rw [sub_sub_cancel]
  rw [h1, h2]
  set u : ℝ := x / b
  have hExpPos : 0 < Real.exp u := Real.exp_pos u
  have hMul : Real.exp u * (1 + Real.exp (-u)) = 1 + Real.exp u := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  have hInv : (1 + Real.exp (-u))⁻¹ = Real.exp u * (1 + Real.exp u)⁻¹ := by
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, ← hMul, ← mul_assoc,
      inv_mul_cancel₀ hExpPos.ne', one_mul]
  calc (1 + Real.exp (-u))⁻¹ + (1 + Real.exp u)⁻¹
      = Real.exp u * (1 + Real.exp u)⁻¹ + (1 + Real.exp u)⁻¹ := by rw [hInv]
    _ = (1 + Real.exp u) * (1 + Real.exp u)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ (by linarith)

/-- For `b > 0`, `sigmoidFNR a b` is strictly increasing in the $Ct$ value. -/
theorem sigmoidFNR_strictMono (a : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictMono (sigmoidFNR a b) := by
  intro ct₁ ct₂ hct
  rw [sigmoidFNR_def, sigmoidFNR_def]
  have hDiv : (a - ct₂) / b < (a - ct₁) / b :=
    div_lt_div_of_pos_right (by linarith) hb
  have hExp : Real.exp ((a - ct₂) / b) < Real.exp ((a - ct₁) / b) :=
    Real.exp_lt_exp.mpr hDiv
  have hDen : 0 < 1 + Real.exp ((a - ct₂) / b) := by
    linarith [Real.exp_pos ((a - ct₂) / b)]
  exact inv_strictAnti₀ hDen (by linarith)

/-- For `b > 0`, `sigmoidFNR a b ct` tends to `1` as `ct → +∞`. -/
theorem tendsto_sigmoidFNR_atTop (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (sigmoidFNR a b) Filter.atTop (nhds 1) := by
  have hFun : sigmoidFNR a b = fun ct : ℝ ↦ (1 + Real.exp ((a - ct) / b))⁻¹ :=
    funext (sigmoidFNR_def a b)
  rw [hFun]
  have hSub : Filter.Tendsto (fun ct : ℝ ↦ a - ct) Filter.atTop Filter.atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_const_nhds.add_atBot Filter.tendsto_neg_atTop_atBot
  have hDiv : Filter.Tendsto (fun ct : ℝ ↦ (a - ct) / b) Filter.atTop Filter.atBot :=
    hSub.atBot_div_const hb
  have hExp : Filter.Tendsto (fun ct : ℝ ↦ Real.exp ((a - ct) / b)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hDiv
  have hLim : Filter.Tendsto (fun ct : ℝ ↦ (1 + Real.exp ((a - ct) / b))⁻¹) Filter.atTop
      (nhds (1 + (0 : ℝ))⁻¹) :=
    (tendsto_const_nhds.add hExp).inv₀ (by norm_num)
  have hEq : (1 + (0 : ℝ))⁻¹ = 1 := by norm_num
  rwa [hEq] at hLim

/-- For `b > 0`, `sigmoidFNR a b ct` tends to `0` as `ct → -∞`. -/
theorem tendsto_sigmoidFNR_atBot (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (sigmoidFNR a b) Filter.atBot (nhds 0) := by
  have hFun : sigmoidFNR a b = fun ct : ℝ ↦ (1 + Real.exp ((a - ct) / b))⁻¹ :=
    funext (sigmoidFNR_def a b)
  rw [hFun]
  have hSub : Filter.Tendsto (fun ct : ℝ ↦ a - ct) Filter.atBot Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_const_nhds.add_atTop Filter.tendsto_neg_atBot_atTop
  have hDiv : Filter.Tendsto (fun ct : ℝ ↦ (a - ct) / b) Filter.atBot Filter.atTop :=
    hSub.atTop_div_const hb
  have hExp : Filter.Tendsto (fun ct : ℝ ↦ Real.exp ((a - ct) / b))
      Filter.atBot Filter.atTop :=
    Real.tendsto_exp_atTop.comp hDiv
  have hAdd : Filter.Tendsto (fun ct : ℝ ↦ 1 + Real.exp ((a - ct) / b))
      Filter.atBot Filter.atTop :=
    tendsto_const_nhds.add_atTop hExp
  exact tendsto_inv_atTop_zero.comp hAdd

end DilutionAndCtModels

end Papers.arxiv_2307_16352
