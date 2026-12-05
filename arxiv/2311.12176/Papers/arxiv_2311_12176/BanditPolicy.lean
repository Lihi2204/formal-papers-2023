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

public import Papers.arxiv_2311_12176.BanditAltSurrogate
public import Papers.arxiv_2311_12176.BanditDivergenceTools
public import Papers.arxiv_2311_12176.SequentialDivergence

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Regularized C-Tracking Policy for Covert Bandits (P2)

Formalizes the optimal `(P2)` rate, unique continuous regularized C-tracking weights, clamped
active-arm mixing weight, stopping threshold, and C-tracking control policy of Chang–Bloch
(`arXiv:2311.12176v1`, Section 8.1 and Appendix D) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.12176».banditWeightRatio`, `Papers.«arxiv-2311.12176».p2OptValue`,
  `Papers.«arxiv-2311.12176».cTrackWeights`, `Papers.«arxiv-2311.12176».cTrackAlpha`,
  `Papers.«arxiv-2311.12176».cTrackPolicy`: optimal `(P2)` rate, unique continuous regularized
  C-tracking weights, clamped mixing weight, and covert bandit policy `(939)–(990)`.

## Source correspondence

* `\label{sec:bandit_policy}` (`(939)–(990)`): `cTrackWeights`, `cTrackAlpha`, `cTrackArmDist`,
  `banditStopThreshold`, `cTrackPolicy`.
* Appendix D (`(1603)–(1692)`): strict concavity and global continuity of `cTrackWeights` and
  `cTrackAlpha`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section RegularizedCTrackingPolicy

/-- Guarded active-arm weight ratio `(367)`, returning `0` if the mixture `χ²`-divergence is
infinite. -/
noncomputable def banditWeightRatio {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  if chiSqDiv (nonNullMix w q) (q 0) = ∞ then 0
  else gaussianAltValue V w / Real.sqrt (chiSqDiv (nonNullMix w q) (q 0)).toReal
lemma banditWeightRatio_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (w : Fin (K + 1) → ℝ≥0) :
    banditWeightRatio V q w = if chiSqDiv (nonNullMix w q) (q 0) = ∞ then 0
      else gaussianAltValue V w / Real.sqrt (chiSqDiv (nonNullMix w q) (q 0)).toReal := by rfl
lemma banditWeightRatio_of_ne_top {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) {q : Fin (K + 1) → Measure 𝒵} {w : Fin (K + 1) → ℝ≥0}
    (hfin : chiSqDiv (nonNullMix w q) (q 0) ≠ ∞) : banditWeightRatio V q w =
      gaussianAltValue V w / Real.sqrt (chiSqDiv (nonNullMix w q) (q 0)).toReal := by
  rw [banditWeightRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin]
lemma banditWeightRatio_nonneg {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (w : Fin (K + 1) → ℝ≥0) :
    0 ≤ banditWeightRatio V q w := by
  rw [banditWeightRatio_def]; split_ifs
  exacts [le_rfl, div_nonneg (gaussianAltValue_nonneg V w) (Real.sqrt_nonneg _)]

/-- Unscaled optimal `(P2)` weight-simplex value `(367)` (`γ₂*` rate up to `√(2 η)`). -/
noncomputable def p2OptValue {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) : ℝ :=
  sSup {r : ℝ | ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ r = banditWeightRatio V q w}
lemma p2OptValue_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) : p2OptValue V q =
      sSup {r : ℝ | ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ r = banditWeightRatio V q w} := by
  rfl

private lemma bddAbove_banditWeightRatio {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {q : Fin (K + 1) → Measure 𝒵}
    [∀ x, IsProbabilityMeasure (q x)] (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) :
    BddAbove {r : ℝ | ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ r = banditWeightRatio V q w} :=
  by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  rcases (altBandits V).eq_empty_or_nonempty with hemp | ⟨V', hV'⟩
  · exact ⟨0, by rintro _ ⟨w, _, rfl⟩; rw [banditWeightRatio_def, gaussianAltValue_def, hemp]; simp⟩
  · let M : ℝ := ∑ x ∈ Finset.univ.erase 0, (klDiv (V.armLaw x) (V'.armLaw x)).toReal
    refine ⟨M / Real.sqrt c₀, ?_⟩; rintro _ ⟨w, hw, rfl⟩
    rw [banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ w)]
    have hbdd_inf : BddBelow ((fun U : GaussianBandit K ↦
        ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (klDiv (V.armLaw x) (U.armLaw x)).toReal) ''
          altBandits V) := ⟨0, by
      rintro _ ⟨U, _, rfl⟩
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (w x).coe_nonneg ENNReal.toReal_nonneg⟩
    have hnum : gaussianAltValue V w ≤ M := by
      refine (csInf_le hbdd_inf ⟨V', hV', rfl⟩).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      have hle := Finset.single_le_sum (fun y _ ↦ (w y).coe_nonneg) (Finset.mem_univ x)
      have hsum : ∑ y : Fin (K + 1), (w y : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw.2
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith)
    exact (div_le_div_of_nonneg_left (gaussianAltValue_nonneg V w)
      (Real.sqrt_pos.mpr hc₀_pos) (Real.sqrt_le_sqrt (hc₀_le w hw))).trans
      (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))

lemma banditWeightRatio_le_p2OptValue {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {q : Fin (K + 1) → Measure 𝒵}
    [∀ x, IsProbabilityMeasure (q x)] (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {w : Fin (K + 1) → ℝ≥0} (hw : IsNonNullWeights w) :
    banditWeightRatio V q w ≤ p2OptValue V q :=
  le_csSup (bddAbove_banditWeightRatio hK V hχ hno) ⟨w, hw, rfl⟩

/-- `ζ`-forced active-arm weight simplex predicate `𝒫_{𝒳 \ {0}}^ζ` (`(959)`). -/
def IsZetaWeights {K : ℕ} (ζ : ℝ) (w : Fin (K + 1) → ℝ≥0) : Prop :=
  IsNonNullWeights w ∧ ∀ x : Fin (K + 1), x ≠ 0 → ζ ≤ (w x : ℝ)
lemma IsZetaWeights_def {K : ℕ} (ζ : ℝ) (w : Fin (K + 1) → ℝ≥0) :
    IsZetaWeights ζ w ↔ IsNonNullWeights w ∧ ∀ x : Fin (K + 1), x ≠ 0 → ζ ≤ (w x : ℝ) := by
  exact Iff.rfl

/-- Real representation of the `ζ`-forced active-arm weight simplex `𝒫_{𝒳 \ {0}}^ζ`. -/
def zetaSimplexWeights (K : ℕ) (ζ : ℝ) : Set (Fin (K + 1) → ℝ) :=
  {w | w 0 = 0 ∧ (∀ x : Fin (K + 1), x ≠ 0 → ζ ≤ w x) ∧ ∑ x : Fin (K + 1), w x = 1}
lemma zetaSimplexWeights_def (K : ℕ) (ζ : ℝ) : zetaSimplexWeights K ζ =
    {w | w 0 = 0 ∧ (∀ x : Fin (K + 1), x ≠ 0 → ζ ≤ w x) ∧ ∑ x : Fin (K + 1), w x = 1} := by
  rfl

lemma convex_zetaSimplexWeights (K : ℕ) (ζ : ℝ) : Convex ℝ (zetaSimplexWeights K ζ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨by simp [hw₁.1, hw₂.1], fun x hx ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ζ = a * ζ + b * ζ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * w₁ x + b * w₂ x := add_le_add (mul_le_mul_of_nonneg_left (hw₁.2.1 x hx) ha)
          (mul_le_mul_of_nonneg_left (hw₂.2.1 x hx) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.2.2, hw₂.2.2, mul_one, hab]

lemma zetaSimplexWeights_nonneg {K : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    {w : Fin (K + 1) → ℝ} (hw : w ∈ zetaSimplexWeights K ζ) (x : Fin (K + 1)) : 0 ≤ w x := by
  rcases eq_or_ne x 0 with rfl | hx <;> [rw [hw.1]; exact hζ.trans (hw.2.1 x hx)]

lemma isCompact_zetaSimplexWeights {K : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsCompact (zetaSimplexWeights K ζ) := by
  have hsub : zetaSimplexWeights K ζ ⊆ Set.univ.pi fun _ : Fin (K + 1) ↦ Set.Icc (0 : ℝ) 1 :=
    fun w hw x _ ↦ ⟨zetaSimplexWeights_nonneg hζ hw x, by
      linarith [Finset.single_le_sum (fun y _ ↦ zetaSimplexWeights_nonneg hζ hw y)
        (Finset.mem_univ x), hw.2.2]⟩
  have h1 : IsClosed {w : Fin (K + 1) → ℝ | ∀ x : Fin (K + 1), x ≠ 0 → ζ ≤ w x} := by
    rw [show {w : Fin (K + 1) → ℝ | ∀ x : Fin (K + 1), x ≠ 0 → ζ ≤ w x} =
      ⋂ x ∈ Finset.univ.erase (0 : Fin (K + 1)), {w | ζ ≤ w x} by ext w; simp]
    exact isClosed_biInter fun x _ ↦ isClosed_le continuous_const (continuous_apply x)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (h1.inter (isClosed_eq (continuous_finsetSum _ fun x _ ↦ continuous_apply x)
        continuous_const))) hsub

lemma zetaSimplexWeights_nonempty {K : ℕ} (hK : 1 ≤ K) {ζ : ℝ} (hζK : (K : ℝ) * ζ ≤ 1 / 2) :
    (zetaSimplexWeights K ζ).Nonempty := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨fun x ↦ if x = 0 then 0 else 1 / (K : ℝ), by simp, fun x hx ↦ ?_, ?_⟩
  · simp only [hx, ↓reduceIte]; rw [le_div_iff₀' hKpos]; linarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1)))]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun hx0 ↦
        absurd hx0 (Finset.mem_erase.mp hx).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hKpos.ne']

/-- Regularized strictly-concave GLR numerator on real weights. -/
noncomputable def regAltNumReal {K : ℕ} (ζ : ℝ) (V' : GaussianBandit K)
    (w : Fin (K + 1) → ℝ) : ℝ :=
  contAltValueReal V' w + ζ * ∑ x ∈ Finset.univ.erase 0, Real.sqrt (w x)
lemma regAltNumReal_def {K : ℕ} (ζ : ℝ) (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ) :
    regAltNumReal ζ V' w =
      contAltValueReal V' w + ζ * ∑ x ∈ Finset.univ.erase 0, Real.sqrt (w x) := by rfl

/-- Regularized strictly-concave GLR numerator on `ℝ≥0` weights. -/
noncomputable def regAltNum {K : ℕ} (ζ : ℝ) (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  regAltNumReal ζ V' fun x ↦ (w x : ℝ)
lemma regAltNum_def {K : ℕ} (ζ : ℝ) (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) :
    regAltNum ζ V' w = regAltNumReal ζ V' fun x ↦ (w x : ℝ) := by rfl

/-- Regularized C-tracking objective `(964)` on real weights. -/
noncomputable def regBanditObjReal {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V' : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (ζ : ℝ) (w : Fin (K + 1) → ℝ) : ℝ :=
  regAltNumReal ζ V' w /
    Real.sqrt (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (w x)) q) (q 0)).toReal
lemma regBanditObjReal_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V' : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (ζ : ℝ) (w : Fin (K + 1) → ℝ) :
    regBanditObjReal V' q ζ w = regAltNumReal ζ V' w /
      Real.sqrt (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (w x)) q) (q 0)).toReal := by rfl

/-- Regularized C-tracking objective `(964)` on `ℝ≥0` weights. -/
noncomputable def regBanditObj {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V' : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (ζ : ℝ) (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  regAltNum ζ V' w / Real.sqrt (chiSqDiv (nonNullMix w q) (q 0)).toReal
lemma regBanditObj_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V' : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (ζ : ℝ) (w : Fin (K + 1) → ℝ≥0) :
    regBanditObj V' q ζ w =
      regAltNum ζ V' w / Real.sqrt (chiSqDiv (nonNullMix w q) (q 0)).toReal := by rfl

lemma regBanditObjReal_coe {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V' : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) (ζ : ℝ) (w : Fin (K + 1) → ℝ≥0) :
    regBanditObjReal V' q ζ (fun x ↦ (w x : ℝ)) = regBanditObj V' q ζ w := by
  rw [regBanditObjReal_def, regBanditObj_def, regAltNum_def]; simp [Real.toNNReal_coe]

lemma regAltNumReal_pos {K : ℕ} (hK : 1 ≤ K) {ζ : ℝ} (hζ : 0 < ζ)
    (V' : GaussianBandit K) {w : Fin (K + 1) → ℝ} (hw : w ∈ zetaSimplexWeights K ζ) :
    0 < regAltNumReal ζ V' w := by
  rw [regAltNumReal_def]
  have hx1 : (⟨1, by omega⟩ : Fin (K + 1)) ∈ Finset.univ.erase 0 :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
  exact add_pos_of_nonneg_of_pos (contAltValueReal_nonneg V' w) (mul_pos hζ
    (lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le hζ (hw.2.1 _ (by simp [Fin.ext_iff]))))
      (Finset.single_le_sum (fun _ _ ↦ Real.sqrt_nonneg _) hx1)))

/-- Strict concavity of `w ↦ regAltNumReal ζ V' w` on `zetaSimplexWeights K ζ`. -/
theorem strictConcaveOn_regAltNumReal {K : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (V' : GaussianBandit K) :
    StrictConcaveOn ℝ (zetaSimplexWeights K ζ) (regAltNumReal ζ V') := by
  refine ⟨convex_zetaSimplexWeights K ζ, fun w₁ hw₁ w₂ hw₂ hne a b ha hb hab ↦ ?_⟩
  have hw₁_nn : ∀ x ≠ 0, 0 ≤ w₁ x := fun x hx ↦ hζ.le.trans (hw₁.2.1 x hx)
  have hw₂_nn : ∀ x ≠ 0, 0 ≤ w₂ x := fun x hx ↦ hζ.le.trans (hw₂.2.1 x hx)
  have hcont_conc := (concaveOn_contAltValueReal V').2 hw₁_nn hw₂_nn ha.le hb.le hab
  have hex_ne : ∃ x₀ ∈ Finset.univ.erase (0 : Fin (K + 1)), w₁ x₀ ≠ w₂ x₀ := by
    by_contra! hall; apply hne; ext x
    rcases eq_or_ne x 0 with rfl | hx <;>
      [rw [hw₁.1, hw₂.1]; exact hall x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)]
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hex_ne
  have hid : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → (a * u₁ + b * u₂) -
      (a * Real.sqrt u₁ + b * Real.sqrt u₂) ^ 2 = a * b * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 :=
    fun u₁ u₂ h1 h2 ↦ by
      calc (a * u₁ + b * u₂) - (a * Real.sqrt u₁ + b * Real.sqrt u₂) ^ 2
          = (a + b) * (a * (Real.sqrt u₁) ^ 2 + b * (Real.sqrt u₂) ^ 2) -
              (a * Real.sqrt u₁ + b * Real.sqrt u₂) ^ 2 := by
              rw [hab, one_mul, Real.sq_sqrt h1, Real.sq_sqrt h2]
        _ = a * b * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 := by ring
  have hsqrt_le : ∀ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      a * Real.sqrt (w₁ x) + b * Real.sqrt (w₂ x) ≤ Real.sqrt (a * w₁ x + b * w₂ x) := by
    intro x hx; have hx0 := (Finset.mem_erase.mp hx).1
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (add_nonneg (mul_nonneg ha.le (hw₁_nn x hx0))
      (mul_nonneg hb.le (hw₂_nn x hx0)))]
    linarith [hid (w₁ x) (w₂ x) (hw₁_nn x hx0) (hw₂_nn x hx0),
      mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (Real.sqrt (w₁ x) - Real.sqrt (w₂ x)))]
  have hsqrt_lt :
      a * Real.sqrt (w₁ x₀) + b * Real.sqrt (w₂ x₀) < Real.sqrt (a * w₁ x₀ + b * w₂ x₀) := by
    have hx0 := (Finset.mem_erase.mp hx₀_mem).1
    have hu1 : 0 < w₁ x₀ := lt_of_lt_of_le hζ (hw₁.2.1 x₀ hx0)
    have hu2 : 0 < w₂ x₀ := lt_of_lt_of_le hζ (hw₂.2.1 x₀ hx0)
    have hs_ne : Real.sqrt (w₁ x₀) ≠ Real.sqrt (w₂ x₀) := fun heq ↦
      hx₀_ne (by rw [← Real.sq_sqrt hu1.le, ← Real.sq_sqrt hu2.le, heq])
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_; rw [Real.sq_sqrt (by positivity)]
    linarith [hid (w₁ x₀) (w₂ x₀) hu1.le hu2.le,
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne))]
  have hsum_lt : a * (∑ x ∈ Finset.univ.erase 0, Real.sqrt (w₁ x)) +
      b * (∑ x ∈ Finset.univ.erase 0, Real.sqrt (w₂ x)) <
      ∑ x ∈ Finset.univ.erase 0, Real.sqrt (a * w₁ x + b * w₂ x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum hsqrt_le ⟨x₀, hx₀_mem, hsqrt_lt⟩
  rw [regAltNumReal_def, regAltNumReal_def, regAltNumReal_def]
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hcont_conc ⊢
  linarith [mul_lt_mul_of_pos_left hsum_lt hζ]

private lemma isNonNullWeights_toNNReal {K : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) {w : Fin (K + 1) → ℝ}
    (hw : w ∈ zetaSimplexWeights K ζ) : IsNonNullWeights (fun x ↦ Real.toNNReal (w x)) := by
  refine ⟨by simp [hw.1], NNReal.coe_injective ?_⟩
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun x _ ↦
    Real.coe_toNNReal _ (zetaSimplexWeights_nonneg hζ hw x), hw.2.2, NNReal.coe_one]

/-- Convexity of `w ↦ √(χ²(∑_x w_x q_x ‖ q_0))` on `zetaSimplexWeights K ζ`. -/
theorem convexOn_sqrt_chiSqDiv_nonNullMix {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ConvexOn ℝ (zetaSimplexWeights K ζ) fun w : Fin (K + 1) → ℝ ↦
      Real.sqrt (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (w x)) q) (q 0)).toReal := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hχ_all : ∀ x : Fin (K + 1), chiSqDiv (q x) (q 0) ≠ ∞ := fun x ↦ by
    by_cases hx : x = 0 <;> [subst hx; exact hχ x hx]; simp
  let g : Fin (K + 1) → 𝒵 → ℝ := fun x z ↦ ((q x).rnDeriv (q 0) z).toReal - 1
  have hg_mem : ∀ x, MemLp (g x) 2 (q 0) :=
    fun x ↦ memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top (hχ_all x)
  let F : (Fin (K + 1) → ℝ) → 𝒵 → ℝ := fun w z ↦ ∑ x : Fin (K + 1), w x * g x z
  have hF_mem : ∀ w : Fin (K + 1) → ℝ, MemLp (F w) 2 (q 0) := fun w ↦ by
    have hind : ∀ s : Finset (Fin (K + 1)),
        MemLp (fun z ↦ ∑ x ∈ s, w x * g x z) 2 (q 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp_rw [Finset.sum_insert hx]; exact ((hg_mem x).const_mul _).add ih
    exact hind Finset.univ
  have hchi_eq : ∀ w ∈ zetaSimplexWeights K ζ,
      (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (w x)) q) (q 0)).toReal =
        ∫ z, (F w z) ^ 2 ∂(q 0) := fun w hw ↦ by
    rw [toReal_chiSqDiv_nonNullMix_eq hχ (isNonNullWeights_toNNReal hζ hw).2]
    have hcoe : ∀ x, (Real.toNNReal (w x) : ℝ) = w x :=
      fun x ↦ Real.coe_toNNReal _ (zetaSimplexWeights_nonneg hζ hw x)
    have hmul_int : ∀ x y, Integrable (fun z ↦ (w x * w y) * (g x z * g y z)) (q 0) :=
      fun x y ↦ ((hg_mem x).integrable_mul (hg_mem y)).const_mul _
    have hrhs : ∫ z, (F w z) ^ 2 ∂(q 0) =
        ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), (w x * w y) * ∫ z, g x z * g y z ∂(q 0) := by
      rw [show (fun z ↦ (F w z) ^ 2) = fun z ↦
          ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), (w x * w y) * (g x z * g y z) from by
        ext z; dsimp [F]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring,
        integral_finsetSum Finset.univ fun x _ ↦
          integrable_finsetSum Finset.univ fun y _ ↦ hmul_int x y]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [integral_finsetSum Finset.univ fun y _ ↦ hmul_int x y]
        exact Finset.sum_congr rfl fun y _ ↦ integral_const_mul _ _
    rw [hrhs]; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [hcoe x, hcoe y]
  refine ⟨convex_zetaSimplexWeights K ζ, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  let D₁ := Real.sqrt (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (w₁ x)) q) (q 0)).toReal
  let D₂ := Real.sqrt (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (w₂ x)) q) (q 0)).toReal
  have hD₁_pos : 0 < D₁ :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀_pos (hc₀_le _ (isNonNullWeights_toNNReal hζ hw₁)))
  have hD₂_pos : 0 < D₂ :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀_pos (hc₀_le _ (isNonNullWeights_toNNReal hζ hw₂)))
  have hD₁_sq : D₁ ^ 2 = ∫ z, (F w₁ z) ^ 2 ∂(q 0) :=
    (Real.sq_sqrt ENNReal.toReal_nonneg).trans (hchi_eq w₁ hw₁)
  have hD₂_sq : D₂ ^ 2 = ∫ z, (F w₂ z) ^ 2 ∂(q 0) :=
    (Real.sq_sqrt ENNReal.toReal_nonneg).trans (hchi_eq w₂ hw₂)
  have hint1 : Integrable (fun z ↦ (F w₁ z) ^ 2) (q 0) := (hF_mem w₁).integrable_sq
  have hint2 : Integrable (fun z ↦ (F w₂ z) ^ 2) (q 0) := (hF_mem w₂).integrable_sq
  have hint12 : Integrable (fun z ↦ F w₁ z * F w₂ z) (q 0) :=
    (hF_mem w₁).integrable_mul (hF_mem w₂)
  have hlin_int (c₁ c₁₂ c₂ : ℝ) :
      ∫ z, (c₁ * (F w₁ z) ^ 2 + c₁₂ * (F w₁ z * F w₂ z) + c₂ * (F w₂ z) ^ 2) ∂(q 0) =
        c₁ * D₁ ^ 2 + c₁₂ * (∫ z, F w₁ z * F w₂ z ∂(q 0)) + c₂ * D₂ ^ 2 := by
    rw [integral_add (f := fun z ↦ c₁ * (F w₁ z) ^ 2 + c₁₂ * (F w₁ z * F w₂ z))
        ((hint1.const_mul c₁).add (hint12.const_mul c₁₂)) (hint2.const_mul c₂),
      integral_add (hint1.const_mul c₁) (hint12.const_mul c₁₂),
      integral_const_mul, integral_const_mul, integral_const_mul, ← hD₁_sq, ← hD₂_sq]
  have hcs : ∫ z, F w₁ z * F w₂ z ∂(q 0) ≤ D₁ * D₂ := by
    have hnn : 0 ≤ ∫ z, ((D₂ ^ 2) * (F w₁ z) ^ 2 + (-2 * D₁ * D₂) * (F w₁ z * F w₂ z) +
        (D₁ ^ 2) * (F w₂ z) ^ 2) ∂(q 0) := integral_nonneg fun z ↦
      (show (D₂ * F w₁ z - D₁ * F w₂ z) ^ 2 = (D₂ ^ 2) * (F w₁ z) ^ 2 +
        (-2 * D₁ * D₂) * (F w₁ z * F w₂ z) + (D₁ ^ 2) * (F w₂ z) ^ 2 by ring) ▸ sq_nonneg _
    rw [hlin_int] at hnn; nlinarith [mul_pos hD₁_pos hD₂_pos]
  have hsq_le : (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal ((a • w₁ + b • w₂) x)) q)
      (q 0)).toReal ≤ (a * D₁ + b * D₂) ^ 2 := by
    rw [hchi_eq _ (convex_zetaSimplexWeights K ζ hw₁ hw₂ ha hb hab)]
    have hexp : (fun z ↦ (F (a • w₁ + b • w₂) z) ^ 2) = fun z ↦
        (a ^ 2) * (F w₁ z) ^ 2 + (2 * a * b) * (F w₁ z * F w₂ z) + (b ^ 2) * (F w₂ z) ^ 2 := by
      ext z; have hf : F (a • w₁ + b • w₂) z = a * F w₁ z + b * F w₂ z := by
        dsimp [F]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hf]; ring
    rw [hexp, hlin_int]; nlinarith [mul_nonneg ha hb, hcs]
  simp only [smul_eq_mul]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

private lemma continuousOn_regBanditObjReal_pair {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ContinuousOn
      (fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦ regBanditObjReal p.1 q ζ p.2)
      (Set.univ ×ˢ zetaSimplexWeights K ζ) := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hnum : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦
      regAltNumReal ζ p.1 p.2 :=
    continuous_contAltValueReal.add (continuous_const.mul (continuous_finsetSum _ fun x _ ↦
      Real.continuous_sqrt.comp ((continuous_apply x).comp continuous_snd)))
  have hden : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦
      Real.sqrt (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (p.2 x)) q) (q 0)).toReal :=
    Real.continuous_sqrt.comp ((continuous_toReal_chiSqDiv_nonNullMix hχ).comp
      (continuous_pi fun x ↦ continuous_real_toNNReal.comp
        ((continuous_apply x).comp continuous_snd)))
  refine hnum.continuousOn.div hden.continuousOn ?_
  rintro ⟨_, w⟩ ⟨_, hw⟩
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀_pos
    (hc₀_le _ (isNonNullWeights_toNNReal hζ hw)))).ne'

/-- Existence and uniqueness of the maximizer of `regBanditObjReal V' q ζ` on
`zetaSimplexWeights K ζ`. -/
lemma exists_unique_max_regBanditObjReal {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {ζ : ℝ} (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2) (V' : GaussianBandit K) :
    ∃ w : Fin (K + 1) → ℝ, w ∈ zetaSimplexWeights K ζ ∧
      (∀ u ∈ zetaSimplexWeights K ζ, regBanditObjReal V' q ζ u ≤ regBanditObjReal V' q ζ w) ∧
      (∀ u ∈ zetaSimplexWeights K ζ,
        regBanditObjReal V' q ζ w ≤ regBanditObjReal V' q ζ u → u = w) := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hcont_w : ContinuousOn (fun w ↦ regBanditObjReal V' q ζ w) (zetaSimplexWeights K ζ) :=
    ((continuousOn_regBanditObjReal_pair hK hχ hno hζ.le).comp
      ((continuous_const (y := V')).prodMk continuous_id).continuousOn
      fun _ hw ↦ ⟨trivial, hw⟩).congr fun _ _ ↦ rfl
  obtain ⟨w, hw_mem, hw_max⟩ := (isCompact_zetaSimplexWeights hζ.le).exists_isMaxOn
    (zetaSimplexWeights_nonempty hK hζK) hcont_w
  refine ⟨w, hw_mem, fun u hu ↦ hw_max hu, fun u hu hge ↦ ?_⟩; by_contra hne
  have heq_val : regBanditObjReal V' q ζ u = regBanditObjReal V' q ζ w :=
    le_antisymm (hw_max hu) hge
  let D : (Fin (K + 1) → ℝ) → ℝ := fun v ↦
    Real.sqrt (chiSqDiv (nonNullMix (fun x ↦ Real.toNNReal (v x)) q) (q 0)).toReal
  have hD_pos : ∀ v ∈ zetaSimplexWeights K ζ, 0 < D v := fun v hv ↦
    Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀_pos (hc₀_le _ (isNonNullWeights_toNNReal hζ.le hv)))
  let m : ℝ := regBanditObjReal V' q ζ w
  have hm_pos : 0 < m := div_pos (regAltNumReal_pos hK hζ V' hw_mem) (hD_pos w hw_mem)
  have hNw : regAltNumReal ζ V' w = m * D w := by
    dsimp only [m, D]; rw [regBanditObjReal_def, div_mul_cancel₀ _ (hD_pos w hw_mem).ne']
  have hNu : regAltNumReal ζ V' u = m * D u := by
    dsimp only [m, D]; rw [← heq_val, regBanditObjReal_def, div_mul_cancel₀ _ (hD_pos u hu).ne']
  let mid : Fin (K + 1) → ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w
  have hmid_mem : mid ∈ zetaSimplexWeights K ζ :=
    convex_zetaSimplexWeights K ζ hu hw_mem (by norm_num) (by norm_num) (by norm_num)
  have hN_lt := (strictConcaveOn_regAltNumReal hζ V').2 hu hw_mem hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hD_le := (convexOn_sqrt_chiSqDiv_nonNullMix hK hχ hno hζ.le).2 hu hw_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hgt : m < regBanditObjReal V' q ζ mid := by
    rw [regBanditObjReal_def, lt_div_iff₀ (hD_pos mid hmid_mem)]
    calc m * D mid ≤ m * ((1 / 2 : ℝ) • D u + (1 / 2 : ℝ) • D w) :=
          mul_le_mul_of_nonneg_left hD_le hm_pos.le
      _ = (1 / 2 : ℝ) • regAltNumReal ζ V' u + (1 / 2 : ℝ) • regAltNumReal ζ V' w := by
          simp only [smul_eq_mul]; rw [hNu, hNw]; ring
      _ < regAltNumReal ζ V' mid := hN_lt
  exact not_lt_of_ge (hw_max hmid_mem) hgt

/-- Unique global maximizer `P̄^ζ_{𝒱'}` of the regularized C-tracking objective `(964)` over
`IsZetaWeights ζ`. -/
noncomputable def cTrackWeights {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (V' : GaussianBandit K) : Fin (K + 1) → ℝ≥0 :=
  fun x ↦ Real.toNNReal ((exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose x)

lemma cTrackWeights_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (V' : GaussianBandit K) :
    cTrackWeights q ζ hK hζ hζK hχ hno V' = fun x ↦ Real.toNNReal
      ((exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose x) := by rfl

private lemma cTrackWeights_coe_mem {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (V' : GaussianBandit K) :
    (fun x ↦ (cTrackWeights q ζ hK hζ hζK hχ hno V' x : ℝ)) =
      (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose :=
  funext fun x ↦ by
    rw [cTrackWeights_def]
    exact Real.coe_toNNReal _ (zetaSimplexWeights_nonneg hζ.le
      (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose_spec.1 x)

theorem cTrackWeights_isZetaWeights {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (V' : GaussianBandit K) :
    IsZetaWeights ζ (cTrackWeights q ζ hK hζ hζK hχ hno V') := by
  have hcoe := cTrackWeights_coe_mem q ζ hK hζ hζK hχ hno V'
  have hmem := (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose_spec.1
  refine ⟨⟨NNReal.coe_injective (by simpa using (congrFun hcoe 0).trans hmem.1),
    NNReal.coe_injective ?_⟩, fun x hx ↦ ?_⟩
  · rw [NNReal.coe_sum, NNReal.coe_one]
    exact (Finset.sum_congr rfl fun x _ ↦ congrFun hcoe x).trans hmem.2.2
  · rw [congrFun hcoe x]; exact hmem.2.1 x hx

theorem regBanditObj_le_cTrackWeights {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (V' : GaussianBandit K) {w : Fin (K + 1) → ℝ≥0} (hw : IsZetaWeights ζ w) :
    regBanditObj V' q ζ w ≤ regBanditObj V' q ζ (cTrackWeights q ζ hK hζ hζK hχ hno V') := by
  rw [← regBanditObjReal_coe, ← regBanditObjReal_coe, cTrackWeights_coe_mem q ζ hK hζ hζK hχ hno V']
  exact (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose_spec.2.1 _
    ⟨by simpa using congrArg NNReal.toReal hw.1.1, hw.2,
      by simpa using congrArg NNReal.toReal hw.1.2⟩

theorem cTrackWeights_unique {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (V' : GaussianBandit K) {w : Fin (K + 1) → ℝ≥0} (hw : IsZetaWeights ζ w)
    (hge : regBanditObj V' q ζ (cTrackWeights q ζ hK hζ hζK hχ hno V') ≤ regBanditObj V' q ζ w) :
    w = cTrackWeights q ζ hK hζ hζK hχ hno V' := by
  rw [← regBanditObjReal_coe, ← regBanditObjReal_coe,
    cTrackWeights_coe_mem q ζ hK hζ hζK hχ hno V'] at hge
  have heq := (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose_spec.2.2 _
    ⟨by simpa using congrArg NNReal.toReal hw.1.1, hw.2,
      by simpa using congrArg NNReal.toReal hw.1.2⟩ hge
  ext1 x; exact NNReal.coe_injective
    ((congrFun heq x).trans (congrFun (cTrackWeights_coe_mem q ζ hK hζ hζK hχ hno V').symm x))

/-- Global continuity of `V' ↦ cTrackWeights q ζ hK hζ hζK hχ hno V'` on `GaussianBandit K`. -/
theorem continuous_cTrackWeights {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) :
    Continuous (cTrackWeights q ζ hK hζ hζK hχ hno) := by
  let F : GaussianBandit K → Fin (K + 1) → ℝ :=
    fun V' x ↦ (cTrackWeights q ζ hK hζ hζK hχ hno V' x : ℝ)
  have hF_mem : ∀ V', F V' ∈ zetaSimplexWeights K ζ := fun V' ↦ by
    dsimp [F]; rw [cTrackWeights_coe_mem]
    exact (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V').choose_spec.1
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]; intro V₀; by_contra hnot
    rw [Metric.continuousAt_iff] at hnot; push Not at hnot; obtain ⟨ε, hε, hseq⟩ := hnot
    choose Vn hVn_dist hFn_ge using fun n : ℕ ↦ hseq (1 / ((n : ℝ) + 1)) (by positivity)
    have hVn_tend : Tendsto Vn atTop (𝓝 V₀) := by
      rw [Metric.tendsto_atTop]; intro r hr; obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
      refine ⟨N, fun n hn ↦ (hVn_dist n).trans ?_⟩
      have hNr : 1 / ((N : ℝ) + 1) < r := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        nlinarith [(div_lt_iff₀ hr).mp hN]
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hNr
    obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_zetaSimplexWeights hζ.le).tendsto_subseq fun n ↦ hF_mem (Vn n)
    let pairFn : GaussianBandit K × (Fin (K + 1) → ℝ) → ℝ := fun p ↦ regBanditObjReal p.1 q ζ p.2
    have hcont := continuousOn_regBanditObjReal_pair hK hχ hno hζ.le
    have hwStar_max : ∀ u ∈ zetaSimplexWeights K ζ,
        regBanditObjReal V₀ q ζ u ≤ regBanditObjReal V₀ q ζ wStar := fun u hu ↦ by
      have ht_lhs : Tendsto (fun k : ℕ ↦ pairFn (Vn (φ k), u)) atTop (𝓝 (pairFn (V₀, u))) :=
        (hcont.continuousWithinAt ⟨trivial, hu⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨(hVn_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun _ ↦ ⟨trivial, hu⟩⟩)
      have ht_rhs : Tendsto (fun k : ℕ ↦ pairFn (Vn (φ k), F (Vn (φ k)))) atTop
          (𝓝 (pairFn (V₀, wStar))) :=
        (hcont.continuousWithinAt ⟨trivial, hwStar_mem⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨(hVn_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tend,
            Eventually.of_forall fun k ↦ ⟨trivial, hF_mem (Vn (φ k))⟩⟩)
      refine le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall fun k ↦ ?_)
      dsimp [pairFn, F]; rw [cTrackWeights_coe_mem]
      exact (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK (Vn (φ k))).choose_spec.2.1 u hu
    have hwStar_eq : wStar = F V₀ := by
      dsimp [F]; rw [cTrackWeights_coe_mem]
      exact (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V₀).choose_spec.2.2 wStar
        hwStar_mem (hwStar_max _ (by rw [← cTrackWeights_coe_mem]; exact hF_mem V₀))
    rw [hwStar_eq] at hφ_tend
    obtain ⟨k, hk⟩ := ((tendsto_iff_dist_tendsto_zero.mp hφ_tend).eventually
      (Iio_mem_nhds hε)).exists
    exact not_le_of_gt hk (hFn_ge (φ k))
  rw [show cTrackWeights q ζ hK hζ hζK hχ hno = fun V' x ↦ Real.toNNReal (F V' x) from
    funext fun V' ↦ funext fun x ↦ by simp [F, Real.toNNReal_coe]]
  exact continuous_pi fun x ↦ continuous_real_toNNReal.comp ((continuous_apply x).comp hF_cont)

lemma continuous_cTrackWeights_coe {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (x : Fin (K + 1)) :
    Continuous fun V' : GaussianBandit K ↦ (cTrackWeights q ζ hK hζ hζK hχ hno V' x : ℝ) :=
  NNReal.continuous_coe.comp
    ((continuous_apply x).comp (continuous_cTrackWeights q ζ hK hζ hζK hχ hno))

/-- Regularization gap bound `regAltNum ζ V w - gaussianAltValue V w ≤ ζ * K` on
`UniqueBestArm V x₁` and `IsNonNullWeights w` (`0 ≤ ζ`). -/
theorem regAltNum_sub_gaussianAltValue_le {K : ℕ} {V : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) {ζ : ℝ} (hζ : 0 ≤ ζ) {w : Fin (K + 1) → ℝ≥0}
    (hw : IsNonNullWeights w) :
    regAltNum ζ V w - gaussianAltValue V w ≤ ζ * (K : ℝ) := by
  rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def,
    contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest w, add_sub_cancel_left]
  have hsum_le : ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), Real.sqrt (w x : ℝ) ≤ (K : ℝ) := by
    calc ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), Real.sqrt (w x : ℝ)
        ≤ ∑ _ ∈ Finset.univ.erase (0 : Fin (K + 1)), (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ Real.sqrt_le_one.mpr (by
            have h1 : ∑ y : Fin (K + 1), (w y : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw.2
            linarith [Finset.single_le_sum (fun y _ ↦ (w y).coe_nonneg) (Finset.mem_univ x)])
      _ = (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left hsum_le hζ

/-- `sup_{ζ → 0+}` rate approximation: for any `ε > 0`, choosing `ζ > 0` sufficiently small makes
`banditWeightRatio V q (cTrackWeights ... V)` within `ε` of `p2OptValue V q`. -/
theorem exists_zeta_banditWeightRatio_cTrackWeights_ge {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) {V : GaussianBandit K} {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ (K : ℝ) * ζ₀ ≤ 1 / 2 ∧
      ∀ (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2), ζ ≤ ζ₀ →
        p2OptValue V q - ε ≤ banditWeightRatio V q (cTrackWeights q ζ hK hζ hζK hχ hno V) := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hne_set : {r : ℝ | ∃ w : Fin (K + 1) → ℝ≥0,
      IsNonNullWeights w ∧ r = banditWeightRatio V q w}.Nonempty := by
    let w₁ : Fin (K + 1) → ℝ≥0 := fun x ↦ if x = ⟨1, by omega⟩ then 1 else 0
    exact ⟨banditWeightRatio V q w₁, w₁, ⟨by simp [w₁, Fin.ext_iff], by simp [w₁]⟩, rfl⟩
  obtain ⟨r₀, ⟨w₀, hw₀, rfl⟩, hr₀_gt⟩ :=
    exists_lt_of_lt_csSup hne_set (sub_lt_self (p2OptValue V q) (half_pos hε))
  let wZeta : ℝ → Fin (K + 1) → ℝ≥0 := fun ζ x ↦
    if x = 0 then 0 else Real.toNNReal ((1 - (K : ℝ) * ζ) * (w₀ x : ℝ) + ζ)
  have hwZeta_cont : Continuous wZeta := continuous_pi fun x ↦ by
    by_cases hx : x = 0
    · simp only [wZeta, hx, ↓reduceIte]; exact continuous_const
    · simp only [wZeta, hx, ↓reduceIte]
      exact continuous_real_toNNReal.comp
        (((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).add
          continuous_id)
  have hwZeta_zero : wZeta 0 = w₀ := by
    ext x; by_cases hx : x = 0 <;> simp [wZeta, hx, hw₀.1, Real.toNNReal_coe]
  let numFn : (Fin (K + 1) → ℝ≥0) → ℝ := fun w ↦ contAltValue V w
  let denFn : (Fin (K + 1) → ℝ≥0) → ℝ :=
    fun w ↦ Real.sqrt (chiSqDiv (nonNullMix w q) (q 0)).toReal
  have hnum_cont : Continuous numFn := (continuous_contAltValue.comp
    ((continuous_const (y := V)).prodMk continuous_id)).congr fun _ ↦ rfl
  have hden_cont : Continuous denFn :=
    (Real.continuous_sqrt.comp (continuous_toReal_chiSqDiv_nonNullMix hχ)).congr fun _ ↦ rfl
  have hden_w0 : 0 < denFn w₀ := Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀_pos (hc₀_le w₀ hw₀))
  have hcomp_cont : ContinuousAt (fun ζ : ℝ ↦ numFn (wZeta ζ) / denFn (wZeta ζ)) 0 :=
    (hnum_cont.comp hwZeta_cont).continuousAt.div (hden_cont.comp hwZeta_cont).continuousAt
      (by rw [hwZeta_zero]; exact hden_w0.ne')
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hcomp_cont (ε / 4) (by positivity)
  let ζ₀ : ℝ := min (1 / (2 * (K : ℝ))) (min (δ₁ / 2) ((ε / 4) * Real.sqrt c₀ / (K : ℝ)))
  refine ⟨ζ₀, lt_min (by positivity) (lt_min (half_pos hδ₁_pos) (by positivity)),
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hKpos.le).trans_eq (by field_simp [hKpos.ne']),
    fun ζ hζ hζK hζ_le ↦ ?_⟩
  have hwZ_valid : IsZetaWeights ζ (wZeta ζ) := by
    have h1K : 0 ≤ 1 - (K : ℝ) * ζ := by linarith
    have hcoe : ∀ x ≠ 0, (wZeta ζ x : ℝ) = (1 - (K : ℝ) * ζ) * (w₀ x : ℝ) + ζ := fun x hx ↦ by
      simp only [wZeta, hx, ↓reduceIte]
      exact Real.coe_toNNReal _ (add_nonneg (mul_nonneg h1K (w₀ x).coe_nonneg) hζ.le)
    refine ⟨⟨by simp [wZeta], NNReal.coe_injective ?_⟩, fun x hx ↦ ?_⟩
    · rw [NNReal.coe_sum, NNReal.coe_one,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1)))]
      have hsum0 : ∑ x ∈ Finset.univ.erase 0, (w₀ x : ℝ) = 1 := by
        have h1 : ∑ x : Fin (K + 1), (w₀ x : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw₀.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1))),
          show (w₀ 0 : ℝ) = 0 by simp [hw₀.1], zero_add] at h1; exact h1
      rw [show (wZeta ζ 0 : ℝ) = 0 by simp [wZeta], zero_add,
        Finset.sum_congr rfl fun x hx ↦ hcoe x (Finset.mem_erase.mp hx).1,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_one, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul]; ring
    · rw [hcoe x hx]; linarith [mul_nonneg h1K (w₀ x).coe_nonneg]
  have hratio_eq : ∀ w : Fin (K + 1) → ℝ≥0, banditWeightRatio V q w = numFn w / denFn w :=
    fun w ↦ by rw [banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ w),
      ← contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest w]
  have hclose : banditWeightRatio V q w₀ - ε / 4 ≤ banditWeightRatio V q (wZeta ζ) := by
    have hd : dist ζ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hζ]
      exact lt_of_le_of_lt (hζ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (half_lt_self hδ₁_pos)
    have hb := hδ₁_ball hd
    rw [hwZeta_zero, Real.dist_eq] at hb; rw [hratio_eq w₀, hratio_eq (wZeta ζ)]
    linarith [(abs_lt.mp hb).1]
  let wStar := cTrackWeights q ζ hK hζ hζK hχ hno V
  have hwStar_valid := cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V
  have hle1 : banditWeightRatio V q (wZeta ζ) ≤ regBanditObj V q ζ (wZeta ζ) := by
    rw [banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ (wZeta ζ)), regBanditObj_def]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def,
      contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest (wZeta ζ)]
    exact le_add_of_nonneg_right (mul_nonneg hζ.le (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  have hle2 := regBanditObj_le_cTrackWeights q ζ hK hζ hζK hχ hno V hwZ_valid
  have hle3 : regBanditObj V q ζ wStar ≤
      banditWeightRatio V q wStar + (ζ * (K : ℝ)) / Real.sqrt c₀ := by
    rw [regBanditObj_def, banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ wStar)]
    have hgap := regAltNum_sub_gaussianAltValue_le hbest hζ.le hwStar_valid.1
    have hden_ge : Real.sqrt c₀ ≤ denFn wStar := Real.sqrt_le_sqrt (hc₀_le wStar hwStar_valid.1)
    have hdiv1 : regAltNum ζ V wStar / denFn wStar ≤
        gaussianAltValue V wStar / denFn wStar + (ζ * (K : ℝ)) / denFn wStar := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hdiv2 : (ζ * (K : ℝ)) / denFn wStar ≤ (ζ * (K : ℝ)) / Real.sqrt c₀ :=
      div_le_div_of_nonneg_left (mul_nonneg hζ.le (Nat.cast_nonneg K))
        (Real.sqrt_pos.mpr hc₀_pos) hden_ge
    dsimp only [denFn] at hdiv1 hdiv2; linarith
  have hpen_le : (ζ * (K : ℝ)) / Real.sqrt c₀ ≤ ε / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hc₀_pos)]
    exact (mul_le_mul_of_nonneg_right (hζ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hKpos.le).trans_eq (div_mul_cancel₀ _ hKpos.ne')
  linarith [hr₀_gt, hclose, hle1, hle2, hle3, hpen_le]

/-- Clamping lower envelope `alphaLo δ = min (1 / 4) (1 / (L(δ) ℓ(δ)))` for C-tracking active-arm
rate. -/
noncomputable def alphaLo (δ : ℝ) : ℝ :=
  let L := max 1 |Real.log δ|
  let ell := 1 + max 0 (Real.log L)
  min (1 / 4) (1 / (L * ell))
lemma alphaLo_def (δ : ℝ) : alphaLo δ = min (1 / 4)
    (1 / (max 1 |Real.log δ| * (1 + max 0 (Real.log (max 1 |Real.log δ|))))) := by rfl

/-- Clamping upper envelope `alphaHi δ = min (1 / 2) (ℓ(δ) / L(δ))` for C-tracking active-arm
rate. -/
noncomputable def alphaHi (δ : ℝ) : ℝ :=
  let L := max 1 |Real.log δ|
  let ell := 1 + max 0 (Real.log L)
  min (1 / 2) (ell / L)
lemma alphaHi_def (δ : ℝ) : alphaHi δ =
    min (1 / 2) ((1 + max 0 (Real.log (max 1 |Real.log δ|))) / max 1 |Real.log δ|) := by rfl

lemma alphaLo_pos (δ : ℝ) : 0 < alphaLo δ := by
  rw [alphaLo_def]
  have hL : 0 < max 1 |Real.log δ| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hell : 0 < 1 + max 0 (Real.log (max 1 |Real.log δ|)) := by positivity
  exact lt_min (by positivity) (div_pos zero_lt_one (mul_pos hL hell))

lemma alphaLo_le_alphaHi (δ : ℝ) : alphaLo δ ≤ alphaHi δ := by
  rw [alphaLo_def, alphaHi_def]
  let L := max 1 |Real.log δ|; let ell := 1 + max 0 (Real.log L)
  have hL : 1 ≤ L := le_max_left _ _
  have hell : 1 ≤ ell := le_add_of_nonneg_right (le_max_left _ _)
  exact min_le_min (by norm_num) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (calc 1 * L ≤ ell * (L * 1) := by nlinarith
      _ ≤ ell * (L * ell) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hell (by positivity)) (by positivity)))

lemma alphaHi_le_half (δ : ℝ) : alphaHi δ ≤ 1 / 2 := min_le_left _ _

/-- Unclamped C-tracking active-arm probability formula `(969)` (with regularized numerator). -/
noncomputable def rawAlpha {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) : ℝ :=
  (2 * η / (chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V') q) (q 0)).toReal) *
    (regAltNum ζ V' (cTrackWeights q ζ hK hζ hζK hχ hno V') / |Real.log δ|)
lemma rawAlpha_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) : rawAlpha q ζ hK hζ hζK hχ hno η δ V' =
      (2 * η / (chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V') q) (q 0)).toReal) *
        (regAltNum ζ V' (cTrackWeights q ζ hK hζ hζK hχ hno V') / |Real.log δ|) := by rfl

/-- Clamped C-tracking active-arm mixing weight `α^ζ_{𝒱'} ∈ [alphaLo δ, alphaHi δ] ⊆ (0, 1 / 2]`,
repairing `(969)` globally across all `δ` and `𝒱'`. -/
noncomputable def cTrackAlpha {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) : ℝ≥0 :=
  Real.toNNReal (min (alphaHi δ) (max (alphaLo δ) (rawAlpha q ζ hK hζ hζK hχ hno η δ V')))

lemma cTrackAlpha_coe {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) : (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) =
      min (alphaHi δ) (max (alphaLo δ) (rawAlpha q ζ hK hζ hζK hχ hno η δ V')) :=
  Real.coe_toNNReal _ (le_min ((alphaLo_pos δ).le.trans (alphaLo_le_alphaHi δ))
    ((alphaLo_pos δ).le.trans (le_max_left _ _)))

lemma alphaLo_le_cTrackAlpha {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) :
    alphaLo δ ≤ (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) := by
  rw [cTrackAlpha_coe]; exact le_min (alphaLo_le_alphaHi δ) (le_max_left _ _)

lemma cTrackAlpha_le_alphaHi {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) :
    (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) ≤ alphaHi δ := by
  rw [cTrackAlpha_coe]; exact min_le_left _ _

lemma cTrackAlpha_le_half {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) :
    (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) ≤ 1 / 2 :=
  (cTrackAlpha_le_alphaHi q ζ hK hζ hζK hχ hno η δ V').trans (alphaHi_le_half δ)

lemma cTrackAlpha_pos {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) : 0 < cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' :=
  NNReal.coe_pos.mp (lt_of_lt_of_le (alphaLo_pos δ)
    (alphaLo_le_cTrackAlpha q ζ hK hζ hζK hχ hno η δ V'))

private lemma continuous_rawAlpha_scale {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) (η : ℝ) :
    Continuous fun V' : GaussianBandit K ↦
      (2 * η / (chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V') q) (q 0)).toReal) *
        regAltNum ζ V' (cTrackWeights q ζ hK hζ hζK hχ hno V') := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hw := continuous_cTrackWeights q ζ hK hζ hζK hχ hno
  have hchi := (continuous_toReal_chiSqDiv_nonNullMix hχ).comp hw
  have hchi_ne : ∀ V', (chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V') q)
      (q 0)).toReal ≠ 0 := fun V' ↦ (lt_of_lt_of_le hc₀_pos
    (hc₀_le _ (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V').1)).ne'
  have hcont_c : Continuous fun V' : GaussianBandit K ↦
      contAltValue V' (cTrackWeights q ζ hK hζ hζK hχ hno V') :=
    continuous_contAltValue.comp (continuous_id.prodMk hw)
  have hcont_s : Continuous fun V' : GaussianBandit K ↦
      ζ * ∑ x ∈ Finset.univ.erase 0,
        Real.sqrt (cTrackWeights q ζ hK hζ hζK hχ hno V' x : ℝ) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ ↦
      Real.continuous_sqrt.comp (continuous_cTrackWeights_coe q ζ hK hζ hζK hχ hno x))
  have hreg : Continuous fun V' ↦ regAltNum ζ V' (cTrackWeights q ζ hK hζ hζK hχ hno V') := by
    refine (hcont_c.add hcont_s).congr fun V' ↦ ?_
    rw [Pi.add_apply, regAltNum_def, regAltNumReal_def, contAltValue_def]
  exact (continuous_const.div hchi hchi_ne).mul hreg

/-- Global continuity of `V' ↦ (cTrackAlpha ... V' : ℝ)` on `GaussianBandit K`. -/
theorem continuous_cTrackAlpha {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) (η δ : ℝ) :
    Continuous fun V' : GaussianBandit K ↦ (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) := by
  have hraw : Continuous (rawAlpha q ζ hK hζ hζK hχ hno η δ) :=
    ((continuous_rawAlpha_scale q ζ hK hζ hζK hχ hno η).div_const |Real.log δ|).congr
      fun V' ↦ by rw [rawAlpha_def]; ring
  rw [show (fun V' ↦ (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ)) =
      fun V' ↦ min (alphaHi δ) (max (alphaLo δ) (rawAlpha q ζ hK hζ hζK hχ hno η δ V')) from
    funext (cTrackAlpha_coe q ζ hK hζ hζK hχ hno η δ)]
  exact continuous_const.min (continuous_const.max hraw)

/-- Near any bandit `V`, when `0 < η`, the clamping in `cTrackAlpha` is eventually inactive as
`δ → 0+`: `cTrackAlpha = rawAlpha` uniformly on an `infDist`-ball around `V`. -/
theorem cTrackAlpha_eq_rawAlpha_eventually {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η : ℝ} (hη : 0 < η) (V : GaussianBandit K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K, V.infDist V' ≤ r₀ →
      (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) =
        rawAlpha q ζ hK hζ hζK hχ hno η δ V' := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  let G : GaussianBandit K → ℝ := fun V' ↦
    (2 * η / (chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V') q) (q 0)).toReal) *
      regAltNum ζ V' (cTrackWeights q ζ hK hζ hζK hχ hno V')
  have hG_pos : 0 < G V := by
    have hw_mem : (fun x ↦ (cTrackWeights q ζ hK hζ hζK hχ hno V x : ℝ)) ∈
        zetaSimplexWeights K ζ := by
      rw [cTrackWeights_coe_mem]
      exact (exists_unique_max_regBanditObjReal hK hχ hno hζ hζK V).choose_spec.1
    exact mul_pos (div_pos (by positivity)
      (lt_of_lt_of_le hc₀_pos (hc₀_le _ (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V).1)))
      (regAltNumReal_pos hK hζ V hw_mem)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.continuousAt_iff.mp
    (continuous_rawAlpha_scale q ζ hK hζ hζK hχ hno η).continuousAt (G V / 2) (half_pos hG_pos)
  refine ⟨r₁ / 2, half_pos hr₁_pos, ?_⟩
  have htL : Tendsto (fun δ : ℝ ↦ -Real.log δ) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    htL.eventually (eventually_ge_atTop (max 4 (4 * G V))),
    (Real.tendsto_log_atTop.comp htL).eventually (eventually_ge_atTop (max (2 * G V) (2 / G V)))]
    with δ hδ01 hL_ge hlog_ge V' hdist
  have hlt_ball : dist V' V < r₁ := by
    rw [dist_gaussianBandit_eq_infDist, GaussianBandit.infDist_def,
      Finset.sup'_congr Finset.univ_nonempty rfl fun x _ ↦ abs_sub_comm _ _,
      ← GaussianBandit.infDist_def]
    exact lt_of_le_of_lt hdist (half_lt_self hr₁_pos)
  have hG_b := abs_lt.mp (by simpa [Real.dist_eq] using hr₁_ball hlt_ball)
  have habs_log : |Real.log δ| = -Real.log δ := abs_of_neg (Real.log_neg hδ01.1 hδ01.2)
  have hL_eq : max 1 |Real.log δ| = -Real.log δ :=
    by rw [habs_log]; exact max_eq_right (by linarith [le_max_left 4 (4 * G V)])
  let L := -Real.log δ
  have hL_pos : 0 < L := by linarith [le_max_left 4 (4 * G V)]
  have hell_ge : Real.log L ≤ 1 + max 0 (Real.log L) := by linarith [le_max_right 0 (Real.log L)]
  have hraw_eq : rawAlpha q ζ hK hζ hζK hχ hno η δ V' = G V' / L := by
    rw [rawAlpha_def, habs_log]; dsimp [G]; ring
  have hlo_le : alphaLo δ ≤ rawAlpha q ζ hK hζ hζK hχ hno η δ V' := by
    rw [alphaLo_def, hL_eq, hraw_eq]; refine (min_le_right _ _).trans ?_
    have h2G : 2 / G V ≤ 1 + max 0 (Real.log L) :=
      (le_max_right (2 * G V) (2 / G V)).trans (hlog_ge.trans hell_ge)
    have h1 : 1 / (1 + max 0 (Real.log L)) ≤ G V / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (div_pos two_pos hG_pos) h2G)]
      linarith [(div_le_iff₀ hG_pos).mp h2G]
    rw [show (1 : ℝ) / (-Real.log δ * (1 + max 0 (Real.log (-Real.log δ)))) =
        (1 / (1 + max 0 (Real.log L))) / L from by
      dsimp [L]; have h1p : 0 < 1 + max 0 (Real.log (-Real.log δ)) := by positivity
      field_simp [hL_pos.ne', h1p.ne']]
    exact div_le_div_of_nonneg_right (h1.trans (by linarith [hG_b.1])) hL_pos.le
  have hhi_ge : rawAlpha q ζ hK hζ hζK hχ hno η δ V' ≤ alphaHi δ := by
    rw [alphaHi_def, hL_eq, hraw_eq]; refine le_min ?_ (div_le_div_of_nonneg_right ?_ hL_pos.le)
    · rw [div_le_iff₀ hL_pos]; linarith [le_max_right 4 (4 * G V), hG_b.2]
    · exact (by linarith [hG_b.2] : G V' ≤ 2 * G V).trans
        ((le_max_left (2 * G V) (2 / G V)).trans (hlog_ge.trans hell_ge))
  rw [cTrackAlpha_coe, max_eq_right hlo_le, min_eq_right hhi_ge]

/-- Uniform `O(1 / |log δ|)` upper bound on `cTrackAlpha` across `{V' | V.infDist V' ≤ 1}` for
`0 < δ ≤ exp (-1)`. -/
theorem exists_cTrackAlpha_le_div_abs_log_of_infDist_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) (V : GaussianBandit K) :
    ∃ C_α : ℝ, 0 < C_α ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.exp (-1) →
      ∀ V' : GaussianBandit K, V.infDist V' ≤ 1 →
        (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) ≤ C_α / |Real.log δ| := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  let B : ℝ := V.infDist ⟨0, rfl⟩ + 1
  have hB_nn : 0 ≤ B := add_nonneg ((abs_nonneg _).trans (GaussianBandit.abs_sub_le_infDist _ _ 0))
    zero_le_one
  let C_α : ℝ := max 1 ((2 * |η| / c₀) * (B ^ 2 / 2 + 1))
  refine ⟨C_α, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {δ} hδ0 hδe V' hdist ↦ ?_⟩
  have hlog_le : Real.log δ ≤ -1 := (Real.log_le_iff_le_exp hδ0).mpr hδe
  have hL1 : 1 ≤ |Real.log δ| := by rw [abs_of_neg (by linarith)]; linarith
  have hlo : alphaLo δ ≤ C_α / |Real.log δ| := by
    rw [alphaLo_def, max_eq_right hL1]; refine (min_le_right _ _).trans ?_
    calc 1 / (|Real.log δ| * (1 + max 0 (Real.log |Real.log δ|)))
        ≤ 1 / (|Real.log δ| * 1) := one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_left _ _)) (by positivity))
      _ = 1 / |Real.log δ| := by rw [mul_one]
      _ ≤ C_α / |Real.log δ| := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hraw : rawAlpha q ζ hK hζ hζK hχ hno η δ V' ≤ C_α / |Real.log δ| := by
    let wStar := cTrackWeights q ζ hK hζ hζK hχ hno V'
    have hwStar := cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V'
    have hmean_le : ∀ x : Fin (K + 1), (V'.mean x) ^ 2 ≤ B ^ 2 := fun x ↦ by
      have h1 := abs_le.mp ((GaussianBandit.abs_sub_le_infDist V V' x).trans hdist)
      have h2 := GaussianBandit.abs_sub_le_infDist V ⟨0, rfl⟩ x
      rw [show (⟨0, rfl⟩ : GaussianBandit K).mean x = 0 from rfl, sub_zero] at h2
      have h2b := abs_le.mp h2
      have habs : |V'.mean x| ≤ B := by dsimp [B]; rw [abs_le]; constructor <;> linarith
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB_nn])
    have hcont_le : contAltValue V' wStar ≤ B ^ 2 / 2 := by
      refine (contAltValue_le_sum_sq_div_two V' wStar).trans ?_
      have hsum1 : ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), (wStar x : ℝ) ≤ 1 := by
        have hall : ∑ x : Fin (K + 1), (wStar x : ℝ) = 1 := by
          simpa using congrArg NNReal.toReal hwStar.1.2
        linarith [Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase (0 : Fin (K + 1)))
          fun x : Fin (K + 1) ↦ (wStar x).coe_nonneg]
      calc ∑ x ∈ Finset.univ.erase 0, (wStar x : ℝ) * (V'.mean x) ^ 2 / 2
          ≤ ∑ x ∈ Finset.univ.erase 0, (wStar x : ℝ) * (B ^ 2 / 2) := Finset.sum_le_sum fun x _ ↦ by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hmean_le x) (by norm_num)) (wStar x).coe_nonneg
        _ = (∑ x ∈ Finset.univ.erase 0, (wStar x : ℝ)) * (B ^ 2 / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (B ^ 2 / 2) := mul_le_mul_of_nonneg_right hsum1 (by positivity)
        _ = B ^ 2 / 2 := one_mul _
    have hreg_le : regAltNum ζ V' wStar ≤ B ^ 2 / 2 + 1 := by
      rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def]
      have hle_K :
          ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), Real.sqrt (wStar x : ℝ) ≤ (K : ℝ) :=
        calc ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), Real.sqrt (wStar x : ℝ)
            ≤ ∑ _ ∈ Finset.univ.erase (0 : Fin (K + 1)), (1 : ℝ) :=
              Finset.sum_le_sum fun x _ ↦ Real.sqrt_le_one.mpr (by
                have h1 : ∑ y : Fin (K + 1), (wStar y : ℝ) = 1 := by
                  simpa using congrArg NNReal.toReal hwStar.1.2
                linarith [Finset.single_le_sum (fun y _ ↦ (wStar y).coe_nonneg)
                  (Finset.mem_univ x)])
          _ = (K : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left hle_K hζ.le]
    have hreg_nn : 0 ≤ regAltNum ζ V' wStar := by
      rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def]
      exact add_nonneg (contAltValue_nonneg V' wStar)
        (mul_nonneg hζ.le (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
    rw [rawAlpha_def, show (2 * η / (chiSqDiv (nonNullMix wStar q) (q 0)).toReal) *
        (regAltNum ζ V' wStar / |Real.log δ|) =
      ((2 * η / (chiSqDiv (nonNullMix wStar q) (q 0)).toReal) * regAltNum ζ V' wStar) /
        |Real.log δ| from by ring]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg (Real.log δ))
    calc (2 * η / (chiSqDiv (nonNullMix wStar q) (q 0)).toReal) * regAltNum ζ V' wStar
        ≤ (2 * |η| / (chiSqDiv (nonNullMix wStar q) (q 0)).toReal) * regAltNum ζ V' wStar :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (by linarith [le_abs_self η]) ENNReal.toReal_nonneg) hreg_nn
      _ ≤ (2 * |η| / c₀) * (B ^ 2 / 2 + 1) := mul_le_mul
          (div_le_div_of_nonneg_left (by positivity) hc₀_pos (hc₀_le wStar hwStar.1))
          hreg_le hreg_nn (by positivity)
      _ ≤ C_α := le_max_right _ _
  rw [cTrackAlpha_coe]; exact (min_le_right _ _).trans (max_le hlo hraw)

/-- C-tracking action distribution `P^ζ_{𝒱'}` on `Fin (K + 1)` (`(974)–(977)`). -/
noncomputable def cTrackArmDist {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) : Measure (Fin (K + 1)) :=
  let α := cTrackAlpha q ζ hK hζ hζK hχ hno η δ V'
  let w := cTrackWeights q ζ hK hζ hζK hχ hno V'
  (1 - α) • Measure.dirac 0 + ∑ x : Fin (K + 1), (α * w x) • Measure.dirac x

lemma cTrackArmDist_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) : cTrackArmDist q ζ hK hζ hζK hχ hno η δ V' =
      (1 - cTrackAlpha q ζ hK hζ hζK hχ hno η δ V') • Measure.dirac 0 +
        ∑ x : Fin (K + 1), (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' *
          cTrackWeights q ζ hK hζ hζK hχ hno V' x) • Measure.dirac x := by rfl

lemma cTrackArmDist_real_singleton {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) (x : Fin (K + 1)) :
    (cTrackArmDist q ζ hK hζ hζK hχ hno η δ V').real {x} =
      if x = 0 then 1 - (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ)
      else (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) *
        (cTrackWeights q ζ hK hζ hζK hχ hno V' x : ℝ) := by
  let α := cTrackAlpha q ζ hK hζ hζK hχ hno η δ V'
  let w := cTrackWeights q ζ hK hζ hζK hχ hno V'
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp
    ((cTrackAlpha_le_half q ζ hK hζ hζK hχ hno η δ V').trans (by norm_num))
  have hw0 : w 0 = 0 := (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V').1.1
  have hval : (cTrackArmDist q ζ hK hζ hζK hχ hno η δ V') {x} =
      ((1 - α : ℝ≥0) : ℝ≥0∞) * (if x = 0 then 1 else 0) + ((α * w x : ℝ≥0) : ℝ≥0∞) := by
    rw [cTrackArmDist_def, add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x), FunLike.coe_sum, Finset.sum_apply]
    congr 1
    · simp [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]; rfl
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
          rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton x),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), mul_zero])
          fun hm ↦ absurd (Finset.mem_univ x) hm]
      rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton x)]; simp; rfl
  rw [Measure.real_def, hval, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (by
    split_ifs <;> simp)) ENNReal.coe_ne_top, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal]
  rcases eq_or_ne x 0 with rfl | hx <;> [simp [hw0, NNReal.coe_sub hα1]; simp [hx]] <;> rfl

instance instIsProbabilityMeasureCTrackArmDist {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) :
    IsProbabilityMeasure (cTrackArmDist q ζ hK hζ hζK hχ hno η δ V') := by
  refine ⟨?_⟩
  let α := cTrackAlpha q ζ hK hζ hζK hχ hno η δ V'
  let w := cTrackWeights q ζ hK hζ hζK hχ hno V'
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp
    ((cTrackAlpha_le_half q ζ hK hζ hζK hχ hno η δ V').trans (by norm_num))
  have hw1 : ∑ x : Fin (K + 1), w x = 1 :=
    (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V').1.2
  rw [cTrackArmDist_def, add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  norm_cast; rw [← Finset.mul_sum, hw1, mul_one, tsub_add_cancel_of_le hα1]

/-- Stopping threshold `Γ_t = K log (m² + m) + f⁻¹(δ)` (`(943)`), guarded by `0` at `m = 0`. -/
noncomputable def banditStopThreshold (K : ℕ) (δ : ℝ) (m : ℕ) : ℝ :=
  (K : ℝ) * (if m = 0 then 0 else Real.log ((m : ℝ) ^ 2 + (m : ℝ))) + bandThresholdInv K δ
lemma banditStopThreshold_def (K : ℕ) (δ : ℝ) (m : ℕ) : banditStopThreshold K δ m =
    (K : ℝ) * (if m = 0 then 0 else Real.log ((m : ℝ) ^ 2 + (m : ℝ))) +
      bandThresholdInv K δ := by rfl
lemma bandThresholdInv_le_banditStopThreshold (K : ℕ) (δ : ℝ) (m : ℕ) :
    bandThresholdInv K δ ≤ banditStopThreshold K δ m := by
  rw [banditStopThreshold_def]; refine le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg K) ?_)
  split_ifs with hm
  · exact le_rfl
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
    exact Real.log_nonneg (by nlinarith)

private noncomputable def cTrackCtrlKernel {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (r : ℕ) : Kernel (Iic r → Fin (K + 1) × ℝ) (Fin (K + 1)) where
  toFun h := cTrackArmDist q ζ hK hζ hζK hχ hno η δ (empBandit r h)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    rw [show (fun h ↦ cTrackArmDist q ζ hK hζ hζK hχ hno η δ (empBandit r h) s) =
        fun h ↦ ((1 - cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit r h) : ℝ≥0) : ℝ≥0∞) *
          Measure.dirac 0 s + ∑ x : Fin (K + 1),
            ((cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit r h) *
              cTrackWeights q ζ hK hζ hζK hχ hno (empBandit r h) x : ℝ≥0) : ℝ≥0∞) *
              Measure.dirac x s from funext fun h ↦ by
      rw [cTrackArmDist_def, add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply]
      simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul]]
    have hα_nn : Measurable fun h ↦ cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit r h) := by
      rw [show (fun h ↦ cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit r h)) =
          fun h ↦ Real.toNNReal (cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit r h) : ℝ) from
        funext fun h ↦ Real.toNNReal_coe.symm]
      exact (continuous_real_toNNReal.comp
        (continuous_cTrackAlpha q ζ hK hζ hζK hχ hno η δ)).measurable.comp
        (measurable_empBandit r)
    have hw_nn : ∀ x, Measurable fun h ↦
        cTrackWeights q ζ hK hζ hζK hχ hno (empBandit r h) x := fun x ↦
      ((continuous_apply x).comp (continuous_cTrackWeights q ζ hK hζ hζK hχ hno)).measurable.comp
        (measurable_empBandit r)
    exact ((measurable_coe_nnreal_ennreal.comp (measurable_const.sub hα_nn)).mul_const _).add
      (Finset.measurable_sum Finset.univ fun x _ ↦
        (measurable_coe_nnreal_ennreal.comp (hα_nn.mul (hw_nn x))).mul_const _)

private lemma measurable_cTrackStopRule {K : ℕ} (δ : ℝ) (r : ℕ) :
    Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦
      decide (banditStopThreshold K δ (empActivePulls r h) <
        contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0))) := by
  have h1 : Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦
      banditStopThreshold K δ (empActivePulls r h) :=
    (measurable_of_countable (banditStopThreshold K δ)).comp (measurable_empActivePulls r)
  have h2 := measurable_contAltValue_empBandit (K := K) r
  refine measurable_to_countable' fun b ↦ ?_; cases b
  · rw [show (fun h : Iic r → Fin (K + 1) × ℝ ↦
        decide (banditStopThreshold K δ (empActivePulls r h) <
          contAltValue (empBandit r h) fun x ↦ (empPulls x r h : ℝ≥0))) ⁻¹' {false} =
        {h | contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0)) ≤
          banditStopThreshold K δ (empActivePulls r h)} from by ext h; simp]
    exact measurableSet_le h2 h1
  · rw [show (fun h : Iic r → Fin (K + 1) × ℝ ↦
        decide (banditStopThreshold K δ (empActivePulls r h) <
          contAltValue (empBandit r h) fun x ↦ (empPulls x r h : ℝ≥0))) ⁻¹' {true} =
        {h | banditStopThreshold K δ (empActivePulls r h) <
          contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0))} from by ext h; simp]
    exact measurableSet_lt h1 h2

/-- Regularized C-tracking policy `π = (φ, ψ, decision)` for covert best-arm identification `(P2)`
(`(939)–(990)`). -/
noncomputable def cTrackPolicy {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) : Policy K ℝ (Fin (K + 1)) where
  initCtrl := cTrackArmDist q ζ hK hζ hζK hχ hno η δ ⟨0, rfl⟩
  initCtrl_isProb := inferInstance
  ctrlStep r := cTrackCtrlKernel q ζ hK hζ hζK hχ hno η δ r
  ctrlStep_isMarkov r := ⟨fun h ↦ by
    change IsProbabilityMeasure (cTrackArmDist q ζ hK hζ hζK hχ hno η δ (empBandit r h))
    infer_instance⟩
  stopRule r h := decide
    (banditStopThreshold K δ (empActivePulls r h) <
      contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0)))
  stopRule_measurable r := measurable_cTrackStopRule δ r
  decision r h := empBestArm (empBandit r h)
  decision_measurable r := measurable_empBestArm_empBandit r

@[simp] lemma cTrackPolicy_initCtrl {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) (η δ : ℝ) :
    (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).initCtrl =
      cTrackArmDist q ζ hK hζ hζK hχ hno η δ ⟨0, rfl⟩ := by rfl
@[simp] lemma cTrackPolicy_ctrlStep_apply {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).ctrlStep r h =
      cTrackArmDist q ζ hK hζ hζK hχ hno η δ (empBandit r h) := by rfl
@[simp] lemma cTrackPolicy_stopRule {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopRule r h =
      decide (banditStopThreshold K δ (empActivePulls r h) <
        contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0))) := by rfl
@[simp] lemma cTrackPolicy_decision {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).decision r h = empBestArm (empBandit r h) := by rfl

end RegularizedCTrackingPolicy

end Papers.arxiv_2311_12176
