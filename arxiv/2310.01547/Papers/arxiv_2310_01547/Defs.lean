module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.CoinBetting.KrichevskyTrofimov
public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import PaperLib.Statistics.Sequential.UpperConfidenceBound
public import PaperLib.Statistics.Sequential.WaldIdentity

/-!
# Core Definitions for Betting Confidence Intervals and Sequences (arXiv:2310.01547, §2–§3, §5)

Formalizes the foundational objects from Shekhar and Ramdas (2023):
- Confidence interval validity (`IsConfidenceInterval`), width (`ciWidth`), and first-order
  asymptotic limiting width (`firstOrderWidth`, `gammaLe`, `gammaLt`, `gammaEq`).
- Classical fixed-sample CIs for bounded means on `[0, 1]`: Hoeffding, Bernstein, Maurer–Pontil
  empirical Bernstein (MP-EB), and Waudby-Smith–Ramdas predictable plug-in EB (PrPl-EB).
- Testing-by-betting CIs (`bettingWealth`, `bettingCI`), log-optimal betting fractions, regret
  (`bettingRegret`), no-regret strategies, and the uniform continuous mixture betting strategy
  (`mixtureBet`, `mixtureWealth`) together with its `log (n + 1)` regret bound.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory Filter Finset

namespace Papers.arxiv_2310_01547

/-! ### 1. Confidence sets, intervals, widths, and first-order limiting comparison -/

/-- Level-`(1 - α)` confidence set at sample size `n` in observation space `𝓧` and parameter
space `Θ`: a `σ(X_0, …, X_{n-1})`-measurable random set `C ω ⊆ Θ` containing `θ` with probability
at least `1 - α`. -/
def IsConfidenceSet {Ω 𝓧 Θ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧]
    (P : Measure Ω) (X : ℕ → Ω → 𝓧) (hX : ∀ k, Measurable (X k)) (n : ℕ)
    (C : Ω → Set Θ) (θ : Θ) (α : ℝ) : Prop :=
  (∀ m : Θ, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C ω}) ∧
    1 - α ≤ P.real {ω | θ ∈ C ω}

lemma isConfidenceSet_def {Ω 𝓧 Θ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧]
    (P : Measure Ω) (X : ℕ → Ω → 𝓧) (hX : ∀ k, Measurable (X k)) (n : ℕ)
    (C : Ω → Set Θ) (θ : Θ) (α : ℝ) :
    IsConfidenceSet P X hX n C θ α =
      ((∀ m : Θ, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C ω}) ∧
        1 - α ≤ P.real {ω | θ ∈ C ω}) := by rfl

lemma isConfidenceSet_iff {Ω 𝓧 Θ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} {hX : ∀ k, Measurable (X k)} {n : ℕ}
    {C : Ω → Set Θ} {θ : Θ} {α : ℝ} :
    IsConfidenceSet P X hX n C θ α ↔
      (∀ m : Θ, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C ω}) ∧
        1 - α ≤ P.real {ω | θ ∈ C ω} := by exact Iff.rfl

/-- Level-`(1 - α)` univariate confidence interval at sample size `n`: a `σ(X_0, …, X_{n-1})`-
measurable set `C ω ⊆ ℝ` containing the true mean `μ` with probability at least `1 - α`. -/
def IsConfidenceInterval {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)) (n : ℕ)
    (C : Ω → Set ℝ) (μ α : ℝ) : Prop :=
  IsConfidenceSet P X hX n C μ α

lemma isConfidenceInterval_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)) (n : ℕ)
    (C : Ω → Set ℝ) (μ α : ℝ) :
    IsConfidenceInterval P X hX n C μ α =
      ((∀ m : ℝ, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C ω}) ∧
        1 - α ≤ P.real {ω | μ ∈ C ω}) := by rfl

lemma isConfidenceInterval_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {hX : ∀ k, Measurable (X k)} {n : ℕ}
    {C : Ω → Set ℝ} {μ α : ℝ} :
    IsConfidenceInterval P X hX n C μ α ↔
      (∀ m : ℝ, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C ω}) ∧
        1 - α ≤ P.real {ω | μ ∈ C ω} := by exact Iff.rfl

/-- Width `|S| = inf { b - a : a ≤ b, S ⊆ [a, b] }` of a set `S ⊆ ℝ` (eq. (1)). -/
noncomputable def ciWidth (S : Set ℝ) : ℝ :=
  sInf {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ S ⊆ Set.Icc a b}

lemma ciWidth_def (S : Set ℝ) :
    ciWidth S = sInf {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ S ⊆ Set.Icc a b} := by rfl

lemma ciWidth_nonneg (S : Set ℝ) : 0 ≤ ciWidth S := by
  rw [ciWidth_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hab, hd, _⟩ ↦ hd ▸ sub_nonneg.mpr hab

lemma ciWidth_le_sub {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hS : S ⊆ Set.Icc a b) :
    ciWidth S ≤ b - a :=
  csInf_le ⟨0, fun _ ⟨_, _, huv, hd, _⟩ ↦ hd ▸ sub_nonneg.mpr huv⟩ ⟨a, b, hab, rfl, hS⟩

@[simp]
lemma ciWidth_empty : ciWidth (∅ : Set ℝ) = 0 :=
  le_antisymm ((ciWidth_le_sub le_rfl (Set.empty_subset _)).trans_eq (sub_self 0))
    (ciWidth_nonneg _)

@[simp]
lemma ciWidth_Icc {a b : ℝ} (hab : a ≤ b) : ciWidth (Set.Icc a b) = b - a := by
  refine le_antisymm (ciWidth_le_sub hab Set.Subset.rfl) ?_
  refine le_csInf ⟨b - a, a, b, hab, rfl, Set.Subset.rfl⟩ fun _ ⟨_, _, _, hd, huv⟩ ↦ ?_
  have ha := huv ⟨le_rfl, hab⟩
  have hb := huv ⟨hab, le_rfl⟩
  linarith [ha.1, hb.2]

/-- Monotonicity of `ciWidth` when the larger set `T` is bounded. -/
theorem ciWidth_mono_of_bdd {S T : Set ℝ} (hST : S ⊆ T)
    (hlo : BddBelow T) (hhi : BddAbove T) : ciWidth S ≤ ciWidth T := by
  obtain ⟨a, ha⟩ := hlo
  obtain ⟨b, hb⟩ := hhi
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · rw [Set.subset_empty_iff.mp hST]
  · have hab : a ≤ b := (ha ht₀).trans (hb ht₀)
    have hTne : {d : ℝ | ∃ u v : ℝ, u ≤ v ∧ d = v - u ∧ T ⊆ Set.Icc u v}.Nonempty :=
      ⟨b - a, a, b, hab, rfl, fun x hx ↦ ⟨ha hx, hb hx⟩⟩
    exact csInf_le_csInf ⟨0, fun _ ⟨_, _, huv, hd, _⟩ ↦ hd ▸ sub_nonneg.mpr huv⟩ hTne
      fun _ ⟨u, v, huv, hd, hSub⟩ ↦ ⟨u, v, huv, hd, hST.trans hSub⟩

theorem ciWidth_eq_sSup_sub_sInf {S : Set ℝ} (hne : S.Nonempty)
    (hlo : BddBelow S) (hhi : BddAbove S) : ciWidth S = sSup S - sInf S := by
  have hsub : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx ↦ ⟨csInf_le hlo hx, le_csSup hhi hx⟩
  have ⟨x₀, hx₀⟩ := hne
  have hle : sInf S ≤ sSup S := (csInf_le hlo hx₀).trans (le_csSup hhi hx₀)
  refine le_antisymm (ciWidth_le_sub hle hsub) ?_
  refine le_csInf ⟨sSup S - sInf S, sInf S, sSup S, hle, rfl, hsub⟩ ?_
  rintro d ⟨a, b, _, rfl, hab⟩
  exact sub_le_sub (csSup_le hne fun x hx ↦ (hab hx).2) (le_csInf hne fun x hx ↦ (hab hx).1)

lemma abs_sub_le_ciWidth {S : Set ℝ} (hlo : BddBelow S) (hhi : BddAbove S)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : |x - y| ≤ ciWidth S := by
  rw [ciWidth_eq_sSup_sub_sInf ⟨x, hx⟩ hlo hhi]
  have hx1 : sInf S ≤ x := csInf_le hlo hx
  have hx2 : x ≤ sSup S := le_csSup hhi hx
  have hy1 : sInf S ≤ y := csInf_le hlo hy
  have hy2 : y ≤ sSup S := le_csSup hhi hy
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- First-order limiting width `γ₁(ω) = limsup_{n → ∞} √n * w_n(ω)` in `EReal` (eq. (2)). -/
noncomputable def firstOrderWidth {Ω : Type*} (w : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  Filter.limsup (fun n : ℕ ↦ ((Real.sqrt n * w n ω : ℝ) : EReal)) Filter.atTop

lemma firstOrderWidth_def {Ω : Type*} (w : ℕ → Ω → ℝ) (ω : Ω) :
    firstOrderWidth w ω =
      Filter.limsup (fun n : ℕ ↦ ((Real.sqrt n * w n ω : ℝ) : EReal)) Filter.atTop := by rfl

/-- Almost-sure order `CIᵃ ≤_γ CIᵇ` defined by `γ₁ᵃ ≤ᵐ[P] γ₁ᵇ` (eq. (3)). -/
def gammaLe {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (w₁ w₂ : ℕ → Ω → ℝ) : Prop :=
  firstOrderWidth w₁ ≤ᵐ[P] firstOrderWidth w₂

lemma gammaLe_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (w₁ w₂ : ℕ → Ω → ℝ) :
    gammaLe P w₁ w₂ = (firstOrderWidth w₁ ≤ᵐ[P] firstOrderWidth w₂) := by rfl

/-- Strict almost-sure improvement `CIᵃ <_γ CIᵇ`. -/
def gammaLt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (w₁ w₂ : ℕ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, firstOrderWidth w₁ ω < firstOrderWidth w₂ ω

lemma gammaLt_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (w₁ w₂ : ℕ → Ω → ℝ) :
    gammaLt P w₁ w₂ = (∀ᵐ ω ∂P, firstOrderWidth w₁ ω < firstOrderWidth w₂ ω) := by rfl

/-- Almost-sure first-order equivalence `CIᵃ =_γ CIᵇ`. -/
def gammaEq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (w₁ w₂ : ℕ → Ω → ℝ) : Prop :=
  firstOrderWidth w₁ =ᵐ[P] firstOrderWidth w₂

lemma gammaEq_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (w₁ w₂ : ℕ → Ω → ℝ) :
    gammaEq P w₁ w₂ = (firstOrderWidth w₁ =ᵐ[P] firstOrderWidth w₂) := by rfl

/-! ### 2. Classical concentration CIs and PrPl-EB (Section 2.1) -/

/-- Sample mean `μ̂_n(ω) = (∑ i < n, X_i(ω)) / n` (with `μ̂_0 = 0`). -/
noncomputable def sampleMeanPrefix {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.empiricalSampleMean X n ω

lemma sampleMeanPrefix_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMeanPrefix X n ω = ProbabilityTheory.empiricalSampleMean X n ω := by rfl

@[simp]
lemma sampleMeanPrefix_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    sampleMeanPrefix X 0 ω = 0 :=
  ProbabilityTheory.empiricalSampleMean_zero X ω

lemma sampleMeanPrefix_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMeanPrefix X n ω = (∑ i ∈ Finset.range n, X i ω) / n :=
  ProbabilityTheory.empiricalSampleMean_apply X n ω

/-- Unbiased empirical variance `σ̂_n² = (∑_{i < n} (X_i - μ̂_n)²) / (n - 1)` (`n ≥ 2`). -/
noncomputable def empVarianceUnbiased {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.unbiasedSampleVariance (fun i : Fin n ↦ X i.1 ω)

lemma empVarianceUnbiased_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empVarianceUnbiased X n ω =
      ProbabilityTheory.unbiasedSampleVariance (fun i : Fin n ↦ X i.1 ω) := by rfl

lemma empVarianceUnbiased_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ empVarianceUnbiased X n ω :=
  ProbabilityTheory.unbiasedSampleVariance_nonneg _

/-- Plug-in empirical variance `(1/n) ∑_{i < n} (X_i - μ̂_n)²`. -/
noncomputable def empVariancePlugIn {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.sampleVariance (fun i : Fin n ↦ X i.1 ω)

lemma empVariancePlugIn_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empVariancePlugIn X n ω = ProbabilityTheory.sampleVariance (fun i : Fin n ↦ X i.1 ω) := by rfl

/-- Fan / exponential-Bernstein rate function `ψ_E(λ) = (-log(1 - λ) - λ) / 4` (eq. (8)). -/
noncomputable def psiE (lam : ℝ) : ℝ :=
  (-Real.log (1 - lam) - lam) / 4

lemma psiE_def (lam : ℝ) : psiE lam = (-Real.log (1 - lam) - lam) / 4 := by rfl

@[simp]
lemma psiE_zero : psiE 0 = 0 := by simp [psiE]

lemma psiE_nonneg {lam : ℝ} (hhi : lam < 1) : 0 ≤ psiE lam := by
  rw [psiE_def]
  have h1 : Real.log (1 - lam) ≤ -lam := by
    have := Real.log_le_sub_one_of_pos (sub_pos.mpr hhi)
    linarith
  linarith

/-- Predictable variance estimator `V_0 = 1/4`, `V_t = (1/t)(1/4 + ∑_{i < t} (X_i - μ̂_i)²)` for
`t ≥ 1`. -/
noncomputable def predVar {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 1 / 4
  else (1 / 4 + ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2) / t

lemma predVar_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    predVar X t ω =
      if t = 0 then 1 / 4
      else (1 / 4 + ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2) / t := by rfl

@[simp]
lemma predVar_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : predVar X 0 ω = 1 / 4 := by
  simp [predVar]

lemma predVar_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    predVar X (t + 1) ω =
      (1 / 4 + ∑ i ∈ Finset.range (t + 1), (X i ω - sampleMeanPrefix X i ω) ^ 2) / (t + 1) := by
  simp [predVar]

lemma predVar_pos {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : 0 < predVar X t ω := by
  unfold predVar
  split_ifs with ht
  · norm_num
  · refine div_pos (add_pos_of_pos_of_nonneg (by norm_num) ?_)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht))
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma one_div_four_mul_le_predVar {Ω : Type*} (X : ℕ → Ω → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    1 / (4 * (t : ℝ)) ≤ predVar X t ω := by
  have ht0 : t ≠ 0 := by omega
  simp only [predVar, ht0, ↓reduceIte]
  rw [div_eq_mul_inv]
  have h1 : 1 / 4 ≤ 1 / 4 + ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc 1 / (4 * (t : ℝ)) = (1 / 4) * (t : ℝ)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- PrPl-EB predictable betting fraction `λ_{t,n} = √(2 log(2/α) / (n V_t))` (0-indexed round `t`).
-/
noncomputable def prplBet {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (2 * Real.log (2 / α) / (n * predVar X t ω))

lemma prplBet_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n t : ℕ) (ω : Ω) :
    prplBet X α n t ω = Real.sqrt (2 * Real.log (2 / α) / (n * predVar X t ω)) := by rfl

lemma prplBet_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n t : ℕ) (ω : Ω) :
    0 ≤ prplBet X α n t ω :=
  Real.sqrt_nonneg _

/-- Truncated PrPl-EB betting fraction `min c (prplBet X α n t ω)` (`c ∈ (0, 1)`), ensuring
`1 + λ (X - m) ≥ 0` and `-log(1 - λ)` well-definedness at small `n` (Waudby-Smith & Ramdas 2023).
-/
noncomputable def prplBetTrunc {Ω : Type*} (X : ℕ → Ω → ℝ) (c α : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  min c (prplBet X α n t ω)

lemma prplBetTrunc_def {Ω : Type*} (X : ℕ → Ω → ℝ) (c α : ℝ) (n t : ℕ) (ω : Ω) :
    prplBetTrunc X c α n t ω = min c (prplBet X α n t ω) := by rfl

lemma prplBetTrunc_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) (α : ℝ) (n t : ℕ)
    (ω : Ω) : 0 ≤ prplBetTrunc X c α n t ω :=
  le_min hc (prplBet_nonneg X α n t ω)

lemma prplBetTrunc_le {Ω : Type*} (X : ℕ → Ω → ℝ) (c α : ℝ) (n t : ℕ) (ω : Ω) :
    prplBetTrunc X c α n t ω ≤ c :=
  min_le_left _ _

/-- Hoeffding CI width `w_n^(H) = 2 √(log(2/α) / (2n))` (eq. (5)). -/
noncomputable def hoeffdingWidth (α : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sqrt (Real.log (2 / α) / (2 * n))

lemma hoeffdingWidth_def (α : ℝ) (n : ℕ) :
    hoeffdingWidth α n = 2 * Real.sqrt (Real.log (2 / α) / (2 * n)) := by rfl

lemma hoeffdingWidth_nonneg (α : ℝ) (n : ℕ) : 0 ≤ hoeffdingWidth α n := by
  rw [hoeffdingWidth_def]; positivity

/-- Hoeffding CI `[μ̂_n - w_n^(H)/2, μ̂_n + w_n^(H)/2]`. -/
noncomputable def hoeffdingCI {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (sampleMeanPrefix X n ω - hoeffdingWidth α n / 2)
    (sampleMeanPrefix X n ω + hoeffdingWidth α n / 2)

lemma hoeffdingCI_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    hoeffdingCI X α n ω = Set.Icc (sampleMeanPrefix X n ω - hoeffdingWidth α n / 2)
      (sampleMeanPrefix X n ω + hoeffdingWidth α n / 2) := by rfl

lemma ciWidth_hoeffdingCI {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    ciWidth (hoeffdingCI X α n ω) = hoeffdingWidth α n := by
  rw [hoeffdingCI_def, ciWidth_Icc (by linarith [hoeffdingWidth_nonneg α n])]
  ring

/-- Bernstein CI width `w_n^(B) = 2σ √(2 log(2/α) / n) + 4 log(2/α) / (3n)` (eq. (6)). -/
noncomputable def bernsteinWidth (σ α : ℝ) (n : ℕ) : ℝ :=
  2 * σ * Real.sqrt (2 * Real.log (2 / α) / n) + 4 * Real.log (2 / α) / (3 * n)

lemma bernsteinWidth_def (σ α : ℝ) (n : ℕ) :
    bernsteinWidth σ α n =
      2 * σ * Real.sqrt (2 * Real.log (2 / α) / n) + 4 * Real.log (2 / α) / (3 * n) := by rfl

lemma bernsteinWidth_nonneg {σ α : ℝ} (hσ : 0 ≤ σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    0 ≤ bernsteinWidth σ α n := by
  rw [bernsteinWidth_def]
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  positivity

/-- Bernstein CI `[μ̂_n - w_n^(B)/2, μ̂_n + w_n^(B)/2]`. -/
noncomputable def bernsteinCI {Ω : Type*} (X : ℕ → Ω → ℝ) (σ α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (sampleMeanPrefix X n ω - bernsteinWidth σ α n / 2)
    (sampleMeanPrefix X n ω + bernsteinWidth σ α n / 2)

lemma bernsteinCI_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ α : ℝ) (n : ℕ) (ω : Ω) :
    bernsteinCI X σ α n ω = Set.Icc (sampleMeanPrefix X n ω - bernsteinWidth σ α n / 2)
      (sampleMeanPrefix X n ω + bernsteinWidth σ α n / 2) := by rfl

lemma ciWidth_bernsteinCI {Ω : Type*} (X : ℕ → Ω → ℝ) {σ α : ℝ} (hσ : 0 ≤ σ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (n : ℕ) (ω : Ω) : ciWidth (bernsteinCI X σ α n ω) = bernsteinWidth σ α n := by
  rw [bernsteinCI_def, ciWidth_Icc (by linarith [bernsteinWidth_nonneg hσ hα0 hα1 n])]
  ring

/-- Maurer–Pontil empirical Bernstein width `w_n^(MP-EB)` (eq. (7)). -/
noncomputable def mpebWidth {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * Real.sqrt (empVarianceUnbiased X n ω) * Real.sqrt (2 * Real.log (4 / α) / n) +
    14 * Real.log (4 / α) / (3 * ((n : ℝ) - 1))

lemma mpebWidth_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    mpebWidth X α n ω =
      2 * Real.sqrt (empVarianceUnbiased X n ω) * Real.sqrt (2 * Real.log (4 / α) / n) +
        14 * Real.log (4 / α) / (3 * ((n : ℝ) - 1)) := by rfl

lemma mpebWidth_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (ω : Ω) : 0 ≤ mpebWidth X α n ω := by
  rw [mpebWidth_def]
  have hlog : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  positivity

/-- Maurer–Pontil empirical Bernstein CI `[μ̂_n - w_n^(MP-EB)/2, μ̂_n + w_n^(MP-EB)/2]`. -/
noncomputable def mpebCI {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (sampleMeanPrefix X n ω - mpebWidth X α n ω / 2)
    (sampleMeanPrefix X n ω + mpebWidth X α n ω / 2)

lemma mpebCI_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    mpebCI X α n ω = Set.Icc (sampleMeanPrefix X n ω - mpebWidth X α n ω / 2)
      (sampleMeanPrefix X n ω + mpebWidth X α n ω / 2) := by rfl

lemma ciWidth_mpebCI {Ω : Type*} (X : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (ω : Ω) : ciWidth (mpebCI X α n ω) = mpebWidth X α n ω := by
  rw [mpebCI_def, ciWidth_Icc (by linarith [mpebWidth_nonneg X hα0 hα1 hn ω])]
  ring

/-- PrPl-EB weighted empirical mean `μ̃_n = (∑_{t < n} λ_{t,n} X_t) / (∑_{t < n} λ_{t,n})`
(eq. (10)). -/
noncomputable def prplMean {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range n, lam t ω * X t ω) / ∑ t ∈ Finset.range n, lam t ω

lemma prplMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prplMean X lam n ω =
      (∑ t ∈ Finset.range n, lam t ω * X t ω) / ∑ t ∈ Finset.range n, lam t ω := by rfl

/-- PrPl-EB CI width `w_n^(PrPl-EB)` (eq. (10)). -/
noncomputable def prplWidth {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (α : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
      psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) /
    ∑ t ∈ Finset.range n, lam t ω

lemma prplWidth_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    prplWidth X lam α n ω = 2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
        psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) /
      ∑ t ∈ Finset.range n, lam t ω := by rfl

lemma prplWidth_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hlam0 : ∀ t < n, ∀ ω, 0 ≤ lam t ω)
    (hlam1 : ∀ t < n, ∀ ω, lam t ω < 1) (ω : Ω) : 0 ≤ prplWidth X lam α n ω := by
  rw [prplWidth_def]
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hsum_lam : 0 ≤ ∑ t ∈ Finset.range n, lam t ω :=
    Finset.sum_nonneg fun t ht ↦ hlam0 t (Finset.mem_range.mp ht) ω
  have hsum_psi : 0 ≤ ∑ t ∈ Finset.range n,
      psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 := by
    refine Finset.sum_nonneg fun t ht ↦ mul_nonneg ?_ (sq_nonneg _)
    exact psiE_nonneg (hlam1 t (Finset.mem_range.mp ht) ω)
  positivity

/-- PrPl-EB CI `[μ̃_n - w_n^(PrPl-EB)/2, μ̃_n + w_n^(PrPl-EB)/2]`. -/
noncomputable def prplCI {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (α : ℝ)
    (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (prplMean X lam n ω - prplWidth X lam α n ω / 2)
    (prplMean X lam n ω + prplWidth X lam α n ω / 2)

lemma prplCI_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    prplCI X lam α n ω = Set.Icc (prplMean X lam n ω - prplWidth X lam α n ω / 2)
      (prplMean X lam n ω + prplWidth X lam α n ω / 2) := by rfl

lemma ciWidth_prplCI {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hlam0 : ∀ t < n, ∀ ω, 0 ≤ lam t ω)
    (hlam1 : ∀ t < n, ∀ ω, lam t ω < 1) (ω : Ω) :
    ciWidth (prplCI X lam α n ω) = prplWidth X lam α n ω := by
  rw [prplCI_def, ciWidth_Icc (by linarith [prplWidth_nonneg X lam hα0 hα1 hlam0 hlam1 ω])]
  ring

/-! ### 3. Testing-by-betting CIs, log-optimality, regret, and mixture betting (Section 2.2–2.3) -/

/-- Wealth process `W_n(m) = ∏_{t < n} (1 + λ_t(m) (X_t - m))` for betting fractions `lam`. -/
noncomputable def bettingWealth {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.bettingWealthProcess X (lam m) m n ω

lemma bettingWealth_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    bettingWealth X lam m n ω = ProbabilityTheory.bettingWealthProcess X (lam m) m n ω := by rfl

@[simp]
lemma bettingWealth_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    bettingWealth X lam m 0 ω = 1 := by
  simp [bettingWealth]

lemma bettingWealth_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    bettingWealth X lam m (n + 1) ω =
      bettingWealth X lam m n ω * (1 + lam m n ω * (X n ω - m)) :=
  ProbabilityTheory.bettingWealthProcess_succ X (lam m) m n ω

lemma bettingWealth_eq_prod {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    bettingWealth X lam m n ω = ∏ t ∈ Finset.range n, (1 + lam m t ω * (X t ω - m)) :=
  ProbabilityTheory.bettingWealthProcess_eq_prod X (lam m) m n ω

/-- Symmetric two-sided betting wealth `W_n(m) = (W_n^+(m) + W_n^-(m)) / 2` (eq. (15)). -/
noncomputable def symmBettingWealth {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (bettingWealth X (fun _ ↦ lam) m n ω +
    bettingWealth X (fun _ t ω' ↦ -lam t ω') m n ω) / 2

lemma symmBettingWealth_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    symmBettingWealth X lam m n ω = (bettingWealth X (fun _ ↦ lam) m n ω +
      bettingWealth X (fun _ t ω' ↦ -lam t ω') m n ω) / 2 := by rfl

/-- Betting CI `C_n^(bet) = {m ∈ [0, 1] : W_n(m) < 1 / α}` (Definition 1). -/
def bettingCI {Ω : Type*} (W : ℝ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  {m ∈ Set.Icc (0 : ℝ) 1 | W m n ω < 1 / α}

lemma bettingCI_def {Ω : Type*} (W : ℝ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    bettingCI W α n ω = {m ∈ Set.Icc (0 : ℝ) 1 | W m n ω < 1 / α} := by rfl

@[simp]
lemma mem_bettingCI_iff {Ω : Type*} {W : ℝ → ℕ → Ω → ℝ} {α : ℝ} {n : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ bettingCI W α n ω ↔ m ∈ Set.Icc (0 : ℝ) 1 ∧ W m n ω < 1 / α := by exact Iff.rfl

/-- Extended-real betting CI `C_n^(bet) = {m ∈ [0, 1] : W_n(m) < ENNReal.ofReal (1 / α)}`
guarding `[0, 1]` boundary points `m = 0, 1` via `ℝ≥0∞`. -/
def bettingCIExt {Ω : Type*} (W : ℝ → ℕ → Ω → ℝ≥0∞) (α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  {m ∈ Set.Icc (0 : ℝ) 1 | W m n ω < ENNReal.ofReal (1 / α)}

lemma bettingCIExt_def {Ω : Type*} (W : ℝ → ℕ → Ω → ℝ≥0∞) (α : ℝ) (n : ℕ) (ω : Ω) :
    bettingCIExt W α n ω = {m ∈ Set.Icc (0 : ℝ) 1 | W m n ω < ENNReal.ofReal (1 / α)} := by rfl

@[simp]
lemma mem_bettingCIExt_iff {Ω : Type*} {W : ℝ → ℕ → Ω → ℝ≥0∞} {α : ℝ} {n : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ bettingCIExt W α n ω ↔
      m ∈ Set.Icc (0 : ℝ) 1 ∧ W m n ω < ENNReal.ofReal (1 / α) := by exact Iff.rfl

/-- Regret `R_n(m) = sup_{λ ∈ [-1/(1-m), 1/m]} log(W_n^λ(m)) - log(W_n(m))` (eq. (17)), written
with `log (∏ ...)` so vanishing endpoint factors (`W_n^λ = 0`) never inflate the supremum via
`Real.log 0 = 0`. -/
noncomputable def bettingRegret {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
    Set.Icc (-(1 - m)⁻¹) m⁻¹) -
  Real.log (bettingWealth X lam m n ω)

lemma bettingRegret_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ) (m : ℝ) (n : ℕ)
    (ω : Ω) :
    bettingRegret X lam m n ω =
      sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) -
      Real.log (bettingWealth X lam m n ω) := by rfl

/-- A betting strategy is no-regret if for every `[0, 1]`-bounded sequence and every `m ∈ (0, 1)`
it selects feasible bets `λ_t(m) ∈ [-1/(1 - m), 1/m]` with positive wealth `0 < W_n(m)` and
satisfies `R_n(m) ≤ r n m` for a deterministic sequence `r n m = o(n)` (Section 2.2). -/
def IsNoRegret {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ) (r : ℕ → ℝ → ℝ) : Prop :=
  (∀ m ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto (fun n : ℕ ↦ r n m / n) Filter.atTop (nhds 0)) ∧
    ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ n ω, (∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ t < n, lam m t ω ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹) ∧
        0 < bettingWealth X lam m n ω ∧
        bettingRegret X lam m n ω ≤ r n m

lemma isNoRegret_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {lam : ℝ → ℕ → Ω → ℝ} {r : ℕ → ℝ → ℝ} :
    IsNoRegret X lam r ↔
      (∀ m ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun n : ℕ ↦ r n m / n) Filter.atTop (nhds 0)) ∧
        ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ n ω, (∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) →
          (∀ t < n, lam m t ω ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹) ∧
            0 < bettingWealth X lam m n ω ∧
            bettingRegret X lam m n ω ≤ r n m := by exact Iff.rfl

/-- Uniform continuous mixture betting wealth
`(∫_{-1/(1-m)}^{1/m} W_t^λ(m) dλ) / (1/(1-m) + 1/m)` for `m ∈ (0, 1)` (Definition 2). -/
noncomputable def mixtureWealth {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∫ l in (-(1 - m)⁻¹)..(m⁻¹), ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
    ((1 - m)⁻¹ + m⁻¹)

lemma mixtureWealth_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    mixtureWealth X m t ω =
      (∫ l in (-(1 - m)⁻¹)..(m⁻¹), ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
        ((1 - m)⁻¹ + m⁻¹) := by rfl

/-- Boundary-extended uniform continuous mixture wealth in `ℝ≥0∞`, coinciding with
`ENNReal.ofReal (mixtureWealth X m t ω)` on `(0, 1)` and with `coinWealth` at `m = 0` (`⊤`) and
`m = 1` (`⊥`). -/
noncomputable def mixtureWealthExt {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  if m = 0 then if ∀ i < t, X i ω = 0 then 1 else ⊤
  else if m = 1 then if ∀ i < t, X i ω = 1 then 1 else ⊤
  else ENNReal.ofReal (mixtureWealth X m t ω)

lemma mixtureWealthExt_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    mixtureWealthExt X m t ω =
      if m = 0 then if ∀ i < t, X i ω = 0 then 1 else ⊤
      else if m = 1 then if ∀ i < t, X i ω = 1 then 1 else ⊤
      else ENNReal.ofReal (mixtureWealth X m t ω) := by rfl

lemma mixtureWealthExt_of_mem_Ioo {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (t : ℕ) (ω : Ω) : mixtureWealthExt X m t ω = ENNReal.ofReal (mixtureWealth X m t ω) := by
  simp [mixtureWealthExt, hm.1.ne', hm.2.ne]

/-- Uniform continuous mixture bet `λ_t(m)` from the weighted average over `W_t^λ(m)`
(for 0-indexed round `t`, evaluated uniformly over `[-1/(1-m), 1/m]` so `W_0^λ = 1` telescopes from
`t = 0`). -/
noncomputable def mixtureBet {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∫ l in (-(1 - m)⁻¹)..(m⁻¹), l * ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
    ∫ l in (-(1 - m)⁻¹)..(m⁻¹), ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))

lemma mixtureBet_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    mixtureBet X m t ω =
      (∫ l in (-(1 - m)⁻¹)..(m⁻¹), l * ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
        ∫ l in (-(1 - m)⁻¹)..(m⁻¹), ∏ i ∈ Finset.range t, (1 + l * (X i ω - m)) := by rfl

/-- Literal `λ_0 = 0` variant of the continuous mixture bet (`newMain.tex:227`), included to
document the uniform-regret boundary discrepancy in `README.md`. -/
noncomputable def mixtureBetZeroInit {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 0 else mixtureBet X m t ω

lemma mixtureBetZeroInit_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    mixtureBetZeroInit X m t ω = if t = 0 then 0 else mixtureBet X m t ω := by rfl

lemma mixtureBetZeroInit_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    mixtureBetZeroInit X m 0 ω = 0 := by simp [mixtureBetZeroInit]

/-- Orabona–Jun (2021) regret-based confidence sequence (eq. (19)):
`C_n = {m ∈ [0, 1] : K_n^*(m) < exp(log(1/α) + r_n)}` via `coinOptimalWealth`. -/
noncomputable def orabonaJunCS {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) (α : ℝ)
    (n : ℕ) (ω : Ω) : Set ℝ :=
  {m ∈ Set.Icc (0 : ℝ) 1 |
    ProbabilityTheory.coinOptimalWealth m (1 - m) (fun t ↦ X t ω - m) n <
      ENNReal.ofReal (Real.exp (Real.log (1 / α) + r n))}

lemma orabonaJunCS_def {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    orabonaJunCS X r α n ω = {m ∈ Set.Icc (0 : ℝ) 1 |
      ProbabilityTheory.coinOptimalWealth m (1 - m) (fun t ↦ X t ω - m) n <
        ENNReal.ofReal (Real.exp (Real.log (1 / α) + r n))} := by rfl

end Papers.arxiv_2310_01547
