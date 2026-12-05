module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.Defs
public import PaperLib.Probability.Gaussian.OrderStatComparison
public import PaperLib.Probability.Gaussian.PolyaKernel
import Papers.arxiv_2303_01088.IidLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Weakly Dependent Comparison Bounds for Gaussian Order Statistics

Formalizes Lemma 3.1 (together with a counterexample to the literal unguarded statement) and
the quantitative slice and block comparison bounds used to establish the weak-dependence crossing
limits in `Papers.«arxiv-2303.01088».WeakDependence`, for Ning and Tan, *"The asymptotic relation
between the first crossing point and the last exit time of Gaussian order statistics sequences"*
(`arXiv:2303.01088v1`). All results use only standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Lemma 3.1: Quantitative Gaussian Comparison and Literal Counterexample -/

/-- Repaired quantitative Gaussian comparison inequality for the `r`-th largest row order
statistics of two centered unit-variance Gaussian arrays with mutually independent columns and
uniformly bounded off-diagonal correlations `|cov| ≤ δ < 1`, under positive thresholds `u i > 0`.
Uses the explicit positive comparison constant `orderStatComparisonConst d r δ`. -/
theorem lemma_3_1
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {Y : Ω₁ → Fin n → Fin d → ℝ} {Z : Ω₂ → Fin n → Fin d → ℝ}
    (hY : HasGaussianLaw (fun ω (p : Fin n × Fin d) ↦ Y ω p.1 p.2) P₁)
    (hZ : HasGaussianLaw (fun ω (p : Fin n × Fin d) ↦ Z ω p.1 p.2) P₂)
    (hmeanY : ∀ i k, ∫ ω, Y ω i k ∂P₁ = 0)
    (hmeanZ : ∀ i k, ∫ ω, Z ω i k ∂P₂ = 0)
    (hvarY : ∀ i k, Var[fun ω ↦ Y ω i k; P₁] = 1)
    (hvarZ : ∀ i k, Var[fun ω ↦ Z ω i k; P₂] = 1)
    (hindepY : ∀ i j k l, k ≠ l → cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P₁] = 0)
    (hindepZ : ∀ i j k l, k ≠ l → cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P₂] = 0)
    {σ : Fin n → Fin n → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hσ : ∀ i j : Fin n, i < j → ∀ k : Fin d,
      max |cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]|
        |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁]| ≤ σ i j)
    (hσδ : ∀ i j : Fin n, i < j → σ i j ≤ δ)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    |P₁.real {ω | ∀ i : Fin n,
        TauCeti.orderStatistic ⟨d - r, by omega⟩ (Y ω i) ≤ u i} -
      P₂.real {ω | ∀ i : Fin n,
        TauCeti.orderStatistic ⟨d - r, by omega⟩ (Z ω i) ≤ u i}| ≤
      orderStatComparisonConst d r δ *
        ∑ k : Fin d, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁] -
            cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) := by
  let L : (Fin n × Fin d → ℝ) →L[ℝ] (Fin n → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin d ↦ ℝ) (i, k)
  exact orderStat_gaussian_comparison_le_of_hasGaussianLaw hr₁ hrd
    (hY.map_fun L) (hZ.map_fun L) hmeanY hmeanZ hvarY hvarZ
    hindepY hindepZ hδ0 hδ1 hσ hσδ hu

private theorem hasGaussianLaw_array_slice {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (t : Fin m → ℤ) :
    HasGaussianLaw (fun ω (p : Fin m × Fin d) ↦ X (t p.1) p.2 ω) P := by
  have hGproc : IsGaussianProcess (fun p : Fin m × Fin d ↦ X (t p.1) p.2) P :=
    hX.isGaussianProcess.comp_right (fun p : Fin m × Fin d ↦ (t p.1, p.2))
  have hGfin : HasGaussianLaw (fun ω (p : (Finset.univ : Finset (Fin m × Fin d))) ↦
      X (t p.1.1) p.1.2 ω) P :=
    hGproc.hasGaussianLaw Finset.univ
  let L : (↥(Finset.univ : Finset (Fin m × Fin d)) → ℝ) →L[ℝ] (Fin m × Fin d → ℝ) :=
    ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj ⟨p, Finset.mem_univ p⟩
  exact hGfin.map_fun L

/-- Counterexample to the literal statement of Lemma 3.1 when the positivity condition
`∀ i, 0 < u i` is omitted: for `n = 2`, `d = 2`, `r = 2`, with genuine centered unit-variance
jointly Gaussian arrays having independent columns, `σ_{0,1} = 1 / 2 < 1`, and thresholds
`u 0 = -1`, `u 1 = 1`, the literal right-hand side is strictly negative for every `K > 0` while
the left-hand side is nonnegative. -/
theorem lemma_3_1_literal_counterexample :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      (Y : Ω₁ → Fin 2 → Fin 2 → ℝ) (Z : Ω₂ → Fin 2 → Fin 2 → ℝ)
      (σ : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      HasGaussianLaw (fun ω (p : Fin 2 × Fin 2) ↦ Y ω p.1 p.2) P₁ ∧
      HasGaussianLaw (fun ω (p : Fin 2 × Fin 2) ↦ Z ω p.1 p.2) P₂ ∧
      (∀ i k, HasLaw (fun ω ↦ Y ω i k) (gaussianReal 0 1) P₁) ∧
      (∀ i k, HasLaw (fun ω ↦ Z ω i k) (gaussianReal 0 1) P₂) ∧
      (∀ i j k l, k ≠ l → cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P₁] = 0) ∧
      (∀ i j k l, k ≠ l → cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P₂] = 0) ∧
      (∀ i j : Fin 2, i < j →
        (∀ k l : Fin 2,
          max |cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P₂]|
            |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P₁]| ≤ σ i j) ∧
        (∀ k : Fin 2,
          max |cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]|
            |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁]| = σ i j) ∧
        σ i j < 1) ∧
      u 0 = -1 ∧ u 1 = 1 ∧
      ∀ K : ℝ, 0 < K →
        K * ∑ k : Fin 2, ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
          |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁] -
            cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]| / (u i * u j) ^ (2 - 1) *
            Real.exp (-(2 : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) <
          |P₁.real {ω | ∀ i : Fin 2,
              TauCeti.orderStatistic ⟨2 - 2, by omega⟩ (Y ω i) ≤ u i} -
            P₂.real {ω | ∀ i : Fin 2,
              TauCeti.orderStatistic ⟨2 - 2, by omega⟩ (Z ω i) ≤ u i}| := by
  have hK1 : IsCovarianceKernel (fun i j : ℤ ↦ triangularTent 2 (i - j).natAbs) :=
    isCovarianceKernel_triangularTent (by omega)
  have ht0 : triangularTent 2 0 = 1 := by simp
  obtain ⟨Ω₁, mΩ₁, P₁, X₁, hX₁⟩ := exists_isIndepCopyGaussianArray (d := 2) hK1 ht0
  obtain ⟨Ω₂, mΩ₂, P₂, X₂, hX₂⟩ := exists_iid_isIndepCopyGaussianArray 2
  let Y : Ω₁ → Fin 2 → Fin 2 → ℝ := fun ω i k ↦ X₁ (i : ℤ) k ω
  let Z : Ω₂ → Fin 2 → Fin 2 → ℝ := fun ω i k ↦ X₂ (i : ℤ) k ω
  let σ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let u : Fin 2 → ℝ := ![-1, 1]
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, Y, Z, σ, u, hX₁.isProb, hX₂.isProb,
    hasGaussianLaw_array_slice hX₁ (fun i : Fin 2 ↦ (i : ℤ)),
    hasGaussianLaw_array_slice hX₂ (fun i : Fin 2 ↦ (i : ℤ)),
    fun i k ↦ hX₁.hasLaw_eval (i : ℤ) k, fun i k ↦ hX₂.hasLaw_eval (i : ℤ) k,
    fun i j k l hkl ↦ by simp only [Y, hX₁.cov_eq, hkl, ↓reduceIte],
    fun i j k l hkl ↦ by simp only [Z, hX₂.cov_eq, hkl, ↓reduceIte],
    ?_, rfl, rfl, ?_⟩
  · intro i j hij
    have hij' : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rcases hij' with ⟨rfl, rfl⟩
    refine ⟨fun k l ↦ ?_, fun k ↦ ?_, by norm_num [σ]⟩
    · by_cases hkl : k = l
      · subst hkl
        have hcY : cov[fun ω ↦ Y ω 0 k, fun ω ↦ Y ω 1 k; P₁] = 1 / 2 := by
          simp [Y, hX₁.cov_eq, triangularTent_apply]; norm_num
        have hcZ : cov[fun ω ↦ Z ω 0 k, fun ω ↦ Z ω 1 k; P₂] = 0 := by
          simp [Z, hX₂.cov_eq]
        rw [hcY, hcZ]
        norm_num [σ]
      · simp [Y, Z, hX₁.cov_eq, hX₂.cov_eq, hkl, σ]
    · have hcY : cov[fun ω ↦ Y ω 0 k, fun ω ↦ Y ω 1 k; P₁] = 1 / 2 := by
        simp [Y, hX₁.cov_eq, triangularTent_apply]; norm_num
      have hcZ : cov[fun ω ↦ Z ω 0 k, fun ω ↦ Z ω 1 k; P₂] = 0 := by
        simp [Z, hX₂.cov_eq]
      rw [hcY, hcZ]
      norm_num [σ]
  · intro K hK
    have hcY : ∀ k : Fin 2, cov[fun ω ↦ Y ω 0 k, fun ω ↦ Y ω 1 k; P₁] = 1 / 2 := fun k ↦ by
      simp [Y, hX₁.cov_eq, triangularTent_apply]; norm_num
    have hcZ : ∀ k : Fin 2, cov[fun ω ↦ Z ω 0 k, fun ω ↦ Z ω 1 k; P₂] = 0 := fun k ↦ by
      simp [Z, hX₂.cov_eq]
    have hsum : ∑ k : Fin 2, ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁] -
          cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]| / (u i * u j) ^ (2 - 1) *
          Real.exp (-(2 : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) =
        -Real.exp (-(4 : ℝ) / 3) := by
      rw [Fin.sum_univ_two]
      have h0 : ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
          |cov[fun ω ↦ Y ω i 0, fun ω ↦ Y ω j 0; P₁] -
            cov[fun ω ↦ Z ω i 0, fun ω ↦ Z ω j 0; P₂]| / (u i * u j) ^ (2 - 1) *
            Real.exp (-(2 : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) =
          -(1 / 2) * Real.exp (-(4 : ℝ) / 3) := by
        rw [Fin.sum_univ_two]
        have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
        have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
        rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero, hcY 0, hcZ 0]
        simp only [u, σ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        norm_num
      have h1 : ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
          |cov[fun ω ↦ Y ω i 1, fun ω ↦ Y ω j 1; P₁] -
            cov[fun ω ↦ Z ω i 1, fun ω ↦ Z ω j 1; P₂]| / (u i * u j) ^ (2 - 1) *
            Real.exp (-(2 : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) =
          -(1 / 2) * Real.exp (-(4 : ℝ) / 3) := by
        rw [Fin.sum_univ_two]
        have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
        have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
        rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero, hcY 1, hcZ 1]
        simp only [u, σ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        norm_num
      rw [h0, h1]
      ring
    rw [hsum]
    have hneg : K * (-Real.exp (-(4 : ℝ) / 3)) < 0 := by
      have hexp : 0 < Real.exp (-(4 : ℝ) / 3) := Real.exp_pos _
      nlinarith
    exact hneg.trans_le (abs_nonneg _)

/-! ### 2. Slice Comparison and Infinite-Block Comparison Bounds -/

private theorem sum_filter_lt_le_comm {m : ℕ} {h : ℕ → ℕ → ℝ} (hh : ∀ a k, 0 ≤ h a k) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), h i.1 (j.1 - i.1) ≤
      ∑ k ∈ Finset.Ico 1 m, ∑ i : Fin m, h i.1 k := by
  have hrow : ∀ i : Fin m,
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), h i.1 (j.1 - i.1) ≤
        ∑ k ∈ Finset.Ico 1 m, h i.1 k := by
    intro i
    let f : Fin m → ℕ := fun j ↦ j.1 - i.1
    have hinj : Set.InjOn f ↑(Finset.univ.filter (fun j : Fin m ↦ i < j)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj₁ hj₂
      have h1 : i.1 < j₁.1 := hj₁
      have h2 : i.1 < j₂.1 := hj₂
      ext
      dsimp only [f] at heq
      omega
    have himg : (Finset.univ.filter (fun j : Fin m ↦ i < j)).image f ⊆ Finset.Ico 1 m := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
      have hjlt : j.1 < m := j.isLt
      dsimp only [f]
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_image (f := h i.1) (g := f) fun j₁ hj₁ j₂ hj₂ h' ↦ hinj hj₁ hj₂ h']
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun k _ _ ↦ hh i.1 k
  calc
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), h i.1 (j.1 - i.1)
        ≤ ∑ i : Fin m, ∑ k ∈ Finset.Ico 1 m, h i.1 k := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ k ∈ Finset.Ico 1 m, ∑ i : Fin m, h i.1 k := Finset.sum_comm

private theorem orderStatSeq_slice_comparison {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d r m : ℕ}
    {X : ℤ → Fin d → Ω₁ → ℝ} {ξ : ℤ → Fin d → Ω₂ → ℝ} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P₁ r_cov)
    (hξ : IsIndepCopyGaussianArray ξ P₂ (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ_cov : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ)
    (t : Fin m → ℤ) (ht : Function.Injective t) {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    |P₁.real {ω | ∀ i : Fin m, orderStatSeq hr₁ hrd X (t i) ω ≤ u i} -
      P₂.real {ω | ∀ i : Fin m, orderStatSeq hr₁ hrd ξ (t i) ω ≤ u i}| ≤
      orderStatComparisonConst d r δ * (d : ℝ) *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          |r_cov (t i - t j).natAbs| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
              (2 * (1 + |r_cov (t i - t j).natAbs|))) := by
  let Y : Ω₁ → Fin m → Fin d → ℝ := fun ω i k ↦ X (t i) k ω
  let Z : Ω₂ → Fin m → Fin d → ℝ := fun ω i k ↦ ξ (t i) k ω
  let σ : Fin m → Fin m → ℝ := fun i j ↦ |r_cov (t i - t j).natAbs|
  have hvarY : ∀ i k, Var[fun ω ↦ Y ω i k; P₁] = 1 := fun i k ↦ by
    rw [← covariance_self (hX.measurable (t i) k).aemeasurable, hX.cov_eq]
    simp [hX.corr_zero]
  have hvarZ : ∀ i k, Var[fun ω ↦ Z ω i k; P₂] = 1 := fun i k ↦ by
    rw [← covariance_self (hξ.measurable (t i) k).aemeasurable, hξ.cov_eq]
    simp
  have hcovY : ∀ i j k, cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁] =
      r_cov (t i - t j).natAbs := fun i j k ↦ by
    simpa [Y] using hX.cov_eq (t i) (t j) k k
  have hcovZ : ∀ i j k, i < j → cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂] = 0 :=
    fun i j k hij ↦ by
      have hne : t i ≠ t j := fun h ↦ hij.ne (ht h)
      have hpos : (t i - t j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
      simp [Z, hξ.cov_eq, hpos]
  have hcmp := lemma_3_1 hr₁ hrd
    (hasGaussianLaw_array_slice hX t) (hasGaussianLaw_array_slice hξ t)
    (fun i k ↦ hX.mean_zero (t i) k) (fun i k ↦ hξ.mean_zero (t i) k)
    hvarY hvarZ
    (fun i j k l hkl ↦ by simpa [Y, hkl] using hX.cov_eq (t i) (t j) k l)
    (fun i j k l hkl ↦ by simpa [Z, hkl] using hξ.cov_eq (t i) (t j) k l)
    hδ0 hδ1
    (fun i j hij k ↦ by
      rw [hcovZ i j k hij, hcovY i j k, abs_zero, max_eq_right (abs_nonneg _)])
    (fun i j hij ↦ by
      have hne : t i ≠ t j := fun h ↦ hij.ne (ht h)
      have hge1 : 1 ≤ (t i - t j).natAbs :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hδ_cov _ hge1)
    hu
  have hrew : (∑ k : Fin d, ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
      |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁] -
        cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]| / (u i * u j) ^ (r - 1) *
        Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j)))) =
      (d : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        |r_cov (t i - t j).natAbs| / (u i * u j) ^ (r - 1) *
          Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
            (2 * (1 + |r_cov (t i - t j).natAbs|))) := by
    have hcongr : ∀ k : Fin d,
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁] -
            cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j)))) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          |r_cov (t i - t j).natAbs| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
              (2 * (1 + |r_cov (t i - t j).natAbs|))) := fun k ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [hcovY i j k, hcovZ i j k hij, sub_zero]
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrew, ← mul_assoc] at hcmp
  simpa [Y, Z, orderStatSeq_def] using hcmp

/-- Event-intersection identity rewriting `-(u : EReal) ≤ firstCrossing β Y ω` for `0 < u`
as a countable intersection of upper bounds over negative time indices. -/
theorem firstCrossing_ge_eq_iInter {Ω : Type*} {β u : ℝ} (hu : 0 < u) (Y : ℤ → Ω → ℝ) :
    {ω | -(u : EReal) ≤ firstCrossing β Y ω} =
      ⋂ k : ℕ, {ω | Y (-((⌊u⌋₊ + 1 + k : ℕ) : ℤ)) ω ≤ β * ((⌊u⌋₊ + 1 + k : ℕ) : ℝ)} := by
  ext ω; simp only [Set.mem_ofPred_eq, firstCrossing_ge_iff, Set.mem_iInter]
  refine ⟨fun h k ↦ ?_, fun h i hi ↦ ?_⟩
  · have h1 := h (-((⌊u⌋₊ + 1 + k : ℕ) : ℤ)) (by push_cast; linarith [Nat.lt_floor_add_one u])
    rwa [show -β * ((-((⌊u⌋₊ + 1 + k : ℕ) : ℤ) : ℤ) : ℝ) = β * ((⌊u⌋₊ + 1 + k : ℕ) : ℝ) by
      push_cast; ring] at h1
  · have hi_neg : i < 0 := by exact_mod_cast lt_of_lt_of_le hi (neg_nonpos.mpr hu.le)
    have hi_eq : -(i.natAbs : ℤ) = i := by omega
    have hcast : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
    have h1 := h (i.natAbs - (⌊u⌋₊ + 1))
    rw [Nat.add_sub_of_le (Nat.succ_le_of_lt ((Nat.floor_lt hu.le).mpr (by linarith))), hi_eq] at h1
    rwa [show β * (i.natAbs : ℝ) = -β * (i : ℝ) by rw [← hcast]; ring] at h1

/-- Event-intersection identity rewriting `lastExit β Y ω ≤ (u : EReal)` for `0 < u`
as a countable intersection of upper bounds over positive time indices. -/
theorem lastExit_le_eq_iInter {Ω : Type*} {β u : ℝ} (hu : 0 < u) (Y : ℤ → Ω → ℝ) :
    {ω | lastExit β Y ω ≤ (u : EReal)} =
      ⋂ k : ℕ, {ω | Y ((⌊u⌋₊ + 1 + k : ℕ) : ℤ) ω ≤ β * ((⌊u⌋₊ + 1 + k : ℕ) : ℝ)} := by
  ext ω; simp only [Set.mem_ofPred_eq, lastExit_le_iff, Set.mem_iInter]
  exact ⟨fun h k ↦ h (⌊u⌋₊ + 1 + k) (by push_cast; linarith [Nat.lt_floor_add_one u]),
    fun h i hi ↦ by
      have h1 := h (i - (⌊u⌋₊ + 1))
      rwa [Nat.add_sub_of_le (Nat.succ_le_of_lt ((Nat.floor_lt hu.le).mpr hi))] at h1⟩

private theorem tendsto_probReal_iInter_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Set Ω} {S : Set Ω}
    (hFm : ∀ N, MeasurableSet (F N)) (hFa : Antitone F) (hFi : (⋂ N, F N) = S) :
    Tendsto (fun N ↦ P.real (F N)) atTop (𝓝 (P.real S)) := by
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun N ↦ (hFm N).nullMeasurableSet)
    hFa ⟨0, measure_ne_top P _⟩
  rw [hFi] at h1
  simpa only [Function.comp_def, measureReal_def] using
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp h1

private theorem block_comparison_sum_le
    {m r : ℕ} (hr₁ : 1 ≤ r) {r_cov : ℕ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ_cov : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ)
    {β : ℝ} (hβ : 0 < β) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (N : ℕ)
    {d_tail : ℝ} (hd_tail0 : 0 ≤ d_tail) (hd_tail_le : ∀ lag, N ≤ lag → |r_cov lag| ≤ d_tail)
    {s : ℕ → ℤ} (hs_diff : ∀ a b : ℕ, (s a - s b).natAbs = (a - b : ℤ).natAbs) :
    let u : Fin m → ℝ := fun i ↦ β * ((k₀ + i.1 : ℕ) : ℝ)
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
      |r_cov (s i.1 - s j.1).natAbs| / (u i * u j) ^ (r - 1) *
        Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
          (2 * (1 + |r_cov (s i.1 - s j.1).natAbs|))) ≤
      (N : ℝ) * ∑' k : ℕ, (((k₀ + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
          Real.exp (-((r : ℝ) / (1 + δ)) * (((k₀ + k : ℕ) : ℝ) * β) ^ 2) +
        d_tail * (∑' k : ℕ, (((k₀ + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
          Real.exp (-((r : ℝ) / (2 * (1 + d_tail))) * (((k₀ + k : ℕ) : ℝ) * β) ^ 2)) ^ 2 := by
  intro u
  let cδ : ℝ := (r : ℝ) / (1 + δ)
  let c_tail : ℝ := (r : ℝ) / (2 * (1 + d_tail))
  let f_head : ℕ → ℝ := fun a ↦ (((k₀ + a : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
    Real.exp (-cδ * (((k₀ + a : ℕ) : ℝ) * β) ^ 2)
  let f_tail : ℕ → ℝ := fun a ↦ (((k₀ + a : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
    Real.exp (-c_tail * (((k₀ + a : ℕ) : ℝ) * β) ^ 2)
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
  have hcδ_pos : 0 < cδ := by dsimp [cδ]; positivity
  have hctail_pos : 0 < c_tail := by dsimp [c_tail]; positivity
  have hsumm_head : Summable f_head := by
    have h := summable_pow_exp_step hβ hcδ_pos (Nat.cast_nonneg (2 * (r - 1))) (mul_pos hk₀_pos hβ)
    refine h.congr fun a ↦ ?_
    dsimp [f_head]; congr 1
    · congr 1; push_cast; ring
    · congr 2; push_cast; ring
  have hsumm_tail : Summable f_tail := by
    have h := summable_pow_exp_step hβ hctail_pos (Nat.cast_nonneg (r - 1)) (mul_pos hk₀_pos hβ)
    refine h.congr fun a ↦ ?_
    dsimp [f_tail]; congr 1
    · congr 1; push_cast; ring
    · congr 2; push_cast; ring
  have hu_pos : ∀ i : Fin m, 0 < u i := fun i ↦ by
    dsimp [u]; positivity
  have hterm : ∀ i : Fin m, ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
      |r_cov (s i.1 - s j.1).natAbs| / (u i * u j) ^ (r - 1) *
        Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
          (2 * (1 + |r_cov (s i.1 - s j.1).natAbs|))) ≤
        (if 1 ≤ j.1 - i.1 ∧ j.1 - i.1 < N then f_head i.1 else 0) +
          d_tail * (f_tail i.1 * f_tail j.1) := by
    intro i j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hlag_eq : (s i.1 - s j.1).natAbs = j.1 - i.1 := by
      rw [hs_diff i.1 j.1]
      have : (i.1 : ℤ) - (j.1 : ℤ) = -((j.1 - i.1 : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hlag_eq]
    have hlag1 : 1 ≤ j.1 - i.1 := by omega
    have hui_pos : 0 < u i := hu_pos i
    have huj_pos : 0 < u j := hu_pos j
    have hui_le : u i ≤ u j := by
      dsimp [u]; gcongr; exact hij.le
    by_cases hlt : j.1 - i.1 < N
    · simp only [hlag1, hlt, and_self, ↓reduceIte]
      have hrc : |r_cov (j.1 - i.1)| ≤ δ := hδ_cov _ hlag1
      have hrc1 : |r_cov (j.1 - i.1)| ≤ 1 := hrc.trans hδ1.le
      have hpow_ge : u i ^ (2 * (r - 1)) ≤ (u i * u j) ^ (r - 1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg (u i))
          (by rw [sq]; exact mul_le_mul_of_nonneg_left hui_le hui_pos.le) (r - 1)
      have hdiv_pow : |r_cov (j.1 - i.1)| / (u i * u j) ^ (r - 1) ≤
          (((k₀ + i.1 : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) := by
        have hp1 : 0 < u i ^ (2 * (r - 1)) := pow_pos hui_pos _
        have h1 : |r_cov (j.1 - i.1)| / (u i * u j) ^ (r - 1) ≤ 1 / u i ^ (2 * (r - 1)) :=
          div_le_div₀ (by positivity) hrc1 hp1 hpow_ge
        refine h1.trans_eq ?_
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hui_pos.le]
        congr 1; dsimp [u]; ring
      have hexp_le : Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
            (2 * (1 + |r_cov (j.1 - i.1)|))) ≤
          Real.exp (-cδ * (((k₀ + i.1 : ℕ) : ℝ) * β) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : 2 * u i ^ 2 ≤ u i ^ 2 + u j ^ 2 := by nlinarith
        have hden : 0 < 2 * (1 + |r_cov (j.1 - i.1)|) := by positivity
        have hden_le : 2 * (1 + |r_cov (j.1 - i.1)|) ≤ 2 * (1 + δ) := by linarith
        have hdiv : (2 * u i ^ 2) / (2 * (1 + δ)) ≤
            (u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|)) :=
          div_le_div₀ (by positivity) hsq hden hden_le
        have hrew1 : -(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|)) =
            -(r : ℝ) * ((u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|))) := by ring
        have hrew2 : -cδ * (((k₀ + i.1 : ℕ) : ℝ) * β) ^ 2 =
            -(r : ℝ) * ((2 * u i ^ 2) / (2 * (1 + δ))) := by
          dsimp [cδ, u]; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonpos_left hdiv (by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity])
      have hmain : |r_cov (j.1 - i.1)| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|))) ≤
          f_head i.1 :=
        mul_le_mul hdiv_pow hexp_le (Real.exp_nonneg _) (by positivity)
      exact hmain.trans (le_add_of_nonneg_right (by dsimp [f_tail]; positivity))
    · have hN : N ≤ j.1 - i.1 := Nat.le_of_not_lt hlt
      simp only [hlt, and_false, ↓reduceIte, zero_add]
      have hrc : |r_cov (j.1 - i.1)| ≤ d_tail := hd_tail_le _ hN
      have hpow_eq : (u i * u j) ^ (r - 1) = u i ^ (r - 1) * u j ^ (r - 1) := mul_pow _ _ _
      have hdiv_pow : |r_cov (j.1 - i.1)| / (u i * u j) ^ (r - 1) ≤
          d_tail * ((((k₀ + i.1 : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
            (((k₀ + j.1 : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ))) := by
        rw [hpow_eq, div_eq_mul_inv, mul_inv]
        refine mul_le_mul_of_nonneg_right hrc (by positivity) |>.trans_eq ?_
        congr 1; congr 1
        · rw [← Real.rpow_natCast, ← Real.rpow_neg hui_pos.le]; congr 1; dsimp [u]; ring
        · rw [← Real.rpow_natCast, ← Real.rpow_neg huj_pos.le]; congr 1; dsimp [u]; ring
      have hexp_le : Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
            (2 * (1 + |r_cov (j.1 - i.1)|))) ≤
          Real.exp (-c_tail * (((k₀ + i.1 : ℕ) : ℝ) * β) ^ 2) *
            Real.exp (-c_tail * (((k₀ + j.1 : ℕ) : ℝ) * β) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hden : 0 < 2 * (1 + |r_cov (j.1 - i.1)|) := by positivity
        have hden_le : 2 * (1 + |r_cov (j.1 - i.1)|) ≤ 2 * (1 + d_tail) := by linarith
        have hdiv : (u i ^ 2 + u j ^ 2) / (2 * (1 + d_tail)) ≤
            (u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|)) :=
          div_le_div_of_nonneg_left (by positivity) hden hden_le
        have hrew1 : -(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|)) =
            -(r : ℝ) * ((u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|))) := by ring
        have hrew2 : -c_tail * (((k₀ + i.1 : ℕ) : ℝ) * β) ^ 2 +
              -c_tail * (((k₀ + j.1 : ℕ) : ℝ) * β) ^ 2 =
            -(r : ℝ) * ((u i ^ 2 + u j ^ 2) / (2 * (1 + d_tail))) := by
          dsimp [c_tail, u]; field_simp [show (1 + d_tail : ℝ) ≠ 0 by linarith]; ring
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonpos_left hdiv (by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity])
      calc |r_cov (j.1 - i.1)| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + |r_cov (j.1 - i.1)|)))
          ≤ d_tail * ((((k₀ + i.1 : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
              (((k₀ + j.1 : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ))) *
              (Real.exp (-c_tail * (((k₀ + i.1 : ℕ) : ℝ) * β) ^ 2) *
                Real.exp (-c_tail * (((k₀ + j.1 : ℕ) : ℝ) * β) ^ 2)) :=
            mul_le_mul hdiv_pow hexp_le (Real.exp_nonneg _) (by positivity)
        _ = d_tail * (f_tail i.1 * f_tail j.1) := by dsimp [f_tail]; ring
  have hsum_split :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        |r_cov (s i.1 - s j.1).natAbs| / (u i * u j) ^ (r - 1) *
          Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) /
            (2 * (1 + |r_cov (s i.1 - s j.1).natAbs|))) ≤
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (if 1 ≤ j.1 - i.1 ∧ j.1 - i.1 < N then f_head i.1 else 0)) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          d_tail * (f_tail i.1 * f_tail j.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ hterm i j hj
  have hhead_le :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (if 1 ≤ j.1 - i.1 ∧ j.1 - i.1 < N then f_head i.1 else 0) ≤
      (N : ℝ) * ∑' k : ℕ, f_head k := by
    let hfun : ℕ → ℕ → ℝ := fun a k ↦ if 1 ≤ k ∧ k < N then f_head a else 0
    have hcomm := sum_filter_lt_le_comm (m := m) (h := hfun) fun a k ↦ by
      dsimp [hfun]; split_ifs
      · dsimp [f_head]; positivity
      · rfl
    refine hcomm.trans ?_
    have hrow_le : ∀ k ∈ Finset.Ico 1 m,
        ∑ i : Fin m, hfun i.1 k ≤ if k < N then ∑' a : ℕ, f_head a else 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      dsimp [hfun]
      by_cases hlt : k < N
      · simp only [hk1, hlt, and_self, ↓reduceIte]
        rw [Fin.sum_univ_eq_sum_range (fun a ↦ f_head a) m]
        exact hsumm_head.sum_le_tsum (Finset.range m) fun a _ ↦ by dsimp [f_head]; positivity
      · simp [hlt]
    refine (Finset.sum_le_sum hrow_le).trans ?_
    rw [← Finset.sum_filter]
    have hcard : ((Finset.Ico 1 m).filter (· < N)).card ≤ N := by
      refine (Finset.card_le_card fun k hk ↦ ?_).trans_eq (Finset.card_range N)
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (tsum_nonneg fun a ↦ by dsimp [f_head]; positivity)
  have htail_le :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        d_tail * (f_tail i.1 * f_tail j.1) ≤
      d_tail * (∑' k : ℕ, f_tail k) ^ 2 := by
    have h1 : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          d_tail * (f_tail i.1 * f_tail j.1) ≤
        ∑ i : Fin m, ∑ j : Fin m, d_tail * (f_tail i.1 * f_tail j.1) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ ↦ by dsimp [f_tail]; positivity
    have hprod : ∑ i : Fin m, ∑ j : Fin m, d_tail * (f_tail i.1 * f_tail j.1) =
        d_tail * (∑ i : Fin m, f_tail i.1) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    have hsum_tsum : ∑ i : Fin m, f_tail i.1 ≤ ∑' k : ℕ, f_tail k := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f_tail k) m]
      exact hsumm_tail.sum_le_tsum (Finset.range m) fun k _ ↦ by dsimp [f_tail]; positivity
    have hnn : 0 ≤ ∑ i : Fin m, f_tail i.1 :=
      Finset.sum_nonneg fun i _ ↦ by dsimp [f_tail]; positivity
    refine h1.trans (hprod.trans_le (mul_le_mul_of_nonneg_left ?_ hd_tail0))
    exact pow_le_pow_left₀ hnn hsum_tsum 2
  exact hsum_split.trans (add_le_add hhead_le htail_le)

/-- Marginal infinite-block Gaussian comparison bound comparing an order-statistics block event
against an i.i.d. reference array, splitting pair contributions at lag threshold `N`. -/
theorem weak_marginal_comparison_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d r : ℕ}
    {X : ℤ → Fin d → Ω₁ → ℝ} {ξ : ℤ → Fin d → Ω₂ → ℝ} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P₁ r_cov)
    (hξ : IsIndepCopyGaussianArray ξ P₂ (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ_cov : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ)
    {β ux : ℝ} (hβ : 0 < β) (_hux : 0 < ux) (s : ℕ → ℤ)
    (hs_inj : Function.Injective s)
    (hs_diff : ∀ a b : ℕ, (s a - s b).natAbs = (a - b : ℤ).natAbs)
    (N : ℕ) {d_tail : ℝ} (hd_tail0 : 0 ≤ d_tail)
    (hd_tail_le : ∀ lag, N ≤ lag → |r_cov lag| ≤ d_tail) :
    let kx := ⌊ux⌋₊ + 1
    let cδ := (r : ℝ) / (1 + δ)
    let c_tail := (r : ℝ) / (2 * (1 + d_tail))
    |P₁.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd X (s k) ω ≤ β * ((kx + k : ℕ) : ℝ)}) -
      P₂.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd ξ (s k) ω ≤ β * ((kx + k : ℕ) : ℝ)})| ≤
      orderStatComparisonConst d r δ * (d : ℝ) *
        ((N : ℝ) * ∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
            Real.exp (-cδ * (((kx + k : ℕ) : ℝ) * β) ^ 2) +
          d_tail * (∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
            Real.exp (-c_tail * (((kx + k : ℕ) : ℝ) * β) ^ 2)) ^ 2) := by
  intro kx cδ c_tail
  have : IsProbabilityMeasure P₁ := hX.isProb
  have : IsProbabilityMeasure P₂ := hξ.isProb
  let F₁ : ℕ → Set Ω₁ := fun m ↦
    ⋂ i : Fin m, {ω | orderStatSeq hr₁ hrd X (s i.1) ω ≤ β * ((kx + i.1 : ℕ) : ℝ)}
  let F₂ : ℕ → Set Ω₂ := fun m ↦
    ⋂ i : Fin m, {ω | orderStatSeq hr₁ hrd ξ (s i.1) ω ≤ β * ((kx + i.1 : ℕ) : ℝ)}
  have hF₁_lim : Tendsto (fun m ↦ P₁.real (F₁ m)) atTop
      (𝓝 (P₁.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd X (s k) ω ≤ β * ((kx + k : ℕ) : ℝ)}))) :=
    tendsto_probReal_iInter_antitone
      (fun m ↦ MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_orderStatSeq hr₁ hrd (hX.measurable (s i.1))) measurable_const)
      (fun m₁ m₂ hm ↦ Set.iInter_mono' fun (i : Fin m₁) ↦
        ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩, Set.Subset.rfl⟩)
      (by ext ω; simp only [Set.mem_iInter, F₁, Set.mem_ofPred_eq]
          exact ⟨fun h k ↦ h (k + 1) ⟨k, Nat.lt_succ_self k⟩, fun h m i ↦ h i.1⟩)
  have hF₂_lim : Tendsto (fun m ↦ P₂.real (F₂ m)) atTop
      (𝓝 (P₂.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd ξ (s k) ω ≤ β * ((kx + k : ℕ) : ℝ)}))) :=
    tendsto_probReal_iInter_antitone
      (fun m ↦ MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_orderStatSeq hr₁ hrd (hξ.measurable (s i.1))) measurable_const)
      (fun m₁ m₂ hm ↦ Set.iInter_mono' fun (i : Fin m₁) ↦
        ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩, Set.Subset.rfl⟩)
      (by ext ω; simp only [Set.mem_iInter, F₂, Set.mem_ofPred_eq]
          exact ⟨fun h k ↦ h (k + 1) ⟨k, Nat.lt_succ_self k⟩, fun h m i ↦ h i.1⟩)
  have hdiff_lim : Tendsto (fun m ↦ |P₁.real (F₁ m) - P₂.real (F₂ m)|) atTop
      (𝓝 |P₁.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd X (s k) ω ≤ β * ((kx + k : ℕ) : ℝ)}) -
        P₂.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd ξ (s k) ω ≤ β * ((kx + k : ℕ) : ℝ)})|) :=
    (hF₁_lim.sub hF₂_lim).abs
  refine le_of_tendsto hdiff_lim (Eventually.of_forall fun m ↦ ?_)
  let t : Fin m → ℤ := fun i ↦ s i.1
  let u : Fin m → ℝ := fun i ↦ β * ((kx + i.1 : ℕ) : ℝ)
  have ht_inj : Function.Injective t := fun i j h ↦ Fin.ext (hs_inj h)
  have hu_pos : ∀ i, 0 < u i := fun i ↦ by dsimp [u, kx]; positivity
  have hslice := orderStatSeq_slice_comparison hX hξ hr₁ hrd hδ0 hδ1 hδ_cov t ht_inj hu_pos
  have hset₁ : {ω | ∀ i : Fin m, orderStatSeq hr₁ hrd X (t i) ω ≤ u i} = F₁ m := by
    ext ω; simp [F₁, t, u]
  have hset₂ : {ω | ∀ i : Fin m, orderStatSeq hr₁ hrd ξ (t i) ω ≤ u i} = F₂ m := by
    ext ω; simp [F₂, t, u]
  rw [hset₁, hset₂] at hslice
  have hK_nn : 0 ≤ orderStatComparisonConst d r δ * (d : ℝ) :=
    mul_nonneg (orderStatComparisonConst_pos hr₁ hrd hδ0 hδ1).le (Nat.cast_nonneg d)
  exact hslice.trans (mul_le_mul_of_nonneg_left
    (block_comparison_sum_le hr₁ hδ0 hδ1 hδ_cov hβ kx (Nat.succ_pos _) N hd_tail0 hd_tail_le
      hs_diff) hK_nn)

/-- Joint infinite-block Gaussian comparison bound comparing the joint crossing-and-exit event
against an i.i.d. reference array, splitting within-block head/tail pairs at `N` and cross-block
pairs by `d_cross`. -/
theorem weak_joint_comparison_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d r : ℕ}
    {X : ℤ → Fin d → Ω₁ → ℝ} {ξ : ℤ → Fin d → Ω₂ → ℝ} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P₁ r_cov)
    (hξ : IsIndepCopyGaussianArray ξ P₂ (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ_cov : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ)
    {β ux uy : ℝ} (hβ : 0 < β) (hux : 0 < ux) (huy : 0 < uy)
    (N : ℕ) {d_tail d_cross : ℝ} (hd_tail0 : 0 ≤ d_tail) (hd_cross0 : 0 ≤ d_cross)
    (hd_tail_le : ∀ lag, N ≤ lag → |r_cov lag| ≤ d_tail)
    (hd_cross_le : ∀ lag, (⌊ux⌋₊ + 1) + (⌊uy⌋₊ + 1) ≤ lag → |r_cov lag| ≤ d_cross) :
    let kx := ⌊ux⌋₊ + 1
    let ky := ⌊uy⌋₊ + 1
    let cδ := (r : ℝ) / (1 + δ)
    let c_tail := (r : ℝ) / (2 * (1 + d_tail))
    let c_cross := (r : ℝ) / (2 * (1 + d_cross))
    |P₁.real {ω | -(ux : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd X) ω ∧
          lastExit β (orderStatSeq hr₁ hrd X) ω ≤ (uy : EReal)} -
      P₂.real {ω | -(ux : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd ξ) ω ∧
          lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (uy : EReal)}| ≤
      orderStatComparisonConst d r δ * (d : ℝ) *
        (((N : ℝ) * ∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
            Real.exp (-cδ * (((kx + k : ℕ) : ℝ) * β) ^ 2) +
          d_tail * (∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
            Real.exp (-c_tail * (((kx + k : ℕ) : ℝ) * β) ^ 2)) ^ 2) +
         ((N : ℝ) * ∑' k : ℕ, (((ky + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
            Real.exp (-cδ * (((ky + k : ℕ) : ℝ) * β) ^ 2) +
          d_tail * (∑' k : ℕ, (((ky + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
            Real.exp (-c_tail * (((ky + k : ℕ) : ℝ) * β) ^ 2)) ^ 2) +
         d_cross *
           (∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
             Real.exp (-c_cross * (((kx + k : ℕ) : ℝ) * β) ^ 2)) *
           (∑' k : ℕ, (((ky + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
             Real.exp (-c_cross * (((ky + k : ℕ) : ℝ) * β) ^ 2))) := by
  intro kx ky cδ c_tail c_cross
  have : IsProbabilityMeasure P₁ := hX.isProb
  have : IsProbabilityMeasure P₂ := hξ.isProb
  let sx : ℕ → ℤ := fun k ↦ -((kx + k : ℕ) : ℤ)
  let sy : ℕ → ℤ := fun k ↦ ((ky + k : ℕ) : ℤ)
  have hsx_diff : ∀ a b : ℕ, (sx a - sx b).natAbs = (a - b : ℤ).natAbs := fun a b ↦ by
    have heq : sx a - sx b = -((a : ℤ) - (b : ℤ)) := by dsimp [sx]; ring
    rw [heq, Int.natAbs_neg]
  have hsy_diff : ∀ a b : ℕ, (sy a - sy b).natAbs = (a - b : ℤ).natAbs := fun a b ↦ by
    have heq : sy a - sy b = (a : ℤ) - (b : ℤ) := by dsimp [sy]; ring
    rw [heq]
  let F₁ : ℕ → Set Ω₁ := fun m ↦
    (⋂ i : Fin m, {ω | orderStatSeq hr₁ hrd X (sx i.1) ω ≤ β * ((kx + i.1 : ℕ) : ℝ)}) ∩
      (⋂ j : Fin m, {ω | orderStatSeq hr₁ hrd X (sy j.1) ω ≤ β * ((ky + j.1 : ℕ) : ℝ)})
  let F₂ : ℕ → Set Ω₂ := fun m ↦
    (⋂ i : Fin m, {ω | orderStatSeq hr₁ hrd ξ (sx i.1) ω ≤ β * ((kx + i.1 : ℕ) : ℝ)}) ∩
      (⋂ j : Fin m, {ω | orderStatSeq hr₁ hrd ξ (sy j.1) ω ≤ β * ((ky + j.1 : ℕ) : ℝ)})
  have hS₁ : (⋂ m : ℕ, F₁ m) =
      {ω | -(ux : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd X) ω ∧
        lastExit β (orderStatSeq hr₁ hrd X) ω ≤ (uy : EReal)} := by
    rw [Set.ofPred_and, firstCrossing_ge_eq_iInter hux, lastExit_le_eq_iInter huy]
    ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, F₁, sx, sy, kx, ky, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun k ↦ (h (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩,
        fun k ↦ (h (k + 1)).2 ⟨k, Nat.lt_succ_self k⟩⟩,
      fun ⟨h1, h2⟩ m ↦ ⟨fun i ↦ h1 i.1, fun j ↦ h2 j.1⟩⟩
  have hS₂ : (⋂ m : ℕ, F₂ m) =
      {ω | -(ux : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd ξ) ω ∧
        lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (uy : EReal)} := by
    rw [Set.ofPred_and, firstCrossing_ge_eq_iInter hux, lastExit_le_eq_iInter huy]
    ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, F₂, sx, sy, kx, ky, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun k ↦ (h (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩,
        fun k ↦ (h (k + 1)).2 ⟨k, Nat.lt_succ_self k⟩⟩,
      fun ⟨h1, h2⟩ m ↦ ⟨fun i ↦ h1 i.1, fun j ↦ h2 j.1⟩⟩
  have hF₁_lim : Tendsto (fun m ↦ P₁.real (F₁ m)) atTop
      (𝓝 (P₁.real {ω | -(ux : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd X) ω ∧
        lastExit β (orderStatSeq hr₁ hrd X) ω ≤ (uy : EReal)})) :=
    tendsto_probReal_iInter_antitone
      (fun m ↦ (MeasurableSet.iInter fun (i : Fin m) ↦ measurableSet_le
          (measurable_orderStatSeq hr₁ hrd (hX.measurable (sx i.1))) measurable_const).inter
        (MeasurableSet.iInter fun (j : Fin m) ↦ measurableSet_le
          (measurable_orderStatSeq hr₁ hrd (hX.measurable (sy j.1))) measurable_const))
      (fun m₁ m₂ hm ↦ Set.inter_subset_inter
        (Set.iInter_mono' fun (i : Fin m₁) ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩, Set.Subset.rfl⟩)
        (Set.iInter_mono' fun (j : Fin m₁) ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩, Set.Subset.rfl⟩))
      hS₁
  have hF₂_lim : Tendsto (fun m ↦ P₂.real (F₂ m)) atTop
      (𝓝 (P₂.real {ω | -(ux : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd ξ) ω ∧
        lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (uy : EReal)})) :=
    tendsto_probReal_iInter_antitone
      (fun m ↦ (MeasurableSet.iInter fun (i : Fin m) ↦ measurableSet_le
          (measurable_orderStatSeq hr₁ hrd (hξ.measurable (sx i.1))) measurable_const).inter
        (MeasurableSet.iInter fun (j : Fin m) ↦ measurableSet_le
          (measurable_orderStatSeq hr₁ hrd (hξ.measurable (sy j.1))) measurable_const))
      (fun m₁ m₂ hm ↦ Set.inter_subset_inter
        (Set.iInter_mono' fun (i : Fin m₁) ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩, Set.Subset.rfl⟩)
        (Set.iInter_mono' fun (j : Fin m₁) ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩, Set.Subset.rfl⟩))
      hS₂
  refine le_of_tendsto (hF₁_lim.sub hF₂_lim).abs (Eventually.of_forall fun m ↦ ?_)
  let t : Fin (m + m) → ℤ := Fin.addCases (fun i ↦ sx i.1) (fun j ↦ sy j.1)
  let ux_fn : Fin m → ℝ := fun i ↦ β * ((kx + i.1 : ℕ) : ℝ)
  let uy_fn : Fin m → ℝ := fun j ↦ β * ((ky + j.1 : ℕ) : ℝ)
  let u : Fin (m + m) → ℝ := Fin.addCases ux_fn uy_fn
  have ht_inj : Function.Injective t := by
    intro p q hpq
    cases p using Fin.addCases with
    | left i =>
      cases q using Fin.addCases with
      | left i' =>
        simp only [t, Fin.addCases_left, sx] at hpq; congr 1; exact Fin.ext (by omega)
      | right j => simp only [t, Fin.addCases_left, Fin.addCases_right, sx, sy] at hpq; omega
    | right j =>
      cases q using Fin.addCases with
      | left i => simp only [t, Fin.addCases_left, Fin.addCases_right, sx, sy] at hpq; omega
      | right j' =>
        simp only [t, Fin.addCases_right, sy] at hpq; congr 1; exact Fin.ext (by omega)
  have hu_pos : ∀ p : Fin (m + m), 0 < u p := fun p ↦ by
    cases p using Fin.addCases with
    | left i => simp only [u, Fin.addCases_left, ux_fn]; positivity
    | right j => simp only [u, Fin.addCases_right, uy_fn]; positivity
  have hslice := orderStatSeq_slice_comparison hX hξ hr₁ hrd hδ0 hδ1 hδ_cov t ht_inj hu_pos
  have hset₁ : {ω | ∀ p : Fin (m + m), orderStatSeq hr₁ hrd X (t p) ω ≤ u p} = F₁ m := by
    ext ω; simp only [Set.mem_ofPred_eq, Fin.forall_fin_add, F₁, Set.mem_inter_iff, Set.mem_iInter,
      t, u, Fin.addCases_left, Fin.addCases_right, ux_fn, uy_fn]
  have hset₂ : {ω | ∀ p : Fin (m + m), orderStatSeq hr₁ hrd ξ (t p) ω ≤ u p} = F₂ m := by
    ext ω; simp only [Set.mem_ofPred_eq, Fin.forall_fin_add, F₂, Set.mem_inter_iff, Set.mem_iInter,
      t, u, Fin.addCases_left, Fin.addCases_right, ux_fn, uy_fn]
  rw [hset₁, hset₂] at hslice
  let G : Fin (m + m) → Fin (m + m) → ℝ := fun p q ↦
    |r_cov (t p - t q).natAbs| / (u p * u q) ^ (r - 1) *
      Real.exp (-(r : ℝ) * (u p ^ 2 + u q ^ 2) / (2 * (1 + |r_cov (t p - t q).natAbs|)))
  have hG_split : ∑ p : Fin (m + m), ∑ q ∈ Finset.univ.filter (fun q : Fin (m + m) ↦ p < q), G p q =
      (∑ i : Fin m, ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ i < i'),
        G (Fin.castAdd m i) (Fin.castAdd m i')) +
      (∑ j : Fin m, ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ j < j'),
        G (Fin.natAdd m j) (Fin.natAdd m j')) +
      (∑ i : Fin m, ∑ j : Fin m, G (Fin.castAdd m i) (Fin.natAdd m j)) := by
    have hfilt_eq : ∀ p : Fin (m + m),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (m + m) ↦ p < q), G p q =
          ∑ q : Fin (m + m), if p < q then G p q else 0 := fun p ↦ by rw [← Finset.sum_filter]
    simp_rw [hfilt_eq, Fin.sum_univ_add]
    have hrl_zero : ∀ j : Fin m, ∑ i' : Fin m,
        (if Fin.natAdd m j < Fin.castAdd m i' then
          G (Fin.natAdd m j) (Fin.castAdd m i') else 0) = 0 := fun j ↦
      Finset.sum_eq_zero fun i' _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [Fin.lt_def]; simp; omega)
    have hlr_true : ∀ i : Fin m, ∑ j : Fin m, (if Fin.castAdd m i < Fin.natAdd m j then
          G (Fin.castAdd m i) (Fin.natAdd m j) else 0) =
        ∑ j : Fin m, G (Fin.castAdd m i) (Fin.natAdd m j) := fun i ↦
      Finset.sum_congr rfl fun j _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Fin.lt_def]; simp; omega) h
    have hll_eq : ∀ i : Fin m, ∑ i' : Fin m, (if Fin.castAdd m i < Fin.castAdd m i' then
          G (Fin.castAdd m i) (Fin.castAdd m i') else 0) =
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ i < i'),
          G (Fin.castAdd m i) (Fin.castAdd m i') := fun i ↦ by
      rw [← Finset.sum_filter]; congr 1
    have hrr_eq : ∀ j : Fin m, ∑ j' : Fin m, (if Fin.natAdd m j < Fin.natAdd m j' then
          G (Fin.natAdd m j) (Fin.natAdd m j') else 0) =
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ j < j'),
          G (Fin.natAdd m j) (Fin.natAdd m j') := fun j ↦ by
      rw [← Finset.sum_filter]; congr 1; ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_natAdd,
        add_lt_add_iff_left]
    simp only [hrl_zero, hlr_true, hll_eq, hrr_eq, zero_add, Finset.sum_add_distrib]; ring
  have hll_le := block_comparison_sum_le (m := m) hr₁ hδ0 hδ1 hδ_cov hβ kx (Nat.succ_pos _) N
    hd_tail0 hd_tail_le hsx_diff
  have hrr_le := block_comparison_sum_le (m := m) hr₁ hδ0 hδ1 hδ_cov hβ ky (Nat.succ_pos _) N
    hd_tail0 hd_tail_le hsy_diff
  have hcross_le : ∑ i : Fin m, ∑ j : Fin m, G (Fin.castAdd m i) (Fin.natAdd m j) ≤
      d_cross *
        (∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
          Real.exp (-c_cross * (((kx + k : ℕ) : ℝ) * β) ^ 2)) *
        (∑' k : ℕ, (((ky + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
          Real.exp (-c_cross * (((ky + k : ℕ) : ℝ) * β) ^ 2)) := by
    let fx : ℕ → ℝ := fun a ↦ (((kx + a : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
      Real.exp (-c_cross * (((kx + a : ℕ) : ℝ) * β) ^ 2)
    let fy : ℕ → ℝ := fun b ↦ (((ky + b : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
      Real.exp (-c_cross * (((ky + b : ℕ) : ℝ) * β) ^ 2)
    have hc_cross_pos : 0 < c_cross := by dsimp [c_cross]; positivity
    have hsfx : Summable fx := (summable_pow_exp_step hβ hc_cross_pos
      (Nat.cast_nonneg (r - 1)) (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hβ)).congr
      fun a ↦ by
        dsimp [fx]
        rw [show ((kx : ℝ) * β + (a : ℝ) * β) = ((kx + a : ℕ) : ℝ) * β by push_cast; ring]
    have hsfy : Summable fy := (summable_pow_exp_step hβ hc_cross_pos
      (Nat.cast_nonneg (r - 1)) (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hβ)).congr
      fun b ↦ by
        dsimp [fy]
        rw [show ((ky : ℝ) * β + (b : ℝ) * β) = ((ky + b : ℕ) : ℝ) * β by push_cast; ring]
    have hterm_le : ∀ i j : Fin m,
        G (Fin.castAdd m i) (Fin.natAdd m j) ≤ d_cross * (fx i.1 * fy j.1) := fun i j ↦ by
      simp only [G, t, u, Fin.addCases_left, Fin.addCases_right]
      have hlag_ge : (⌊ux⌋₊ + 1) + (⌊uy⌋₊ + 1) ≤ (sx i.1 - sy j.1).natAbs := by
        dsimp [sx, sy, kx, ky]; omega
      have hrc : |r_cov (sx i.1 - sy j.1).natAbs| ≤ d_cross := hd_cross_le _ hlag_ge
      have hux_pos : 0 < ux_fn i := by dsimp [ux_fn, kx]; positivity
      have huy_pos : 0 < uy_fn j := by dsimp [uy_fn, ky]; positivity
      have hdiv_pow : |r_cov (sx i.1 - sy j.1).natAbs| / (ux_fn i * uy_fn j) ^ (r - 1) ≤
          d_cross * ((((kx + i.1 : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
            (((ky + j.1 : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ))) := by
        rw [mul_pow, div_eq_mul_inv, mul_inv]
        refine (mul_le_mul_of_nonneg_right hrc (by positivity)).trans_eq ?_
        congr 1; congr 1
        · rw [← Real.rpow_natCast, ← Real.rpow_neg hux_pos.le]; congr 1; dsimp [ux_fn]; ring
        · rw [← Real.rpow_natCast, ← Real.rpow_neg huy_pos.le]; congr 1; dsimp [uy_fn]; ring
      have hexp_le : Real.exp (-(r : ℝ) * (ux_fn i ^ 2 + uy_fn j ^ 2) /
            (2 * (1 + |r_cov (sx i.1 - sy j.1).natAbs|))) ≤
          Real.exp (-c_cross * (((kx + i.1 : ℕ) : ℝ) * β) ^ 2) *
            Real.exp (-c_cross * (((ky + j.1 : ℕ) : ℝ) * β) ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hden : 0 < 2 * (1 + |r_cov (sx i.1 - sy j.1).natAbs|) := by positivity
        have hdiv : (ux_fn i ^ 2 + uy_fn j ^ 2) / (2 * (1 + d_cross)) ≤
            (ux_fn i ^ 2 + uy_fn j ^ 2) / (2 * (1 + |r_cov (sx i.1 - sy j.1).natAbs|)) :=
          div_le_div_of_nonneg_left (by positivity) hden (by linarith)
        have hrew1 : -(r : ℝ) * (ux_fn i ^ 2 + uy_fn j ^ 2) /
              (2 * (1 + |r_cov (sx i.1 - sy j.1).natAbs|)) =
            -(r : ℝ) * ((ux_fn i ^ 2 + uy_fn j ^ 2) /
              (2 * (1 + |r_cov (sx i.1 - sy j.1).natAbs|))) := by ring
        have hrew2 : -c_cross * (((kx + i.1 : ℕ) : ℝ) * β) ^ 2 +
              -c_cross * (((ky + j.1 : ℕ) : ℝ) * β) ^ 2 =
            -(r : ℝ) * ((ux_fn i ^ 2 + uy_fn j ^ 2) / (2 * (1 + d_cross))) := by
          dsimp [c_cross, ux_fn, uy_fn]; field_simp [show (1 + d_cross : ℝ) ≠ 0 by linarith]; ring
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonpos_left hdiv (by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity])
      exact (mul_le_mul hdiv_pow hexp_le (Real.exp_nonneg _) (by positivity)).trans_eq
        (by dsimp [fx, fy]; ring)
    have hsum1 : ∑ i : Fin m, ∑ j : Fin m, G (Fin.castAdd m i) (Fin.natAdd m j) ≤
        d_cross * (∑ i : Fin m, fx i.1) * (∑ j : Fin m, fy j.1) := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j).trans_eq ?_
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    have hfx_le : ∑ i : Fin m, fx i.1 ≤ ∑' k : ℕ, fx k := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ fx k) m]
      exact hsfx.sum_le_tsum (Finset.range m) fun k _ ↦ by dsimp [fx]; positivity
    have hfy_le : ∑ j : Fin m, fy j.1 ≤ ∑' k : ℕ, fy k := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ fy k) m]
      exact hsfy.sum_le_tsum (Finset.range m) fun k _ ↦ by dsimp [fy]; positivity
    exact hsum1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfx_le hd_cross0) hfy_le
      (Finset.sum_nonneg fun j _ ↦ by dsimp [fy]; positivity)
      (mul_nonneg hd_cross0 (tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.exp_nonneg _))))
  have hK_nn : 0 ≤ orderStatComparisonConst d r δ * (d : ℝ) :=
    mul_nonneg (orderStatComparisonConst_pos hr₁ hrd hδ0 hδ1).le (Nat.cast_nonneg d)
  refine hslice.trans (mul_le_mul_of_nonneg_left ?_ hK_nn)
  change ∑ p : Fin (m + m), ∑ q ∈ Finset.univ.filter (fun q : Fin (m + m) ↦ p < q), G p q ≤ _
  rw [hG_split]
  refine (add_le_add (add_le_add ?_ ?_) hcross_le)
  · simpa only [G, t, u, Fin.addCases_left] using hll_le
  · simpa only [G, t, u, Fin.addCases_right] using hrr_le

end

end Papers.arxiv_2303_01088
