module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.MomentChance.MeanCovariance
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Topology.Sion

/-!
# Worst-Case Conditional Value-at-Risk and Stochastic Minimax Theorem

This module formalizes under standard Lean axioms the foundational definitions and results on
Conditional Value-at-Risk ($\mathrm{CVaR}$), distributionally robust worst-case $\mathrm{CVaR}$
over mean--covariance ambiguity sets, and the stochastic saddle-point minimax interchange:

1. **Convexity of mean--covariance ambiguity sets**: closure of
   `ChanceConstrained.meanCovAmbiguitySet` under finite and binary convex combinations of
   probability measures (`sum_smul_mem_meanCovAmbiguitySet`, `convex_meanCovAmbiguitySet`) and
   exact second-moment identity (`integral_norm_sq_of_mem_meanCovAmbiguitySet`).
2. **Conditional Value-at-Risk in `EReal` and `ℝ`**: extended-real Rockafellar--Uryasev objective
   `erealCvarObj`, infimum `erealCVaR`, and real projection `cvar`, proof that `erealCVaR P ε L ≠ ⊥`
   for every probability measure `P`, `ε ∈ (0, 1)`, and `AEMeasurable L P`, and exact bridges to
   `ProbabilityTheory.rockafellarUryasevObj` and `ProbabilityTheory.rvExpectedShortfall` on
   `L¹(P)`.
3. **Worst-case $\mathrm{CVaR}$, quadratic growth, and stochastic minimax**: extended-real
   supremum `erealWcCVaR`, real projection `wcCVaR`, quadratic growth predicate `HasQuadGrowth`
   with algebraic and quadratic-form closure, `L¹` integrability and boundedness across
   `ChanceConstrained.meanCovAmbiguitySet`, and the stochastic saddle-point minimax interchange
   (`erealWcCVaR_eq_iInf_iSup` for all measurable losses via Sion's minimax theorem and Cantor's
   compactness principle, and `wcCVaR_eq_sInf_sSup` under `HasQuadGrowth`).

## Main declarations

- `Papers.arxiv_2308_14265.sum_smul_mem_meanCovAmbiguitySet`,
  `Papers.arxiv_2308_14265.convex_meanCovAmbiguitySet`,
  `Papers.arxiv_2308_14265.integral_norm_sq_of_mem_meanCovAmbiguitySet`.
- `Papers.arxiv_2308_14265.erealCvarObj`, `Papers.arxiv_2308_14265.erealCVaR`,
  `Papers.arxiv_2308_14265.cvar`, `Papers.arxiv_2308_14265.erealCVaR_ne_bot`,
  `Papers.arxiv_2308_14265.erealCVaR_eq_coe_rvExpectedShortfall`,
  `Papers.arxiv_2308_14265.cvar_eq_rvExpectedShortfall`,
  `Papers.arxiv_2308_14265.isLeast_cvar`, `Papers.arxiv_2308_14265.cvar_eq_sInf`.
- `Papers.arxiv_2308_14265.erealWcCVaR`, `Papers.arxiv_2308_14265.wcCVaR`,
  `Papers.arxiv_2308_14265.HasQuadGrowth`,
  `Papers.arxiv_2308_14265.integrable_of_hasQuadGrowth`,
  `Papers.arxiv_2308_14265.wcCVaR_eq_sSup_cvar`,
  `Papers.arxiv_2308_14265.erealWcCVaR_eq_iInf_iSup_obj`,
  `Papers.arxiv_2308_14265.erealWcCVaR_eq_iInf_iSup`,
  `Papers.arxiv_2308_14265.wcCVaR_eq_sInf_sSup`.

## Source correspondence

In `2023arxiv.tex`:
- Section II-B (lines 107--136): ambiguity set $\mathcal{P}$, Definition II.1 (`\mathrm{CVaR}`),
  and Definition II.2 (`\mathrm{wcCVaR}` and stochastic saddle-point minimax interchange).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2308_14265

/-! ### Convexity and second moments on mean--covariance ambiguity sets -/

section MeanCovConvexity

private lemma memLp_finset_sum_ofReal_smul {α X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (s : Finset α) {w : α → ℝ} {P : α → Measure X} {f : X → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp f p (P i)) : MemLp f p (∑ i ∈ s, ENNReal.ofReal (w i) • P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact memLp_measure_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, memLp_add_measure]
    exact ⟨(hf a (Finset.mem_insert_self a t)).smul_measure ENNReal.ofReal_ne_top,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma integral_finset_sum_ofReal_smul {α X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset α) {w : α → ℝ}
    {P : α → Measure X} {f : X → E} (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, Integrable f (P i)) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • P i) = ∑ i ∈ s, w i • ∫ x, f x ∂(P i) := by
  rw [integral_finsetSum_measure (fun i hi ↦ (hf i hi).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i hi)]

/-- Finite convex combinations of measures in `ChanceConstrained.meanCovAmbiguitySet μ S` remain
in `ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem sum_smul_mem_meanCovAmbiguitySet {ι α : Type*} [Fintype ι] (s : Finset α) {w : α → ℝ}
    {P : α → Measure (EuclideanSpace ℝ ι)} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, P i ∈ ChanceConstrained.meanCovAmbiguitySet μ S) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • P i) ∈ ChanceConstrained.meanCovAmbiguitySet μ S := by
  let Q : Measure (EuclideanSpace ℝ ι) := ∑ i ∈ s, ENNReal.ofReal (w i) • P i
  have hprob : IsProbabilityMeasure Q := ⟨by
    dsimp only [Q]; rw [sum_apply]
    have huniv : ∀ i ∈ s, (ENNReal.ofReal (w i) • P i) univ = ENNReal.ofReal (w i) := fun i hi ↦ by
      have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp (hP i hi)).1
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [Finset.sum_congr rfl huniv, ← ENNReal.ofReal_sum_of_nonneg hw_nonneg, hw_sum,
      ENNReal.ofReal_one]⟩
  have hLp_i : ∀ i ∈ s, MemLp id 2 (P i) :=
    fun i hi ↦ (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp (hP i hi)).2.1
  have hLp : MemLp id 2 Q := memLp_finset_sum_ofReal_smul s hLp_i
  have hmean : (∫ ζ, ζ ∂Q) = μ := by
    change (∫ ζ, id ζ ∂Q) = μ
    rw [integral_finset_sum_ofReal_smul s hw_nonneg fun i hi ↦
      have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp (hP i hi)).1
      (hLp_i i hi).integrable one_le_two]
    have hi_mean : ∀ i ∈ s, w i • (∫ ζ, id ζ ∂P i) = w i • μ := fun i hi ↦ by
      change w i • (∫ ζ, ζ ∂P i) = w i • μ
      rw [(ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp (hP i hi)).2.2.1]
    rw [Finset.sum_congr rfl hi_mean, ← Finset.sum_smul, hw_sum, one_smul]
  refine ChanceConstrained.mem_meanCovAmbiguitySet_iff.mpr ⟨hprob, hLp, hmean, ?_⟩
  ext j k; rw [TauCeti.covMatrix_apply, covariance]
  have hcoord_Q : ∀ l : ι, (∫ ζ : EuclideanSpace ℝ ι, ζ.ofLp l ∂Q) = μ.ofLp l := fun l ↦ by
    simpa [hmean] using
      (EuclideanSpace.proj (𝕜 := ℝ) l).integral_comp_comm (hLp.integrable one_le_two)
  rw [hcoord_Q j, hcoord_Q k]
  have hprod_int : ∀ i ∈ s,
      Integrable (fun ζ : EuclideanSpace ℝ ι ↦ (ζ.ofLp j - μ.ofLp j) * (ζ.ofLp k - μ.ofLp k))
        (P i) := fun i hi ↦ by
    have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp (hP i hi)).1
    exact (((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hLp_i i hi)).sub
      (memLp_const _)).integrable_mul
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (hLp_i i hi)).sub (memLp_const _))
  rw [integral_finset_sum_ofReal_smul s hw_nonneg hprod_int]
  have hi_cov : ∀ i ∈ s,
      w i • (∫ ζ : EuclideanSpace ℝ ι, (ζ.ofLp j - μ.ofLp j) * (ζ.ofLp k - μ.ofLp k) ∂P i) =
        w i * S j k := fun i hi ↦ by
    rcases ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp (hP i hi) with ⟨_, hLpi, hmi, hSi⟩
    have hcoord_i : ∀ l : ι, (∫ ζ : EuclideanSpace ℝ ι, ζ.ofLp l ∂P i) = μ.ofLp l := fun l ↦ by
      simpa [hmi] using
        (EuclideanSpace.proj (𝕜 := ℝ) l).integral_comp_comm (hLpi.integrable one_le_two)
    rw [← hSi, TauCeti.covMatrix_apply, covariance, hcoord_i j, hcoord_i k, smul_eq_mul]
  rw [Finset.sum_congr rfl hi_cov, ← Finset.sum_mul, hw_sum, one_mul]

/-- Binary convex combinations of measures in `ChanceConstrained.meanCovAmbiguitySet μ S` remain in
`ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem convex_meanCovAmbiguitySet {ι : Type*} [Fintype ι] {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P₁ P₂ : Measure (EuclideanSpace ℝ ι)}
    (hP₁ : P₁ ∈ ChanceConstrained.meanCovAmbiguitySet μ S)
    (hP₂ : P₂ ∈ ChanceConstrained.meanCovAmbiguitySet μ S) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂ ∈ ChanceConstrained.meanCovAmbiguitySet μ S := by
  simpa [Fin.sum_univ_two] using sum_smul_mem_meanCovAmbiguitySet (s := Finset.univ)
    (w := ![a, b]) (P := ![P₁, P₂]) (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_two, hab]) (fun i _ ↦ by fin_cases i <;> assumption)

/-- Every measure `P ∈ ChanceConstrained.meanCovAmbiguitySet μ S` has integrable squared Euclidean
norm with exact second moment `∫ ξ, ‖ξ‖ ^ 2 ∂P = ‖μ‖ ^ 2 + S.trace`. -/
theorem integral_norm_sq_of_mem_meanCovAmbiguitySet {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)}
    (hP : P ∈ ChanceConstrained.meanCovAmbiguitySet μ S) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ 2) P ∧ (∫ ξ, ‖ξ‖ ^ 2 ∂P) = ‖μ‖ ^ 2 + S.trace := by
  rcases ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP with ⟨_, hLp, hmean, hcov⟩
  exact ⟨(memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp, by
    simpa [hmean, hcov] using
      TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hLp 0⟩

end MeanCovConvexity

/-! ### Conditional Value-at-Risk in `EReal` and `ℝ` -/

section CVaR

/-- Extended-real Rockafellar--Uryasev excess-loss objective on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def erealCvarObj {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) : EReal :=
  (β : EReal) + ((ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P : ℝ≥0∞) : EReal)

/-- Function-level definitional identity for `erealCvarObj`. -/
theorem erealCvarObj_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) :
    erealCvarObj P ε L = fun (β : ℝ) ↦
      (β : EReal) +
        ((ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P : ℝ≥0∞) : EReal) := rfl

/-- Pointwise evaluation of `erealCvarObj`. -/
@[simp, grind =]
lemma erealCvarObj_apply {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) :
    erealCvarObj P ε L β =
      (β : EReal) +
        ((ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P : ℝ≥0∞) : EReal) := rfl

/-- Extended-real Conditional Value-at-Risk `⨅ β : ℝ, erealCvarObj P ε L β`. -/
noncomputable def erealCVaR {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  ⨅ β : ℝ, erealCvarObj P ε L β

/-- Function-level definitional identity for `erealCVaR`. -/
theorem erealCVaR_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    erealCVaR P ε = fun L ↦ ⨅ β : ℝ, erealCvarObj P ε L β := rfl

/-- Pointwise evaluation of `erealCVaR`. -/
lemma erealCVaR_apply {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) : erealCVaR P ε L = ⨅ β : ℝ, erealCvarObj P ε L β := rfl

/-- Real-valued Conditional Value-at-Risk `(erealCVaR P ε L).toReal`. -/
noncomputable def cvar {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (erealCVaR P ε L).toReal

/-- Function-level definitional identity for `cvar`. -/
theorem cvar_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    cvar P ε = fun L ↦ (erealCVaR P ε L).toReal := rfl

/-- Pointwise evaluation of `cvar`. -/
lemma cvar_apply {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) : cvar P ε L = (erealCVaR P ε L).toReal := rfl

/-- `erealCvarObj` is invariant under `P`-almost-everywhere equality of loss functions. -/
theorem erealCvarObj_congr_ae {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : L₁ =ᵐ[P] L₂) (β : ℝ) :
    erealCvarObj P ε L₁ β = erealCvarObj P ε L₂ β := by
  simp only [erealCvarObj_apply]; congr 3
  exact lintegral_congr_ae (h.mono fun _ hξ ↦ by dsimp only; rw [hξ])

/-- `erealCVaR` is invariant under `P`-almost-everywhere equality of loss functions. -/
theorem erealCVaR_congr_ae {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : L₁ =ᵐ[P] L₂) :
    erealCVaR P ε L₁ = erealCVaR P ε L₂ := by
  simp only [erealCVaR_apply, erealCvarObj_congr_ae h]

private lemma exists_tail_prob_ge {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (L : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : δ < 1) :
    ∃ q : ℝ, δ ≤ P.real {ξ | q ≤ L ξ} := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ {ξ | -(k : ℝ) ≤ L ξ}
  have hA_mono : Monotone A := fun j k hjk ξ (hξ : -(j : ℝ) ≤ L ξ) ↦
    (neg_le_neg (Nat.cast_le.mpr hjk)).trans hξ
  have hA_union : (⋃ k : ℕ, A k) = Set.univ := by
    ext ξ; simp only [mem_iUnion, A, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge (-L ξ); exact ⟨k, neg_le.mp hk⟩
  have htend : Tendsto (P ∘ A) atTop (nhds 1) := by
    simpa only [hA_union, measure_univ] using tendsto_measure_iUnion_atTop (μ := P) hA_mono
  have htend_real : Tendsto (fun k ↦ P.real (A k)) atTop (nhds 1) := by
    change Tendsto (ENNReal.toReal ∘ (P ∘ A)) atTop (nhds (ENNReal.toReal 1))
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
  obtain ⟨k, hk⟩ := (htend_real.eventually (Ioi_mem_nhds hδ)).exists
  exact ⟨-(k : ℝ), hk.le⟩

private lemma erealCvarObj_ge_of_tail_prob_ge {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : Measurable L) {q δ : ℝ} (hδ₀ : 0 ≤ δ) (hq : δ ≤ P.real {ξ | q ≤ L ξ}) (β : ℝ) :
    (if q ≤ β then (β : EReal) else ((β + ε⁻¹ * (q - β) * δ : ℝ) : EReal)) ≤
      erealCvarObj P ε L β := by
  split_ifs with hqβ
  · rw [erealCvarObj_apply]; exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  · push Not at hqβ
    let E : Set (EuclideanSpace ℝ (Fin n)) := {ξ | q ≤ L ξ}
    have hEm : MeasurableSet E := measurableSet_le measurable_const hL
    have hqβ_nonneg : 0 ≤ q - β := sub_nonneg.mpr hqβ.le
    have hlin : ENNReal.ofReal (q - β) * ENNReal.ofReal δ ≤
        ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P :=
      calc ENNReal.ofReal (q - β) * ENNReal.ofReal δ
        _ ≤ ENNReal.ofReal (q - β) * P E := by
            gcongr; rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
            exact ENNReal.ofReal_le_ofReal hq
        _ = ∫⁻ _ in E, ENNReal.ofReal (q - β) ∂P := (setLIntegral_const E _).symm
        _ ≤ ∫⁻ ξ in E, ENNReal.ofReal (max (L ξ - β) 0) ∂P :=
            setLIntegral_mono' hEm fun ξ hξ ↦
              ENNReal.ofReal_le_ofReal ((sub_le_sub_right hξ β).trans (le_max_left _ _))
        _ ≤ ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P := setLIntegral_le_lintegral E _
    have hmul : ENNReal.ofReal (ε⁻¹ * (q - β) * δ) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P := by
      rw [mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le), ENNReal.ofReal_mul hqβ_nonneg]
      exact mul_le_mul_right hlin _
    have hcoe : ((ε⁻¹ * (q - β) * δ : ℝ) : EReal) =
        ((ENNReal.ofReal (ε⁻¹ * (q - β) * δ) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [erealCvarObj_apply, EReal.coe_add, hcoe]
    exact add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmul) (β : EReal)

/-- For any probability measure `P`, risk level `ε ∈ Set.Ioo 0 1`, and `P`-almost-everywhere
measurable loss `L`, `erealCVaR P ε L` is strictly above `⊥`. -/
theorem erealCVaR_ne_bot_of_aemeasurable {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : AEMeasurable L P) : erealCVaR P ε L ≠ ⊥ := by
  rw [erealCVaR_congr_ae hL.ae_eq_mk]
  obtain ⟨q, hq⟩ := exists_tail_prob_ge P (hL.mk L) hε.2
  have hlb : (q : EReal) ≤ erealCVaR P ε (hL.mk L) := by
    rw [erealCVaR_apply]
    refine le_iInf fun β ↦ (?_ : (q : EReal) ≤ _).trans
      (erealCvarObj_ge_of_tail_prob_ge P hε.1 hL.measurable_mk hε.1.le hq β)
    split_ifs with hqβ
    · exact EReal.coe_le_coe_iff.mpr hqβ
    · apply EReal.coe_le_coe_iff.mpr
      have : ε⁻¹ * (q - β) * ε = q - β := by field_simp [hε.1.ne']
      linarith
  exact fun hbot ↦ EReal.coe_ne_bot q (le_bot_iff.mp (hbot ▸ hlb))

/-- For any probability measure `P`, risk level `ε ∈ Set.Ioo 0 1`, and measurable loss `L`,
`erealCVaR P ε L` is strictly above `⊥`. -/
theorem erealCVaR_ne_bot {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Measurable L) : erealCVaR P ε L ≠ ⊥ :=
  erealCVaR_ne_bot_of_aemeasurable P hε hL.aemeasurable

/-- When `Integrable L P` on a finite measure space, `ξ ↦ max (L ξ - β) 0` is integrable for every
threshold `β : ℝ`. -/
theorem integrable_max_sub {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure P]
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) (β : ℝ) :
    Integrable (fun ξ ↦ max (L ξ - β) 0) P :=
  (hL.sub (integrable_const β)).sup (integrable_zero _ _ P)

/-- Under `Integrable (fun ξ ↦ max (L ξ - β) 0) P` and `0 ≤ ε`, `erealCvarObj P ε L β` equals the
real excess-loss expression `β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P` cast to `EReal`. -/
theorem erealCvarObj_eq_coe_of_integrable_max {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} (hε : 0 ≤ ε) {L : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hInt : Integrable (fun ξ ↦ max (L ξ - β) 0) P) :
    erealCvarObj P ε L β = ((β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P : ℝ) : EReal) := by
  have hint_nonneg : 0 ≤ ∫ ξ, max (L ξ - β) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
  have hε_inv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε
  rw [erealCvarObj_apply,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ le_max_right _ _),
    ← ENNReal.ofReal_mul hε_inv, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg hε_inv hint_nonneg), EReal.coe_add]

/-- When `[IsProbabilityMeasure P]`, `Integrable L P`, and `ε ∈ Set.Ioo 0 1`, `erealCvarObj`
equals `((β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P : ℝ) : EReal)`. -/
theorem erealCvarObj_eq_coe {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) (β : ℝ) :
    erealCvarObj P ε L β = ((β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P : ℝ) : EReal) :=
  erealCvarObj_eq_coe_of_integrable_max hε.1.le (integrable_max_sub hL β)

/-- When `[IsProbabilityMeasure P]`, `Integrable L P`, and `ε ∈ Set.Ioo 0 1`, `erealCvarObj`
coincides with `ProbabilityTheory.rockafellarUryasevObj (P.map L) (1 - ε) β`. -/
theorem erealCvarObj_eq_coe_rockafellarUryasevObj {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) (β : ℝ) :
    erealCvarObj P ε L β =
      (ProbabilityTheory.rockafellarUryasevObj (P.map L) (1 - ε) β : EReal) := by
  rw [erealCvarObj_eq_coe hε hL β, ProbabilityTheory.rockafellarUryasevObj_apply,
    sub_sub_cancel, integral_map hL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Bridge between `erealCVaR` at tail probability `ε ∈ Set.Ioo 0 1` and
`ProbabilityTheory.rvExpectedShortfall` at quantile level `1 - ε` for `L¹(P)` losses. -/
theorem erealCVaR_eq_coe_rvExpectedShortfall {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) :
    erealCVaR P ε L = (ProbabilityTheory.rvExpectedShortfall P (1 - ε) L : EReal) := by
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  let _ : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL
  obtain ⟨⟨β₀, hβ₀⟩, hlb⟩ := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1ε
  rw [erealCVaR_apply, ProbabilityTheory.rvExpectedShortfall_apply]
  refine le_antisymm ((iInf_le _ β₀).trans_eq
    ((erealCvarObj_eq_coe_rockafellarUryasevObj hε hL β₀).trans (by rw [hβ₀])))
    (le_iInf fun β ↦ ?_)
  rw [erealCvarObj_eq_coe_rockafellarUryasevObj hε hL β, EReal.coe_le_coe_iff]
  exact hlb ⟨β, rfl⟩

/-- When `[IsProbabilityMeasure P]`, `Integrable L P`, and `ε ∈ Set.Ioo 0 1`, `erealCVaR P ε L` is
strictly below `⊤`. -/
theorem erealCVaR_ne_top {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) : erealCVaR P ε L ≠ ⊤ := by
  rw [erealCVaR_eq_coe_rvExpectedShortfall hε hL]; exact EReal.coe_ne_top _

/-- Bridge identifying `cvar P ε L` with `ProbabilityTheory.rvExpectedShortfall P (1 - ε) L` on
`L¹(P)`. -/
theorem cvar_eq_rvExpectedShortfall {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) :
    cvar P ε L = ProbabilityTheory.rvExpectedShortfall P (1 - ε) L := by
  rw [cvar_apply, erealCVaR_eq_coe_rvExpectedShortfall hε hL, EReal.toReal_coe]

/-- Rockafellar--Uryasev attainment: `cvar P ε L` is the least element of
`Set.range (fun β : ℝ ↦ β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P)`. -/
theorem isLeast_cvar {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) :
    IsLeast (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P) (cvar P ε L) := by
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  let _ : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL
  have hrange : (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P) =
      Set.range (ProbabilityTheory.rockafellarUryasevObj (P.map L) (1 - ε)) := by
    ext y; refine exists_congr fun β ↦ ?_
    rw [ProbabilityTheory.rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [hrange, cvar_eq_rvExpectedShortfall hε hL, ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1ε

/-- Real infimum representation of `cvar P ε L` on `L¹(P)`. -/
theorem cvar_eq_sInf {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) :
    cvar P ε L = sInf (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P) :=
  (isLeast_cvar hε hL).csInf_eq.symm

end CVaR

/-! ### Worst-case CVaR, quadratic growth, and stochastic minimax theorem -/

section WorstCaseCVaRAndMinimax

/-- Extended-real worst-case CVaR over `ChanceConstrained.meanCovAmbiguitySet μ S`. -/
noncomputable def erealWcCVaR {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (L : EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, erealCVaR P ε L

/-- Function-level definitional identity for `erealWcCVaR`. -/
theorem erealWcCVaR_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) :
    erealWcCVaR μ S ε =
      fun L ↦ ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, erealCVaR P ε L := rfl

/-- Pointwise evaluation of `erealWcCVaR`. -/
lemma erealWcCVaR_apply {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (L : EuclideanSpace ℝ (Fin n) → ℝ) :
    erealWcCVaR μ S ε L = ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, erealCVaR P ε L := rfl

/-- Real-valued worst-case CVaR `(erealWcCVaR μ S ε L).toReal`. -/
noncomputable def wcCVaR {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (L : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (erealWcCVaR μ S ε L).toReal

/-- Function-level definitional identity for `wcCVaR`. -/
theorem wcCVaR_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    wcCVaR μ S ε = fun L ↦ (erealWcCVaR μ S ε L).toReal := rfl

/-- Pointwise evaluation of `wcCVaR`. -/
lemma wcCVaR_apply {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) : wcCVaR μ S ε L = (erealWcCVaR μ S ε L).toReal := rfl

/-- Whenever `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`, and `Measurable L`, `erealWcCVaR μ S ε L ≠ ⊥`. -/
theorem erealWcCVaR_ne_bot {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : Measurable L) : erealWcCVaR μ S ε L ≠ ⊥ := by
  obtain ⟨P₀, hP₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
  have : IsProbabilityMeasure P₀ := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP₀).1
  have hle : erealCVaR P₀ ε L ≤ erealWcCVaR μ S ε L := le_biSup (fun P ↦ erealCVaR P ε L) hP₀
  exact fun hbot ↦ erealCVaR_ne_bot P₀ hε hL (le_bot_iff.mp (hbot ▸ hle))

/-- Measurable loss `L : EuclideanSpace ℝ (Fin n) → ℝ` with `|L ξ| ≤ C * (1 + ‖ξ‖ ^ 2)`. -/
def HasQuadGrowth {n : ℕ} (L : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, |L ξ| ≤ C * (1 + ‖ξ‖ ^ 2)

/-- Definitional equality for `HasQuadGrowth`. -/
theorem hasQuadGrowth_def {n : ℕ} (L : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasQuadGrowth L = (Measurable L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, |L ξ| ≤ C * (1 + ‖ξ‖ ^ 2)) := rfl

/-- Equivalence characterization of `HasQuadGrowth`. -/
@[simp, grind =]
lemma hasQuadGrowth_iff {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasQuadGrowth L ↔ Measurable L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, |L ξ| ≤ C * (1 + ‖ξ‖ ^ 2) := Iff.rfl

/-- Every `HasQuadGrowth` function is measurable. -/
theorem HasQuadGrowth.measurable {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : HasQuadGrowth L) : Measurable L := hL.1

/-- The zero function has quadratic growth. -/
theorem hasQuadGrowth_zero {n : ℕ} : HasQuadGrowth (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨measurable_const, 0, le_rfl, fun _ ↦ by simp⟩

/-- Every constant function has quadratic growth. -/
theorem hasQuadGrowth_const {n : ℕ} (c : ℝ) :
    HasQuadGrowth (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  ⟨measurable_const, |c|, abs_nonneg c, fun ξ ↦ by nlinarith [abs_nonneg c, sq_nonneg ‖ξ‖]⟩

/-- `HasQuadGrowth` is closed under addition. -/
theorem HasQuadGrowth.add {n : ℕ} {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : HasQuadGrowth L₁) (h₂ : HasQuadGrowth L₂) : HasQuadGrowth (L₁ + L₂) := by
  rcases h₁ with ⟨hm₁, C₁, hC₁, hb₁⟩; rcases h₂ with ⟨hm₂, C₂, hC₂, hb₂⟩
  exact ⟨hm₁.add hm₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun ξ ↦
    (abs_add_le _ _).trans (by linarith [hb₁ ξ, hb₂ ξ])⟩

/-- Pointwise lambda-addition form of `HasQuadGrowth.add`. -/
theorem HasQuadGrowth.fun_add {n : ℕ} {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : HasQuadGrowth L₁) (h₂ : HasQuadGrowth L₂) : HasQuadGrowth (fun ξ ↦ L₁ ξ + L₂ ξ) :=
  h₁.add h₂

/-- `HasQuadGrowth` is closed under negation. -/
theorem HasQuadGrowth.neg {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasQuadGrowth L) : HasQuadGrowth (-L) := by
  rcases h with ⟨hm, C, hC, hb⟩; exact ⟨hm.neg, C, hC, fun ξ ↦ by simpa using hb ξ⟩

/-- `HasQuadGrowth` is closed under subtraction. -/
theorem HasQuadGrowth.sub {n : ℕ} {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : HasQuadGrowth L₁) (h₂ : HasQuadGrowth L₂) : HasQuadGrowth (L₁ - L₂) :=
  sub_eq_add_neg L₁ L₂ ▸ h₁.add h₂.neg

/-- `HasQuadGrowth` is closed under scalar multiplication. -/
theorem HasQuadGrowth.smul {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (h : HasQuadGrowth L) : HasQuadGrowth (c • L) := by
  rcases h with ⟨hm, C, hC, hb⟩
  refine ⟨hm.const_mul c, |c| * C, mul_nonneg (abs_nonneg c) hC, fun ξ ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ξ) (abs_nonneg c)

/-- Pointwise multiplication form of `HasQuadGrowth.smul`. -/
theorem HasQuadGrowth.const_mul {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (h : HasQuadGrowth L) : HasQuadGrowth (fun ξ ↦ c * L ξ) :=
  h.smul c

/-- `HasQuadGrowth` is closed under translation `ξ ↦ L (a + ξ)`. -/
theorem HasQuadGrowth.comp_add_left {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasQuadGrowth L) :
    HasQuadGrowth (fun ξ ↦ L (a + ξ)) := by
  rcases h with ⟨hm, C, hC, hb⟩
  refine ⟨hm.comp (measurable_const_add a), C * (2 * ‖a‖ ^ 2 + 2), by positivity, fun ξ ↦ ?_⟩
  have hsq : ‖a + ξ‖ ^ 2 ≤ (‖a‖ + ‖ξ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a ξ) 2
  have hnorm : 1 + ‖a + ξ‖ ^ 2 ≤ (2 * ‖a‖ ^ 2 + 2) * (1 + ‖ξ‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖ξ‖), sq_nonneg ‖a‖, sq_nonneg ‖ξ‖]
  exact (hb (a + ξ)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnorm hC)

/-- Every affine function `ξ ↦ ⟪q, ξ⟫ + r` has quadratic growth. -/
theorem hasQuadGrowth_inner_add_const {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    HasQuadGrowth (fun ξ ↦ ⟪q, ξ⟫ + r) := by
  refine ⟨Continuous.measurable (by fun_prop), ‖q‖ + |r|, by positivity, fun ξ ↦ ?_⟩
  have hcs : |⟪q, ξ⟫| ≤ ‖q‖ * ‖ξ‖ := abs_real_inner_le_norm q ξ
  have hξ : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
  exact (abs_add_le _ _).trans (by nlinarith [norm_nonneg q, abs_nonneg r, sq_nonneg ‖ξ‖])

/-- Every linear form `ξ ↦ ⟪q, ξ⟫` has quadratic growth. -/
theorem hasQuadGrowth_inner {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    HasQuadGrowth (fun ξ ↦ ⟪q, ξ⟫) := by simpa using hasQuadGrowth_inner_add_const q 0

/-- Every quadratic form `ξ ↦ ⟪ξ, M.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫ + r` has quadratic growth. -/
theorem hasQuadGrowth_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    HasQuadGrowth (fun ξ ↦ ⟪ξ, M.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫ + r) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hquad : HasQuadGrowth (fun ξ ↦ ⟪ξ, M.toEuclideanLin ξ⟫) := by
    refine ⟨(by fun_prop : Continuous fun ξ ↦ ⟪ξ, T ξ⟫).measurable, ‖T‖, norm_nonneg T, fun ξ ↦ ?_⟩
    exact (abs_real_inner_le_norm ξ (T ξ)).trans
      ((mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg ξ)).trans
        (by nlinarith [norm_nonneg T]))
  have h1 : HasQuadGrowth (fun ξ ↦ ⟪ξ, M.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫) :=
    hquad.fun_add ((hasQuadGrowth_inner q).const_mul 2)
  simpa only [add_assoc] using h1.fun_add (hasQuadGrowth_const r)

/-- Every `HasQuadGrowth` loss `L` is integrable under every
`P ∈ ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem integrable_of_hasQuadGrowth {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L)
    {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ ChanceConstrained.meanCovAmbiguitySet μ S) : Integrable L P := by
  have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  rcases hL with ⟨hm, C, _, hb⟩
  exact (((integrable_const (1 : ℝ)).add
    (integral_norm_sq_of_mem_meanCovAmbiguitySet hP).1).const_mul C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ by simpa using hb ξ)

/-- Every `HasQuadGrowth` loss `L` has integrable excess loss `ξ ↦ max (L ξ - β) 0` for all
`β : ℝ` and `P ∈ ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem integrable_max_sub_of_hasQuadGrowth {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L)
    {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ ChanceConstrained.meanCovAmbiguitySet μ S) (β : ℝ) :
    Integrable (fun ξ ↦ max (L ξ - β) 0) P :=
  have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  integrable_max_sub (integrable_of_hasQuadGrowth hL hP) β

private lemma integral_abs_le_of_hasQuadGrowth {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hm : Measurable L) (hb : ∀ ξ, |L ξ| ≤ C * (1 + ‖ξ‖ ^ 2))
    {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ ChanceConstrained.meanCovAmbiguitySet μ S) :
    (∫ ξ, |L ξ| ∂P) ≤ C * (1 + ‖μ‖ ^ 2 + S.trace) := by
  have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  obtain ⟨hsq_int, hsq_val⟩ := integral_norm_sq_of_mem_meanCovAmbiguitySet hP
  have hdom : Integrable (fun ξ ↦ C * (1 + ‖ξ‖ ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add hsq_int).const_mul C
  have habs_int : Integrable (fun ξ ↦ |L ξ|) P :=
    hdom.mono' hm.norm.aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact hb ξ)
  calc (∫ ξ, |L ξ| ∂P) ≤ ∫ ξ, C * (1 + ‖ξ‖ ^ 2) ∂P := integral_mono habs_int hdom hb
    _ = C * (1 + ‖μ‖ ^ 2 + S.trace) := by
        rw [integral_const_mul, integral_add (integrable_const _) hsq_int, integral_const,
          probReal_univ, one_smul, hsq_val, add_assoc]

/-- Under `HasQuadGrowth L` and `ε ∈ Set.Ioo 0 1`, the image of `cvar · ε L` across
`ChanceConstrained.meanCovAmbiguitySet μ S` is bounded above. -/
theorem bddAbove_image_cvar_of_hasQuadGrowth {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L) :
    BddAbove ((fun P ↦ cvar P ε L) '' ChanceConstrained.meanCovAmbiguitySet μ S) := by
  rcases hL with ⟨hm, C, hC, hb⟩
  refine ⟨ε⁻¹ * (C * (1 + ‖μ‖ ^ 2 + S.trace)), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  have hInt : Integrable L P := integrable_of_hasQuadGrowth ⟨hm, C, hC, hb⟩ hP
  obtain ⟨_, hlb⟩ := isLeast_cvar hε hInt
  calc cvar P ε L ≤ 0 + ε⁻¹ * ∫ ξ, max (L ξ - 0) 0 ∂P := hlb ⟨0, rfl⟩
    _ ≤ ε⁻¹ * ∫ ξ, |L ξ| ∂P := by
        rw [zero_add]
        refine mul_le_mul_of_nonneg_left
          (integral_mono (integrable_max_sub hInt 0) hInt.norm fun ξ ↦ ?_)
          (inv_nonneg.mpr hε.1.le)
        rw [sub_zero]; exact max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ ε⁻¹ * (C * (1 + ‖μ‖ ^ 2 + S.trace)) :=
        mul_le_mul_of_nonneg_left (integral_abs_le_of_hasQuadGrowth hm hb hP)
          (inv_nonneg.mpr hε.1.le)

/-- Under `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`, and `HasQuadGrowth L`, the image of `cvar · ε L`
across `ChanceConstrained.meanCovAmbiguitySet μ S` is nonempty and bounded above. -/
theorem nonempty_and_bddAbove_image_cvar_of_hasQuadGrowth {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L) :
    ((fun P ↦ cvar P ε L) '' ChanceConstrained.meanCovAmbiguitySet μ S).Nonempty ∧
      BddAbove ((fun P ↦ cvar P ε L) '' ChanceConstrained.meanCovAmbiguitySet μ S) :=
  ⟨(ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS).image _,
    bddAbove_image_cvar_of_hasQuadGrowth μ S hε hL⟩

/-- Under `HasQuadGrowth L` and `ε ∈ Set.Ioo 0 1`, `erealWcCVaR μ S ε L ≠ ⊤`. -/
theorem erealWcCVaR_ne_top {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L) :
    erealWcCVaR μ S ε L ≠ ⊤ := by
  obtain ⟨B, hB⟩ := bddAbove_image_cvar_of_hasQuadGrowth μ S hε hL
  have hle : erealWcCVaR μ S ε L ≤ (B : EReal) := by
    rw [erealWcCVaR_apply]; refine iSup₂_le fun P hP ↦ ?_
    have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
    have hInt := integrable_of_hasQuadGrowth hL hP
    rw [erealCVaR_eq_coe_rvExpectedShortfall hε hInt, ← cvar_eq_rvExpectedShortfall hε hInt,
      EReal.coe_le_coe_iff]
    exact hB ⟨P, hP, rfl⟩
  exact fun htop ↦ EReal.coe_ne_top B (top_le_iff.mp (htop ▸ hle))

/-- Under `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`, and `HasQuadGrowth L`,
`(wcCVaR μ S ε L : EReal) = erealWcCVaR μ S ε L`. -/
theorem coe_wcCVaR {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : HasQuadGrowth L) : (wcCVaR μ S ε L : EReal) = erealWcCVaR μ S ε L :=
  EReal.coe_toReal (erealWcCVaR_ne_top hε hL) (erealWcCVaR_ne_bot hS hε hL.measurable)

/-- Under `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`, and `HasQuadGrowth L`, `wcCVaR μ S ε L` equals the
real supremum of `cvar P ε L` over `P ∈ ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem wcCVaR_eq_sSup_cvar {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : HasQuadGrowth L) :
    wcCVaR μ S ε L =
      sSup ((fun P ↦ cvar P ε L) '' ChanceConstrained.meanCovAmbiguitySet μ S) := by
  obtain ⟨hne, hbdd⟩ := nonempty_and_bddAbove_image_cvar_of_hasQuadGrowth μ hS hε hL
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [← EReal.coe_le_coe_iff, coe_wcCVaR hS hε hL, erealWcCVaR_apply]
    refine iSup₂_le fun P hP ↦ ?_
    have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
    have hInt := integrable_of_hasQuadGrowth hL hP
    rw [erealCVaR_eq_coe_rvExpectedShortfall hε hInt, ← cvar_eq_rvExpectedShortfall hε hInt,
      EReal.coe_le_coe_iff]
    exact le_csSup hbdd ⟨P, hP, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩; dsimp only
    have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
    have hInt := integrable_of_hasQuadGrowth hL hP
    rw [← EReal.coe_le_coe_iff, coe_wcCVaR hS hε hL, cvar_eq_rvExpectedShortfall hε hInt,
      ← erealCVaR_eq_coe_rvExpectedShortfall hε hInt]
    exact le_biSup (fun Q ↦ erealCVaR Q ε L) hP

private lemma integrable_max_of_erealCVaR_lt_top {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Measurable L) (hfin : erealCVaR P ε L < ⊤)
    (β : ℝ) : Integrable (fun ξ ↦ max (L ξ - β) 0) P := by
  rw [erealCVaR_apply, iInf_lt_iff] at hfin
  obtain ⟨β₀, hβ₀⟩ := hfin
  have hlin₀ : ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β₀) 0) ∂P < ⊤ := by
    by_contra htop; rw [not_lt_top_iff] at htop
    rw [erealCvarObj_apply, htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hε)),
      EReal.coe_ennreal_top, EReal.coe_add_top] at hβ₀
    exact lt_irrefl ⊤ hβ₀
  refine ⟨((hL.sub measurable_const).max measurable_const).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr ?_⟩
  have hpt : ∀ ξ, ENNReal.ofReal (max (L ξ - β) 0) ≤
      ENNReal.ofReal (max (L ξ - β₀) 0) + ENNReal.ofReal |β₀ - β| := fun ξ ↦
    (ENNReal.ofReal_le_ofReal (max_le
      ((show L ξ - β = (L ξ - β₀) + (β₀ - β) by ring).trans_le
        (add_le_add (le_max_left _ _) (le_abs_self _)))
      (add_nonneg (le_max_right _ _) (abs_nonneg _)))).trans
      (ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg _)).le
  calc (∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P)
    _ ≤ ∫⁻ ξ, (ENNReal.ofReal (max (L ξ - β₀) 0) + ENNReal.ofReal |β₀ - β|) ∂P := lintegral_mono hpt
    _ = (∫⁻ ξ, ENNReal.ofReal (max (L ξ - β₀) 0) ∂P) + ENNReal.ofReal |β₀ - β| := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hlin₀, ENNReal.ofReal_lt_top⟩

private lemma continuous_realCvarObj {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hInt : ∀ β : ℝ, Integrable (fun ξ ↦ max (L ξ - β) 0) P) :
    Continuous (fun β : ℝ ↦ β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P) := by
  refine continuous_id.add (continuous_const.mul (Metric.continuous_iff.mpr fun β₁ δ hδ ↦ ?_))
  refine ⟨δ, hδ, fun {β₂} hβ ↦ ?_⟩; rw [Real.dist_eq] at hβ ⊢
  have hlip : ∀ ξ, |max (L ξ - β₂) 0 - max (L ξ - β₁) 0| ≤ |β₂ - β₁| := fun ξ ↦
    (abs_max_sub_max_le_max (L ξ - β₂) 0 (L ξ - β₁) 0).trans (max_le
      (by rw [show (L ξ - β₂) - (L ξ - β₁) = -(β₂ - β₁) by ring, abs_neg])
      (by rw [sub_zero, abs_zero]; exact abs_nonneg _))
  calc |∫ ξ, max (L ξ - β₂) 0 ∂P - ∫ ξ, max (L ξ - β₁) 0 ∂P|
    _ = |∫ ξ, (max (L ξ - β₂) 0 - max (L ξ - β₁) 0) ∂P| := by rw [integral_sub (hInt β₂) (hInt β₁)]
    _ ≤ ∫ ξ, |max (L ξ - β₂) 0 - max (L ξ - β₁) 0| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _, |β₂ - β₁| ∂P := integral_mono ((hInt β₂).sub (hInt β₁)).norm (integrable_const _) hlip
    _ = |β₂ - β₁| := by rw [integral_const, probReal_univ, one_smul]
    _ < δ := hβ

private lemma convexOn_realCvarObj {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} (hε : 0 < ε) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hInt : ∀ β : ℝ, Integrable (fun ξ ↦ max (L ξ - β) 0) P) :
    ConvexOn ℝ Set.univ (fun β : ℝ ↦ β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ ξ, max (L ξ - (a * β₁ + b * β₂)) 0 ≤
      a * max (L ξ - β₁) 0 + b * max (L ξ - β₂) 0 := fun ξ ↦ by
    have hsplit : L ξ - (a * β₁ + b * β₂) = a * (L ξ - β₁) + b * (L ξ - β₂) := by
      calc L ξ - (a * β₁ + b * β₂) = (a + b) * L ξ - (a * β₁ + b * β₂) := by rw [hab, one_mul]
        _ = a * (L ξ - β₁) + b * (L ξ - β₂) := by ring
    exact max_le (hsplit.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hint_le : (∫ ξ, max (L ξ - (a * β₁ + b * β₂)) 0 ∂P) ≤
      a * (∫ ξ, max (L ξ - β₁) 0 ∂P) + b * (∫ ξ, max (L ξ - β₂) 0 ∂P) := by
    calc (∫ ξ, max (L ξ - (a * β₁ + b * β₂)) 0 ∂P)
      _ ≤ ∫ ξ, (a * max (L ξ - β₁) 0 + b * max (L ξ - β₂) 0) ∂P :=
          integral_mono (hInt _) (((hInt β₁).const_mul a).add ((hInt β₂).const_mul b)) hpt
      _ = a * (∫ ξ, max (L ξ - β₁) 0 ∂P) + b * (∫ ξ, max (L ξ - β₂) 0 ∂P) := by
          rw [integral_add (f := fun ξ ↦ a * max (L ξ - β₁) 0)
              (g := fun ξ ↦ b * max (L ξ - β₂) 0) ((hInt β₁).const_mul a) ((hInt β₂).const_mul b),
            integral_const_mul, integral_const_mul]
  dsimp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hε.le)]

private lemma isCompact_sublevel_realCvarObj {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : Measurable L) (hInt : ∀ β : ℝ, Integrable (fun ξ ↦ max (L ξ - β) 0) P) (γ : ℝ) :
    IsCompact {β : ℝ | β + ε⁻¹ * (∫ ξ, max (L ξ - β) 0 ∂P) ≤ γ} := by
  have hclosed := isClosed_le (continuous_realCvarObj (ε := ε) hInt) (continuous_const (y := γ))
  obtain ⟨q, hq⟩ := exists_tail_prob_ge P L (by linarith [hε.2] : (1 + ε) / 2 < 1)
  let B_low : ℝ := min q (((1 + ε) * q - 2 * ε * γ) / (1 - ε))
  refine (isCompact_Icc (a := B_low) (b := γ)).of_isClosed_subset hclosed fun β hβ ↦ ⟨?_, ?_⟩
  · by_cases hqβ : q ≤ β
    · exact (min_le_left _ _).trans hqβ
    · refine (min_le_right _ _).trans ?_
      have hge := erealCvarObj_ge_of_tail_prob_ge P hε.1 hL (by linarith [hε.1]) hq β
      rw [ite_eq_right hqβ, erealCvarObj_eq_coe_of_integrable_max hε.1.le (hInt β),
        EReal.coe_le_coe_iff] at hge
      have hlin : β + ε⁻¹ * (q - β) * ((1 + ε) / 2) ≤ γ := hge.trans hβ
      have hmul2ε : 2 * ε * (β + ε⁻¹ * (q - β) * ((1 + ε) / 2)) =
          (1 + ε) * q - (1 - ε) * β := by field_simp [hε.1.ne']; ring
      rw [div_le_iff₀ (sub_pos.mpr hε.2)]
      linarith [mul_le_mul_of_nonneg_left hlin (by linarith [hε.1] : 0 ≤ 2 * ε)]
  · have hnonneg : 0 ≤ ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P :=
      mul_nonneg (inv_nonneg.mpr hε.1.le) (integral_nonneg fun _ ↦ le_max_right _ _)
    have hβ' : β + ε⁻¹ * (∫ ξ, max (L ξ - β) 0 ∂P) ≤ γ := hβ
    linarith

/-- **Stochastic saddle-point minimax interchange (objective form)**: for `S.PosSemidef`,
`ε ∈ Set.Ioo 0 1`, and measurable `L`, `erealWcCVaR μ S ε L` equals
`⨅ β : ℝ, ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, erealCvarObj P ε L β`. -/
theorem erealWcCVaR_eq_iInf_iSup_obj {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Measurable L) :
    erealWcCVaR μ S ε L =
      ⨅ β : ℝ, ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, erealCvarObj P ε L β := by
  classical
  let ambSet := ChanceConstrained.meanCovAmbiguitySet μ S
  refine le_antisymm (by
    rw [erealWcCVaR_apply]
    exact le_iInf fun β ↦ iSup₂_le fun P hP ↦
      (iInf_le (erealCvarObj P ε L) β).trans (le_biSup (fun Q ↦ erealCvarObj Q ε L β) hP)) ?_
  by_cases htop : erealWcCVaR μ S ε L = ⊤
  · exact htop ▸ le_top
  have hbot : erealWcCVaR μ S ε L ≠ ⊥ := erealWcCVaR_ne_bot hS hε hL
  let αstar : ℝ := (erealWcCVaR μ S ε L).toReal
  have hα : erealWcCVaR μ S ε L = (αstar : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hα]
  have hInt : ∀ P ∈ ambSet, ∀ β : ℝ, Integrable (fun ξ ↦ max (L ξ - β) 0) P := fun P hP β ↦ by
    have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
    exact integrable_max_of_erealCVaR_lt_top hε.1 hL ((le_biSup (fun Q ↦ erealCVaR Q ε L)
      hP).trans_lt (by rw [← erealWcCVaR_apply, hα]; exact EReal.coe_lt_top αstar)) β
  let g : Measure (EuclideanSpace ℝ (Fin n)) → ℝ → ℝ :=
    fun P β ↦ β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂P
  have hg_coe : ∀ P ∈ ambSet, ∀ β : ℝ, erealCvarObj P ε L β = (g P β : EReal) :=
    fun P hP β ↦ erealCvarObj_eq_coe_of_integrable_max hε.1.le (hInt P hP β)
  change (⨅ β : ℝ, ⨆ P ∈ ambSet, erealCvarObj P ε L β) ≤ (αstar : EReal)
  refine EReal.le_of_forall_lt_iff_le.mp fun γ hαγ_ereal ↦ ?_
  have hαγ : αstar < γ := EReal.coe_lt_coe_iff.mp hαγ_ereal
  obtain ⟨P₀, hP₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
  have : IsProbabilityMeasure P₀ := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP₀).1
  let K₀ : Set ℝ := {β : ℝ | g P₀ β ≤ γ}
  have hK₀_compact : IsCompact K₀ := isCompact_sublevel_realCvarObj hε hL (hInt P₀ hP₀) γ
  let sublvl : ambSet → Set ℝ := fun Q ↦ {β : ℝ | g Q.1 β ≤ γ}
  have hsub_closed : ∀ Q : ambSet, IsClosed (sublvl Q) := fun Q ↦ by
    have : IsProbabilityMeasure Q.1 := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp Q.2).1
    exact isClosed_le (continuous_realCvarObj (hInt Q.1 Q.2)) continuous_const
  have hfip : ∀ s : Finset ambSet, (K₀ ∩ ⋂ Q ∈ s, sublvl Q).Nonempty := fun s ↦ by
    let q₀ : ambSet := ⟨P₀, hP₀⟩
    let t : Finset ambSet := insert q₀ s
    let i₀ : ↥t := ⟨q₀, Finset.mem_insert_self q₀ s⟩
    let X : Set (↥t → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    have hX_ne : X.Nonempty :=
      ⟨Pi.single i₀ 1, fun i ↦ by by_cases h : i = i₀ <;> simp [h], by simp⟩
    have hX_conv : Convex ℝ X := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
      ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [hw₁.2, hw₂.2]; linarith⟩
    have hX_closed : IsClosed X := by
      have heq : X = (⋂ i : ↥t, {w : ↥t → ℝ | 0 ≤ w i}) ∩ {w : ↥t → ℝ | ∑ i, w i = 1} := by
        ext w; simp [X]
      rw [heq]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    have hX_compact : IsCompact X :=
      (isCompact_univ_pi fun _ : ↥t ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
        hX_closed fun w hw i _ ↦
          ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩
    let H : (↥t → ℝ) → ℝ → ℝ := fun w β ↦ ∑ i : ↥t, w i * g i.1.1 β
    let f : (↥t → ℝ) → ℝ → EReal := fun w β ↦ (-(H w β) : EReal)
    have hfy : ∀ β ∈ (Set.univ : Set ℝ), LowerSemicontinuousOn (fun w ↦ f w β) X :=
      fun β _ ↦ (continuous_coe_real_ereal.comp
        (by fun_prop : Continuous fun w : ↥t → ℝ ↦ -(H w β))).lowerSemicontinuous
        |>.lowerSemicontinuousOn X
    have hfy' : ∀ β ∈ (Set.univ : Set ℝ), QuasiconvexOn ℝ X (fun w ↦ f w β) := fun β _ ↦ by
      have hconv : ConvexOn ℝ X (fun w : ↥t → ℝ ↦ -(H w β)) :=
        ⟨hX_conv, fun w₁ _ w₂ _ a b _ _ _ ↦ by
          simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have : (∑ i : ↥t, (a * w₁ i + b * w₂ i) * g i.1.1 β) =
              a * (∑ i : ↥t, w₁ i * g i.1.1 β) + b * (∑ i : ↥t, w₂ i * g i.1.1 β) := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          linarith⟩
      exact hconv.quasiconvexOn.monotone_comp (g := fun r : ℝ ↦ (r : EReal))
        fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
    have hfx : ∀ w ∈ X, UpperSemicontinuousOn (fun β ↦ f w β) Set.univ := fun w _ ↦ by
      have hcont_i : ∀ i : ↥t, Continuous (fun β : ℝ ↦ w i * g i.1.1 β) := fun i ↦ by
        have : IsProbabilityMeasure i.1.1 :=
          (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp i.1.2).1
        exact continuous_const.mul (continuous_realCvarObj (hInt i.1.1 i.1.2))
      exact (continuous_coe_real_ereal.comp
        (Continuous.neg (by fun_prop : Continuous (H w)))).upperSemicontinuous
        |>.upperSemicontinuousOn Set.univ
    have hfx' : ∀ w ∈ X, QuasiconcaveOn ℝ Set.univ (fun β ↦ f w β) := fun w hw ↦ by
      have hconv_H : ConvexOn ℝ Set.univ (H w) := by
        refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
        dsimp only [H, smul_eq_mul]
        calc ∑ i : ↥t, w i * g i.1.1 (a * β₁ + b * β₂)
          _ ≤ ∑ i : ↥t, w i * (a * g i.1.1 β₁ + b * g i.1.1 β₂) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                ((convexOn_realCvarObj hε.1 (hInt i.1.1 i.1.2)).2 (mem_univ _) (mem_univ _)
                  ha hb hab) (hw.1 i)
          _ = a * (∑ i : ↥t, w i * g i.1.1 β₁) + b * (∑ i : ↥t, w i * g i.1.1 β₂) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ a, mul_comm _ b,
                mul_assoc, ← Finset.mul_sum]
      exact hconv_H.neg.quasiconcaveOn.monotone_comp (g := fun r : ℝ ↦ (r : EReal))
        fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
    let mid : ℝ := (αstar + γ) / 2
    have hmid_lb : (-mid : EReal) ≤ ⨅ w ∈ X, ⨆ β ∈ (Set.univ : Set ℝ), f w β := by
      refine le_iInf₂ fun w hw ↦ ?_
      let Pw : Measure (EuclideanSpace ℝ (Fin n)) := ∑ i : ↥t, ENNReal.ofReal (w i) • i.1.1
      have hPw : Pw ∈ ambSet :=
        sum_smul_mem_meanCovAmbiguitySet Finset.univ (fun i _ ↦ hw.1 i) hw.2 (fun i _ ↦ i.1.2)
      have hHw : ∀ β : ℝ, H w β = g Pw β := fun β ↦ by
        dsimp only [H, g, Pw]
        rw [integral_finset_sum_ofReal_smul Finset.univ (fun i _ ↦ hw.1 i)
          (fun i _ ↦ hInt i.1.1 i.1.2 β)]
        simp only [smul_eq_mul, Finset.mul_sum]
        have hsum_w : (∑ i : ↥t, w i * β) = β := by rw [← Finset.sum_mul, hw.2, one_mul]
        calc ∑ i : ↥t, w i * (β + ε⁻¹ * ∫ ξ, max (L ξ - β) 0 ∂i.1.1)
          _ = ∑ i : ↥t, (w i * β + ε⁻¹ * (w i * ∫ ξ, max (L ξ - β) 0 ∂i.1.1)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = β + ε⁻¹ * ∑ i : ↥t, w i * ∫ ξ, max (L ξ - β) 0 ∂i.1.1 := by
              rw [Finset.sum_add_distrib, hsum_w, ← Finset.mul_sum]
          _ = β + ∑ i : ↥t, ε⁻¹ * (w i * ∫ ξ, max (L ξ - β) 0 ∂i.1.1) := by
              rw [Finset.mul_sum]
      have hinf_lt : (⨅ β : ℝ, ((H w β : ℝ) : EReal)) < (mid : EReal) := by
        have heq : (⨅ β : ℝ, ((H w β : ℝ) : EReal)) = erealCVaR Pw ε L := by
          rw [erealCVaR_apply]; exact iInf_congr fun β ↦ by rw [hHw β, hg_coe Pw hPw β]
        exact heq.trans_lt ((le_biSup (fun Q ↦ erealCVaR Q ε L) hPw).trans_lt (by
          rw [← erealWcCVaR_apply, hα]
          exact EReal.coe_lt_coe_iff.mpr (by dsimp [mid]; linarith)))
      rw [iInf_lt_iff] at hinf_lt; obtain ⟨βw, hβw⟩ := hinf_lt
      exact (EReal.coe_le_coe_iff.mpr (neg_le_neg (EReal.coe_lt_coe_iff.mp hβw).le)).trans
        (le_biSup (f w) (mem_univ βw))
    have hminimax := Sion.minimax' hX_ne hX_conv hX_compact hfy hfy' convex_univ hfx hfx'
    have hlt_sup : (-γ : EReal) < ⨆ β ∈ (Set.univ : Set ℝ), ⨅ w ∈ X, f w β :=
      (EReal.coe_lt_coe_iff.mpr (by dsimp [mid]; linarith : -γ < -mid)).trans_le
        (hminimax ▸ hmid_lb)
    rw [lt_biSup_iff] at hlt_sup; obtain ⟨β₀, _, hβ₀⟩ := hlt_sup
    have hvert : ∀ i : ↥t, g i.1.1 β₀ ≤ γ := fun i ↦ by
      have hmem : Pi.single i (1 : ℝ) ∈ X :=
        ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
      have hlt_i := hβ₀.trans_le (biInf_le (fun w ↦ f w β₀) hmem)
      have hH_single : H (Pi.single i (1 : ℝ)) β₀ = g i.1.1 β₀ := by
        dsimp only [H]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_mul]
      rw [show f (Pi.single i 1) β₀ = (-(g i.1.1 β₀) : EReal) by simp [f, hH_single],
        ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff, neg_lt_neg_iff] at hlt_i
      exact hlt_i.le
    exact ⟨β₀, hvert i₀, mem_iInter₂.mpr fun Q hQ ↦ hvert ⟨Q, Finset.mem_insert_of_mem hQ⟩⟩
  obtain ⟨βstar, _, hβstar⟩ := hK₀_compact.inter_iInter_nonempty sublvl hsub_closed hfip
  refine (iInf_le _ βstar).trans (iSup₂_le fun P hP ↦ ?_)
  rw [hg_coe P hP βstar, EReal.coe_le_coe_iff]; exact mem_iInter.mp hβstar ⟨P, hP⟩

private lemma biSup_erealCvarObj_eq {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) :
    (⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, erealCvarObj P ε L β) =
      (β : EReal) +
        ((ENNReal.ofReal ε⁻¹ *
          ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
            ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P : ℝ≥0∞) : EReal) := by
  let A : Measure (EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ :=
    fun P ↦ ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P
  let c : ℝ≥0∞ := ENNReal.ofReal ε⁻¹
  have hmul_sup :
      c * (⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, A P) =
        ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, c * A P := by simp_rw [ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) ?_
  · rw [erealCvarObj_apply]
    exact add_le_add_right
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (mul_le_mul_right (le_biSup A hP) _)) (β : EReal)
  · obtain ⟨P₀, hP₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
    set z : EReal :=
      ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, erealCvarObj P ε L β
    have hβz : (β : EReal) ≤ z :=
      (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
        (le_biSup (fun P ↦ erealCvarObj P ε L β) hP₀)
    by_cases hz_top : z = ⊤
    · rw [hz_top]; exact le_top
    have hz_bot : z ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot β (le_bot_iff.mp (hb ▸ hβz))
    lift z to ℝ using ⟨hz_top, hz_bot⟩ with r hr
    have hrβ : 0 ≤ r - β := by linarith [EReal.coe_le_coe_iff.mp hβz]
    have hle_ofReal :
        (⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, c * A P) ≤ ENNReal.ofReal (r - β) := by
      refine iSup₂_le fun P hP ↦ ?_
      have hP_le : erealCvarObj P ε L β ≤ (r : EReal) := by
        rw [hr]; exact le_biSup (fun Q ↦ erealCvarObj Q ε L β) hP
      rw [erealCvarObj_apply] at hP_le
      have hcA_ne_top : c * A P ≠ ⊤ := fun ht ↦ by
        rw [ht, EReal.coe_ennreal_top, EReal.coe_add_top] at hP_le
        exact EReal.coe_ne_top r (top_le_iff.mp hP_le)
      rw [← ENNReal.ofReal_toReal hcA_ne_top, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hP_le
      exact (ENNReal.le_ofReal_iff_toReal_le hcA_ne_top hrβ).mpr (by linarith)
    rw [hmul_sup]
    exact (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_ofReal)
      (β : EReal)).trans_eq
      (by rw [EReal.coe_ennreal_ofReal, max_eq_left hrβ, ← EReal.coe_add, add_sub_cancel])

/-- **Stochastic saddle-point minimax interchange**: for `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`, and
measurable `L` (with zero growth assumptions), `erealWcCVaR μ S ε L` equals
`⨅ β : ℝ, ((β : EReal) + ((ENNReal.ofReal ε⁻¹ * ⨆ P ∈ meanCovAmbiguitySet μ S, ∫⁻ ξ,
ENNReal.ofReal (max (L ξ - β) 0) ∂P : ℝ≥0∞) : EReal))`. -/
theorem erealWcCVaR_eq_iInf_iSup {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Measurable L) :
    erealWcCVaR μ S ε L =
      ⨅ β : ℝ,
        ((β : EReal) +
          ((ENNReal.ofReal ε⁻¹ *
            ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
              ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P : ℝ≥0∞) : EReal)) := by
  rw [erealWcCVaR_eq_iInf_iSup_obj hS hε hL]
  exact iInf_congr fun β ↦ biSup_erealCvarObj_eq hS ε L β

/-- Under `S.PosSemidef` and `HasQuadGrowth L`, the image of `P ↦ ∫ ξ, max (L ξ - β) 0 ∂P` across
`ChanceConstrained.meanCovAmbiguitySet μ S` is nonempty and bounded above for every `β : ℝ`. -/
theorem nonempty_and_bddAbove_image_integral_max_of_hasQuadGrowth {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L) (β : ℝ) :
    ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) '' ChanceConstrained.meanCovAmbiguitySet μ S).Nonempty ∧
      BddAbove ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
        ChanceConstrained.meanCovAmbiguitySet μ S) := by
  refine ⟨(ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS).image _, ?_⟩
  rcases hL with ⟨hm, C, hC, hb⟩
  refine ⟨C * (1 + ‖μ‖ ^ 2 + S.trace) + |β|, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  have hInt := integrable_of_hasQuadGrowth ⟨hm, C, hC, hb⟩ hP
  calc (∫ ξ, max (L ξ - β) 0 ∂P)
    _ ≤ ∫ ξ, (|L ξ| + |β|) ∂P :=
        integral_mono (integrable_max_sub hInt β) (hInt.norm.add (integrable_const |β|)) fun ξ ↦
          max_le ((le_abs_self _).trans (abs_sub _ _)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∫ ξ, |L ξ| ∂P) + |β| := by
        rw [integral_add (f := fun ξ ↦ |L ξ|) (g := fun _ ↦ |β|) hInt.norm (integrable_const |β|),
          integral_const, probReal_univ, one_smul]
    _ ≤ C * (1 + ‖μ‖ ^ 2 + S.trace) + |β| := by
        linarith [integral_abs_le_of_hasQuadGrowth hm hb hP]

private lemma biSup_ofReal_integral_max_eq {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : HasQuadGrowth L) (β : ℝ) :
    (⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
        ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P) =
      ENNReal.ofReal (sSup ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
        ChanceConstrained.meanCovAmbiguitySet μ S)) := by
  obtain ⟨hne, hbdd⟩ := nonempty_and_bddAbove_image_integral_max_of_hasQuadGrowth μ hS hL β
  have hconv : ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
      ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P =
        ENNReal.ofReal (∫ ξ, max (L ξ - β) 0 ∂P) := fun P hP ↦
    (ofReal_integral_eq_lintegral_ofReal (integrable_max_sub_of_hasQuadGrowth hL hP β)
      (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) ?_
  · rw [hconv P hP]; exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨P, hP, rfl⟩)
  · obtain ⟨B, hB⟩ := hbdd
    have hsup_le : (⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
        ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P) ≤ ENNReal.ofReal B :=
      iSup₂_le fun P hP ↦ (hconv P hP).trans_le (ENNReal.ofReal_le_ofReal (hB ⟨P, hP, rfl⟩))
    have hne_top : (⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
        ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P) ≠ ⊤ :=
      (hsup_le.trans_lt ENNReal.ofReal_lt_top).ne
    refine (ENNReal.ofReal_le_iff_le_toReal hne_top).mpr (csSup_le hne ?_)
    rintro _ ⟨P, hP, rfl⟩
    have hle := ENNReal.toReal_mono hne_top
      (le_biSup (fun Q ↦ ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂Q) hP)
    rw [hconv P hP] at hle
    exact (ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ le_max_right _ _ :
        0 ≤ ∫ ξ, max (L ξ - β) 0 ∂P)).symm.trans_le hle

/-- Under `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`, and `HasQuadGrowth L`, the worst-case Rockafellar--
Uryasev objective range is bounded below by `wcCVaR μ S ε L`. -/
theorem bddBelow_range_wcCvarObj_of_hasQuadGrowth {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L) :
    BddBelow (Set.range fun β : ℝ ↦
      β + ε⁻¹ * sSup ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
        ChanceConstrained.meanCovAmbiguitySet μ S)) := by
  refine ⟨wcCVaR μ S ε L, ?_⟩; rintro _ ⟨β, rfl⟩
  obtain ⟨P₀, hP₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
  obtain ⟨_, hbdd⟩ := nonempty_and_bddAbove_image_integral_max_of_hasQuadGrowth μ hS hL β
  have hsSup_nn : 0 ≤ sSup ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
      ChanceConstrained.meanCovAmbiguitySet μ S) :=
    (integral_nonneg fun _ ↦ le_max_right _ _).trans (le_csSup hbdd ⟨P₀, hP₀, rfl⟩)
  rw [← EReal.coe_le_coe_iff, coe_wcCVaR hS hε hL, erealWcCVaR_eq_iInf_iSup hS hε hL.measurable]
  refine (iInf_le _ β).trans_eq ?_
  rw [biSup_ofReal_integral_max_eq μ hS hL β, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.1.le),
    EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (inv_nonneg.mpr hε.1.le) hsSup_nn),
    EReal.coe_add]

/-- **Real stochastic saddle-point minimax interchange**: under `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`,
and `HasQuadGrowth L`, `wcCVaR μ S ε L` equals
`sInf (Set.range fun β : ℝ ↦ β + ε⁻¹ * sSup ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
meanCovAmbiguitySet μ S))`. -/
theorem wcCVaR_eq_sInf_sSup {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : HasQuadGrowth L) :
    wcCVaR μ S ε L =
      sInf (Set.range fun β : ℝ ↦
        β + ε⁻¹ * sSup ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
          ChanceConstrained.meanCovAmbiguitySet μ S)) := by
  let ψ : ℝ → ℝ := fun β ↦ β + ε⁻¹ * sSup ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
    ChanceConstrained.meanCovAmbiguitySet μ S)
  obtain ⟨P₀, hP₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
  have hψ_coe : ∀ β : ℝ,
      ((β : EReal) + ((ENNReal.ofReal ε⁻¹ *
        ⨆ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
          ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P : ℝ≥0∞) : EReal)) = (ψ β : EReal) :=
    fun β ↦ by
      obtain ⟨_, hbdd⟩ := nonempty_and_bddAbove_image_integral_max_of_hasQuadGrowth μ hS hL β
      have hsSup_nn : 0 ≤ sSup ((fun P ↦ ∫ ξ, max (L ξ - β) 0 ∂P) ''
          ChanceConstrained.meanCovAmbiguitySet μ S) :=
        (integral_nonneg fun _ ↦ le_max_right _ _).trans (le_csSup hbdd ⟨P₀, hP₀, rfl⟩)
      rw [biSup_ofReal_integral_max_eq μ hS hL β, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.1.le),
        EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (inv_nonneg.mpr hε.1.le) hsSup_nn),
        ← EReal.coe_add]
  have hbdd := bddBelow_range_wcCvarObj_of_hasQuadGrowth μ hS hε hL
  refine le_antisymm (le_csInf (range_nonempty ψ) ?_) ?_
  · rintro _ ⟨β, rfl⟩
    rw [← EReal.coe_le_coe_iff, coe_wcCVaR hS hε hL, erealWcCVaR_eq_iInf_iSup hS hε hL.measurable]
    exact (iInf_le _ β).trans_eq (hψ_coe β)
  · rw [← EReal.coe_le_coe_iff, coe_wcCVaR hS hε hL, erealWcCVaR_eq_iInf_iSup hS hε hL.measurable]
    refine le_iInf fun β ↦ ?_
    rw [hψ_coe β, EReal.coe_le_coe_iff]
    exact csInf_le hbdd ⟨β, rfl⟩

end WorstCaseCVaRAndMinimax

end Papers.arxiv_2308_14265
