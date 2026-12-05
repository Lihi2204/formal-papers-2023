module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassandra Bird, Daniel Williamson, Sabina
   Leonelli, "On the meaning of uncertainty for ethical AI: philosophy and practice",
   arXiv:2309.05529 (v1), https://arxiv.org/abs/2309.05529v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2309_05529.Optimality

/-!
# Large-Sample Convergence of Posterior Belief Assessment and Resolved Uncertainty

Formalization of finite-sample mean-square error bounds, large-sample convergence of the Posterior
Belief Assessment (PBA) as the number of evaluated AI systems in every co-exchangeable class tends
to infinity, asymptotic convergence of adjusted variance and resolved uncertainty proportions, and
an infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ realization from Bird, Williamson, and
Leonelli, *"On the meaning of uncertainty for ethical AI: philosophy and practice"*
(`arXiv:2309.05529v1`). All results in this module are proved under standard Lean axioms.

## Main declarations

* **Finite-prefix ensemble truncations and PBA operators**:
  * `Papers.arxiv_2309_05529.truncResidual`, `Papers.arxiv_2309_05529.prefixSampleMean`,
    `Papers.arxiv_2309_05529.prefixClassUpdate`, `Papers.arxiv_2309_05529.prefixPbaAssessment`:
    finite-prefix restriction to `Fin (n i)` observations in each co-exchangeable class `i : ι` and
    corresponding sample means, updated class means, and Posterior Belief Assessment.
  * `Papers.arxiv_2309_05529.IsCoExchangeableResidual.truncResidual`,
    `Papers.arxiv_2309_05529.IsUncorrelatedDiscrepancy.truncResidual`: preservation of
    co-exchangeability and discrepancy orthogonality under finite-prefix truncation.
* **Explicit finite-sample mean-square error bounds**:
  * `Papers.arxiv_2309_05529.vecNormSq_prefixSampleMean_sub_eq`: exact identity
    `vecNormSq (prefixSampleMean μ R n i - μ i) = (n i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace`.
  * `Papers.arxiv_2309_05529.vecNormSq_sub_adjustedExpectation_prefixSampleMean_le`,
    `Papers.arxiv_2309_05529.vecNormSq_classMeanVec_sub_prefixClassUpdate_le`,
    `Papers.arxiv_2309_05529.vecNormSq_prefixPbaAssessment_sub_le`: explicit `O(∑ (n i)⁻¹)`
    mean-square bounds for single-class updates, joint `prefixClassUpdate`, and
    `prefixPbaAssessment`.
* **Large-sample convergence of PBA, adjusted variance, and resolved uncertainty**:
  * `Papers.arxiv_2309_05529.tendsto_prefixSampleMean`,
    `Papers.arxiv_2309_05529.tendsto_adjustedExpectation_prefixSampleMean`,
    `Papers.arxiv_2309_05529.tendsto_prefixClassUpdate`,
    `Papers.arxiv_2309_05529.tendsto_prefixPbaAssessment`,
    `Papers.arxiv_2309_05529.tendsto_prefixPbaAssessment_sum`: class sample mean, class update,
    and Posterior Belief Assessment convergence
    $P_{\mathcal{Z}}(X) \to \boldsymbol{A}\boldsymbol{\mu} + P(\boldsymbol{U})$ as $n_i \to \infty$
    for all $i$.
  * `Papers.arxiv_2309_05529.adjustedVariance_prefixClassUpdate_eq_add_varMatrix`,
    `Papers.arxiv_2309_05529.varMatrix_discrepancy_le_adjustedVariance_prefixClassUpdate`,
    `Papers.arxiv_2309_05529.tendsto_adjustedVariance_prefixClassUpdate`,
    `Papers.arxiv_2309_05529.prefix_resolvedUncertainty_le_maxResolvableUncertainty`,
    `Papers.arxiv_2309_05529.tendsto_resolvedUncertainty`: orthogonal variance decomposition,
    irresolvable discrepancy variance floor, maximum resolvable uncertainty bound, and asymptotic
    convergence of adjusted variance and `resolvedUncertainty` to `maxResolvableUncertainty`.
* **Infinite co-exchangeable Hilbert-space realization**:
  * `Papers.arxiv_2309_05529.exists_infinite_coExchangeable_convergence_lp`: concrete two-class
    infinite co-exchangeable ensemble in `lp (fun _ : ℕ ↦ ℝ) 2` with positive residual variance
    traces and non-degenerate convergence.

## Source correspondence

From `MainText.tex`:

* Lemma 3.2 (, lines 284–291) and Appendix B.3 (lines 671–680):
  `truncResidual`, `prefixSampleMean`, `prefixClassUpdate`, `prefixPbaAssessment`,
  `IsCoExchangeableResidual.truncResidual`, `IsUncorrelatedDiscrepancy.truncResidual`,
  `vecNormSq_prefixSampleMean_sub_eq`,
  `vecNormSq_sub_adjustedExpectation_prefixSampleMean_le`,
  `vecNormSq_classMeanVec_sub_prefixClassUpdate_le`,
  `vecNormSq_prefixPbaAssessment_sub_le`,
  `tendsto_prefixSampleMean`,
  `tendsto_adjustedExpectation_prefixSampleMean`,
  `tendsto_prefixClassUpdate`,
  `tendsto_prefixPbaAssessment`,
  `tendsto_prefixPbaAssessment_sum`,
  `exists_infinite_coExchangeable_convergence_lp`.
* Section 4.4 and Table 5 resolved uncertainty and irresolvable discrepancy variance
  (, lines 513–518):
  `adjustedVariance_prefixClassUpdate_eq_add_varMatrix`,
  `varMatrix_discrepancy_le_adjustedVariance_prefixClassUpdate`,
  `tendsto_adjustedVariance_prefixClassUpdate`,
  `prefix_resolvedUncertainty_le_maxResolvableUncertainty`,
  `tendsto_resolvedUncertainty`.

## Formalization Notes

None.
-/

public section

open Filter ProbabilityTheory Matrix
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2309_05529

/-! ### 1. Finite-prefix ensemble truncations and structural invariance -/

section PrefixCarriers

variable {H ι ρ : Type*}

/-- Restriction of an infinite class-indexed residual family `R : ι → ℕ → ρ → H` to its first
`n i` members `j : Fin (n i)` in each class `i : ι`. -/
def truncResidual (R : ι → ℕ → ρ → H) (n : ι → ℕ) (i : ι) (j : Fin (n i)) : ρ → H :=
  R i j.val

/-- Unfolding equation for `truncResidual`. -/
theorem truncResidual_def (R : ι → ℕ → ρ → H) (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    truncResidual R n i j = R i j.val := by
  rfl

/-- Coordinate evaluation of `truncResidual`. -/
@[simp, grind =]
theorem truncResidual_apply (R : ι → ℕ → ρ → H) (n : ι → ℕ) (i : ι) (j : Fin (n i)) (r : ρ) :
    truncResidual R n i j r = R i j.val r := by
  rfl

/-- Sample mean in class `i : ι` formed from the first `n i` ensemble estimates of `(μ, R)`. -/
noncomputable def prefixSampleMean [AddCommMonoid H] [Module ℝ H]
    (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (n : ι → ℕ) (i : ι) : ρ → H :=
  classSampleMean (aiEstimate μ (truncResidual R n)) i

/-- Unfolding equation for `prefixSampleMean`. -/
theorem prefixSampleMean_def [AddCommMonoid H] [Module ℝ H]
    (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (n : ι → ℕ) (i : ι) :
    prefixSampleMean μ R n i = classSampleMean (aiEstimate μ (truncResidual R n)) i := by
  rfl

/-- Coordinate evaluation of `prefixSampleMean`. -/
@[simp, grind =]
theorem prefixSampleMean_apply [AddCommMonoid H] [Module ℝ H]
    (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (n : ι → ℕ) (i : ι) (r : ρ) :
    prefixSampleMean μ R n i r =
      (n i : ℝ)⁻¹ • ∑ j : Fin (n i), (μ i r + R i j.val r) := by
  simp [prefixSampleMean]

/-- Joint sample-mean adjusted class mean vector formed from the finite prefix `n : ι → ℕ`. -/
noncomputable def prefixClassUpdate [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (n : ι → ℕ) : (ι × ρ) → H :=
  pbaClassUpdate u μ (truncResidual R n)

/-- Unfolding equation for `prefixClassUpdate`. -/
theorem prefixClassUpdate_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (n : ι → ℕ) :
    prefixClassUpdate u μ R n = pbaClassUpdate u μ (truncResidual R n) := by
  rfl

/-- Coordinate evaluation of `prefixClassUpdate`. -/
@[simp, grind =]
theorem prefixClassUpdate_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (n : ι → ℕ) (p : ι × ρ) :
    prefixClassUpdate u μ R n p = pbaClassUpdate u μ (truncResidual R n) p := by
  rfl

/-- Two-stage Posterior Belief Assessment of `X : τ → H` formed from the finite prefix
`n : ι → ℕ`. -/
noncomputable def prefixPbaAssessment {τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (X : τ → H) (n : ι → ℕ) : τ → H :=
  pbaAssessment u μ (truncResidual R n) X

/-- Unfolding equation for `prefixPbaAssessment`. -/
theorem prefixPbaAssessment_def {τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (X : τ → H) (n : ι → ℕ) :
    prefixPbaAssessment u μ R X n = pbaAssessment u μ (truncResidual R n) X := by
  rfl

/-- Coordinate evaluation of `prefixPbaAssessment`. -/
@[simp, grind =]
theorem prefixPbaAssessment_apply {τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (X : τ → H) (n : ι → ℕ) (t : τ) :
    prefixPbaAssessment u μ R X n t = pbaAssessment u μ (truncResidual R n) X t := by
  rfl

/-- Truncating an infinite co-exchangeable residual sequence to `Fin (n i)` in each class preserves
`IsCoExchangeableResidual`. -/
theorem IsCoExchangeableResidual.truncResidual [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H} {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) (n : ι → ℕ) :
    IsCoExchangeableResidual u μ (Papers.arxiv_2309_05529.truncResidual R n) := by
  obtain ⟨hprev, hμR, hRR, hvar⟩ := (isCoExchangeableResidual_iff u μ R).mp hR
  refine (isCoExchangeableResidual_iff u μ _).mpr ⟨fun i j ↦ hprev i j.val,
    fun k i j ↦ hμR k i j.val, fun i₁ j₁ i₂ j₂ hne ↦ ?_, fun i j₁ j₂ ↦ hvar i j₁.val j₂.val⟩
  refine hRR i₁ j₁.val i₂ j₂.val fun h ↦ hne ?_
  have hi : i₁ = i₂ := congrArg Sigma.fst h
  subst hi
  have hj : j₁.val = j₂.val := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk i₁) (Fin.ext hj)

/-- Truncating an infinite residual sequence to `Fin (n i)` in each class preserves
`IsUncorrelatedDiscrepancy`. -/
theorem IsUncorrelatedDiscrepancy.truncResidual [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H} {μ : ι → ρ → H} {R : ι → ℕ → ρ → H} {U : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U) (n : ι → ℕ) :
    IsUncorrelatedDiscrepancy u μ (Papers.arxiv_2309_05529.truncResidual R n) U := by
  obtain ⟨hUμ, hUR⟩ := (isUncorrelatedDiscrepancy_iff u μ R U).mp hU
  exact (isUncorrelatedDiscrepancy_iff u μ _ U).mpr ⟨hUμ, fun i j ↦ hUR i j.val⟩

end PrefixCarriers

/-! ### 2. Explicit finite-sample mean-square error bounds -/

section FiniteSampleBounds

variable {H ι ρ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma vecNormSq_sub_comm {τ : Type*} [Fintype τ] (X Y : τ → H) :
    vecNormSq (X - Y) = vecNormSq (Y - X) := by
  simp only [vecNormSq_def, Pi.sub_apply, norm_sub_rev]

private lemma covMatrix_sum_right_aux {β γ δ : Type*} (u : H) (X : γ → H)
    (s : Finset β) (Y : β → δ → H) :
    covMatrix u X (∑ b ∈ s, Y b) = ∑ b ∈ s, covMatrix u X (Y b) := by
  ext c d
  simp [Finset.sum_apply, Matrix.sum_apply, center_def, prevision_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib, inner_sum]

private lemma classSampleMean_eq_smul_sum_aux {κ : ι → Type*} [∀ a, Fintype (κ a)]
    (Z : (i : ι) → κ i → ρ → H) (i : ι) :
    classSampleMean Z i = (Fintype.card (κ i) : ℝ)⁻¹ • ∑ j : κ i, Z i j := by
  ext r
  simp [classSampleMean_apply, Finset.sum_apply]

private lemma prefixSampleMean_sub_eq_classSampleMean
    (μ : ι → ρ → H) (R : ι → ℕ → ρ → H) (n : ι → ℕ) {i : ι} (hn : 0 < n i) :
    prefixSampleMean μ R n i - μ i = classSampleMean (truncResidual R n) i := by
  have hn0 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext r
  simp only [Pi.sub_apply, prefixSampleMean_apply, classSampleMean_apply, truncResidual_apply,
    Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0, one_smul, add_sub_cancel_left]

/-- Exact finite-sample mean-square error of the class-`i` sample mean: whenever `0 < n i`,
`vecNormSq (prefixSampleMean μ R n i - μ i) = (n i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace`. -/
theorem vecNormSq_prefixSampleMean_sub_eq [Fintype ρ]
    {u : H} {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) (n : ι → ℕ) {i : ι} (hn : 0 < n i) :
    vecNormSq (prefixSampleMean μ R n i - μ i) =
      (n i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace := by
  have : Nonempty (Fin (n i)) := ⟨⟨0, hn⟩⟩
  let Rₙ := truncResidual R n
  have hRₙ : IsCoExchangeableResidual u μ Rₙ := hR.truncResidual n
  obtain ⟨hprev, hμR, _, hvar⟩ := (isCoExchangeableResidual_iff u μ R).mp hR
  have hsub := prefixSampleMean_sub_eq_classSampleMean μ R n hn
  have hprev_mean : vecPrevision u (classSampleMean Rₙ i) = 0 := by
    ext r
    have hr : ∀ j : Fin (n i), prevision u (R i j.val r) = 0 := fun j ↦ by
      simpa only [vecPrevision_apply, Pi.zero_apply] using congrFun (hprev i j.val) r
    simp [Rₙ, classSampleMean_apply, prevision_smul, prevision_sum, hr]
  have hcov0 : covMatrix u (μ i) (classSampleMean Rₙ i) = 0 := by
    rw [classSampleMean_eq_smul_sum_aux, covMatrix_smul_right, covMatrix_sum_right_aux]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    exact hμR i i j.val
  have hadd : prefixSampleMean μ R n i = μ i + classSampleMean Rₙ i :=
    eq_add_of_sub_eq' hsub
  have hvar1 : varMatrix u (prefixSampleMean μ R n i) =
      varMatrix u (μ i) + varMatrix u (classSampleMean Rₙ i) := by
    rw [hadd, varMatrix_add_of_covMatrix_eq_zero u hcov0]
  have hvar2 := varMatrix_classSampleMean hRₙ i ⟨0, hn⟩
  rw [← prefixSampleMean_def, Fintype.card_fin] at hvar2
  have hvar_eq : varMatrix u (classSampleMean Rₙ i) = (n i : ℝ)⁻¹ • varMatrix u (R i 0) := by
    have hcancel := add_left_cancel (hvar1.symm.trans hvar2)
    simpa only [Rₙ, truncResidual_def, hvar i 0 0] using hcancel
  rw [hsub, vecNormSq_eq_trace_varMatrix_of_vecPrevision_eq_zero u hprev_mean, hvar_eq,
    Matrix.trace_smul, smul_eq_mul]

/-- Finite-sample mean-square error bound for the single-class sample-mean adjustment
`adjustedExpectation u (prefixSampleMean μ R n i) (μ i)` when `0 < n i`. -/
theorem vecNormSq_sub_adjustedExpectation_prefixSampleMean_le [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) (n : ι → ℕ) {i : ι} (hn : 0 < n i) :
    vecNormSq (μ i - adjustedExpectation u (prefixSampleMean μ R n i) (μ i)) ≤
      (n i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace := by
  have hle := vecNormSq_sub_adjustedExpectation_le hu (prefixSampleMean μ R n i) (μ i)
    0 (1 : Matrix ρ ρ ℝ)
  have hid : (fun r ↦ (0 : ρ → ℝ) r • u + matAction (1 : Matrix ρ ρ ℝ)
      (prefixSampleMean μ R n i) r) = prefixSampleMean μ R n i := by
    ext r
    rw [Pi.zero_apply, zero_smul, zero_add, matAction_one]
  rw [hid] at hle
  rw [vecNormSq_sub_comm (μ i) (prefixSampleMean μ R n i)] at hle
  exact hle.trans_eq (vecNormSq_prefixSampleMean_sub_eq hR n hn)

/-- Finite-sample mean-square error bound for `prefixClassUpdate u μ R n` across all classes when
`∀ i, 0 < n i`. -/
theorem vecNormSq_classMeanVec_sub_prefixClassUpdate_le
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) {n : ι → ℕ} (hn : ∀ i, 0 < n i) :
    vecNormSq (classMeanVec μ - prefixClassUpdate u μ R n) ≤
      ∑ i : ι, (n i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace := by
  rw [prefixClassUpdate_def, pbaClassUpdate_def]
  have hle := vecNormSq_sub_adjustedExpectation_le hu
    (sampleMeanVec (aiEstimate μ (truncResidual R n))) (classMeanVec μ)
    0 (1 : Matrix (ι × ρ) (ι × ρ) ℝ)
  have hid : (fun p ↦ (0 : (ι × ρ) → ℝ) p • u + matAction (1 : Matrix (ι × ρ) (ι × ρ) ℝ)
      (sampleMeanVec (aiEstimate μ (truncResidual R n))) p) =
      sampleMeanVec (aiEstimate μ (truncResidual R n)) := by
    ext p
    rw [Pi.zero_apply, zero_smul, zero_add, matAction_one]
  rw [hid] at hle
  refine hle.trans_eq ?_
  rw [vecNormSq_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (∑ r : ρ, ‖(classMeanVec μ - sampleMeanVec (aiEstimate μ (truncResidual R n)))
      (i, r)‖ ^ 2) = vecNormSq (prefixSampleMean μ R n i - μ i) := by
    simp only [vecNormSq_def, Pi.sub_apply, classMeanVec_apply, sampleMeanVec_apply,
      prefixSampleMean_def, norm_sub_rev]
  rw [hi, vecNormSq_prefixSampleMean_sub_eq hR n (hn i)]

/-- Finite-sample mean-square error bound for `prefixPbaAssessment u μ R X n` relative to its
infinite-ensemble limit `matAction (blockRowMatrix A) (classMeanVec μ) +
fun r ↦ prevision u (U r) • u`. -/
theorem vecNormSq_prefixPbaAssessment_sub_le
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H} {n : ι → ℕ}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (hn : ∀ i, 0 < n i) :
    vecNormSq (prefixPbaAssessment u μ R X n -
      (matAction (blockRowMatrix A) (classMeanVec μ) + fun r ↦ prevision u (U r) • u)) ≤
      (∑ r : ρ, ∑ k : ι × ρ, (blockRowMatrix A r k) ^ 2) *
        ∑ i : ι, (n i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace := by
  have hrep : prefixPbaAssessment u μ R X n =
      matAction (blockRowMatrix A) (prefixClassUpdate u μ R n) +
        fun r ↦ prevision u (U r) • u := by
    rw [prefixPbaAssessment_def, prefixClassUpdate_def]
    exact pbaAssessment_eq_matAction_pbaClassUpdate_add hu (hU.truncResidual n) hX
  have hdiff : prefixPbaAssessment u μ R X n -
      (matAction (blockRowMatrix A) (classMeanVec μ) + fun r ↦ prevision u (U r) • u) =
      matAction (blockRowMatrix A) (prefixClassUpdate u μ R n - classMeanVec μ) := by
    rw [hrep]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, add_sub_add_right_eq_sub, matAction_apply,
      smul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  refine (vecNormSq_matAction_le (blockRowMatrix A) _).trans ?_
  rw [vecNormSq_sub_comm]
  refine mul_le_mul_of_nonneg_left
    (vecNormSq_classMeanVec_sub_prefixClassUpdate_le hu hR hn) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end FiniteSampleBounds

/-! ### 3. Large-sample convergence of PBA, adjusted variance, and resolved uncertainty -/

section AsymptoticConvergence

variable {α H ι ρ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma tendsto_pi_of_tendsto_vecNormSq_sub_zero {τ : Type*} [Fintype τ]
    {l : Filter α} {F : α → τ → H} {L : τ → H}
    (h : Tendsto (fun a ↦ vecNormSq (F a - L)) l (𝓝 0)) :
    Tendsto F l (𝓝 L) := by
  rw [tendsto_pi_nhds]
  intro t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun a ↦ Real.sqrt (vecNormSq (F a - L))) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun a ↦ norm_nonneg _) (fun a ↦ ?_)
  have hle_sum : ‖F a t - L t‖ ^ 2 ≤ vecNormSq (F a - L) := by
    rw [vecNormSq_def]
    simpa only [Pi.sub_apply] using
      Finset.single_le_sum (f := fun s : τ ↦ ‖(F a - L) s‖ ^ 2)
        (fun s _ ↦ sq_nonneg _) (Finset.mem_univ t)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle_sum

private lemma tendsto_inv_nat_mul_zero {l : Filter α} {m : α → ℕ}
    (hm : Tendsto m l atTop) (c : ℝ) :
    Tendsto (fun a ↦ (m a : ℝ)⁻¹ * c) l (𝓝 0) := by
  have hinv : Tendsto (fun a ↦ (m a : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  simpa only [zero_mul] using hinv.mul_const c

private lemma tendsto_sum_zero_aux {ι' : Type*} (s : Finset ι') {l : Filter α}
    {f : ι' → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa only [add_zero] using
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- As the sample size `n a i` in co-exchangeable class `i` tends to infinity, the class sample
mean `prefixSampleMean μ R (n a) i` converges in `H^ρ` to the class mean `μ i`. -/
theorem tendsto_prefixSampleMean [Finite ρ]
    {u : H} {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) {l : Filter α} {n : α → ι → ℕ}
    (i : ι) (hni : Tendsto (fun a ↦ n a i) l atTop) :
    Tendsto (fun a ↦ prefixSampleMean μ R (n a) i) l (𝓝 (μ i)) := by
  cases nonempty_fintype ρ
  refine tendsto_pi_of_tendsto_vecNormSq_sub_zero ?_
  have hpos : ∀ᶠ a in l, 0 < n a i := hni.eventually_gt_atTop 0
  refine (tendsto_inv_nat_mul_zero hni (varMatrix u (R i 0)).trace).congr' ?_
  filter_upwards [hpos] with a ha
  exact (vecNormSq_prefixSampleMean_sub_eq hR (n a) ha).symm

/-- As `n a i → ∞`, the single-class sample-mean adjusted expectation
`adjustedExpectation u (prefixSampleMean μ R (n a) i) (μ i)` converges in `H^ρ` to `μ i`. -/
theorem tendsto_adjustedExpectation_prefixSampleMean [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) {l : Filter α} {n : α → ι → ℕ}
    (i : ι) (hni : Tendsto (fun a ↦ n a i) l atTop) :
    Tendsto (fun a ↦ adjustedExpectation u (prefixSampleMean μ R (n a) i) (μ i)) l
      (𝓝 (μ i)) := by
  refine tendsto_pi_of_tendsto_vecNormSq_sub_zero ?_
  have hpos : ∀ᶠ a in l, 0 < n a i := hni.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_nat_mul_zero hni (varMatrix u (R i 0)).trace)
    (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
  filter_upwards [hpos] with a ha
  rw [vecNormSq_sub_comm]
  exact vecNormSq_sub_adjustedExpectation_prefixSampleMean_le hu hR (n a) ha

/-- As `n a i → ∞` in every class `i : ι`, the joint updated class mean vector
`prefixClassUpdate u μ R (n a)` converges in `H^(ι × ρ)` to `classMeanVec μ`. -/
theorem tendsto_prefixClassUpdate [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) {l : Filter α} {n : α → ι → ℕ}
    (hn : ∀ i, Tendsto (fun a ↦ n a i) l atTop) :
    Tendsto (fun a ↦ prefixClassUpdate u μ R (n a)) l (𝓝 (classMeanVec μ)) := by
  refine tendsto_pi_of_tendsto_vecNormSq_sub_zero ?_
  have hpos : ∀ᶠ a in l, ∀ i : ι, 0 < n a i :=
    Filter.eventually_all.mpr fun i ↦ (hn i).eventually_gt_atTop 0
  have hsum : Tendsto (fun a ↦ ∑ i : ι, (n a i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace) l (𝓝 0) :=
    tendsto_sum_zero_aux Finset.univ fun i _ ↦
      tendsto_inv_nat_mul_zero (hn i) (varMatrix u (R i 0)).trace
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
  filter_upwards [hpos] with a ha
  rw [vecNormSq_sub_comm]
  exact vecNormSq_classMeanVec_sub_prefixClassUpdate_le hu hR ha

/-- **Large-sample convergence of Posterior Belief Assessment**: as `n a i → ∞` in every
co-exchangeable class `i : ι`, `prefixPbaAssessment u μ R X (n a)` converges in `H^ρ` to
`matAction (blockRowMatrix A) (classMeanVec μ) + fun r ↦ prevision u (U r) • u`. -/
theorem tendsto_prefixPbaAssessment [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    {l : Filter α} {n : α → ι → ℕ}
    (hn : ∀ i, Tendsto (fun a ↦ n a i) l atTop) :
    Tendsto (fun a ↦ prefixPbaAssessment u μ R X (n a)) l
      (𝓝 (matAction (blockRowMatrix A) (classMeanVec μ) + fun r ↦ prevision u (U r) • u)) := by
  refine tendsto_pi_of_tendsto_vecNormSq_sub_zero ?_
  have hpos : ∀ᶠ a in l, ∀ i : ι, 0 < n a i :=
    Filter.eventually_all.mpr fun i ↦ (hn i).eventually_gt_atTop 0
  have hsum : Tendsto (fun a ↦ ∑ i : ι, (n a i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace) l (𝓝 0) :=
    tendsto_sum_zero_aux Finset.univ fun i _ ↦
      tendsto_inv_nat_mul_zero (hn i) (varMatrix u (R i 0)).trace
  have hbound : Tendsto (fun a ↦ (∑ r : ρ, ∑ k : ι × ρ, (blockRowMatrix A r k) ^ 2) *
      ∑ i : ι, (n a i : ℝ)⁻¹ * (varMatrix u (R i 0)).trace) l (𝓝 0) := by
    simpa only [mul_zero] using hsum.const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
  filter_upwards [hpos] with a ha
  exact vecNormSq_prefixPbaAssessment_sub_le hu hR hU hX ha

/-- Sum-over-classes form of Posterior Belief Assessment convergence: when
`X = ∑ i, matAction (A i) (μ i) + U` and `n a i → ∞` for all `i : ι`,
`prefixPbaAssessment u μ R X (n a)` converges to `∑ i, matAction (A i) (μ i) + E_u(U) u`. -/
theorem tendsto_prefixPbaAssessment_sum [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = ∑ i, matAction (A i) (μ i) + U)
    {l : Filter α} {n : α → ι → ℕ}
    (hn : ∀ i, Tendsto (fun a ↦ n a i) l atTop) :
    Tendsto (fun a ↦ prefixPbaAssessment u μ R X (n a)) l
      (𝓝 (∑ i, matAction (A i) (μ i) + fun r ↦ prevision u (U r) • u)) := by
  rw [← matAction_blockRowMatrix] at hX ⊢
  exact tendsto_prefixPbaAssessment hu hR hU hX hn

/-! ### 4. Orthogonal adjusted-variance decomposition and resolved uncertainty -/

/-- Orthogonal decomposition of the finite-sample PBA adjusted variance into model-class
estimation variance plus the irresolvable discrepancy variance `varMatrix u U`. -/
theorem adjustedVariance_prefixClassUpdate_eq_add_varMatrix
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) (n : ι → ℕ) :
    adjustedVariance u (prefixClassUpdate u μ R n) X =
      varMatrix u (matAction (blockRowMatrix A) (classMeanVec μ - prefixClassUpdate u μ R n)) +
        varMatrix u U := by
  obtain ⟨hUμ, hUR⟩ := (isUncorrelatedDiscrepancy_iff u μ R U).mp hU
  have hrep : adjustedExpectation u (prefixClassUpdate u μ R n) X =
      matAction (blockRowMatrix A) (prefixClassUpdate u μ R n) +
        fun r ↦ prevision u (U r) • u := by
    rw [prefixClassUpdate_def, ← pbaAssessment_def]
    exact pbaAssessment_eq_matAction_pbaClassUpdate_add hu (hU.truncResidual n) hX
  have hdiff : X - adjustedExpectation u (prefixClassUpdate u μ R n) X =
      matAction (blockRowMatrix A) (classMeanVec μ - prefixClassUpdate u μ R n) +
        vecCenter u U := by
    rw [hrep, hX]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, vecCenter_apply, center_def, matAction_apply,
      smul_sub, Finset.sum_sub_distrib]
    abel
  have hU_mu : covMatrix u U (classMeanVec μ) = 0 := by
    ext r p
    simpa only [covMatrix_apply, classMeanVec_apply, Matrix.zero_apply] using
      congrFun (congrFun (hUμ p.1) r) p.2
  have hU_Zbar : covMatrix u U (sampleMeanVec (aiEstimate μ (truncResidual R n))) = 0 := by
    ext r q
    have h0 : covMatrix u U (classSampleMean (aiEstimate μ (truncResidual R n)) q.1) = 0 := by
      rw [classSampleMean_eq_smul_sum_aux, covMatrix_smul_right, covMatrix_sum_right_aux]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
      have hadd_ai : aiEstimate μ (truncResidual R n) q.1 j = μ q.1 + R q.1 j.val := by
        ext s
        simp
      rw [hadd_ai, covMatrix_add_right, hUμ q.1, hUR q.1 j.val, add_zero]
    simpa only [sampleMeanVec_apply, covMatrix_apply, Matrix.zero_apply] using
      congrFun (congrFun h0 r) q.2
  have hU_upd : covMatrix u U (prefixClassUpdate u μ R n) = 0 := by
    rw [prefixClassUpdate_def, pbaClassUpdate_def,
      covMatrix_right_adjustedExpectation hu U _ (classMeanVec μ), hU_Zbar,
      Matrix.zero_mul, Matrix.zero_mul]
  have horth : covMatrix u
      (matAction (blockRowMatrix A) (classMeanVec μ - prefixClassUpdate u μ R n))
      (vecCenter u U) = 0 := by
    rw [covMatrix_vecCenter_right hu, ← covMatrix_transpose, covMatrix_matAction_right,
      covMatrix_sub_right, hU_mu, hU_upd, sub_self, Matrix.zero_mul, Matrix.transpose_zero]
  have hvarU : varMatrix u (vecCenter u U) = varMatrix u U := by
    rw [varMatrix_def, covMatrix_vecCenter_left hu, covMatrix_vecCenter_right hu, ← varMatrix_def]
  rw [← varMatrix_sub_adjustedExpectation_eq hu, hdiff,
    varMatrix_add_of_covMatrix_eq_zero u horth, hvarU]

/-- For every coordinate `r : ρ` and finite sample-size tuple `n : ι → ℕ`, the PBA adjusted
variance is bounded below by the discrepancy variance `varMatrix u U r r`. -/
theorem varMatrix_discrepancy_le_adjustedVariance_prefixClassUpdate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) (n : ι → ℕ) (r : ρ) :
    varMatrix u U r r ≤ adjustedVariance u (prefixClassUpdate u μ R n) X r r := by
  rw [adjustedVariance_prefixClassUpdate_eq_add_varMatrix hu hU hX n, Matrix.add_apply]
  have hdiag : 0 ≤ varMatrix u
      (matAction (blockRowMatrix A) (classMeanVec μ - prefixClassUpdate u μ R n)) r r := by
    rw [varMatrix_apply, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  linarith

private lemma continuous_varMatrix {τ : Type*} (u : H) :
    Continuous (fun Y : τ → H ↦ varMatrix u Y) := by
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
  have hc : ∀ t : τ, Continuous (fun Y : τ → H ↦ center u (Y t)) := fun t ↦ by
    have h1 : Continuous (fun Y : τ → H ↦ Y t - ⟪Y t, u⟫_ℝ • u) :=
      (continuous_apply t).sub (((continuous_apply t).inner continuous_const).smul
        continuous_const)
    simpa only [center_def, prevision_def] using h1
  simpa only [varMatrix_apply] using (hc r).inner (hc s)

/-- As `n a i → ∞` in every co-exchangeable class `i : ι`, the PBA adjusted variance matrix
`adjustedVariance u (prefixClassUpdate u μ R (n a)) X` converges entrywise to `varMatrix u U`. -/
theorem tendsto_adjustedVariance_prefixClassUpdate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    {l : Filter α} {n : α → ι → ℕ}
    (hn : ∀ i, Tendsto (fun a ↦ n a i) l atTop) :
    Tendsto (fun a ↦ adjustedVariance u (prefixClassUpdate u μ R (n a)) X) l
      (𝓝 (varMatrix u U)) := by
  have hpba := tendsto_prefixPbaAssessment hu hR hU hX hn
  have hsub : Tendsto (fun a ↦ X - prefixPbaAssessment u μ R X (n a)) l
      (𝓝 (vecCenter u U)) := by
    have hlim : X - (matAction (blockRowMatrix A) (classMeanVec μ) +
        fun r ↦ prevision u (U r) • u) = vecCenter u U := by
      rw [hX]
      ext r
      simp only [Pi.sub_apply, Pi.add_apply, vecCenter_apply, center_def]
      abel
    rw [← hlim]
    exact tendsto_const_nhds.sub hpba
  have hvar : Tendsto (fun a ↦ varMatrix u (X - prefixPbaAssessment u μ R X (n a))) l
      (𝓝 (varMatrix u (vecCenter u U))) := by
    simpa only [Function.comp_def] using
      ((continuous_varMatrix u).tendsto (vecCenter u U)).comp hsub
  have hvarU : varMatrix u (vecCenter u U) = varMatrix u U := by
    rw [varMatrix_def, covMatrix_vecCenter_left hu, covMatrix_vecCenter_right hu, ← varMatrix_def]
  rw [hvarU] at hvar
  refine hvar.congr fun a ↦ ?_
  rw [prefixPbaAssessment_def, pbaAssessment_def, varMatrix_sub_adjustedExpectation_eq hu,
    ← prefixClassUpdate_def]

/-- For any finite sample sizes `n : ι → ℕ` and coordinate `r : ρ` with `0 < varMatrix u X r r`,
the resolved uncertainty `resolvedUncertainty u μ (truncResidual R n) X r` never exceeds
`maxResolvableUncertainty u U X r`. -/
theorem prefix_resolvedUncertainty_le_maxResolvableUncertainty
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H} {r : ρ}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (hpos : 0 < varMatrix u X r r) (n : ι → ℕ) :
    resolvedUncertainty u μ (truncResidual R n) X r ≤ maxResolvableUncertainty u U X r :=
  resolvedUncertainty_le_maxResolvableUncertainty hu (hU.truncResidual n) hX hpos

/-- As `n a i → ∞` in every co-exchangeable class `i : ι`, `resolvedUncertainty` converges in
every coordinate `r : ρ` with `0 < varMatrix u X r r` to `maxResolvableUncertainty u U X r`. -/
theorem tendsto_resolvedUncertainty
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : ι → ℕ → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H} {r : ρ}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (hpos : 0 < varMatrix u X r r)
    {l : Filter α} {n : α → ι → ℕ}
    (hn : ∀ i, Tendsto (fun a ↦ n a i) l atTop) :
    Tendsto (fun a ↦ resolvedUncertainty u μ (truncResidual R (n a)) X r) l
      (𝓝 (maxResolvableUncertainty u U X r)) := by
  have hadj := tendsto_adjustedVariance_prefixClassUpdate hu hR hU hX hn
  have hdiag : Tendsto (fun a ↦ adjustedVariance u (prefixClassUpdate u μ R (n a)) X r r) l
      (𝓝 (varMatrix u U r r)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hadj) r)) r
  have hdiv : Tendsto (fun a ↦ adjustedVariance u (prefixClassUpdate u μ R (n a)) X r r /
      varMatrix u X r r) l (𝓝 (varMatrix u U r r / varMatrix u X r r)) := by
    simpa only [Pi.div_def] using hdiag.div tendsto_const_nhds hpos.ne'
  simpa only [resolvedUncertainty_apply, prefixClassUpdate_def, maxResolvableUncertainty_apply]
    using tendsto_const_nhds.sub hdiv

end AsymptoticConvergence

/-! ### 5. Infinite co-exchangeable sequence realization in $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section InfiniteWitness

private abbrev SeqHilbert := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def seqBasis (k : ℕ) : SeqHilbert :=
  lp.single 2 k (1 : ℝ)

private lemma inner_seqBasis (a b : ℕ) :
    ⟪seqBasis a, seqBasis b⟫_ℝ = if a = b then 1 else 0 := by
  rw [seqBasis, seqBasis, lp.inner_single_left, lp.single_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

private lemma norm_seqBasis (a : ℕ) : ‖seqBasis a‖ = 1 := by
  simp [seqBasis, lp.norm_single]

private lemma center_seqBasis_of_ne_zero {a : ℕ} (ha : a ≠ 0) :
    center (seqBasis 0) (seqBasis a) = seqBasis a := by
  have h0 : ⟪seqBasis a, seqBasis 0⟫_ℝ = 0 := by
    rw [inner_seqBasis]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h ha
  rw [center_def, prevision_def, h0, zero_smul, sub_zero]

private noncomputable def witnessMu : Fin 2 → Fin 1 → SeqHilbert :=
  fun i _ ↦ seqBasis (2 + i.val)

private noncomputable def witnessRes : Fin 2 → ℕ → Fin 1 → SeqHilbert :=
  fun i j _ ↦ seqBasis (4 + 2 * j + i.val)

private noncomputable def witnessDiscrepancy : Fin 1 → SeqHilbert :=
  fun _ ↦ seqBasis 1 + seqBasis 0

/-- **Non-vacuity of infinite co-exchangeable PBA convergence**: in `lp (fun _ : ℕ ↦ ℝ) 2`, there
exist a unit reference vector `u`, two co-exchangeable classes with means `μ` and infinite residual
sequences `R`, weights `A`, discrepancy `U`, and target `X = matAction (blockRowMatrix A)
(classMeanVec μ) + U` satisfying `IsCoExchangeableResidual u μ R`,
`IsUncorrelatedDiscrepancy u μ R U`, positive residual variance traces
`0 < (varMatrix u (R i 0)).trace` in both classes, non-constant finite-sample means
(`prefixSampleMean μ R (fun _ ↦ 1) 0 ≠ μ 0`), and large-sample convergence of both
`prefixPbaAssessment` and `adjustedVariance`. -/
theorem exists_infinite_coExchangeable_convergence_lp :
    ∃ (u : lp (fun _ : ℕ ↦ ℝ) 2)
      (μ : Fin 2 → Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2)
      (R : Fin 2 → ℕ → Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2)
      (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (U X : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2),
      ‖u‖ = 1 ∧
      IsCoExchangeableResidual u μ R ∧
      IsUncorrelatedDiscrepancy u μ R U ∧
      X = matAction (blockRowMatrix A) (classMeanVec μ) + U ∧
      (∀ i : Fin 2, 0 < (varMatrix u (R i 0)).trace) ∧
      0 < varMatrix u U 0 0 ∧
      prefixSampleMean μ R (fun _ ↦ 1) 0 ≠ μ 0 ∧
      Tendsto (fun k : ℕ ↦ prefixPbaAssessment u μ R X (fun _ ↦ k + 1)) atTop
        (𝓝 (matAction (blockRowMatrix A) (classMeanVec μ) +
          fun r ↦ prevision u (U r) • u)) ∧
      Tendsto (fun k : ℕ ↦ adjustedVariance u
        (prefixClassUpdate u μ R (fun _ ↦ k + 1)) X) atTop (𝓝 (varMatrix u U)) := by
  let u : SeqHilbert := seqBasis 0
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let X : Fin 1 → SeqHilbert := matAction (blockRowMatrix A) (classMeanVec witnessMu) +
    witnessDiscrepancy
  have hu : ‖u‖ = 1 := norm_seqBasis 0
  have hcent_mu : ∀ k : Fin 2, center u (witnessMu k 0) = seqBasis (2 + k.val) := fun k ↦
    center_seqBasis_of_ne_zero (by omega)
  have hcent_res : ∀ (i : Fin 2) (j : ℕ),
      center u (witnessRes i j 0) = seqBasis (4 + 2 * j + i.val) := fun i j ↦
    center_seqBasis_of_ne_zero (by omega)
  have hcent_U : center u (witnessDiscrepancy 0) = seqBasis 1 := by
    have hprevU : prevision u (witnessDiscrepancy 0) = 1 := by
      simp [u, witnessDiscrepancy, prevision_def, inner_add_left, inner_seqBasis, norm_seqBasis]
    rw [center_def, hprevU, one_smul]
    simp [u, witnessDiscrepancy]
  have hR : IsCoExchangeableResidual u witnessMu witnessRes := by
    refine (isCoExchangeableResidual_iff u witnessMu witnessRes).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      ext r
      fin_cases r
      simp [u, witnessRes, vecPrevision_apply, prevision_def, inner_seqBasis]
    · intro k i j
      ext r s
      fin_cases r
      fin_cases s
      have hne : 2 + k.val ≠ 4 + 2 * j + i.val := by omega
      simp [covMatrix_apply, hcent_mu, hcent_res, inner_seqBasis, hne]
    · intro i₁ j₁ i₂ j₂ hne
      ext r s
      fin_cases r
      fin_cases s
      have hidx : 4 + 2 * j₁ + i₁.val ≠ 4 + 2 * j₂ + i₂.val := by
        intro heq
        have hi : i₁.val = i₂.val := by omega
        have hj : j₁ = j₂ := by omega
        have hi' : i₁ = i₂ := Fin.ext hi
        subst hi' hj
        exact hne rfl
      simp [covMatrix_apply, hcent_res, inner_seqBasis, hidx]
    · intro i j₁ j₂
      ext r s
      fin_cases r
      fin_cases s
      simp [varMatrix_apply, hcent_res, norm_seqBasis]
  have hU : IsUncorrelatedDiscrepancy u witnessMu witnessRes witnessDiscrepancy := by
    refine (isUncorrelatedDiscrepancy_iff u witnessMu witnessRes witnessDiscrepancy).mpr ⟨?_, ?_⟩
    · intro i
      ext r s
      fin_cases r
      fin_cases s
      have hne : (1 : ℕ) ≠ 2 + i.val := by omega
      simp [covMatrix_apply, hcent_U, hcent_mu, inner_seqBasis, hne]
    · intro i j
      ext r s
      fin_cases r
      fin_cases s
      have hne : (1 : ℕ) ≠ 4 + 2 * j + i.val := by omega
      simp [covMatrix_apply, hcent_U, hcent_res, inner_seqBasis, hne]
  have hn : ∀ _ : Fin 2, Tendsto (fun k : ℕ ↦ k + 1) atTop atTop := fun _ ↦
    tendsto_add_atTop_nat 1
  refine ⟨u, witnessMu, witnessRes, A, witnessDiscrepancy, X, hu, hR, hU, rfl, ?_, ?_, ?_,
    tendsto_prefixPbaAssessment hu hR hU rfl hn,
    tendsto_adjustedVariance_prefixClassUpdate hu hR hU rfl hn⟩
  · intro i
    simp [Matrix.trace, varMatrix_apply, hcent_res, norm_seqBasis]
  · simp [varMatrix_apply, hcent_U, norm_seqBasis]
  · intro heq
    have h0 := congrFun heq 0
    simp only [prefixSampleMean_apply, Nat.cast_one, inv_one, one_smul, Fin.sum_univ_one,
      Fin.val_zero] at h0
    have h4 : witnessRes 0 0 0 = 0 := by
      simpa only [add_sub_cancel_left, sub_self] using congrArg (· - witnessMu 0 0) h0
    have hnorm := congrArg Norm.norm h4
    simp only [witnessRes, norm_seqBasis, norm_zero] at hnorm
    norm_num at hnorm

end InfiniteWitness

end Papers.arxiv_2309_05529
