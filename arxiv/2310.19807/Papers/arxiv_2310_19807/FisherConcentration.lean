module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.SampleComplexity

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Frobenius Concentration, Vanishing Ridge Damping, and Empirical Measurability

Elementary fourth-moment Frobenius concentration for federated empirical Fisher matrices on general
probability measure spaces, vanishing ridge damping `dampedReg G N B = G^2 / √(N * B)`, and
Borel measurability and square-integrability of empirical policy gradient and Fisher estimators.

## Main declarations

- **Frobenius inner product and 4th-moment concentration**: `frobInner`, `frobNormSq`,
  `frobInner_sq_le`, `norm_matVec_sq_le_frobNormSq`, `inner_matVec_ge_half_of_frobNormSq_le`,
  `frobNormSq_sampleFisherMatrix`, `abs_sampleFisherMatrix_apply_le`,
  `frobNormSq_convex_comb_le`, `HasIsolatedIndex`, `expected_frobNormSq_sq_avg_le`,
  `federated_fisher_frob_fourth_moment_le`.
- **Damping, measurability, and integrability**: `dampedReg`, `npgDampedSampleConst`,
  `measurable_samplePolicyGrad`, `measurable_sampleFisherMatrix`, `measurable_agentEmpiricalGrad`,
  `measurable_fedEmpiricalGrad`, `measurable_agentEmpiricalFisher`, `measurable_fedEmpiricalFisher`,
  `fedEmpiricalFisher_reg_eq_add`, `integrable_sampleFisherMatrix_entry`,
  `inner_matVec_le_of_unbiased_sampleFisherMatrix`, `unbiased_matVec_sampleFisherMatrix`,
  `integrable_fedEmpiricalGrad_sub_sq`, `integrable_matVec_fedEmpiricalFisher_sub_sq`,
  `integrable_frobNormSq_fedEmpiricalFisher_sub_sq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Appendix A
`\label{lemma:sample_complexity}`).

## Formalization Notes

For `d ≥ 2`, an unregularized (`reg = 0`) empirical Fisher matrix `fedEmpiricalFisher 0` can be
rank-deficient on diagonal realizations of an i.i.d. product sample space, making a pointwise
empirical lower bound `μ_hat I ≼ F̂(ω)` unsatisfiable. Introducing `dampedReg G N B`
(`G^2 / √(N * B)`) together with `federated_fisher_frob_fourth_moment_le` prepares the
`hFHat_low`-free sample complexity bound in `DampedFisher.lean`.
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Frobenius inner product and fourth-moment concentration -/

section FrobeniusConcentration

variable {d : ℕ}

/-- Entrywise Frobenius inner product `∑_{i,j} A_{ij} B_{ij}` on `d × d` real matrices. -/
def frobInner (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Definitional unfolding of `frobInner`. -/
theorem frobInner_def (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by rfl

/-- Squared Frobenius norm `‖A‖_F^2 = frobInner A A`. -/
def frobNormSq (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := frobInner A A

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq A = ∑ i : Fin d, ∑ j : Fin d, A i j * A i j := by rfl

/-- Nonnegativity of `frobNormSq`. -/
theorem frobNormSq_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Symmetry of `frobInner`. -/
theorem frobInner_comm (A B : Matrix (Fin d) (Fin d) ℝ) : frobInner A B = frobInner B A := by
  simp only [frobInner_def, mul_comm]

/-- Left scalar linearity of `frobInner`. -/
theorem frobInner_smul_left (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Right scalar linearity of `frobInner`. -/
theorem frobInner_smul_right (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- Left finite-sum linearity of `frobInner`. -/
theorem frobInner_sum_left {κ : Type*} (s : Finset κ)
    (f : κ → Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (∑ m ∈ s, f m) B = ∑ m ∈ s, frobInner (f m) B := by
  simp only [frobInner_def, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; exact Finset.sum_comm

/-- Right finite-sum linearity of `frobInner`. -/
theorem frobInner_sum_right {κ : Type*} (s : Finset κ)
    (A : Matrix (Fin d) (Fin d) ℝ) (f : κ → Matrix (Fin d) (Fin d) ℝ) :
    frobInner A (∑ m ∈ s, f m) = ∑ m ∈ s, frobInner A (f m) := by
  rw [frobInner_comm, frobInner_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ frobInner_comm _ _

/-- Zero left argument of `frobInner`. -/
theorem frobInner_zero_left (B : Matrix (Fin d) (Fin d) ℝ) : frobInner 0 B = 0 := by
  simp [frobInner_def]

/-- Zero right argument of `frobInner`. -/
theorem frobInner_zero_right (A : Matrix (Fin d) (Fin d) ℝ) : frobInner A 0 = 0 := by
  simp [frobInner_def]

/-- Frobenius Cauchy-Schwarz inequality `(frobInner A B)^2 ≤ frobNormSq A * frobNormSq B`. -/
theorem frobInner_sq_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin d × Fin d)))
    (f := fun p ↦ A p.1 p.2) (g := fun p ↦ B p.1 p.2)
  simp only [Fintype.sum_prod_type] at h; simpa [frobInner_def, frobNormSq_def, sq] using h

/-- Operator-norm domination by Frobenius norm: `‖matVec A v‖^2 ≤ frobNormSq A * ‖v‖^2`. -/
theorem norm_matVec_sq_le_frobNormSq (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖matVec A v‖ ^ 2 ≤ frobNormSq A * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobNormSq_def]
  simp_rw [ofLp_matVec, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  calc ∑ i : Fin d, (∑ j : Fin d, A i j * WithLp.ofLp v j) ^ 2
      ≤ ∑ i : Fin d, (∑ j : Fin d, A i j * A i j) * ∑ j : Fin d, WithLp.ofLp v j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin d)))
            (f := fun j ↦ A i j) (g := fun j ↦ WithLp.ofLp v j)
    _ = (∑ i : Fin d, ∑ j : Fin d, A i j * A i j) * ∑ j : Fin d, WithLp.ofLp v j ^ 2 :=
        (Finset.sum_mul _ _ _).symm

/-- If `FTrue ≽ μF I` and `frobNormSq (FHat - FTrue) ≤ μF^2 / 4`, then `FHat ≽ (μF / 2) I`. -/
theorem inner_matVec_ge_half_of_frobNormSq_le {FTrue FHat : Matrix (Fin d) (Fin d) ℝ} {μF : ℝ}
    (hμF : 0 < μF)
    (hFTrue_low : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫)
    (hfrob : frobNormSq (FHat - FTrue) ≤ μF ^ 2 / 4) (v : EuclideanSpace ℝ (Fin d)) :
    (μF / 2) * ‖v‖ ^ 2 ≤ ⟪v, matVec FHat v⟫ := by
  have hdiff : ⟪v, matVec FHat v⟫ = ⟪v, matVec FTrue v⟫ + ⟪v, matVec (FHat - FTrue) v⟫ := by
    rw [sub_matVec, inner_sub_right]; ring
  have hcs : |⟪v, matVec (FHat - FTrue) v⟫| ≤ (μF / 2) * ‖v‖ ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm v (matVec (FHat - FTrue) v)) 2
    have h2 := norm_matVec_sq_le_frobNormSq (FHat - FTrue) v
    nlinarith [h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_right hfrob (sq_nonneg (‖v‖ ^ 2))]
  linarith [hFTrue_low v, (abs_le.mp hcs).1]

/-- Exact Frobenius norm squared of a rank-1 sample Fisher matrix:
`frobNormSq (sampleFisherMatrix s) = ‖s‖^4`. -/
theorem frobNormSq_sampleFisherMatrix (s : EuclideanSpace ℝ (Fin d)) :
    frobNormSq (sampleFisherMatrix s) = ‖s‖ ^ 4 := by
  rw [frobNormSq_def, show ‖s‖ ^ 4 = ‖s‖ ^ 2 * ‖s‖ ^ 2 by ring, EuclideanSpace.norm_sq_eq]
  simp only [sampleFisherMatrix_def, Matrix.of_apply, Real.norm_eq_abs, sq_abs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Entrywise bound `|sampleFisherMatrix s i j| ≤ G^2` when `‖s‖ ≤ G`. -/
theorem abs_sampleFisherMatrix_apply_le {G : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hs : ‖s‖ ≤ G) (i j : Fin d) :
    |sampleFisherMatrix s i j| ≤ G ^ 2 := by
  rw [sampleFisherMatrix_def, Matrix.of_apply, abs_mul, sq]
  exact mul_le_mul ((PiLp.norm_apply_le s i).trans hs)
    ((PiLp.norm_apply_le s j).trans hs) (abs_nonneg _) ((norm_nonneg s).trans hs)

/-- Squared Frobenius norm of the entrywise expectation of bounded measurable matrices under a
probability measure `μ` is at most `C`. -/
theorem frobNormSq_convex_comb_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM_meas : Measurable M)
    {C : ℝ} (hbound : ∀ ω, frobNormSq (M ω) ≤ C) :
    frobNormSq (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) ≤ C := by
  have hsq_le : ∀ ω (i j : Fin d), (M ω i j) ^ 2 ≤ C := fun ω i j ↦ by
    rw [sq]
    exact (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)).trans (hbound ω))
  have hm_meas := fun i j ↦ (Matrix.measurable_apply (i := i) (j := j)).comp hM_meas
  have hm_int : ∀ i j : Fin d, Integrable (fun ω ↦ M ω i j) μ := fun i j ↦
    Integrable.of_bound (hm_meas i j).aestronglyMeasurable (Real.sqrt C)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hsq_le ω i j))
  have hsq_int : ∀ i j : Fin d, Integrable (fun ω ↦ (M ω i j) ^ 2) μ := fun i j ↦
    Integrable.of_bound ((hm_meas i j).pow_const 2).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le ω i j)
  have hentry : ∀ i j : Fin d, (∫ ω, M ω i j ∂μ) ^ 2 ≤ ∫ ω, (M ω i j) ^ 2 ∂μ := fun i j ↦ by
    set m := ∫ ω, M ω i j ∂μ
    have hnn : 0 ≤ ∫ ω, (M ω i j - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_int : Integrable (fun ω ↦ (M ω i j) ^ 2 - 2 * m * M ω i j) μ :=
      (hsq_int i j).sub ((hm_int i j).const_mul _)
    rw [show (fun ω ↦ (M ω i j - m) ^ 2) = fun ω ↦ ((M ω i j) ^ 2 - 2 * m * M ω i j) + m ^ 2
        from funext fun _ ↦ by ring,
      integral_add hsub_int (integrable_const _),
      integral_sub (hsq_int i j) ((hm_int i j).const_mul _), integral_const_mul,
      show (∫ _ : Ω, m ^ 2 ∂μ) = m ^ 2 by simp] at hnn
    linarith [hnn]
  calc frobNormSq (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ)
      = ∑ i : Fin d, ∑ j : Fin d, (∫ ω, M ω i j ∂μ) ^ 2 := by
        simp [frobNormSq_def, Matrix.of_apply, sq]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∫ ω, (M ω i j) ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = ∫ ω, (∑ i : Fin d, ∑ j : Fin d, (M ω i j) ^ 2) ∂μ := by
        rw [Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun j _ ↦ hsq_int i j).symm]
        exact (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hsq_int i j).symm
    _ ≤ ∫ _ : Ω, C ∂μ := integral_mono
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hsq_int i j)
        (integrable_const C) fun ω ↦ by simpa [frobNormSq_def, sq] using hbound ω
    _ = C := by simp

/-- Triangle inequality in squared Frobenius norm:
`frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B`. -/
theorem frobNormSq_sub_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  simp only [frobNormSq_def, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (A i j + B i j)]

/-- Predicate stating that a 4-tuple `(m₁, m₂, m₃, m₄)` has an isolated index distinct from the
other three indices. -/
def HasIsolatedIndex {κ : Type*} (m₁ m₂ m₃ m₄ : κ) : Prop :=
  (m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₁ ≠ m₄) ∨ (m₂ ≠ m₁ ∧ m₂ ≠ m₃ ∧ m₂ ≠ m₄) ∨
    (m₃ ≠ m₁ ∧ m₃ ≠ m₂ ∧ m₃ ≠ m₄) ∨ (m₄ ≠ m₁ ∧ m₄ ≠ m₂ ∧ m₄ ≠ m₃)

/-- Definitional unfolding of `HasIsolatedIndex`. -/
theorem HasIsolatedIndex_iff {κ : Type*} (m₁ m₂ m₃ m₄ : κ) :
    HasIsolatedIndex m₁ m₂ m₃ m₄ ↔
      (m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₁ ≠ m₄) ∨ (m₂ ≠ m₁ ∧ m₂ ≠ m₃ ∧ m₂ ≠ m₄) ∨
        (m₃ ≠ m₁ ∧ m₃ ≠ m₂ ∧ m₃ ≠ m₄) ∨ (m₄ ≠ m₁ ∧ m₄ ≠ m₂ ∧ m₄ ≠ m₃) := Iff.rfl

private theorem nonisolated_pair_cases {κ : Type*} {m₁ m₂ m₃ m₄ : κ}
    (h : ¬ HasIsolatedIndex m₁ m₂ m₃ m₄) :
    (m₁ = m₂ ∧ m₃ = m₄) ∨ (m₁ = m₃ ∧ m₂ = m₄) ∨ (m₁ = m₄ ∧ m₂ = m₃) := by
  rw [HasIsolatedIndex_iff] at h; push Not at h
  rcases h with ⟨h1, h2, h3, h4⟩
  by_cases h12 : m₁ = m₂
  · left; refine ⟨h12, by_contra fun h34 ↦ h34 ?_⟩
    exact (by_contra fun hne ↦ h34 (h3 hne (by rwa [← h12])) : m₃ = m₁).trans
      (by_contra fun hne ↦ h34 (h4 hne (by rwa [← h12])).symm : m₄ = m₁).symm
  · by_cases h13 : m₁ = m₃
    · right; left; refine ⟨h13, by_contra fun h24 ↦ ?_⟩
      exact h12 (by_contra fun hne ↦ h24 (h2 hne (by rwa [← h13])) : m₂ = m₁).symm
    · have h14 := h1 h12 h13
      right; right; refine ⟨h14, by_contra fun h23 ↦ ?_⟩
      exact h12 (h14.trans (h2 (Ne.symm h12) h23).symm)

/-- Elementary 4th-moment Frobenius concentration for an average of `|κ|` measurable centered
random matrices bounded in squared Frobenius norm by `C`, whose isolated-index 4-tuples have zero
expectation under a probability measure `μ`:
`𝔼[‖|κ|⁻¹ ∑_m Z_m‖_F^4] ≤ 3 * C^2 / |κ|^2`. -/
theorem expected_frobNormSq_sq_avg_le {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ]
    {Z : Ω → κ → Matrix (Fin d) (Fin d) ℝ} (hZ_meas : ∀ m : κ, Measurable (fun ω ↦ Z ω m))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ ω m, frobNormSq (Z ω m) ≤ C)
    (h4th : ∀ m₁ m₂ m₃ m₄ : κ, HasIsolatedIndex m₁ m₂ m₃ m₄ →
      ∫ ω, frobInner (Z ω m₁) (Z ω m₂) * frobInner (Z ω m₃) (Z ω m₄) ∂μ = 0) :
    ∫ ω, (frobNormSq ((Fintype.card κ : ℝ)⁻¹ • ∑ m : κ, Z ω m)) ^ 2 ∂μ ≤
      3 * C ^ 2 / (Fintype.card κ : ℝ) ^ 2 := by
  classical
  set K : ℝ := (Fintype.card κ : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hexpand : ∀ ω : Ω, (frobNormSq (K⁻¹ • ∑ m : κ, Z ω m)) ^ 2 =
      (K ^ 4)⁻¹ * ∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ,
        frobInner (Z ω m₁) (Z ω m₂) * frobInner (Z ω m₃) (Z ω m₄) := fun ω ↦ by
    have hf : frobNormSq (K⁻¹ • ∑ m : κ, Z ω m) =
        (K ^ 2)⁻¹ * ∑ m₁ : κ, ∑ m₂ : κ, frobInner (Z ω m₁) (Z ω m₂) := by
      rw [frobNormSq, frobInner_smul_left, frobInner_smul_right, frobInner_sum_left]
      simp_rw [frobInner_sum_right]; ring
    rw [hf, mul_pow, inv_pow, ← pow_mul, show 2 * 2 = 4 by norm_num]
    congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hZ_inner_meas : ∀ m₁ m₂ : κ, Measurable (fun ω ↦ frobInner (Z ω m₁) (Z ω m₂)) := by
    intro m₁ m₂; simp_rw [frobInner_def]
    exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ Finset.measurable_fun_sum Finset.univ
      fun j _ ↦ ((Matrix.measurable_apply (i := i) (j := j)).comp (hZ_meas m₁)).mul
        ((Matrix.measurable_apply (i := i) (j := j)).comp (hZ_meas m₂))
  have hpair : ∀ ω (a b : κ), |frobInner (Z ω a) (Z ω b)| ≤ C := fun ω a b ↦
    le_of_sq_le_sq (by rw [sq_abs]; exact ((frobInner_sq_le _ _).trans
      (mul_le_mul (hbound ω a) (hbound ω b) (frobNormSq_nonneg _) hC)).trans_eq (sq C).symm) hC
  have hpt_abs : ∀ ω (m₁ m₂ m₃ m₄ : κ),
      |frobInner (Z ω m₁) (Z ω m₂) * frobInner (Z ω m₃) (Z ω m₄)| ≤ C ^ 2 := fun ω m₁ m₂ m₃ m₄ ↦ by
    rw [abs_mul, sq]; exact mul_le_mul (hpair ω m₁ m₂) (hpair ω m₃ m₄) (abs_nonneg _) hC
  have hT_int : ∀ m₁ m₂ m₃ m₄ : κ,
      Integrable (fun ω ↦ frobInner (Z ω m₁) (Z ω m₂) * frobInner (Z ω m₃) (Z ω m₄)) μ :=
    fun m₁ m₂ m₃ m₄ ↦ Integrable.of_bound
      ((hZ_inner_meas m₁ m₂).mul (hZ_inner_meas m₃ m₄)).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hpt_abs ω m₁ m₂ m₃ m₄)
  let T : κ → κ → κ → κ → ℝ := fun m₁ m₂ m₃ m₄ ↦
    ∫ ω, frobInner (Z ω m₁) (Z ω m₂) * frobInner (Z ω m₃) (Z ω m₄) ∂μ
  have hT_bound : ∀ m₁ m₂ m₃ m₄ : κ, T m₁ m₂ m₃ m₄ ≤
      (if m₁ = m₂ ∧ m₃ = m₄ then C ^ 2 else 0) + (if m₁ = m₃ ∧ m₂ = m₄ then C ^ 2 else 0) +
      (if m₁ = m₄ ∧ m₂ = m₃ then C ^ 2 else 0) := fun m₁ m₂ m₃ m₄ ↦ by
    have h0 : 0 ≤ C ^ 2 := sq_nonneg C
    by_cases hiso : HasIsolatedIndex m₁ m₂ m₃ m₄
    · dsimp only [T]; rw [h4th m₁ m₂ m₃ m₄ hiso]; split_ifs <;> linarith
    · have hle : T m₁ m₂ m₃ m₄ ≤ C ^ 2 := (integral_mono (hT_int m₁ m₂ m₃ m₄)
        (integrable_const _) fun ω ↦ (le_abs_self _).trans (hpt_abs ω m₁ m₂ m₃ m₄)).trans_eq
        (by simp)
      rcases nonisolated_pair_cases hiso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [and_self, ↓reduceIte]; split_ifs <;> linarith
  have hsum_pair : ∀ a b : κ,
      (∑ x : κ, ∑ y : κ, if a = x ∧ b = y then C ^ 2 else 0) = C ^ 2 := fun a b ↦ by
    simp_rw [show ∀ x : κ, (∑ y : κ, if a = x ∧ b = y then C ^ 2 else 0) =
        if a = x then C ^ 2 else 0 from
      fun x ↦ by by_cases hax : a = x <;> simp [hax, Finset.sum_ite_eq]]
    simp
  have hsum_T : ∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ, T m₁ m₂ m₃ m₄ ≤ 3 * K ^ 2 * C ^ 2 := by
    have h1 : (∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ, T m₁ m₂ m₃ m₄) ≤
        ∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ,
          ((if m₁ = m₂ ∧ m₃ = m₄ then C ^ 2 else 0) +
            (if m₁ = m₃ ∧ m₂ = m₄ then C ^ 2 else 0) +
            (if m₁ = m₄ ∧ m₂ = m₃ then C ^ 2 else 0)) :=
      Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦
        Finset.sum_le_sum fun m₃ _ ↦ Finset.sum_le_sum fun m₄ _ ↦ hT_bound m₁ m₂ m₃ m₄
    have hK2 : (∑ a : κ, ∑ b : κ, ∑ x : κ, ∑ y : κ,
        if a = x ∧ b = y then C ^ 2 else 0) = K ^ 2 * C ^ 2 := by
      simp_rw [hsum_pair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K]; ring
    have hS1 : (∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ,
        if m₁ = m₂ ∧ m₃ = m₄ then C ^ 2 else 0) = K ^ 2 * C ^ 2 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; exact hK2
    have hS3 : (∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ,
        if m₁ = m₄ ∧ m₂ = m₃ then C ^ 2 else 0) = K ^ 2 * C ^ 2 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      exact hK2
    simp only [Finset.sum_add_distrib] at h1
    rw [hS1, hK2, hS3] at h1
    linarith
  have hswap : ∫ ω, (∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ,
      frobInner (Z ω m₁) (Z ω m₂) * frobInner (Z ω m₃) (Z ω m₄)) ∂μ =
      ∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ, T m₁ m₂ m₃ m₄ := by
    rw [integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
      integrable_finsetSum _ fun m₃ _ ↦ integrable_finsetSum _ fun m₄ _ ↦ hT_int m₁ m₂ m₃ m₄]
    refine Finset.sum_congr rfl fun m₁ _ ↦ (integral_finsetSum _ fun m₂ _ ↦
      integrable_finsetSum _ fun m₃ _ ↦ integrable_finsetSum _ fun m₄ _ ↦
        hT_int m₁ m₂ m₃ m₄).trans (Finset.sum_congr rfl fun m₂ _ ↦ (integral_finsetSum _
      fun m₃ _ ↦ integrable_finsetSum _ fun m₄ _ ↦ hT_int m₁ m₂ m₃ m₄).trans
        (Finset.sum_congr rfl fun m₃ _ ↦ integral_finsetSum _ fun m₄ _ ↦ hT_int m₁ m₂ m₃ m₄))
  calc ∫ ω, (frobNormSq (K⁻¹ • ∑ m : κ, Z ω m)) ^ 2 ∂μ
      = (K ^ 4)⁻¹ * ∑ m₁ : κ, ∑ m₂ : κ, ∑ m₃ : κ, ∑ m₄ : κ, T m₁ m₂ m₃ m₄ := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hexpand), integral_const_mul, hswap]
    _ ≤ (K ^ 4)⁻¹ * (3 * K ^ 2 * C ^ 2) := mul_le_mul_of_nonneg_left hsum_T (by positivity)
    _ = 3 * C ^ 2 / K ^ 2 := by field_simp [hK_pos.ne']

/-- Fourth-moment Frobenius concentration for the undamped federated empirical Fisher estimator:
`𝔼[‖fedEmpiricalFisher 0 sVec - FTrue‖_F^4] ≤ 48 * G^8 / (N * B)^2`. -/
theorem federated_fisher_frob_fourth_moment_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {G : ℝ} {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b))
    (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    {FTrue : Matrix (Fin d) (Fin d) ℝ}
    (hunbiased : ∀ i b r c, ∫ ω, sampleFisherMatrix (sVec ω i b) r c ∂μ = FTrue r c)
    (h4th : ∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ →
      ∫ ω, frobInner (sampleFisherMatrix (sVec ω p₁.1 p₁.2) - FTrue)
          (sampleFisherMatrix (sVec ω p₂.1 p₂.2) - FTrue) *
        frobInner (sampleFisherMatrix (sVec ω p₃.1 p₃.2) - FTrue)
          (sampleFisherMatrix (sVec ω p₄.1 p₄.2) - FTrue) ∂μ = 0) :
    ∫ ω, (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 ∂μ ≤
      48 * G ^ 8 / ((Fintype.card ι : ℝ) * (B : ℝ)) ^ 2 := by
  have hs_mat_meas : ∀ i b, Measurable (fun ω ↦ sampleFisherMatrix (sVec ω i b)) := fun i b ↦
    Matrix.measurable_iff.mpr fun r c ↦ by
      simp_rw [sampleFisherMatrix_def, Matrix.of_apply]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable.comp (hs_meas i b)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c).measurable.comp (hs_meas i b))
  have hFTrue_frob : frobNormSq FTrue ≤ G ^ 4 := by
    rw [show FTrue = Matrix.of fun r c ↦
        ∫ ω, sampleFisherMatrix (sVec ω (Classical.arbitrary ι) ⟨0, hB⟩) r c ∂μ from
      Matrix.ext fun r c ↦ (hunbiased (Classical.arbitrary ι) ⟨0, hB⟩ r c).symm]
    refine frobNormSq_convex_comb_le μ (hs_mat_meas (Classical.arbitrary ι) ⟨0, hB⟩) fun ω ↦ ?_
    rw [frobNormSq_sampleFisherMatrix]; exact pow_le_pow_left₀ (norm_nonneg _) (hs ω _ _) 4
  have havg := @expected_frobNormSq_sq_avg_le d Ω (ι × Fin B) _ μ _ _
    ⟨⟨Classical.arbitrary ι, ⟨0, hB⟩⟩⟩
    (fun ω p ↦ sampleFisherMatrix (sVec ω p.1 p.2) - FTrue)
    (fun p ↦ Matrix.measurable_iff.mpr fun r c ↦
      ((Matrix.measurable_apply (i := r) (j := c)).comp (hs_mat_meas p.1 p.2)).sub measurable_const)
    (4 * G ^ 4) (by positivity) (fun ω p ↦ by
      have hs4 : frobNormSq (sampleFisherMatrix (sVec ω p.1 p.2)) ≤ G ^ 4 := by
        rw [frobNormSq_sampleFisherMatrix]; exact pow_le_pow_left₀ (norm_nonneg _) (hs ω p.1 p.2) 4
      linarith [frobNormSq_sub_le (sampleFisherMatrix (sVec ω p.1 p.2)) FTrue]) h4th
  have hdiff : ∀ ω : Ω, (Fintype.card (ι × Fin B) : ℝ)⁻¹ •
      ∑ p : ι × Fin B, (sampleFisherMatrix (sVec ω p.1 p.2) - FTrue) =
      fedEmpiricalFisher 0 sVec ω - FTrue := fun ω ↦ by
    have hK_ne : (Fintype.card (ι × Fin B) : ℝ) ≠ 0 := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr hB.ne')
    rw [fedEmpiricalFisher_zero_eq_prod_avg, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hK_ne,
      one_smul]
  simp_rw [hdiff] at havg
  refine havg.trans_eq ?_; rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring

end FrobeniusConcentration

/-! ### Damped empirical Fisher Lemma A.2 and inner-ADMM MSE -/

section DampedSampleComplexity

variable {d : ℕ}

/-- Vanishing ridge damping `reg = G^2 / √(N * B)` ensuring strict positive definiteness of
`agentEmpiricalFisher reg` and `fedEmpiricalFisher reg` on every sample outcome while preserving
the `O(1 / (N * B * (1 - γ)^4))` NPG direction sample complexity. -/
noncomputable def dampedReg (G : ℝ) (N B : ℕ) : ℝ :=
  G ^ 2 / Real.sqrt ((N : ℝ) * (B : ℝ))

/-- Definitional unfolding of `dampedReg`. -/
theorem dampedReg_def (G : ℝ) (N B : ℕ) :
    dampedReg G N B = G ^ 2 / Real.sqrt ((N : ℝ) * (B : ℝ)) := by rfl

/-- Positivity of `dampedReg` when `0 < G`, `0 < N`, `0 < B`. -/
theorem dampedReg_pos {G : ℝ} {N B : ℕ} (hG : 0 < G) (hN : 0 < N) (hB : 0 < B) :
    0 < dampedReg G N B := by
  rw [dampedReg_def]; positivity

/-- Upper bound `dampedReg G N B ≤ G^2` when `1 ≤ N`, `1 ≤ B`. -/
theorem dampedReg_le_sq {G : ℝ} {N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) :
    dampedReg G N B ≤ G ^ 2 := by
  rw [dampedReg_def]
  have h1 : (1 : ℝ) ≤ (N : ℝ) * (B : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hN) (Nat.one_le_cast.mpr hB)
  exact div_le_self (sq_nonneg G) (by simpa using Real.sqrt_le_sqrt h1)

/-- Explicit dimension-free sample complexity constant `3112 * G^10 * R^2 / μF^6` for the damped
federated empirical Fisher estimator (requiring no pointwise empirical curvature lower bound). -/
noncomputable def npgDampedSampleConst (G R μF : ℝ) : ℝ :=
  3112 * G ^ 10 * R ^ 2 / μF ^ 6

/-- Definitional unfolding of `npgDampedSampleConst`. -/
theorem npgDampedSampleConst_def (G R μF : ℝ) :
    npgDampedSampleConst G R μF = 3112 * G ^ 10 * R ^ 2 / μF ^ 6 := by rfl

/-- Nonnegativity of `npgDampedSampleConst`. -/
theorem npgDampedSampleConst_nonneg (G R μF : ℝ) : 0 ≤ npgDampedSampleConst G R μF := by
  rw [npgDampedSampleConst_def]; positivity

/-- Borel measurability of `p ↦ samplePolicyGrad γ p.1 p.2` on
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_samplePolicyGrad (γ : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ samplePolicyGrad γ p.1 p.2) := by
  simp_rw [samplePolicyGrad_def]
  exact ((continuous_fst.smul continuous_snd).const_smul (1 - γ)⁻¹).measurable

/-- Borel measurability of `s ↦ sampleFisherMatrix s` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_sampleFisherMatrix :
    Measurable (fun s : EuclideanSpace ℝ (Fin d) ↦ sampleFisherMatrix s) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    simp_rw [sampleFisherMatrix_def, Matrix.of_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable)

/-- Borel measurability of agent `i`'s empirical policy gradient estimator
`ω ↦ agentEmpiricalGrad γ advHat sVec ω i`. -/
theorem measurable_agentEmpiricalGrad {Ω ι : Type*} [MeasurableSpace Ω] {B : ℕ} (γ : ℝ)
    {advHat : Ω → ι → Fin B → ℝ} (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) (i : ι) :
    Measurable (fun ω ↦ agentEmpiricalGrad γ advHat sVec ω i) := by
  simp_rw [agentEmpiricalGrad_def]
  exact (Finset.measurable_fun_sum Finset.univ fun b _ ↦
    (measurable_samplePolicyGrad γ).comp ((hadv_meas i b).prodMk (hs_meas i b))).const_smul
    (B : ℝ)⁻¹

/-- Borel measurability of the federated empirical policy gradient estimator
`fedEmpiricalGrad γ advHat sVec`. -/
theorem measurable_fedEmpiricalGrad {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {B : ℕ} (γ : ℝ)
    {advHat : Ω → ι → Fin B → ℝ} (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) :
    Measurable (fedEmpiricalGrad γ advHat sVec) := by
  rw [show fedEmpiricalGrad γ advHat sVec =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, agentEmpiricalGrad γ advHat sVec ω i from
    funext fun _ ↦ by rw [fedEmpiricalGrad_def]]
  exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    measurable_agentEmpiricalGrad γ hadv_meas hs_meas i).const_smul (Fintype.card ι : ℝ)⁻¹

/-- Borel measurability of agent `i`'s damped empirical Fisher matrix
`ω ↦ agentEmpiricalFisher reg sVec ω i`. -/
theorem measurable_agentEmpiricalFisher {Ω ι : Type*} [MeasurableSpace Ω] {B : ℕ} (reg : ℝ)
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) (i : ι) :
    Measurable (fun ω ↦ agentEmpiricalFisher reg sVec ω i) :=
  Matrix.measurable_iff.mpr fun r c ↦ by
    simp only [agentEmpiricalFisher_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    exact ((Finset.measurable_fun_sum Finset.univ fun b _ ↦
      (Matrix.measurable_apply (i := r) (j := c)).comp
        (measurable_sampleFisherMatrix.comp (hs_meas i b))).const_mul _).add measurable_const

/-- Borel measurability of the federated damped empirical Fisher matrix
`fedEmpiricalFisher reg sVec`. -/
theorem measurable_fedEmpiricalFisher {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {B : ℕ}
    (reg : ℝ) {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) :
    Measurable (fedEmpiricalFisher reg sVec) :=
  Matrix.measurable_iff.mpr fun r c ↦ by
    simp only [fedEmpiricalFisher_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦
      (Matrix.measurable_apply (i := r) (j := c)).comp
        (measurable_agentEmpiricalFisher reg hs_meas i)).const_mul _

/-- Decomposition of the damped federated empirical Fisher matrix as
`fedEmpiricalFisher 0 sVec ω + reg • 1`. -/
theorem fedEmpiricalFisher_reg_eq_add {Ω ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (reg : ℝ) (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    fedEmpiricalFisher reg sVec ω =
      fedEmpiricalFisher 0 sVec ω + reg • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hN_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [fedEmpiricalFisher_def, fedEmpiricalFisher_def]
  simp_rw [agentEmpiricalFisher_def, zero_smul, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]

/-- Entrywise integrability of bounded measurable rank-1 sample Fisher matrices. -/
theorem integrable_sampleFisherMatrix_entry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {G : ℝ} {s : Ω → EuclideanSpace ℝ (Fin d)} (hs_meas : Measurable s)
    (hs : ∀ ω, ‖s ω‖ ≤ G) (r c : Fin d) :
    Integrable (fun ω ↦ sampleFisherMatrix (s ω) r c) μ :=
  Integrable.of_bound ((Matrix.measurable_apply (i := r) (j := c)).comp
    (measurable_sampleFisherMatrix.comp hs_meas)).aestronglyMeasurable (G ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_sampleFisherMatrix_apply_le (hs ω) r c)

/-- Quadratic upper bound `⟪v, matVec FTrue v⟫ ≤ G^2 * ‖v‖^2` for an unbiased expectation of
`G`-bounded sample Fisher matrices. -/
theorem inner_matVec_le_of_unbiased_sampleFisherMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : ℝ} {s : Ω → EuclideanSpace ℝ (Fin d)}
    (hs_meas : Measurable s) (hs : ∀ ω, ‖s ω‖ ≤ G) {FTrue : Matrix (Fin d) (Fin d) ℝ}
    (hunbiased : ∀ r c, ∫ ω, sampleFisherMatrix (s ω) r c ∂μ = FTrue r c)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪v, matVec FTrue v⟫ ≤ G ^ 2 * ‖v‖ ^ 2 := by
  have hs_int := fun r c ↦ integrable_sampleFisherMatrix_entry μ hs_meas hs r c
  have hsum_int : ∀ r : Fin d, Integrable (fun ω ↦
      ∑ c : Fin d, (WithLp.ofLp v r * WithLp.ofLp v c) * sampleFisherMatrix (s ω) r c) μ :=
    fun r ↦ integrable_finsetSum Finset.univ fun c _ ↦ (hs_int r c).const_mul _
  have hquad : ∀ A : Matrix (Fin d) (Fin d) ℝ, ⟪v, matVec A v⟫ =
      ∑ r : Fin d, ∑ c : Fin d, (WithLp.ofLp v r * WithLp.ofLp v c) * A r c := fun A ↦ by
    rw [inner_matVec_right, dotProduct]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  calc ⟪v, matVec FTrue v⟫
      = ∫ ω, ⟪v, matVec (sampleFisherMatrix (s ω)) v⟫ ∂μ := by
        rw [hquad FTrue]; simp_rw [← hunbiased, ← integral_const_mul]
        rw [Finset.sum_congr rfl fun r _ ↦
          (integral_finsetSum Finset.univ fun c _ ↦ (hs_int r c).const_mul _).symm,
          ← integral_finsetSum Finset.univ fun r _ ↦ hsum_int r]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hquad _).symm)
    _ ≤ ∫ _ : Ω, G ^ 2 * ‖v‖ ^ 2 ∂μ := integral_mono
        (by simp_rw [hquad]; exact integrable_finsetSum Finset.univ fun r _ ↦ hsum_int r)
        (integrable_const _) fun ω ↦ inner_sampleFisherMatrix_le (hs ω) v
    _ = G ^ 2 * ‖v‖ ^ 2 := by simp

/-- Unbiasedness of `matVec (sampleFisherMatrix (s ω)) wStar` from entrywise unbiasedness. -/
theorem unbiased_matVec_sampleFisherMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {G : ℝ} {s : Ω → EuclideanSpace ℝ (Fin d)} (hs_meas : Measurable s)
    (hs : ∀ ω, ‖s ω‖ ≤ G) {FTrue : Matrix (Fin d) (Fin d) ℝ}
    (hunbiased : ∀ r c, ∫ ω, sampleFisherMatrix (s ω) r c ∂μ = FTrue r c)
    (wStar : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, matVec (sampleFisherMatrix (s ω)) wStar ∂μ = matVec FTrue wStar := by
  have hs_int := fun r c ↦ integrable_sampleFisherMatrix_entry μ hs_meas hs r c
  have hr_int : ∀ r : Fin d,
      Integrable (fun ω ↦ WithLp.ofLp (matVec (sampleFisherMatrix (s ω)) wStar) r) μ :=
    fun r ↦ by
      simp_rw [ofLp_matVec, Matrix.mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun c _ ↦ (hs_int r c).mul_const _
  ext r; rw [eval_integral_piLp hr_int r]; simp_rw [ofLp_matVec, Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun c _ ↦ (hs_int r c).mul_const _]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [integral_mul_const, hunbiased r c]

/-- Square-integrability of `‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖^2`. -/
theorem integrable_fedEmpiricalGrad_sub_sq {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {γ G R : ℝ} (hγ1 : γ < 1) {advHat : Ω → ι → Fin B → ℝ}
    (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b))
    (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G) (gradTrue : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖ ^ 2) μ :=
  Integrable.of_bound
    ((((measurable_fedEmpiricalGrad γ hadv_meas hs_meas).sub measurable_const).norm).pow_const
      2).aestronglyMeasurable ((max (G * R / (1 - γ) ^ 2) 0 + ‖gradTrue‖) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add ((norm_fedEmpiricalGrad_le hB hγ1 hadv hs ω).trans (le_max_left _ _)) le_rfl))
        2)

/-- Square-integrability of `‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖^2`. -/
theorem integrable_matVec_fedEmpiricalFisher_sub_sq {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {G : ℝ} {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (FTrue : Matrix (Fin d) (Fin d) ℝ) (wStar : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2) μ := by
  have hK_ne : ((Fintype.card ι : ℝ) * (B : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne' (Nat.cast_pos.mpr hB).ne'
  refine Integrable.of_bound (((measurable_matVec.comp ((Matrix.measurable_iff.mpr fun r c ↦
    ((Matrix.measurable_apply (i := r) (j := c)).comp
      (measurable_fedEmpiricalFisher 0 hs_meas)).sub measurable_const).prodMk
    measurable_const)).norm).pow_const 2).aestronglyMeasurable
    ((max (G ^ 2 * ‖wStar‖) 0 + ‖matVec FTrue wStar‖) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmv0 : ‖matVec (fedEmpiricalFisher 0 sVec ω) wStar‖ ≤ G ^ 2 * ‖wStar‖ := by
    rw [fedEmpiricalFisher_zero_eq_prod_avg, smul_matVec, sum_matVec, norm_smul, Real.norm_eq_abs,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
      norm_matVec_sampleFisherMatrix_le (hs ω p.1 p.2) wStar)) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul]; field_simp [hK_ne])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sub_matVec]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hmv0.trans (le_max_left _ _)) le_rfl)) 2

/-- Square-integrability of `(frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue))^2`. -/
theorem integrable_frobNormSq_fedEmpiricalFisher_sub_sq {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {G : ℝ} {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (FTrue : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun ω ↦ (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2) μ := by
  let C : ℝ := ∑ r : Fin d, ∑ c : Fin d, (G ^ 2 + |FTrue r c|) ^ 2
  have hK_ne : ((Fintype.card ι : ℝ) * (B : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne' (Nat.cast_pos.mpr hB).ne'
  refine Integrable.of_bound ((by
    simp_rw [frobNormSq_def, Matrix.sub_apply]
    exact (Finset.measurable_fun_sum Finset.univ fun r _ ↦ Finset.measurable_fun_sum Finset.univ
      fun c _ ↦ (((Matrix.measurable_apply (i := r) (j := c)).comp
        (measurable_fedEmpiricalFisher 0 hs_meas)).sub measurable_const).mul
        (((Matrix.measurable_apply (i := r) (j := c)).comp
          (measurable_fedEmpiricalFisher 0 hs_meas)).sub measurable_const)).pow_const
      2 : Measurable (fun ω ↦ (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2))
    ).aestronglyMeasurable (C ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hentry : ∀ r c : Fin d, |fedEmpiricalFisher 0 sVec ω r c| ≤ G ^ 2 := fun r c ↦ by
    rw [fedEmpiricalFisher_zero_eq_prod_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      abs_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      abs_of_pos (inv_pos.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun p _ ↦ abs_sampleFisherMatrix_apply_le (hs ω p.1 p.2) r c)) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul]; field_simp [hK_ne])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (frobNormSq_nonneg _) ?_ 2
  rw [frobNormSq_def]; refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  rw [← sq, ← sq_abs, Matrix.sub_apply]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hentry r c) le_rfl)) 2

end DampedSampleComplexity

end Papers.arxiv_2310_19807
