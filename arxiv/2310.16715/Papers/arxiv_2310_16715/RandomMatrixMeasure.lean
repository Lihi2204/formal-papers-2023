module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2310_16715.AlgorithmDefs
public import Papers.arxiv_2310_16715.Defs

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Bernoulli Random Binary Matrix Probability Space

Probability measure `bernoulliMatrixMeasure n p` on `Matrix (Fin n) (Fin n) (Fin 2)` with
i.i.d. `Ber(1, 0, p)` entries, and its finite-sum, transpose-invariance, independence, and
binomial column-weight laws, following Atamanchuk, Devroye, and Vicenzo (*"An Algorithm to
Recover Shredded Random Matrices"*, `arXiv:2310.16715`).

## Main declarations

* `Papers.arxiv_2310_16715.bernoulliMatrixMeasure`: i.i.d. Bernoulli measure on `n × n` binary
  matrices.
* `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_singleton_eq_prod`,
  `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_singleton_eq_prod_cols`,
  `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_singleton`: singleton probability formulas.
* `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_eq_sum`,
  `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_eq_sum_indicator`,
  `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_integral_eq_sum`: event and expectation
  summation formulas.
* `Papers.arxiv_2310_16715.map_transpose_bernoulliMatrixMeasure`,
  `Papers.arxiv_2310_16715.hasLaw_entry_bernoulliMatrixMeasure`,
  `Papers.arxiv_2310_16715.iIndepFun_entry_bernoulliMatrixMeasure`,
  `Papers.arxiv_2310_16715.iIndepFun_rowVec_bernoulliMatrixMeasure`,
  `Papers.arxiv_2310_16715.iIndepFun_colVec_bernoulliMatrixMeasure`: transpose invariance and
  entry/row/column independence.
* `Papers.arxiv_2310_16715.hasLaw_colWeight_bernoulliMatrixMeasure`,
  `Papers.arxiv_2310_16715.iIndepFun_colWeight_bernoulliMatrixMeasure`,
  `Papers.arxiv_2310_16715.hasLaw_card_colWeightBucket_bernoulliMatrixMeasure`: binomial column
  Hamming weights and binomial weight-bucket counts.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Section 1 (`m_{ij}` i.i.d. `Ber(p)`): `bernoulliMatrixMeasure`,
    `hasLaw_entry_bernoulliMatrixMeasure`, `iIndepFun_entry_bernoulliMatrixMeasure`.
  * Section 4 (multinomial column-weight bucket sizes) and Section 6 (`|\mathcal{P}_k| \sim
    \mathrm{Bin}(n, b_{n,p,k})`): `hasLaw_colWeight_bernoulliMatrixMeasure`,
    `iIndepFun_colWeight_bernoulliMatrixMeasure`,
    `hasLaw_card_colWeightBucket_bernoulliMatrixMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Matrix unitInterval

/-- The product probability measure on `Matrix (Fin n) (Fin n) (Fin 2)` whose entries are i.i.d.
`Ber(1, 0, p)` random variables. -/
noncomputable def bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) :
    Measure (Matrix (Fin n) (Fin n) (Fin 2)) :=
  (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : Fin 2), (0 : Fin 2), p)).map
    (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2))

/-- Definitional unfolding of `bernoulliMatrixMeasure`. -/
lemma bernoulliMatrixMeasure_def (n : ℕ) (p : unitInterval) :
    bernoulliMatrixMeasure n p =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : Fin 2), (0 : Fin 2), p)).map
        (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2)) := by rfl

/-- `bernoulliMatrixMeasure n p` is a probability measure. -/
instance isProbabilityMeasure_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliMatrixMeasure n p) := by
  rw [bernoulliMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2)).measurable.aemeasurable).mpr inferInstance

private lemma bernoulliMeasure_fin2_real_singleton (p : unitInterval) (a : Fin 2) :
    Ber((1 : Fin 2), (0 : Fin 2), p).real {a} = if a = 1 then (p : ℝ) else 1 - (p : ℝ) := by
  fin_cases a
  · simp [bernoulliMeasure_real_apply_of_notMem_of_mem]
  · simp [bernoulliMeasure_real_apply_of_mem_of_notMem]

/-- The real probability of any single binary matrix `M` under `bernoulliMatrixMeasure n p` is the
product of entry probabilities `p` for `1`s and `1 - p` for `0`s. -/
theorem bernoulliMatrixMeasure_real_singleton_eq_prod (n : ℕ) (p : unitInterval)
    (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    (bernoulliMatrixMeasure n p).real {M} =
      ∏ i : Fin n, ∏ j : Fin n, if M i j = 1 then (p : ℝ) else 1 - (p : ℝ) := by
  let e := Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2)
  have hpre : e ⁻¹' {M} = {e.symm M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, e, Matrix.ofMeasurableEquiv_apply,
      Matrix.ofMeasurableEquiv_symm_apply]
    exact (Equiv.eq_symm_apply Matrix.of).symm
  rw [measureReal_def, bernoulliMatrixMeasure_def,
    Measure.map_apply e.measurable (measurableSet_singleton M), hpre]
  simp only [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def, Matrix.ofMeasurableEquiv_symm_apply]
  exact bernoulliMeasure_fin2_real_singleton p (M i j)

private lemma prod_ite_bernoulli_eq_pow {n : ℕ} (p : unitInterval) (x : Fin n → Fin 2) :
    (∏ i : Fin n, if x i = 1 then (p : ℝ) else 1 - (p : ℝ)) =
      (p : ℝ) ^ (binaryWeight x) * (1 - (p : ℝ)) ^ (n - binaryWeight x) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = binaryWeight x :=
    (binaryWeight_eq_card_filter x).symm
  have h0 : (Finset.univ.filter fun i : Fin n ↦ ¬ x i = 1).card = n - binaryWeight x := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n ↦ x i = 1)
    rw [h1, Finset.card_univ, Fintype.card_fin] at hsum; omega
  rw [h1, h0]

/-- The real probability of a single binary matrix `M` factors as a product over its columns. -/
theorem bernoulliMatrixMeasure_real_singleton_eq_prod_cols (n : ℕ) (p : unitInterval)
    (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    (bernoulliMatrixMeasure n p).real {M} =
      ∏ j : Fin n,
        (p : ℝ) ^ (binaryWeight (colVec M j)) *
          (1 - (p : ℝ)) ^ (n - binaryWeight (colVec M j)) := by
  rw [bernoulliMatrixMeasure_real_singleton_eq_prod, Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simpa [colVec_apply] using prod_ite_bernoulli_eq_pow p (colVec M j)

/-- The real probability of a single binary matrix `M` equals
`p ^ (totalBinaryWeight M) * (1 - p) ^ (n ^ 2 - totalBinaryWeight M)`. -/
theorem bernoulliMatrixMeasure_real_singleton (n : ℕ) (p : unitInterval)
    (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    (bernoulliMatrixMeasure n p).real {M} =
      (p : ℝ) ^ (totalBinaryWeight M) *
        (1 - (p : ℝ)) ^ (n ^ 2 - totalBinaryWeight M) := by
  rw [bernoulliMatrixMeasure_real_singleton_eq_prod_cols, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← totalBinaryWeight_eq_sum_colVec]
  congr 2
  have hsum : (∑ j : Fin n, (n - binaryWeight (colVec M j))) + totalBinaryWeight M = n ^ 2 := by
    rw [totalBinaryWeight_eq_sum_colVec, ← Finset.sum_add_distrib]
    calc ∑ j : Fin n, (n - binaryWeight (colVec M j) + binaryWeight (colVec M j))
        = ∑ _j : Fin n, n := Finset.sum_congr rfl fun j _ ↦
            Nat.sub_add_cancel (binaryWeight_le (colVec M j))
      _ = n ^ 2 := by simp [sq]
  omega

/-- The real probability of any event `s` under `bernoulliMatrixMeasure n p` is the finite sum of
singleton probabilities over matrices in `s`. -/
theorem bernoulliMatrixMeasure_real_eq_sum (n : ℕ) (p : unitInterval)
    (s : Set (Matrix (Fin n) (Fin n) (Fin 2))) [DecidablePred (· ∈ s)] :
    (bernoulliMatrixMeasure n p).real s =
      ∑ M : Matrix (Fin n) (Fin n) (Fin 2),
        if M ∈ s then (bernoulliMatrixMeasure n p).real {M} else 0 := by
  let t : Finset (Matrix (Fin n) (Fin n) (Fin 2)) := Finset.univ.filter (· ∈ s)
  have ht : (t : Set (Matrix (Fin n) (Fin n) (Fin 2))) = s := by ext M; simp [t]
  conv_lhs => rw [← ht]
  rw [measureReal_def, ← sum_measure_singleton,
    ENNReal.toReal_sum fun M _ ↦ measure_ne_top (bernoulliMatrixMeasure n p) {M}]
  simp only [← measureReal_def, t, Finset.sum_filter]

/-- Indicator-sum formula for `(bernoulliMatrixMeasure n p).real s`, valid for arbitrary sets `s`
without a decidability hypothesis. -/
theorem bernoulliMatrixMeasure_real_eq_sum_indicator (n : ℕ) (p : unitInterval)
    (s : Set (Matrix (Fin n) (Fin n) (Fin 2))) :
    (bernoulliMatrixMeasure n p).real s =
      ∑ M : Matrix (Fin n) (Fin n) (Fin 2),
        s.indicator (fun A ↦ (bernoulliMatrixMeasure n p).real {A}) M := by
  classical
  rw [bernoulliMatrixMeasure_real_eq_sum]
  exact Finset.sum_congr rfl fun M _ ↦ by simp [Set.indicator_apply]

/-- Expectation under `bernoulliMatrixMeasure n p` is the finite weighted sum over all binary
matrices. -/
theorem bernoulliMatrixMeasure_integral_eq_sum (n : ℕ) (p : unitInterval)
    (f : Matrix (Fin n) (Fin n) (Fin 2) → ℝ) :
    ∫ M, f M ∂(bernoulliMatrixMeasure n p) =
      ∑ M : Matrix (Fin n) (Fin n) (Fin 2), (bernoulliMatrixMeasure n p).real {M} * f M := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- The i.i.d. Bernoulli matrix distribution is invariant under transposition. -/
theorem map_transpose_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure n p).map Matrix.transpose = bernoulliMatrixMeasure n p := by
  have _ : IsProbabilityMeasure ((bernoulliMatrixMeasure n p).map Matrix.transpose) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine Measure.ext_of_measureReal_singleton fun M ↦ ?_
  have hpre : (Matrix.transpose ⁻¹' {M} : Set (Matrix (Fin n) (Fin n) (Fin 2))) =
      {M.transpose} := by
    ext A; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, Matrix.transpose_transpose],
      fun h ↦ by rw [h, Matrix.transpose_transpose]⟩
  rw [map_measureReal_apply .of_discrete .of_discrete, hpre,
    bernoulliMatrixMeasure_real_singleton, bernoulliMatrixMeasure_real_singleton,
    totalBinaryWeight_transpose]

/-- Every individual entry `M i j` has law `Ber(1, 0, p)` under `bernoulliMatrixMeasure n p`. -/
theorem hasLaw_entry_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) (i j : Fin n) :
    HasLaw (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ M i j)
      Ber((1 : Fin 2), (0 : Fin 2), p) (bernoulliMatrixMeasure n p) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  let μRow : Measure (Fin n → Fin 2) := Measure.pi fun _ : Fin n ↦ Ber((1 : Fin 2), (0 : Fin 2), p)
  rw [bernoulliMatrixMeasure_def, Measure.map_map Measurable.of_discrete
    (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2)).measurable]
  have hcomp :
      (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ M i j) ∘
          Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2) =
        (fun r : Fin n → Fin 2 ↦ r j) ∘ (fun f : Fin n → Fin n → Fin 2 ↦ f i) := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    (measurePreserving_eval (fun _ : Fin n ↦ μRow) i).map_eq]
  exact (measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : Fin 2), (0 : Fin 2), p)) j).map_eq

/-- All `n^2` entries `(M i j)` are mutually independent under `bernoulliMatrixMeasure n p`. -/
theorem iIndepFun_entry_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) :
    iIndepFun (fun (ij : Fin n × Fin n) (M : Matrix (Fin n) (Fin n) (Fin 2)) ↦ M ij.1 ij.2)
      (bernoulliMatrixMeasure n p) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Measurable.of_discrete.aemeasurable]
  have hmarg : (fun ij : Fin n × Fin n ↦
      (bernoulliMatrixMeasure n p).map
        (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ M ij.1 ij.2)) =
      fun _ ↦ Ber((1 : Fin 2), (0 : Fin 2), p) :=
    funext fun ij ↦ (hasLaw_entry_bernoulliMatrixMeasure n p ij.1 ij.2).map_eq
  rw [hmarg]
  have _ : IsProbabilityMeasure
      ((bernoulliMatrixMeasure n p).map
        (fun (M : Matrix (Fin n) (Fin n) (Fin 2)) (ij : Fin n × Fin n) ↦ M ij.1 ij.2)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine Measure.ext_of_measureReal_singleton fun f ↦ ?_
  let M : Matrix (Fin n) (Fin n) (Fin 2) := Matrix.of fun i j ↦ f (i, j)
  have hpre :
      (fun (A : Matrix (Fin n) (Fin n) (Fin 2)) (ij : Fin n × Fin n) ↦ A ij.1 ij.2) ⁻¹' {f} =
        {M} := by
    ext A; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun h (i, j), fun h ↦ by subst h; funext ⟨i, j⟩; rfl⟩
  rw [map_measureReal_apply .of_discrete .of_discrete, hpre,
    bernoulliMatrixMeasure_real_singleton_eq_prod, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def]; exact (bernoulliMeasure_fin2_real_singleton p (f (i, j))).symm

/-- The `n` rows of a random binary matrix are mutually independent under
`bernoulliMatrixMeasure n p`. -/
theorem iIndepFun_rowVec_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) :
    iIndepFun (fun (i : Fin n) (M : Matrix (Fin n) (Fin n) (Fin 2)) ↦ rowVec M i)
      (bernoulliMatrixMeasure n p) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Measurable.of_discrete.aemeasurable]
  let μRow : Measure (Fin n → Fin 2) := Measure.pi fun _ : Fin n ↦ Ber((1 : Fin 2), (0 : Fin 2), p)
  have hcomp :
      (fun (M : Matrix (Fin n) (Fin n) (Fin 2)) (i : Fin n) ↦ rowVec M i) ∘
          Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2) = id := by
    funext f i j; simp [rowVec_apply]
  have hleft :
      (bernoulliMatrixMeasure n p).map
          (fun (M : Matrix (Fin n) (Fin n) (Fin 2)) (i : Fin n) ↦ rowVec M i) =
        Measure.pi fun _ : Fin n ↦ μRow := by
    rw [bernoulliMatrixMeasure_def, Measure.map_map Measurable.of_discrete
      (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2)).measurable, hcomp]
    exact Measure.map_id
  have hmarg : ∀ i : Fin n,
      (bernoulliMatrixMeasure n p).map
          (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ rowVec M i) = μRow := fun i ↦ by
    have hcomp_i :
        (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ rowVec M i) ∘
            Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2) =
          fun f : Fin n → Fin n → Fin 2 ↦ f i := by
      funext f j; simp [rowVec_apply]
    rw [bernoulliMatrixMeasure_def, Measure.map_map Measurable.of_discrete
      (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (Fin 2)).measurable, hcomp_i]
    exact (measurePreserving_eval (fun _ : Fin n ↦ μRow) i).map_eq
  rw [hleft]; congr 1; exact funext fun i ↦ (hmarg i).symm

/-- The `n` columns of a random binary matrix are mutually independent under
`bernoulliMatrixMeasure n p`. -/
theorem iIndepFun_colVec_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) :
    iIndepFun (fun (j : Fin n) (M : Matrix (Fin n) (Fin n) (Fin 2)) ↦ colVec M j)
      (bernoulliMatrixMeasure n p) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Measurable.of_discrete.aemeasurable]
  have hrow := (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (j : Fin n) (M : Matrix (Fin n) (Fin n) (Fin 2)) ↦ rowVec M j)
    fun _ ↦ Measurable.of_discrete.aemeasurable).mp (iIndepFun_rowVec_bernoulliMatrixMeasure n p)
  have h1 :
      (bernoulliMatrixMeasure n p).map
          (fun (M : Matrix (Fin n) (Fin n) (Fin 2)) (j : Fin n) ↦ colVec M j) =
        (bernoulliMatrixMeasure n p).map
          (fun (M : Matrix (Fin n) (Fin n) (Fin 2)) (j : Fin n) ↦ rowVec M j) := by
    conv_rhs => rw [← map_transpose_bernoulliMatrixMeasure n p]
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1; funext M j; exact (rowVec_transpose M j).symm
  have h2 : ∀ j : Fin n,
      (bernoulliMatrixMeasure n p).map
          (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ colVec M j) =
        (bernoulliMatrixMeasure n p).map
          (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ rowVec M j) := fun j ↦ by
    conv_rhs => rw [← map_transpose_bernoulliMatrixMeasure n p]
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1; funext M; exact (rowVec_transpose M j).symm
  rw [h1]; simpa only [h2] using hrow

/-- Each column Hamming weight has the binomial distribution `Bin(n, p)` under
`bernoulliMatrixMeasure n p`. -/
theorem hasLaw_colWeight_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) (j : Fin n) :
    HasLaw (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ binaryWeight (colVec M j))
      Bin(n, p) (bernoulliMatrixMeasure n p) := by
  have hindep_col :
      iIndepFun (fun (i : Fin n) (M : Matrix (Fin n) (Fin n) (Fin 2)) ↦ (M i j).val)
        (bernoulliMatrixMeasure n p) :=
    ((iIndepFun_entry_bernoulliMatrixMeasure n p).precomp
      (g := fun i : Fin n ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)).comp
      (fun _ ↦ Fin.val) (fun _ ↦ Measurable.of_discrete)
  have hval : HasLaw (Fin.val : Fin 2 → ℕ) Ber((1 : ℕ), 0, p) Ber((1 : Fin 2), (0 : Fin 2), p) :=
    ⟨Measurable.of_discrete.aemeasurable, by simp [map_bernoulliMeasure]⟩
  have hlaw : ∀ i : Fin n,
      HasLaw (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ (M i j).val)
        Ber((1 : ℕ), 0, p) (bernoulliMatrixMeasure n p) :=
    fun i ↦ hval.comp (hasLaw_entry_bernoulliMatrixMeasure n p i j)
  simpa only [Fintype.card_fin, binaryWeight_def, colVec_apply] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep_col hlaw

/-- The `n` column Hamming weights are mutually independent under `bernoulliMatrixMeasure n p`. -/
theorem iIndepFun_colWeight_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) :
    iIndepFun (fun (j : Fin n) (M : Matrix (Fin n) (Fin n) (Fin 2)) ↦
      binaryWeight (colVec M j)) (bernoulliMatrixMeasure n p) :=
  (iIndepFun_colVec_bernoulliMatrixMeasure n p).comp
    (fun _ ↦ binaryWeight) (fun _ ↦ Measurable.of_discrete)

/-- For each `k : ℕ`, the cardinality `|𝒫_k|` of the bucket of columns of Hamming weight `k` has
the binomial distribution `Bin(n, Bin(n, p).real {k})` under `bernoulliMatrixMeasure n p`. -/
theorem hasLaw_card_colWeightBucket_bernoulliMatrixMeasure (n : ℕ) (p : unitInterval) (k : ℕ) :
    HasLaw (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦
        (colWeightBucket (colVec M) k).card)
      Bin(n, ⟨Bin(n, p).real {k}, measureReal_nonneg, measureReal_le_one⟩)
      (bernoulliMatrixMeasure n p) := by
  let ind : ℕ → ℕ := ({k} : Set ℕ).indicator (1 : ℕ → ℕ)
  have hindep :
      iIndepFun (fun (j : Fin n) (M : Matrix (Fin n) (Fin n) (Fin 2)) ↦
        ind (binaryWeight (colVec M j))) (bernoulliMatrixMeasure n p) :=
    (iIndepFun_colWeight_bernoulliMatrixMeasure n p).comp
      (fun _ ↦ ind) (fun _ ↦ Measurable.of_discrete)
  have hindLaw : HasLaw ind
      Ber((1 : ℕ), 0, ⟨Bin(n, p).real {k}, measureReal_nonneg, measureReal_le_one⟩) Bin(n, p) :=
    hasLaw_indicator_one_bernoulliMeasure (measurableSet_singleton k).nullMeasurableSet
  have hlaw : ∀ j : Fin n,
      HasLaw (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦
          ind (binaryWeight (colVec M j)))
        Ber((1 : ℕ), 0, ⟨Bin(n, p).real {k}, measureReal_nonneg, measureReal_le_one⟩)
        (bernoulliMatrixMeasure n p) :=
    fun j ↦ hindLaw.comp (hasLaw_colWeight_bernoulliMatrixMeasure n p j)
  have hsum :
      (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦
          ∑ j : Fin n, ind (binaryWeight (colVec M j))) =
        fun M ↦ (colWeightBucket (colVec M) k).card := by
    funext M
    rw [colWeightBucket_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ind, Pi.single_apply]
  simpa only [Fintype.card_fin, hsum] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw

end Papers.arxiv_2310_16715
