module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.Defs
public import Papers.arxiv_2311_13219.AuxiliaryConcentration
public import Papers.arxiv_2311_13219.TruncatedMoments
public import Papers.arxiv_2311_13219.CriticalOutlierRatio

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Dual-Certificate Subset Restriction, Expectation, and Rademacher-Wishart Concentration

Measure-preserving subset restrictions, expectation identities for the truncated Gaussian-Rademacher
dual certificate `dualCertMatrix`, and Rademacher-Gaussian Wishart spectral norm concentration:

1. Subset row-sign restriction `restrictJointToFinset` preserving `phaseLiftJointMeasure`,
   exact entrywise and matrix expectation identities `integral_dualCertMatrix_apply` and
   `integral_dualCertMatrix`, and the expected positive-definite quadratic lower bound
   `integral_quadForm_dualCertMatrix_ge_on_perp` on `u₀^\perp`.
2. Rademacher-Gaussian Wishart spectral norm concentration `lemma5_rademacher_wishart_spectralNorm`
   and its subset-sum specialization `lemma5_rademacher_wishart_finset`.

## Main declarations

* `Papers.arxiv_2311_13219.restrictJointToFinset`,
  `Papers.arxiv_2311_13219.measurePreserving_restrictJointToFinset`,
  `Papers.arxiv_2311_13219.integral_dualCertMatrix_apply`,
  `Papers.arxiv_2311_13219.integral_dualCertMatrix`,
  `Papers.arxiv_2311_13219.integral_quadForm_dualCertMatrix_ge_on_perp`.
* `Papers.arxiv_2311_13219.lemma5SampleConst`,
  `Papers.arxiv_2311_13219.lemma5RateConst`,
  `Papers.arxiv_2311_13219.lemma5_rademacher_wishart_spectralNorm`,
  `Papers.arxiv_2311_13219.lemma5_rademacher_wishart_finset`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Eq. (18), Section 4.1, and Lemma 5 of
`arXiv:2311.13219v1`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### 1. Subset Restriction, Common Helpers, and Expectation Identity Eq. (18) -/

/-- Restricts a joint Gaussian-Rademacher sample `(a, ε)` on `Fin m` to the rows indexed by
`S : Finset (Fin m)` via `S.equivFin.symm : Fin S.card ≃ S`. -/
def restrictJointToFinset {m n : ℕ} (S : Finset (Fin m))
    (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) :
    (Fin S.card → Fin n → ℝ) × (Fin S.card → ℝ) :=
  (fun k ↦ p.1 (S.equivFin.symm k : Fin m), fun k ↦ p.2 (S.equivFin.symm k : Fin m))

theorem restrictJointToFinset_def {m n : ℕ} (S : Finset (Fin m))
    (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) :
    restrictJointToFinset S p =
      (fun k ↦ p.1 (S.equivFin.symm k : Fin m), fun k ↦ p.2 (S.equivFin.symm k : Fin m)) := by
  rfl

@[simp] theorem restrictJointToFinset_fst {m n : ℕ} (S : Finset (Fin m))
    (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) (k : Fin S.card) :
    (restrictJointToFinset S p).1 k = p.1 (S.equivFin.symm k : Fin m) := by rfl

@[simp] theorem restrictJointToFinset_snd {m n : ℕ} (S : Finset (Fin m))
    (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) (k : Fin S.card) :
    (restrictJointToFinset S p).2 k = p.2 (S.equivFin.symm k : Fin m) := by rfl

/-- Restricting `(a, ε)` to any `S : Finset (Fin m)` pushes `phaseLiftJointMeasure m n` forward to
`phaseLiftJointMeasure S.card n`. -/
theorem measurePreserving_restrictJointToFinset {m n : ℕ} (S : Finset (Fin m)) :
    MeasurePreserving (restrictJointToFinset S)
      (phaseLiftJointMeasure m n) (phaseLiftJointMeasure S.card n) := by
  let emb : Fin S.card ↪ Fin m :=
    S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  rw [phaseLiftJointMeasure_def, phaseLiftJointMeasure_def, stdGaussianMatrixMeasure_def,
    stdGaussianMatrixMeasure_def, stdRademacherVecMeasure_def, stdRademacherVecMeasure_def]
  exact MeasurePreserving.prod
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ stdGaussianVecMeasure n) emb)
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ rademacherMeasure) emb)

/-- Restricting the sensing-matrix component to `S` preserves `stdGaussianMatrixMeasure`. -/
theorem measurePreserving_restrictJointToFinset_fst {m n : ℕ} (S : Finset (Fin m)) :
    MeasurePreserving (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
      (restrictJointToFinset S p).1) (phaseLiftJointMeasure m n)
      (stdGaussianMatrixMeasure S.card n) :=
  MeasurePreserving.comp ⟨measurable_fst, map_fst_phaseLiftJointMeasure S.card n⟩
    (measurePreserving_restrictJointToFinset S)

/-- Reindexing a sum over `Fin S.card` back to `S` along `S.equivFin.symm`. -/
theorem sum_fin_card_eq_sum_finset {m : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin m)) (g : Fin m → M) :
    (∑ k : Fin S.card, g (S.equivFin.symm k : Fin m)) = ∑ i ∈ S, g i :=
  (Equiv.sum_comp S.equivFin.symm (fun x : S ↦ g (x : Fin m))).trans (Finset.sum_coe_sort S g)

/-- Lower bound `(17 / 20) * m ≤ |Sᶜ|` and nonemptiness of `Sᶜ` for `s < criticalOutlierRatio`
and `20 ≤ m`. -/
theorem Sc_card_lower {m : ℕ} {s : ℝ} (hs_lt : s < criticalOutlierRatio)
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm20 : (20 : ℝ) ≤ m) :
    (17 / 20 : ℝ) * (m : ℝ) ≤ (Sᶜ.card : ℝ) ∧ 1 ≤ Sᶜ.card := by
  have hs320 : s < 3 / 20 := hs_lt.trans criticalOutlierRatio_lt_three_twentieths
  have hadd : (S.card : ℝ) + (Sᶜ.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin m)
  have hge : (17 / 20 : ℝ) * (m : ℝ) ≤ (Sᶜ.card : ℝ) := by nlinarith
  exact ⟨hge, by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Sᶜ.card : ℝ))⟩

/-- Cardinality of `Sᶜ` is at most `m`. -/
theorem Sc_card_le_m {m : ℕ} (S : Finset (Fin m)) : (Sᶜ.card : ℝ) ≤ m := by
  exact_mod_cast (Finset.card_le_univ Sᶜ).trans_eq (Fintype.card_fin m)

/-- Measurability of `v ↦ dotProduct v x`. -/
theorem measurable_dotProduct_const {n : ℕ} (x : Fin n → ℝ) :
    Measurable (fun v : Fin n → ℝ ↦ dotProduct v x) := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const

/-- Continuity of `frobeniusNorm` on real matrices. -/
theorem continuous_frobeniusNorm_matrix {r c : ℕ} :
    Continuous (frobeniusNorm : Matrix (Fin r) (Fin c) ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  exact continuous_norm.congr fun X ↦ (frobeniusNorm_def X).symm

/-- Continuity of `spectralNorm` on real square matrices. -/
theorem continuous_spectralNorm_matrix {n : ℕ} :
    Continuous (spectralNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_norm.congr fun X ↦ (spectralNorm_def X).symm

private lemma measurable_matrix_of {α : Type*} [MeasurableSpace α] {r c : ℕ}
    (F : α → Matrix (Fin r) (Fin c) ℝ) (hF : ∀ j l, Measurable fun x ↦ F x j l) :
    Measurable F :=
  Measurable.of_eval_matrix F hF

private lemma measurable_p1_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)

private lemma measurable_p2_entry {m n : ℕ} (i : Fin m) :
    Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 i) :=
  (measurable_pi_apply i).comp measurable_snd

/-- Scalar-multiplication equivariance of `projTangentPerp`. -/
theorem projTangentPerp_smul {n : ℕ} (u₀ : Fin n → ℝ) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    projTangentPerp u₀ (c • X) = c • projTangentPerp u₀ X := by
  simp [projTangentPerp_def]

/-- Additivity of `projTangentPerp` over finite sums. -/
theorem projTangentPerp_sum {n : ℕ} {ι : Type*} (u₀ : Fin n → ℝ) (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    projTangentPerp u₀ (∑ i ∈ s, f i) = ∑ i ∈ s, projTangentPerp u₀ (f i) := by
  simp [projTangentPerp_def, Matrix.mul_sum, Matrix.sum_mul]

/-- Measurability of `p ↦ dualCertY0 p.1 S`. -/
theorem measurable_dualCertY0 {m n : ℕ} (S : Finset (Fin m)) :
    Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dualCertY0 p.1 S) :=
  measurable_matrix_of _ fun j l ↦ by
    simp only [dualCertY0_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneLift_apply]
    exact Finset.measurable_sum Sᶜ fun i _ ↦
      measurable_const.mul ((measurable_p1_entry i j).mul (measurable_p1_entry i l))

/-- Measurability of `p ↦ dualCertY1 p.1 S u₀`. -/
theorem measurable_dualCertY1 {m n : ℕ} (S : Finset (Fin m)) (u₀ : Fin n → ℝ) :
    Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dualCertY1 p.1 S u₀) :=
  measurable_matrix_of _ fun j l ↦ by
    simp only [dualCertY1_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneLift_apply]
    refine Finset.measurable_sum Sᶜ fun i _ ↦ ?_
    have hX : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dotProduct (p.1 i) u₀) :=
      (measurable_dotProduct_const u₀).comp ((measurable_pi_apply i).comp measurable_fst)
    exact (measurable_const.mul ((hX.pow_const 2).mul
      ((measurable_const.indicator measurableSet_Icc).comp hX))).mul
      ((measurable_p1_entry i j).mul (measurable_p1_entry i l))

/-- Measurability of `p ↦ dualCertY2 p.1 S p.2`. -/
theorem measurable_dualCertY2 {m n : ℕ} (S : Finset (Fin m)) :
    Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dualCertY2 p.1 S p.2) :=
  measurable_matrix_of _ fun j l ↦ by
    simp only [dualCertY2_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneLift_apply]
    exact Finset.measurable_sum S fun i _ ↦
      (measurable_const.mul (measurable_p2_entry i)).mul
        ((measurable_p1_entry i j).mul (measurable_p1_entry i l))

/-- Measurability of `projTangentPerp u₀`. -/
theorem measurable_projTangentPerp_const {n : ℕ} (u₀ : Fin n → ℝ) :
    Measurable (projTangentPerp u₀) :=
  measurable_matrix_of _ fun j l ↦ by
    simp only [projTangentPerp_def, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (Finset.measurable_sum Finset.univ fun b _ ↦
        measurable_const.mul
          (Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ))).mul
        measurable_const

/-- Measurability of `projTangent u₀`. -/
theorem measurable_projTangent_const {n : ℕ} (u₀ : Fin n → ℝ) :
    Measurable (projTangent u₀) :=
  measurable_matrix_of _ fun j l ↦ by
    simp only [projTangent_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine ((Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul
        (Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ))).add
      (Finset.measurable_sum Finset.univ fun a _ ↦
        (Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).mul
          measurable_const)).sub
      ((Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul
        (Finset.measurable_sum Finset.univ fun b _ ↦
          (Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).mul
            measurable_const)).mul measurable_const)

/-- Mean zero of linear projections `v ↦ dotProduct v x` under `stdGaussianVecMeasure n`. -/
theorem integral_dotProduct_stdGaussianVecMeasure {n : ℕ} (x : Fin n → ℝ) :
    ∫ v, dotProduct v x ∂(stdGaussianVecMeasure n) = 0 := by
  have hm := measurable_dotProduct_const x
  have h := integral_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal (dotProduct x x))
  change ∫ y : ℝ, id y ∂(gaussianReal (0 : ℝ) (Real.toNNReal (dotProduct x x))) = 0 at h
  rw [← map_dotProduct_stdGaussianVecMeasure x,
    integral_map hm.aemeasurable measurable_id.aestronglyMeasurable] at h
  exact h

/-- Integrability of linear projections `v ↦ dotProduct v x` under `stdGaussianVecMeasure n`. -/
theorem integrable_dotProduct_stdGaussianVecMeasure {n : ℕ} (x : Fin n → ℝ) :
    Integrable (fun v : Fin n → ℝ ↦ dotProduct v x) (stdGaussianVecMeasure n) := by
  have hm := measurable_dotProduct_const x
  have hint : Integrable (id : ℝ → ℝ)
      ((stdGaussianVecMeasure n).map (fun v ↦ dotProduct v x)) := by
    rw [map_dotProduct_stdGaussianVecMeasure x]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_map_measure hint.aestronglyMeasurable hm.aemeasurable).mp hint

/-- Integrability of squared projections `v ↦ (dotProduct v x)^2` under `stdGaussianVecMeasure`. -/
theorem integrable_dotProduct_sq_stdGaussianVecMeasure {n : ℕ} (x : Fin n → ℝ) :
    Integrable (fun v : Fin n → ℝ ↦ (dotProduct v x) ^ 2) (stdGaussianVecMeasure n) := by
  have hm := measurable_dotProduct_const x
  have hint : Integrable (fun t : ℝ ↦ t ^ 2)
      ((stdGaussianVecMeasure n).map (fun v ↦ dotProduct v x)) := by
    rw [map_dotProduct_stdGaussianVecMeasure x]
    exact TauCeti.integrable_pow_gaussianReal 0 _ 2
  exact (integrable_map_measure hint.aestronglyMeasurable hm.aemeasurable).mp hint

/-- Second moment `∫ v, (dotProduct v x)^2 = dotProduct x x` under `stdGaussianVecMeasure n`. -/
theorem integral_dotProduct_sq_stdGaussianVecMeasure {n : ℕ} (x : Fin n → ℝ) :
    ∫ v, (dotProduct v x) ^ 2 ∂(stdGaussianVecMeasure n) = dotProduct x x := by
  have hm := measurable_dotProduct_const x
  have hvar := variance_id_gaussianReal (μ := 0) (v := Real.toNNReal (dotProduct x x))
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero,
    Real.coe_toNNReal _ (dotProduct_self_nonneg x)] at hvar
  exact (integral_map hm.aemeasurable (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
    (μ := stdGaussianVecMeasure n)).symm.trans
    (by rw [map_dotProduct_stdGaussianVecMeasure x]; exact hvar)

/-- Covariance `∫ v, dotProduct v x * dotProduct v y = dotProduct x y` under
`stdGaussianVecMeasure n`. -/
theorem integral_dotProduct_mul_stdGaussianVecMeasure {n : ℕ} (x y : Fin n → ℝ) :
    ∫ v, dotProduct v x * dotProduct v y ∂(stdGaussianVecMeasure n) = dotProduct x y := by
  have hpol : (fun v : Fin n → ℝ ↦ dotProduct v x * dotProduct v y) =
      fun v ↦ (1 / 4 : ℝ) * ((dotProduct v (x + y)) ^ 2 - (dotProduct v (x - y)) ^ 2) := by
    ext v; simp only [dotProduct_add, dotProduct_sub]; ring
  rw [hpol, integral_const_mul, integral_sub
    (integrable_dotProduct_sq_stdGaussianVecMeasure (x + y))
    (integrable_dotProduct_sq_stdGaussianVecMeasure (x - y)),
    integral_dotProduct_sq_stdGaussianVecMeasure (x + y),
    integral_dotProduct_sq_stdGaussianVecMeasure (x - y)]
  simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    dotProduct_comm y x]; ring

/-- Symmetry of the orthogonal projection matrix `1 - rankOneLift u₀`. -/
theorem one_sub_rankOneLift_symm {n : ℕ} (u₀ : Fin n → ℝ) :
    (1 - rankOneLift u₀)ᵀ = 1 - rankOneLift u₀ := by
  rw [transpose_sub, transpose_one, (isSymm_rankOneLift u₀).eq]

private lemma one_sub_rankOneLift_mulVec_apply_eq_dotProduct {n : ℕ} (u₀ v : Fin n → ℝ)
    (j : Fin n) :
    ((1 - rankOneLift u₀).mulVec v) j = dotProduct v ((1 - rankOneLift u₀) j) := by
  simp only [Matrix.mulVec, dotProduct, mul_comm]

private lemma clean_weight_entry_expectation {n : ℕ} {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1)
    (j k : Fin n) :
    let wClean : ℝ → ℝ := fun x ↦ beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x
    Integrable (fun v : Fin n → ℝ ↦ wClean (dotProduct v u₀) * rankOneLift v j k)
      (stdGaussianVecMeasure n) ∧
    (∫ v, wClean (dotProduct v u₀) * rankOneLift v j k ∂(stdGaussianVecMeasure n)) =
      (beta0 - alpha0) * (1 - rankOneLift u₀) j k := by
  intro wClean
  let μ := stdGaussianVecMeasure n
  let X : (Fin n → ℝ) → ℝ := fun v ↦ dotProduct v u₀
  let W : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ (1 - rankOneLift u₀).mulVec v
  have hXm : Measurable X := measurable_dotProduct_const u₀
  have hWm : Measurable W := measurable_pi_iff.mpr fun i ↦ by
    simp only [W, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (measurable_pi_apply l)
  have hindUW : IndepFun X W μ := indepFun_dotProduct_one_sub_rankOneLift_mulVec hu₀
  have hmapX : μ.map X = gaussianReal 0 1 := map_dotProduct_stdGaussianVecMeasure_of_unit hu₀
  have hw_meas : Measurable wClean :=
    measurable_const.sub ((continuous_pow 2).measurable.mul
      (measurable_const.indicator measurableSet_Icc))
  have hw_bdd : ∀ x : ℝ, |wClean x| ≤ 9 := fun x ↦ by
    obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
    by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3
    · simp only [wClean, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
    · simp only [wClean, Set.indicator_of_notMem hx, mul_zero, sub_zero]
      rw [abs_le]; constructor <;> linarith
  have hv_decomp : ∀ v : Fin n → ℝ, ∀ i : Fin n, v i = X v * u₀ i + W v i := fun v i ↦ by
    have h1 : W v = v - (dotProduct u₀ v) • u₀ := by
      dsimp [W]; rw [sub_mulVec, one_mulVec, rankOneLift_def, vecOuter_mulVec]
    have h2 := congrFun h1 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_comm u₀ v] at h2
    dsimp [X]; linarith
  let f₁ : (Fin n → ℝ) → ℝ := fun v ↦ (wClean (X v) * (X v) ^ 2) * (u₀ j * u₀ k)
  let f₂ : (Fin n → ℝ) → ℝ := fun v ↦ (wClean (X v) * X v) * (u₀ j * W v k + W v j * u₀ k)
  let f₃ : (Fin n → ℝ) → ℝ := fun v ↦ wClean (X v) * (W v j * W v k)
  have hsum_eq : (fun v : Fin n → ℝ ↦ wClean (X v) * rankOneLift v j k) =
      fun v ↦ (f₁ v + f₂ v) + f₃ v := by
    ext v; rw [rankOneLift_apply, hv_decomp v j, hv_decomp v k]; dsimp [f₁, f₂, f₃]; ring
  have hf₁_int : Integrable f₁ μ := by
    refine ((integrable_dotProduct_sq_stdGaussianVecMeasure u₀).const_mul
      (9 * |u₀ j * u₀ k|)).mono
      (((hw_meas.comp hXm).mul (hXm.pow_const 2)).mul measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    dsimp [f₁, X]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (dotProduct v u₀)),
      abs_of_nonneg (by positivity : 0 ≤ 9 * |u₀ j * u₀ k| * (dotProduct v u₀) ^ 2)]
    calc |wClean (dotProduct v u₀)| * (dotProduct v u₀) ^ 2 * |u₀ j * u₀ k|
        ≤ 9 * (dotProduct v u₀) ^ 2 * |u₀ j * u₀ k| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hw_bdd (dotProduct v u₀))
              (sq_nonneg (dotProduct v u₀)))
            (abs_nonneg _)
      _ = 9 * |u₀ j * u₀ k| * (dotProduct v u₀) ^ 2 := by ring
  have hf₁_mean : ∫ v, f₁ v ∂μ = 0 := by
    dsimp [f₁]; rw [integral_mul_const]
    have hpull : ∫ v, wClean (X v) * (X v) ^ 2 ∂μ =
        ∫ x, wClean x * x ^ 2 ∂(gaussianReal 0 1) := by
      have hm := integral_map (μ := μ) hXm.aemeasurable
        (hw_meas.mul (continuous_pow 2).measurable).aestronglyMeasurable
        (f := fun x : ℝ ↦ wClean x * x ^ 2)
      rw [hmapX] at hm; exact hm.symm
    have hpull2 : ∫ x, wClean x * x ^ 2 ∂(gaussianReal 0 1) =
        ∫ x, (beta0 * x ^ 2 - x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x)
          ∂(gaussianReal 0 1) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3 <;> simp [wClean, hx]; ring)
    rw [hpull, hpull2, centered_and_psiOrliczNorm_beta0_sq_sub_pow_four.1, zero_mul]
  let g₂ : ℝ → ℝ := fun x ↦ wClean x * x
  let h₂ : (Fin n → ℝ) → ℝ := fun w ↦ u₀ j * w k + w j * u₀ k
  have hg₂_meas : Measurable g₂ := hw_meas.mul measurable_id
  have hh₂_meas : Measurable h₂ :=
    (measurable_const.mul (measurable_pi_apply k)).add
      ((measurable_pi_apply j).mul measurable_const)
  have hind₂ : IndepFun (g₂ ∘ X) (h₂ ∘ W) μ := hindUW.comp hg₂_meas hh₂_meas
  have hg₂_int : Integrable (g₂ ∘ X) μ :=
    ((integrable_dotProduct_stdGaussianVecMeasure u₀).const_mul 9).mono
      (hg₂_meas.comp hXm).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
        dsimp [g₂, X]
        rw [abs_mul, abs_mul (9 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 9)]
        exact mul_le_mul_of_nonneg_right (hw_bdd _) (abs_nonneg _))
  have hW_int : ∀ l : Fin n, Integrable (fun v ↦ W v l) μ := fun l ↦ by
    simp_rw [W, one_sub_rankOneLift_mulVec_apply_eq_dotProduct]
    exact integrable_dotProduct_stdGaussianVecMeasure _
  have hh₂_int : Integrable (h₂ ∘ W) μ :=
    ((hW_int k).const_mul (u₀ j)).add ((hW_int j).mul_const (u₀ k))
  have hf₂_int : Integrable f₂ μ := IndepFun.integrable_mul hind₂ hg₂_int hh₂_int
  have hf₂_mean : ∫ v, f₂ v ∂μ = 0 := by
    change ∫ v, (g₂ ∘ X) v * (h₂ ∘ W) v ∂μ = 0
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind₂ hg₂_int.aestronglyMeasurable
      hh₂_int.aestronglyMeasurable]
    have hh₂_zero : ∫ v, (h₂ ∘ W) v ∂μ = 0 := by
      change ∫ v, (u₀ j * W v k + W v j * u₀ k) ∂μ = 0
      have hW0 : ∀ l : Fin n, ∫ v, W v l ∂μ = 0 := fun l ↦ by
        simp_rw [W, one_sub_rankOneLift_mulVec_apply_eq_dotProduct]
        exact integral_dotProduct_stdGaussianVecMeasure _
      rw [integral_add ((hW_int k).const_mul _) ((hW_int j).mul_const _),
        integral_const_mul, integral_mul_const, hW0 k, hW0 j, mul_zero, zero_mul, add_zero]
    rw [hh₂_zero, mul_zero]
  let h₃ : (Fin n → ℝ) → ℝ := fun w ↦ w j * w k
  have hh₃_meas : Measurable h₃ := (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hind₃ : IndepFun (wClean ∘ X) (h₃ ∘ W) μ := hindUW.comp hw_meas hh₃_meas
  have hwX_int : Integrable (wClean ∘ X) μ :=
    (integrable_const (9 : ℝ)).mono (hw_meas.comp hXm).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
        exact hw_bdd (X v))
  have hh₃_int : Integrable (h₃ ∘ W) μ := by
    have hpol : (h₃ ∘ W) = fun v : Fin n → ℝ ↦ (1 / 4 : ℝ) *
        ((dotProduct v ((1 - rankOneLift u₀) j + (1 - rankOneLift u₀) k)) ^ 2 -
          (dotProduct v ((1 - rankOneLift u₀) j - (1 - rankOneLift u₀) k)) ^ 2) := by
      ext v; change W v j * W v k = _; dsimp [W]
      rw [one_sub_rankOneLift_mulVec_apply_eq_dotProduct,
        one_sub_rankOneLift_mulVec_apply_eq_dotProduct, dotProduct_add, dotProduct_sub]; ring
    rw [hpol]
    exact ((integrable_dotProduct_sq_stdGaussianVecMeasure _).sub
      (integrable_dotProduct_sq_stdGaussianVecMeasure _)).const_mul (1 / 4)
  have hf₃_int : Integrable f₃ μ := IndepFun.integrable_mul hind₃ hwX_int hh₃_int
  have hf₃_mean : ∫ v, f₃ v ∂μ = (beta0 - alpha0) * (1 - rankOneLift u₀) j k := by
    change ∫ v, (wClean ∘ X) v * (h₃ ∘ W) v ∂μ = _
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind₃ hwX_int.aestronglyMeasurable
      hh₃_int.aestronglyMeasurable]
    have hm_w : ∫ v, (wClean ∘ X) v ∂μ = beta0 - alpha0 := by
      have hm := integral_map (μ := μ) hXm.aemeasurable hw_meas.aestronglyMeasurable (f := wClean)
      rw [hmapX] at hm; dsimp only [Function.comp_apply]; rw [← hm]
      have hi_ind : Integrable (fun x : ℝ ↦ x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x)
          (gaussianReal 0 1) :=
        (TauCeti.integrable_pow_gaussianReal 0 1 2).mono
          ((continuous_pow 2).measurable.mul
            (measurable_const.indicator measurableSet_Icc)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3 <;> simp [hx, sq_nonneg])
      dsimp [wClean]
      rw [integral_sub (integrable_const beta0) hi_ind, integral_const, probReal_univ, one_smul,
        ← alpha0_def]
    have hm_h₃ : ∫ v, (h₃ ∘ W) v ∂μ = (1 - rankOneLift u₀) j k := by
      change ∫ v, W v j * W v k ∂μ = _
      simp_rw [W, one_sub_rankOneLift_mulVec_apply_eq_dotProduct]
      rw [integral_dotProduct_mul_stdGaussianVecMeasure]
      have hidem := congrFun (congrFun (one_sub_rankOneLift_mul_self hu₀) j) k
      rw [Matrix.mul_apply] at hidem
      have hsymm := one_sub_rankOneLift_symm u₀
      have hdot : dotProduct ((1 - rankOneLift u₀) j) ((1 - rankOneLift u₀) k) =
          ∑ l : Fin n, (1 - rankOneLift u₀) j l * (1 - rankOneLift u₀) l k := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlk := congrFun (congrFun hsymm l) k; rw [Matrix.transpose_apply] at hlk; rw [hlk]
      rw [hdot, hidem]
    rw [hm_w, hm_h₃]
  refine ⟨by rw [hsum_eq]; exact (hf₁_int.add hf₂_int).add hf₃_int, ?_⟩
  rw [hsum_eq]
  change ∫ v, ((f₁ + f₂) v + f₃ v) ∂μ = _
  rw [integral_add (hf₁_int.add hf₂_int) hf₃_int]
  change (∫ v, (f₁ v + f₂ v) ∂μ) + ∫ v, f₃ v ∂μ = _
  rw [integral_add hf₁_int hf₂_int, hf₁_mean, hf₂_mean, hf₃_mean, add_zero, zero_add]

private lemma integrable_and_integral_dualCertMatrix_apply {m n : ℕ} (S : Finset (Fin m))
    {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1) (j k : Fin n) :
    Integrable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dualCertMatrix p.1 S p.2 u₀ j k)
      (phaseLiftJointMeasure m n) ∧
    ∫ p, dualCertMatrix p.1 S p.2 u₀ j k ∂(phaseLiftJointMeasure m n) =
      (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) * (1 - rankOneLift u₀) j k := by
  let μ := phaseLiftJointMeasure m n
  have hexp_entry : (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
      dualCertMatrix p.1 S p.2 u₀ j k) =
      fun p ↦ ∑ i : Fin m, dualCertWeights p.1 S p.2 u₀ i * rankOneLift (p.1 i) j k := by
    ext p; rw [dualCertMatrix_def, measureAdjoint_def, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.smul_apply, smul_eq_mul]
  let term (i : Fin m) (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
    dualCertWeights p.1 S p.2 u₀ i * rankOneLift (p.1 i) j k
  obtain ⟨hclean_int, hclean_mean⟩ := clean_weight_entry_expectation hu₀ j k
  have hterm : ∀ i : Fin m, Integrable (term i) μ ∧
      ∫ p, term i p ∂μ =
        if i ∈ S then 0
        else (1 / (m : ℝ)) * ((beta0 - alpha0) * (1 - rankOneLift u₀) j k) := fun i ↦ by
    have hmp := map_rowPair_phaseLiftJointMeasure m n i
    have hrow_meas : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    by_cases hi : i ∈ S
    · let gS : (Fin n → ℝ) × ℝ → ℝ := fun q ↦ (rankOneLift q.1 j k) * (-((9 - beta0) / m) * q.2)
      have hterm_eq : term i = gS ∘ (fun p ↦ (p.1 i, p.2 i)) := by
        ext p; simp only [term, Function.comp_apply, dualCertWeights_apply, hi, ↓reduceIte, gS]
        ring
      have hjk_int : Integrable (fun v : Fin n → ℝ ↦ rankOneLift v j k)
          (stdGaussianVecMeasure n) := by
        have hpol : (fun v : Fin n → ℝ ↦ rankOneLift v j k) = fun v ↦ (1 / 4 : ℝ) *
            ((dotProduct v (Pi.single j 1 + Pi.single k 1)) ^ 2 -
              (dotProduct v (Pi.single j 1 - Pi.single k 1)) ^ 2) := by
          ext v; simp only [rankOneLift_apply, dotProduct, Pi.add_apply, Pi.sub_apply, mul_add,
            mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [hpol]
        exact ((integrable_dotProduct_sq_stdGaussianVecMeasure _).sub
          (integrable_dotProduct_sq_stdGaussianVecMeasure _)).const_mul (1 / 4)
      have hgS_mean : ∫ q, gS q ∂((stdGaussianVecMeasure n).prod rademacherMeasure) = 0 := by
        dsimp [gS]; rw [integral_prod_mul (f := fun v : Fin n → ℝ ↦ rankOneLift v j k)
          (g := fun ε : ℝ ↦ -((9 - beta0) / m) * ε), integral_const_mul,
          TauCeti.Probability.integral_id_rademacherMeasure, mul_zero, mul_zero]
      rw [hterm_eq]; simp only [hi, ↓reduceIte]
      have hgS_map : Integrable gS (μ.map (fun p ↦ (p.1 i, p.2 i))) := by
        rw [hmp]; exact Integrable.mul_prod hjk_int
          ((TauCeti.Probability.integrable_rademacherMeasure id).const_mul _)
      refine ⟨(integrable_map_measure hgS_map.aestronglyMeasurable hrow_meas.aemeasurable).mp
        hgS_map, ?_⟩
      have hint_eq := integral_map (μ := μ) hrow_meas.aemeasurable hgS_map.aestronglyMeasurable
        (f := gS)
      change ∫ p, gS (p.1 i, p.2 i) ∂μ = 0
      rw [← hint_eq, hmp, hgS_mean]
    · let gSc : (Fin n → ℝ) → ℝ := fun v ↦ (1 / (m : ℝ)) *
        ((beta0 - (dotProduct v u₀) ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct v u₀)) *
          rankOneLift v j k)
      have hrow1_meas : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      have hmap1 : μ.map (fun p ↦ p.1 i) = stdGaussianVecMeasure n := by
        change (μ.map (Prod.fst ∘ fun p ↦ (p.1 i, p.2 i))) = _
        rw [← Measure.map_map measurable_fst hrow_meas, hmp, Measure.map_fst_prod, measure_univ,
          one_smul]
      have hterm_eq : term i = gSc ∘ (fun p ↦ p.1 i) := by
        ext p; simp only [term, Function.comp_apply, dualCertWeights_apply, hi, ↓reduceIte, gSc]
        ring
      have hgSc_map : Integrable gSc (μ.map (fun p ↦ p.1 i)) := by
        rw [hmap1]; exact hclean_int.const_mul (1 / (m : ℝ))
      rw [hterm_eq]; simp only [hi, ↓reduceIte]
      refine ⟨(integrable_map_measure hgSc_map.aestronglyMeasurable hrow1_meas.aemeasurable).mp
        hgSc_map, ?_⟩
      have hint_eq := integral_map (μ := μ) hrow1_meas.aemeasurable hgSc_map.aestronglyMeasurable
        (f := gSc)
      change ∫ p, gSc (p.1 i) ∂μ = _
      rw [← hint_eq, hmap1]
      dsimp [gSc]; rw [integral_const_mul, hclean_mean]; simp [Matrix.sub_apply]
  rw [hexp_entry]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hterm i).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1]
  have hsum : (∑ i : Fin m, ∫ p, term i p ∂μ) =
      ∑ _ ∈ Sᶜ, (1 / (m : ℝ)) * ((beta0 - alpha0) * (1 - rankOneLift u₀) j k) := by
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ i ∈ S, ∫ p, term i p ∂μ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(hterm i).2, hi]
    have h2 : ∑ i ∈ Sᶜ, ∫ p, term i p ∂μ =
        ∑ _ ∈ Sᶜ, (1 / (m : ℝ)) * ((beta0 - alpha0) * (1 - rankOneLift u₀) j k) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(hterm i).2, Finset.mem_compl.mp hi]
    rw [h1, zero_add, h2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]; ring

/-- Entrywise expectation of `dualCertMatrix` under `phaseLiftJointMeasure m n`: for any outlier
support `S : Finset (Fin m)` and unit vector `u₀ : Fin n → ℝ`,
`∫ p, dualCertMatrix p.1 S p.2 u₀ j k = ((|Sᶜ| / m) * (beta0 - alpha0)) * (1 - u₀ u₀ᵀ) j k`. -/
theorem integral_dualCertMatrix_apply {m n : ℕ} (S : Finset (Fin m)) {u₀ : Fin n → ℝ}
    (hu₀ : dotProduct u₀ u₀ = 1) (j k : Fin n) :
    ∫ p, dualCertMatrix p.1 S p.2 u₀ j k ∂(phaseLiftJointMeasure m n) =
      (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) * (1 - rankOneLift u₀) j k :=
  (integrable_and_integral_dualCertMatrix_apply S hu₀ j k).2

section
open scoped Matrix.Norms.Frobenius

/-- Matrix-valued expectation identity for `dualCertMatrix`: for any `S : Finset (Fin m)` and unit
vector `u₀ : Fin n → ℝ`,
`∫ p, dualCertMatrix p.1 S p.2 u₀ = (((Sᶜ.card : ℝ) / m) * (beta0 - alpha0)) • (1 - u₀ u₀ᵀ)`. -/
theorem integral_dualCertMatrix {m n : ℕ} (S : Finset (Fin m)) {u₀ : Fin n → ℝ}
    (hu₀ : dotProduct u₀ u₀ = 1) :
    ∫ p, dualCertMatrix p.1 S p.2 u₀ ∂(phaseLiftJointMeasure m n) =
      (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) • (1 - rankOneLift u₀) := by
  have hdecomp : (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dualCertMatrix p.1 S p.2 u₀) =
      fun p ↦ ∑ j : Fin n, ∑ k : Fin n,
        (dualCertMatrix p.1 S p.2 u₀ j k) • Matrix.single j k (1 : ℝ) := by
    ext p r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single r (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
      (by simp), Finset.sum_eq_single c (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  ext j k
  let evalCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M j k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcomm := evalCLM.integral_comp_comm
      (φ := fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dualCertMatrix p.1 S p.2 u₀) <| by
    rw [hdecomp]
    exact integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦
        (integrable_and_integral_dualCertMatrix_apply S hu₀ r c).1.smul_const _
  have lhs_eq : (∫ p, dualCertMatrix p.1 S p.2 u₀ ∂(phaseLiftJointMeasure m n)) j k =
      ∫ p, dualCertMatrix p.1 S p.2 u₀ j k ∂(phaseLiftJointMeasure m n) :=
    hcomm.symm
  rw [Matrix.smul_apply, smul_eq_mul, lhs_eq, integral_dualCertMatrix_apply S hu₀ j k]

end

/-- Expected positive definiteness of `dualCertMatrix` on `u₀^\perp`: when `1 ≤ m`,
`s < criticalOutlierRatio`, and `|S| ≤ s m`, every `w` orthogonal to `u₀` satisfies
`(1 - criticalOutlierRatio) (beta0 - alpha0) ‖w‖₂² ≤ ∫ p, wᵀ (dualCertMatrix p.1 S p.2 u₀) w`. -/
theorem integral_quadForm_dualCertMatrix_ge_on_perp {m n : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)}
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1)
    {w : Fin n → ℝ} (hw : dotProduct w u₀ = 0) :
    (1 - criticalOutlierRatio) * (beta0 - alpha0) * dotProduct w w ≤
      ∫ p, dotProduct w ((dualCertMatrix p.1 S p.2 u₀).mulVec w)
        ∂(phaseLiftJointMeasure m n) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_quad : (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
      dotProduct w ((dualCertMatrix p.1 S p.2 u₀).mulVec w)) =
      fun p ↦ ∑ j : Fin n, ∑ k : Fin n, (w j * w k) * dualCertMatrix p.1 S p.2 u₀ j k := by
    ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp_quad, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_and_integral_dualCertMatrix_apply S hu₀ j k).1.const_mul _]
  have hsum : (∑ j : Fin n, ∫ p, ∑ k : Fin n, (w j * w k) * dualCertMatrix p.1 S p.2 u₀ j k
      ∂(phaseLiftJointMeasure m n)) =
      (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) *
        dotProduct w ((1 - rankOneLift u₀).mulVec w) := by
    have h1 : ∀ j : Fin n, (∫ p, ∑ k : Fin n, (w j * w k) * dualCertMatrix p.1 S p.2 u₀ j k
        ∂(phaseLiftJointMeasure m n)) =
        ∑ k : Fin n, (w j * w k) *
          ((((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) * (1 - rankOneLift u₀) j k) := fun j ↦ by
      rw [integral_finsetSum Finset.univ fun k _ ↦
        (integrable_and_integral_dualCertMatrix_apply S hu₀ j k).1.const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, integral_dualCertMatrix_apply S hu₀ j k]
    simp_rw [h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hPw : (1 - rankOneLift u₀).mulVec w = w := by
    rw [sub_mulVec, one_mulVec, rankOneLift_def, vecOuter_mulVec, dotProduct_comm u₀ w, hw,
      zero_smul, sub_zero]
  rw [hsum, hPw]
  have hcard_add : (S.card : ℝ) + (Sᶜ.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin m)
  have hSc_ratio : 1 - criticalOutlierRatio ≤ (Sᶜ.card : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; nlinarith [hs_lt, hm_pos]
  obtain ⟨_, hα_hi⟩ := alpha0_bounds
  obtain ⟨hβ_lo, _⟩ := beta0_bounds
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hSc_ratio (by linarith)) (dotProduct_self_nonneg w)

/-! ### 2. Rademacher-Gaussian Wishart Spectral Norm Bound -/

/-- Sample-complexity constant `384` for the Rademacher-Gaussian Wishart spectral norm bound. -/
def lemma5SampleConst : ℝ := 384

theorem lemma5SampleConst_def : lemma5SampleConst = 384 := by rfl

@[simp] theorem lemma5SampleConst_pos : 0 < lemma5SampleConst := by
  rw [lemma5SampleConst_def]; norm_num

/-- Exponential tail-rate constant `1 / 96` for the Rademacher-Gaussian Wishart bound. -/
def lemma5RateConst : ℝ := 1 / 96

theorem lemma5RateConst_def : lemma5RateConst = 1 / 96 := by rfl

@[simp] theorem lemma5RateConst_pos : 0 < lemma5RateConst := by
  rw [lemma5RateConst_def]; norm_num

private lemma dotProduct_eigenvectorBasis_unit {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (k : Fin n) :
    dotProduct (⇑(hX.eigenvectorBasis k)) (⇑(hX.eigenvectorBasis k)) = 1 := by
  have h1 : ⟪hX.eigenvectorBasis k, hX.eigenvectorBasis k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hX.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [PiLp.inner_apply] at h1
  simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h1

/-- Unit-norm identity `dotProduct u.ofLp u.ofLp = 1` for `u : EuclideanSpace ℝ (Fin n)` with
`‖u‖ = 1`. -/
theorem dotProduct_ofLp_unit {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    dotProduct u.ofLp u.ofLp = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at hsq
  rw [dotProduct_self_eq_sum_sq]; simpa [Real.norm_eq_abs, sq_abs] using hsq.symm

/-- Tail-probability conversion from a measurable high-probability event `G` to `B ⊆ Gᶜ`. -/
theorem perp_bad_of_good_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B G : Set Ω} (hGm : MeasurableSet G) {p : ℝ}
    (hG : 1 - p ≤ μ.real G) (hsub : B ⊆ Gᶜ) : μ.real B ≤ p := by
  have h1 : μ.real Gᶜ ≤ p := by rw [measureReal_compl hGm, probReal_univ]; linarith
  exact (measureReal_mono hsub).trans h1

private lemma spectralNorm_isSymm_le_two_mul_of_sphere_cover {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) {N_cov : Finset (EuclideanSpace ℝ (Fin n))}
    (hN_sub : (N_cov : Set (EuclideanSpace ℝ (Fin n))) ⊆ sphere 0 1)
    (hcover : IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) N_cov)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ N_cov, |dotProduct u.ofLp (B *ᵥ u.ofLp)| ≤ M) :
    spectralNorm B ≤ 2 * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(Subsingleton.elim B 0 : B = 0), show spectralNorm (0 : Matrix (Fin 0) (Fin 0) ℝ) = 0 by
      simpa using spectralNorm_smul 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)]; positivity
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hHerm : B.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hB
    obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin n ↦ |hHerm.eigenvalues k|) Finset.univ_nonempty
    let b := hHerm.eigenvectorBasis
    have hinner_eq : ∀ p q : EuclideanSpace ℝ (Fin n),
        ⟪p, B.toEuclideanLin q⟫_ℝ = dotProduct p.ofLp (B *ᵥ q.ofLp) := fun p q ↦ by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    have hrepr_B : ∀ (w : EuclideanSpace ℝ (Fin n)) (k : Fin n),
        b.repr (B.toEuclideanLin w) k = hHerm.eigenvalues k * b.repr w k := fun w k ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply, hinner_eq]
      have hsym : dotProduct (b k).ofLp (B *ᵥ w.ofLp) = dotProduct (B *ᵥ (b k).ofLp) w.ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]
      have h2 : ⟪b k, w⟫_ℝ = dotProduct (b k).ofLp w.ofLp := by
        rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
      rw [h2, hsym, hHerm.mulVec_eigenvectorBasis k, smul_dotProduct, smul_eq_mul]
    have hspec_le : spectralNorm B ≤ |hHerm.eigenvalues k₀| := by
      rw [spectralNorm_eq_matrix_spectralNorm, Matrix.spectralNorm_le_iff (abs_nonneg _)]; intro w
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp ?_
      rw [← b.repr.norm_map (B.toEuclideanLin w), ← b.repr.norm_map w, mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hrepr_B w k, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs, sq_abs (b.repr w k)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hk₀_max k (Finset.mem_univ k)) 2) (sq_nonneg _)
    let u : EuclideanSpace ℝ (Fin n) := b k₀; have hu_norm : ‖u‖ = 1 := b.orthonormal.1 k₀
    obtain ⟨v, hvN, huv⟩ := hcover.exists_norm_sub_le (by simp [hu_norm] : u ∈ sphere 0 1)
    have hv_norm : ‖v‖ = 1 := by simpa using hN_sub hvN
    have huBu : |dotProduct u.ofLp (B *ᵥ u.ofLp)| = |hHerm.eigenvalues k₀| := by
      rw [show B *ᵥ u.ofLp = hHerm.eigenvalues k₀ • u.ofLp from hHerm.mulVec_eigenvectorBasis k₀,
        dotProduct_smul, smul_eq_mul, dotProduct_eigenvectorBasis_unit hHerm k₀, mul_one]
    let T := LinearMap.toContinuousLinearMap B.toEuclideanLin
    have hpert := T.abs_real_inner_sub_le hu_norm.le hv_norm.le
      (by simpa using huv : ‖u - v‖ ≤ 1 / 4) (by simpa using huv : ‖u - v‖ ≤ 1 / 4)
    change |⟪u, B.toEuclideanLin u⟫_ℝ - ⟪v, B.toEuclideanLin v⟫_ℝ| ≤ 2 * (1 / 4) * ‖T‖ at hpert
    rw [hinner_eq u u, hinner_eq v v, show ‖T‖ = spectralNorm B by
      rw [spectralNorm_eq_matrix_spectralNorm, Matrix.spectralNorm_def]] at hpert
    have htri := (abs_sub_abs_le_abs_sub _ _).trans hpert; rw [huBu] at htri; linarith [hM v hvN]

private lemma rademacher_sq_proj_centered_orlicz {N n : ℕ} {u : Fin n → ℝ}
    (hu : dotProduct u u = 1) (i : Fin N) :
    let Z : (Fin N → Fin n → ℝ) × (Fin N → ℝ) → ℝ := fun p ↦ p.2 i * (dotProduct (p.1 i) u) ^ 2
    ∫ p, Z p ∂(phaseLiftJointMeasure N n) = 0 ∧
      MemOrliczPsi 1 Z (phaseLiftJointMeasure N n) ∧
      psiOrliczNorm 1 Z (phaseLiftJointMeasure N n) ≤ 8 / 3 := by
  intro Z
  let μ := phaseLiftJointMeasure N n
  let ν := (gaussianReal 0 1).prod rademacherMeasure
  let projPair : (Fin N → Fin n → ℝ) × (Fin N → ℝ) → ℝ × ℝ :=
    fun p ↦ (dotProduct (p.1 i) u, p.2 i)
  have hproj_meas : Measurable projPair :=
    ((measurable_dotProduct_const u).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hmp_proj : MeasurePreserving projPair μ ν := by
    have hrow : MeasurePreserving (fun p : (Fin N → Fin n → ℝ) × (Fin N → ℝ) ↦ (p.1 i, p.2 i))
        μ ((stdGaussianVecMeasure n).prod rademacherMeasure) :=
      ⟨((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd), map_rowPair_phaseLiftJointMeasure N n i⟩
    have hdot : MeasurePreserving (Prod.map (fun v : Fin n → ℝ ↦ dotProduct v u) (id : ℝ → ℝ))
        ((stdGaussianVecMeasure n).prod rademacherMeasure) ν :=
      MeasurePreserving.prod ⟨measurable_dotProduct_const u,
        map_dotProduct_stdGaussianVecMeasure_of_unit hu⟩ (MeasurePreserving.id rademacherMeasure)
    exact hdot.comp hrow
  let g : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 * q.2
  have hZ_eq : Z = g ∘ projPair := by ext p; dsimp [Z, g, projPair]; ring
  have hg_mean : ∫ q, g q ∂ν = 0 := by
    dsimp [g, ν]
    change ∫ q : ℝ × ℝ, (fun x : ℝ ↦ x ^ 2) q.1 * (fun y : ℝ ↦ y) q.2 ∂ν = 0
    rw [integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun y : ℝ ↦ y),
      TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
  have hae_rad : ∀ᵐ ε ∂rademacherMeasure, |ε| = 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := rademacherMeasure) (ε := id) Measure.map_id] with ε hε
    rcases hε with h1 | h1 <;> rw [id_eq] at h1 <;> rw [h1] <;> norm_num
  have hg_dom : ∀ᵐ q ∂ν, |g q| ≤ |q.1 ^ 2| := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_rad] with q hq
    dsimp [g]; rw [abs_mul, hq, mul_one]
  have he_fst : eOrliczPsiNorm 1 (fun q : ℝ × ℝ ↦ q.1 ^ 2) ν =
      eOrliczPsiNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    have hmp1 : MeasurePreserving Prod.fst ν (gaussianReal 0 1) := measurePreserving_fst
    simp only [eOrliczPsiNorm_def]; congr 1; ext c; congr 1; ext _
    conv_rhs => rw [← hmp1.map_eq]
    rw [lintegral_map _ hmp1.measurable]; simp only [psiOrlicz_def]; fun_prop
  have he_g : eOrliczPsiNorm 1 g ν ≤ ENNReal.ofReal (8 / 3) :=
    (eOrliczPsiNorm_mono_ae zero_lt_one hg_dom).trans
      (by rw [he_fst]; exact eOrliczPsiNorm_one_sq_gaussianReal_le)
  have he_Z : eOrliczPsiNorm 1 Z μ = eOrliczPsiNorm 1 g ν := by
    rw [hZ_eq]; simp only [eOrliczPsiNorm_def]; congr 1; ext c; congr 1; ext _
    conv_rhs => rw [← hmp_proj.map_eq]
    have hm_int : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|g q| / (c : ℝ))) := by
      simp only [psiOrlicz_def, g]; fun_prop
    rw [lintegral_map hm_int hproj_meas]; rfl
  have hZ_le : eOrliczPsiNorm 1 Z μ ≤ ENNReal.ofReal (8 / 3) := he_Z.trans_le he_g
  have hmean_Z : ∫ p, Z p ∂μ = 0 := by
    have hg_cont : Continuous g := (continuous_fst.pow 2).mul continuous_snd
    have him := integral_map (μ := μ) hproj_meas.aemeasurable hg_cont.aestronglyMeasurable (f := g)
    rw [hmp_proj.map_eq, hg_mean] at him
    simpa [hZ_eq] using him.symm
  exact ⟨hmean_Z, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ_le,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hZ_le⟩

private lemma log_nine_le_four : Real.log 9 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  calc (9 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
    _ ≤ (rexp 1) ^ 4 :=
        pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
    _ = rexp 4 := by rw [← Real.exp_nat_mul]; norm_num

/-- **Rademacher-Gaussian Wishart spectral norm concentration**: for `N ≥ 1`, `n : ℕ`,
`K₀ = 8 / 3`, and any `t ≥ 0`, if
`lemma5SampleConst * (min (t² / (4 K₀²)) (t / (2 K₀)))⁻¹ * n ≤ N`, then under
`phaseLiftJointMeasure N n` the signed Wishart average
`Φ(p) = (1 / N) • ∑ᵢ p.2ᵢ • rankOneLift (p.1ᵢ)` satisfies
`ℙ(t ≤ spectralNorm Φ) ≤ 2 * exp (-lemma5RateConst * N * min (t² / (4 K₀²)) (t / (2 K₀)))`. -/
theorem lemma5_rademacher_wishart_spectralNorm {N n : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t)
    (hN_ge :
      lemma5SampleConst * (min (t ^ 2 / (4 * (8 / 3 : ℝ) ^ 2)) (t / (2 * (8 / 3 : ℝ))))⁻¹ *
        (n : ℝ) ≤ (N : ℝ)) :
    (phaseLiftJointMeasure N n).real
      {p | t ≤ spectralNorm ((1 / (N : ℝ)) • ∑ i : Fin N, (p.2 i) • rankOneLift (p.1 i))} ≤
      2 * rexp (-lemma5RateConst * (N : ℝ) *
        min (t ^ 2 / (4 * (8 / 3 : ℝ) ^ 2)) (t / (2 * (8 / 3 : ℝ)))) := by
  let μ := phaseLiftJointMeasure N n
  let r : ℝ := min (t ^ 2 / (4 * (8 / 3 : ℝ) ^ 2)) (t / (2 * (8 / 3 : ℝ)))
  let Φ (p : (Fin N → Fin n → ℝ) × (Fin N → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
    (1 / (N : ℝ)) • ∑ i : Fin N, (p.2 i) • rankOneLift (p.1 i)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, min_self,
      mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show {p : (Fin N → Fin 0 → ℝ) × (Fin N → ℝ) | t ≤ spectralNorm (Φ p)} = ∅ by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        rw [(Subsingleton.elim (Φ p) 0 : Φ p = 0),
          show spectralNorm (0 : Matrix (Fin 0) (Fin 0) ℝ) = 0 by
            simpa using spectralNorm_smul 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)]
        exact ht_pos, measureReal_empty]
      positivity
    · obtain ⟨N_cov, hN_sub, hcover, hcard⟩ :=
        exists_finset_isCover_sphere_euclideanSpace n (η := (1 / 4 : ℝ≥0)) (by norm_num)
      have hcard9 : (N_cov.card : ℝ) ≤ (9 : ℝ) ^ n := hcard.trans_eq (by norm_num)
      have hN_nonempty : N_cov.Nonempty := by
        let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
        obtain ⟨v, hvN, _⟩ := hcover.exists_norm_sub_le (by simp [e₀] : e₀ ∈ sphere 0 1)
        exact ⟨v, hvN⟩
      let Z (u : Fin n → ℝ) (i : Fin N) (p : (Fin N → Fin n → ℝ) × (Fin N → ℝ)) : ℝ :=
        p.2 i * (dotProduct (p.1 i) u) ^ 2
      have hΦ_quad : ∀ (u : Fin n → ℝ) (p : (Fin N → Fin n → ℝ) × (Fin N → ℝ)),
          dotProduct u ((Φ p) *ᵥ u) = (1 / (N : ℝ)) * ∑ i : Fin N, Z u i p := fun u p ↦ by
        dsimp [Φ, Z]; rw [smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, rankOneLift_def, vecOuter_mulVec,
          dotProduct_smul, smul_eq_mul, dotProduct_comm (p.1 i) u, sq]
      let E (u : EuclideanSpace ℝ (Fin n)) : Set ((Fin N → Fin n → ℝ) × (Fin N → ℝ)) :=
        {p | t / 2 ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Z u.ofLp i p|}
      have hsub : {p | t ≤ spectralNorm (Φ p)} ⊆ ⋃ u ∈ N_cov, E u := fun p hp ↦ by
        by_contra hnot
        rw [mem_iUnion₂] at hnot; push Not at hnot
        let M : ℝ := N_cov.sup' hN_nonempty (fun u ↦ |dotProduct u.ofLp ((Φ p) *ᵥ u.ofLp)|)
        have hM_nn : 0 ≤ M := (abs_nonneg _).trans
          (Finset.le_sup' (fun u : EuclideanSpace ℝ (Fin n) ↦
            |dotProduct u.ofLp ((Φ p) *ᵥ u.ofLp)|) hN_nonempty.choose_spec)
        have hM_lt : M < t / 2 := (Finset.sup'_lt_iff hN_nonempty).mpr fun u hu ↦ by
          have hu_lt : |(1 / (N : ℝ)) * ∑ i : Fin N, Z u.ofLp i p| < t / 2 :=
            lt_of_not_ge (hnot u hu)
          rwa [← hΦ_quad u.ofLp p] at hu_lt
        have hΦ_symm : (Φ p).IsSymm := by
          dsimp [Φ]; rw [Matrix.IsSymm, transpose_smul, transpose_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [transpose_smul, (isSymm_rankOneLift (p.1 i)).eq]
        have hle2M := spectralNorm_isSymm_le_two_mul_of_sphere_cover hΦ_symm hN_sub hcover hM_nn
          fun u hu ↦ Finset.le_sup'
            (fun v : EuclideanSpace ℝ (Fin n) ↦ |dotProduct v.ofLp ((Φ p) *ᵥ v.ofLp)|) hu
        linarith [mem_ofPred_eq.mp hp]
      have hE_tail : ∀ u ∈ N_cov, μ.real (E u) ≤ 2 * rexp (-bernsteinSubexpConst * (N : ℝ) * r) :=
        fun u hu ↦ by
          have hu_unit := dotProduct_ofLp_unit (by simpa using hN_sub hu)
          have hZ_meas : ∀ i : Fin N, AEStronglyMeasurable (Z u.ofLp i) μ := fun i ↦
            (((measurable_pi_apply i).comp measurable_snd).mul
              (((measurable_dotProduct_const u.ofLp).comp
                ((measurable_pi_apply i).comp measurable_fst)).pow_const 2)).aestronglyMeasurable
          have hZ_indep : iIndepFun (Z u.ofLp) μ :=
            (iIndepFun_rowPair_phaseLiftJointMeasure N n).comp
              (fun _ q ↦ q.2 * (dotProduct q.1 u.ofLp) ^ 2)
              (fun _ ↦ measurable_snd.mul ((measurable_dotProduct_const u.ofLp).comp
                measurable_fst |>.pow_const 2))
          have hprops := fun i : Fin N ↦ rademacher_sq_proj_centered_orlicz hu_unit i
          have hbern := lemma9_bernstein_subexponential_centered hN hZ_meas hZ_indep
            (fun i ↦ (hprops i).1) (by norm_num : (0 : ℝ) < 8 / 3)
            (fun i ↦ (hprops i).2.1) (fun i ↦ (hprops i).2.2) (half_pos ht_pos).le
          have hr_eq : min ((t / 2) ^ 2 / (8 / 3 : ℝ) ^ 2) ((t / 2) / (8 / 3 : ℝ)) = r := by
            dsimp [r]; congr 1 <;> ring
          rwa [hr_eq] at hbern
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hNr_ge : lemma5SampleConst * (n : ℝ) ≤ (N : ℝ) * r := by
        have hmul := mul_le_mul_of_nonneg_right hN_ge hr_pos.le
        rwa [show lemma5SampleConst * r⁻¹ * (n : ℝ) * r =
          lemma5SampleConst * (n : ℝ) * (r⁻¹ * r) by ring,
          inv_mul_cancel₀ hr_pos.ne', mul_one] at hmul
      have hexp_bound : (9 : ℝ) ^ n * rexp (-bernsteinSubexpConst * (N : ℝ) * r) ≤
          rexp (-lemma5RateConst * (N : ℝ) * r) := by
        rw [show (9 : ℝ) ^ n = rexp ((n : ℝ) * Real.log 9) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (n : ℝ) * Real.log 9 ≤ 4 * (n : ℝ) :=
          (mul_le_mul_of_nonneg_left log_nine_le_four (Nat.cast_nonneg n)).trans_eq (mul_comm _ _)
        rw [bernsteinSubexpConst_def, lemma5RateConst_def]
        rw [lemma5SampleConst_def] at hNr_ge
        linarith
      calc μ.real {p | t ≤ spectralNorm (Φ p)}
          ≤ μ.real (⋃ u ∈ N_cov, E u) := measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ (N_cov.card : ℝ) * (2 * rexp (-bernsteinSubexpConst * (N : ℝ) * r)) :=
            (measureReal_biUnion_finset_le N_cov E).trans
              ((Finset.sum_le_sum fun u hu ↦ hE_tail u hu).trans_eq (by simp [nsmul_eq_mul]))
        _ ≤ (9 : ℝ) ^ n * (2 * rexp (-bernsteinSubexpConst * (N : ℝ) * r)) :=
            mul_le_mul_of_nonneg_right hcard9 (by positivity)
        _ = 2 * ((9 : ℝ) ^ n * rexp (-bernsteinSubexpConst * (N : ℝ) * r)) := by ring
        _ ≤ 2 * rexp (-lemma5RateConst * (N : ℝ) * r) :=
            mul_le_mul_of_nonneg_left hexp_bound zero_le_two

/-- Subset-sum specialization of `lemma5_rademacher_wishart_spectralNorm` to a nonempty subset
`S : Finset (Fin m)` under `phaseLiftJointMeasure m n`. -/
theorem lemma5_rademacher_wishart_finset {m n : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty)
    {t : ℝ} (ht : 0 ≤ t)
    (hS_ge :
      lemma5SampleConst * (min (t ^ 2 / (4 * (8 / 3 : ℝ) ^ 2)) (t / (2 * (8 / 3 : ℝ))))⁻¹ *
        (n : ℝ) ≤ (S.card : ℝ)) :
    (phaseLiftJointMeasure m n).real
      {p | t ≤ spectralNorm ((1 / (S.card : ℝ)) • ∑ i ∈ S, (p.2 i) • rankOneLift (p.1 i))} ≤
      2 * rexp (-lemma5RateConst * (S.card : ℝ) *
        min (t ^ 2 / (4 * (8 / 3 : ℝ) ^ 2)) (t / (2 * (8 / 3 : ℝ)))) := by
  have hmp := measurePreserving_restrictJointToFinset (n := n) S
  let B_sub : Set ((Fin S.card → Fin n → ℝ) × (Fin S.card → ℝ)) :=
    {q | t ≤ spectralNorm ((1 / (S.card : ℝ)) • ∑ k : Fin S.card, (q.2 k) • rankOneLift (q.1 k))}
  have hBm : MeasurableSet B_sub := by
    let q1 : Fin S.card → Fin n → (Fin S.card → Fin n → ℝ) × (Fin S.card → ℝ) → ℝ :=
      fun k j q ↦ q.1 k j
    have hq1 : ∀ k j, Measurable (q1 k j) := fun k j ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_fst)
    have hm : Measurable (fun q : (Fin S.card → Fin n → ℝ) × (Fin S.card → ℝ) ↦
        (1 / (S.card : ℝ)) • ∑ k : Fin S.card, (q.2 k) • rankOneLift (q.1 k)) :=
      measurable_matrix_of _ fun j l ↦ by
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, rankOneLift_apply]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
          ((measurable_pi_apply k).comp measurable_snd).mul ((hq1 k j).mul (hq1 k l)))
    exact measurableSet_le measurable_const (continuous_spectralNorm_matrix.measurable.comp hm)
  have hpre : {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
      t ≤ spectralNorm ((1 / (S.card : ℝ)) • ∑ i ∈ S, (p.2 i) • rankOneLift (p.1 i))} =
      restrictJointToFinset S ⁻¹' B_sub := by
    ext p; simp only [B_sub, Set.mem_preimage, mem_ofPred_eq]
    change t ≤ spectralNorm ((1 / (S.card : ℝ)) • ∑ i ∈ S, (p.2 i) • rankOneLift (p.1 i)) ↔
      t ≤ spectralNorm ((1 / (S.card : ℝ)) • ∑ k : Fin S.card,
        (p.2 (S.equivFin.symm k : Fin m)) • rankOneLift (p.1 (S.equivFin.symm k : Fin m)))
    rw [sum_fin_card_eq_sum_finset S (fun i ↦ (p.2 i) • rankOneLift (p.1 i))]
  rw [hpre, Measure.real, hmp.measure_preimage hBm.nullMeasurableSet, ← Measure.real]
  exact lemma5_rademacher_wishart_spectralNorm (Finset.one_le_card.mpr hS) ht hS_ge

end Papers.arxiv_2311_13219
end
