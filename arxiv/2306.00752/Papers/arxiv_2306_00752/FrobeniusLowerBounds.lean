module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v1), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_00752.MissingValuesLowerBound

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Pi

/-!
# Grassmannian Frobenius Minimax Lower Bound and Sharpness Counterexamples

Formalizes the Grassmannian spiked-covariance Frobenius minimax lower bound of Appendix G.2
(`main.tex:1187-1247`) of Lounici and Pacreau (`arXiv:2306.00752v1`) together with two formal
sharpness counterexamples establishing the necessity of the sample-size cap and of `2 ≤ rBar` in
Theorems 1 and 2(ii) under standard Lean axioms:

1. **Appendix G.2 (`main.tex:1187-1247`)**: `grassmannian_mcar_frobenius_minimax_lower_bound`.
2. **Small-`δ` counterexample**: `not_mcar_lower_bound_without_sample_cap`, proving that without
   capping the rate at `1` (or requiring `rBar ≤ δ ^ 2 * n`), the zero estimator refutes the
   uncapped `1 / (δ * √n)` lower bound.
3. **Rank-1 (`rBar = 1`) counterexample**: `not_mcar_lower_bound_rank_one`, constructing a
   measurable pivot-coordinate estimator under Gaussian MCAR observations that achieves error
   `O_P(‖S‖ / √(δ * n)) ≪ ‖S‖ / (δ * √n)` uniformly over all rank-1 matrices `S = u uᵀ`, proving
   that `2 ≤ rBar` is strictly necessary for the `1 / (δ * √n)` dependence in Theorems 1 and 2(ii).
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace unitInterval

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Mask-law, measurability, and Fano utilities -/

section SharedUtilities

private lemma norm_sub_le_add_sub {E : Type*} [SeminormedAddCommGroup E] (x a b : E) :
    ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
  rw [show a - b = -(x - a) + (x - b) by abel]; exact (norm_add_le _ _).trans (by rw [norm_neg])

private lemma sum_maskWeight_prod {p : ℕ} (δ : Fin p → ℝ) (S : Finset (Fin p)) :
    ∑ b : Fin p → Bool, maskWeight δ b * (∏ j ∈ S, if b j then (1 : ℝ) else 0) = ∏ j ∈ S, δ j := by
  have hterm (b : Fin p → Bool) :
      maskWeight δ b * (∏ j ∈ S, if b j then (1 : ℝ) else 0) =
        ∏ j : Fin p, if j ∈ S then (if b j then δ j else 0)
          else (if b j then δ j else 1 - δ j) := by
    rw [maskWeight_def, ← Finset.prod_mul_prod_compl S (fun j ↦ if b j then δ j else 1 - δ j),
      mul_right_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl S
        (fun j ↦ if j ∈ S then (if b j then δ j else 0) else (if b j then δ j else 1 - δ j))]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ by cases b j <;> simp [hj])
      (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj])
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun j : Fin p ↦ fun t : Bool ↦
      if j ∈ S then (if t then δ j else 0) else (if t then δ j else 1 - δ j)]
  simp_rw [show ∀ j : Fin p,
      ∑ t : Bool, (if j ∈ S then (if t then δ j else 0) else (if t then δ j else 1 - δ j)) =
        if j ∈ S then δ j else 1 from fun j ↦ by by_cases hj : j ∈ S <;> simp [hj],
    Finset.prod_ite_mem, Finset.univ_inter]

private lemma sum_maskWeight_indicator {p : ℕ} (δ : Fin p → ℝ) (j : Fin p) :
    ∑ b : Fin p → Bool, maskWeight δ b * (if b j then (1 : ℝ) else 0) = δ j := by
  simpa using sum_maskWeight_prod δ {j}

private lemma measurable_frobenius_norm_sub {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Measurable fun M : Matrix (Fin p) (Fin p) ℝ ↦
      (open scoped Matrix.Norms.Frobenius in ‖M - S‖) := by
  rw [show (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (open scoped Matrix.Norms.Frobenius in ‖M - S‖)) =
      fun M ↦ (∑ i : Fin p, ∑ j : Fin p, ‖M i j - S i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) by
    ext M; open scoped Matrix.Norms.Frobenius in rw [Matrix.frobenius_norm_def]; rfl]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ?_).pow_const _
  have hij : Measurable fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact ((hij.sub measurable_const).norm).pow_const _

private lemma measurable_l2_opNorm_sub {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Measurable fun M : Matrix (Fin p) (Fin p) ℝ ↦ ‖M - S‖ := by
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap).toLinearMap
  rw [show (fun M : Matrix (Fin p) (Fin p) ℝ ↦ ‖M - S‖) = fun M ↦ ‖L (M - S)‖ by
    ext M; rw [Matrix.l2_opNorm_def]; rfl]
  exact ((LinearMap.continuous_of_finiteDimensional L).comp
    (continuous_id.sub continuous_const)).norm.measurable

private lemma fano_half_of_half_sixteen_pow {d M : ℕ} (hd : 1 ≤ d)
    (hcard : (1 / 2 : ℝ) * (16 : ℝ) ^ d ≤ (M : ℝ)) :
    2 ≤ M ∧ (1 / 2 : ℝ) ≤ 1 - ((1 / 2 : ℝ) * (d : ℝ) * Real.log 2 + Real.log 2) /
      Real.log (M : ℝ) := by
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ d :=
    (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)
  have h8 : (8 : ℝ) ^ d ≤ (M : ℝ) := by
    have h16 : (16 : ℝ) ^ d = (2 : ℝ) ^ d * (8 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) d, h16 ▸ hcard]
  have h8le : (8 : ℝ) ≤ (M : ℝ) :=
    ((pow_one (8 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hd)).trans h8
  have hlog : 3 * (d : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (8 : ℝ) ^ d) h8
    rw [Real.log_pow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogM : 0 < Real.log (M : ℝ) := by nlinarith
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ (M : ℝ)), ?_⟩
  rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num, sub_le_sub_iff_left, div_le_iff₀ hlogM]; nlinarith

private lemma measurable_maskVec_pair {p : ℕ} :
    Measurable (fun x : (Fin p → Bool) × EuclideanSpace ℝ (Fin p) ↦ maskVec x.1 x.2) := by
  rw [show (fun x : (Fin p → Bool) × EuclideanSpace ℝ (Fin p) ↦ maskVec x.1 x.2) =
      fun x ↦ WithLp.toLp 2 (fun j : Fin p ↦ if x.1 j then x.2 j else 0) by
    ext x j; simp [maskVec_apply]]
  exact (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp <| Measurable.of_eval fun j ↦
    Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
      measurable_const) ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_snd)
      measurable_const

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (A : Set α) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma finset_sum_measure_prod {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (f : ι → Measure α) (ν : Measure β) [SFinite ν] [∀ i, SFinite (f i)] :
    (∑ i ∈ s, f i).prod ν = ∑ i ∈ s, (f i).prod ν := by
  have hsf : ∀ u : Finset ι, SFinite (∑ i ∈ u, f i) := fun u ↦ by
    classical induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; infer_instance
    | insert b t hb ih' =>
        have : SFinite (∑ x ∈ t, f x) := ih'
        rw [Finset.sum_insert hb]; infer_instance
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have : SFinite (∑ i ∈ s, f i) := hsf s
      rw [Finset.sum_insert ha, Measure.add_prod, ih, Finset.sum_insert ha]

private lemma finset_sum_measure_map {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (f : ι → Measure α) {g : α → β} (hg : Measurable g) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.map_add _ _ hg, ih, Finset.sum_insert ha]

private def maskLaw {p : ℕ} (δ : Fin p → ℝ) : Measure (Fin p → Bool) :=
  ∑ b : Fin p → Bool, Real.toNNReal (maskWeight δ b) • Measure.dirac b

private lemma maskLaw_eq_pi {p : ℕ} {δ : Fin p → ℝ} (hδ : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) :
    maskLaw δ = Measure.pi fun j : Fin p ↦
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (δ j)) := by
  refine (Measure.pi_eq fun s _ ↦ ?_).symm; rw [maskLaw, finset_sum_measure_apply]
  have hber (j : Fin p) :
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (δ j)) (s j) =
        ∑ t : Bool, (Real.toNNReal (if t then δ j else 1 - δ j) : ℝ≥0∞) *
          Measure.dirac t (s j) := by
    have hδj : (Set.projIcc 0 1 zero_le_one (δ j) : ℝ) = δ j :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hδ j))
    have h1δj : (Set.projIcc 0 1 zero_le_one (1 - δ j) : ℝ) = 1 - δ j :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
        ⟨sub_nonneg.mpr (hδ j).2, by linarith [(hδ j).1]⟩)
    rw [bernoulliMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      Fintype.sum_bool]
    refine congrArg₂ (· + ·) ?_ ?_ <;> congr 1 <;> exact congrArg ENNReal.ofNNReal (Subtype.ext
      (by simp [hδj, h1δj, Real.coe_toNNReal _ (hδ j).1,
        Real.coe_toNNReal _ (sub_nonneg.mpr (hδ j).2)]))
  simp_rw [hber, Fintype.prod_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, maskWeight_def,
    Real.toNNReal_prod_of_nonneg fun j _ ↦ by
      cases b j <;> simp [(hδ j).1, sub_nonneg.mpr (hδ j).2],
    Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
  by_cases hb : ∀ j : Fin p, b j ∈ s j
  · rw [Set.indicator_of_mem (by simpa [Set.mem_pi] using hb)]
    exact (Finset.prod_eq_one fun j _ ↦ by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem (hb j)]; rfl).symm
  · rw [Set.indicator_of_notMem (by simpa [Set.mem_pi] using hb)]
    push Not at hb; obtain ⟨j₀, hj₀⟩ := hb
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hj₀])).symm

private lemma isProbabilityMeasure_maskLaw {p : ℕ} {δ : Fin p → ℝ}
    (hδ : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (maskLaw δ) := by
  rw [maskLaw_eq_pi hδ]; infer_instance

private lemma marGaussianLaw_eq_map_maskLaw {p : ℕ} (δ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    marGaussianLaw δ S =
      ((maskLaw δ).prod (multivariateGaussian 0 S)).map (fun x ↦ maskVec x.1 x.2) := by
  have : ∀ b : Fin p → Bool, SFinite (Real.toNNReal (maskWeight δ b) • Measure.dirac b) :=
    fun _ ↦ inferInstance
  rw [maskLaw, finset_sum_measure_prod, finset_sum_measure_map _ _ measurable_maskVec_pair,
    marGaussianLaw_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Measure.prod_smul_left, Measure.map_smul, Measure.dirac_prod,
    Measure.map_map measurable_maskVec_pair measurable_prodMk_left]
  · rfl
  · exact measurable_maskVec_pair.aemeasurable

end SharedUtilities

/-! ### Section 2: Appendix G.2 Grassmannian spiked-covariance Frobenius lower bound -/

section GrassmannianFrobeniusLowerBound

private lemma isRankROrthProj_diag_mem_Icc {p r : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : Matrix.IsRankROrthProj r P) (j : Fin p) : 0 ≤ P j j ∧ P j j ≤ 1 := by
  have hsq : P j j = ∑ k : Fin p, (P j k) ^ 2 := by
    rw [← congrFun (congrFun hP.2.1 j) j, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show P k j = P j k from congrFun (congrFun hP.1.eq j) k, sq]
  exact ⟨hsq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, by
    nlinarith [(Finset.single_le_sum (fun k _ ↦ sq_nonneg (P j k)) (Finset.mem_univ j)).trans_eq
      hsq.symm]⟩

private lemma posDef_one_add_smul_proj {p r : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : Matrix.IsRankROrthProj r P) {γ : ℝ} (hγ : 0 ≤ γ) : (1 + γ • P).PosDef := by
  have hP_psd : P.PosSemidef := by
    rw [← show Pᴴ * P = P by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1.eq, hP.2.1]]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  exact Matrix.PosDef.one.add_posSemidef (hP_psd.smul hγ)

private lemma expected_trace_term_spiked_le {p r : ℕ} (hrp : r ≤ p)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : Matrix.IsRankROrthProj r P) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    ∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
      ((((1 + γ • Matrix.graphProj hrp 0).submatrix (fun i : maskFinset b ↦ (i : Fin p))
          (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
        ((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
          (fun i : maskFinset b ↦ (i : Fin p)))).trace - ((maskFinset b).card : ℝ)) ≤
      (r : ℝ) * δ * γ := by
  have hinv (b : Fin p → Bool) :
      ((1 + γ • Matrix.graphProj hrp 0).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ =
      Matrix.diagonal fun i : maskFinset b ↦ if (i : Fin p).1 < r then (1 + γ)⁻¹ else 1 := by
    rw [show (1 + γ • Matrix.graphProj hrp 0).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p)) =
        Matrix.diagonal fun i : maskFinset b ↦ if (i : Fin p).1 < r then 1 + γ else 1 by
      ext i j; rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.graphProj_zero hrp]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]; split_ifs <;> ring
      · have hne : (i : Fin p) ≠ (j : Fin p) := fun h ↦ hij (Subtype.ext h)
        simp [Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne,
          Matrix.diagonal_apply_ne _ hij]]
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; split_ifs <;> [exact mul_inv_cancel₀ (by linarith); simp]
  have hpoint (b : Fin p → Bool) :
      (((1 + γ • Matrix.graphProj hrp 0).submatrix (fun i : maskFinset b ↦ (i : Fin p))
          (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
        ((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
          (fun i : maskFinset b ↦ (i : Fin p)))).trace - ((maskFinset b).card : ℝ) ≤
      ∑ j : Fin p, (if b j then (1 : ℝ) else 0) * (γ * P j j) := by
    rw [hinv b, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.diagonal_mul,
      Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [show ((maskFinset b).card : ℝ) = ∑ _i : maskFinset b, (1 : ℝ) by simp,
      ← Finset.sum_sub_distrib,
      show ∑ j : Fin p, (if b j then (1 : ℝ) else 0) * (γ * P j j) =
        ∑ i : maskFinset b, γ * P (i : Fin p) (i : Fin p) by
        rw [Finset.sum_coe_sort (maskFinset b) (fun j : Fin p ↦ γ * P j j),
          maskFinset_def, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by cases b j <;> simp]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hnn, hle1⟩ := isRankROrthProj_diag_mem_Icc hP (i : Fin p)
    split_ifs
    · have h1 : (1 + γ)⁻¹ * (1 + γ * P (i : Fin p) (i : Fin p)) - 1 ≤ 0 := by
        rw [sub_nonpos, inv_mul_le_iff₀ (by linarith), mul_one]; nlinarith
      linarith [mul_nonneg hγ.le hnn]
    · linarith
  calc _ ≤ ∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
          (∑ j : Fin p, (if b j then (1 : ℝ) else 0) * (γ * P j j)) :=
        Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hpoint b) (maskWeight_nonneg (fun _ ↦ ⟨hδ.1.le, hδ.2⟩) b)
    _ = ∑ j : Fin p, (∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
          (if b j then (1 : ℝ) else 0)) * (γ * P j j) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (r : ℝ) * δ * γ := by
        simp_rw [sum_maskWeight_indicator (fun _ ↦ δ), ← mul_assoc, ← Finset.mul_sum]
        change δ * γ * P.trace = _; rw [hP.2.2]; ring

/-- **Appendix G.2 Grassmannian spiked-covariance Frobenius minimax lower bound**
(`main.tex:1187-1247`): there exist absolute constants `C > 0` and `β ∈ (0, 1)` such that for all
`p, n, r : ℕ` with `1 ≤ r`, `2 * r ≤ p`, `n ≤ p`, `1 ≤ n`, every `δ ∈ (0, 1]`, and every measurable
estimator `Shat`, there exists a spiked covariance matrix `S = 1 + γ • P` (`IsRankROrthProj r P`,
`γ > 0`, `S.PosDef`) satisfying
`β ≤ (mcarGaussianSampleLaw n δ S).real {Y | C * r * p / (δ ^ 2 * n) ≤ ‖Shat Y - S‖_F ^ 2}`. -/
theorem grassmannian_mcar_frobenius_minimax_lower_bound :
    ∃ C β : ℝ, 0 < C ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p n r : ℕ}, 1 ≤ r → 2 * r ≤ p → n ≤ p → 1 ≤ n →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 →
        ∀ (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
          Measurable Shat →
          ∃ (P : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ),
            Matrix.IsRankROrthProj r P ∧ 0 < γ ∧ (1 + γ • P).PosDef ∧
            β ≤ (mcarGaussianSampleLaw n δ (1 + γ • P)).real
              {Y | open scoped Matrix.Norms.Frobenius in
                C * (r : ℝ) * (p : ℝ) / (δ ^ 2 * (n : ℝ)) ≤ ‖Shat Y - (1 + γ • P)‖ ^ 2} := by
  classical
  obtain ⟨c₀, c₁, hc₀, hc₁, hpack⟩ := Matrix.exists_grassmannian_global_packing
  set ε₀ : ℝ := min 1 (c₀ / 16)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  set a : ℝ := Real.log 2 / 4
  have ha_pos : 0 < a := by positivity
  set C : ℝ := (c₁ * ε₀ * a / 2) ^ 2
  refine ⟨C, 1 / 2, by positivity, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro p n r hr h2r hnp hn δ hδ Shat hShat
  have hrp : r ≤ p := by omega
  have hδ0 : 0 < δ := hδ.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  set d : ℕ := r * (p - r)
  have hd1 : 1 ≤ d := Nat.mul_pos hr (by omega)
  obtain ⟨U, hP₀U, hU_proj, hU_card, hU_sep⟩ := hpack r p hr h2r ε₀ ⟨hε₀_pos, min_le_left _ _⟩
  have h16_le : (16 : ℝ) ≤ c₀ / ε₀ := by
    rw [le_div_iff₀ hε₀_pos]; linarith [min_le_right (1 : ℝ) (c₀ / 16)]
  obtain ⟨hU_ge2, hhalf_le⟩ := fano_half_of_half_sixteen_pow hd1 <|
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h16_le d)
      (by norm_num)).trans hU_card
  set γ : ℝ := a * √((p : ℝ) / (δ ^ 2 * (n : ℝ)))
  have hγ_pos : 0 < γ := mul_pos ha_pos (Real.sqrt_pos.mpr (div_pos hp_pos (by positivity)))
  set P₀ : Matrix (Fin p) (Fin p) ℝ := Matrix.graphProj hrp 0
  let S (P : Matrix (Fin p) (Fin p) ℝ) := (1 : Matrix (Fin p) (Fin p) ℝ) + γ • P
  let sub (M : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → Bool) :=
    M.submatrix (fun i : maskFinset b ↦ (i : Fin p)) (fun i : maskFinset b ↦ (i : Fin p))
  have hS_pd : ∀ P ∈ U, (S P).PosDef := fun P hP ↦
    posDef_one_add_smul_proj (hU_proj P hP) hγ_pos.le
  set B : ℝ := (1 / 2 : ℝ) * (d : ℝ) * Real.log 2
  have hkl : ∀ P ∈ U,
      klDiv (mcarGaussianSampleLaw n δ (S P)) (mcarGaussianSampleLaw n δ (S P₀)) ≤
        ENNReal.ofReal B := fun P hP ↦ by
    rw [mcarGaussianSampleLaw_def, mcarGaussianSampleLaw_def]
    refine (klDiv_marGaussianSampleLaw_le n (fun _ ↦ ⟨hδ0.le, hδ.2⟩)
      (hS_pd P hP) (hS_pd P₀ hP₀U)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog_part : ∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
        Real.log ((sub (S P₀) b).det / (sub (S P) b).det) ≤ (r : ℝ) * δ * γ := by
      simp_rw [show ∀ b : Fin p → Bool, Real.log ((sub (S P₀) b).det / (sub (S P) b).det) =
          -Real.log ((sub (S P) b).det / (sub (S P₀) b).det) from fun b ↦ by
        have hd0 := ((hS_pd P₀ hP₀U).submatrix (e := fun i : maskFinset b ↦ (i : Fin p))
          Subtype.val_injective).det_pos
        have hd1' := ((hS_pd P hP).submatrix (e := fun i : maskFinset b ↦ (i : Fin p))
          Subtype.val_injective).det_pos
        rw [Real.log_div hd0.ne' hd1'.ne', Real.log_div hd1'.ne' hd0.ne', neg_sub],
        mul_neg, Finset.sum_neg_distrib]
      have hexp := expected_neg_log_det_spiked_submatrix_le hrp (hU_proj P hP) hγ_pos hδ
      exact hexp.1.trans hexp.2
    have htr_part := expected_trace_term_spiked_le hrp (hU_proj P hP) hγ_pos hδ
    have hsingle : ∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
        (2⁻¹ * (Real.log ((sub (S P₀) b).det / (sub (S P) b).det) - ((maskFinset b).card : ℝ) +
          ((sub (S P₀) b)⁻¹ * sub (S P) b).trace)) ≤ (r : ℝ) * δ * γ := by
      rw [show ∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
            (2⁻¹ * (Real.log ((sub (S P₀) b).det / (sub (S P) b).det) -
              ((maskFinset b).card : ℝ) + ((sub (S P₀) b)⁻¹ * sub (S P) b).trace)) =
          2⁻¹ * (∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
            Real.log ((sub (S P₀) b).det / (sub (S P) b).det)) +
          2⁻¹ * (∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
            (((sub (S P₀) b)⁻¹ * sub (S P) b).trace - ((maskFinset b).card : ℝ))) by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring]
      linarith
    have hnp_sqrt : (n : ℝ) * δ * √((p : ℝ) / (δ ^ 2 * (n : ℝ))) ≤ (p : ℝ) := by
      refine le_of_sq_le_sq ?_ hp_pos.le
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        show (n : ℝ) ^ 2 * δ ^ 2 * ((p : ℝ) / (δ ^ 2 * (n : ℝ))) = (n : ℝ) * (p : ℝ) by
          field_simp [hδ0.ne', hn_pos.ne']]
      nlinarith [show (n : ℝ) ≤ (p : ℝ) by exact_mod_cast hnp]
    calc (n : ℝ) * _ ≤ (n : ℝ) * ((r : ℝ) * δ * γ) := mul_le_mul_of_nonneg_left hsingle hn_pos.le
      _ = a * (r : ℝ) * ((n : ℝ) * δ * √((p : ℝ) / (δ ^ 2 * (n : ℝ)))) := by dsimp only [γ]; ring
      _ ≤ a * (r : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hnp_sqrt (by positivity)
      _ ≤ a * (r : ℝ) * (2 * ((p - r : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : p ≤ 2 * (p - r))) (by positivity)
      _ = B := by dsimp only [B, a, d]; push_cast; ring
  set sep : ℝ := γ * c₁ * ε₀ * √(r : ℝ)
  let A (P : Matrix (Fin p) (Fin p) ℝ) : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {Y | open scoped Matrix.Norms.Frobenius in ‖Shat Y - S P‖ < sep / 2}
  have hA_disj : (U : Set (Matrix (Fin p) (Fin p) ℝ)).PairwiseDisjoint A := by
    intro P hP Q hQ hPQ; rw [Function.onFun, Set.disjoint_left]; intro Y hYP hYQ
    have hdist : sep ≤ (open scoped Matrix.Norms.Frobenius in ‖S P - S Q‖) := by
      open scoped Matrix.Norms.Frobenius in
      rw [show S P - S Q = γ • (P - Q) by dsimp only [S]; ext i j; simp; ring,
        norm_smul, Real.norm_of_nonneg hγ_pos.le]
      exact (by dsimp only [sep]; ring : sep = γ * (c₁ * ε₀ * √(r : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left (hU_sep P hP Q hQ hPQ) hγ_pos.le)
    have htri := open scoped Matrix.Norms.Frobenius in norm_sub_le_add_sub (Shat Y) (S P) (S Q)
    have h1 : (open scoped Matrix.Norms.Frobenius in ‖Shat Y - S P‖) < sep / 2 := hYP
    have h2 : (open scoped Matrix.Norms.Frobenius in ‖Shat Y - S Q‖) < sep / 2 := hYQ
    linarith
  have hμ_prob : ∀ P ∈ U, IsProbabilityMeasure (mcarGaussianSampleLaw n δ (S P)) :=
    fun P _ ↦ isProbabilityMeasure_mcarGaussianSampleLaw n ⟨hδ0.le, hδ.2⟩ (S P)
  have _ : IsProbabilityMeasure (mcarGaussianSampleLaw n δ (S P₀)) := hμ_prob P₀ hP₀U
  obtain ⟨P, hPU, hprob⟩ := fano_exists_max_prob_ge hU_ge2 hμ_prob
    (mcarGaussianSampleLaw n δ (S P₀)) (by positivity : 0 ≤ B) hkl hA_disj
    (fun P _ ↦ measurableSet_lt
      ((measurable_frobenius_norm_sub (S P)).comp hShat) measurable_const)
  have _ : IsProbabilityMeasure (mcarGaussianSampleLaw n δ (S P)) := hμ_prob P hPU
  refine ⟨P, γ, hU_proj P hPU, hγ_pos, hS_pd P hPU, (hhalf_le.trans hprob).trans ?_⟩
  refine measureReal_mono fun Y hY ↦
    (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ sep / 2) (not_lt.mp hY) 2)
  dsimp only [C, sep, γ]
  rw [show (a * √((p : ℝ) / (δ ^ 2 * (n : ℝ))) * c₁ * ε₀ * √(r : ℝ) / 2) ^ 2 =
      (c₁ * ε₀ * a / 2) ^ 2 * (√(r : ℝ)) ^ 2 * (√((p : ℝ) / (δ ^ 2 * (n : ℝ)))) ^ 2 by ring,
    Real.sq_sqrt hr_pos.le, Real.sq_sqrt (by positivity)]; ring

end GrassmannianFrobeniusLowerBound

/-! ### Section 3: Sharpness counterexamples (small-`δ` cap and rank-1 `rBar = 1`) -/

section SharpnessCounterexamples

/-- **Small-`δ` counterexample refuting the uncapped rate**: for any `p, n : ℕ` (`1 ≤ n`),
`rBar : ℝ`, and `C > 0, β > 0`, taking `δ = min (1 / 2) (C / (2 * √n))` and `Shat := fun _ ↦ 0`
makes the error event empty for every nonzero `S ∈ psdEffectiveRankClass p rBar`. -/
theorem not_mcar_lower_bound_without_sample_cap {p n : ℕ} (hn : 1 ≤ n) (rBar : ℝ)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    ∃ (δ : ℝ) (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
      δ ∈ Set.Ioc (0 : ℝ) 1 ∧ Measurable Shat ∧
      ∀ S ∈ psdEffectiveRankClass p rBar, S ≠ 0 →
        (mcarGaussianSampleLaw n δ S).real
          {Y | C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) ≤ ‖Shat Y - S‖} < β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set δ : ℝ := min (1 / 2 : ℝ) (C / (2 * √(n : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, fun _ ↦ 0, ⟨hδ_pos, (min_le_left _ _).trans (by norm_num)⟩, measurable_const,
    fun S hS hS0 ↦ ?_⟩
  obtain ⟨hS_psd, _⟩ := mem_psdEffectiveRankClass.mp hS
  have hS_norm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  have hsqrt_ge : 1 / √(n : ℝ) ≤ √(effectiveRank S / (n : ℝ)) := by
    rw [effectiveRank_eq_intrinsicDim, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (hS_psd.one_le_intrinsicDim_of_ne_zero hS0) hn_pos.le)
  have h2_le : 2 ≤ C / (δ * √(n : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hδ_pos hsqn_pos)]
    linarith [(le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2 : ℝ) (C / (2 * √(n : ℝ))))]
  have hlt : ‖(0 : Matrix (Fin p) (Fin p) ℝ) - S‖ <
      C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) := by
    rw [zero_sub, norm_neg]
    calc ‖S‖ < 2 * ‖S‖ := by linarith
      _ ≤ (C / (δ * √(n : ℝ))) * ‖S‖ := mul_le_mul_of_nonneg_right h2_le hS_norm_pos.le
      _ = C * (‖S‖ / δ) * (1 / √(n : ℝ)) := by field_simp [hδ_pos.ne', hsqn_pos.ne']
      _ ≤ C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
  rw [show {Y : Fin n → EuclideanSpace ℝ (Fin p) |
      C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) ≤
        ‖(0 : Matrix (Fin p) (Fin p) ℝ) - S‖} = ∅ by
    ext Y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hlt,
    measureReal_empty]
  exact hβ

private lemma exists_outerProd_of_mem_psdEffectiveRankClass_one {p : ℕ} (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ psdEffectiveRankClass p 1) (hS0 : S ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin p), u ≠ 0 ∧ S = outerProd u u := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨hpsd, her_le⟩ := mem_psdEffectiveRankClass.mp hS
  rw [effectiveRank_eq_intrinsicDim] at her_le; have hH := hpsd.isHermitian
  have htr_eq : S.trace = S.lambdaMax := by
    have her_eq : S.intrinsicDim = 1 :=
      le_antisymm her_le (hpsd.one_le_intrinsicDim_of_ne_zero hS0)
    rw [Matrix.intrinsicDim_def, div_eq_iff (norm_pos_iff.mpr hS0).ne', one_mul] at her_eq
    rw [hpsd.lambdaMax_eq_norm, her_eq]
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  have htr_sum : ∑ i : Fin p, hH.eigenvalues i = S.trace := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_eq_sum_eigenvalues.symm
  have heig_zero : ∀ i : Fin p, i ≠ i₀ → hH.eigenvalues i = 0 := fun i hi ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpsd.eigenvalues_nonneg k).mp
      (by linarith [Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀)])
      i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  set U : Matrix (Fin p) (Fin p) ℝ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hspec : S = U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j ↦ √(hH.eigenvalues i₀) * U j i₀
  have hSeq : S = outerProd u u := by
    ext j k; rw [hspec, Matrix.mul_assoc, Matrix.mul_apply, outerProd_apply]
    simp only [Matrix.diagonal_mul, Matrix.star_apply, star_trivial, u]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [heig_zero i hi, zero_mul, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    change U j i₀ * (hH.eigenvalues i₀ * U k i₀) =
      (√(hH.eigenvalues i₀) * U j i₀) * (√(hH.eigenvalues i₀) * U k i₀)
    have hsq := Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i₀)
    linear_combination -U j i₀ * U k i₀ * hsq
  exact ⟨u, fun hu0 ↦ hS0 (by rw [hSeq, hu0]; ext j k; simp [outerProd_apply]), hSeq⟩

private lemma mp_gaussianReal_stdGaussian_fin1 :
    MeasurePreserving (fun z : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ z)
      (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
  MeasurePreserving.comp
    ⟨WithLp.measurable_toLp 2 (Fin 1 → ℝ), ProbabilityTheory.map_pi_eq_stdGaussian⟩
    (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm

private lemma integral_pow_gaussianReal_zero_one :
    (∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1) ∧ (∫ z : ℝ, z ^ 4 ∂(gaussianReal 0 1) = 3) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1; have he1 : ‖e‖ = 1 := by simp [e]
  have hinner (k : ℕ) : ∫ y, ⟪e, y⟫ ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) =
      ∫ z : ℝ, z ^ k ∂(gaussianReal 0 1) := by
    rw [← mp_gaussianReal_stdGaussian_fin1.map_eq,
      integral_map mp_gaussianReal_stdGaussian_fin1.measurable.aemeasurable
        ((continuous_const.inner continuous_id).pow k).aestronglyMeasurable]
    congr 1; ext z; simp [e, PiLp.inner_apply, PiLp.single_apply]
  exact ⟨by rw [← hinner 2, TauCeti.Probability.integral_sq_inner_stdGaussian e, he1, one_pow],
    by rw [← hinner 4, TauCeti.Probability.integral_pow_four_inner_stdGaussian e, he1, one_pow,
      mul_one]⟩

private lemma map_smul_gaussianReal_eq_multivariateGaussian_outerProd {p : ℕ}
    (u : EuclideanSpace ℝ (Fin p)) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ z • u) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) (outerProd u u) := by
  let L : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun j _ ↦ u j
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 1)) Matrix.PosDef.one.posSemidef L 0
  rw [map_zero, add_zero, show L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Lᵀ = outerProd u u by
    ext j k; simp [L, Matrix.mul_apply, outerProd_apply]] at haff
  have hmeasL : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ L.toEuclideanLin x + 0 :=
    ((LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable).add measurable_const
  rw [← haff, ProbabilityTheory.multivariateGaussian_zero_one,
    ← mp_gaussianReal_stdGaussian_fin1.map_eq,
    Measure.map_map hmeasL mp_gaussianReal_stdGaussian_fin1.measurable]
  congr 1; ext z j
  change z * u j = (L *ᵥ (fun _ : Fin 1 ↦ z)) j + 0; simp [L, Matrix.mulVec, dotProduct, mul_comm]

private lemma mcarGaussianSampleLaw_outerProd_eq_map {p n : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin p)) :
    (Measure.pi fun _ : Fin n ↦ (maskLaw (fun _ : Fin p ↦ δ)).prod (gaussianReal 0 1)).map
      (fun ω i ↦ maskVec (ω i).1 ((ω i).2 • u)) = mcarGaussianSampleLaw n δ (outerProd u u) := by
  have : IsProbabilityMeasure (maskLaw (fun _ : Fin p ↦ δ)) :=
    isProbabilityMeasure_maskLaw (fun _ ↦ hδ)
  have hsm : Measurable (fun z : ℝ ↦ z • u) := measurable_id.smul_const u
  have hf1 : Measurable (fun x : (Fin p → Bool) × ℝ ↦ maskVec x.1 (x.2 • u)) :=
    measurable_maskVec_pair.comp (measurable_fst.prodMk (hsm.comp measurable_snd))
  have hsingle : ((maskLaw (fun _ : Fin p ↦ δ)).prod (gaussianReal 0 1)).map
      (fun x : (Fin p → Bool) × ℝ ↦ maskVec x.1 (x.2 • u)) =
      marGaussianLaw (fun _ ↦ δ) (outerProd u u) := by
    rw [marGaussianLaw_eq_map_maskLaw, ← map_smul_gaussianReal_eq_multivariateGaussian_outerProd u]
    conv_rhs => rw [← Measure.map_id (μ := maskLaw (fun _ : Fin p ↦ δ))]
    rw [Measure.map_prod_map (maskLaw (fun _ : Fin p ↦ δ)) (gaussianReal 0 1) measurable_id hsm,
      Measure.map_map measurable_maskVec_pair (measurable_id.prodMap hsm)]
    rfl
  rw [mcarGaussianSampleLaw_def, marGaussianSampleLaw_def, ← hsingle]
  exact Measure.pi_map_pi fun _ : Fin n ↦ hf1.aemeasurable

private def isPivot {p n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin p)) (j₀ : Fin p) : Prop :=
  (∃ i : Fin n, Y i j₀ ≠ 0) ∧ ∀ j : Fin p, j < j₀ → ∀ i : Fin n, Y i j = 0

private def isFirstJoint {p n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin p))
    (j₀ k : Fin p) (i₀ : Fin n) : Prop :=
  (Y i₀ j₀ ≠ 0 ∧ Y i₀ k ≠ 0) ∧ ∀ i : Fin n, i < i₀ → ¬ (Y i j₀ ≠ 0 ∧ Y i k ≠ 0)

private def rHatAt {p n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin p)) (j₀ : Fin p) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun k ↦
    ∑ i₀ : Fin n, by classical exact if isFirstJoint Y j₀ k i₀ then Y i₀ k / Y i₀ j₀ else 0

private def rankOnePivotEst {p n : ℕ} (δ : ℝ) (Y : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ j₀ : Fin p, by
    classical
    exact if isPivot Y j₀ then
      ((δ * (n : ℝ))⁻¹ * ∑ i : Fin n, (Y i j₀) ^ 2) • outerProd (rHatAt Y j₀) (rHatAt Y j₀) else 0

private lemma measurable_rankOnePivotEst {p n : ℕ} (δ : ℝ) :
    Measurable (rankOnePivotEst (p := p) (n := n) δ) := by
  classical
  have hce (i : Fin n) (j : Fin p) :
      Measurable fun Y : Fin n → EuclideanSpace ℝ (Fin p) ↦ Y i j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (measurable_pi_apply i)
  have hPiv (j₀ : Fin p) :
      MeasurableSet {Y : Fin n → EuclideanSpace ℝ (Fin p) | isPivot Y j₀} := by
    have h1 : MeasurableSet (⋃ i : Fin n, {Y : Fin n → EuclideanSpace ℝ (Fin p) | Y i j₀ ≠ 0}) :=
      MeasurableSet.iUnion fun i ↦ (measurableSet_eq_fun (hce i j₀) measurable_const).compl
    have h2 : MeasurableSet (⋂ j : Fin p, ⋂ (_ : j < j₀), ⋂ i : Fin n,
        {Y : Fin n → EuclideanSpace ℝ (Fin p) | Y i j = 0}) :=
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
        measurableSet_eq_fun (hce i j) measurable_const
    convert h1.inter h2 using 1; ext Y; simp [isPivot]
  have hFJ (j₀ k : Fin p) (i₀ : Fin n) :
      MeasurableSet {Y : Fin n → EuclideanSpace ℝ (Fin p) | isFirstJoint Y j₀ k i₀} := by
    have hp (i : Fin n) : MeasurableSet {Y : Fin n → EuclideanSpace ℝ (Fin p) |
        Y i j₀ ≠ 0 ∧ Y i k ≠ 0} :=
      ((measurableSet_eq_fun (hce i j₀) measurable_const).compl).inter
        ((measurableSet_eq_fun (hce i k) measurable_const).compl)
    convert (hp i₀).inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ : i < i₀ ↦
      (hp i).compl) using 1; ext Y; simp [isFirstJoint]
  have hr (j₀ k : Fin p) :
      Measurable fun Y : Fin n → EuclideanSpace ℝ (Fin p) ↦ rHatAt Y j₀ k :=
    Finset.measurable_sum Finset.univ fun i₀ _ ↦
      Measurable.ite (hFJ j₀ k i₀) ((hce i₀ k).div (hce i₀ j₀)) measurable_const
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_
  rw [show (fun Y : Fin n → EuclideanSpace ℝ (Fin p) ↦ rankOnePivotEst δ Y r c) =
      fun Y ↦ ∑ j₀ : Fin p, if isPivot Y j₀ then
        ((δ * (n : ℝ))⁻¹ * ∑ i : Fin n, (Y i j₀) ^ 2) * (rHatAt Y j₀ r * rHatAt Y j₀ c) else 0 by
    ext Y; simp only [rankOnePivotEst, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j₀ _ ↦ by split_ifs <;> simp [outerProd_apply]]
  exact Finset.measurable_sum Finset.univ fun j₀ _ ↦ Measurable.ite (hPiv j₀)
    ((measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hce i j₀).pow_const 2)).mul
      ((hr j₀ r).mul (hr j₀ c))) measurable_const

/-- **Rank-1 (`rBar = 1`) counterexample refuting the `1 / (δ * √n)` rate**: for every `C > 0`
and `β > 0`, there exist `p, n : ℕ` (`1 ≤ n`, `p = n`, `max n 2 ≤ p`), `δ ∈ (0, 1]` with
`1 ≤ δ ^ 2 * n`, and a measurable estimator `Shat` such that for every nonzero
`S ∈ psdEffectiveRankClass p 1`,
`(mcarGaussianSampleLaw n δ S).real {Y | C * (‖S‖ / δ) * √(effectiveRank S / n) ≤ ‖Shat Y - S‖}
< β`. -/
theorem not_mcar_lower_bound_rank_one {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    ∃ (p n : ℕ) (δ : ℝ)
      (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
      1 ≤ n ∧ p = n ∧ max n 2 ≤ p ∧
      δ ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ δ ^ 2 * (n : ℝ) ∧ Measurable Shat ∧
      ∀ S ∈ psdEffectiveRankClass p 1, S ≠ 0 →
        (mcarGaussianSampleLaw n δ S).real
          {Y | C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) ≤ ‖Shat Y - S‖} < β := by
  classical
  set δ : ℝ := min (1 / 2 : ℝ) (β * C ^ 2 / 12)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le, hδ_le1⟩
  have h1m_nn : 0 ≤ 1 - δ ^ 2 := by nlinarith [min_le_left (1 / 2 : ℝ) (β * C ^ 2 / 12)]
  have hcheb_ub : 3 * δ / C ^ 2 ≤ β / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hC)]; linarith [min_le_right (1 / 2 : ℝ) (β * C ^ 2 / 12)]
  set n : ℕ := max 2 (max ⌈1 / δ ^ 2⌉₊ (⌈4 / (β * δ ^ 4)⌉₊ + 1))
  have hn2 : 2 ≤ n := le_max_left _ _
  have hp_pos_nat : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hp_pos_nat⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp_pos_nat
  have h1_le_δ2n : 1 ≤ δ ^ 2 * (n : ℝ) := by
    have hceil : 1 / δ ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 2 _))
    rwa [div_le_iff₀ (sq_pos_of_pos hδ_pos), mul_comm] at hceil
  have hunion_ub : (n : ℝ) * (1 - δ ^ 2) ^ n < β / 2 := by
    have hceil_nat : ⌈4 / (β * δ ^ 4)⌉₊ + 1 ≤ n := (le_max_right _ _).trans (le_max_right 2 _)
    have hceil : (⌈4 / (β * δ ^ 4)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil_nat
    have h4_lt : 4 / (β * δ ^ 4) < (n : ℝ) := by linarith [Nat.le_ceil (4 / (β * δ ^ 4))]
    have hpow_le : (1 - δ ^ 2) ^ n ≤ Real.exp (-((n : ℝ) * δ ^ 2)) :=
      (pow_le_pow_left₀ h1m_nn
        (show 1 - δ ^ 2 ≤ Real.exp (-(δ ^ 2)) by linarith [Real.add_one_le_exp (-(δ ^ 2))])
        n).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hexp_ge : ((n : ℝ) * δ ^ 2) ^ 2 / 2 ≤ Real.exp ((n : ℝ) * δ ^ 2) := by
      have h3 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * δ ^ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3; nlinarith
    have hexp_neg_le : Real.exp (-((n : ℝ) * δ ^ 2)) ≤ 2 / ((n : ℝ) * δ ^ 2) ^ 2 := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    calc (n : ℝ) * (1 - δ ^ 2) ^ n
        ≤ (n : ℝ) * (2 / ((n : ℝ) * δ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hexp_neg_le) hn_pos.le
      _ = 2 / ((n : ℝ) * δ ^ 4) := by field_simp [hn_pos.ne', hδ_pos.ne']
      _ < β / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [(div_lt_iff₀ (by positivity)).mp h4_lt]
  refine ⟨n, n, δ, rankOnePivotEst δ, by omega, rfl, by omega, ⟨hδ_pos, hδ_le1⟩, h1_le_δ2n,
    measurable_rankOnePivotEst δ, fun S hS hS0 ↦ ?_⟩
  obtain ⟨hS_psd, hS_er_le⟩ := mem_psdEffectiveRankClass.mp hS
  obtain ⟨u, hu0, hSu⟩ := exists_outerProd_of_mem_psdEffectiveRankClass_one hp_pos_nat hS hS0
  have her_eq : effectiveRank S = 1 := by
    rw [effectiveRank_eq_intrinsicDim] at hS_er_le ⊢
    exact le_antisymm hS_er_le (hS_psd.one_le_intrinsicDim_of_ne_zero hS0)
  have hS_norm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  let nzSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ u k ≠ 0
  have hnz_ne : nzSet.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hu0; ext k
    have hk : k ∉ nzSet := by simp [h]
    simpa [nzSet] using hk
  set kStar : Fin n := nzSet.min' hnz_ne
  have hukStar : u kStar ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nzSet hnz_ne)).2
  have hu_lt_zero : ∀ j : Fin n, j < kStar → u j = 0 := fun j hj ↦ by
    by_contra hne
    exact not_le.mpr hj (Finset.min'_le nzSet j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
  have : IsProbabilityMeasure (maskLaw (fun _ : Fin n ↦ δ)) :=
    isProbabilityMeasure_maskLaw (fun _ ↦ hδ_icc)
  let μ₁ : Measure ((Fin n → Bool) × ℝ) := (maskLaw (fun _ : Fin n ↦ δ)).prod (gaussianReal 0 1)
  let μProd : Measure (Fin n → (Fin n → Bool) × ℝ) := Measure.pi fun _ : Fin n ↦ μ₁
  let Φ : (Fin n → (Fin n → Bool) × ℝ) → (Fin n → EuclideanSpace ℝ (Fin n)) :=
    fun ω i ↦ maskVec (ω i).1 ((ω i).2 • u)
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun i ↦
    measurable_maskVec_pair.comp ((measurable_fst.comp (measurable_pi_apply i)).prodMk
      ((measurable_snd.comp (measurable_pi_apply i)).smul_const u))
  set E : Set (Fin n → EuclideanSpace ℝ (Fin n)) :=
    {Y | C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) ≤ ‖rankOnePivotEst δ Y - S‖}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      ((measurable_l2_opNorm_sub S).comp (measurable_rankOnePivotEst δ))
  rw [show (mcarGaussianSampleLaw n δ S).real E = μProd.real (Φ ⁻¹' E) by
    rw [← show μProd.map Φ = mcarGaussianSampleLaw n δ S by
      rw [hSu]; exact mcarGaussianSampleLaw_outerProd_eq_map hδ_icc u,
      measureReal_def, Measure.map_apply hΦ_meas hE_meas, ← measureReal_def]]
  let g₁ : (Fin n → Bool) × ℝ → ℝ := fun x ↦ if x.1 kStar then x.2 ^ 2 else 0
  let W : (Fin n → (Fin n → Bool) × ℝ) → ℝ := fun ω ↦ (δ * (n : ℝ))⁻¹ * ∑ i : Fin n, g₁ (ω i)
  set E_Z0 : Set (Fin n → (Fin n → Bool) × ℝ) := ⋃ i : Fin n, {ω | (ω i).2 = 0}
  set E_miss : Set (Fin n → (Fin n → Bool) × ℝ) :=
    ⋃ k : Fin n, {ω | ∀ i : Fin n, ¬ ((ω i).1 kStar = true ∧ (ω i).1 k = true)}
  set E_var : Set (Fin n → (Fin n → Bool) × ℝ) := {ω | C / (δ * √(n : ℝ)) ≤ |W ω - 1|}
  have hsub : Φ ⁻¹' E ⊆ E_Z0 ∪ E_miss ∪ E_var := by
    intro ω hω; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnotZ, hnotM⟩, hnotV⟩
    have hZ_ne : ∀ i : Fin n, (ω i).2 ≠ 0 := fun i hi ↦ hnotZ (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hM_hit : ∀ k : Fin n, ∃ i : Fin n, (ω i).1 kStar = true ∧ (ω i).1 k = true := fun k ↦ by
      by_contra hno; exact hnotM (Set.mem_iUnion.mpr ⟨k, fun i hi ↦ hno ⟨i, hi⟩⟩)
    have hΦ_ne : ∀ {i k : Fin n}, (ω i).1 k = true → u k ≠ 0 → Φ ω i k ≠ 0 :=
      fun {i} _ hbk huk ↦ by
        simp only [Φ, maskVec_apply, PiLp.smul_apply, smul_eq_mul, hbk, ↓reduceIte]
        exact mul_ne_zero (hZ_ne i) huk
    have hpiv_iff : ∀ j₀ : Fin n, isPivot (Φ ω) j₀ ↔ j₀ = kStar := fun j₀ ↦ by
      constructor
      · rintro ⟨⟨i, hi⟩, hprev⟩; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hi (by simp [Φ, maskVec_apply, hu_lt_zero j₀ hlt])
        · obtain ⟨i1, hi1, _⟩ := hM_hit kStar; exact hΦ_ne hi1 hukStar (hprev kStar hgt i1)
      · rintro rfl; obtain ⟨i1, hi1, _⟩ := hM_hit kStar
        exact ⟨⟨i1, hΦ_ne hi1 hukStar⟩, fun j hj i ↦ by simp [Φ, maskVec_apply, hu_lt_zero j hj]⟩
    have hrHat_eq : rHatAt (Φ ω) kStar = (u kStar)⁻¹ • u := by
      ext k; change (∑ i₀ : Fin n, if isFirstJoint (Φ ω) kStar k i₀ then
        Φ ω i₀ k / Φ ω i₀ kStar else 0) = (u kStar)⁻¹ * u k
      by_cases huk : u k = 0
      · rw [huk, mul_zero]; exact Finset.sum_eq_zero fun i₀ _ ↦ by
          split_ifs with hfj
          · exact absurd (by simp [Φ, maskVec_apply, huk]) hfj.1.2
          · rfl
      · obtain ⟨i1, hi1a, hi1b⟩ := hM_hit k
        let hitSet : Finset (Fin n) := Finset.univ.filter fun i ↦ Φ ω i kStar ≠ 0 ∧ Φ ω i k ≠ 0
        have hne_set : hitSet.Nonempty := ⟨i1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hΦ_ne hi1a hukStar, hΦ_ne hi1b huk⟩⟩
        set iMin := hitSet.min' hne_set
        have hiMin : Φ ω iMin kStar ≠ 0 ∧ Φ ω iMin k ≠ 0 :=
          (Finset.mem_filter.mp (Finset.min'_mem hitSet hne_set)).2
        have hfj_iff : ∀ i₀ : Fin n, isFirstJoint (Φ ω) kStar k i₀ ↔ i₀ = iMin := fun i₀ ↦
          ⟨fun hfj ↦ by_contra fun hne ↦ hfj.2 iMin (lt_of_le_of_ne (Finset.min'_le hitSet i₀
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj.1⟩)) (Ne.symm hne)) hiMin,
            fun h ↦ h ▸ ⟨hiMin, fun i hi hpair ↦ not_le.mpr hi
              (Finset.min'_le hitSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩))⟩⟩
        rw [Finset.sum_eq_single iMin (fun i₀ _ hne ↦ by simp [hfj_iff, hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hb1 : (ω iMin).1 kStar = true := by
          by_contra hf; exact hiMin.1 (by simp [Φ, maskVec_apply, Bool.eq_false_iff.mpr hf])
        have hb2 : (ω iMin).1 k = true := by
          by_contra hf; exact hiMin.2 (by simp [Φ, maskVec_apply, Bool.eq_false_iff.mpr hf])
        simp only [hfj_iff, ↓reduceIte, Φ, maskVec_apply, PiLp.smul_apply, smul_eq_mul, hb1, hb2]
        field_simp [hZ_ne iMin, hukStar]
    have hsHat_eq : (δ * (n : ℝ))⁻¹ * ∑ i : Fin n, (Φ ω i kStar) ^ 2 = (u kStar) ^ 2 * W ω := by
      dsimp only [W, g₁]; conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Φ, maskVec_apply, PiLp.smul_apply, smul_eq_mul]
      cases (ω i).1 kStar <;> simp; ring
    have hest_eq : rankOnePivotEst δ (Φ ω) = W ω • S := by
      rw [rankOnePivotEst, Finset.sum_eq_single kStar (fun j₀ _ hne ↦ by simp [hpiv_iff, hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [hpiv_iff, ↓reduceIte, hrHat_eq, hsHat_eq, hSu]
      ext r c; simp only [Matrix.smul_apply, outerProd_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hukStar]
    have hmemE : C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) ≤ |W ω - 1| * ‖S‖ := by
      have hω' : C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) ≤ ‖rankOnePivotEst δ (Φ ω) - S‖ := hω
      simpa only [hest_eq, show W ω • S - S = (W ω - 1) • S by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs] using hω'
    rw [her_eq, Real.sqrt_div zero_le_one, Real.sqrt_one,
      show C * (‖S‖ / δ) * (1 / √(n : ℝ)) = (C / (δ * √(n : ℝ))) * ‖S‖ by ring] at hmemE
    exact hnotV (le_of_mul_le_mul_right hmemE hS_norm_pos)
  have hμZ0 : μProd.real E_Z0 = 0 := by
    have h0 : μProd E_Z0 = 0 := measure_iUnion_null fun i ↦ by
      have hmp2 := (MeasureTheory.measurePreserving_snd (μ := maskLaw (fun _ : Fin n ↦ δ))
        (ν := gaussianReal 0 1)).comp (measurePreserving_eval (fun _ : Fin n ↦ μ₁) i)
      have : NullSingletonClass (gaussianReal 0 1) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
      change (Measure.pi fun _ : Fin n ↦ μ₁) ((Prod.snd ∘ Function.eval i) ⁻¹' {0}) = 0
      rw [hmp2.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet,
        measure_singleton]
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  let δI : I := Set.projIcc 0 1 zero_le_one δ
  have hδI : (δI : ℝ) = δ := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hδ_icc)
  have hber_t : bernoulliMeasure true false δI {true} = ENNReal.ofReal δ := by
    rw [bernoulliMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, ENNReal.smul_def, ENNReal.smul_def]
    simp only [Set.indicator_of_mem (Set.mem_singleton true),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)), smul_eq_mul,
      mul_zero, add_zero, ENNReal.ofReal_eq_coe_nnreal hδ_pos.le]
    exact congrArg ENNReal.ofNNReal (Subtype.ext (by simp [hδI]))
  have hμMiss : μProd.real E_miss ≤ (n : ℝ) * (1 - δ ^ 2) ^ n := by
    refine (measureReal_iUnion_fintype_le (fun k : Fin n ↦
      {ω : Fin n → (Fin n → Bool) × ℝ |
        ∀ i : Fin n, ¬ ((ω i).1 kStar = true ∧ (ω i).1 k = true)})).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by simp : ∑ _k : Fin n, (1 - δ ^ 2) ^ n = _)
    set Bset : Set (Fin n → Bool) := {b | ¬ (b kStar = true ∧ b k = true)}
    rw [show {ω : Fin n → (Fin n → Bool) × ℝ |
          ∀ i : Fin n, ¬ ((ω i).1 kStar = true ∧ (ω i).1 k = true)} =
        Set.univ.pi fun _ : Fin n ↦ Bset ×ˢ (Set.univ : Set ℝ) by ext ω; simp [Bset],
      measureReal_def, Measure.pi_pi]
    simp_rw [show μ₁ (Bset ×ˢ (Set.univ : Set ℝ)) = maskLaw (fun _ : Fin n ↦ δ) Bset by
      simp [μ₁, Measure.prod_prod], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hBval : maskLaw (fun _ : Fin n ↦ δ) Bset ≤ ENNReal.ofReal (1 - δ ^ 2) := by
      have hcompl : Bsetᶜ = Set.univ.pi fun j : Fin n ↦
          if j = kStar ∨ j = k then ({true} : Set Bool) else Set.univ := by
        ext b; simp only [Set.mem_compl_iff, Bset, Set.mem_ofPred_eq, not_not, Set.mem_pi,
          Set.mem_univ, true_implies]
        refine ⟨fun ⟨h1, h2⟩ j ↦ ?_, fun h ↦ ⟨by simpa using h kStar, by simpa using h k⟩⟩
        split_ifs with h
        · rcases h with rfl | rfl <;> simpa using ‹_›
        · trivial
      have h1sub : maskLaw (fun _ : Fin n ↦ δ) Bset = 1 - maskLaw (fun _ : Fin n ↦ δ) Bsetᶜ := by
        have h := prob_compl_eq_one_sub (μ := maskLaw (fun _ : Fin n ↦ δ)) (s := Bsetᶜ)
          MeasurableSet.of_discrete
        rwa [compl_compl] at h
      rw [h1sub, hcompl, maskLaw_eq_pi (fun _ ↦ hδ_icc), Measure.pi_pi]
      have hprod_ge : ENNReal.ofReal (δ ^ 2) ≤ ∏ j : Fin n,
          bernoulliMeasure true false δI (if j = kStar ∨ j = k then {true} else Set.univ) := by
        by_cases hk : kStar = k
        · subst hk
          rw [Finset.prod_eq_single kStar (fun j _ hj ↦ by simp [hj])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [or_self, ↓reduceIte, hber_t]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kStar),
            ← Finset.mul_prod_erase (Finset.univ.erase kStar) _
              (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ k⟩),
            Finset.prod_eq_one fun j hj ↦ by
              simp only [Finset.mem_erase] at hj; simp [hj.1, hj.2.1]]
          simp [hber_t, sq, ENNReal.ofReal_mul hδ_pos.le]
      rw [ENNReal.ofReal_sub _ (sq_nonneg δ), ENNReal.ofReal_one]
      exact tsub_le_tsub_left hprod_ge 1
    have hpow := pow_le_pow_left' hBval n
    rw [← ENNReal.ofReal_pow h1m_nn] at hpow
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg h1m_nn n))
  have hμVar : μProd.real E_var ≤ 3 * δ / C ^ 2 := by
    have hg₁_meas : Measurable g₁ :=
      Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply kStar).comp measurable_fst)
        measurable_const) (measurable_snd.pow_const 2) measurable_const
    have hmask_int : ∫ b, (if b kStar then (1 : ℝ) else 0) ∂(maskLaw (fun _ : Fin n ↦ δ)) = δ := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false δI) kStar
      rw [maskLaw_eq_pi (fun _ ↦ hδ_icc),
        show ∫ b : Fin n → Bool, (if b kStar then (1 : ℝ) else 0) ∂(Measure.pi fun _ ↦
            bernoulliMeasure true false δI) =
          ∫ t : Bool, (if t then (1 : ℝ) else 0) ∂bernoulliMeasure true false δI by
          conv_rhs => rw [← hmp.map_eq]
          rw [integral_map (measurable_pi_apply kStar).aemeasurable
            (measurable_of_finite _).aestronglyMeasurable],
        show (fun t : Bool ↦ if t then (1 : ℝ) else 0) = Set.indicator {true} (fun _ ↦ (1 : ℝ)) by
          ext t; cases t <;> simp,
        integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
        measureReal_def, hber_t, ENNReal.toReal_ofReal hδ_pos.le]
    have hmean_g₁ : ∫ x, g₁ x ∂μ₁ = δ := by
      dsimp only [μ₁]
      rw [show (∫ x, g₁ x ∂((maskLaw (fun _ : Fin n ↦ δ)).prod (gaussianReal 0 1))) =
            ∫ x : (Fin n → Bool) × ℝ, (if x.1 kStar then (1 : ℝ) else 0) * x.2 ^ 2 ∂_ by
          congr 1; ext ⟨b, z⟩; cases b kStar <;> simp [g₁]]
      exact (integral_prod_mul (f := fun b : Fin n → Bool ↦ if b kStar then (1 : ℝ) else 0)
        (g := fun z : ℝ ↦ z ^ 2)).trans
        (by rw [integral_pow_gaussianReal_zero_one.1, hmask_int, mul_one])
    have hsq_g₁ : ∫ x, g₁ x ^ 2 ∂μ₁ = 3 * δ := by
      dsimp only [μ₁]
      rw [show (∫ x, g₁ x ^ 2 ∂((maskLaw (fun _ : Fin n ↦ δ)).prod (gaussianReal 0 1))) =
            ∫ x : (Fin n → Bool) × ℝ, (if x.1 kStar then (1 : ℝ) else 0) * x.2 ^ 4 ∂_ by
          congr 1; ext ⟨b, z⟩; cases b kStar <;> simp [g₁, ← pow_mul]]
      exact (integral_prod_mul (f := fun b : Fin n → Bool ↦ if b kStar then (1 : ℝ) else 0)
        (g := fun z : ℝ ↦ z ^ 4)).trans
        (by rw [integral_pow_gaussianReal_zero_one.2, hmask_int]; ring)
    have hg₁_memLp : MemLp g₁ 2 μ₁ := by
      have h4 : MemLp (fun z : ℝ ↦ z ^ 2) 2 (gaussianReal 0 1) := by
        rw [memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) _)]
        refine ((ProbabilityTheory.memLp_id_gaussianReal 4).integrable_norm_rpow (by norm_num)
          (by norm_num)).congr (.of_forall fun z ↦ ?_)
        dsimp only; rw [id_eq, Real.norm_eq_abs,
          show ((4 : ℝ≥0) : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      exact (h4.comp_measurePreserving MeasureTheory.measurePreserving_snd).mono
        hg₁_meas.aestronglyMeasurable (.of_forall fun ⟨b, z⟩ ↦ by
          cases hb : b kStar <;> simp [g₁, hb, sq_nonneg])
    have hvar_le : Var[g₁; μ₁] ≤ 3 * δ :=
      (ProbabilityTheory.variance_le_expectation_sq hg₁_meas.aestronglyMeasurable).trans_eq hsq_g₁
    set t : ℝ := C / √(n : ℝ); have ht_pos : 0 < t := by positivity
    have hE_eq : E_var =
        {ω | t ≤ |(∑ j : Fin n, g₁ (ω j)) / (Fintype.card (Fin n) : ℝ) - ∫ a, g₁ a ∂μ₁|} := by
      ext ω; simp only [E_var, Set.mem_ofPred_eq, hmean_g₁, Fintype.card_fin]
      rw [show (∑ j : Fin n, g₁ (ω j)) / (n : ℝ) - δ = δ * (W ω - 1) by
            dsimp only [W]; field_simp [hδ_pos.ne', hn_pos.ne'],
        abs_mul, abs_of_pos hδ_pos,
        show t = δ * (C / (δ * √(n : ℝ))) by dsimp only [t]; field_simp [hδ_pos.ne']]
      exact (mul_le_mul_iff_right₀ hδ_pos).symm
    have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin n) hg₁_memLp ht_pos
    rw [measureReal_def, hE_eq]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (by positivity)),
      Fintype.card_fin,
      show (n : ℝ) * t ^ 2 = C ^ 2 by
        dsimp only [t]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']]
    exact div_le_div_of_nonneg_right hvar_le (sq_nonneg C)
  linarith [measureReal_mono (μ := μProd) hsub,
    measureReal_union_le (μ := μProd) (E_Z0 ∪ E_miss) E_var,
    measureReal_union_le (μ := μProd) E_Z0 E_miss]

end SharpnessCounterexamples

end Papers.arxiv_2306_00752
