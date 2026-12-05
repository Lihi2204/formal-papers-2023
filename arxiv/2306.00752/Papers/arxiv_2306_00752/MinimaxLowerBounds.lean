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

/-!
# Operator-Norm Minimax Lower Bounds for Missing-Values and Cell-Wise Contaminated Covariance

Completes the operator-norm minimax lower-bound theorems of Lounici and Pacreau
(`arXiv:2306.00752v1`) under standard Lean axioms:

1. **Theorem 2(ii) (`\label{thm:MAR}`, `\eqref{eq:under_hetero}`) & Theorem 1
   (`\label{th:lower}`)**: `mar_minimax_opNorm_lower_bound`,
   `mar_minimax_opNorm_lower_bound_of_le_mul_n`, `mcar_minimax_opNorm_lower_bound`,
   `mcar_minimax_opNorm_lower_bound_of_le_mul_n`.
2. **Cell-wise contamination (`\label{eqn:contaminated}`) & Theorem 3
   (`\label{th:lower_contaminated}`, Appendix G.3)**: `cellwiseContaminatedVecLaw`,
   `cellwiseContaminatedVecLaw_def`, `isProbabilityMeasure_cellwiseContaminatedVecLaw`,
   `cellwiseContaminatedVecLaw_dirac_zero`, `cellwiseContaminatedVecLaw_pi`,
   `contaminated_minimax_opNorm_lower_bound`, `contaminated_minimax_opNorm_lower_bound_of_le_mul_n`.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace unitInterval

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Mask-law, measurability, norm, and Fano utilities -/

section SharedUtilities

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

private lemma sum_maskWeight_indicator_mul {p : ℕ} (δ : Fin p → ℝ) {j k : Fin p} (hjk : j ≠ k) :
    ∑ b : Fin p → Bool,
        maskWeight δ b * ((if b j then (1 : ℝ) else 0) * (if b k then 1 else 0)) = δ j * δ k := by
  simpa [Finset.prod_pair hjk] using sum_maskWeight_prod δ {j, k}

private lemma measurable_l2_opNorm_sub {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Measurable fun M : Matrix (Fin p) (Fin p) ℝ ↦ ‖M - S‖ := by
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap).toLinearMap
  rw [show (fun M : Matrix (Fin p) (Fin p) ℝ ↦ ‖M - S‖) = fun M ↦ ‖L (M - S)‖ by
    ext M; rw [Matrix.l2_opNorm_def]; rfl]
  exact ((LinearMap.continuous_of_finiteDimensional L).comp
    (continuous_id.sub continuous_const)).norm.measurable

private lemma frobenius_le_sqrt_mul_l2OpNorm {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤ ‖A‖ * √(r : ℝ) := by
  have hcol : (Aᵀ * A).trace ≤ (r : ℝ) * ‖A‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine (Finset.sum_le_sum (g := fun _ ↦ ‖A‖ ^ 2) fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    set e : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j 1
    have hmv := A.l2_opNorm_mulVec e; rw [show ‖e‖ = 1 by simp [e], mul_one] at hmv
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2; rw [EuclideanSpace.norm_sq_eq] at hsq
    refine (le_of_eq <| Finset.sum_congr rfl fun i _ ↦ ?_).trans hsq
    have hmv_i : (A *ᵥ e.ofLp) i = A i j := by
      simp [e, Matrix.mulVec, dotProduct, PiLp.single_apply]
    change A i j * A i j = ‖(A *ᵥ e.ofLp) i‖ ^ 2; rw [hmv_i, Real.norm_eq_abs, sq_abs, sq]
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg A) (Real.sqrt_nonneg _))
  have hsq_eq : (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) = (Aᵀ * A).trace := by
    open scoped Matrix.Norms.Frobenius in
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hsq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), mul_comm]; exact hcol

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

private lemma mp_gaussianReal_stdGaussian_fin1 :
    MeasurePreserving (fun z : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ z)
      (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
  MeasurePreserving.comp
    ⟨WithLp.measurable_toLp 2 (Fin 1 → ℝ), ProbabilityTheory.map_pi_eq_stdGaussian⟩
    (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm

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

end SharedUtilities

/-! ### Section 2: Theorems 1 & 2(ii) (MAR and MCAR operator-norm minimax lower bounds) -/

section MAROperatorNormLowerBound

private lemma l2_opNorm_le_one_of_transpose_mul_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (L : Matrix m n ℝ) (hL : Lᵀ * L = 1) : ‖L‖ ≤ 1 := by
  have hsq : ‖L‖ * ‖L‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial, hL]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg L]

private lemma l2_opNorm_mul_mul_le {m n k l : Type*} [Fintype m] [Fintype n] [Fintype k]
    [Fintype l] [DecidableEq n] [DecidableEq k] [DecidableEq l]
    (A : Matrix m n ℝ) (M : Matrix n k ℝ) (B : Matrix k l ℝ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * M * B‖ ≤ ‖M‖ :=
  calc ‖A * M * B‖ ≤ ‖A * M‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖A‖ * ‖M‖) * ‖B‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

private lemma l2_opNorm_mul_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {L : Matrix m n ℝ} (hL : Lᵀ * L = 1)
    (M : Matrix n n ℝ) : ‖L * M * Lᵀ‖ = ‖M‖ := by
  have hLn : ‖L‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_eq_one L hL
  have hLtn : ‖Lᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; exact hLn
  refine le_antisymm (l2_opNorm_mul_mul_le L M Lᵀ hLn hLtn) ?_
  have hrec : Lᵀ * (L * M * Lᵀ) * L = M := by
    calc Lᵀ * (L * M * Lᵀ) * L = (Lᵀ * L) * M * (Lᵀ * L) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hL, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [← hrec]
  exact l2_opNorm_mul_mul_le Lᵀ (L * M * Lᵀ) L hLtn hLn

private lemma l2_opNorm_submatrix_coe_le {n : ℕ} (s : Finset (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.submatrix (fun i : s ↦ (i : Fin n)) (fun i : s ↦ (i : Fin n))‖ ≤ ‖A‖ := by
  let P : Matrix (Fin n) s ℝ := Matrix.of fun i j ↦ if i = (j : Fin n) then 1 else 0
  have hP : Pᵀ * P = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (i : Fin n) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Subtype.val_injective.ne hij]
  have hsub : A.submatrix (fun i : s ↦ (i : Fin n)) (fun i : s ↦ (i : Fin n)) = Pᵀ * A * P := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (j : Fin n) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (i : Fin n) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hPn : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_eq_one P hP
  have hPtn : ‖Pᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; exact hPn
  rw [hsub]; exact l2_opNorm_mul_mul_le Pᵀ A P hPtn hPn

private def padEmb (m p : ℕ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private lemma padEmb_transpose_mul_self {m p : ℕ} (hmp : m ≤ p) :
    (padEmb m p)ᵀ * padEmb m p = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, padEmb, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin p)
    (fun k _ hk ↦ by simp [show k.1 ≠ i.1 from fun h ↦ hk (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.val_ne_of_ne hij]

private def e2r (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
  finSumFinEquiv.trans (finCongr (two_mul r).symm)

private def blockOffDiag {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
  Matrix.reindex (e2r r) (e2r r) (Matrix.fromBlocks 0 Bᵀ B 0)

private lemma blockOffDiag_isSymm {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockOffDiag B).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, blockOffDiag, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  cases (e2r r).symm i <;> cases (e2r r).symm j <;> simp

private lemma blockOffDiag_diag {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin (2 * r)) :
    blockOffDiag B i i = 0 := by
  simp only [blockOffDiag, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases (e2r r).symm i <;> simp

private lemma blockOffDiag_sq_trace {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockOffDiag B * blockOffDiag B).trace = 2 * (Bᵀ * B).trace := by
  have hmul : blockOffDiag B * blockOffDiag B =
      Matrix.reindex (e2r r) (e2r r) (Matrix.fromBlocks (Bᵀ * B) 0 0 (B * Bᵀ)) := by
    rw [blockOffDiag, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    simp [Matrix.fromBlocks_multiply]
  rw [hmul, Matrix.trace, ← Fintype.sum_equiv (e2r r) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  change (Bᵀ * B).trace + (B * Bᵀ).trace = 2 * (Bᵀ * B).trace
  rw [Matrix.trace_mul_comm B Bᵀ]; ring

private lemma l2_opNorm_blockOffDiag {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    ‖blockOffDiag B‖ = ‖B‖ := by
  have hBt : ‖Bᵀ‖ = ‖B‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.l2_opNorm_conjTranspose B
  have hmv_inl (x : EuclideanSpace ℝ (Fin (2 * r))) (i : Fin r) :
      (blockOffDiag B *ᵥ x.ofLp) (e2r r (Sum.inl i)) =
        (Bᵀ *ᵥ fun j ↦ x (e2r r (Sum.inr j))) i := by
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (e2r r) _ _ (fun _ ↦ rfl),
      Fintype.sum_sum_type]; simp [blockOffDiag, Matrix.mulVec, dotProduct]
  have hmv_inr (x : EuclideanSpace ℝ (Fin (2 * r))) (i : Fin r) :
      (blockOffDiag B *ᵥ x.ofLp) (e2r r (Sum.inr i)) =
        (B *ᵥ fun j ↦ x (e2r r (Sum.inl j))) i := by
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (e2r r) _ _ (fun _ ↦ rfl),
      Fintype.sum_sum_type]; simp [blockOffDiag, Matrix.mulVec, dotProduct]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦
      le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg B) (norm_nonneg x))
    let x₁ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ x (e2r r (Sum.inl j))
    let x₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ x (e2r r (Sum.inr j))
    have hlhs : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (blockOffDiag B)) x‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Bᵀ *ᵥ x₂.ofLp)‖ ^ 2 +
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (B *ᵥ x₁.ofLp)‖ ^ 2 := by
      change ‖(EuclideanSpace.equiv (Fin (2 * r)) ℝ).symm (blockOffDiag B *ᵥ x.ofLp)‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Fintype.sum_equiv (e2r r) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp [hmv_inl, hmv_inr, x₁, x₂]
    have hnx : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Fintype.sum_equiv (e2r r) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    have hmv1 := pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec x₁) 2
    have hmv2 := pow_le_pow_left₀ (norm_nonneg _) (Bᵀ.l2_opNorm_mulVec x₂) 2
    rw [hBt] at hmv2; rw [hlhs, mul_pow, ← hnx]; nlinarith
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (blockOffDiag B)) fun v ↦
      le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg v))
    let x : EuclideanSpace ℝ (Fin (2 * r)) := WithLp.toLp 2 fun j ↦
      match (e2r r).symm j with | Sum.inl i => v i | Sum.inr _ => 0
    have hnx : ‖x‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Fintype.sum_equiv (e2r r) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]; simp [x]
    have hmv := pow_le_pow_left₀ (norm_nonneg _) ((blockOffDiag B).l2_opNorm_mulVec x) 2
    rw [mul_pow, hnx] at hmv; rw [mul_pow]; refine le_trans ?_ hmv
    change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (B *ᵥ v.ofLp)‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Fintype.sum_equiv (e2r r) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    have hx_inl : (fun j : Fin r ↦ x (e2r r (Sum.inl j))) = v.ofLp := funext fun j ↦ by simp [x]
    have hge : ∑ i : Fin r, ‖((EuclideanSpace.equiv (Fin r) ℝ).symm (B *ᵥ v.ofLp)) i‖ ^ 2 =
        ∑ i : Fin r, ‖((EuclideanSpace.equiv (Fin (2 * r)) ℝ).symm
          (blockOffDiag B *ᵥ x.ofLp)) (e2r r (Sum.inr i))‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ‖(B *ᵥ v.ofLp) i‖ ^ 2 = ‖(blockOffDiag B *ᵥ x.ofLp) (e2r r (Sum.inr i))‖ ^ 2
        rw [hmv_inr, hx_inl]
    rw [hge]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg ‖((EuclideanSpace.equiv (Fin (2 * r)) ℝ).symm
        (blockOffDiag B *ᵥ x.ofLp)) (e2r r (Sum.inl i))‖]

private lemma marGaussianSampleLaw_padEmb {m p : ℕ} (hmp : m ≤ p) (n : ℕ) {δ : Fin p → ℝ}
    (hδ : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) :
    marGaussianSampleLaw n δ (padEmb m p * M * (padEmb m p)ᵀ) =
      (marGaussianSampleLaw n (fun k : Fin m ↦ δ ⟨k.1, by omega⟩) M).map
        (fun Y i ↦ (padEmb m p).toEuclideanLin (Y i)) := by
  let L := padEmb m p
  let fL : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) := L.toEuclideanLin
  have hfL_meas : Measurable fL :=
    (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable
  let δ₁ : Fin m → ℝ := fun k ↦ δ ⟨k.1, by omega⟩
  have hsingle : marGaussianLaw δ (L * M * Lᵀ) = (marGaussianLaw δ₁ M).map fL := by
    have hgauss : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) M).map fL =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) (L * M * Lᵀ) := by
      simpa [fL] using TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin m)) hM L 0
    let res : (Fin p → Bool) → (Fin m → Bool) := fun b k ↦ b ⟨k.1, by omega⟩
    have hmask_map : (maskLaw δ).map res = maskLaw δ₁ := by
      rw [maskLaw_eq_pi hδ, maskLaw_eq_pi (fun k ↦ hδ ⟨k.1, by omega⟩)]
      refine (Measure.pi_eq fun s _ ↦ ?_).symm
      rw [Measure.map_apply (measurable_of_finite res) (MeasurableSet.univ_pi fun _ ↦
        MeasurableSet.of_discrete)]
      rw [show res ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : Fin p ↦
            if hj : j.1 < m then s ⟨j.1, hj⟩ else Set.univ) by
        ext b; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, res]
        refine ⟨fun h j ↦ by split_ifs with hj <;> [exact h ⟨j.1, hj⟩; trivial],
          fun h k ↦ by simpa [k.isLt] using h ⟨k.1, by omega⟩⟩, Measure.pi_pi]
      let fSum : Fin m ⊕ Fin (p - m) ≃ Fin p :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmp))
      rw [← Fintype.prod_equiv fSum _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
      have htail : ∏ k : Fin (p - m),
          bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (δ (fSum (Sum.inr k))))
            (if hj : (fSum (Sum.inr k)).1 < m then s ⟨(fSum (Sum.inr k)).1, hj⟩ else Set.univ) =
          1 := Finset.prod_eq_one fun k _ ↦ by
        have hk : ¬ (fSum (Sum.inr k)).1 < m := by simp [fSum, finSumFinEquiv]
        simp [hk]
      rw [htail, mul_one]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : fSum (Sum.inl k) = ⟨k.1, by omega⟩ := by ext; simp [fSum, finSumFinEquiv]
      simp [hk, k.isLt]
    have hfL_apply (x : EuclideanSpace ℝ (Fin m)) (j : Fin p) :
        fL x j = if hj : j.1 < m then x ⟨j.1, hj⟩ else 0 := by
      change (L *ᵥ x.ofLp) j = _; rw [Matrix.mulVec, dotProduct]
      by_cases hj : j.1 < m
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨j.1, hj⟩ : Fin m)
            (fun k _ hk ↦ by simp [L, padEmb, show j.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [L, padEmb]
      · simp only [hj, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ ↦ by
          have : j.1 ≠ k.1 := by omega
          simp [L, padEmb, this]
    have : IsProbabilityMeasure (maskLaw δ) := isProbabilityMeasure_maskLaw hδ
    rw [marGaussianLaw_eq_map_maskLaw, marGaussianLaw_eq_map_maskLaw, ← hgauss, ← hmask_map,
      Measure.map_map hfL_meas measurable_maskVec_pair]
    conv_lhs => rw [← Measure.map_id (μ := maskLaw δ)]
    conv_rhs => rw [← Measure.map_id (μ := multivariateGaussian 0 M)]
    rw [Measure.map_prod_map (maskLaw δ) (multivariateGaussian 0 M) measurable_id hfL_meas,
      Measure.map_map measurable_maskVec_pair (measurable_id.prodMap hfL_meas),
      Measure.map_prod_map (maskLaw δ) (multivariateGaussian 0 M) (measurable_of_finite res)
        measurable_id,
      Measure.map_map (hfL_meas.comp measurable_maskVec_pair)
        ((measurable_of_finite res).prodMap measurable_id)]
    congr 1; ext ⟨b, x⟩ j
    simp only [Function.comp_apply, Prod.map_apply, id_eq, maskVec_apply, hfL_apply, res]
    by_cases hj : j.1 < m
    · cases hbj : b ⟨j.1, by omega⟩ <;> simp [hj, hbj]
    · simp [hj]
  have : IsProbabilityMeasure (marGaussianLaw δ₁ M) :=
    isProbabilityMeasure_marGaussianLaw (fun _ ↦ hδ _) M
  rw [marGaussianSampleLaw_def, marGaussianSampleLaw_def, hsingle,
    ← Measure.pi_map_pi fun _ : Fin n ↦ hfL_meas.aemeasurable]

private lemma sub_log_one_add_le_two_mul_sq {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    x - Real.log (1 + x) ≤ 2 * x ^ 2 := by
  have h1x : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x); rw [Real.log_inv] at hlog
  have hfrac : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by field_simp [h1x.ne']; ring
  have hle : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ h1x]; nlinarith [sq_nonneg x]
  linarith

private lemma kl_zero_diag_perturbation_le {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0) (hnorm : ‖A‖ ≤ 1 / 2) :
    2⁻¹ * (Real.log ((1 : Matrix m m ℝ).det / (1 + A).det) - (Fintype.card m : ℝ) +
      ((1 : Matrix m m ℝ)⁻¹ * (1 + A)).trace) ≤ ∑ i : m, ∑ j : m, (A i j) ^ 2 := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ); set μ : m → ℝ := hA.eigenvalues
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal μ * star U := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hμ_bd : ∀ i : m, -(1 / 2 : ℝ) ≤ μ i := fun i ↦ by
    have hv := A.l2_opNorm_mulVec (hA.eigenvectorBasis i)
    have heig : (EuclideanSpace.equiv m ℝ).symm (A *ᵥ (hA.eigenvectorBasis i).ofLp) =
        μ i • hA.eigenvectorBasis i := by ext j; exact congrFun (hA.mulVec_eigenvectorBasis i) j
    simp only [heig, norm_smul, Real.norm_eq_abs, hA.eigenvectorBasis.orthonormal.1 i,
      mul_one] at hv
    linarith [(abs_le.mp (hv.trans hnorm)).1]
  have hdet_eq : (1 + A).det = ∏ i : m, (1 + μ i) := by
    have h1A : 1 + A = U * Matrix.diagonal (fun i : m ↦ 1 + μ i) * star U := by
      conv_lhs => rw [hspec]
      rw [show Matrix.diagonal (fun i : m ↦ 1 + μ i) = (1 : Matrix m m ℝ) + Matrix.diagonal μ by
          ext i j; by_cases h : i = j <;> simp [h],
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_mul]
    rw [h1A, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  have htr0 : A.trace = 0 := Finset.sum_eq_zero fun i _ ↦ hdiag i
  have hsum_μ : ∑ i : m, μ i = 0 := by
    simpa only [μ, RCLike.ofReal_real_eq_id, id_eq, htr0] using hA.trace_eq_sum_eigenvalues.symm
  have hsum_sq : ∑ i : m, (μ i) ^ 2 = ∑ i : m, ∑ j : m, (A i j) ^ 2 := by
    have hAA : (A * A).trace = ∑ i : m, (μ i) ^ 2 := by
      conv_lhs => rw [hspec]
      calc (U * Matrix.diagonal μ * star U * (U * Matrix.diagonal μ * star U)).trace
          = (U * (Matrix.diagonal μ * (star U * U) * Matrix.diagonal μ) * star U).trace := by
              simp only [Matrix.mul_assoc]
        _ = (star U * (U * (Matrix.diagonal μ * Matrix.diagonal μ))).trace := by
            rw [hU_mul', Matrix.mul_one, Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun i : m ↦ (μ i) ^ 2)).trace := by
            rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            congr 1; congr 1; ext i; exact (sq (μ i)).symm
        _ = ∑ i : m, (μ i) ^ 2 := Matrix.trace_diagonal _
    rw [← hAA, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show A j i = A i j from congrFun (congrFun hA.eq i) j, sq]
  have hinv1 : (1 : Matrix m m ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [Matrix.det_one, hinv1, Matrix.one_mul, Matrix.trace_add, Matrix.trace_one, htr0, add_zero,
    sub_add_cancel, one_div, Real.log_inv, hdet_eq,
    Real.log_prod fun i _ ↦ (by linarith [hμ_bd i] : (1 + μ i) ≠ 0),
    show -(∑ i : m, Real.log (1 + μ i)) = ∑ i : m, (μ i - Real.log (1 + μ i)) by
      rw [Finset.sum_sub_distrib, hsum_μ, zero_sub], ← hsum_sq]
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    sub_log_one_add_le_two_mul_sq (hμ_bd i)
  rw [← Finset.mul_sum] at hle; linarith

private lemma posDef_one_add_of_l2OpNorm_le_half {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) (hEnorm : ‖E‖ ≤ 1 / 2) : (1 + E).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_one.add hE) fun v hv ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
  have hcs : |v ⬝ᵥ E *ᵥ v| ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    rw [show v ⬝ᵥ E *ᵥ v = ⟪x, (EuclideanSpace.equiv (Fin n) ℝ).symm (E *ᵥ x.ofLp)⟫ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, x, mul_comm]; rfl]
    calc |⟪x, (EuclideanSpace.equiv (Fin n) ℝ).symm (E *ᵥ x.ofLp)⟫|
        ≤ ‖x‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (E *ᵥ x.ofLp)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖E‖ * ‖x‖) := mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec x) (norm_nonneg x)
      _ ≤ ‖x‖ * ((1 / 2 : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEnorm (norm_nonneg x))
            (norm_nonneg x)
      _ = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by ring
  rw [show star v ⬝ᵥ (1 + E) *ᵥ v = ‖x‖ ^ 2 + v ⬝ᵥ E *ᵥ v by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, star_trivial,
      EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [x, Real.norm_eq_abs, sq]]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hx_ne), (abs_le.mp hcs).1]

private noncomputable def cMAR : ℝ := √(Real.log 2 / 4) / (576 * √2 * √(Real.exp 1))

private lemma cMAR_pos : 0 < cMAR := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two; dsimp only [cMAR]; positivity

private lemma mar_minimax_opNorm_lower_bound_aux {p n rBar : ℕ} (hrBar : 2 ≤ rBar)
    (hrBar_p : rBar ≤ p) (hn : 1 ≤ n) {δ : Fin p → ℝ} {δ_max : ℝ}
    (hδ : ∀ j, δ j ∈ Set.Ioc (0 : ℝ) 1) (hδm_pos : 0 < δ_max) (hδ_le : ∀ j, δ j ≤ δ_max)
    (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ)
    (hShat : Measurable Shat) :
    ∃ S ∈ psdEffectiveRankClass p rBar,
      S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ ‖S‖ ≤ 3 / 2 ∧
      (4 / 9 : ℝ) * (rBar : ℝ) ≤ effectiveRank S ∧ 1 ≤ effectiveRank S ∧
      (1 / 2 : ℝ) ≤ (marGaussianSampleLaw n δ S).real
        {Y | cMAR * ‖S‖ * min 1 ((1 / δ_max) * √(effectiveRank S / (n : ℝ))) ≤ ‖Shat Y - S‖} := by
  classical
  set r : ℕ := rBar / 2
  have hr1 : 1 ≤ r := by omega
  have h2rp : 2 * r ≤ p := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set c₀ : ℝ := √(Real.log 2 / 4); have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hc₀_le : c₀ ≤ 1 / 2 := le_of_sq_le_sq
    (by rw [Real.sq_sqrt (by positivity)]; linarith [Real.log_two_lt_d9]) (by norm_num)
  set s : ℝ := √(r : ℝ) / (192 * √(Real.exp 1))
  obtain ⟨BSet, h0B, hB_op, hB_sep, hB_card⟩ := Matrix.exists_finset_l2OpNorm_ball_packing
    (m := r) (r := r) hr1 le_rfl (R := 1) (s := s) zero_lt_one (by positivity)
  rw [show 1 * √(r : ℝ) / (12 * √(Real.exp 1) * s) = 16 by
    dsimp only [s]; field_simp [(Real.sqrt_pos.mpr hr_pos).ne',
      (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']; ring] at hB_card
  obtain ⟨hB_ge2, hhalf_le⟩ := fano_half_of_half_sixteen_pow (Nat.mul_pos hr1 hr1) hB_card
  set η : ℝ := min (1 / 2 : ℝ) ((c₀ / δ_max) * √((r : ℝ) / (n : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  let L := padEmb (2 * r) p; have hLL : Lᵀ * L = 1 := padEmb_transpose_mul_self h2rp
  let tildeS (B : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
    1 + η • blockOffDiag B
  let S (B : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin p) (Fin p) ℝ := L * tildeS B * Lᵀ
  have hE_norm : ∀ B ∈ BSet, ‖η • blockOffDiag B‖ ≤ 1 / 2 := fun B hB ↦ by
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le, l2_opNorm_blockOffDiag]; nlinarith [hB_op B hB]
  have htilde_pd : ∀ B ∈ BSet, (tildeS B).PosDef := fun B hB ↦
    posDef_one_add_of_l2OpNorm_le_half
      (Matrix.isHermitian_iff_isSymm.mpr ((blockOffDiag_isSymm B).smul η)) (hE_norm B hB)
  have hS_norm_ge1 : ∀ B ∈ BSet, 1 ≤ ‖S B‖ := fun B _ ↦ by
    rw [l2_opNorm_mul_transpose_le hLL]
    simpa [tildeS, blockOffDiag_diag] using
      Matrix.norm_apply_le_l2_opNorm (tildeS B) ⟨0, by omega⟩ ⟨0, by omega⟩
  have hS_norm_le : ∀ B ∈ BSet, ‖S B‖ ≤ 3 / 2 := fun B hB ↦ by
    rw [l2_opNorm_mul_transpose_le hLL]
    have h1 : ‖(1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    exact (norm_add_le _ _).trans (by linarith [h1, hE_norm B hB])
  have hS_tr : ∀ B, (S B).trace = 2 * (r : ℝ) := fun B ↦ by
    have htr0 : (blockOffDiag B).trace = 0 := Finset.sum_eq_zero fun i _ ↦ blockOffDiag_diag B i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hLL, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul, htr0, mul_zero, add_zero]
    push_cast; ring
  let δ' : Fin (2 * r) → ℝ := fun k ↦ δ ⟨k.1, by omega⟩
  have hδ_icc : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hδ j).1.le, (hδ j).2⟩
  set KL_bd : ℝ := (1 / 2 : ℝ) * ((r * r : ℕ) : ℝ) * Real.log 2
  have hkl : ∀ B ∈ BSet,
      klDiv (marGaussianSampleLaw n δ (S B)) (marGaussianSampleLaw n δ (S 0)) ≤
        ENNReal.ofReal KL_bd := fun B hB ↦ by
    rw [marGaussianSampleLaw_padEmb h2rp n hδ_icc (htilde_pd B hB).posSemidef,
      marGaussianSampleLaw_padEmb h2rp n hδ_icc (htilde_pd 0 h0B).posSemidef]
    have _ : IsProbabilityMeasure (marGaussianSampleLaw n δ' (tildeS B)) :=
      isProbabilityMeasure_marGaussianSampleLaw n (fun k ↦ hδ_icc ⟨k.1, by omega⟩) (tildeS B)
    have _ : IsProbabilityMeasure (marGaussianSampleLaw n δ' (tildeS 0)) :=
      isProbabilityMeasure_marGaussianSampleLaw n (fun k ↦ hδ_icc ⟨k.1, by omega⟩) (tildeS 0)
    refine (klDiv_map_le _ _ (Measurable.of_eval fun i ↦
      (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable.comp
        (measurable_pi_apply i))).trans ?_
    refine (klDiv_marGaussianSampleLaw_le n (fun k ↦ hδ_icc ⟨k.1, by omega⟩)
      (htilde_pd B hB) (htilde_pd 0 h0B)).trans (ENNReal.ofReal_le_ofReal ?_)
    let sub (M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ) (b : Fin (2 * r) → Bool) :=
      M.submatrix (fun i : maskFinset b ↦ (i : Fin (2 * r)))
        (fun i : maskFinset b ↦ (i : Fin (2 * r)))
    have hpt (b : Fin (2 * r) → Bool) :
        2⁻¹ * (Real.log ((sub (tildeS 0) b).det / (sub (tildeS B) b).det) -
          ((maskFinset b).card : ℝ) + ((sub (tildeS 0) b)⁻¹ * sub (tildeS B) b).trace) ≤
        ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
          ((if b i then (1 : ℝ) else 0) * (if b j then 1 else 0)) *
            ((η • blockOffDiag B) i j) ^ 2 := by
      have hsub1 : sub (tildeS 0) b = 1 := by
        have h0 : blockOffDiag (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
          ext i j; simp only [blockOffDiag, Matrix.reindex_apply, Matrix.submatrix_apply,
            Matrix.zero_apply]; cases (e2r r).symm i <;> cases (e2r r).symm j <;> simp
        ext i j; by_cases h : i = j
        · subst h; simp [tildeS, h0, sub]
        · simp [tildeS, h0, sub, h, Subtype.val_injective.ne h]
      have hsubB : sub (tildeS B) b = 1 + sub (η • blockOffDiag B) b := by
        ext i j; by_cases h : i = j
        · subst h; simp [tildeS, sub]
        · simp [tildeS, sub, h, Subtype.val_injective.ne h]
      rw [hsub1, hsubB, ← Fintype.card_coe (maskFinset b)]
      refine (kl_zero_diag_perturbation_le (A := sub (η • blockOffDiag B) b)
        (Matrix.isHermitian_iff_isSymm.mpr (by
          ext i j; rw [Matrix.transpose_apply]; dsimp only [sub]
          simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
          rw [(blockOffDiag_isSymm B).apply (j : Fin (2 * r)) (i : Fin (2 * r))]))
        (fun i ↦ by simp [sub, blockOffDiag_diag])
        ((l2_opNorm_submatrix_coe_le (maskFinset b) _).trans (hE_norm B hB))).trans_eq ?_
      have hrow (i : Fin (2 * r)) :
          ∑ j : maskFinset b, ((η • blockOffDiag B) i (j : Fin (2 * r))) ^ 2 =
          ∑ j : Fin (2 * r), (if b j then (1 : ℝ) else 0) * ((η • blockOffDiag B) i j) ^ 2 := by
        rw [Finset.sum_coe_sort (maskFinset b) (fun j ↦ ((η • blockOffDiag B) i j) ^ 2),
          maskFinset_def, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by cases b j <;> simp
      calc ∑ i : maskFinset b, ∑ j : maskFinset b, (sub (η • blockOffDiag B) b i j) ^ 2
          = ∑ i : maskFinset b, ∑ j : Fin (2 * r),
              (if b j then (1 : ℝ) else 0) * ((η • blockOffDiag B) (i : Fin (2 * r)) j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ hrow (i : Fin (2 * r))
        _ = ∑ i : Fin (2 * r), (if b i then (1 : ℝ) else 0) *
              ∑ j : Fin (2 * r), (if b j then (1 : ℝ) else 0) * ((η • blockOffDiag B) i j) ^ 2 := by
            rw [Finset.sum_coe_sort (maskFinset b)
                (fun i ↦ ∑ j : Fin (2 * r),
                  (if b j then (1 : ℝ) else 0) * ((η • blockOffDiag B) i j) ^ 2),
              maskFinset_def, Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ ↦ by cases b i <;> simp
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hfrob : ∑ i : Fin (2 * r), ∑ j : Fin (2 * r), (blockOffDiag B i j) ^ 2 ≤ 2 * (r : ℝ) := by
      have htr : ∑ i : Fin (2 * r), ∑ j : Fin (2 * r), (blockOffDiag B i j) ^ 2 =
          (blockOffDiag B * blockOffDiag B).trace := by
        rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show blockOffDiag B j i = blockOffDiag B i j from
            congrFun (congrFun (blockOffDiag_isSymm B).eq i) j, sq]
      have hB_sq : (Bᵀ * B).trace = (open scoped Matrix.Norms.Frobenius in ‖B‖ ^ 2) := by
        open scoped Matrix.Norms.Frobenius in
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      have hB_frob : (Bᵀ * B).trace ≤ (r : ℝ) := by
        have hle := (frobenius_le_sqrt_mul_l2OpNorm B).trans
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hB_op B hB) (Real.sqrt_nonneg (r : ℝ)))
        rw [hB_sq]
        have hnn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖B‖) := by
          open scoped Matrix.Norms.Frobenius in exact norm_nonneg B
        exact (pow_le_pow_left₀ hnn hle 2).trans_eq (Real.sq_sqrt hr_pos.le)
      linarith [blockOffDiag_sq_trace B]
    have hexp_sum : ∑ b : Fin (2 * r) → Bool, maskWeight δ' b *
        (∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
          ((if b i then (1 : ℝ) else 0) * (if b j then 1 else 0)) *
            ((η • blockOffDiag B) i j) ^ 2) ≤ 2 * η ^ 2 * δ_max ^ 2 * (r : ℝ) := by
      have hswap : ∑ b : Fin (2 * r) → Bool, maskWeight δ' b *
          (∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
            ((if b i then (1 : ℝ) else 0) * (if b j then 1 else 0)) *
              ((η • blockOffDiag B) i j) ^ 2) =
          ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
            (if i = j then 0 else δ' i * δ' j * ((η • blockOffDiag B) i j) ^ 2) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [blockOffDiag_diag]
        · simp only [hij, ↓reduceIte]
          rw [show (∑ b : Fin (2 * r) → Bool, maskWeight δ' b *
                (((if b i then (1 : ℝ) else 0) * (if b j then 1 else 0)) *
                  ((η • blockOffDiag B) i j) ^ 2)) =
              (∑ b : Fin (2 * r) → Bool, maskWeight δ' b *
                ((if b i then (1 : ℝ) else 0) * (if b j then 1 else 0))) *
                ((η • blockOffDiag B) i j) ^ 2 by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring,
            sum_maskWeight_indicator_mul δ' hij]
      rw [hswap]
      calc _ ≤ ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
              δ_max ^ 2 * (η ^ 2 * (blockOffDiag B i j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              split_ifs
              · positivity
              · rw [Matrix.smul_apply, smul_eq_mul, mul_pow]
                have hdd : δ' i * δ' j ≤ δ_max ^ 2 := by
                  rw [sq]; exact mul_le_mul (hδ_le _) (hδ_le _) (hδ _).1.le hδm_pos.le
                exact mul_le_mul_of_nonneg_right hdd (by positivity)
        _ = δ_max ^ 2 * η ^ 2 *
              ∑ i : Fin (2 * r), ∑ j : Fin (2 * r), (blockOffDiag B i j) ^ 2 := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ ≤ δ_max ^ 2 * η ^ 2 * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hfrob (by positivity)
        _ = 2 * η ^ 2 * δ_max ^ 2 * (r : ℝ) := by ring
    have hη_sq : η ^ 2 ≤ (c₀ ^ 2 / δ_max ^ 2) * ((r : ℝ) / (n : ℝ)) := by
      have hmin : η ≤ (c₀ / δ_max) * √((r : ℝ) / (n : ℝ)) := min_le_right _ _
      have hle := pow_le_pow_left₀ hη_pos.le hmin 2
      rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg hr_pos.le hn_pos.le)] at hle
      exact hle
    calc (n : ℝ) * _ ≤ (n : ℝ) * (2 * η ^ 2 * δ_max ^ 2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left (hpt b) (maskWeight_nonneg (fun _ ↦ hδ_icc _) b)).trans
            hexp_sum) hn_pos.le
      _ ≤ (n : ℝ) * (2 * ((c₀ ^ 2 / δ_max ^ 2) * ((r : ℝ) / (n : ℝ))) * δ_max ^ 2 * (r : ℝ)) := by
          gcongr
      _ = 2 * c₀ ^ 2 * ((r * r : ℕ) : ℝ) := by
          push_cast; field_simp [hn_pos.ne', hδm_pos.ne']
      _ = KL_bd := by dsimp only [KL_bd, c₀]; rw [Real.sq_sqrt (by positivity)]; ring
  set sep : ℝ := η / (192 * √(Real.exp 1))
  let A (B : Matrix (Fin r) (Fin r) ℝ) : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {Y | ‖Shat Y - S B‖ < sep / 2}
  have hA_meas : ∀ B ∈ BSet, MeasurableSet (A B) := fun B _ ↦
    measurableSet_lt ((measurable_l2_opNorm_sub (S B)).comp hShat) measurable_const
  have hA_disj : (BSet : Set (Matrix (Fin r) (Fin r) ℝ)).PairwiseDisjoint A := by
    intro B hB B' hB' hne; rw [Function.onFun, Set.disjoint_left]; intro Y hYB hYB'
    have hsep_op : 1 / (192 * √(Real.exp 1)) < ‖B - B'‖ := lt_of_mul_lt_mul_right
      (by simpa [s, div_eq_mul_inv, mul_comm, mul_left_comm] using
        (hB_sep B hB B' hB' hne).trans_le (frobenius_le_sqrt_mul_l2OpNorm (B - B')))
      (Real.sqrt_nonneg _)
    have hdist : sep < ‖S B - S B'‖ := by
      have hbod : blockOffDiag B - blockOffDiag B' = blockOffDiag (B - B') := by
        ext i j; simp only [Matrix.sub_apply, blockOffDiag, Matrix.reindex_apply,
          Matrix.submatrix_apply]
        cases (e2r r).symm i <;> cases (e2r r).symm j <;> simp
      have hsub : S B - S B' = L * (η • blockOffDiag (B - B')) * Lᵀ := by
        dsimp only [S, tildeS]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub, hbod]
      rw [hsub, l2_opNorm_mul_transpose_le hLL, norm_smul, Real.norm_of_nonneg hη_pos.le,
        l2_opNorm_blockOffDiag]
      exact (by dsimp only [sep]; ring : sep = η * (1 / (192 * √(Real.exp 1)))).trans_lt
        (mul_lt_mul_of_pos_left hsep_op hη_pos)
    have htri : ‖S B - S B'‖ ≤ ‖Shat Y - S B‖ + ‖Shat Y - S B'‖ := by
      rw [show S B - S B' = -(Shat Y - S B) + (Shat Y - S B') by abel]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    have h1 : ‖Shat Y - S B‖ < sep / 2 := hYB; have h2 : ‖Shat Y - S B'‖ < sep / 2 := hYB'
    linarith
  have hμ_prob : ∀ B ∈ BSet, IsProbabilityMeasure (marGaussianSampleLaw n δ (S B)) :=
    fun B _ ↦ isProbabilityMeasure_marGaussianSampleLaw n hδ_icc (S B)
  have _ : IsProbabilityMeasure (marGaussianSampleLaw n δ (S 0)) := hμ_prob 0 h0B
  obtain ⟨B, hBU, hprob⟩ := fano_exists_max_prob_ge hB_ge2 hμ_prob
    (marGaussianSampleLaw n δ (S 0)) (by positivity : 0 ≤ KL_bd) hkl hA_disj hA_meas
  have hSB_psd : (S B).PosSemidef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (htilde_pd B hBU).posSemidef.mul_mul_conjTranspose_same L
  have hSB_n1 : 1 ≤ ‖S B‖ := hS_norm_ge1 B hBU; have hSB_n2 : ‖S B‖ ≤ 3 / 2 := hS_norm_le B hBU
  have hSB_ne0 : S B ≠ 0 := norm_pos_iff.mp (by linarith)
  have her_val : effectiveRank (S B) = 2 * (r : ℝ) / ‖S B‖ := by
    rw [effectiveRank_eq_intrinsicDim, Matrix.intrinsicDim_def, hS_tr B]
  have her_le_2r : effectiveRank (S B) ≤ 2 * (r : ℝ) := by
    rw [her_val]; exact div_le_self (by positivity) hSB_n1
  have her_ge : (4 / 9 : ℝ) * (rBar : ℝ) ≤ effectiveRank (S B) := by
    have hrBar_le3r : (rBar : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast (by omega : rBar ≤ 3 * r)
    rw [her_val, le_div_iff₀ (by linarith : 0 < ‖S B‖)]; nlinarith
  have her_ge1 : 1 ≤ effectiveRank (S B) := by
    rw [effectiveRank_eq_intrinsicDim]; exact hSB_psd.one_le_intrinsicDim_of_ne_zero hSB_ne0
  have hthresh_le : cMAR * ‖S B‖ * min 1 ((1 / δ_max) * √(effectiveRank (S B) / (n : ℝ))) ≤
      sep / 2 := by
    have hmin_le : min 1 ((1 / δ_max) * √(effectiveRank (S B) / (n : ℝ))) ≤ (√2 / c₀) * η := by
      refine (min_le_min_left 1 (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right her_le_2r hn_pos.le))
        (by positivity))).trans ?_
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min ?_ (le_of_eq ?_)
      · rw [div_mul_eq_mul_div, one_le_div hc₀_pos]
        nlinarith [show (1 : ℝ) ≤ √2 by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num]
      · rw [show 2 * (r : ℝ) / (n : ℝ) = 2 * ((r : ℝ) / (n : ℝ)) by ring,
          Real.sqrt_mul zero_le_two]
        field_simp [hc₀_pos.ne', hδm_pos.ne']
    calc cMAR * ‖S B‖ * min 1 ((1 / δ_max) * √(effectiveRank (S B) / (n : ℝ)))
        ≤ cMAR * (3 / 2) * ((√2 / c₀) * η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSB_n2 cMAR_pos.le) hmin_le
            (le_min zero_le_one (by positivity)) (mul_nonneg cMAR_pos.le (by norm_num))
      _ = sep / 2 := by
          dsimp only [cMAR, sep, c₀]
          field_simp [hc₀_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
            (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
          ring
  have _ : IsProbabilityMeasure (marGaussianSampleLaw n δ (S B)) := hμ_prob B hBU
  refine ⟨S B, mem_psdEffectiveRankClass.mpr
      ⟨hSB_psd, her_le_2r.trans (by exact_mod_cast (by omega : 2 * r ≤ rBar))⟩,
    hSB_ne0, hSB_n1, hSB_n2, her_ge, her_ge1, (hhalf_le.trans hprob).trans
      (measureReal_mono fun Y hY ↦ hthresh_le.trans (not_lt.mp hY))⟩

/-- **Theorem 2(ii) (`\label{thm:MAR}`, `\eqref{eq:under_hetero}`, sharp capped form)**:
there exist absolute constants `C > 0` and `β ∈ (0, 1)` such that for all `2 ≤ rBar ≤ p`, `1 ≤ n`,
heterogeneous observation probabilities `δ j ∈ (0, 1]` with `δ j ≤ δ_max` (`0 < δ_max`), and every
measurable estimator `Shat`, some nonzero `S ∈ psdEffectiveRankClass p rBar` satisfies
`β ≤ (marGaussianSampleLaw n δ S).real
  {Y | C * ‖S‖ * min 1 ((1 / δ_max) * √(effectiveRank S / n)) ≤ ‖Shat Y - S‖}`. -/
theorem mar_minimax_opNorm_lower_bound :
    ∃ C β : ℝ, 0 < C ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p n rBar : ℕ}, 2 ≤ rBar → rBar ≤ p → 1 ≤ n →
        ∀ {δ : Fin p → ℝ} {δ_max : ℝ},
          (∀ j, δ j ∈ Set.Ioc (0 : ℝ) 1) → 0 < δ_max → (∀ j, δ j ≤ δ_max) →
        ∀ (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
          Measurable Shat →
          ∃ S ∈ psdEffectiveRankClass p rBar,
            S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ 1 ≤ effectiveRank S ∧
            β ≤ (marGaussianSampleLaw n δ S).real
              {Y | C * ‖S‖ * min 1 ((1 / δ_max) * √(effectiveRank S / (n : ℝ))) ≤
                ‖Shat Y - S‖} := by
  refine ⟨cMAR, 1 / 2, cMAR_pos, ⟨by norm_num, by norm_num⟩,
    fun {p n rBar} hrBar hrBar_p hn {δ δ_max} hδ hδm hδle Shat hShat ↦ ?_⟩
  obtain ⟨S, hS, hne0, hn1, _, _, her1, hprob⟩ :=
    mar_minimax_opNorm_lower_bound_aux hrBar hrBar_p hn hδ hδm hδle Shat hShat
  exact ⟨S, hS, hne0, hn1, her1, hprob⟩

/-- **Theorem 2(ii) (uncapped sample-regime corollary)**: when `(rBar : ℝ) ≤ δ_max ^ 2 * n`, the
cap `min 1 (...)` simplifies to `C * (‖S‖ / δ_max) * √(effectiveRank S / n)`. -/
theorem mar_minimax_opNorm_lower_bound_of_le_mul_n :
    ∃ C β : ℝ, 0 < C ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p n rBar : ℕ}, 2 ≤ rBar → rBar ≤ p → 1 ≤ n →
        ∀ {δ : Fin p → ℝ} {δ_max : ℝ},
          (∀ j, δ j ∈ Set.Ioc (0 : ℝ) 1) → 0 < δ_max → (∀ j, δ j ≤ δ_max) →
          (rBar : ℝ) ≤ δ_max ^ 2 * (n : ℝ) →
        ∀ (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
          Measurable Shat →
          ∃ S ∈ psdEffectiveRankClass p rBar,
            S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ 1 ≤ effectiveRank S ∧
            β ≤ (marGaussianSampleLaw n δ S).real
              {Y | C * (‖S‖ / δ_max) * √(effectiveRank S / (n : ℝ)) ≤ ‖Shat Y - S‖} := by
  obtain ⟨C, β, hC, hβ, hmar⟩ := mar_minimax_opNorm_lower_bound
  refine ⟨C, β, hC, hβ, fun {p n rBar} hrBar hrBar_p hn {δ δ_max} hδ hδm hδle hcap Shat hShat ↦ ?_⟩
  obtain ⟨S, hS, hne0, hn1, her1, hprob⟩ := hmar hrBar hrBar_p hn hδ hδm hδle Shat hShat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle1 : (1 / δ_max) * √(effectiveRank S / (n : ℝ)) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hδm, mul_one, Real.sqrt_le_left hδm.le, div_le_iff₀ hn_pos]
    exact (mem_psdEffectiveRankClass.mp hS).2.trans hcap
  refine ⟨S, hS, hne0, hn1, her1, ?_⟩
  simpa only [min_eq_right hle1, show C * ‖S‖ * ((1 / δ_max) * √(effectiveRank S / (n : ℝ))) =
    C * (‖S‖ / δ_max) * √(effectiveRank S / (n : ℝ)) by ring] using hprob

/-- **Theorem 1 (`\label{th:lower}`, sharp capped form)**: specialization of
`mar_minimax_opNorm_lower_bound` to homogeneous MCAR missingness `δ ∈ (0, 1]`. -/
theorem mcar_minimax_opNorm_lower_bound :
    ∃ C β : ℝ, 0 < C ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p n rBar : ℕ}, 2 ≤ rBar → rBar ≤ p → 1 ≤ n →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 →
        ∀ (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
          Measurable Shat →
          ∃ S ∈ psdEffectiveRankClass p rBar,
            S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ 1 ≤ effectiveRank S ∧
            β ≤ (mcarGaussianSampleLaw n δ S).real
              {Y | C * ‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))) ≤ ‖Shat Y - S‖} := by
  obtain ⟨C, β, hC, hβ, hmar⟩ := mar_minimax_opNorm_lower_bound
  refine ⟨C, β, hC, hβ, fun {p n rBar} hrBar hrBar_p hn {δ} hδ Shat hShat ↦ ?_⟩
  simpa only [mcarGaussianSampleLaw_def] using
    hmar hrBar hrBar_p hn (fun _ ↦ hδ) hδ.1 (fun _ ↦ le_rfl) Shat hShat

/-- **Theorem 1 (`\label{th:lower}`, uncapped sample-regime corollary)**: specialization of
`mar_minimax_opNorm_lower_bound_of_le_mul_n` to homogeneous MCAR missingness `δ ∈ (0, 1]` when
`(rBar : ℝ) ≤ δ ^ 2 * n`. -/
theorem mcar_minimax_opNorm_lower_bound_of_le_mul_n :
    ∃ C β : ℝ, 0 < C ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p n rBar : ℕ}, 2 ≤ rBar → rBar ≤ p → 1 ≤ n →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 → (rBar : ℝ) ≤ δ ^ 2 * (n : ℝ) →
        ∀ (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
          Measurable Shat →
          ∃ S ∈ psdEffectiveRankClass p rBar,
            S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ 1 ≤ effectiveRank S ∧
            β ≤ (mcarGaussianSampleLaw n δ S).real
              {Y | C * (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) ≤ ‖Shat Y - S‖} := by
  obtain ⟨C, β, hC, hβ, hmar⟩ := mar_minimax_opNorm_lower_bound_of_le_mul_n
  refine ⟨C, β, hC, hβ, fun {p n rBar} hrBar hrBar_p hn {δ} hδ hcap Shat hShat ↦ ?_⟩
  simpa only [mcarGaussianSampleLaw_def] using
    hmar hrBar hrBar_p hn (fun _ ↦ hδ) hδ.1 (fun _ ↦ le_rfl) hcap Shat hShat

end MAROperatorNormLowerBound

/-! ### Section 3: Vector-level cell-wise contamination and Theorem 3 -/

section CellwiseContaminationLowerBound

private def contaminatedObsMap {p : ℕ}
    (w : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ w.1 j * w.2.2.1 j + (1 - w.1 j) * w.2.1 j * w.2.2.2 j

private lemma measurable_contaminatedObsMap {p : ℕ} :
    Measurable (contaminatedObsMap (p := p)) := by
  refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp <| Measurable.of_eval fun j ↦ ?_
  have hd : Measurable fun w : (Fin p → ℝ) × (Fin p → ℝ) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ w.1 j :=
    (measurable_pi_apply j).comp measurable_fst
  have he : Measurable fun w : (Fin p → ℝ) × (Fin p → ℝ) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ w.2.1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hX : Measurable fun w : (Fin p → ℝ) × (Fin p → ℝ) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ w.2.2.1 j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hξ : Measurable fun w : (Fin p → ℝ) × (Fin p → ℝ) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ w.2.2.2 j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (hd.mul hX).add (((measurable_const.sub hd).mul he).mul hξ)

/-- Vector-level law on `EuclideanSpace ℝ (Fin p)` under the cell-wise contamination model
`\label{eqn:contaminated}` (`Y_j = d_j * X_j + (1 - d_j) * e_j * ξ_j`) for observation
probability `δ`, contamination probability `ε`, arbitrary signal vector law `P_vec`, and
arbitrary contamination vector law `Q_vec` (with `δ, ε` projected to `[0, 1]` via `Set.projIcc`). -/
def cellwiseContaminatedVecLaw {p : ℕ} (δ ε : ℝ)
    (P_vec Q_vec : Measure (EuclideanSpace ℝ (Fin p))) : Measure (EuclideanSpace ℝ (Fin p)) :=
  ((Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one δ)).prod
    ((Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one ε)).prod
      (P_vec.prod Q_vec))).map
    (fun w : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      WithLp.toLp 2 fun j ↦ w.1 j * w.2.2.1 j + (1 - w.1 j) * w.2.1 j * w.2.2.2 j)

/-- Definitional unfolding of `cellwiseContaminatedVecLaw`. -/
theorem cellwiseContaminatedVecLaw_def {p : ℕ} (δ ε : ℝ)
    (P_vec Q_vec : Measure (EuclideanSpace ℝ (Fin p))) :
    cellwiseContaminatedVecLaw δ ε P_vec Q_vec =
      ((Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one δ)).prod
        ((Measure.pi fun _ : Fin p ↦
            bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one ε)).prod
          (P_vec.prod Q_vec))).map
        (fun w : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
          WithLp.toLp 2 fun j ↦ w.1 j * w.2.2.1 j + (1 - w.1 j) * w.2.1 j * w.2.2.2 j) := by
  rfl

/-- For probability measures `P_vec, Q_vec` on `EuclideanSpace ℝ (Fin p)`, the vector-level
cell-wise contaminated law `cellwiseContaminatedVecLaw δ ε P_vec Q_vec` is a probability
measure. -/
theorem isProbabilityMeasure_cellwiseContaminatedVecLaw {p : ℕ} (δ ε : ℝ)
    (P_vec Q_vec : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure P_vec] [IsProbabilityMeasure Q_vec] :
    IsProbabilityMeasure (cellwiseContaminatedVecLaw δ ε P_vec Q_vec) :=
  (Measure.isProbabilityMeasure_map_iff measurable_contaminatedObsMap.aemeasurable).mpr
    inferInstance

/-- When the contamination vector is identically zero (`Q_vec = Measure.dirac 0`), the vector-level
cell-wise contaminated law of a centered Gaussian `multivariateGaussian 0 S` equals the MCAR
missing-values law `marGaussianLaw (fun _ ↦ δ) S`. -/
theorem cellwiseContaminatedVecLaw_dirac_zero {p : ℕ} {δ ε : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (S : Matrix (Fin p) (Fin p) ℝ) :
    cellwiseContaminatedVecLaw δ ε
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S) (Measure.dirac 0) =
      marGaussianLaw (fun _ ↦ δ) S := by
  let δI : I := Set.projIcc 0 1 zero_le_one δ; let εI : I := Set.projIcc 0 1 zero_le_one ε
  let μd : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 δI
  let μe : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 εI
  let P : Measure (EuclideanSpace ℝ (Fin p)) := multivariateGaussian 0 S
  let b2r : Bool → ℝ := fun t ↦ if t then 1 else 0
  have hber_map : (bernoulliMeasure true false δI).map b2r = bernoulliMeasure (1 : ℝ) 0 δI := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_of_finite b2r) hs, bernoulliMeasure_def, bernoulliMeasure_def]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;>
      simp [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        b2r, h1, h0]
  have hμd_eq : μd = (maskLaw (fun _ : Fin p ↦ δ)).map (fun b j ↦ b2r (b j)) := by
    rw [maskLaw_eq_pi (fun _ ↦ hδ),
      Measure.pi_map_pi fun _ ↦ (measurable_of_finite b2r).aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ hber_map.symm)
  let g : (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun q ↦ WithLp.toLp 2 fun j ↦ q.1 j * q.2 j
  have hg_meas : Measurable g := (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp <|
    Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp measurable_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_snd)
  let proj : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) →
      (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) := Prod.map id (Prod.fst ∘ Prod.snd)
  have hproj_meas : Measurable proj := measurable_id.prodMap (measurable_fst.comp measurable_snd)
  have hae : contaminatedObsMap =ᵐ[μd.prod (μe.prod (P.prod (Measure.dirac 0)))] (g ∘ proj) := by
    have hmp_last : MeasurePreserving
        (fun w : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
          w.2.2.2)
        (μd.prod (μe.prod (P.prod (Measure.dirac 0)))) (Measure.dirac 0) :=
      (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd).comp
        MeasureTheory.measurePreserving_snd
    filter_upwards [hmp_last.quasiMeasurePreserving.ae (ae_dirac_iff (measurableSet_singleton 0)
      |>.mpr rfl)] with w hw
    ext j; simp [contaminatedObsMap, g, proj, show w.2.2.2 = 0 from hw]
  have hmap_proj : (μd.prod (μe.prod (P.prod (Measure.dirac 0)))).map proj = μd.prod P := by
    rw [← Measure.map_prod_map μd (μe.prod (P.prod (Measure.dirac 0))) measurable_id
      (measurable_fst.comp measurable_snd), Measure.map_id,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have : IsProbabilityMeasure (maskLaw (fun _ : Fin p ↦ δ)) :=
    isProbabilityMeasure_maskLaw (fun _ ↦ hδ)
  change (μd.prod (μe.prod (P.prod (Measure.dirac 0)))).map contaminatedObsMap = _
  rw [Measure.map_congr hae, ← Measure.map_map hg_meas hproj_meas, hmap_proj, hμd_eq]
  conv_lhs => rw [← Measure.map_id (μ := P)]
  rw [Measure.map_prod_map (maskLaw (fun _ : Fin p ↦ δ)) P (measurable_of_finite _) measurable_id,
    Measure.map_map hg_meas ((measurable_of_finite _).prodMap measurable_id),
    marGaussianLaw_eq_map_maskLaw]
  congr 1; ext ⟨b, x⟩ j; cases b j <;> simp [g, b2r, maskVec_apply]

/-- For independent coordinate signal laws `P` and independent coordinate contamination laws `Q`,
the vector-level cell-wise contaminated law `cellwiseContaminatedVecLaw` reduces to the
coordinate-product law `cellwiseContaminatedLaw`. -/
theorem cellwiseContaminatedVecLaw_pi {p : ℕ} {δ ε : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)] :
    cellwiseContaminatedVecLaw δ ε
        ((Measure.pi P).map (WithLp.toLp 2)) ((Measure.pi Q).map (WithLp.toLp 2)) =
      cellwiseContaminatedLaw δ ε P Q := by
  let δI : I := Set.projIcc 0 1 zero_le_one δ; let εI : I := Set.projIcc 0 1 zero_le_one ε
  have hδI : (δI : ℝ) = δ := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hδ)
  have hεI : (εI : ℝ) = ε := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hε)
  let Bδ := bernoulliMeasure (1 : ℝ) 0 δI; let Bε := bernoulliMeasure (1 : ℝ) 0 εI
  let fCoord : ℝ × ℝ × ℝ × ℝ → ℝ := fun w ↦ w.1 * w.2.2.1 + (1 - w.1) * w.2.1 * w.2.2.2
  have hfCoord : Measurable fCoord := by dsimp [fCoord]; fun_prop
  have htoLp : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
    WithLp.measurable_toLp 2 (Fin p → ℝ)
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin p)
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin p)
  let e3 := MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × ℝ × ℝ) (Fin p)
  let ψ1 : (Fin p → ℝ × ℝ) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) :=
    Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘ e1
  let ψ2 : (Fin p → ℝ × ℝ × ℝ) →
      (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) := Prod.map id ψ1 ∘ e2
  let ψ3 : (Fin p → ℝ × ℝ × ℝ × ℝ) →
      (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) :=
    Prod.map id ψ2 ∘ e3
  have hψ1_m : Measurable ψ1 := (htoLp.prodMap htoLp).comp e1.measurable
  have hψ2_m : Measurable ψ2 := (measurable_id.prodMap hψ1_m).comp e2.measurable
  have hψ3_m : Measurable ψ3 := (measurable_id.prodMap hψ2_m).comp e3.measurable
  have hprod1 : ((Measure.pi P).map (WithLp.toLp 2)).prod ((Measure.pi Q).map (WithLp.toLp 2)) =
      (Measure.pi fun j ↦ (P j).prod (Q j)).map ψ1 := by
    rw [Measure.map_prod_map (Measure.pi P) (Measure.pi Q) htoLp htoLp,
      ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin p) P Q).map_eq,
      Measure.map_map (htoLp.prodMap htoLp) e1.measurable]
  have hprod2 : (Measure.pi fun _ : Fin p ↦ Bε).prod
        (((Measure.pi P).map (WithLp.toLp 2)).prod ((Measure.pi Q).map (WithLp.toLp 2))) =
      (Measure.pi fun j ↦ Bε.prod ((P j).prod (Q j))).map ψ2 := by
    rw [hprod1, ← Measure.map_id (μ := Measure.pi fun _ : Fin p ↦ Bε),
      Measure.map_prod_map _ _ measurable_id hψ1_m,
      ← (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin p)
        (fun _ ↦ Bε) (fun j ↦ (P j).prod (Q j))).map_eq,
      Measure.map_map (measurable_id.prodMap hψ1_m) e2.measurable]
  have hprod3 : (Measure.pi fun _ : Fin p ↦ Bδ).prod
        ((Measure.pi fun _ : Fin p ↦ Bε).prod
          (((Measure.pi P).map (WithLp.toLp 2)).prod ((Measure.pi Q).map (WithLp.toLp 2)))) =
      (Measure.pi fun j ↦ Bδ.prod (Bε.prod ((P j).prod (Q j)))).map ψ3 := by
    rw [hprod2, ← Measure.map_id (μ := Measure.pi fun _ : Fin p ↦ Bδ),
      Measure.map_prod_map _ _ measurable_id hψ2_m,
      ← (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ × ℝ) (Fin p)
        (fun _ ↦ Bδ) (fun j ↦ Bε.prod ((P j).prod (Q j)))).map_eq,
      Measure.map_map (measurable_id.prodMap hψ2_m) e3.measurable]
  change ((Measure.pi fun _ : Fin p ↦ Bδ).prod ((Measure.pi fun _ : Fin p ↦ Bε).prod
      (((Measure.pi P).map (WithLp.toLp 2)).prod
        ((Measure.pi Q).map (WithLp.toLp 2))))).map contaminatedObsMap = _
  have hfc_pi : Measurable (fun (z : Fin p → ℝ × ℝ × ℝ × ℝ) (j : Fin p) ↦ fCoord (z j)) :=
    Measurable.of_eval fun j ↦ hfCoord.comp (measurable_pi_apply j)
  rw [hprod3, Measure.map_map measurable_contaminatedObsMap hψ3_m,
    show contaminatedObsMap ∘ ψ3 = (WithLp.toLp 2) ∘ (fun z j ↦ fCoord (z j)) by ext z j; rfl,
    ← Measure.map_map htoLp hfc_pi,
    Measure.pi_map_pi fun _ ↦ hfCoord.aemeasurable, cellwiseContaminatedLaw_def]
  congr 1; refine congrArg Measure.pi (funext fun j ↦ ?_)
  simpa only [hδI, hεI] using map_cellwiseContaminatedModel_eq δI εI (P j) (Q j)

private lemma map_pi_rankOneGaussianCoords_eq_multivariateGaussian {p : ℕ} (hp : 0 < p) (v : ℝ≥0) :
    (Measure.pi (rankOneGaussianCoords hp v)).map (WithLp.toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
        (Matrix.single (⟨0, hp⟩ : Fin p) ⟨0, hp⟩ (v : ℝ)) := by
  let i₀ : Fin p := ⟨0, hp⟩; let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single i₀ 1
  let u : EuclideanSpace ℝ (Fin p) := √(v : ℝ) • e₀
  have hsingle_eq : Matrix.single i₀ i₀ (v : ℝ) = outerProd u u := by
    ext i j; by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi; subst hj; simp [Matrix.single, outerProd_apply, u, e₀]
    · simp [Matrix.single, outerProd_apply, u, e₀, hi, hj, Ne.symm hj]
    · simp [Matrix.single, outerProd_apply, u, e₀, hi, hj, Ne.symm hi]
    · simp [Matrix.single, outerProd_apply, u, e₀, hi, hj, Ne.symm hi]
  let ψ : ℝ → (Fin p → ℝ) := fun w j ↦ if j = i₀ then w else 0
  have hψ_m : Measurable ψ := Measurable.of_eval fun j ↦ by
    by_cases hj : j = i₀
    · simp only [ψ, hj, ↓reduceIte]; exact measurable_id
    · simp [ψ, hj]
  have hpi_eq : Measure.pi (rankOneGaussianCoords hp v) = (gaussianReal 0 v).map ψ := by
    refine Measure.pi_eq fun s hs ↦ ?_; rw [Measure.map_apply hψ_m (MeasurableSet.univ_pi hs)]
    by_cases h0 : ∀ j : Fin p, j ≠ i₀ → (0 : ℝ) ∈ s j
    · rw [show ψ ⁻¹' Set.univ.pi s = s i₀ by
          ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, ψ]
          exact ⟨fun h ↦ by simpa using h i₀,
            fun hw j ↦ by by_cases hj : j = i₀ <;> simp [hj, hw, h0]⟩,
        Finset.prod_eq_single i₀ (fun j _ hji ↦ by
          simp [rankOneGaussianCoords_apply, i₀, hji, Measure.dirac_apply' _ (hs j),
            Set.indicator_of_mem (h0 j hji)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [rankOneGaussianCoords_apply, i₀]
    · push Not at h0; obtain ⟨j₁, hj₁, h0not⟩ := h0
      rw [show ψ ⁻¹' Set.univ.pi s = ∅ by
          ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
            Set.mem_empty_iff_false, iff_false, ψ]
          intro h; exact h0not (by simpa [hj₁] using h j₁), measure_empty]
      exact (Finset.prod_eq_zero (Finset.mem_univ j₁) (by
        simp [rankOneGaussianCoords_apply, i₀, hj₁, Measure.dirac_apply' _ (hs j₁),
          Set.indicator_of_notMem h0not])).symm
  have hgauss_scale : (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) = gaussianReal 0 v := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
    rw [mul_zero, mul_one] at h; convert h using 2; exact Subtype.ext (Real.sq_sqrt v.2).symm
  have hmul_m : Measurable fun z : ℝ ↦ √(v : ℝ) * z := measurable_const.mul measurable_id
  rw [hsingle_eq, ← map_smul_gaussianReal_eq_multivariateGaussian_outerProd u, hpi_eq,
    Measure.map_map (WithLp.measurable_toLp 2 (Fin p → ℝ)) hψ_m, ← hgauss_scale,
    Measure.map_map ((WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hψ_m) hmul_m]
  congr 1; ext z j
  by_cases hj : j = i₀
  · subst hj; simp [ψ, u, e₀, mul_comm]
  · simp [ψ, u, e₀, hj]

/-- **Theorem 3 (`\label{th:lower_contaminated}`, sharp capped form)**:
there exist absolute constants `C > 0` and `β ∈ (0, 1)` such that for all `2 ≤ rBar ≤ p`, `1 ≤ n`,
`δ ∈ (0, 1]`, `ε ∈ [0, 1]`, and every measurable estimator `Shat`, there exist a nonzero
covariance matrix `S ∈ psdEffectiveRankClass p rBar` (with `1 ≤ ‖S‖`, `1 ≤ effectiveRank S`, and
`TauCeti.covMatrix (multivariateGaussian 0 S) = S`) and a contamination probability law `Q_vec` on
`EuclideanSpace ℝ (Fin p)` such that
`β ≤ (Measure.pi fun _ : Fin n ↦
  cellwiseContaminatedVecLaw δ ε (multivariateGaussian 0 S) Q_vec).real
  {Y | C * max (‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / n))) (ε * (1 - δ) / δ) ≤
    ‖Shat Y - S‖}`. -/
theorem contaminated_minimax_opNorm_lower_bound :
    ∃ C β : ℝ, 0 < C ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p n rBar : ℕ}, 2 ≤ rBar → rBar ≤ p → 1 ≤ n →
        ∀ {δ ε : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 → ε ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
          Measurable Shat →
          ∃ (S : Matrix (Fin p) (Fin p) ℝ) (Q_vec : Measure (EuclideanSpace ℝ (Fin p))),
            S ∈ psdEffectiveRankClass p rBar ∧ S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ 1 ≤ effectiveRank S ∧
            IsProbabilityMeasure Q_vec ∧
            TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S) = S ∧
            β ≤ (Measure.pi fun _ : Fin n ↦
                cellwiseContaminatedVecLaw δ ε (multivariateGaussian 0 S) Q_vec).real
              {Y | C * max (‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))))
                (ε * (1 - δ) / δ) ≤ ‖Shat Y - S‖} := by
  set C : ℝ := min ((2 / 3 : ℝ) * cMAR) (1 / 4)
  have hC_pos : 0 < C := lt_min (mul_pos (by norm_num) cMAR_pos) (by norm_num)
  refine ⟨C, 1 / 2, hC_pos, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro p n rBar hrBar hrBar_p hn δ ε hδ hε Shat hShat
  have hp : 0 < p := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ_pos : 0 < δ := hδ.1; have hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le, hδ.2⟩
  set η : ℝ := ε * (1 - δ) / δ
  have hη_nn : 0 ≤ η := div_nonneg (mul_nonneg hε.1 (sub_nonneg.mpr hδ.2)) hδ_pos.le
  set Mr : ℝ := min 1 ((1 / δ) * √((rBar : ℝ) / (n : ℝ)))
  rcases lt_or_ge η Mr with hlt | hge
  · obtain ⟨S, hS, hne0, hn1, _, her_ge, her1, hprob⟩ :=
      mar_minimax_opNorm_lower_bound_aux hrBar hrBar_p hn (fun _ ↦ hδ) hδ_pos (fun _ ↦ le_rfl)
        Shat hShat
    have hS_psd : S.PosSemidef := (mem_psdEffectiveRankClass.mp hS).1
    have hlaw : (Measure.pi fun _ : Fin n ↦
        cellwiseContaminatedVecLaw δ ε (multivariateGaussian 0 S) (Measure.dirac 0)) =
        marGaussianSampleLaw n (fun _ ↦ δ) S := by
      simp_rw [cellwiseContaminatedVecLaw_dirac_zero hδ_icc S, marGaussianSampleLaw_def]
    have hmin_ge : (2 / 3 : ℝ) * Mr ≤ min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      refine min_le_min (by norm_num) ?_
      have hsq : (2 / 3 : ℝ) * √((rBar : ℝ) / (n : ℝ)) ≤ √(effectiveRank S / (n : ℝ)) := by
        rw [show (2 / 3 : ℝ) * √((rBar : ℝ) / (n : ℝ)) =
            √((4 / 9 : ℝ) * ((rBar : ℝ) / (n : ℝ))) by
          rw [Real.sqrt_mul (by norm_num),
            show √(4 / 9 : ℝ) = 2 / 3 by
              rw [show (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt
          (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right her_ge hn_pos.le)
      linarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / δ)]
    have hmin_nn : 0 ≤ min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))) :=
      le_min zero_le_one (by positivity)
    have hterm_ge : (2 / 3 : ℝ) * η ≤ ‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))) := by
      calc (2 / 3 : ℝ) * η ≤ (2 / 3 : ℝ) * Mr := by linarith
        _ ≤ 1 * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))) := by linarith
        _ ≤ ‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hn1 hmin_nn
    have hmax_le : max (‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ)))) η ≤
        (3 / 2 : ℝ) * (‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ)))) :=
      max_le (by nlinarith [norm_nonneg S]) (by linarith)
    have hC_le : C * max (‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ)))) η ≤
        cMAR * ‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ))) := by
      calc C * max _ η ≤ ((2 / 3 : ℝ) * cMAR) * ((3 / 2 : ℝ) * (‖S‖ * min _ _)) :=
            mul_le_mul (min_le_left _ _) hmax_le (le_trans hη_nn (le_max_right _ _))
              (mul_nonneg (by norm_num) cMAR_pos.le)
        _ = cMAR * ‖S‖ * min _ _ := by ring
    refine ⟨S, Measure.dirac 0, hS, hne0, hn1, her1, inferInstance,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_psd, ?_⟩
    rw [hlaw]
    have : IsProbabilityMeasure (marGaussianSampleLaw n (fun _ ↦ δ) S) :=
      isProbabilityMeasure_marGaussianSampleLaw n (fun _ ↦ hδ_icc) S
    exact hprob.trans (measureReal_mono fun Y hY ↦ hC_le.trans hY)
  · set η' : ℝ := (1 - δ) * ε / δ; have hη_eq : η' = η := by dsimp only [η', η]; ring
    let i₀ : Fin p := ⟨0, hp⟩
    set S₁ : Matrix (Fin p) (Fin p) ℝ := Matrix.single i₀ i₀ 1
    set S₂ : Matrix (Fin p) (Fin p) ℝ := Matrix.single i₀ i₀ (1 + η')
    let v₂ : ℝ≥0 := ⟨1 + η', by linarith⟩
    obtain ⟨hpsd₁, hpsd₂, hid₁, hid₂, hnorm_diff, _, _, Q₁, Q₂, hQ₁p, hQ₂p, hlaw_eq⟩ :=
      exists_indistinguishable_rankOne_gaussians hp hδ hε
    have hnorm_single {s : ℝ} (hs : 0 < s) (hid : (Matrix.single i₀ i₀ s).intrinsicDim = 1) :
        ‖Matrix.single i₀ i₀ s‖ = s := by
      have htr : (Matrix.single i₀ i₀ s).trace = s := by
        rw [Matrix.trace, Finset.sum_eq_single i₀ (fun j _ hj ↦ by
            simp [Matrix.single, Ne.symm hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [Matrix.single]
      rw [Matrix.intrinsicDim_def, htr] at hid
      have hne : ‖Matrix.single i₀ i₀ s‖ ≠ 0 := fun h ↦ by simp [h] at hid
      rwa [div_eq_iff hne, one_mul, eq_comm] at hid
    have hM1_le_η : min 1 ((1 / δ) * √((1 : ℝ) / (n : ℝ))) ≤ η :=
      (min_le_min_left 1 (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ rBar))
          hn_pos.le)) (by positivity))).trans hge
    have hrBar_ge1 : (1 : ℝ) ≤ (rBar : ℝ) := by exact_mod_cast (by omega : 1 ≤ rBar)
    let μ₁ := cellwiseContaminatedSampleLaw n δ ε (rankOneGaussianCoords hp 1) Q₁
    have hμ_prob : IsProbabilityMeasure μ₁ :=
      isProbabilityMeasure_cellwiseContaminatedSampleLaw n hδ_icc hε _ Q₁
    let E₁ : Set (Fin n → EuclideanSpace ℝ (Fin p)) := {Y | (1 / 2 : ℝ) * η ≤ ‖Shat Y - S₁‖}
    let E₂ : Set (Fin n → EuclideanSpace ℝ (Fin p)) := {Y | (1 / 2 : ℝ) * η ≤ ‖Shat Y - S₂‖}
    have hunion : E₁ ∪ E₂ = Set.univ := by
      ext Y; simp only [Set.mem_union, Set.mem_univ, iff_true, E₁, E₂, Set.mem_ofPred_eq]
      by_contra h; push Not at h
      have htri : ‖S₁ - S₂‖ ≤ ‖Shat Y - S₁‖ + ‖Shat Y - S₂‖ := by
        rw [show S₁ - S₂ = -(Shat Y - S₁) + (Shat Y - S₂) by abel]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith [h.1, h.2, htri, hnorm_diff, hη_eq]
    have hsum_ge : (1 : ℝ) ≤ μ₁.real E₁ + μ₁.real E₂ :=
      calc (1 : ℝ) = μ₁.real Set.univ := probReal_univ.symm
        _ = μ₁.real (E₁ ∪ E₂) := by rw [hunion]
        _ ≤ μ₁.real E₁ + μ₁.real E₂ := measureReal_union_le E₁ E₂
    have hfinish : ∀ (v : ℝ≥0) (Q : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (Q j)],
        1 ≤ (v : ℝ) → (v : ℝ) ≤ 1 + η →
        (Matrix.single i₀ i₀ (v : ℝ)).PosSemidef →
        (Matrix.single i₀ i₀ (v : ℝ)).intrinsicDim = 1 →
        cellwiseContaminatedSampleLaw n δ ε (rankOneGaussianCoords hp v) Q = μ₁ →
        (1 / 2 : ℝ) ≤ μ₁.real {Y | (1 / 2 : ℝ) * η ≤ ‖Shat Y - Matrix.single i₀ i₀ (v : ℝ)‖} →
        ∃ (S : Matrix (Fin p) (Fin p) ℝ) (Q_vec : Measure (EuclideanSpace ℝ (Fin p))),
          S ∈ psdEffectiveRankClass p rBar ∧ S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ 1 ≤ effectiveRank S ∧
          IsProbabilityMeasure Q_vec ∧
          TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S) = S ∧
          (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦
              cellwiseContaminatedVecLaw δ ε (multivariateGaussian 0 S) Q_vec).real
            {Y | C * max (‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ)))) η ≤
              ‖Shat Y - S‖} := fun v Q _ hv1 hv2 hpsd hid hlaw hprob ↦ by
      set S := Matrix.single i₀ i₀ (v : ℝ)
      have hnS : ‖S‖ = (v : ℝ) := hnorm_single (by linarith) hid
      have hvec : (Measure.pi fun _ : Fin n ↦ cellwiseContaminatedVecLaw δ ε
          (multivariateGaussian 0 S) ((Measure.pi Q).map (WithLp.toLp 2))) = μ₁ := by
        rw [← hlaw, cellwiseContaminatedSampleLaw_def]
        congr 1; funext _
        rw [← map_pi_rankOneGaussianCoords_eq_multivariateGaussian hp v,
          cellwiseContaminatedVecLaw_pi hδ_icc hε (rankOneGaussianCoords hp v) Q]
      have hM1_le1 : min 1 ((1 / δ) * √((1 : ℝ) / (n : ℝ))) ≤ 1 := min_le_left _ _
      have hM1_nn : 0 ≤ min 1 ((1 / δ) * √((1 : ℝ) / (n : ℝ))) :=
        le_min zero_le_one (by positivity)
      have hbound : C * max (‖S‖ * min 1 ((1 / δ) * √(effectiveRank S / (n : ℝ)))) η ≤
          (1 / 2 : ℝ) * η := by
        rw [hnS, effectiveRank_eq_intrinsicDim, hid]
        have hmax2 : max ((v : ℝ) * min 1 ((1 / δ) * √((1 : ℝ) / (n : ℝ)))) η ≤ 2 * η :=
          max_le (by nlinarith) (by linarith)
        exact (mul_le_mul (min_le_right _ _) hmax2 (le_trans hη_nn (le_max_right _ _))
          (by norm_num)).trans (by linarith)
      refine ⟨S, (Measure.pi Q).map (WithLp.toLp 2),
        mem_psdEffectiveRankClass.mpr
          ⟨hpsd, by rw [effectiveRank_eq_intrinsicDim, hid]; exact hrBar_ge1⟩,
        norm_pos_iff.mp (by linarith), by linarith, by rw [effectiveRank_eq_intrinsicDim, hid],
        (Measure.isProbabilityMeasure_map_iff
          (WithLp.measurable_toLp 2 (Fin p → ℝ)).aemeasurable).mpr inferInstance,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 hpsd, ?_⟩
      rw [hvec]; exact hprob.trans (measureReal_mono fun Y hY ↦ hbound.trans hY)
    rcases le_or_gt (1 / 2 : ℝ) (μ₁.real E₁) with h₁ | h₁
    · exact hfinish 1 Q₁ (by simp) (by simp [hη_nn]) hpsd₁ hid₁ rfl h₁
    · exact hfinish v₂ Q₂ (by change 1 ≤ 1 + η'; linarith) (by change 1 + η' ≤ 1 + η; linarith)
        hpsd₂ hid₂ (hlaw_eq n).symm (by change (1 / 2 : ℝ) ≤ μ₁.real E₂; linarith)

/-- **Theorem 3 (`\label{th:lower_contaminated}`, uncapped sample-regime corollary)**: when
`(rBar : ℝ) ≤ δ ^ 2 * n`, the cap `min 1 (...)` simplifies to
`(‖S‖ / δ) * √(effectiveRank S / n)`. -/
theorem contaminated_minimax_opNorm_lower_bound_of_le_mul_n :
    ∃ C β : ℝ, 0 < C ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p n rBar : ℕ}, 2 ≤ rBar → rBar ≤ p → 1 ≤ n →
        ∀ {δ ε : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 → ε ∈ Set.Icc (0 : ℝ) 1 →
          (rBar : ℝ) ≤ δ ^ 2 * (n : ℝ) →
        ∀ (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ),
          Measurable Shat →
          ∃ (S : Matrix (Fin p) (Fin p) ℝ) (Q_vec : Measure (EuclideanSpace ℝ (Fin p))),
            S ∈ psdEffectiveRankClass p rBar ∧ S ≠ 0 ∧ 1 ≤ ‖S‖ ∧ 1 ≤ effectiveRank S ∧
            IsProbabilityMeasure Q_vec ∧
            TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S) = S ∧
            β ≤ (Measure.pi fun _ : Fin n ↦
                cellwiseContaminatedVecLaw δ ε (multivariateGaussian 0 S) Q_vec).real
              {Y | C * max ((‖S‖ / δ) * √(effectiveRank S / (n : ℝ)))
                (ε * (1 - δ) / δ) ≤ ‖Shat Y - S‖} := by
  obtain ⟨C, β, hC, hβ, hcont⟩ := contaminated_minimax_opNorm_lower_bound
  refine ⟨C, β, hC, hβ, fun {p n rBar} hrBar hrBar_p hn {δ ε} hδ hε hcap Shat hShat ↦ ?_⟩
  obtain ⟨S, Q_vec, hS, hne0, hn1, her1, hQp, hcov, hprob⟩ :=
    hcont hrBar hrBar_p hn hδ hε Shat hShat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle1 : (1 / δ) * √(effectiveRank S / (n : ℝ)) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hδ.1, mul_one, Real.sqrt_le_left hδ.1.le, div_le_iff₀ hn_pos]
    exact (mem_psdEffectiveRankClass.mp hS).2.trans hcap
  refine ⟨S, Q_vec, hS, hne0, hn1, her1, hQp, hcov, ?_⟩
  simpa only [min_eq_right hle1, show ‖S‖ * ((1 / δ) * √(effectiveRank S / (n : ℝ))) =
    (‖S‖ / δ) * √(effectiveRank S / (n : ℝ)) by ring] using hprob

end CellwiseContaminationLowerBound

end Papers.arxiv_2306_00752
