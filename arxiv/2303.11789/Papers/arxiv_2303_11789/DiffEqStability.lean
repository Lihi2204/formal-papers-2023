module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11789.KeyLemmas
public import Papers.arxiv_2303_11789.RandomElements

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Stability of Random Difference Equations and Theorem 3.1 (`arXiv:2303.11789v12`)

This module formalizes Section 3.1 and Section 3.2 (Theorem 3.1) of Xiwei Zhang, Tao Li, Yan
Chen, and Qianyuan Long, *Decentralized Online Learning for Random Inverse Problems Over Graphs*
(`arXiv:2303.11789v12`): the Duhamel expansion for `randomDiffIter`, self-adjoint operator-norm
characterizations and SOT measurability of `algDriftOp` norms without separability, Lemma 3.1 in
both general and natural-filtration forms, and Theorem 3.1
(, mean-square and almost-sure strong consistency).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open ContinuousLinearMap (adjoint_adjoint adjoint_comp adjoint_id adjoint_inner_left
  adjoint_inner_right comp_apply id_apply isSelfAdjoint_iff' isSelfAdjoint_iff_isSymmetric
  le_opNorm norm_id_le opNorm_comp_le opNorm_le_bound reApplyInnerSelf_apply)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-! ### 1. Duhamel expansion for random difference equations (`L2745`) -/

/-- Duhamel formula (`ZLCL-arXiv-2026-3-30.tex` L2745):
`x(k+1) = (∏_{i=0}^k (I - F(i))) x(0) + ∑_{i=0}^k (∏_{j=i+1}^k (I - F(j))) G(i) u(i)`. -/
theorem randomDiffIter_eq_sum {Ω X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁] [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : ℕ → Ω → X₁ →L[ℝ] X₁) (G : ℕ → Ω → X₂ →L[ℝ] X₁) (u : ℕ → Ω → X₂)
    (x₀ : X₁) (k : ℕ) (ω : Ω) :
    randomDiffIter F G u x₀ (k + 1) ω =
      opProd (fun j ↦ ContinuousLinearMap.id ℝ X₁ - F j ω) k 0 x₀ +
        ∑ i ∈ Finset.range (k + 1),
          opProd (fun j ↦ ContinuousLinearMap.id ℝ X₁ - F j ω) k (i + 1) (G i ω (u i ω)) := by
  let B : ℕ → X₁ →L[ℝ] X₁ := fun j ↦ ContinuousLinearMap.id ℝ X₁ - F j ω
  induction k with
  | zero => rw [randomDiffIter_succ, randomDiffIter_zero, opProd_self, Finset.range_one,
      Finset.sum_singleton, opProd_of_lt B (Nat.lt_succ_self 0), id_apply]
  | succ k ih =>
    have hop {j : ℕ} (hj : j ≤ k + 1) (z : X₁) :
        B (k + 1) (opProd B k j z) = opProd B (k + 1) j z := by
      change (B (k + 1) ∘L opProd B k j) z = _
      rw [opProd_def, opProd_def, ← opProdIco_succ_right B hj]
    rw [randomDiffIter_succ, ih, map_add, map_sum, hop (Nat.zero_le _),
      Finset.sum_congr rfl (fun i hi ↦ hop (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) _),
      add_assoc, show G (k + 1) ω (u (k + 1) ω) =
        opProd B (k + 1) (k + 2) (G (k + 1) ω (u (k + 1) ω)) by
          rw [opProd_of_lt B (Nat.lt_succ_self (k + 1)), id_apply],
      ← Finset.sum_range_succ (fun i ↦ opProd B (k + 1) (i + 1) (G i ω (u i ω)))]
private theorem estError_eq_randomDiffIter {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (f₀ : X) (v : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) (k : ℕ) (ω : Ω) :
    estError A a b H f₀ v fInit k ω = randomDiffIter (algDriftOp A a b H)
      (fun j ω' ↦ a j • (diagOp fun i ↦ H j i ω').adjoint) v (fInit - onesTensor V f₀) k ω := by
  induction k with
  | zero => simp [estError_apply, decentralizedIter_zero, randomDiffIter_zero]
  | succ k ih => rw [estError_succ, ih, randomDiffIter_succ]

/-! ### 2. Self-adjoint operator norm API, SOT measurability, and `InL0Sub` bridges -/

/-- Operator-norm bound for self-adjoint operators on a real Hilbert space via quadratic forms. -/
theorem isSelfAdjoint_opNorm_le_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) {r : ℝ} :
    ‖T‖ ≤ r ↔ 0 ≤ r ∧ ∀ z : E, |⟪T z, z⟫_ℝ| ≤ r * ‖z‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨(norm_nonneg T).trans h, fun z ↦ (abs_real_inner_le_norm _ _).trans
      (((mul_le_mul_of_nonneg_right (T.le_opNorm z) (norm_nonneg z)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right h (sq_nonneg _)))⟩,
    fun ⟨hr, hz⟩ ↦ opNorm_le_bound T hr fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0; · simp [norm_eq_zero.mp hx]
  by_cases hTx : ‖T x‖ = 0; · rw [hTx]; exact mul_nonneg hr (norm_nonneg x)
  have hsym (a b : E) : ⟪T a, b⟫_ℝ = ⟪T b, a⟫_ℝ := by
    rw [← adjoint_inner_right, isSelfAdjoint_iff'.mp hT, real_inner_comm]
  let u := ‖T x‖ • x; let v := ‖x‖ • T x
  have huv : ⟪T u, v⟫_ℝ = ‖x‖ * ‖T x‖ ^ 3 := by
    dsimp only [u, v]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hpol : 4 * (‖x‖ * ‖T x‖ ^ 3) = ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hsym v u, huv]; ring
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 * ‖x‖ ^ 2 * ‖T x‖ ^ 2 := by
    have hlaw := parallelogram_law_with_norm ℝ u v
    simp only [u, v, norm_smul, Real.norm_of_nonneg (norm_nonneg _)] at hlaw; linarith
  have hbd : 4 * (‖x‖ * ‖T x‖ ^ 3) ≤ 4 * r * ‖x‖ ^ 2 * ‖T x‖ ^ 2 := hpol.trans_le
    ((le_abs_self _).trans (((abs_sub _ _).trans (add_le_add (hz _) (hz _))).trans_eq
      (by rw [← mul_add, hpar]; ring)))
  have : 0 < 4 * ‖x‖ * ‖T x‖ ^ 2 := mul_pos (mul_pos (by norm_num)
    (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))) (sq_pos_of_ne_zero hTx)
  nlinarith

/-- Positive semidefinite order implies operator-norm order for self-adjoint operators. -/
theorem norm_le_of_isPositive_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S T : E →L[ℝ] E} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hS_nn : ∀ z : E, 0 ≤ ⟪S z, z⟫_ℝ) (hST : ∀ z : E, ⟪S z, z⟫_ℝ ≤ ⟪T z, z⟫_ℝ) : ‖S‖ ≤ ‖T‖ :=
  (isSelfAdjoint_opNorm_le_iff hS).mpr ⟨norm_nonneg T, fun z ↦ (abs_of_nonneg (hS_nn z)).symm ▸
    (hST z).trans ((le_abs_self _).trans (((isSelfAdjoint_opNorm_le_iff hT).mp le_rfl).2 z))⟩

private theorem norm_adjoint_comp_self {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] (S : E₁ →L[ℝ] E₂) : ‖S.adjoint ∘L S‖ = ‖S‖ ^ 2 :=
  le_antisymm ((opNorm_comp_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map, sq]))
    ((pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_bound S (Real.sqrt_nonneg _) fun z ↦ by
      have hsq : ‖S z‖ ^ 2 ≤ ‖S.adjoint ∘L S‖ * ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left]
        exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
          ((S.adjoint ∘L S).le_opNorm z) (norm_nonneg z)).trans_eq (by ring))
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq
        (by rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]))) 2).trans_eq
      (Real.sq_sqrt (norm_nonneg _)))
private theorem isSelfAdjoint_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) : IsSelfAdjoint (c • T) := by
  rw [isSelfAdjoint_iff']; refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [adjoint_inner_left, smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right,
    ← adjoint_inner_left, isSelfAdjoint_iff'.mp hT]
private theorem isSelfAdjoint_algDriftOp_val {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (a b : ℝ) (S : NodeSpace V X →L[ℝ] PiLp 2 Y) :
    IsSelfAdjoint (a • (S.adjoint ∘L S) + b • kroneckerId (X := X) (lapMatrix A)) :=
  (isSelfAdjoint_smul_real a (isSelfAdjoint_iff'.mpr (by rw [adjoint_comp, adjoint_adjoint]))).add
    (isSelfAdjoint_smul_real b
      (isSelfAdjoint_iff_isSymmetric.mpr (isPositive_kroneckerId_lapMatrix hA).1))
private theorem measurable_strongOp_selfAdjoint_opNorm {Y₁ Y₂ E : Type*}
    [SeminormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [SeminormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Φ : (Y₁ →L[ℝ] Y₂) → E →L[ℝ] E) (hΦ_sa : ∀ S, IsSelfAdjoint (Φ S))
    (hΦ_cont : ∀ z : E,
      Continuous[strongOpTopology Y₁ Y₂, inferInstance] (fun S ↦ ⟪Φ S z, z⟫_ℝ)) :
    @Measurable (Y₁ →L[ℝ] Y₂) ℝ (strongOpBorel Y₁ Y₂) (@borel ℝ inferInstance)
      (fun S ↦ ‖Φ S‖) := by
  let : TopologicalSpace (Y₁ →L[ℝ] Y₂) := strongOpTopology Y₁ Y₂
  let : MeasurableSpace (Y₁ →L[ℝ] Y₂) := @borel (Y₁ →L[ℝ] Y₂) (strongOpTopology Y₁ Y₂)
  have : BorelSpace (Y₁ →L[ℝ] Y₂) := ⟨rfl⟩
  rw [← BorelSpace.measurable_eq (α := ℝ), strongOpBorel_def]; refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : r < 0
  · exact ((Set.ext fun S ↦ ⟨fun h ↦ False.elim ((hr.trans_le (norm_nonneg (Φ S))).not_ge h),
      False.elim⟩ : {S | ‖Φ S‖ ≤ r} = ∅) ▸ isClosed_empty).measurableSet
  · push Not at hr
    exact ((show {S | ‖Φ S‖ ≤ r} = ⋂ z : E, (fun S ↦ |⟪Φ S z, z⟫_ℝ|) ⁻¹' Set.Iic (r * ‖z‖ ^ 2)
      from Set.ext fun S ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
        exact (isSelfAdjoint_opNorm_le_iff (hΦ_sa S)).trans ⟨fun h ↦ h.2, fun h ↦ ⟨hr, h⟩⟩) ▸
      isClosed_iInter fun z ↦
        isClosed_Iic.preimage (continuous_abs.comp (hΦ_cont z))).measurableSet
private theorem continuous_strongOp_algDriftOp_quad {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℝ) (z : NodeSpace V X) :
    Continuous[strongOpTopology (NodeSpace V X) (PiLp 2 Y), inferInstance]
      (fun S ↦ ⟪(a • (S.adjoint ∘L S) + b • kroneckerId (X := X) (lapMatrix A)) z, z⟫_ℝ) := by
  simp_rw [show ∀ S : NodeSpace V X →L[ℝ] PiLp 2 Y,
      ⟪(a • (S.adjoint ∘L S) + b • kroneckerId (X := X) (lapMatrix A)) z, z⟫_ℝ =
        a * ‖S z‖ ^ 2 + b * ⟪kroneckerId (X := X) (lapMatrix A) z, z⟫_ℝ from fun S ↦ by
    rw [add_apply, smul_apply, smul_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]]
  let : TopologicalSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := strongOpTopology _ _
  exact (continuous_const.mul ((continuous_eval_strongOp z).norm.pow 2)).add continuous_const

/-- For a weighted adjacency matrix `A`, `S ↦ ‖a • (S^* ∘L S) + b • (L_G ⊗ I_X)‖` is SOT-Borel
measurable without separability of `X` or `Y`. -/
theorem measurable_strongOp_algDriftOp_norm {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (a b : ℝ) :
    @Measurable (NodeSpace V X →L[ℝ] PiLp 2 Y) ℝ
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (@borel ℝ inferInstance)
      (fun S ↦ ‖a • (S.adjoint ∘L S) + b • kroneckerId (X := X) (lapMatrix A)‖) :=
  measurable_strongOp_selfAdjoint_opNorm _ (isSelfAdjoint_algDriftOp_val hA a b)
    (continuous_strongOp_algDriftOp_quad A a b)

/-- For a weighted adjacency matrix `A`, `S ↦ ‖I - (a • (S^* ∘L S) + b • (L_G ⊗ I_X))‖` is
SOT-Borel measurable without separability of `X` or `Y`. -/
theorem measurable_strongOp_id_sub_algDriftOp_norm {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (a b : ℝ) :
    @Measurable (NodeSpace V X →L[ℝ] PiLp 2 Y) ℝ
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (@borel ℝ inferInstance)
      (fun S ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
        (a • (S.adjoint ∘L S) + b • kroneckerId (X := X) (lapMatrix A))‖) := by
  refine measurable_strongOp_selfAdjoint_opNorm _ (fun S ↦ (isSelfAdjoint_iff'.mpr
    adjoint_id).sub (isSelfAdjoint_algDriftOp_val hA a b S)) fun z ↦ ?_
  simp_rw [sub_apply, id_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  let : TopologicalSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := strongOpTopology _ _
  exact continuous_const.sub (continuous_strongOp_algDriftOp_quad A a b z)
private theorem inL0Sub_of_measurable_strongOp {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁] [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {P : Measure Ω} {T : Ω → E₁ →L[ℝ] E₂} (hT : IsSOTRandomElement P T) {φ : (E₁ →L[ℝ] E₂) → ℝ}
    (hφ : @Measurable (E₁ →L[ℝ] E₂) ℝ (strongOpBorel E₁ E₂) (@borel ℝ inferInstance) φ) :
    InL0Sub P (genSigma (strongOpTopology E₁ E₂) T) (fun ω ↦ φ (T ω)) := by
  have hTm : @Measurable Ω (E₁ →L[ℝ] E₂) mΩ (strongOpBorel E₁ E₂) T :=
    strongOpBorel_def E₁ E₂ ▸ (isRandomElement_iff.mp (isSOTRandomElement_iff.mp hT)).1
  have hmeas : @Measurable Ω ℝ (genSigma (strongOpTopology E₁ E₂) T) (@borel ℝ inferInstance)
      (fun ω ↦ φ (T ω)) := by
    rw [genSigma_def, ← strongOpBorel_def]
    exact hφ.comp (@comap_measurable Ω (E₁ →L[ℝ] E₂) (strongOpBorel E₁ E₂) T)
  refine inL0Sub_iff.mpr
    ⟨(genSigma_def _ _).trans_le (strongOpBorel_def E₁ E₂ ▸ hTm.comap_le), ?_⟩
  let : MeasurableSpace Ω := genSigma (strongOpTopology E₁ E₂) T
  exact (BorelSpace.measurable_eq (α := ℝ) ▸ hmeas).stronglyMeasurable.aestronglyMeasurable

/-- `ω ↦ ‖I - algDriftOp A a b H k ω‖` lies in `L⁰(Ω, σ(diagOp H_k; τ_S); ℝ)`. -/
theorem inL0Sub_id_sub_algDriftOp_norm {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (a b : ℕ → ℝ)
    {H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i} (k : ℕ)
    (hHk : IsSOTRandomElement P (fun ω ↦ diagOp fun i ↦ H k i ω)) :
    InL0Sub P (genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
        (fun ω ↦ diagOp fun i ↦ H k i ω))
      (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖) := by
  simp_rw [algDriftOp_apply]; exact inL0Sub_of_measurable_strongOp hHk
    (measurable_strongOp_id_sub_algDriftOp_norm hA (a k) (b k))

/-- `ω ↦ algDriftOp A a b H k ω z` lies in `L⁰(Ω, σ(diagOp H_k; τ_S); X^V)`. -/
theorem inL0Sub_algDriftOp_apply {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix V V ℝ) (a b : ℕ → ℝ)
    {H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i} (k : ℕ)
    (hHk : IsSOTRandomElement P (fun ω ↦ diagOp fun i ↦ H k i ω)) (z : NodeSpace V X) :
    InL0Sub P (genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
        (fun ω ↦ diagOp fun i ↦ H k i ω)) (fun ω ↦ algDriftOp A a b H k ω z) := by
  obtain ⟨hm, ha⟩ := inL0Sub_iff.mp (inL0Sub_adjoint_comp_self_apply_of_isSOTRandomElement hHk z)
  simp_rw [algDriftOp_apply, add_apply, smul_apply]
  exact inL0Sub_iff.mpr ⟨hm, (ha.const_smul (a k)).add aestronglyMeasurable_const⟩

/-! ### 3. Conditional moment, independence, and orthogonality helpers -/

private theorem simpleFunc_piecewise_const_zero {Ω E : Type*} {G : MeasurableSpace Ω}
    [Zero E] (c : E) {B : Set Ω} (hB : MeasurableSet[G] B) :
    (⇑(@SimpleFunc.piecewise Ω E G B hB (@SimpleFunc.const Ω E G c)
      (@SimpleFunc.const Ω E G 0))) = B.indicator (fun _ ↦ c) :=
  funext fun ω ↦ by by_cases hω : ω ∈ B <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, hω]
private theorem exists_simpleFunc_tendsto_eLpNorm_trim {Ω E : Type*} {F₂ : MeasurableSpace Ω}
    [NormedAddCommGroup E] (P' : @Measure Ω F₂) {f : Ω → E} (hf_sm : StronglyMeasurable[F₂] f)
    (hf : eLpNorm f 2 P' < ∞) :
    ∃ vn : ℕ → @SimpleFunc Ω F₂ E, Tendsto (fun n ↦ eLpNorm (⇑(vn n) - f) 2 P') atTop (𝓝 0) := by
  let : MeasurableSpace Ω := F₂; borelize E
  have : TopologicalSpace.SeparableSpace (range f ∪ {0} : Set E) :=
    hf_sm.separableSpace_range_union_singleton
  exact ⟨_, SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm ENNReal.ofNat_ne_top hf_sm.measurable hf⟩

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private theorem inL0Sub_pow {G : MeasurableSpace Ω} {f : Ω → ℝ} (hf : InL0Sub P G f) (n : ℕ) :
    InL0Sub P G (fun ω ↦ f ω ^ n) :=
  let ⟨hm, ha⟩ := inL0Sub_iff.mp hf; inL0Sub_iff.mpr ⟨hm, ha.pow n⟩
private theorem inL0Sub_norm_pow {E : Type*} [SeminormedAddCommGroup E] {G : MeasurableSpace Ω}
    {f : Ω → E} (hf : InL0Sub P G f) (n : ℕ) : InL0Sub P G (fun ω ↦ ‖f ω‖ ^ n) :=
  let ⟨hm, ha⟩ := inL0Sub_iff.mp hf; inL0Sub_iff.mpr ⟨hm, ha.norm.pow n⟩
private theorem inL0Sub_const_sub {E : Type*} {G : MeasurableSpace Ω} [NormedAddCommGroup E]
    (c : E) {f : Ω → E} (hf : InL0Sub P G f) : InL0Sub P G (fun ω ↦ c - f ω) :=
  let ⟨hm, ha⟩ := inL0Sub_iff.mp hf; inL0Sub_iff.mpr ⟨hm, aestronglyMeasurable_const.sub ha⟩
private theorem inL0Sub_const_smul {E : Type*} {G : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {f : Ω → E} (hf : InL0Sub P G f) :
    InL0Sub P G (fun ω ↦ c • f ω) :=
  let ⟨hm, ha⟩ := inL0Sub_iff.mp hf; inL0Sub_iff.mpr ⟨hm, ha.const_smul c⟩
private theorem inL0Sub_finset_prod {ι : Type*} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, InL0Sub P G (f i)) :
    InL0Sub P G (fun ω ↦ ∏ i ∈ s, f i ω) :=
  inL0Sub_iff.mpr
    ⟨hG, Finset.aestronglyMeasurable_fun_prod s fun i hi ↦ (inL0Sub_iff.mp (hf i hi)).2⟩
private theorem inL0Sub_opProdRange {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {A : ℕ → Ω → X →L[ℝ] X} {start len : ℕ}
    (hA : ∀ j ∈ Finset.Ico start (start + len), ∀ z : X, InL0Sub P G (fun ω ↦ A j ω z)) :
    ∀ z : X, InL0Sub P G (fun ω ↦ opProdRange (fun j ↦ A j ω) start len z) := by
  induction len with
  | zero =>
    exact fun _ ↦ inL0Sub_iff.mpr
      ⟨hG, by simpa [opProdRange_zero] using aestronglyMeasurable_const⟩
  | succ l ih =>
    intro z; simp only [opProdRange_succ, comp_apply]
    exact (ih (fun j hj ↦ hA j (Finset.Ico_subset_Ico_right (Nat.le_succ _) hj)) z).clm_apply
      (hA (start + l) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩))
private theorem inL0Sub_opProdRange_adjoint {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {A : ℕ → Ω → X →L[ℝ] X} {start len : ℕ} (hA : ∀ j ∈ Finset.Ico start (start + len),
      ∀ z : X, InL0Sub P G (fun ω ↦ (A j ω).adjoint z)) :
    ∀ z : X, InL0Sub P G (fun ω ↦ (opProdRange (fun j ↦ A j ω) start len).adjoint z) := by
  induction len with
  | zero =>
    exact fun _ ↦ inL0Sub_iff.mpr
      ⟨hG, by simpa [opProdRange_zero, adjoint_id] using aestronglyMeasurable_const⟩
  | succ l ih =>
    intro z; simp only [opProdRange_succ, adjoint_comp, comp_apply]
    exact (hA (start + l) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩) z).clm_apply
      (ih fun j hj ↦ hA j (Finset.Ico_subset_Ico_right (Nat.le_succ _) hj))
private theorem inL0Sub_randomDiffIter {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {σFG : ℕ → MeasurableSpace Ω} {u : ℕ → Ω → X₂}
    (hσ_le : ∀ k, σFG k ≤ ℱ k)
    (hu_le : ∀ k, genSigma (inferInstance : TopologicalSpace X₂) (u k) ≤ ℱ k)
    (hu_elem : ∀ k, IsNormRandomElement P (u k))
    {F : ℕ → Ω → X₁ →L[ℝ] X₁} {G : ℕ → Ω → X₂ →L[ℝ] X₁}
    (hF_eval : ∀ k (z : X₁), InL0Sub P (σFG k) (fun ω ↦ F k ω z))
    (hG_eval : ∀ k (y : X₂), InL0Sub P (σFG k) (fun ω ↦ G k ω y))
    (x₀ : X₁) (k : ℕ) : InL0Sub P (prevSigma ℱ k) (randomDiffIter F G u x₀ k) := by
  induction k with
  | zero =>
    exact (show randomDiffIter F G u x₀ 0 = fun _ ↦ x₀ from
      funext (randomDiffIter_zero F G u x₀)) ▸
      inL0Sub_iff.mpr ⟨prevSigma_le_ambient ℱ 0, aestronglyMeasurable_const⟩
  | succ k ih =>
    rw [prevSigma_succ, show randomDiffIter F G u x₀ (k + 1) = (fun ω ↦
        (ContinuousLinearMap.id ℝ X₁ - F k ω) (randomDiffIter F G u x₀ k ω)) +
        fun ω ↦ G k ω (u k ω) from funext (randomDiffIter_succ F G u x₀ k)]
    exact inL0Sub_iff.mpr ⟨ℱ.le k, (inL0Sub_iff.mp ((ih.mono (prevSigma_le ℱ k)
      (ℱ.le k)).clm_apply (T := fun ω ↦ ContinuousLinearMap.id ℝ X₁ - F k ω) fun z ↦
      inL0Sub_const_sub z ((hF_eval k z).mono (hσ_le k) (ℱ.le k)))).2.add (inL0Sub_iff.mp
      (((hu_elem k).inL0Sub_genSigma.mono (hu_le k) (ℱ.le k)).clm_apply (T := G k) fun y ↦
        (hG_eval k y).mono (hσ_le k) (ℱ.le k))).2⟩
private theorem inL0Sub_sm_nn {G : MeasurableSpace Ω} {g : Ω → ℝ} (hg : InL0Sub P G g)
    (h0 : ∀ ω, 0 ≤ g ω) :
    ∃ g' : Ω → ℝ, StronglyMeasurable[G] g' ∧ (∀ ω, 0 ≤ g' ω) ∧ g =ᵐ[P] g' :=
  let ⟨_, h⟩ := inL0Sub_iff.mp hg
  ⟨fun ω ↦ max 0 (h.mk g ω), @StronglyMeasurable.sup _ _ _ _ G _ _ _ stronglyMeasurable_const
    h.stronglyMeasurable_mk, fun _ ↦ le_max_left _ _, (ae_eq_of_ae_eq_trim h.ae_eq_mk).mono
    fun ω hmk ↦ hmk.trans (max_eq_right (hmk ▸ h0 ω)).symm⟩
private theorem memLp_two_integrable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2; simp [h1, h2])
private theorem indepFun_of_inL0Sub {G₁ G₂ F₁ F₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ F₁)
    (hG₂ : G₂ ≤ F₂) (hind : Indep F₁ F₂ P) {f₁ f₂ : Ω → ℝ} (hf₁ : InL0Sub P G₁ f₁)
    (hf₂ : InL0Sub P G₂ f₂) (hi₁ : Integrable f₁ P) (hi₂ : Integrable f₂ P) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω) P ∧
      ∫ ω, f₁ ω * f₂ ω ∂P = (∫ ω, f₁ ω ∂P) * ∫ ω, f₂ ω ∂P := by
  obtain ⟨_, h1⟩ := inL0Sub_iff.mp hf₁; obtain ⟨_, h2⟩ := inL0Sub_iff.mp hf₂
  have ha₁ := ae_eq_of_ae_eq_trim h1.ae_eq_mk; have ha₂ := ae_eq_of_ae_eq_trim h2.ae_eq_mk
  have hfi : IndepFun (h1.mk f₁) (h2.mk f₂) P := (IndepFun_iff _ _ P).mpr fun s t hs ht ↦ by
    obtain ⟨s', hs', rfl⟩ := hs; obtain ⟨t', ht', rfl⟩ := ht
    exact (Indep_iff _ _ P).mp hind _ _ (hG₁ _ (h1.stronglyMeasurable_mk.measurable hs'))
      (hG₂ _ (h2.stronglyMeasurable_mk.measurable ht'))
  exact ⟨(hfi.integrable_mul (hi₁.congr ha₁) (hi₂.congr ha₂)).congr (ha₁.symm.mul ha₂.symm),
    (integral_congr_ae (ha₁.mul ha₂)).trans ((hfi.integral_mul_eq_mul_integral
      (hi₁.congr ha₁).aestronglyMeasurable (hi₂.congr ha₂).aestronglyMeasurable).trans
      (congrArg₂ (· * ·) (integral_congr_ae ha₁.symm) (integral_congr_ae ha₂.symm)))⟩
private theorem integrable_norm_sq_of_le {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    {g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : Integrable g P)
    (hle : ∀ ω, ‖f ω‖ ^ 2 ≤ g ω) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  hg.mono' (hf.norm.pow 2) (Eventually.of_forall fun ω ↦
    (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hle ω)
private theorem integrable_sq_mul_sq_of_pow_four {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) (hf4 : Integrable (fun ω ↦ f ω ^ 4) P)
    (hg4 : Integrable (fun ω ↦ g ω ^ 4) P) : Integrable (fun ω ↦ f ω ^ 2 * g ω ^ 2) P :=
  (hf4.add hg4).mono' ((hf.pow 2).mul (hg.pow 2)) (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    change f ω ^ 2 * g ω ^ 2 ≤ f ω ^ 4 + g ω ^ 4; nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)])
private theorem integrable_of_sq_integrable [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) : Integrable f P :=
  (hf2.add (integrable_const (1 : ℝ))).mono' hf (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; change |f ω| ≤ f ω ^ 2 + 1
    nlinarith [sq_abs (f ω), sq_nonneg (|f ω| - 1)])
/-- Conditional expectation multiplication bound for nonnegative adapted factor `g` and bounded
conditional expectation factor `f`. -/
theorem integrable_mul_condExp_le [IsProbabilityMeasure P] {G₀ G : MeasurableSpace Ω}
    (hG₀G : G₀ ≤ G) (hG : G ≤ mΩ) {f g : Ω → ℝ} {C : ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) (hf_cond : P[f | G] ≤ᵐ[P] fun _ ↦ C)
    (hC : 0 ≤ C) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_meas : InL0Sub P G g) (hg_int : Integrable g P) :
    Integrable (fun ω ↦ f ω * g ω) P ∧
      P[fun ω ↦ f ω * g ω | G₀] ≤ᵐ[P] fun ω ↦ C * P[g | G₀] ω := by
  obtain ⟨g', hg'_sm, hg'_nn, hg_eq⟩ := inL0Sub_sm_nn hg_meas hg_nn
  let gM (M : ℕ) (ω : Ω) : ℝ := min (g' ω) M
  have hgM_sm (M : ℕ) : StronglyMeasurable[G] (gM M) :=
    @StronglyMeasurable.inf _ _ _ _ G _ _ _ hg'_sm stronglyMeasurable_const
  have hgM_nn (M : ℕ) (ω : Ω) : 0 ≤ gM M ω := le_min (hg'_nn ω) (Nat.cast_nonneg M)
  have hfgM_int (M : ℕ) : Integrable (fun ω ↦ f ω * gM M ω) P :=
    (hf_int.bdd_mul ((hgM_sm M).mono hG).aestronglyMeasurable (Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (hgM_nn M ω)).trans_le (min_le_right _ _))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hfg'_int : Integrable (fun ω ↦ f ω * g' ω) P :=
    ⟨hf_int.aestronglyMeasurable.mul (hg'_sm.mono hG).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
          mul_nonneg (hf_nn ω) (hg'_nn ω)),
        show (fun ω ↦ ENNReal.ofReal (f ω * g' ω)) = fun ω ↦ ⨆ M : ℕ, ENNReal.ofReal
          (f ω * gM M ω) from funext fun ω ↦ le_antisymm
          (let ⟨M, hM⟩ := exists_nat_ge (g' ω); le_iSup_of_le M (by simp [gM, min_eq_left hM]))
          (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (hf_nn ω))),
        lintegral_iSup' (fun M ↦ (hfgM_int M).aemeasurable.ennreal_ofReal) (Eventually.of_forall
          fun ω _ _ h₁₂ ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (min_le_min_left _ (by exact_mod_cast h₁₂)) (hf_nn ω)))]
      refine (iSup_le fun M ↦ ?_ : _ ≤ ENNReal.ofReal (∫ ω, C * g' ω ∂P)).trans_lt
        ENNReal.ofReal_lt_top
      rw [← ofReal_integral_eq_lintegral_ofReal (hfgM_int M) (Eventually.of_forall fun ω ↦
        mul_nonneg (hf_nn ω) (hgM_nn M ω)), ← integral_condExp hG]
      refine ENNReal.ofReal_le_ofReal (integral_mono_ae integrable_condExp
        ((hg_int.congr hg_eq).const_mul C) ?_)
      filter_upwards [condExp_mul_of_stronglyMeasurable_right (hgM_sm M) (hfgM_int M) hf_int,
        hf_cond] with ω hp hle
      change P[f * gM M | G] ω ≤ _; rw [hp, Pi.mul_apply]
      exact (mul_le_mul_of_nonneg_right hle (hgM_nn M ω)).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)⟩
  have hfg_int : Integrable (f * g) P := hfg'_int.congr (hg_eq.mono fun ω hω ↦ by simp [hω])
  have : SigmaFinite (P.trim (hG₀G.trans hG)) := inferInstance
  have : SigmaFinite (P.trim hG) := inferInstance
  refine ⟨hfg_int, ?_⟩
  filter_upwards [condExp_condExp_of_le hG₀G hG (f := f * g),
    condExp_mono (m := G₀) integrable_condExp (hg_int.smul C) (by
      filter_upwards [condExp_mul_of_aestronglyMeasurable_right ⟨g', hg'_sm, hg_eq⟩
        hfg_int hf_int, hf_cond] with ω hp hle
      rw [hp, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hle (hg_nn ω)), condExp_smul C g G₀] with ω ht hm hsm
  change P[f * g | G₀] ω ≤ _; rw [← ht]; exact hm.trans_eq (by simpa [smul_eq_mul] using hsm)
private theorem condExp_sq_le_sqrt_of_pow_four
    {G : MeasurableSpace Ω} {f : Ω → ℝ} {c : ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hf2_ce : P[fun ω ↦ f ω ^ 2 | G] ≤ᵐ[P] fun _ ↦ c) :
    P[f | G] ≤ᵐ[P] fun _ ↦ √c := by
  have hf2' : (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) = fun ω ↦ f ω ^ 2 :=
    funext fun ω ↦ by rw [Real.norm_of_nonneg (hf_nn ω), Real.rpow_two]
  filter_upwards [condExp_nonneg (Eventually.of_forall hf_nn),
    Integrable.norm_condExp_rpow_le (m := G) (p := (2 : ℝ)) (by norm_num)
      (hf2.congr (Eventually.of_forall fun ω ↦ (congr_fun hf2' ω).symm)), hf2_ce] with
    ω hnn hj h2
  rw [hf2', Real.norm_of_nonneg hnn, Real.rpow_two] at hj
  exact (Real.sqrt_le_sqrt (hj.trans h2)).trans_eq' (Real.sqrt_sq hnn)
private theorem prod_norm_pow_four_condExp_le {X₁ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {σFG : ℕ → MeasurableSpace Ω} (hσ_le : ∀ k, σFG k ≤ ℱ k) {B : ℕ → Ω → X₁ →L[ℝ] X₁}
    (hBn : ∀ k, InL0Sub P (σFG k) (fun ω ↦ ‖B k ω‖)) {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) (hB_int4 : ∀ k, Integrable (fun ω ↦ ‖B k ω‖ ^ 4) P)
    (hB_cond4 : ∀ k, P[fun ω ↦ ‖B k ω‖ ^ 4 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + γ k) (a b : ℕ) :
    Integrable (fun ω ↦ ∏ j ∈ Finset.Ico a b, ‖B j ω‖ ^ 4) P ∧
      P[fun ω ↦ ∏ j ∈ Finset.Ico a b, ‖B j ω‖ ^ 4 | prevSigma ℱ a] ≤ᵐ[P]
        fun _ ↦ Real.exp (∑' j, γ j) := by
  have h_ind (l : ℕ) : Integrable (fun ω ↦ ∏ j ∈ Finset.Ico a (a + l), ‖B j ω‖ ^ 4) P ∧
      P[fun ω ↦ ∏ j ∈ Finset.Ico a (a + l), ‖B j ω‖ ^ 4 | prevSigma ℱ a] ≤ᵐ[P]
        fun _ ↦ ∏ j ∈ Finset.Ico a (a + l), (1 + γ j) := by
    induction l with
    | zero =>
      simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
      exact ⟨integrable_const 1, by rw [condExp_const (prevSigma_le_ambient ℱ a) (1 : ℝ)]⟩
    | succ m ih =>
      obtain ⟨ih_int, ih_cond⟩ := ih; simp_rw [← Nat.add_assoc]; set k := a + m
      obtain ⟨hint_mul, hcond_mul⟩ := integrable_mul_condExp_le
        (prevSigma_mono ℱ (Nat.le_add_right a m)) (prevSigma_le_ambient ℱ k)
        (fun _ ↦ pow_nonneg (norm_nonneg _) 4) (hB_int4 k) (hB_cond4 k) (by linarith [hγ_nn k])
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
        (inL0Sub_finset_prod (prevSigma_le_ambient ℱ k) (Finset.Ico a k) fun j hj ↦
          (inL0Sub_pow (hBn j) 4).mono ((hσ_le j).trans (by
            rw [← prevSigma_succ]; exact prevSigma_mono ℱ (Finset.mem_Ico.mp hj).2))
            (prevSigma_le_ambient ℱ k)) ih_int
      have hpr (ω) : ∏ j ∈ Finset.Ico a (k + 1), ‖B j ω‖ ^ 4 =
          ‖B k ω‖ ^ 4 * ∏ j ∈ Finset.Ico a k, ‖B j ω‖ ^ 4 := by
        rw [Finset.prod_Ico_succ_top (Nat.le_add_right a m), mul_comm]
      simp_rw [hpr]; refine ⟨hint_mul, ?_⟩
      rw [Finset.prod_Ico_succ_top (Nat.le_add_right a m), mul_comm _ (1 + γ k)]
      exact hcond_mul.mp (ih_cond.mono fun ω h2 h1 ↦
        h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith [hγ_nn k])))
  rw [show Finset.Ico a b = Finset.Ico a (a + (b - a)) by rcases le_or_gt a b with h | h <;>
    simp [Nat.sub_eq_zero_of_le, Finset.Ico_eq_empty_of_le, h, le_of_lt]]
  exact ⟨(h_ind (b - a)).1, (h_ind (b - a)).2.mono fun _ hω ↦ hω.trans ((Finset.prod_le_prod₀
    (fun j _ ↦ add_nonneg zero_le_one (hγ_nn j)) (fun j _ ↦ add_comm 1 (γ j) ▸
      Real.add_one_le_exp (γ j))).trans ((Real.exp_sum _ γ).symm.trans_le
        (Real.exp_le_exp.mpr (hγ_sum.sum_le_tsum _ fun j _ ↦ hγ_nn j))))⟩
private theorem prod_norm_sq_condExp_le {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {σFG : ℕ → MeasurableSpace Ω}
    (hσ_le : ∀ k, σFG k ≤ ℱ k) {B : ℕ → Ω → X₁ →L[ℝ] X₁}
    (hBn : ∀ k, InL0Sub P (σFG k) (fun ω ↦ ‖B k ω‖)) {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) (hB_int4 : ∀ k, Integrable (fun ω ↦ ‖B k ω‖ ^ 4) P)
    (hB_cond4 : ∀ k, P[fun ω ↦ ‖B k ω‖ ^ 4 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + γ k) (a b : ℕ) :
    Integrable (fun ω ↦ ∏ j ∈ Finset.Ico a b, ‖B j ω‖ ^ 2) P ∧
      P[fun ω ↦ ∏ j ∈ Finset.Ico a b, ‖B j ω‖ ^ 2 | prevSigma ℱ a] ≤ᵐ[P]
        fun _ ↦ √(Real.exp (∑' j, γ j)) := by
  obtain ⟨h4_int, h4_cond⟩ :=
    prod_norm_pow_four_condExp_le hσ_le hBn hγ_nn hγ_sum hB_int4 hB_cond4 a b
  have hsq_eq : (fun ω ↦ (∏ j ∈ Finset.Ico a b, ‖B j ω‖ ^ 2) ^ 2) =
      fun ω ↦ ∏ j ∈ Finset.Ico a b, ‖B j ω‖ ^ 4 := funext fun ω ↦ by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  exact ⟨integrable_of_sq_integrable (Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦
      (hBn j).aestronglyMeasurable.pow 2) (h4_int.congr (Eventually.of_forall fun ω ↦
        (congr_fun hsq_eq ω).symm)),
    condExp_sq_le_sqrt_of_pow_four (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (h4_int.congr (Eventually.of_forall fun ω ↦ (congr_fun hsq_eq ω).symm)) (hsq_eq ▸ h4_cond)⟩
private theorem ae_le_of_forall_setIntegral_le_sub
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {u v : Ω → ℝ} (hu_sm : StronglyMeasurable[G] u)
    (hv_sm : StronglyMeasurable[G] v) (hu_int : Integrable u P) (hv_int : Integrable v P)
    (hset : ∀ A : Set Ω, MeasurableSet[G] A → ∫ ω in A, u ω ∂P ≤ ∫ ω in A, v ω ∂P) :
    u ≤ᵐ[P] v := by
  let E : Set Ω := {ω | v ω < u ω}
  have hEG : MeasurableSet[G] E := by
    let : MeasurableSpace Ω := G; exact measurableSet_lt hv_sm.measurable hu_sm.measurable
  have hEm := hG _ hEG
  have hae : (u - v) =ᵐ[P.restrict E] 0 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem hEm fun _ hω ↦ sub_nonneg.mpr (le_of_lt hω))
    (hu_int.sub hv_int).integrableOn).mp (le_antisymm
      (by rw [integral_sub hu_int.integrableOn hv_int.integrableOn]; linarith [hset E hEG])
      (setIntegral_nonneg hEm fun _ hω ↦ sub_nonneg.mpr (le_of_lt hω)))
  exact ae_iff.mpr (by simpa [E, not_le] using (show P E = 0 by
    rw [← Set.inter_self E, ← Measure.restrict_apply hEm]
    exact measure_mono_null (fun _ hω ↦ sub_ne_zero.mpr (ne_of_gt hω)) (ae_iff.mp hae)))
private theorem condExp_mul_le_of_condIndepTwo [IsProbabilityMeasure P]
    {G F₁ F₂ : MeasurableSpace Ω} (hCI : CondIndepTwo P G F₁ F₂) {f g : Ω → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_sub : InL0Sub P F₁ f) (hf_int : Integrable f P)
    (hf_ce : P[f | G] ≤ᵐ[P] fun _ ↦ c₁) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_sub : InL0Sub P F₂ g)
    (hg_int : Integrable g P) (hg_ce : P[g | G] ≤ᵐ[P] fun _ ↦ c₂)
    (hfg_int : Integrable (fun ω ↦ f ω * g ω) P) :
    P[fun ω ↦ f ω * g ω | G] ≤ᵐ[P] fun _ ↦ c₁ * c₂ := by
  rcases condIndepTwo_iff.mp hCI with ⟨hG, hF₁, hF₂, _⟩; let : MeasurableSpace Ω := mΩ
  obtain ⟨f', hf'_sm, hf'_nn, hf_eq⟩ := inL0Sub_sm_nn hf_sub hf_nn
  obtain ⟨g', hg'_sm, hg'_nn, hg_eq⟩ := inL0Sub_sm_nn hg_sub hg_nn
  refine ae_le_of_forall_setIntegral_le_sub hG (stronglyMeasurable_condExp (m := G))
    stronglyMeasurable_const integrable_condExp (integrable_const (c₁ * c₂)) fun A hA ↦ ?_
  let fN (N : ℕ) (ω : Ω) : ℝ := min (f' ω) N; let gN (N : ℕ) (ω : Ω) : ℝ := min (g' ω) N
  have hfN_sm (N : ℕ) : StronglyMeasurable[F₁] (fN N) :=
    @StronglyMeasurable.inf _ _ _ _ F₁ _ _ _ hf'_sm stronglyMeasurable_const
  have hgN_sm (N : ℕ) : StronglyMeasurable[F₂] (gN N) :=
    @StronglyMeasurable.inf _ _ _ _ F₂ _ _ _ hg'_sm stronglyMeasurable_const
  have hfN_a (N) : AEStronglyMeasurable (fN N) P := ((hfN_sm N).mono hF₁).aestronglyMeasurable
  have hgN_a (N) : AEStronglyMeasurable (gN N) P := ((hgN_sm N).mono hF₂).aestronglyMeasurable
  have hstep (N : ℕ) : ∫ ω in A, fN N ω * gN N ω ∂P ≤ ∫ ω in A, (c₁ * c₂) ∂P := by
    have hbd {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) (ω) : ‖min (u ω) (N : ℝ)‖ ≤ (N : ℝ) :=
      (Real.norm_of_nonneg (le_min (hu ω) (Nat.cast_nonneg N))).symm ▸ min_le_right _ _
    let TN : Ω → ℝ →L[ℝ] ℝ := fun ω ↦ fN N ω • ContinuousLinearMap.id ℝ ℝ
    have hTN_lp : MemLp (fun ω ↦ ‖TN ω‖) 2 P := MemLp.of_bound ((hfN_a N).smul_const _).norm N
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le
        ((norm_smul (fN N ω) _).trans_le ((mul_le_of_le_one_right (norm_nonneg _)
          (norm_id_le (𝕜 := ℝ) (E := ℝ))).trans (hbd hf'_nn ω))))
    have hfN_lp : MemLp (fN N) 2 P :=
      MemLp.of_bound (hfN_a N) N (Eventually.of_forall (hbd hf'_nn))
    have hgN_lp : MemLp (gN N) 2 P :=
      MemLp.of_bound (hgN_a N) N (Eventually.of_forall (hbd hg'_nn))
    rw [← setIntegral_condExp hG ((hgN_lp.integrable one_le_two).bdd_mul (hfN_a N)
      (Eventually.of_forall (hbd hf'_nn))) hA]
    refine setIntegral_mono_ae integrable_condExp.integrableOn
      (integrable_const _).integrableOn ?_
    filter_upwards [condExp_clm_apply_of_condIndepTwo hCI (fun _ ↦ by
        let : MeasurableSpace Ω := F₁; exact inL0Sub_iff.mpr
          ⟨hF₁, ((hfN_sm N).mul stronglyMeasurable_const).aestronglyMeasurable⟩)
        hTN_lp (inL0Sub_iff.mpr ⟨hF₂, (hgN_sm N).aestronglyMeasurable⟩) hgN_lp,
      condExp_mul_of_stronglyMeasurable_right (stronglyMeasurable_condExp (m := G))
        ((integrable_condExp (μ := P) (m := G) (f := gN N)).bdd_mul (hfN_a N)
          (Eventually.of_forall (hbd hf'_nn))) (hfN_lp.integrable one_le_two),
      condExp_nonneg (m := G) (Eventually.of_forall fun ω ↦
        le_min (hg'_nn ω) (Nat.cast_nonneg N) : 0 ≤ᵐ[P] gN N),
      condExp_mono (m := G) (hfN_lp.integrable one_le_two) hf_int
        (hf_eq.mono fun ω hω ↦ by rw [hω]; exact min_le_left _ _),
      condExp_mono (m := G) (hgN_lp.integrable one_le_two) hg_int
        (hg_eq.mono fun ω hω ↦ by rw [hω]; exact min_le_left _ _), hf_ce, hg_ce] with
      ω h1 h2 hg0 hfm hgm hfc hgc
    simp only [TN, smul_apply, id_apply, smul_eq_mul] at h1
    refine h1.trans_le ?_; change P[fN N * P[gN N | G] | G] ω ≤ c₁ * c₂
    rw [h2, Pi.mul_apply]; exact mul_le_mul (hfm.trans hfc) (hgm.trans hgc) hg0 hc₁
  rw [setIntegral_condExp hG hfg_int hA, setIntegral_congr_ae (hG _ hA)
    (by filter_upwards [hf_eq, hg_eq] with ω h1 h2 _; rw [h1, h2])]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun ω ↦ f' ω * g' ω)
    (fun N ↦ ((hfN_a N).mul (hgN_a N)).restrict) (hfg_int.congr (hf_eq.mul hg_eq)).integrableOn
    (fun N ↦ ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (mul_nonneg (le_min (hf'_nn ω)
      (Nat.cast_nonneg N)) (le_min (hg'_nn ω) (Nat.cast_nonneg N)))).symm ▸ mul_le_mul
      (min_le_left _ _) (min_le_left _ _) (le_min (hg'_nn ω) (Nat.cast_nonneg N)) (hf'_nn ω))
    (ae_of_all _ fun ω ↦ let ⟨N₀, hN₀⟩ := exists_nat_ge (max (f' ω) (g' ω))
      tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun N hN ↦ by
        have hN' : max (f' ω) (g' ω) ≤ N := hN₀.trans (by exact_mod_cast hN)
        simp [fN, gN, min_eq_left (le_of_max_le_left hN'),
          min_eq_left (le_of_max_le_right hN')]))) (Eventually.of_forall hstep)
private theorem simpleFunc_memLp_two {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (s : @SimpleFunc Ω G E) : MemLp (⇑s) 2 P :=
  let ⟨C, hC⟩ := @SimpleFunc.exists_forall_norm_le Ω E G _ s
  MemLp.of_bound ((@SimpleFunc.stronglyMeasurable Ω E G _ s).mono hG).aestronglyMeasurable C
    (Eventually.of_forall hC)
private theorem setIntegral_clm_simpleFunc_eq {X₂ : Type*} [IsProbabilityMeasure P]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] {G F₁ F₂ : MeasurableSpace Ω}
    (hCI : CondIndepTwo P G F₁ F₂) {L : Ω → X₂ →L[ℝ] ℝ}
    (hL_eval : ∀ y : X₂, InL0Sub P F₁ (fun ω ↦ L ω y))
    (hL_int : ∀ w : Ω → X₂, MemLp w 2 P → Integrable (fun ω ↦ L ω (w ω)) P)
    {A : Set Ω} (hA : MeasurableSet[G] A) (s : @SimpleFunc Ω F₂ X₂) :
    ∫ ω in A, L ω (s ω) ∂P = ∫ ω in A, L ω (P[s | G] ω) ∂P := by
  rcases condIndepTwo_iff.mp hCI with ⟨hG, hF₁, hF₂, _⟩
  let : MeasurableSpace Ω := mΩ; have hAm := hG _ hA
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    have hBm := hF₂ _ hB; have hLc_int := hL_int (fun _ ↦ c) (memLp_const c)
    have hcond_c : P[B.indicator (fun _ ↦ c) | G] =ᵐ[P]
        fun ω ↦ P[B.indicator (fun _ ↦ (1 : ℝ)) | G] ω • c := by
      simpa [condExp_const hG c] using condExp_indicator_mul_of_condIndepTwo hCI
        (inL0Sub_iff.mpr ⟨hF₁, aestronglyMeasurable_const⟩) hB (integrable_const c)
    have hbd1 : ∀ᵐ ω ∂P, ‖P[B.indicator (fun _ ↦ (1 : ℝ)) | G] ω‖ ≤ 1 := by
      filter_upwards [condExp_nonneg (m := G) (Eventually.of_forall fun ω ↦
          indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω),
        condExp_mono (m := G) ((integrable_const (1 : ℝ)).indicator hBm) (integrable_const 1)
          (Eventually.of_forall fun ω ↦ indicator_le_self'
            (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω)] with ω h0 h1
      exact (Real.norm_of_nonneg h0).trans_le
        (h1.trans_eq (congr_fun (condExp_const hG (1 : ℝ)) ω))
    have hce_in : (fun ω ↦ P[B.indicator (fun _ ↦ (1 : ℝ)) | G] ω * L ω c) =ᵐ[P]
        fun ω ↦ L ω (P[B.indicator (fun _ ↦ c) | G] ω) := hcond_c.mono fun ω hω ↦ by simp [hω]
    have hce_eq : P[B.indicator (fun ω ↦ L ω c) | G] =ᵐ[P]
        P[fun ω ↦ L ω (P[B.indicator (fun _ ↦ c) | G] ω) | G] := by
      filter_upwards [condExp_indicator_mul_of_condIndepTwo hCI (hL_eval c) hB hLc_int,
        condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (m := G))
          (hLc_int.bdd_mul (integrable_condExp : Integrable
            (P[B.indicator (fun _ ↦ (1 : ℝ)) | G]) P).aestronglyMeasurable hbd1) hLc_int,
        condExp_congr_ae hce_in] with ω h1 h2 h3; exact h1.trans (h2.symm.trans h3)
    rw [simpleFunc_piecewise_const_zero,
      show (fun ω ↦ L ω (B.indicator (fun _ ↦ c) ω)) = B.indicator (fun ω ↦ L ω c) from
        funext fun ω ↦ by by_cases hω : ω ∈ B <;> simp [hω],
      ← setIntegral_condExp hG (hLc_int.indicator hBm) hA,
      setIntegral_congr_ae hAm (hce_eq.mono fun _ h _ ↦ h), setIntegral_condExp hG
        (hL_int _ ((memLp_const c).indicator hBm.nullMeasurableSet |>.condExp (m := G)
          one_le_two)) hA]
  | @add f g _ hf hg =>
    have hfl := simpleFunc_memLp_two (P := P) hF₂ f
    have hgl := simpleFunc_memLp_two (P := P) hF₂ g
    have hc_sum : (fun ω ↦ L ω (P[⇑(f + g) | G] ω)) =ᵐ[P]
        fun ω ↦ L ω (P[f | G] ω) + L ω (P[g | G] ω) :=
      (condExp_add (hfl.integrable one_le_two) (hgl.integrable one_le_two) G).mono
        fun ω hω ↦ by simp only [FunLike.coe_add, hω, Pi.add_apply, map_add]
    rw [show (fun ω ↦ L ω ((f + g) ω)) = fun ω ↦ L ω (f ω) + L ω (g ω) from
        funext fun ω ↦ by simp [map_add],
      integral_add (hL_int _ hfl).integrableOn (hL_int _ hgl).integrableOn, hf, hg,
      setIntegral_congr_ae hAm (hc_sum.mono fun _ h _ ↦ h),
      integral_add (hL_int _ (hfl.condExp (m := G) one_le_two)).integrableOn
        (hL_int _ (hgl.condExp (m := G) one_le_two)).integrableOn]
private theorem integral_inner_simpleFunc_eq_zero {X₁ : Type*} {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] {v : Ω → X₁}
    (hv_int : Integrable v P)
    (hint_Az : ∀ A : Set Ω, MeasurableSet[G] A → ∀ z : X₁, ∫ ω in A, ⟪z, v ω⟫_ℝ ∂P = 0)
    (s : @SimpleFunc Ω G X₁) : ∫ ω, ⟪s ω, v ω⟫_ℝ ∂P = 0 := by
  let : MeasurableSpace Ω := mΩ
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    rw [simpleFunc_piecewise_const_zero,
      show (fun ω ↦ ⟪B.indicator (fun _ ↦ c) ω, v ω⟫_ℝ) = B.indicator (fun ω ↦ ⟪c, v ω⟫_ℝ) from
        funext fun ω ↦ by by_cases hω : ω ∈ B <;> simp [hω],
      integral_indicator (hG _ hB)]; exact hint_Az B hB c
  | @add f g _ hf hg =>
    have hfi (u : @SimpleFunc Ω G X₁) : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P :=
      let ⟨C, hC⟩ := @SimpleFunc.exists_forall_norm_le Ω X₁ G _ u
      (hv_int.norm.const_mul C).mono' (((@SimpleFunc.stronglyMeasurable Ω X₁ G _ u).mono
        hG).aestronglyMeasurable.inner hv_int.aestronglyMeasurable) (Eventually.of_forall fun ω ↦
          (Real.norm_eq_abs _).symm ▸ (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)))
    rw [show (fun ω ↦ ⟪(f + g) ω, v ω⟫_ℝ) = fun ω ↦ ⟪f ω, v ω⟫_ℝ + ⟪g ω, v ω⟫_ℝ from
        funext fun ω ↦ by simp [inner_add_left], integral_add (hfi f) (hfi g), hf, hg, add_zero]
private theorem integral_inner_clm_eq_zero_of_condIndepTwo {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂] [IsProbabilityMeasure P]
    {G F₁ F₂ : MeasurableSpace Ω} (hCI : CondIndepTwo P G F₁ F₂) {Y : Ω → X₁}
    (hY_sub : InL0Sub P G Y) {T₁ : Ω → X₁ →L[ℝ] X₁} {T₂ : Ω → X₂ →L[ℝ] X₁}
    (hT_eval : ∀ y : X₂, InL0Sub P F₁ (fun ω ↦ (T₁ ω).adjoint (T₂ ω y)))
    {M : Ω → ℝ} (hM_lp : MemLp M 2 P) (hT_le : ∀ ω, ‖(T₁ ω).adjoint ∘L T₂ ω‖ ≤ M ω)
    {u : Ω → X₂} (hu_sub : InL0Sub P F₂ u) (hu_lp : MemLp u 2 P) (hu_ce : P[u | G] =ᵐ[P] 0)
    (h_prod_int : Integrable (fun ω ↦ ‖T₁ ω (Y ω)‖ * ‖T₂ ω (u ω)‖) P) :
    ∫ ω, ⟪T₁ ω (Y ω), T₂ ω (u ω)⟫_ℝ ∂P = 0 := by
  rcases condIndepTwo_iff.mp hCI with ⟨hG, _, hF₂, _⟩; let : MeasurableSpace Ω := mΩ
  let T (ω : Ω) := (T₁ ω).adjoint ∘L T₂ ω
  have hT_asm (y) : AEStronglyMeasurable (fun ω ↦ T ω y) P := (hT_eval y).aestronglyMeasurable
  have hTu_asm := aestronglyMeasurable_clm_apply hu_lp.aestronglyMeasurable hT_asm
  have hT_l1 (w : Ω → X₂) (hw : MemLp w 2 P) : Integrable (fun ω ↦ T ω (w ω)) P ∧
      ∫ ω, ‖T ω (w ω)‖ ∂P ≤ (eLpNorm M 2 P).toReal * (eLpNorm w 2 P).toReal := by
    have hdom (ω) : ‖T ω (w ω)‖ ≤ M ω * ‖w ω‖ :=
      ((T ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT_le ω) (norm_nonneg _))
    have hMw_int := hM_lp.integrable_mul hw.norm
    have hTw_int := hMw_int.mono' (aestronglyMeasurable_clm_apply hw.aestronglyMeasurable hT_asm)
      (ae_of_all _ hdom)
    have hMw_n := hM_lp.aestronglyMeasurable.smul hw.aestronglyMeasurable
    refine ⟨hTw_int, (integral_mono hTw_int.norm hMw_int hdom).trans ?_⟩
    rw [show (M * fun x ↦ ‖w x‖) = fun ω ↦ ‖(M • w) ω‖ from funext fun ω ↦ by
        simp [norm_smul, Real.norm_of_nonneg ((norm_nonneg _).trans (hT_le ω))],
      integral_norm_eq_lintegral_eNorm hMw_n, ← eLpNorm_one_eq_lintegral_eNorm hMw_n,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hM_lp.eLpNorm_lt_top.ne hw.eLpNorm_lt_top.ne)
      (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hM_lp.aestronglyMeasurable
        hw.aestronglyMeasurable)
  have hint_Az (A : Set Ω) (hA : MeasurableSet[G] A) (z : X₁) :
      ∫ ω in A, ⟪z, T ω (u ω)⟫_ℝ ∂P = 0 := by
    have hAm := hG _ hA; let L (ω : Ω) := (innerSL ℝ z).comp (T ω)
    have hL_int (w : Ω → X₂) (hw : MemLp w 2 P) : Integrable (fun ω ↦ L ω (w ω)) P :=
      (innerSL ℝ z).integrable_comp (hT_l1 w hw).1
    have hL_bound (w : Ω → X₂) (hw : MemLp w 2 P) :
        |∫ ω in A, L ω (w ω) ∂P| ≤ ‖z‖ * ((eLpNorm M 2 P).toReal * (eLpNorm w 2 P).toReal) :=
      (((Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (hL_int w hw).norm.integrableOn ((hT_l1 w hw).1.norm.const_mul ‖z‖).integrableOn hAm
        fun ω _ ↦ (Real.norm_eq_abs _).symm ▸ abs_real_inner_le_norm _ _)).trans
        ((setIntegral_le_integral ((hT_l1 w hw).1.norm.const_mul ‖z‖)
          (ae_of_all _ fun _ ↦ by positivity)).trans_eq (integral_const_mul _ _) |>.trans
          (mul_le_mul_of_nonneg_left (hT_l1 w hw).2 (norm_nonneg z)))
    rcases inL0Sub_iff.mp hu_sub with ⟨hm_u, hu_trim⟩
    have hu'_ae := ae_eq_of_ae_eq_trim hu_trim.ae_eq_mk
    obtain ⟨vn, hvn_trim⟩ := exists_simpleFunc_tendsto_eLpNorm_trim (P.trim hm_u)
      hu_trim.stronglyMeasurable_mk (by
        let : MeasurableSpace Ω := F₂
        rw [eLpNorm_trim hm_u hu_trim.stronglyMeasurable_mk, ← eLpNorm_congr_ae hu'_ae]
        exact hu_lp.eLpNorm_lt_top)
    have hvn_lp (n : ℕ) := simpleFunc_memLp_two (P := P) hF₂ (vn n)
    have hvn_eLp : Tendsto (fun n ↦ eLpNorm (⇑(vn n) - u) 2 P) atTop (𝓝 0) :=
      hvn_trim.congr fun n ↦ by
        let : MeasurableSpace Ω := F₂
        rw [eLpNorm_trim hm_u ((@SimpleFunc.stronglyMeasurable Ω X₂ F₂ _ (vn n)).sub
          hu_trim.stronglyMeasurable_mk)]
        exact eLpNorm_congr_ae (hu'_ae.mono fun _ hω ↦ by simp only [Pi.sub_apply, hω])
    have hbd_lim : Tendsto (fun n ↦ ‖z‖ * ((eLpNorm M 2 P).toReal *
        (eLpNorm (⇑(vn n) - u) 2 P).toReal)) atTop (𝓝 0) := by
      simpa [mul_zero, Function.comp_def] using (((ENNReal.continuousAt_toReal
        ENNReal.zero_ne_top).tendsto.comp hvn_eLp).const_mul _).const_mul ‖z‖
    have hL_eval (y : X₂) : InL0Sub P F₁ (fun ω ↦ L ω y) :=
      let ⟨hm, ha⟩ := inL0Sub_iff.mp (hT_eval y)
      inL0Sub_iff.mpr ⟨hm, (innerSL ℝ z).continuous.comp_aestronglyMeasurable ha⟩
    have h_eq_ce (n : ℕ) : ∫ ω in A, L ω (vn n ω) ∂P = ∫ ω in A, L ω (P[vn n | G] ω) ∂P :=
      setIntegral_clm_simpleFunc_eq hCI hL_eval hL_int hA (vn n)
    have h_lim_vn : Tendsto (fun n ↦ ∫ ω in A, L ω (vn n ω) ∂P) atTop
        (𝓝 (∫ ω in A, L ω (u ω) ∂P)) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun n ↦ by
        change ‖∫ ω in A, L ω (vn n ω) ∂P - ∫ ω in A, L ω (u ω) ∂P‖ ≤ _
        rw [Real.norm_eq_abs, ← integral_sub (hL_int _ (hvn_lp n)).integrableOn
          (hL_int u hu_lp).integrableOn]
        simpa [L, map_sub] using hL_bound _ ((hvn_lp n).sub hu_lp)) hbd_lim)
    refine tendsto_nhds_unique (h_lim_vn.congr h_eq_ce) (squeeze_zero_norm (fun n ↦ by
      have hae_ce : (fun ω ↦ L ω (P[vn n | G] ω)) =ᵐ[P] fun ω ↦ L ω (P[⇑(vn n) - u | G] ω) := by
        filter_upwards [condExp_sub ((hvn_lp n).integrable one_le_two)
          (hu_lp.integrable one_le_two) G, hu_ce] with ω hsub h0
        rw [hsub, Pi.sub_apply, h0, Pi.zero_apply, sub_zero]
      rw [Real.norm_eq_abs, setIntegral_congr_ae hAm (hae_ce.mono fun _ h _ ↦ h)]
      exact (hL_bound _ (((hvn_lp n).sub hu_lp).condExp (m := G) one_le_two)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
          ((hvn_lp n).sub hu_lp).eLpNorm_lt_top.ne (eLpNorm_condExp_le_eLpNorm _ one_le_two))
          ENNReal.toReal_nonneg) (norm_nonneg z))) hbd_lim)
  obtain ⟨_, hY_trim⟩ := inL0Sub_iff.mp hY_sub
  let Y' := hY_trim.mk Y; have hY'_ae := ae_eq_of_ae_eq_trim hY_trim.ae_eq_mk
  let YR (R : ℕ) (ω : Ω) : X₁ := if ‖Y' ω‖ ≤ R then Y' ω else 0
  have hYR_sm (R : ℕ) : StronglyMeasurable[G] (YR R) := by
    let : MeasurableSpace Ω := G; exact hY_trim.stronglyMeasurable_mk.ite
      (measurableSet_le hY_trim.stronglyMeasurable_mk.norm.measurable measurable_const)
      stronglyMeasurable_const
  have hYR_int (R : ℕ) : ∫ ω, ⟪YR R ω, T ω (u ω)⟫_ℝ ∂P = 0 := tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun ω ↦ (R : ℝ) * ‖T ω (u ω)‖)
      (fun n ↦ (((@SimpleFunc.stronglyMeasurable Ω X₁ G _ ((hYR_sm R).approxBounded R n)).mono
        hG).aestronglyMeasurable).inner hTu_asm) ((hT_l1 u hu_lp).1.norm.const_mul R)
      (fun n ↦ ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).symm ▸ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hYR_sm R).norm_approxBounded_le (Nat.cast_nonneg R) n ω)
          (norm_nonneg _)))
      (ae_of_all _ fun ω ↦ ((hYR_sm R).tendsto_approxBounded_of_norm_le
        (by dsimp [YR]; split_ifs with h <;> [exact h; simp])).inner tendsto_const_nhds))
    (tendsto_const_nhds.congr fun n ↦ (integral_inner_simpleFunc_eq_zero hG
      (hT_l1 u hu_lp).1 hint_Az ((hYR_sm R).approxBounded R n)).symm)
  have hY'_zero : ∫ ω, ⟪Y' ω, T ω (u ω)⟫_ℝ ∂P = 0 := tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun ω ↦ ‖T₁ ω (Y' ω)‖ * ‖T₂ ω (u ω)‖)
      (fun R ↦ (((hYR_sm R).mono hG).aestronglyMeasurable).inner hTu_asm)
      (h_prod_int.congr (hY'_ae.mono fun ω hω ↦ by simp [Y', hω]))
      (fun R ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; change |⟪YR R ω, (T₁ ω).adjoint (T₂ ω (u ω))⟫_ℝ| ≤ _
        rw [adjoint_inner_right]; refine (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        dsimp [YR]; split_ifs <;> simp [norm_nonneg])
      (ae_of_all _ fun ω ↦ let ⟨N, hN⟩ := exists_nat_ge ‖Y' ω‖
        tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun R hR ↦ by
          simp [YR, hN.trans (by exact_mod_cast hR : (N : ℝ) ≤ R)])))
    (tendsto_const_nhds.congr fun R ↦ (hYR_int R).symm)
  rw [← hY'_zero]; refine integral_congr_ae (hY'_ae.mono fun ω hω ↦ ?_)
  change ⟪T₁ ω (Y ω), T₂ ω (u ω)⟫_ℝ = ⟪Y' ω, (T₁ ω).adjoint (T₂ ω (u ω))⟫_ℝ
  rw [adjoint_inner_right, hω]
end

/-! ### 4. Lemma 3.1: `L_2` stability (`L901–913`, `L2743–2864`) -/

private theorem norm_opProdIco_le_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (a b : ℕ) : ‖opProdIco A a b‖ ≤ ∏ j ∈ Finset.Ico a b, ‖A j‖ := by
  by_cases hab : b ≤ a
  · rw [opProdIco_of_le A hab, Finset.Ico_eq_empty_of_le hab, Finset.prod_empty]; exact norm_id_le
  · obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hab); clear hab
    induction len with
    | zero => simpa [opProdIco_of_le A le_rfl] using norm_id_le
    | succ l ih =>
      rw [← Nat.add_assoc, opProdIco_succ_right A (Nat.le_add_right a l),
        Finset.prod_Ico_succ_top (Nat.le_add_right a l), mul_comm _ ‖A (a + l)‖]
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
private theorem opProd_zero_eq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (k : ℕ) (x₀ : E) : opProd A k 0 x₀ = opProd A k 1 (A 0 x₀) := by
  rw [opProd_def, opProd_def, ← opProdIco_comp A (Nat.zero_le 1) (Nat.succ_le_succ k.zero_le),
    comp_apply, opProdIco_succ_right A le_rfl, opProdIco_of_le A le_rfl,
    ContinuousLinearMap.comp_id]
private theorem sq_integrable_of_pow_four {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_asm : AEStronglyMeasurable f P)
    (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) : Integrable (fun ω ↦ f ω ^ 2) P :=
  integrable_of_sq_integrable (hf_asm.pow 2) (hf4.congr (Eventually.of_forall fun _ ↦ by ring))

/-- Generalized Lemma 3.1: `L_2`-asymptotic stability of
`randomDiffIter F G u x₀` under an arbitrary filtration `ℱ` and operator `σ`-algebras `σFG`. -/
theorem lemma_wendingxing_general {Ω X₁ X₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {σFG : ℕ → MeasurableSpace Ω}
    {F : ℕ → Ω → X₁ →L[ℝ] X₁} {G : ℕ → Ω → X₂ →L[ℝ] X₁} {u : ℕ → Ω → X₂} (x₀ : X₁)
    (hσ_le : ∀ k, σFG k ≤ ℱ k)
    (hu_le : ∀ k, genSigma (inferInstance : TopologicalSpace X₂) (u k) ≤ ℱ k)
    (hu_elem : ∀ k, IsNormRandomElement P (u k))
    (h_indep : Indep (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace X₂) (u k))
      (⨆ k : ℕ, σFG k) P) (hF_eval : ∀ k (z : X₁), InL0Sub P (σFG k) (fun ω ↦ F k ω z))
    (hF_adj : ∀ k (z : X₁), InL0Sub P (σFG k) (fun ω ↦ (F k ω).adjoint z))
    (hG_eval : ∀ k (y : X₂), InL0Sub P (σFG k) (fun ω ↦ G k ω y))
    (hFn_sub : ∀ k, InL0Sub P (σFG k) (fun ω ↦ ‖ContinuousLinearMap.id ℝ X₁ - F k ω‖))
    (hGn_sub : ∀ k, InL0Sub P (σFG k) (fun ω ↦ ‖G k ω‖))
    (hu_md : IsMartingaleDiffSeq P ℱ u) (hu_bdd : IsLpBounded P 2 u)
    (h_st : IsLpqStable P 2 2 ℱ (fun k ω ↦ ContinuousLinearMap.id ℝ X₁ - F k ω))
    {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ)
    (hF_int4 : ∀ k, Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ X₁ - F k ω‖ ^ 4) P)
    (hF_cond4 : ∀ k,
      P[fun ω ↦ ‖ContinuousLinearMap.id ℝ X₁ - F k ω‖ ^ 4 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + γ k)
    (hG_sum2 : Summable (fun k ↦ ∫ ω, ‖G k ω‖ ^ 2 ∂P))
    (hG_int4 : ∀ k, Integrable (fun ω ↦ ‖G k ω‖ ^ 4) P) :
    IsLpAsymptoticallyStable P 2 (randomDiffIter F G u x₀) := by
  let B : ℕ → Ω → X₁ →L[ℝ] X₁ := fun j ω ↦ ContinuousLinearMap.id ℝ X₁ - F j ω
  let x := randomDiffIter F G u x₀
  have hB_eval (j) (z : X₁) := inL0Sub_const_sub z (hF_eval j z)
  have hB_adj (j) (z : X₁) : InL0Sub P (σFG j) (fun ω ↦ (B j ω).adjoint z) :=
    (show (fun ω ↦ (B j ω).adjoint z) = fun ω ↦ z - (F j ω).adjoint z from funext fun ω ↦ by
      simp [B, ContinuousLinearMap.adjoint_id]) ▸ inL0Sub_const_sub z (hF_adj j z)
  obtain ⟨_, hu_int_rpow, Cu_raw, hCu_raw⟩ := isLpBounded_iff.mp hu_bdd
  have hu_int2 (k) : Integrable (fun ω ↦ ‖u k ω‖ ^ 2) P := by simpa using hu_int_rpow k
  have hu_lp2 (k) := (memLp_two_iff_integrable_sq_norm (hu_elem k).aestronglyMeasurable).mpr
    (hu_int2 k)
  have hG_int2 (k) := sq_integrable_of_pow_four (hGn_sub k).aestronglyMeasurable (hG_int4 k)
  have hB_int2 (k) := sq_integrable_of_pow_four (hFn_sub k).aestronglyMeasurable (hF_int4 k)
  have hGu_sub (k) : InL0Sub P (ℱ k) (fun ω ↦ G k ω (u k ω)) :=
    ((hu_elem k).inL0Sub_genSigma.mono (hu_le k) (ℱ.le k)).clm_apply (T := G k) fun y ↦
      (hG_eval k y).mono (hσ_le k) (ℱ.le k)
  have hGu_sq (k : ℕ) : Integrable (fun ω ↦ ‖G k ω (u k ω)‖ ^ 2) P ∧
      ∫ ω, ‖G k ω (u k ω)‖ ^ 2 ∂P ≤ max Cu_raw 0 * ∫ ω, ‖G k ω‖ ^ 2 ∂P := by
    obtain ⟨hprod, heq_mul⟩ := indepFun_of_inL0Sub (le_iSup (fun j ↦ genSigma _ (u j)) k)
      (le_iSup σFG k) h_indep (inL0Sub_norm_pow (hu_elem k).inL0Sub_genSigma 2)
      (inL0Sub_pow (hGn_sub k) 2) (hu_int2 k) (hG_int2 k)
    have hpt (ω) : ‖G k ω (u k ω)‖ ^ 2 ≤ ‖u k ω‖ ^ 2 * ‖G k ω‖ ^ 2 := by
      rw [mul_comm, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((G k ω).le_opNorm _) 2
    have hGu_int := integrable_norm_sq_of_le (hGu_sub k).aestronglyMeasurable hprod hpt
    exact ⟨hGu_int, (integral_mono hGu_int hprod hpt).trans (heq_mul.trans_le
      (mul_le_mul_of_nonneg_right ((show ∫ ω, ‖u k ω‖ ^ 2 ∂P ≤ Cu_raw by
        simpa using hCu_raw k).trans (le_max_left _ _)) (integral_nonneg fun _ ↦ sq_nonneg _)))⟩
  have hx_sub := inL0Sub_randomDiffIter hσ_le hu_le hu_elem hF_eval hG_eval x₀
  let v : ℕ → ℕ → Ω → X₁ := fun k i ω ↦ opProd (fun j ↦ B j ω) k (i + 1) (G i ω (u i ω))
  let x0_term : ℕ → Ω → X₁ := fun k ω ↦ opProd (fun j ↦ B j ω) k 0 x₀
  have hv_sub {i k : ℕ} (hik : i ≤ k) : InL0Sub P (ℱ k) (v k i) := by
    simp only [v, opProd_def, opProdIco_def]
    exact ((hGu_sub i).mono (ℱ.mono hik) (ℱ.le k)).clm_apply fun z ↦ inL0Sub_opProdRange (ℱ.le k)
      (A := B) (start := i + 1) (len := k + 1 - (i + 1)) (fun j hj w ↦ (hB_eval j w).mono
        ((hσ_le j).trans (ℱ.mono (by have := Finset.mem_Ico.mp hj; omega))) (ℱ.le k)) z
  have hx0_sub (k : ℕ) : InL0Sub P (ℱ k) (x0_term k) := by
    simp only [x0_term, opProd_def, opProdIco_def, Nat.sub_zero]
    exact inL0Sub_opProdRange (ℱ.le k) (A := B) (start := 0) (len := k + 1) (fun j hj w ↦
      (hB_eval j w).mono ((hσ_le j).trans (ℱ.mono (by have := (Finset.mem_Ico.mp hj).2; omega)))
        (ℱ.le k)) x₀
  have hv_sq (i k : ℕ) : Integrable (fun ω ↦ ‖v k i ω‖ ^ 2) P ∧
      ∫ ω, ‖v k i ω‖ ^ 2 ∂P ≤ √(Real.exp (∑' j, γ j)) * ∫ ω, ‖G i ω (u i ω)‖ ^ 2 ∂P := by
    by_cases hik : i ≤ k
    · obtain ⟨hP_int, hP_ce⟩ :=
        prod_norm_sq_condExp_le hσ_le hFn_sub hγ_nn hγ_sum hF_int4 hF_cond4 (i + 1) (k + 1)
      obtain ⟨hfg_int, hfg_ce⟩ := integrable_mul_condExp_le le_rfl
        (prevSigma_le_ambient ℱ (i + 1)) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        hP_int hP_ce (Real.sqrt_nonneg _) (fun _ ↦ sq_nonneg _)
        (by rw [prevSigma_succ]; exact inL0Sub_norm_pow (hGu_sub i) 2) (hGu_sq i).1
      have hpt (ω) : ‖v k i ω‖ ^ 2 ≤
          (∏ j ∈ Finset.Ico (i + 1) (k + 1), ‖B j ω‖ ^ 2) * ‖G i ω (u i ω)‖ ^ 2 := by
        have h0 : ‖v k i ω‖ ≤ (∏ j ∈ Finset.Ico (i + 1) (k + 1), ‖B j ω‖) * ‖G i ω (u i ω)‖ := by
          dsimp only [v]; rw [opProd_def]
          exact ((opProdIco (fun j ↦ B j ω) (i + 1) (k + 1)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_opProdIco_le_prod _ _ _) (norm_nonneg _))
        simpa only [mul_pow, Finset.prod_pow] using pow_le_pow_left₀ (norm_nonneg _) h0 2
      have hv_int := integrable_norm_sq_of_le (hv_sub hik).aestronglyMeasurable hfg_int hpt
      refine ⟨hv_int, (integral_mono hv_int hfg_int hpt).trans ?_⟩
      rw [← integral_condExp (prevSigma_le_ambient ℱ (i + 1))]
      exact (integral_mono_ae integrable_condExp ((integrable_condExp : Integrable
        (P[fun ω ↦ ‖G i ω (u i ω)‖ ^ 2 | prevSigma ℱ (i + 1)]) P).const_mul _) hfg_ce).trans_eq
        (by rw [integral_const_mul, integral_condExp (prevSigma_le_ambient ℱ (i + 1))])
    · simp_rw [show ∀ ω, v k i ω = G i ω (u i ω) from fun ω ↦ by
        dsimp [v]; rw [opProd_of_lt _ (by omega), id_apply]]
      exact ⟨(hGu_sq i).1, le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _)
        (by simpa using Real.sqrt_le_sqrt (Real.one_le_exp (tsum_nonneg hγ_nn)))⟩
  have hx0_sq (k : ℕ) : Integrable (fun ω ↦ ‖x0_term k ω‖ ^ 2) P :=
    integrable_norm_sq_of_le (hx0_sub k).aestronglyMeasurable ((prod_norm_sq_condExp_le hσ_le
      hFn_sub hγ_nn hγ_sum hF_int4 hF_cond4 0 (k + 1)).1.mul_const (‖x₀‖ ^ 2)) fun ω ↦ by
      have h0 : ‖x0_term k ω‖ ≤ (∏ j ∈ Finset.Ico 0 (k + 1), ‖B j ω‖) * ‖x₀‖ := by
        dsimp only [x0_term]; rw [opProd_def]
        exact ((opProdIco (fun j ↦ B j ω) 0 (k + 1)).le_opNorm x₀).trans
          (mul_le_mul_of_nonneg_right (norm_opProdIco_le_prod _ _ _) (norm_nonneg _))
      simpa only [mul_pow, Finset.prod_pow] using pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hv_lp2 {i k : ℕ} (hik : i ≤ k) :=
    (memLp_two_iff_integrable_sq_norm (hv_sub hik).aestronglyMeasurable).mpr (hv_sq i k).1
  have h_orth {s t k : ℕ} (hst : s < t) (htk : t ≤ k) : ∫ ω, ⟪v k s ω, v k t ω⟫_ℝ ∂P = 0 := by
    let 𝒢 := ⨆ j < s + 1, (σFG j ⊔ genSigma inferInstance (u j))
    let F₁ := ⨆ j ≥ s + 1, σFG j; let F₂ := ⨆ j ≥ s + 1, genSigma inferInstance (u j)
    let : MeasurableSpace Ω := mΩ
    have hCI := condIndepTwo_tail_of_indep_sigma (fun j ↦ (hσ_le j).trans (ℱ.le j))
      (fun j ↦ (hu_le j).trans (ℱ.le j)) h_indep.symm (s + 1)
    have h𝒢_le : 𝒢 ≤ ℱ s := iSup₂_le fun j hj ↦ let hm := ℱ.mono (Nat.lt_succ_iff.mp hj)
      sup_le ((hσ_le j).trans hm) ((hu_le j).trans hm)
    have hF₁_le : F₁ ≤ mΩ := iSup₂_le fun j _ ↦ (hσ_le j).trans (ℱ.le j)
    have hF₂_le : F₂ ≤ mΩ := iSup₂_le fun j _ ↦ (hu_le j).trans (ℱ.le j)
    have hY_sub : InL0Sub P 𝒢 (fun ω ↦ G s ω (u s ω)) :=
      have hs : σFG s ⊔ genSigma inferInstance (u s) ≤ 𝒢 :=
        le_iSup₂_of_le s (Nat.lt_succ_self s) le_rfl
      ((hu_elem s).inL0Sub_genSigma.mono (le_sup_right.trans hs) (h𝒢_le.trans (ℱ.le s))).clm_apply
        (T := G s) fun y ↦ (hG_eval s y).mono (le_sup_left.trans hs) (h𝒢_le.trans (ℱ.le s))
    let T₁ : Ω → X₁ →L[ℝ] X₁ := fun ω ↦ opProd (fun j ↦ B j ω) k (s + 1)
    let T₂ : Ω → X₂ →L[ℝ] X₁ := fun ω ↦ opProd (fun j ↦ B j ω) k (t + 1) ∘L G t ω
    have hT_eval (y : X₂) : InL0Sub P F₁ (fun ω ↦ (T₁ ω).adjoint (T₂ ω y)) := by
      simp only [T₁, T₂, comp_apply, opProd_def, opProdIco_def]
      exact (((hG_eval t y).mono (le_iSup₂_of_le t hst le_rfl) hF₁_le).clm_apply fun z ↦
        inL0Sub_opProdRange hF₁_le (A := B) (start := t + 1) (len := k + 1 - (t + 1))
          (fun j hj w ↦ (hB_eval j w).mono (le_iSup₂_of_le j
            ((Nat.succ_le_succ hst.le).trans (Finset.mem_Ico.mp hj).1) le_rfl) hF₁_le) z)
          |>.clm_apply fun z ↦ inL0Sub_opProdRange_adjoint hF₁_le (A := B) (start := s + 1)
          (len := k + 1 - (s + 1)) (fun j hj w ↦ (hB_adj j w).mono
            (le_iSup₂_of_le j (Finset.mem_Ico.mp hj).1 le_rfl) hF₁_le) z
    let M : Ω → ℝ := fun ω ↦ (∏ j ∈ Finset.Ico (s + 1) (k + 1), ‖B j ω‖) *
      (∏ j ∈ Finset.Ico (t + 1) (k + 1), ‖B j ω‖) * ‖G t ω‖
    have hM_sq_int : Integrable (fun ω ↦ M ω ^ 2) P := by
      obtain ⟨hP1_int, _⟩ := prod_norm_pow_four_condExp_le hσ_le hFn_sub hγ_nn hγ_sum hF_int4
        hF_cond4 (s + 1) (t + 1)
      obtain ⟨hP2_int, hP2_ce⟩ := prod_norm_pow_four_condExp_le hσ_le hFn_sub hγ_nn hγ_sum hF_int4
        hF_cond4 (t + 1) (k + 1)
      let gM : Ω → ℝ := fun ω ↦ (∏ j ∈ Finset.Ico (s + 1) (t + 1), ‖B j ω‖ ^ 2) * ‖G t ω‖ ^ 2
      have hgM_sub : InL0Sub P (prevSigma ℱ (t + 1)) gM := by
        rw [prevSigma_succ]; exact inL0Sub_iff.mpr ⟨ℱ.le t, (inL0Sub_iff.mp (inL0Sub_finset_prod
          (ℱ.le t) _ fun j hj ↦ (inL0Sub_pow (hFn_sub j) 2).mono ((hσ_le j).trans (ℱ.mono
            (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2))) (ℱ.le t))).2.mul (inL0Sub_iff.mp
          ((inL0Sub_pow (hGn_sub t) 2).mono (hσ_le t) (ℱ.le t))).2⟩
      have hgM_int : Integrable gM P := (integrable_sq_mul_sq_of_pow_four
        (Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦ (hFn_sub j).aestronglyMeasurable)
        (hGn_sub t).aestronglyMeasurable (hP1_int.congr (ae_of_all _ fun ω ↦ by
          dsimp only; rw [← Finset.prod_pow])) (hG_int4 t)).congr (ae_of_all _ fun ω ↦ by
        dsimp only [gM, B]; rw [← Finset.prod_pow])
      refine (integrable_mul_condExp_le le_rfl (prevSigma_le_ambient ℱ (t + 1))
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) hP2_int hP2_ce
        (Real.exp_nonneg _) (fun _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          (sq_nonneg _)) hgM_sub hgM_int).1.congr (ae_of_all _ fun ω ↦ by
          have hs := Finset.prod_Ico_consecutive (fun j ↦ ‖B j ω‖)
            (by omega : s + 1 ≤ t + 1) (by omega : t + 1 ≤ k + 1)
          dsimp only [M, gM, B] at hs ⊢; rw [← hs]; simp only [mul_pow, Finset.prod_pow]; ring)
    have hu_ce : P[u t | 𝒢] =ᵐ[P] 0 := by
      have h𝒢_prev : 𝒢 ≤ prevSigma ℱ t :=
        h𝒢_le.trans (by rw [← prevSigma_succ]; exact prevSigma_mono ℱ hst)
      have : SigmaFinite (P.trim (h𝒢_prev.trans (prevSigma_le_ambient ℱ t))) := inferInstance
      have : SigmaFinite (P.trim (prevSigma_le_ambient ℱ t)) := inferInstance
      filter_upwards [condExp_condExp_of_le h𝒢_prev (prevSigma_le_ambient ℱ t) (f := u t),
        condExp_congr_ae ((isMartingaleDiffSeq_iff.mp hu_md).2.2 t)] with ω h1 h2
      rw [← h1, h2]; exact congr_fun condExp_zero ω
    exact integral_inner_clm_eq_zero_of_condIndepTwo hCI hY_sub hT_eval
      ((memLp_two_iff_integrable_sq_norm (((Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦
        (hFn_sub j).aestronglyMeasurable).mul (Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦
          (hFn_sub j).aestronglyMeasurable)).mul (hGn_sub t).aestronglyMeasurable)).mpr
        (hM_sq_int.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs]; rfl)))
      (fun ω ↦ by
        simp only [T₁, T₂, opProd_def]
        refine (opNorm_comp_le _ _).trans ((mul_le_mul ?_ ?_ (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
        · rw [LinearIsometryEquiv.norm_map]; exact norm_opProdIco_le_prod _ _ _
        · exact (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_opProdIco_le_prod _ _ _) (norm_nonneg _)))
      ((hu_elem t).inL0Sub_genSigma.mono (le_iSup₂_of_le t hst le_rfl) hF₂_le)
      (hu_lp2 t) hu_ce ((hv_lp2 (hst.le.trans htk)).norm.integrable_mul (hv_lp2 htk).norm)
  have hsum_eq (k : ℕ) : ∫ ω, ‖∑ i ∈ Finset.range (k + 1), v k i ω‖ ^ 2 ∂P =
      ∑ i ∈ Finset.range (k + 1), ∫ ω, ‖v k i ω‖ ^ 2 ∂P := by
    have hv_ij {i j} (hi : i ∈ Finset.range (k + 1)) (hj : j ∈ Finset.range (k + 1)) :=
      memLp_two_integrable_inner (hv_lp2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (hv_lp2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    simp_rw [show ∀ ω, ‖∑ i ∈ Finset.range (k + 1), v k i ω‖ ^ 2 = ∑ i ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (k + 1), ⟪v k i ω, v k j ω⟫_ℝ from fun ω ↦ by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _]
    rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hv_ij hi hj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ hv_ij hi hj,
      Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun hni ↦ (hni hi).elim)]
    · simp_rw [real_inner_self_eq_norm_sq]
    · rcases lt_or_gt_of_ne hji.symm with hij | hji'
      · exact h_orth hij (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      · rw [integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_comm _ _)]
        exact h_orth hji' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hS_int (k : ℕ) : Integrable (fun ω ↦ ‖∑ i ∈ Finset.range (k + 1), v k i ω‖ ^ 2) P :=
    have hS_lp := memLp_finsetSum (Finset.range (k + 1))
      fun i hi ↦ hv_lp2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    (memLp_two_iff_integrable_sq_norm hS_lp.aestronglyMeasurable).mp hS_lp
  have hpt_bd (k : ℕ) (ω : Ω) : ‖x (k + 1) ω‖ ^ 2 ≤
      2 * ‖x0_term k ω‖ ^ 2 + 2 * ‖∑ i ∈ Finset.range (k + 1), v k i ω‖ ^ 2 := by
    rw [show x (k + 1) ω = x0_term k ω + ∑ i ∈ Finset.range (k + 1), v k i ω from
      randomDiffIter_eq_sum F G u x₀ k ω]
    have := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (x0_term k ω) (∑ i ∈ Finset.range (k + 1), v k i ω)) 2
    nlinarith [sq_nonneg (‖x0_term k ω‖ - ‖∑ i ∈ Finset.range (k + 1), v k i ω‖)]
  have hx_int2 (k : ℕ) : Integrable (fun ω ↦ ‖x k ω‖ ^ 2) P := by
    cases k with
    | zero => simp [x, randomDiffIter_zero]
    | succ k =>
      exact integrable_norm_sq_of_le (hx_sub (k + 1)).aestronglyMeasurable
        (((hx0_sq k).const_mul 2).add ((hS_int k).const_mul 2)) (hpt_bd k)
  have h_fs : IsFilterSeq mΩ ℱ := isFilterSeq_iff.mpr ⟨ℱ.le, fun _ _ hij ↦ ℱ.mono hij⟩
  have hx0_lim : Tendsto (fun k ↦ ∫ ω, ‖x0_term k ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hy_int := integrable_norm_sq_of_le (hB_eval 0 x₀).aestronglyMeasurable
      ((hB_int2 0).mul_const (‖x₀‖ ^ 2)) fun ω ↦ by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((B 0 ω).le_opNorm x₀) 2
    refine (((isLpqStable_iff.mp h_st).2.2.2 (fun _ ω ↦ B 0 ω x₀) (isAdaptiveSeq_iff.mpr ⟨h_fs,
      fun k ↦ (hB_eval 0 x₀).mono ((hσ_le 0).trans (ℱ.mono (Nat.zero_le k))) (ℱ.le k)⟩)
      (isLpBounded_iff.mpr ⟨by norm_num, fun _ ↦ by simpa [B] using hy_int,
        ∫ ω, ‖B 0 ω x₀‖ ^ 2 ∂P, fun _ ↦ by simp⟩) 0).2).congr fun k ↦ integral_congr_ae
      (ae_of_all _ fun ω ↦ by dsimp [x0_term]; rw [opProd_zero_eq_comp, Real.rpow_two])
  have hv_lim (i : ℕ) : Tendsto (fun k ↦ ∫ ω, ‖v k i ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    let w (m : ℕ) (ω : Ω) : X₁ := if m < i then 0 else G i ω (u i ω)
    have hlim_w := ((isLpqStable_iff.mp h_st).2.2.2 w (isAdaptiveSeq_iff.mpr ⟨h_fs, fun m ↦ by
      dsimp [w]; split_ifs with hmi
      · exact inL0Sub_iff.mpr ⟨ℱ.le m, aestronglyMeasurable_const⟩
      · exact (hGu_sub i).mono (ℱ.mono (le_of_not_gt hmi)) (ℱ.le m)⟩)
      (isLpBounded_iff.mpr ⟨by norm_num, fun m ↦ by
          dsimp [w]; split_ifs <;> [simp; simpa using (hGu_sq i).1],
        ∫ ω, ‖G i ω (u i ω)‖ ^ 2 ∂P, fun m ↦ by
          dsimp [w]; split_ifs <;> [simpa using integral_nonneg fun _ ↦ sq_nonneg _; simp]⟩) i).2
    refine hlim_w.congr fun k ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [v, w]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)), Real.rpow_two]
  let a_seq (i : ℕ) : ℝ := ∫ ω, ‖G i ω‖ ^ 2 ∂P
  let b_seq (k i : ℕ) : ℝ := if 0 < a_seq i then (∫ ω, ‖v k i ω‖ ^ 2 ∂P) / a_seq i else 0
  have hS_lim : Tendsto (fun k ↦ ∫ ω, ‖∑ i ∈ Finset.range (k + 1), v k i ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine (tendsto_sum_Ico_mul_of_bdd_tendsto_zero (γ := a_seq) (b := b_seq) 0
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hG_sum2 (fun i ↦ by
        dsimp [b_seq]; split_ifs with ha
        · simpa [zero_div] using (hv_lim i).div_const (a_seq i)
        · exact tendsto_const_nhds) (fun k i ↦ by
        dsimp [b_seq]; split_ifs with ha
        · rw [abs_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) ha.le)]
          exact (div_le_iff₀ ha).mpr ((hv_sq i k).2.trans ((mul_le_mul_of_nonneg_left
            (hGu_sq i).2 (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm))
        · rw [abs_zero]; positivity)).congr fun k ↦ ?_
    rw [hsum_eq k, Nat.Ico_zero_eq_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [b_seq]; split_ifs with ha
    · exact mul_div_cancel₀ _ ha.ne'
    · have ha0 := le_antisymm (not_lt.mp ha) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hGu0 := le_antisymm (by simpa [a_seq, ha0] using (hGu_sq i).2)
        (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [le_antisymm (by simpa [hGu0] using (hv_sq i k).2) (integral_nonneg fun _ ↦ sq_nonneg _),
        mul_zero]
  have hx_succ_lim : Tendsto (fun k ↦ ∫ ω, ‖x (k + 1) ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (g := fun k ↦ 2 * ∫ ω, ‖x0_term k ω‖ ^ 2 ∂P +
        2 * ∫ ω, ‖∑ i ∈ Finset.range (k + 1), v k i ω‖ ^ 2 ∂P)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hx0_sq k).const_mul 2) ((hS_int k).const_mul 2)]
        exact integral_mono (hx_int2 (k + 1))
          (((hx0_sq k).const_mul 2).add ((hS_int k).const_mul 2)) (hpt_bd k))
      (by simpa [add_zero] using (hx0_lim.const_mul 2).add (hS_lim.const_mul 2))
  exact isLpAsymptoticallyStable_iff.mpr ⟨by norm_num, fun k ↦ by
    simpa using hx_int2 k, by simpa using (tendsto_add_atTop_iff_nat 1).mp hx_succ_lim⟩
private theorem genSigma_eval_le_strongOp {Ω E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : Ω → E₁ →L[ℝ] E₂) (y : E₁) :
    genSigma (inferInstance : TopologicalSpace E₂) (fun ω ↦ T ω y) ≤
      genSigma (strongOpTopology E₁ E₂) T := by
  let : MeasurableSpace E₂ := borel E₂; have : BorelSpace E₂ := ⟨rfl⟩
  rw [genSigma_def, genSigma_def, ← strongOpBorel_def,
    show (fun ω ↦ T ω y) = (fun S : E₁ →L[ℝ] E₂ ↦ S y) ∘ T from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_eval_strongOp y).comap_le

/-- Lemma 3.1 (, `ZLCL-arXiv-2026-3-30.tex` L901–913): `L_2`-asymptotic
stability of `randomDiffIter F G u x₀` on the natural filtration `diffEqFiltration`. (Strictly
generalizes the source statement by omitting the redundant uniform bound `\sup_k E[‖G(k)‖^4] < ∞`
of `(\ref{ssafe1})` in favor of per-step integrability `E[‖G(k)‖^4] < ∞`.) -/
theorem lemma_wendingxing {Ω X₁ X₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℕ → Ω → X₁ →L[ℝ] X₁} {G : ℕ → Ω → X₂ →L[ℝ] X₁} {u : ℕ → Ω → X₂} (x₀ : X₁)
    (hF_elem : ∀ k, IsSOTRandomElement P (F k)) (hG_elem : ∀ k, IsSOTRandomElement P (G k))
    (hu_elem : ∀ k, IsNormRandomElement P (u k)) :
    let ℱ : Filtration ℕ mΩ := diffEqFiltration F G u
      (fun k ↦ strongOpBorel_def X₁ X₁ ▸ (isRandomElement_iff.mp (isSOTRandomElement_iff.mp
        (hF_elem k))).1)
      (fun k ↦ strongOpBorel_def X₂ X₁ ▸ (isRandomElement_iff.mp (isSOTRandomElement_iff.mp
        (hG_elem k))).1)
      (fun k ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp (hu_elem k))).1)
    Indep (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace X₂) (u k))
      (⨆ k : ℕ, (genSigma (strongOpTopology X₁ X₁) (F k) ⊔
        genSigma (strongOpTopology X₂ X₁) (G k))) P →
    IsMartingaleDiffSeq P ℱ u → IsLpBounded P 2 u →
    IsLpqStable P 2 2 ℱ (fun k ω ↦ ContinuousLinearMap.id ℝ X₁ - F k ω) →
    ∀ {γ : ℕ → ℝ}, (∀ k, 0 ≤ γ k) → Summable γ →
    (∀ k, Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ X₁ - F k ω‖ ^ 4) P) →
    (∀ k, P[fun ω ↦ ‖ContinuousLinearMap.id ℝ X₁ - F k ω‖ ^ 4 | prevSigma ℱ k] ≤ᵐ[P]
      fun _ ↦ 1 + γ k) →
    Summable (fun k ↦ ∫ ω, ‖G k ω‖ ^ 2 ∂P) → (∀ k, Integrable (fun ω ↦ ‖G k ω‖ ^ 4) P) →
    IsLpAsymptoticallyStable P 2 (randomDiffIter F G u x₀) := by
  intro ℱ h_indep hu_md hu_bdd h_st γ hγ_nn hγ_sum hF_int4 hF_cond4 hG_sum2 hG_int4
  let σFG (k : ℕ) :=
    genSigma (strongOpTopology X₁ X₁) (F k) ⊔ genSigma (strongOpTopology X₂ X₁) (G k)
  have hσ_sub (k) : σFG k ≤ mΩ := sup_le
    (inL0Sub_adjoint_apply_of_isSOTRandomElement (hF_elem k) 0).hm
    (inL0Sub_adjoint_apply_of_isSOTRandomElement (hG_elem k) 0).hm
  have hcont : Continuous[strongOpTopology X₁ X₁, strongOpTopology X₁ X₁]
      (fun T : X₁ →L[ℝ] X₁ ↦ ContinuousLinearMap.id ℝ X₁ - T) := by
    nth_rw 2 [strongOpTopology_def X₁ X₁]; rw [continuous_iInf_rng]; intro z
    rw [continuous_induced_rng]; let : TopologicalSpace (X₁ →L[ℝ] X₁) := strongOpTopology X₁ X₁
    exact continuous_const.sub (continuous_eval_strongOp z)
  exact lemma_wendingxing_general x₀
    (fun k ↦ by rw [diffEqFiltration_apply]; exact le_iSup₂_of_le k le_rfl le_sup_left)
    (fun k ↦ by rw [diffEqFiltration_apply]; exact le_iSup₂_of_le k le_rfl le_sup_right)
    hu_elem h_indep
    (fun k z ↦ ((hF_elem k).eval z).inL0Sub_genSigma.mono
      ((genSigma_eval_le_strongOp (F k) z).trans le_sup_left) (hσ_sub k))
    (fun k z ↦ (inL0Sub_adjoint_apply_of_isSOTRandomElement (hF_elem k) z).mono
      le_sup_left (hσ_sub k))
    (fun k y ↦ ((hG_elem k).eval y).inL0Sub_genSigma.mono
      ((genSigma_eval_le_strongOp (G k) y).trans le_sup_right) (hσ_sub k))
    (fun k ↦ (inL0Sub_of_measurable_strongOp (hF_elem k) (measurable_strongOp_opNorm.comp
      (strongOpBorel_def X₁ X₁ ▸ strongOpBorel_def X₁ X₁ ▸ @Continuous.borel_measurable _ _
        (strongOpTopology X₁ X₁) (strongOpTopology X₁ X₁) _ hcont))).mono le_sup_left (hσ_sub k))
    (fun k ↦ (inL0Sub_of_measurable_strongOp (hG_elem k) measurable_strongOp_opNorm).mono
      le_sup_right (hσ_sub k))
    hu_md hu_bdd h_st hγ_nn hγ_sum hF_int4 hF_cond4 hG_sum2 hG_int4

/-! ### 5. Theorem 3.1: mean-square & a.s. consistency (`L976–989`,
  App. A `L1455–1508`) -/

private theorem dingliyi1_drift_bounds {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {a b : ℕ → ℝ} {H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i}
    (hH_sot : ∀ k, IsSOTRandomElement P (fun ω ↦ diagOp fun i ↦ H k i ω))
    {ℱ : Filtration ℕ mΩ} {γ : ℕ → ℝ}
    (h_int4 : ∀ k, Integrable (fun ω ↦
      ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖ ^ 4) P)
    (h_cond4 : ∀ k, P[fun ω ↦
        ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖ ^ 4 |
          prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + γ k) :
    (∀ k, Integrable (fun ω ↦
        ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖ ^ 2) P) ∧
      (∀ k, P[fun ω ↦
          ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖ ^ 2 |
            prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ √(1 + γ k)) ∧
      (∀ k, Integrable (fun ω ↦ ‖a k • (diagOp fun i ↦ H k i ω).adjoint‖ ^ 4) P) := by
  let Hk (k : ℕ) (ω : Ω) := diagOp fun i ↦ H k i ω
  let F := algDriftOp A a b H
  let B (k : ℕ) (ω : Ω) := ContinuousLinearMap.id ℝ (NodeSpace V X) - F k ω
  let G (k : ℕ) (ω : Ω) := a k • (Hk k ω).adjoint
  let L := kroneckerId (X := X) (lapMatrix A)
  have hGn_sub (k) : InL0Sub P (genSigma (strongOpTopology _ _) (Hk k)) (fun ω ↦ ‖G k ω‖) := by
    simpa [G, norm_smul] using inL0Sub_const_smul |a k|
      (inL0Sub_of_measurable_strongOp (hH_sot k) measurable_strongOp_opNorm)
  have hB_sq_int (k) := sq_integrable_of_pow_four
    (inL0Sub_id_sub_algDriftOp_norm hA a b k (hH_sot k)).aestronglyMeasurable (h_int4 k)
  have hB_sq_cond (k) : P[fun ω ↦ ‖B k ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ √(1 + γ k) :=
    condExp_sq_le_sqrt_of_pow_four (fun _ ↦ sq_nonneg _)
      ((h_int4 k).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring))
      (by simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using h_cond4 k)
  have hG_norm4_bd (k : ℕ) (ω : Ω) :
      ‖G k ω‖ ^ 4 ≤ 3 * a k ^ 2 * (1 + b k ^ 2 * ‖L‖ ^ 2 + ‖B k ω‖ ^ 2) := by
    have hS_eq : a k • ((Hk k ω).adjoint ∘L Hk k ω) =
        ContinuousLinearMap.id ℝ (NodeSpace V X) - B k ω - b k • L := by
      simp [B, F, algDriftOp_apply, L, Hk]
    have hS_bd : ‖a k • ((Hk k ω).adjoint ∘L Hk k ω)‖ ≤ 1 + ‖B k ω‖ + |b k| * ‖L‖ := by
      rw [hS_eq]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add norm_id_le le_rfl))
        (by rw [norm_smul, Real.norm_eq_abs]))
    have hS_norm : ‖a k • ((Hk k ω).adjoint ∘L Hk k ω)‖ = |a k| * ‖Hk k ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, norm_adjoint_comp_self]
    have h1 : (|a k| * ‖Hk k ω‖ ^ 2) ^ 2 ≤ 3 * (1 + b k ^ 2 * ‖L‖ ^ 2 + ‖B k ω‖ ^ 2) := by
      have hsq := pow_le_pow_left₀ (by positivity) (hS_norm ▸ hS_bd) 2
      nlinarith [sq_abs (b k), sq_nonneg (1 - ‖B k ω‖), sq_nonneg (1 - |b k| * ‖L‖),
        sq_nonneg (‖B k ω‖ - |b k| * ‖L‖)]
    rw [show ‖G k ω‖ = |a k| * ‖Hk k ω‖ by simp [G, norm_smul, Real.norm_eq_abs],
      show (|a k| * ‖Hk k ω‖) ^ 4 = a k ^ 2 * (|a k| * ‖Hk k ω‖ ^ 2) ^ 2 by
        rw [mul_pow, ← sq_abs (a k)]; ring]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg (a k))).trans_eq (by ring)
  exact ⟨hB_sq_int, hB_sq_cond, fun k ↦
    (((integrable_const (1 + b k ^ 2 * ‖L‖ ^ 2)).add (hB_sq_int k)).const_mul
      (3 * a k ^ 2)).mono' ((hGn_sub k).aestronglyMeasurable.pow 4) (Eventually.of_forall fun ω ↦
        (Real.norm_of_nonneg (pow_nonneg (norm_nonneg (G k ω)) 4)).symm ▸ hG_norm4_bd k ω)⟩

/-- Theorem 3.1 (, `ZLCL-arXiv-2026-3-30.tex` L976–989): mean-square
consistency (I) and almost-sure strong consistency (II) of the decentralized online SGD
algorithm. -/
theorem theorem_dingliyi1 {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {a b : ℕ → ℝ} (hc2 : Condition2 a b)
    {H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i} {v : ℕ → Ω → PiLp 2 Y} (f₀ : X) (fInit : NodeSpace V X)
    (hA1 : Assumption1 P H v) :
    let ℱ : Filtration ℕ mΩ := algFiltration H v
      (fun k ↦ strongOpBorel_def (NodeSpace V X) (PiLp 2 Y) ▸ (isRandomElement_iff.mp
        (isSOTRandomElement_iff.mp ((isSOTRandomElement_diagOp_iff_stackedOp (fun i ↦ H k i)).mpr
          ((assumption1_iff.mp hA1).1 k)))).1)
      (fun k ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
        ((assumption1_iff.mp hA1).2.1 k))).1)
    Assumption2 P ℱ v → ∀ {γ : ℕ → ℝ}, (∀ k, 0 ≤ γ k) → Summable γ →
    (∀ k, Integrable (fun ω ↦
      ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖ ^ 4) P) →
    (∀ k, P[fun ω ↦
        ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖ ^ 4 |
          prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + γ k) →
    IsLpqStable P 2 2 ℱ
      (fun k ω ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω) →
    ((∀ k, Integrable (fun ω ↦ ‖diagOp (fun i ↦ H k i ω)‖ ^ 2) P) →
      (∃ C : ℝ, ∀ k, (∫ ω, ‖diagOp (fun i ↦ H k i ω)‖ ^ 2 ∂P) ≤ C) →
      IsMeanSquareConsistent P (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀) ∧
    (∀ {ρ₀ : ℝ}, 0 < ρ₀ → (∀ k, Integrable (fun ω ↦ ‖diagOp (fun i ↦ H k i ω)‖ ^ 2) P) →
      (∀ k, P[fun ω ↦ ‖diagOp (fun i ↦ H k i ω)‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ ρ₀) →
      IsAlmostSurelyConsistent P
        (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀) := by
  intro ℱ hA2 γ hγ_nn hγ_sum h_int4 h_cond4 h_st
  have hσH_le (k : ℕ) : genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
      (fun ω ↦ diagOp fun i ↦ H k i ω) ≤ ℱ k := by
    dsimp only [ℱ]; rw [algFiltration_apply]; exact le_iSup₂_of_le k le_rfl le_sup_left
  have hv_le (k : ℕ) : genSigma inferInstance (v k) ≤ ℱ k := by
    dsimp only [ℱ]; rw [algFiltration_apply]; exact le_iSup₂_of_le k le_rfl le_sup_right
  have hprev_eq (k : ℕ) : prevSigma ℱ k = ⨆ j < k, (genSigma (strongOpTopology (NodeSpace V X)
      (PiLp 2 Y)) (fun ω ↦ diagOp fun i ↦ H j i ω) ⊔ genSigma inferInstance (v j)) := by
    cases k with
    | zero => rw [prevSigma_zero]; exact le_antisymm bot_le (iSup₂_le fun _ hj ↦ by omega)
    | succ n =>
      rw [prevSigma_succ]; dsimp only [ℱ]; rw [algFiltration_apply]
      exact le_antisymm (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.lt_succ_of_le hj) le_rfl)
        (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.lt_succ_iff.mp hj) le_rfl)
  obtain ⟨hH_sot, hv_elem, h_indep_raw⟩ := assumption1_iff.mp hA1
  obtain ⟨hv_md, hv_lp2, βv, hβv_pos, hβv⟩ := assumption2_iff.mp hA2
  let Hk (k : ℕ) (ω : Ω) := diagOp fun i ↦ H k i ω
  have hHk_sot (k) := (isSOTRandomElement_diagOp_iff_stackedOp (fun i ↦ H k i)).mpr (hH_sot k)
  let σH (k : ℕ) := genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y)) (Hk k)
  have h_indep : Indep (⨆ k : ℕ, genSigma inferInstance (v k)) (⨆ k : ℕ, σH k) P :=
    (show (⨆ k : ℕ, σH k) = ⨆ k : ℕ, genSigma (strongOpTopology X (PiLp 2 Y))
        (fun ω ↦ stackedOp fun i ↦ H k i ω) from
      iSup_congr fun k ↦ genSigma_diagOp_eq_genSigma_stackedOp (fun i ↦ H k i)) ▸ h_indep_raw.symm
  let F := algDriftOp A a b H; let e := estError A a b H f₀ v fInit
  let B (j : ℕ) (ω : Ω) := ContinuousLinearMap.id ℝ (NodeSpace V X) - F j ω
  let G (k : ℕ) (ω : Ω) := a k • (Hk k ω).adjoint
  have hF_eval (k) (z : NodeSpace V X) := inL0Sub_algDriftOp_apply A a b k (hHk_sot k) z
  have hF_adj (k) (z : NodeSpace V X) : InL0Sub P (σH k) (fun ω ↦ (F k ω).adjoint z) :=
    (show (fun ω ↦ (F k ω).adjoint z) = fun ω ↦ F k ω z from funext fun ω ↦ by
      dsimp only [F]; rw [algDriftOp_apply, isSelfAdjoint_iff'.mp
        (isSelfAdjoint_algDriftOp_val hA (a k) (b k) (Hk k ω))]) ▸ hF_eval k z
  have hG_eval (k) (y : PiLp 2 Y) :=
    inL0Sub_const_smul (a k) (inL0Sub_adjoint_apply_of_isSOTRandomElement (hHk_sot k) y)
  have hHn_sub (k) := inL0Sub_of_measurable_strongOp (hHk_sot k) measurable_strongOp_opNorm
  have hBn_sub (k) := inL0Sub_id_sub_algDriftOp_norm hA a b k (hHk_sot k)
  have hGn_sub (k) : InL0Sub P (σH k) (fun ω ↦ ‖G k ω‖) := by
    simpa [G, norm_smul] using inL0Sub_const_smul |a k| (hHn_sub k)
  have hv_bdd : IsLpBounded P 2 v := isLpBounded_iff.mpr ⟨by norm_num, fun k ↦ by
    simpa using (memLp_two_iff_integrable_sq_norm (hv_lp2 k).aestronglyMeasurable).mp (hv_lp2 k),
    βv, fun k ↦ (integral_condExp (prevSigma_le_ambient ℱ k)).symm.trans_le
      (by simpa using integral_mono_ae integrable_condExp (integrable_const βv) (hβv k))⟩
  obtain ⟨hB_sq_int, hB_sq_cond, hG_int4⟩ :=
    dingliyi1_drift_bounds hA hHk_sot h_int4 h_cond4
  have he_sub (k) : InL0Sub P (prevSigma ℱ k) (e k) :=
    let ⟨hm, ha⟩ := inL0Sub_iff.mp
      (inL0Sub_randomDiffIter hσH_le hv_le hv_elem hF_eval hG_eval (fInit - onesTensor V f₀) k)
    inL0Sub_iff.mpr ⟨hm, ha.congr (Eventually.of_forall fun ω ↦
      (estError_eq_randomDiffIter A a b H f₀ v fInit k ω).symm)⟩
  have h_stab (hH_int : ∀ k, Integrable (fun ω ↦ ‖Hk k ω‖ ^ 2) P)
      (hC : ∃ C : ℝ, ∀ k, (∫ ω, ‖Hk k ω‖ ^ 2 ∂P) ≤ C) :
      (∀ k, Integrable (fun ω ↦ ‖e k ω‖ ^ 2) P) ∧
        Tendsto (fun k ↦ ∫ ω, ‖e k ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hC
    have hG_sum2 : Summable (fun k ↦ ∫ ω, ‖G k ω‖ ^ 2 ∂P) := Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
        rw [show (fun ω ↦ ‖G k ω‖ ^ 2) = fun ω ↦ a k ^ 2 * ‖Hk k ω‖ ^ 2 from funext fun ω ↦ by
          simp [G, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul,
          mul_comm (max C 0)]
        exact mul_le_mul_of_nonneg_left ((hC k).trans (le_max_left _ _)) (sq_nonneg _))
      ((condition2_iff.mp hc2).1.mul_left (max C 0))
    obtain ⟨_, hs1, hs2⟩ := isLpAsymptoticallyStable_iff.mp (lemma_wendingxing_general
      (fInit - onesTensor V f₀) hσH_le hv_le hv_elem h_indep hF_eval hF_adj hG_eval
      hBn_sub hGn_sub hv_md hv_bdd h_st hγ_nn hγ_sum h_int4 h_cond4 hG_sum2 hG_int4)
    have hae (k : ℕ) : (fun ω ↦ ‖randomDiffIter (algDriftOp A a b H) G v
        (fInit - onesTensor V f₀) k ω‖ ^ (2 : ℝ)) =ᵐ[P] fun ω ↦ ‖e k ω‖ ^ 2 :=
      ae_of_all _ fun ω ↦ by
        dsimp only [G, Hk]
        rw [← estError_eq_randomDiffIter A a b H f₀ v fInit k ω, Real.rpow_two]
    exact ⟨fun k ↦ (hs1 k).congr (hae k), hs2.congr fun k ↦ integral_congr_ae (hae k)⟩
  refine ⟨fun hH_int hC ↦ isMeanSquareConsistent_iff.mpr fun i ↦ ?_,
    fun {ρ₀} hρ₀ hH_int hH_cond ↦ ?_⟩
  · obtain ⟨he_int, he_lim⟩ := h_stab hH_int hC
    let π := ContinuousLinearMap.proj i ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ X)).toContinuousLinearMap
    have hi_le (k : ℕ) (ω : Ω) :
        ‖(decentralizedIter A a b H (measurementSeq H f₀ v) fInit k ω).ofLp i - f₀‖ ^ 2 ≤
          ‖e k ω‖ ^ 2 := by
      simpa [e, estError_apply] using pow_le_pow_left₀ (norm_nonneg _)
        (PiLp.norm_apply_le (e k ω) i) 2
    have hi_int (k : ℕ) := integrable_norm_sq_of_le ((show (fun ω ↦ (decentralizedIter A a b H
      (measurementSeq H f₀ v) fInit k ω).ofLp i - f₀) = fun ω ↦ π (e k ω) from funext fun ω ↦ by
        simp [π, e, estError_apply]) ▸
      π.continuous.comp_aestronglyMeasurable (he_sub k).aestronglyMeasurable) (he_int k) (hi_le k)
    exact ⟨hi_int, squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ integral_mono (hi_int k) (he_int k) (hi_le k)) he_lim⟩
  · obtain ⟨he_int, he_lim⟩ := h_stab hH_int ⟨ρ₀, fun k ↦
      (integral_condExp (prevSigma_le_ambient ℱ k)).symm.trans_le ((integral_mono_ae
        integrable_condExp (integrable_const ρ₀) (hH_cond k)).trans_eq (by simp))⟩
    have hcond_ineq (k : ℕ) : P[fun ω ↦ ‖e (k + 1) ω‖ ^ 2 | shiftFiltration ℱ k] ≤ᵐ[P]
        fun ω ↦ (1 + (1 / 2 : ℝ) * γ k) * ‖e k ω‖ ^ 2 - 0 + ρ₀ * βv * a k ^ 2 := by
      let F_tail := ⨆ j ≥ k, σH j; let V_tail := ⨆ j ≥ k, genSigma inferInstance (v j)
      let : MeasurableSpace Ω := mΩ
      have hCI := hprev_eq k ▸ condIndepTwo_tail_of_indep_sigma
        (fun j ↦ (hσH_le j).trans (ℱ.le j)) (fun j ↦ (hv_le j).trans (ℱ.le j)) h_indep.symm k
      have hF_tail_le : F_tail ≤ mΩ := iSup₂_le fun j _ ↦ (hσH_le j).trans (ℱ.le j)
      have hV_tail_le : V_tail ≤ mΩ := iSup₂_le fun j _ ↦ (hv_le j).trans (ℱ.le j)
      have he_sq_sub := inL0Sub_norm_pow (he_sub k) 2
      obtain ⟨hBe_bd_int, hBe_bd_ce⟩ := integrable_mul_condExp_le (C := 1 + (1 / 2 : ℝ) * γ k)
        le_rfl (prevSigma_le_ambient ℱ k) (fun _ ↦ sq_nonneg _) (hB_sq_int k)
        ((hB_sq_cond k).mono fun _ h ↦ h.trans ((Real.sqrt_le_sqrt
          (by nlinarith [sq_nonneg (γ k)])).trans_eq (Real.sqrt_sq (by linarith [hγ_nn k]))))
        (by linarith [hγ_nn k]) (fun _ ↦ sq_nonneg _) he_sq_sub (he_int k)
      have he_sq_ce : P[fun ω ↦ ‖e k ω‖ ^ 2 | prevSigma ℱ k] =ᵐ[P] fun ω ↦ ‖e k ω‖ ^ 2 := by
        obtain ⟨g', hg'_sm, _, hg'_eq⟩ := inL0Sub_sm_nn he_sq_sub (fun _ ↦ sq_nonneg _)
        filter_upwards [condExp_congr_ae hg'_eq, hg'_eq] with ω hc hm
        rw [hc, condExp_of_stronglyMeasurable (prevSigma_le_ambient ℱ k) hg'_sm
          ((he_int k).congr hg'_eq), hm]
      have hBe_asm := (((he_sub k).mono (prevSigma_le ℱ k) (ℱ.le k)).clm_apply (T := B k)
        fun z ↦ inL0Sub_const_sub z ((hF_eval k z).mono (hσH_le k) (ℱ.le k))).aestronglyMeasurable
      have hBe_pt (ω) : ‖B k ω (e k ω)‖ ^ 2 ≤ ‖B k ω‖ ^ 2 * ‖e k ω‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((B k ω).le_opNorm _) 2
      have hBe_int := integrable_norm_sq_of_le hBe_asm hBe_bd_int hBe_pt
      have hBe_ce : P[fun ω ↦ ‖B k ω (e k ω)‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P]
          fun ω ↦ (1 + (1 / 2 : ℝ) * γ k) * ‖e k ω‖ ^ 2 := by
        filter_upwards [condExp_mono (m := prevSigma ℱ k) hBe_int hBe_bd_int
          (Eventually.of_forall hBe_pt), hBe_bd_ce, he_sq_ce] with ω h1 h2 h3
        exact h1.trans (h2.trans_eq (by rw [h3]))
      have hv_sq_int := (memLp_two_iff_integrable_sq_norm (hv_lp2 k).aestronglyMeasurable).mp
        (hv_lp2 k)
      have hHv_int := (indepFun_of_inL0Sub (le_iSup σH k)
        (le_iSup (fun j ↦ genSigma _ (v j)) k) h_indep.symm (inL0Sub_pow (hHn_sub k) 2)
        (inL0Sub_norm_pow (hv_elem k).inL0Sub_genSigma 2) (hH_int k) hv_sq_int).1
      have hHv_ce := condExp_mul_le_of_condIndepTwo hCI hρ₀.le (fun _ ↦ sq_nonneg _)
        ((inL0Sub_pow (hHn_sub k) 2).mono (le_iSup₂_of_le k le_rfl le_rfl) hF_tail_le) (hH_int k)
        (hH_cond k) (fun _ ↦ sq_nonneg _) ((inL0Sub_norm_pow (hv_elem k).inL0Sub_genSigma 2).mono
          (le_iSup₂_of_le k le_rfl le_rfl) hV_tail_le) hv_sq_int (hβv k) hHv_int
      have hGv_asm := (((hv_elem k).inL0Sub_genSigma.mono (hv_le k) (ℱ.le k)).clm_apply (T := G k)
        fun y ↦ (hG_eval k y).mono (hσH_le k) (ℱ.le k)).aestronglyMeasurable
      have hGv_pt (ω) : ‖G k ω (v k ω)‖ ^ 2 ≤ a k ^ 2 * (‖Hk k ω‖ ^ 2 * ‖v k ω‖ ^ 2) := by
        have h1 : ‖G k ω (v k ω)‖ ≤ |a k| * ‖Hk k ω‖ * ‖v k ω‖ :=
          ((G k ω).le_opNorm _).trans_eq (by simp [G, norm_smul, Real.norm_eq_abs])
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by
          rw [mul_pow, mul_pow, sq_abs, mul_assoc])
      have hGv_int := integrable_norm_sq_of_le hGv_asm (hHv_int.const_mul (a k ^ 2)) hGv_pt
      have hGv_ce : P[fun ω ↦ ‖G k ω (v k ω)‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P]
          fun _ ↦ ρ₀ * βv * a k ^ 2 := by
        filter_upwards [condExp_mono hGv_int (hHv_int.const_mul (a k ^ 2))
            (Eventually.of_forall hGv_pt), condExp_smul (a k ^ 2)
            (fun ω ↦ ‖Hk k ω‖ ^ 2 * ‖v k ω‖ ^ 2) (prevSigma ℱ k), hHv_ce] with ω h1 h2 _
        refine h1.trans (h2 ▸ ?_)
        change a k ^ 2 * P[fun ω' ↦ ‖Hk k ω'‖ ^ 2 * ‖v k ω'‖ ^ 2 | prevSigma ℱ k] ω ≤ _
        nlinarith [sq_nonneg (a k)]
      have hBe_lp := (memLp_two_iff_integrable_sq_norm hBe_asm).mpr hBe_int
      have hGv_lp := (memLp_two_iff_integrable_sq_norm hGv_asm).mpr hGv_int
      have hin_int := memLp_two_integrable_inner hBe_lp hGv_lp
      have hin_ce : P[fun ω ↦ ⟪B k ω (e k ω), G k ω (v k ω)⟫_ℝ | prevSigma ℱ k] =ᵐ[P] 0 := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq (prevSigma_le_ambient ℱ k) hin_int
          (fun _ _ _ ↦ integrableOn_zero) (fun A hA_m _ ↦ ?_)
          stronglyMeasurable_zero.aestronglyMeasurable).symm
        simp only [integral_zero]; let Y_A := A.indicator (e k)
        have hT_eval (y : PiLp 2 Y) : InL0Sub P F_tail (fun ω ↦ (B k ω).adjoint (G k ω y)) :=
          ((hG_eval k y).mono (le_iSup₂_of_le k le_rfl le_rfl) hF_tail_le).clm_apply fun z ↦
            (funext fun ω ↦ by simp [B, adjoint_id] :
              (fun ω ↦ (B k ω).adjoint z) = fun ω ↦ z - (F k ω).adjoint z) ▸
            inL0Sub_const_sub z ((hF_adj k z).mono (le_iSup₂_of_le k le_rfl le_rfl) hF_tail_le)
        have hM_asm : AEStronglyMeasurable (fun ω ↦ ‖B k ω‖ * ‖G k ω‖) P :=
          (hBn_sub k).aestronglyMeasurable.mul (hGn_sub k).aestronglyMeasurable
        have hM_sq : Integrable (fun ω ↦ ‖‖B k ω‖ * ‖G k ω‖‖ ^ 2) P :=
          (integrable_sq_mul_sq_of_pow_four (hBn_sub k).aestronglyMeasurable
            (hGn_sub k).aestronglyMeasurable (h_int4 k) (hG_int4 k)).congr (Eventually.of_forall
              fun ω ↦ by dsimp only [B, F]; rw [Real.norm_of_nonneg (by positivity), mul_pow])
        have hBY : MemLp (fun ω ↦ B k ω (Y_A ω)) 2 P :=
          (hBe_lp.indicator (prevSigma_le_ambient ℱ k A hA_m).nullMeasurableSet).ae_eq
            (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [Y_A, hω])
        have hint0 := integral_inner_clm_eq_zero_of_condIndepTwo hCI
          (let ⟨hm, ha⟩ := inL0Sub_iff.mp (he_sub k); inL0Sub_iff.mpr ⟨hm, ha.indicator hA_m⟩)
          hT_eval ((memLp_two_iff_integrable_sq_norm hM_asm).mpr hM_sq)
          (fun ω ↦ (opNorm_comp_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))
          ((hv_elem k).inL0Sub_genSigma.mono (le_iSup₂_of_le k le_rfl le_rfl) hV_tail_le)
          (hv_lp2 k) ((isMartingaleDiffSeq_iff.mp hv_md).2.2 k)
          (hBY.norm.integrable_mul hGv_lp.norm)
        rw [← integral_indicator (prevSigma_le_ambient ℱ k _ hA_m), ← show (fun ω ↦
            ⟪B k ω (Y_A ω), G k ω (v k ω)⟫_ℝ) = A.indicator (fun ω ↦
            ⟪B k ω (e k ω), G k ω (v k ω)⟫_ℝ) from funext fun ω ↦ by
              by_cases hω : ω ∈ A <;> simp [Y_A, hω]]
        exact hint0.symm
      rw [← prevSigma_def, show (fun ω ↦ ‖e (k + 1) ω‖ ^ 2) = ((fun ω ↦ ‖B k ω (e k ω)‖ ^ 2) +
          (2 : ℝ) • fun ω ↦ ⟪B k ω (e k ω), G k ω (v k ω)⟫_ℝ) + fun ω ↦ ‖G k ω (v k ω)‖ ^ 2 from
        funext fun ω ↦ by
          dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [show e (k + 1) ω = B k ω (e k ω) + G k ω (v k ω) from by
            simpa [B, F, G, e] using estError_succ A a b H f₀ v fInit k ω, norm_add_sq_real]]
      filter_upwards [(condExp_add (hBe_int.add (hin_int.smul (2 : ℝ))) hGv_int
          (prevSigma ℱ k)).trans (EventuallyEq.add (condExp_add hBe_int
            (hin_int.smul (2 : ℝ)) (prevSigma ℱ k)) EventuallyEq.rfl), hBe_ce, hGv_ce,
        condExp_smul (2 : ℝ) (fun ω ↦ ⟪B k ω (e k ω), G k ω (v k ω)⟫_ℝ) (prevSigma ℱ k),
        hin_ce] with ω hadd h1 h3 hsm h2
      rw [hadd, Pi.add_apply, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply,
        mul_zero, add_zero]; linarith [add_le_add h1 h3]
    have h_fs : IsFilterSeq mΩ (shiftFiltration ℱ) :=
      isFilterSeq_iff.mpr ⟨(shiftFiltration ℱ).le, fun _ _ hij ↦ (shiftFiltration ℱ).mono hij⟩
    have h_adap (c : ℕ → ℝ) : IsAdaptiveSeq P (shiftFiltration ℱ) (fun k _ ↦ c k) :=
      isAdaptiveSeq_iff.mpr ⟨h_fs, fun k ↦
        inL0Sub_iff.mpr ⟨(shiftFiltration ℱ).le k, aestronglyMeasurable_const⟩⟩
    obtain ⟨⟨x_lim, hx_lim_asm, hx_lim_nn, hx_lim_t⟩, _⟩ := robbins_siegmund_lemmaA3
      (isAdaptiveSeq_iff.mpr ⟨h_fs, fun k ↦ by
        have he' := he_sub k; rw [prevSigma_def] at he'; exact inL0Sub_norm_pow he' 2⟩)
      (h_adap fun k ↦ (1 / 2 : ℝ) * γ k) (h_adap fun _ ↦ 0) (h_adap fun k ↦ ρ₀ * βv * a k ^ 2)
      he_int (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _)
      (fun k ↦ ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (hγ_nn k))
      (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
      (fun k ↦ ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg hρ₀.le hβv_pos.le) (sq_nonneg _))
      hcond_ineq (ae_of_all _ fun _ ↦
        (hγ_sum.mul_left (1 / 2 : ℝ)).add ((condition2_iff.mp hc2).1.mul_left (ρ₀ * βv)))
    have hfatou : ∫⁻ ω, ENNReal.ofReal (x_lim ω) ∂P ≤
        liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (‖e k ω‖ ^ 2) ∂P) atTop := by
      rw [lintegral_congr_ae (hx_lim_t.mono fun ω hω ↦
        ((ENNReal.continuous_ofReal.tendsto (x_lim ω)).comp hω).liminf_eq.symm)]
      exact lintegral_liminf_le' fun k ↦ (he_int k).aemeasurable.ennreal_ofReal
    have hlim_en : Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (‖e k ω‖ ^ 2) ∂P) atTop (𝓝 0) := by
      simp_rw [fun k ↦ (ofReal_integral_eq_lintegral_ofReal (he_int k)
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm]
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp he_lim
    rw [hlim_en.liminf_eq] at hfatou
    have hlim_zero : x_lim =ᵐ[P] 0 := by
      filter_upwards [(lintegral_eq_zero_iff' hx_lim_asm.aemeasurable.ennreal_ofReal).mp
        (nonpos_iff_eq_zero.mp hfatou), hx_lim_nn] with ω hω hnn
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hω) hnn
    exact isAlmostSurelyConsistent_iff.mpr fun i ↦ (by
      filter_upwards [hx_lim_t, hlim_zero] with ω ht h0; rw [h0] at ht
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp ht :
        ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖e k ω‖) atTop (𝓝 0)).mono fun ω hω ↦
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa [e, estError_apply] using PiLp.norm_apply_le (e k ω) i) hω
end Papers.arxiv_2303_11789
