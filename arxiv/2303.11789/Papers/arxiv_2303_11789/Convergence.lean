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

public import Papers.arxiv_2303_11789.DiffEqStability
public import Papers.arxiv_2303_11789.KeyLemmas
public import Papers.arxiv_2303_11789.RandomElements
public import Papers.arxiv_2303_11789.StabilityChain

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Convergence of Decentralized Online Inverse-Problem Learning (`arXiv:2303.11789v12`, Section 3.2)

This module formalizes the principal Section 3.2 stability and convergence results of Xiwei Zhang,
Tao Li, Yan Chen, and Qianyuan Long, *Decentralized Online Learning for Random Inverse Problems
Over Graphs* (`arXiv:2303.11789v12`):

- `Papers.arxiv_2303_11789.lemma_jihubiranshoulian`: Lemma 3.2,
  `L_2^2`-stability of `{I_{X^V} - D(k)}` w.r.t. `{ℱ(k)}` under ISTPE and repaired `Condition3`.
- `Papers.arxiv_2303_11789.theorem_vnknoklfl`: Theorem 3.2, mean-square
  and almost-sure strong consistency under the ISTPE condition, block conditional moments, and
  `E[‖I - 4 D(k)‖ | F(k-1)] ≤ 1 + Γ(k)`.
- `corollary_xiaosirendetuilun`: Corollary 3.1, i.i.d. specialization under bounded `‖H(0)‖ ≤
  ρ₀` a.s. and
  `∑_j E[‖H_j(0)x‖^2] > 0`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open ContinuousLinearMap (adjoint_adjoint adjoint_comp adjoint_id adjoint_inner_left
  adjoint_inner_right comp_apply id_apply isSelfAdjoint_iff' isSelfAdjoint_iff_isSymmetric
  le_opNorm norm_id_le opNorm_comp_le opNorm_le_bound reApplyInnerSelf_apply)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-! ### 1. Moment, polynomial, and SOT distribution helpers -/

section Helpers

private lemma norm_adjoint_comp_self_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] (S : E₁ →L[ℝ] E₂) :
    ‖S.adjoint ∘L S‖ = ‖S‖ ^ 2 := by
  refine le_antisymm ((opNorm_comp_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map, sq])) ?_
  have hbd : ‖S‖ ≤ Real.sqrt ‖S.adjoint ∘L S‖ :=
    opNorm_le_bound S (Real.sqrt_nonneg _) fun z ↦ ?_
  · exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  have hsq : ‖S z‖ ^ 2 ≤ ‖S.adjoint ∘L S‖ * ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ((S.adjoint ∘L S).le_opNorm z) (norm_nonneg z)).trans_eq
        (by ring))
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq
      (norm_nonneg _)]))

private lemma norm_pow_four_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E} (hS : IsSelfAdjoint S) :
    ‖S‖ ^ 4 = ‖S ^ 4‖ := by
  have hS2 : ‖S ^ 2‖ = ‖S‖ ^ 2 := by
    change ‖S ∘L S‖ = ‖S‖ ^ 2
    nth_rw 1 [← isSelfAdjoint_iff'.mp hS]
    exact norm_adjoint_comp_self_eq S
  have hS2_sa : IsSelfAdjoint (S ^ 2) := by
    rw [isSelfAdjoint_iff']
    change (S ∘L S).adjoint = S ∘L S
    rw [adjoint_comp, isSelfAdjoint_iff'.mp hS]
  have hS4 : ‖S ^ 4‖ = ‖S ^ 2‖ ^ 2 := by
    rw [show S ^ 4 = (S ^ 2) ^ 2 by rw [← pow_mul]]
    change ‖(S ^ 2) ∘L (S ^ 2)‖ = ‖S ^ 2‖ ^ 2
    nth_rw 1 [← isSelfAdjoint_iff'.mp hS2_sa]
    exact norm_adjoint_comp_self_eq (S ^ 2)
  rw [hS4, hS2]; ring

private lemma opNorm_pow_succ_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : ∀ n : ℕ, ‖T ^ (n + 1)‖ ≤ ‖T‖ ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      change ‖(T ^ (n + 1)) ∘L T‖ ≤ ‖T‖ ^ (n + 1) * ‖T‖
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        (opNorm_pow_succ_le T n) (norm_nonneg T))

private lemma one_sub_pow_four_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E) :
    (ContinuousLinearMap.id ℝ E - D) ^ 4 =
      (ContinuousLinearMap.id ℝ E - (4 : ℝ) • D) +
        ((6 : ℝ) • D ^ 2 - (4 : ℝ) • D ^ 3 + D ^ 4) := by
  ext x
  simp only [pow_succ, pow_zero, one_apply_eq_self, mul_apply_eq_comp, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_sub]
  module

private lemma isSelfAdjoint_smul_real_conv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (c • T) := by
  rw [isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [adjoint_inner_left, smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right,
    ← adjoint_inner_left, isSelfAdjoint_iff'.mp hT]

private lemma isSelfAdjoint_algDrift_conv {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (a b : ℝ) (S : NodeSpace V X →L[ℝ] PiLp 2 Y) :
    IsSelfAdjoint (a • (S.adjoint ∘L S) + b • kroneckerId (X := X) (lapMatrix A)) :=
  (isSelfAdjoint_smul_real_conv a
    (isSelfAdjoint_iff'.mpr (by rw [adjoint_comp, adjoint_adjoint]))).add
    (isSelfAdjoint_smul_real_conv b
      (isSelfAdjoint_iff_isSymmetric.mpr (isPositive_kroneckerId_lapMatrix hA).1))

private lemma condExp_pow_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} {U : Ω → ℝ}
    (hU_nn : ∀ ω, 0 ≤ U ω) {Q : ℕ} (hQ : 4 ≤ Q) (hU_int : Integrable (fun ω ↦ U ω ^ Q) P)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (hU_mom : (fun ω ↦ (P[fun ω' ↦ U ω' ^ Q | G] ω) ^ ((1 : ℝ) / (Q : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀)
    {r : ℕ} (hr1 : 1 ≤ r) (hrQ : r ≤ Q) :
    Integrable (fun ω ↦ U ω ^ r) P ∧ P[fun ω ↦ U ω ^ r | G] ≤ᵐ[P] fun _ ↦ ρ₀ ^ r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hQ)
  have hp : (1 : ℝ) ≤ (Q : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (by exact_mod_cast hrQ)
  have hUr_eq (ω : Ω) : U ω ^ r = (U ω ^ Q) ^ ((r : ℝ) / (Q : ℝ)) := by
    rw [← Real.rpow_natCast (U ω) r, ← Real.rpow_natCast (U ω) Q, ← Real.rpow_mul (hU_nn ω)]
    congr 1; field_simp [hQ_pos.ne']
  have hUr_int : Integrable (fun ω ↦ U ω ^ r) P := by
    refine ((integrable_const (1 : ℝ)).add hU_int).mono'
      (((Real.continuous_rpow_const (div_nonneg hr_pos.le hQ_pos.le)).comp_aestronglyMeasurable
        hU_int.aestronglyMeasurable).congr (ae_of_all _ fun ω ↦ (hUr_eq ω).symm))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hU_nn ω) r)]; change U ω ^ r ≤ 1 + U ω ^ Q
    by_cases h1 : U ω ≤ 1
    · linarith [pow_le_one₀ (n := r) (hU_nn ω) h1, pow_nonneg (hU_nn ω) Q]
    · linarith [pow_le_pow_right₀ (le_of_not_ge h1) hrQ]
  have hUr_Q : (fun ω ↦ ‖U ω ^ r‖ ^ ((Q : ℝ) / (r : ℝ))) = fun ω ↦ U ω ^ Q := by
    ext ω
    rw [Real.norm_of_nonneg (pow_nonneg (hU_nn ω) r), ← Real.rpow_natCast (U ω) r,
      ← Real.rpow_mul (hU_nn ω), mul_div_cancel₀ _ hr_pos.ne', Real.rpow_natCast]
  have hjensen : (fun ω ↦ ‖P[fun ω' ↦ U ω' ^ r | G] ω‖ ^ ((Q : ℝ) / (r : ℝ))) ≤ᵐ[P]
      P[fun ω ↦ U ω ^ Q | G] := by
    simpa only [hUr_Q] using
      Integrable.norm_condExp_rpow_le (m := G) (μ := P) hp (f := fun ω ↦ U ω ^ r)
        (by rwa [hUr_Q])
  refine ⟨hUr_int, ?_⟩
  filter_upwards [condExp_nonneg (ae_of_all _ fun ω ↦ pow_nonneg (hU_nn ω) r),
    condExp_nonneg (ae_of_all _ fun ω ↦ pow_nonneg (hU_nn ω) Q), hjensen, hU_mom] with
    ω h0r h0Q hj hm
  have hQ_le : P[fun ω' ↦ U ω' ^ Q | G] ω ≤ ρ₀ ^ Q := by
    have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg h0Q _) hm hQ_pos.le
    rwa [← Real.rpow_mul h0Q, one_div_mul_cancel hQ_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hp1
  have hrp : (P[fun ω' ↦ U ω' ^ r | G] ω) ^ ((Q : ℝ) / (r : ℝ)) ≤
      (ρ₀ ^ r) ^ ((Q : ℝ) / (r : ℝ)) := by
    have heq : (ρ₀ ^ r) ^ ((Q : ℝ) / (r : ℝ)) = ρ₀ ^ Q := by
      rw [← Real.rpow_natCast ρ₀ r, ← Real.rpow_mul hρ.le, mul_div_cancel₀ _ hr_pos.ne',
        Real.rpow_natCast]
    rw [heq, ← Real.norm_of_nonneg h0r]; exact hj.trans hQ_le
  exact (Real.rpow_le_rpow_iff h0r (pow_nonneg hρ.le r) (div_pos hQ_pos hr_pos)).mp hrp

private lemma add_pow_le_two_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℕ) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  have h1 : (x + y) ^ r ≤ (2 * max x y) ^ r :=
    pow_le_pow_left₀ (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) r
  rw [mul_pow] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  cases le_total x y with
  | inl h => rw [max_eq_right h]; linarith [pow_nonneg hx r]
  | inr h => rw [max_eq_left h]; linarith [pow_nonneg hy r]

private lemma measurable_strongOp_algDrift_conv {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (a b : ℝ) :
    @Measurable (NodeSpace V X →L[ℝ] PiLp 2 Y) ℝ
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (@borel ℝ inferInstance)
      (fun S ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
        (a • (S.adjoint ∘L S) + b • kroneckerId (X := X) (lapMatrix A))‖) :=
  measurable_strongOp_id_sub_algDriftOp_norm hA a b

private noncomputable def singleNode {V X : Type*} [DecidableEq V]
    [SeminormedAddCommGroup X] (j : V) (x : X) : NodeSpace V X :=
  WithLp.toLp 2 (Pi.single j x)

private lemma singleNode_ofLp_apply {V X : Type*} [DecidableEq V]
    [SeminormedAddCommGroup X] (j i : V) (x : X) :
    (singleNode j x).ofLp i = if i = j then x else 0 := by
  simp [singleNode]

private lemma norm_singleNode {V X : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup X] (j : V) (x : X) :
    ‖singleNode j x‖ = ‖x‖ := by
  have hsq : ‖singleNode j x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)).trans
      (by simp [singleNode_ofLp_apply])
    simp [singleNode_ofLp_apply, hij]
  nlinarith [norm_nonneg (singleNode j x), norm_nonneg x]

private lemma diagOp_adjoint_comp_singleNode {V X : Type*} [Fintype V] [DecidableEq V]
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) (j : V) (x : X) :
    (((diagOp H).adjoint ∘L diagOp H) (singleNode j x)).ofLp j = (H j).adjoint (H j x) := by
  rw [comp_apply, diagOp_adjoint_ofLp_apply, diagOp_ofLp_apply, singleNode_ofLp_apply]
  simp

private lemma norm_adjoint_comp_apply_le {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) (j : V) (x : X) :
    ‖(H j).adjoint (H j x)‖ ≤ ‖diagOp H‖ ^ 2 * ‖x‖ := by
  classical
  have h1 : ‖(H j).adjoint (H j x)‖ ≤ ‖((diagOp H).adjoint ∘L diagOp H) (singleNode j x)‖ := by
    rw [← diagOp_adjoint_comp_singleNode H j x]
    exact PiLp.norm_apply_le _ j
  have h2 := ((diagOp H).adjoint ∘L diagOp H).le_opNorm (singleNode j x)
  rw [norm_adjoint_comp_self_eq, norm_singleNode] at h2
  exact h1.trans h2

private lemma genSigma_algDrift_norm_le {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (a b : ℝ)
    {T : Ω → NodeSpace V X →L[ℝ] PiLp 2 Y} (hT : IsSOTRandomElement P T) :
    AEStronglyMeasurable (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
      (a • ((T ω).adjoint ∘L T ω) + b • kroneckerId (X := X) (lapMatrix A))‖) P := by
  have hTm : @Measurable Ω (NodeSpace V X →L[ℝ] PiLp 2 Y) mΩ
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) T :=
    strongOpBorel_def (NodeSpace V X) (PiLp 2 Y) ▸
      (isRandomElement_iff.mp (isSOTRandomElement_iff.mp hT)).1
  have hm := BorelSpace.measurable_eq (α := ℝ) ▸
    (measurable_strongOp_algDrift_conv (V := V) (X := X) (Y := Y) hA a b).comp hTm
  exact hm.aestronglyMeasurable

private noncomputable def projNode {V X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (j : V) : NodeSpace V X →L[ℝ] X := ContinuousLinearMap.proj j ∘L
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ X)).toContinuousLinearMap
private lemma projNode_apply {V X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : V) (z : NodeSpace V X) : projNode j z = z.ofLp j := rfl

private lemma block_sum_b_props {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc2 : Condition2 a b)
    (hc3 : Condition3 a b) {h : ℕ} (hh : 0 < h) :
    let c : ℕ → ℝ := fun k ↦ ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), b s;
    (∀ k, 0 ≤ c k) ∧ Tendsto c atTop (𝓝 0) ∧ ¬Summable c ∧ ∀ k, c k ≤ (h : ℝ) * b k := by
  intro c; obtain ⟨ha_pos, hb_pos, _, hb_anti⟩ := condition1_iff.mp hc1
  obtain ⟨ha2, hb2⟩ := condition2_iff.mp hc2; obtain ⟨ha_div, C₁, _, hcoup⟩ := condition3_iff.mp hc3
  have hc_nn k : 0 ≤ c k := Finset.sum_nonneg fun _ _ ↦ (hb_pos _).le
  have hc_le k : c k ≤ (h : ℝ) * b k := (Finset.sum_le_sum fun _ hs ↦ hb_anti
    ((Nat.le_mul_of_pos_right k hh).trans (Finset.mem_Ico.mp hs).1)).trans_eq (by
      rw [Finset.sum_const, Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left, nsmul_eq_mul])
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      hb2.tendsto_atTop_zero).congr fun k ↦ Real.sqrt_sq (hb_pos k).le
  have hsum_blk M : ∑ k ∈ Finset.range M, c k = ∑ s ∈ Finset.range (M * h), b s := by
    induction M with
    | zero => simp
    | succ M ih =>
      dsimp only [c]
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, ← Nat.Ico_zero_eq_range,
        ← Nat.Ico_zero_eq_range]
      exact Finset.sum_Ico_consecutive b (Nat.zero_le _) (Nat.le_add_right _ _)
  refine ⟨hc_nn, squeeze_zero hc_nn hc_le (by simpa [mul_zero] using hb_lim.const_mul (h : ℝ)),
    fun hc_sum ↦ ha_div (Summable.of_nonneg_of_le (fun k ↦ (ha_pos k).le) (fun k ↦ by
      have hba : a k - b k ≤ |b k - a k| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [hba.trans ((le_max_right _ _).trans (hcoup k))]) (((ha2.add hb2).mul_left C₁).add
      (summable_of_sum_range_le (c := ∑' k, c k) (fun s ↦ (hb_pos s).le) fun N ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (f := b) (fun s hs ↦ Finset.mem_range.mpr
          ((Finset.mem_range.mp hs).trans_le (Nat.le_mul_of_pos_right N hh))) fun _ _ _ ↦
          (hb_pos _).le).trans ((hsum_blk N).symm.le.trans (hc_sum.sum_le_tsum (Finset.range N)
          fun k _ ↦ hc_nn k))))), hc_le⟩

private lemma jihubiranshoulian_coord_decomp {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A : Matrix V V ℝ}
    {b : ℕ → ℝ} (a : ℕ → ℝ) {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H)
    {Hbar : V → X →L[ℝ] X} {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (hHm : HasHMom P ℱ H h ρ₀) {i : ℕ} {x_i : Ω → NodeSpace V X}
    (hx_sub : InL0Sub P (prevSigma ℱ (i * h)) x_i) (hx_mem : MemLp x_i 2 P)
    {HH : NodeSpace V X →L[ℝ] NodeSpace V X}
    (hHH_eq : HH = diagOp (fun j ↦ (h : ℝ)⁻¹ • Hbar j) + kroneckerId (lapMatrix A)) :
    let c_i : ℝ := ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), b s
    let μ_i : Ω → NodeSpace V X := fun ω ↦ c_i • HH (x_i ω) -
      ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
        (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
            diagOp fun j ↦ H s j ω') (x_i ω') | prevSigma ℱ (i * h)] ω +
          b s • kroneckerId (lapMatrix A) (x_i ω))
    MemLp μ_i 2 P ∧ (∀ (j : V) (s : ℕ), s ∈ Finset.Ico (i * h) ((i + 1) * h) →
        MemLp (P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x_i ω').ofLp j)) |
          prevSigma ℱ (i * h)]) 2 P ∧
        ∫ ω, ‖P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x_i ω').ofLp j)) |
          prevSigma ℱ (i * h)] ω‖ ^ 2 ∂P ≤ ρ₀ ^ 2 * ∫ ω, ‖x_i ω‖ ^ 2 ∂P) ∧
      (∀ᵐ ω ∂P, ∀ j : V, (μ_i ω).ofLp j = ((h : ℝ)⁻¹ * c_i) • (Hbar j ((x_i ω).ofLp j) -
          ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
            P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x_i ω').ofLp j)) |
              prevSigma ℱ (i * h)] ω) +
        ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), ((h : ℝ)⁻¹ * c_i - a s) •
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x_i ω').ofLp j)) |
            prevSigma ℱ (i * h)] ω) := by
  intro c_i μ_i; let G_i := prevSigma ℱ (i * h); let I := Finset.Ico (i * h) ((i + 1) * h)
  have : SigmaFinite (P.trim (prevSigma_le_ambient ℱ (i * h))) := inferInstance
  let φ_full s ω := ((diagOp fun j ↦ H s j ω).adjoint ∘L diagOp fun j ↦ H s j ω) (x_i ω)
  have hφ_full s (hs : s ∈ I) := diagOp_self_apply_memLp hHa hh hρ hHm
    (prevSigma_mono ℱ (Finset.mem_Ico.mp hs).1) hx_sub hx_mem
  have hφ_j (j : V) s ω : projNode j (φ_full s ω) = (H s j ω).adjoint (H s j ω ((x_i ω).ofLp j))
      := by simp only [φ_full, projNode_apply, comp_apply, diagOp_adjoint_ofLp_apply,
    diagOp_ofLp_apply]
  refine ⟨block_cond_drift_memLp hHa hh hρ hHm HH c_i hx_sub hx_mem, fun j s hs ↦ ?_,
    (Finset.univ.eventually_all.mpr fun j _ ↦ ?_).mono fun ω hω j ↦ hω j (Finset.mem_univ j)⟩
  · have hmj := clm_memLp (projNode j) (hφ_full s hs).2.1
    dsimp only [φ_full] at hφ_j; simp_rw [hφ_j j s] at hmj
    obtain ⟨hc_mem, hc_int⟩ := integral_condExp_sq_le G_i hmj
    exact ⟨hc_mem, hc_int.trans ((integral_mono (memLp_sq hmj) (memLp_sq (hφ_full s hs).2.1)
      fun ω ↦ by
        rw [← hφ_j j s ω, projNode_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (φ_full s ω) j) 2).trans
      (hφ_full s hs).2.2)⟩
  · filter_upwards [I.eventually_all.mpr fun s hs ↦ (condExp_congr_ae (ae_of_all _ fun ω' ↦
      (hφ_j j s ω').symm)).trans ((projNode j).comp_condExp_comm (m := G_i)
        ((hφ_full s hs).2.1.integrable one_le_two)).symm] with ω hce_ω
    have hμ_eq : μ_i ω = c_i • diagOp (fun l ↦ (h : ℝ)⁻¹ • Hbar l) (x_i ω) -
        ∑ s ∈ I, a s • P[φ_full s | G_i] ω := by
      dsimp only [μ_i, φ_full]
      rw [hHH_eq, add_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      exact add_sub_add_right_eq_sub _ _ _
    have hsum_j : ∑ s ∈ I, projNode j (a s • P[φ_full s | G_i] ω) = ∑ s ∈ I,
        a s • P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x_i ω').ofLp j)) | G_i] ω :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [map_smul]; dsimp only [φ_full]; exact congrArg (a s • ·) (hce_ω s hs).symm
    rw [← projNode_apply j, hμ_eq, map_sub, map_smul, map_sum, projNode_apply, diagOp_ofLp_apply,
      smul_apply, smul_smul, mul_comm c_i (h : ℝ)⁻¹, hsum_j, smul_sub, Finset.smul_sum]
    simp only [sub_smul, Finset.sum_sub_distrib, sub_add_sub_cancel]; rfl

private lemma jihubiranshoulian_mu_sq_le {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A : Matrix V V ℝ}
    {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc3 : Condition3 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {Hbar : V → X →L[ℝ] X}
    {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀)
    {HH : NodeSpace V X →L[ℝ] NodeSpace V X}
    (hHH_eq : HH = diagOp (fun j ↦ (h : ℝ)⁻¹ • Hbar j) + kroneckerId (lapMatrix A))
    (x : ℕ → Ω → NodeSpace V X) (hx_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x)
    (hx_bdd : IsLpBounded P 2 x) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ i : ℕ,
      let c_i : ℝ := ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), b s
      let μ_i : Ω → NodeSpace V X := fun ω ↦ c_i • HH (x i ω) -
        ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
          (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
              diagOp fun j ↦ H s j ω') (x i ω') | prevSigma ℱ (i * h)] ω +
            b s • kroneckerId (lapMatrix A) (x i ω))
      MemLp μ_i 2 P ∧ ∫ ω, ‖μ_i ω‖ ^ 2 ∂P ≤ 2 * b i ^ 2 *
        (∑ j : V, ∫ ω, ‖Hbar j ((x i ω).ofLp j) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x i ω').ofLp j)) |
            prevSigma ℱ (i * h)] ω‖ ^ 2 ∂P) + K₂ * (a i ^ 2 + b i ^ 2) ^ 2 := by
  obtain ⟨_, hb_pos, _, hb_anti⟩ := condition1_iff.mp hc1
  obtain ⟨C₂, hC₂, h_coup⟩ := lemmaA11_of_condition3 hc1 hc3 h hh
  obtain ⟨_, _, Cx, hCx⟩ := isLpBounded_iff.mp hx_bdd
  have hx_mem i := memLp_of_isAdaptive_isLpBounded hx_ad hx_bdd i
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  refine ⟨2 * (h : ℝ) ^ 2 * (Fintype.card V : ℝ) * C₂ * ρ₀ ^ 2 * max Cx 0, by positivity,
    fun i ↦ ?_⟩
  intro c_i μ_i
  obtain ⟨hμ_mem, hφ_bnd, hae⟩ := jihubiranshoulian_coord_decomp (A := A) (b := b) a hHa
    (Hbar := Hbar) hh hρ hHm ((isAdaptiveSeq_iff.mp hx_ad).2 i) (hx_mem i) hHH_eq
  refine ⟨hμ_mem, ?_⟩; let I := Finset.Ico (i * h) ((i + 1) * h)
  have hcard : (I.card : ℝ) = h := by rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
  have hc_le : c_i ≤ (h : ℝ) * b i := (Finset.sum_le_sum fun _ hs ↦ hb_anti
    ((Nat.le_mul_of_pos_right i hh).trans (Finset.mem_Ico.mp hs).1)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  let Pψ s j ω :=
    P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x i ω').ofLp j)) | prevSigma ℱ (i * h)] ω
  let E_j j ω := Hbar j ((x i ω).ofLp j) - ∑ s ∈ I, Pψ s j ω
  have hEj_mem j : MemLp (E_j j) 2 P := (clm_memLp (Hbar j) (clm_memLp (projNode j)
    (hx_mem i))).sub (memLp_two_sum I fun s hs ↦ (hφ_bnd j s hs).1)
  have hhc_nn : 0 ≤ (h : ℝ)⁻¹ * c_i :=
    mul_nonneg (inv_nonneg.mpr hh_pos.le) (Finset.sum_nonneg fun _ _ ↦ (hb_pos _).le)
  have hhc_le : (h : ℝ)⁻¹ * c_i ≤ b i :=
    (mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr hh_pos.le)).trans_eq (by field_simp)
  have hrhs j : Integrable (fun ω ↦ 2 * b i ^ 2 * ‖E_j j ω‖ ^ 2 +
      2 * (h : ℝ) * C₂ * (a i ^ 2 + b i ^ 2) ^ 2 * ∑ s ∈ I, ‖Pψ s j ω‖ ^ 2) P :=
    ((memLp_sq (hEj_mem j)).const_mul _).add
      ((integrable_finsetSum I fun s hs ↦ memLp_sq (hφ_bnd j s hs).1).const_mul _)
  refine (integral_mono_ae (memLp_sq hμ_mem) (integrable_finsetSum Finset.univ fun j _ ↦ hrhs j)
    (hae.mono fun ω hω ↦ ?_)).trans ?_
  · change ‖μ_i ω‖ ^ 2 ≤ _; rw [PiLp.norm_sq_eq_of_L2 (fun _ : V ↦ X) (μ_i ω)]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [hω j]; refine (norm_add_sq_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg hhc_nn, mul_pow, ← mul_assoc]; dsimp [E_j, Pψ, I]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hhc_nn hhc_le 2) zero_le_two) (sq_nonneg _)
    · have hcs := (sq_sum_le_card_mul_sum_sq (s := I)
        (f := fun s ↦ ‖((h : ℝ)⁻¹ * c_i - a s) • Pψ s j ω‖)).trans_eq (by rw [hcard])
      have hsum : ∑ s ∈ I, ‖((h : ℝ)⁻¹ * c_i - a s) • Pψ s j ω‖ ^ 2 ≤
          C₂ * (a i ^ 2 + b i ^ 2) ^ 2 * ∑ s ∈ I, ‖Pψ s j ω‖ ^ 2 := by
        refine (Finset.sum_le_sum (g := fun s ↦ C₂ * (a i ^ 2 + b i ^ 2) ^ 2 * ‖Pψ s j ω‖ ^ 2)
          fun s hs ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← one_div]
        exact mul_le_mul_of_nonneg_right ((h_coup i s hs).trans (mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (a i * b i)] : a i ^ 4 + b i ^ 4 ≤ (a i ^ 2 + b i ^ 2) ^ 2)
          hC₂.le)) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I _) 2
        ).trans (hcs.trans (mul_le_mul_of_nonneg_left hsum hh_pos.le))) zero_le_two).trans_eq
        (by ring)
  · have hxi : ∫ ω, ‖x i ω‖ ^ 2 ∂P ≤ Cx := by simpa using hCx i
    rw [integral_finsetSum Finset.univ fun j _ ↦ hrhs j]
    refine (Finset.sum_le_sum (g := fun j ↦ 2 * b i ^ 2 * ∫ ω, ‖E_j j ω‖ ^ 2 ∂P +
      2 * (h : ℝ) ^ 2 * C₂ * ρ₀ ^ 2 * max Cx 0 * (a i ^ 2 + b i ^ 2) ^ 2)
      fun j _ ↦ ?_).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        dsimp [E_j, Pψ, I]; ring)
    rw [integral_add ((memLp_sq (hEj_mem j)).const_mul _) ((integrable_finsetSum I fun s hs ↦
        memLp_sq (hφ_bnd j s hs).1).const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum I fun s hs ↦ memLp_sq (hφ_bnd j s hs).1]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun s hs ↦
      (hφ_bnd j s hs).2.trans (mul_le_mul_of_nonneg_left (hxi.trans (le_max_left _ _))
        (sq_nonneg _))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]))
      (by positivity)).trans_eq (by ring))

private lemma jihubiranshoulian_cond {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A : Matrix V V ℝ} {a b : ℕ → ℝ}
    (hc1 : Condition1 a b) (hc2 : Condition2 a b) (hc3 : Condition3 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {Hbar : V → X →L[ℝ] X}
    {h : ℕ} (hh : 0 < h)
    (h_exc : ∀ x : ℕ → Ω → X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x →
      IsLpBounded P 2 x → ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀)
    {HH : NodeSpace V X →L[ℝ] NodeSpace V X} (hHH : IsStrictlyPositive HH)
    (hHH_eq : HH = diagOp (fun j ↦ (h : ℝ)⁻¹ • Hbar j) + kroneckerId (lapMatrix A))
    (x : ℕ → Ω → NodeSpace V X) (hx_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x)
    (hx_bdd : IsLpBounded P 2 x) (m : ℕ) :
    let c : ℕ → ℝ := fun k ↦ ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), b s
    Tendsto (fun k ↦ ∑ i ∈ Finset.Ico m (k + 1),
      (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - c j • HH) k (i + 1)
        (c i • HH (x i ω) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
          (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
              diagOp fun j ↦ H s j ω') (x i ω') | prevSigma ℱ (i * h)] ω +
            b s • kroneckerId (lapMatrix A) (x i ω)))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
  intro c; obtain ⟨_, hb_pos, _, _⟩ := condition1_iff.mp hc1
  obtain ⟨ha_sum, hb_sum⟩ := condition2_iff.mp hc2
  obtain ⟨hc_nn, hc_zero, hc_div, _⟩ := block_sum_b_props hc1 hc2 hc3 hh
  obtain ⟨_, hx_sq_int, Cx, hCx⟩ := isLpBounded_iff.mp hx_bdd
  have hx_mem i := memLp_of_isAdaptive_isLpBounded hx_ad hx_bdd i
  let u i := ∑ j : V, ∫ ω, ‖Hbar j ((x i ω).ofLp j) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
    P[fun ω' ↦ (H s j ω').adjoint (H s j ω' ((x i ω').ofLp j)) | prevSigma ℱ (i * h)] ω‖ ^ 2 ∂P
  have hu_nn i : 0 ≤ u i := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hu_sum : Summable u := summable_sum fun j _ ↦ h_exc (fun i ω ↦ (x i ω).ofLp j)
    (isAdaptiveSeq_iff.mpr ⟨(isAdaptiveSeq_iff.mp hx_ad).1, fun i ↦ inL0Sub_iff.mpr
      ⟨((isAdaptiveSeq_iff.mp hx_ad).2 i).hm, (projNode j).continuous.comp_aestronglyMeasurable
        (inL0Sub_iff.mp ((isAdaptiveSeq_iff.mp hx_ad).2 i)).2⟩⟩)
    (isLpBounded_two_of_memLp (fun i ↦ clm_memLp (projNode j) (hx_mem i)) (C := max Cx 0)
      fun i ↦ (integral_mono (memLp_sq (clm_memLp (projNode j) (hx_mem i)))
        (by simpa using hx_sq_int i) fun ω ↦
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x i ω) j) 2).trans
        ((by simpa using hCx i : ∫ ω, ‖x i ω‖ ^ 2 ∂P ≤ Cx).trans (le_max_left _ _))) j
  obtain ⟨K₂, hK₂, hμ_bnd⟩ :=
    jihubiranshoulian_mu_sq_le hc1 hc3 hHa hh hρ hHm hHH_eq x hx_ad hx_bdd
  let B j := ContinuousLinearMap.id ℝ (NodeSpace V X) - c j • HH
  let μ i ω := c i • HH (x i ω) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), (a s • P[fun ω' ↦
    ((diagOp fun j ↦ H s j ω').adjoint ∘L diagOp fun j ↦ H s j ω') (x i ω') |
      prevSigma ℱ (i * h)] ω + b s • kroneckerId (lapMatrix A) (x i ω))
  let γμ i := (∫ ω, ‖μ i ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)
  have hγ_nn i : 0 ≤ γμ i := Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
  have hγ_le i :
      γμ i ≤ Real.sqrt 2 * (1 / 2) * (b i ^ 2 + u i) + Real.sqrt K₂ * (a i ^ 2 + b i ^ 2) := by
    have hμ_le : ∫ ω, ‖μ i ω‖ ^ 2 ∂P ≤ 2 * b i ^ 2 * u i + K₂ * (a i ^ 2 + b i ^ 2) ^ 2 :=
      (hμ_bnd i).2
    have hadd := add_sq (Real.sqrt (2 * b i ^ 2 * u i)) (Real.sqrt (K₂ * (a i ^ 2 + b i ^ 2) ^ 2))
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hadd
    have h1 : γμ i ≤ Real.sqrt (2 * b i ^ 2 * u i) + Real.sqrt (K₂ * (a i ^ 2 + b i ^ 2) ^ 2) := by
      dsimp [γμ]; rw [← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_sqrt hμ_le).trans ((Real.sqrt_le_left (by positivity)).mpr ?_)
      linarith [hadd, mul_nonneg (Real.sqrt_nonneg (2 * b i ^ 2 * u i))
        (Real.sqrt_nonneg (K₂ * (a i ^ 2 + b i ^ 2) ^ 2))]
    have h2 : Real.sqrt (2 * b i ^ 2 * u i) ≤ Real.sqrt 2 * (1 / 2) * (b i ^ 2 + u i) := by
      rw [mul_assoc, Real.sqrt_mul zero_le_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
        (hb_pos i).le]
      have hle : 2 * (b i * Real.sqrt (u i)) ≤ b i ^ 2 + u i := by
        linarith [sq_nonneg (b i - Real.sqrt (u i)), Real.sq_sqrt (hu_nn i)]
      linarith [mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)]
    rw [Real.sqrt_mul hK₂, Real.sqrt_sq (by positivity)] at h1; linarith
  have hγ_sum : Summable γμ := Summable.of_nonneg_of_le hγ_nn hγ_le (((hb_sum.add hu_sum).mul_left
    (Real.sqrt 2 * (1 / 2))).add ((ha_sum.add hb_sum).mul_left (Real.sqrt K₂)))
  let η i ω := if γμ i = 0 then 0 else (γμ i)⁻¹ • μ i ω
  have hη_mem i : MemLp (η i) 2 P := by
    by_cases h0 : γμ i = 0 <;> simp only [η, h0, ↓reduceIte]
    exacts [MemLp.zero, (hμ_bnd i).1.const_smul (γμ i)⁻¹]
  have hsq_eq i : γμ i ^ 2 = ∫ ω, ‖μ i ω‖ ^ 2 ∂P := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have hη_bdd : IsLpBounded P 2 η := isLpBounded_two_of_memLp hη_mem (C := 1) fun i ↦ by
    by_cases h0 : γμ i = 0; · simp [η, h0]
    · simp only [η, h0, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ_nn i)),
        mul_pow, integral_const_mul, ← hsq_eq i]; field_simp [h0]; exact le_rfl
  obtain ⟨⟨M, _, d, _, hMd⟩, _⟩ := lemmaA7_general hHH hc_nn hc_zero hc_div
  have ha8 := lemmaA8_general hHH (fun i ↦ (hη_mem i).aestronglyMeasurable) hη_bdd hc_nn hc_zero
    hc_div hγ_nn hγ_sum
  have hterm_le k i : (∫ ω, ‖opProd B k (i + 1) (μ i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      γμ i * (∫ ω, ‖opProd B k (i + 1) (η i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    by_cases h0 : γμ i = 0
    · have hμ0 : ∫ ω, ‖μ i ω‖ ^ 2 ∂P = 0 := by rw [← hsq_eq i, h0, zero_pow two_ne_zero]
      have hint_le := integral_mono (memLp_sq (clm_memLp (opProd B k (i + 1)) (hμ_bnd i).1))
        ((memLp_sq (hμ_bnd i).1).const_mul ((M ^ d) ^ 2)) fun ω ↦ by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hMd (i + 1) k (μ i ω)) 2
      rw [integral_const_mul, hμ0, mul_zero] at hint_le; rw [le_antisymm hint_le
        (integral_nonneg fun _ ↦ sq_nonneg _), h0, zero_mul, Real.zero_rpow (by norm_num)]
    · have hμ_eq ω : opProd B k (i + 1) (μ i ω) = γμ i • opProd B k (i + 1) (η i ω) := by
        dsimp [η]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, map_smul, smul_smul,
          mul_inv_cancel₀ h0, one_smul]
      simp_rw [hμ_eq, norm_smul, Real.norm_of_nonneg (hγ_nn i), mul_pow, integral_const_mul,
        Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)]
      rw [show (γμ i ^ 2) ^ (1 / 2 : ℝ) = γμ i by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hγ_nn i)]; norm_num]
  change Tendsto (fun k ↦ ∑ i ∈ Finset.Ico m (k + 1),
    (∫ ω, ‖opProd B k (i + 1) (μ i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) atTop (𝓝 0)
  exact squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) _) (fun k ↦ (Finset.sum_le_sum fun i _ ↦
      hterm_le k i).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun _ _ _ ↦
      mul_nonneg (hγ_nn _) (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))) ha8

end Helpers

/-! ### 2. Lemma 3.2 and Theorem 3.2 -/

/-- Section 3.2 Lemma 3.2 (, `ZLCL-arXiv-2026-3-30.tex` L1014–1024):
`L_2^2`-stability of `{I_{X^V} - D(k)}` w.r.t. `{ℱ(k)}`. **GENERALIZES**: arbitrary `ℱ` satisfying
`hH_elem`/`hH_le` (no `Assumption1`/`Assumption2`), repairs `Condition3` (L967, `|b(k) - a(k)|`),
closes the L3085 AM-GM square-root step, and makes explicit `hH_int`. -/
theorem lemma_jihubiranshoulian {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (hconn : (supportGraph A hA).Connected)
    {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc2 : Condition2 a b) (hc3 : Condition3 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j}
    (hH_elem : ∀ k, IsSOTRandomElement P (fun ω ↦ diagOp fun j ↦ H k j ω))
    (hH_le : ∀ k, genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
      (fun ω ↦ diagOp fun j ↦ H k j ω) ≤ ℱ k)
    {Hbar : V → X →L[ℝ] X} (hHbar_pos : ∀ j, (Hbar j).IsPositive)
    (hHbar_sum : IsStrictlyPositive (∑ j : V, Hbar j)) {h : ℕ} (hh : 0 < h)
    (h_exc : ∀ x : ℕ → Ω → X,
      IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
        ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) -
          ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
            P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hH_int : ∀ k, Integrable
      (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P)
    (hH_mom : ∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀) :
    IsLpqStable P 2 2 ℱ (fun k ω ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
      algDriftOp A a b H k ω) := by
  obtain ⟨hc_nn, _, hc_div, _⟩ := block_sum_b_props hc1 hc2 hc3 hh
  have hh_inv : (0 : ℝ) < (h : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hh)
  have hHH := lemmaA10_strictlyPositive hA hconn (fun j ↦ (hHbar_pos j).smul_of_nonneg hh_inv.le)
    (by
      rw [← Finset.smul_sum]; refine isStrictlyPositive_iff.mpr
        ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x hx ↦ ?_⟩
      · change ⟪((h : ℝ)⁻¹ • ∑ j, Hbar j) x, y⟫_ℝ = ⟪x, ((h : ℝ)⁻¹ • ∑ j, Hbar j) y⟫_ℝ
        rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right,
          ← adjoint_inner_right, isSelfAdjoint_iff'.mp (isStrictlyPositive_iff.mp hHbar_sum).1]
      · rw [smul_apply, real_inner_smul_left]
        exact mul_pos hh_inv ((isStrictlyPositive_iff.mp hHbar_sum).2 x hx))
  exact lemma_yibanxingdejieguo hA hc1 hc2 hH_elem hH_le hh hρ hH_int hH_mom
    (lemma_henandelemma hA hc1 hc2 hH_elem hH_le hh hρ hHH hc_nn hc_div
      (fun x hx_ad hx_bdd m ↦ jihubiranshoulian_cond hc1 hc2 hc3 ⟨hH_elem, hH_le⟩ hh h_exc hρ
        ⟨hH_int, hH_mom⟩ hHH rfl x hx_ad hx_bdd m) hH_int hH_mom)

/-- Theorem 3.2 (, `ZLCL-arXiv-2026-3-30.tex` L1034–1042): mean-square and
almost-sure strong consistency under the ISTPE condition (`h_exc`), bounded `2^max{h, 2}`-th
conditional operator moments (`hH_mom`), and `E[‖I - 4 D(k)‖ | F(k-1)] ≤ 1 + Γ(k)` (`h_cond1`). -/
theorem theorem_vnknoklfl {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    (hconn : (supportGraph A hA).Connected) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) (hc3 : Condition3 a b)
    {H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i} {v : ℕ → Ω → PiLp 2 Y} (f₀ : X) (fInit : NodeSpace V X)
    (hA1 : Assumption1 P H v) :
    let ℱ : Filtration ℕ mΩ := algFiltration H v
      (fun k ↦ strongOpBorel_def (NodeSpace V X) (PiLp 2 Y) ▸ (isRandomElement_iff.mp
        (isSOTRandomElement_iff.mp ((isSOTRandomElement_diagOp_iff_stackedOp (fun i ↦ H k i)).mpr
          ((assumption1_iff.mp hA1).1 k)))).1)
      (fun k ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
        ((assumption1_iff.mp hA1).2.1 k))).1)
    Assumption2 P ℱ v → ∀ {Hbar : V → X →L[ℝ] X}, (∀ j, (Hbar j).IsPositive) →
    IsStrictlyPositive (∑ j : V, Hbar j) → ∀ {h : ℕ}, 0 < h →
    (∀ x : ℕ → Ω → X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
      ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) - ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
        P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) →
    ∀ {ρ₀ : ℝ}, 0 < ρ₀ →
    (∀ k, Integrable (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L
      diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P) →
    (∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀) →
    ∀ {Γ : ℕ → ℝ}, (∀ k, 0 ≤ Γ k) → Summable Γ →
    (∀ k, P[fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
      (4 : ℝ) • algDriftOp A a b H k ω‖ | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + Γ k) →
    IsMeanSquareConsistent P (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀ ∧
      IsAlmostSurelyConsistent P (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀ := by
  intro ℱ hA2 Hbar hHbar_pos hHbar_sum h hh h_exc ρ₀ hρ hH_int hH_mom Γ hΓ_nn hΓ_sum h_cond1
  obtain ⟨ha_pos, hb_pos, ha_anti, hb_anti⟩ := condition1_iff.mp hc1
  obtain ⟨ha_sum, hb_sum⟩ := condition2_iff.mp hc2
  have hH_sot : ∀ k, IsSOTRandomElement P (fun ω ↦ diagOp fun j ↦ H k j ω) := fun k ↦
    (isSOTRandomElement_diagOp_iff_stackedOp (fun j ↦ H k j)).mpr ((assumption1_iff.mp hA1).1 k)
  have hH_le : ∀ k, genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
      (fun ω ↦ diagOp fun j ↦ H k j ω) ≤ ℱ k := fun k ↦ by
    dsimp only [ℱ]; rw [algFiltration_apply]; exact le_iSup₂_of_le k le_rfl le_sup_left
  have hstab := lemma_jihubiranshoulian hA hconn hc1 hc2 hc3 hH_sot hH_le hHbar_pos hHbar_sum hh
    h_exc hρ hH_int hH_mom
  let Hk (k : ℕ) (ω : Ω) := diagOp fun j ↦ H k j ω
  let U (k : ℕ) (ω : Ω) := ‖(Hk k ω).adjoint ∘L Hk k ω‖
  let D := algDriftOp A a b H
  let L := kroneckerId (X := X) (lapMatrix A)
  let ρ₁ : ℝ := ρ₀ + ‖L‖
  have hρ₁ : 0 < ρ₁ := add_pos_of_pos_of_nonneg hρ (norm_nonneg L)
  have hQ : 4 ≤ 2 ^ max h 2 :=
    (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right two_pos (le_max_right h 2)
  have hU_pow (k : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :=
    condExp_pow_le_of_le (fun ω ↦ norm_nonneg _) hQ (hH_int k) hρ
      (hH_mom k) hr1 (hr4.trans hQ)
  have hDn_asm (k : ℕ) : AEStronglyMeasurable (fun ω ↦ ‖D k ω‖) P := by
    have hTm : @Measurable Ω (NodeSpace V X →L[ℝ] PiLp 2 Y) mΩ
        (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (Hk k) :=
      strongOpBorel_def (NodeSpace V X) (PiLp 2 Y) ▸
        (isRandomElement_iff.mp (isSOTRandomElement_iff.mp (hH_sot k))).1
    have hU_m := BorelSpace.measurable_eq (α := ℝ) ▸
      (measurable_strongOp_algDriftOp_norm (V := V) (X := X) (Y := Y) hA (a k) (b k)).comp hTm
    exact hU_m.aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by
      simp [D, Hk, algDriftOp_apply])
  have hD_le (k : ℕ) (ω : Ω) : ‖D k ω‖ ≤ a k * U k ω + b k * ‖L‖ := by
    dsimp only [D]; rw [algDriftOp_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha_pos k).le,
      Real.norm_of_nonneg (hb_pos k).le]
  have hD_pow (k : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
      Integrable (fun ω ↦ ‖D k ω‖ ^ r) P ∧
        P[fun ω ↦ ‖D k ω‖ ^ r | prevSigma ℱ k] ≤ᵐ[P]
          fun _ ↦ (2 * ρ₁) ^ r * (a k ^ r + b k ^ r) := by
    have hpt (ω : Ω) : ‖D k ω‖ ^ r ≤
        (2 : ℝ) ^ r * (a k ^ r * U k ω ^ r + (b k * ‖L‖) ^ r) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hD_le k ω) r).trans ?_
      simpa only [mul_pow] using
        add_pow_le_two_pow (mul_nonneg (ha_pos k).le (norm_nonneg _))
          (mul_nonneg (hb_pos k).le (norm_nonneg _)) r
    have hrhs_int : Integrable (fun ω ↦ (2 : ℝ) ^ r * (a k ^ r * U k ω ^ r + (b k * ‖L‖) ^ r)) P :=
      (((hU_pow k hr1 hr4).1.const_mul (a k ^ r)).add (integrable_const _)).const_mul _
    have hDr_int : Integrable (fun ω ↦ ‖D k ω‖ ^ r) P :=
      hrhs_int.mono' ((hDn_asm k).pow r) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt ω)
    refine ⟨hDr_int, ?_⟩
    have hce_rhs : P[fun ω ↦ (2 : ℝ) ^ r * (a k ^ r * U k ω ^ r + (b k * ‖L‖) ^ r) |
        prevSigma ℱ k] =ᵐ[P] fun ω ↦
          (2 : ℝ) ^ r * (a k ^ r * P[fun ω' ↦ U k ω' ^ r | prevSigma ℱ k] ω + (b k * ‖L‖) ^ r) := by
      filter_upwards [condExp_smul ((2 : ℝ) ^ r)
          (fun ω ↦ a k ^ r * U k ω ^ r + (b k * ‖L‖) ^ r) (prevSigma ℱ k),
        condExp_add ((hU_pow k hr1 hr4).1.const_mul (a k ^ r))
          (integrable_const ((b k * ‖L‖) ^ r)) (prevSigma ℱ k),
        condExp_smul (a k ^ r) (fun ω ↦ U k ω ^ r) (prevSigma ℱ k)] with ω h1 h2 h3
      change P[fun ω' ↦ (2 : ℝ) ^ r * (a k ^ r * U k ω' ^ r + (b k * ‖L‖) ^ r) |
        prevSigma ℱ k] ω = (2 : ℝ) ^ r * P[fun ω' ↦ a k ^ r * U k ω' ^ r + (b k * ‖L‖) ^ r |
        prevSigma ℱ k] ω at h1
      change P[fun ω' ↦ a k ^ r * U k ω' ^ r + (b k * ‖L‖) ^ r | prevSigma ℱ k] ω =
        P[fun ω' ↦ a k ^ r * U k ω' ^ r | prevSigma ℱ k] ω +
        P[fun ω' ↦ (b k * ‖L‖) ^ r | prevSigma ℱ k] ω at h2
      change P[fun ω' ↦ a k ^ r * U k ω' ^ r | prevSigma ℱ k] ω =
        a k ^ r * P[fun ω' ↦ U k ω' ^ r | prevSigma ℱ k] ω at h3
      rw [h1, h2, h3, condExp_const (prevSigma_le_ambient ℱ k)]
    filter_upwards [condExp_mono hDr_int hrhs_int (ae_of_all _ hpt), hce_rhs,
      (hU_pow k hr1 hr4).2] with ω h1 h2 h3
    refine h1.trans (h2 ▸ ?_)
    have hbd1 : a k ^ r * P[fun ω' ↦ U k ω' ^ r | prevSigma ℱ k] ω + (b k * ‖L‖) ^ r ≤
        a k ^ r * ρ₁ ^ r + b k ^ r * ρ₁ ^ r := by
      have hUr_le : P[fun ω' ↦ U k ω' ^ r | prevSigma ℱ k] ω ≤ ρ₁ ^ r :=
        h3.trans (pow_le_pow_left₀ hρ.le (le_add_of_nonneg_right (norm_nonneg L)) r)
      have hL_le : (b k * ‖L‖) ^ r ≤ b k ^ r * ρ₁ ^ r := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left hρ.le) r)
          (pow_nonneg (hb_pos k).le r)
      exact add_le_add (mul_le_mul_of_nonneg_left hUr_le (pow_nonneg (ha_pos k).le r)) hL_le
    calc
      (2 : ℝ) ^ r * (a k ^ r * P[fun ω' ↦ U k ω' ^ r | prevSigma ℱ k] ω + (b k * ‖L‖) ^ r)
        ≤ (2 : ℝ) ^ r * (a k ^ r * ρ₁ ^ r + b k ^ r * ρ₁ ^ r) :=
          mul_le_mul_of_nonneg_left hbd1 (by positivity)
      _ = (2 * ρ₁) ^ r * (a k ^ r + b k ^ r) := by rw [mul_pow]; ring
  let γ : ℕ → ℝ := fun k ↦ Γ k + 6 * (2 * ρ₁) ^ 2 * (a k ^ 2 + b k ^ 2) +
    4 * (2 * ρ₁) ^ 3 * (a k ^ 3 + b k ^ 3) + (2 * ρ₁) ^ 4 * (a k ^ 4 + b k ^ 4)
  have hγ_nn (k : ℕ) : 0 ≤ γ k := by
    have := hΓ_nn k; have := (ha_pos k).le; have := (hb_pos k).le; positivity
  have hγ_sum : Summable γ := by
    have hsum3 {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hfa : Antitone f)
        (hf2 : Summable (fun k ↦ f k ^ 2)) : Summable (fun k ↦ f k ^ 3) :=
      Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (hf0 k) 3) (fun k ↦ by
        rw [show f k ^ 3 = f 0 * f k ^ 2 - (f 0 - f k) * f k ^ 2 by ring]
        nlinarith [hfa (Nat.zero_le k), sq_nonneg (f k)]) (hf2.mul_left (f 0))
    have hsum4 {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hfa : Antitone f)
        (hf2 : Summable (fun k ↦ f k ^ 2)) : Summable (fun k ↦ f k ^ 4) :=
      Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (hf0 k) 4) (fun k ↦ by
        have hle : f k ^ 2 ≤ f 0 ^ 2 := pow_le_pow_left₀ (hf0 k) (hfa (Nat.zero_le k)) 2
        rw [show f k ^ 4 = f k ^ 2 * f k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hf2.mul_left (f 0 ^ 2))
    exact ((hΓ_sum.add ((ha_sum.add hb_sum).mul_left _)).add
      (((hsum3 (fun k ↦ (ha_pos k).le) ha_anti ha_sum).add
        (hsum3 (fun k ↦ (hb_pos k).le) hb_anti hb_sum)).mul_left _)).add
      (((hsum4 (fun k ↦ (ha_pos k).le) ha_anti ha_sum).add
        (hsum4 (fun k ↦ (hb_pos k).le) hb_anti hb_sum)).mul_left _)
  have h14D_asm (k : ℕ) : AEStronglyMeasurable
      (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - (4 : ℝ) • D k ω‖) P := by
    have h_eq : (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - (4 : ℝ) • D k ω‖) =
        fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - ((4 * a k) • ((Hk k ω).adjoint ∘L
          Hk k ω) + (4 * b k) • kroneckerId (X := X) (lapMatrix A))‖ := by
      ext ω; simp only [D, Hk, algDriftOp_apply, smul_add, smul_smul]
    rw [h_eq]; exact genSigma_algDrift_norm_le hA (4 * a k) (4 * b k) (hH_sot k)
  have h14D_int (k : ℕ) : Integrable
      (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - (4 : ℝ) • D k ω‖) P := by
    refine ((integrable_const (1 : ℝ)).add ((hD_pow k le_rfl (by norm_num)).1.const_mul 4)).mono'
      (h14D_asm k) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - (4 : ℝ) • D k ω‖
        ≤ ‖ContinuousLinearMap.id ℝ (NodeSpace V X)‖ + ‖(4 : ℝ) • D k ω‖ := norm_sub_le _ _
      _ ≤ 1 + 4 * ‖D k ω‖ ^ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), pow_one]
          exact add_le_add norm_id_le le_rfl
  have hB4_pt (k : ℕ) (ω : Ω) :
      ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - D k ω‖ ^ 4 ≤
        ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - (4 : ℝ) • D k ω‖ +
          (6 * ‖D k ω‖ ^ 2 + 4 * ‖D k ω‖ ^ 3 + ‖D k ω‖ ^ 4) := by
    have hD_sa : IsSelfAdjoint (D k ω) := by
      dsimp only [D]; rw [algDriftOp_apply]; exact isSelfAdjoint_algDrift_conv hA (a k) (b k) _
    have hS_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ (NodeSpace V X) - D k ω) :=
      (isSelfAdjoint_iff'.mpr adjoint_id).sub hD_sa
    rw [norm_pow_four_of_isSelfAdjoint hS_sa, one_sub_pow_four_clm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have htri : ‖(6 : ℝ) • D k ω ^ 2 - (4 : ℝ) • D k ω ^ 3 + D k ω ^ 4‖ ≤
        ‖(6 : ℝ) • D k ω ^ 2‖ + ‖(4 : ℝ) • D k ω ^ 3‖ + ‖D k ω ^ 4‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    refine htri.trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (opNorm_pow_succ_le (D k ω) 1) (by norm_num))
      (mul_le_mul_of_nonneg_left (opNorm_pow_succ_le (D k ω) 2) (by norm_num)))
      (opNorm_pow_succ_le (D k ω) 3)
  have hB4_int (k : ℕ) : Integrable
      (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - D k ω‖ ^ 4) P := by
    have hrhs_int : Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
        (4 : ℝ) • D k ω‖ + (6 * ‖D k ω‖ ^ 2 + 4 * ‖D k ω‖ ^ 3 + ‖D k ω‖ ^ 4)) P :=
      (h14D_int k).add ((((hD_pow k (r := 2) (by norm_num) (by norm_num)).1.const_mul 6).add
        ((hD_pow k (r := 3) (by norm_num) (by norm_num)).1.const_mul 4)).add
        (hD_pow k (r := 4) (by norm_num) le_rfl).1)
    exact hrhs_int.mono' ((inL0Sub_id_sub_algDriftOp_norm hA a b k
      (hH_sot k)).aestronglyMeasurable.pow 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; exact hB4_pt k ω)
  have hB4_cond (k : ℕ) : P[fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - D k ω‖ ^ 4 |
      prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + γ k := by
    have h2 := hD_pow k (r := 2) (by norm_num) (by norm_num)
    have h3 := hD_pow k (r := 3) (by norm_num) (by norm_num)
    have h4 := hD_pow k (r := 4) (by norm_num) le_rfl
    have hrhs_int : Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
        (4 : ℝ) • D k ω‖ + (6 * ‖D k ω‖ ^ 2 + 4 * ‖D k ω‖ ^ 3 + ‖D k ω‖ ^ 4)) P :=
      (h14D_int k).add (((h2.1.const_mul 6).add (h3.1.const_mul 4)).add h4.1)
    have hce_add := (condExp_add (h14D_int k)
      (((h2.1.const_mul 6).add (h3.1.const_mul 4)).add h4.1) (prevSigma ℱ k)).trans
      (EventuallyEq.add EventuallyEq.rfl
        ((condExp_add ((h2.1.const_mul 6).add (h3.1.const_mul 4)) h4.1 (prevSigma ℱ k)).trans
          (EventuallyEq.add (condExp_add (h2.1.const_mul 6) (h3.1.const_mul 4) (prevSigma ℱ k))
            EventuallyEq.rfl)))
    have hs6 := condExp_smul (μ := P) (6 : ℝ) (fun ω ↦ ‖D k ω‖ ^ 2) (prevSigma ℱ k)
    have hs4 := condExp_smul (μ := P) (4 : ℝ) (fun ω ↦ ‖D k ω‖ ^ 3) (prevSigma ℱ k)
    rw [show (6 : ℝ) • (fun ω : Ω ↦ ‖D k ω‖ ^ 2) = fun ω ↦ 6 * ‖D k ω‖ ^ 2 from rfl] at hs6
    rw [show (4 : ℝ) • (fun ω : Ω ↦ ‖D k ω‖ ^ 3) = fun ω ↦ 4 * ‖D k ω‖ ^ 3 from rfl] at hs4
    filter_upwards [condExp_mono (hB4_int k) hrhs_int (ae_of_all _ (hB4_pt k)), hce_add,
      hs6, hs4, h_cond1 k, h2.2, h3.2, h4.2] with ω hm hadd h6 h4' hc1' hc2' hc3' hc4'
    refine hm.trans (hadd ▸ ?_)
    change P[fun ω' ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - (4 : ℝ) • D k ω'‖ |
      prevSigma ℱ k] ω + ((P[fun ω' ↦ 6 * ‖D k ω'‖ ^ 2 | prevSigma ℱ k] ω +
      P[fun ω' ↦ 4 * ‖D k ω'‖ ^ 3 | prevSigma ℱ k] ω) +
      P[fun ω' ↦ ‖D k ω'‖ ^ 4 | prevSigma ℱ k] ω) ≤ 1 + γ k
    change P[fun ω' ↦ 6 * ‖D k ω'‖ ^ 2 | prevSigma ℱ k] ω =
        6 * P[fun ω' ↦ ‖D k ω'‖ ^ 2 | prevSigma ℱ k] ω at h6
    change P[fun ω' ↦ 4 * ‖D k ω'‖ ^ 3 | prevSigma ℱ k] ω =
        4 * P[fun ω' ↦ ‖D k ω'‖ ^ 3 | prevSigma ℱ k] ω at h4'
    rw [h6, h4']; dsimp only [γ]; linarith
  obtain ⟨hmsc, hasc⟩ := theorem_dingliyi1 hA hc2
    f₀ fInit hA1 hA2 hγ_nn hγ_sum hB4_int hB4_cond hstab
  have hH_sq_eq (k : ℕ) (ω : Ω) : ‖diagOp fun j ↦ H k j ω‖ ^ 2 =
      ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ 1 := by
    rw [pow_one, norm_adjoint_comp_self_eq]
  have hH_1 := fun k ↦ hU_pow k le_rfl (by norm_num)
  simp_rw [← hH_sq_eq] at hH_1
  simp only [pow_one] at hH_1
  refine ⟨hmsc (fun k ↦ (hH_1 k).1) ⟨ρ₀, fun k ↦ ?_⟩,
    hasc hρ (fun k ↦ (hH_1 k).1) (fun k ↦ (hH_1 k).2)⟩
  rw [← integral_condExp (prevSigma_le_ambient ℱ k)]
  exact (integral_mono_ae integrable_condExp (integrable_const ρ₀) (hH_1 k).2).trans_eq (by simp)

/-! ### 3. Corollary 3.1 (, L1099–1199) -/

section IIDHelpers

private lemma indep_of_areMutuallyIndep_prefix {Ω U : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : TopologicalSpace U} {f : ℕ → Ω → U}
    (hf : AreMutuallyIndep P (fun _ ↦ τ) f) (k : ℕ) :
    Indep (genSigma τ (f k)) (⨆ i < k, genSigma τ (f i)) P := by
  obtain ⟨hf_rand, hf_ind⟩ := areMutuallyIndep_iff.mp hf
  let σ : ℕ → MeasurableSpace Ω := fun i ↦ genSigma τ (f i)
  have hσ_le (i : ℕ) : σ i ≤ mΩ := by
    change genSigma τ (f i) ≤ mΩ
    rw [genSigma_def]
    exact (isRandomElement_iff.mp (hf_rand i)).1.comap_le
  have hpre_le : (⨆ i < k, σ i) ≤ mΩ := iSup₂_le fun i _ ↦ hσ_le i
  let S : Set (Set Ω) := {E | ∃ A : Fin k → Set Ω, (∀ i : Fin k, MeasurableSet[σ i] (A i)) ∧
    E = ⋂ i : Fin k, A i}
  have hgen : (⨆ i < k, σ i) = MeasurableSpace.generateFrom S := by
    refine le_antisymm (iSup₂_le fun i hi E hE ↦ MeasurableSpace.measurableSet_generateFrom ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · refine ⟨fun j ↦ if j.1 = i then E else univ, fun j ↦ by
        dsimp only; split_ifs with hj
        · subst hj; exact hE
        · exact MeasurableSet.univ, ?_⟩
      ext ω; simp only [mem_iInter]
      exact ⟨fun h j ↦ by
        split_ifs with hj
        · exact h
        · exact mem_univ ω,
        fun h ↦ by simpa using h ⟨i, hi⟩⟩
    · rintro E ⟨A, hA, rfl⟩
      exact MeasurableSet.iInter fun j ↦ le_iSup₂ (f := fun i (_ : i < k) ↦ σ i) j.1 j.2 _ (hA j)
  have hpi : IsPiSystem S := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
    exact ⟨fun i ↦ (A₁ i) ∩ (A₂ i), fun i ↦ (hA₁ i).inter (hA₂ i), by
      ext ω; simp only [mem_inter_iff, mem_iInter]; exact forall_and.symm⟩
  have hrec : ∀ {E₁ E₂ : Set Ω}, MeasurableSet[σ k] E₁ → E₂ ∈ S →
      P (E₁ ∩ E₂) = P E₁ * P E₂ := by
    rintro E₁ _ hE₁ ⟨A, hA, rfl⟩
    have chooseB : ∀ i : ℕ, ∃ B : Set U, @MeasurableSet U (@borel U τ) B ∧
        (if h : i < k then A ⟨i, h⟩ else if i = k then E₁ else univ) = f i ⁻¹' B := by
      intro i
      by_cases hi : i < k
      · have hAi := hA ⟨i, hi⟩
        rw [show σ i = MeasurableSpace.comap (f i) (@borel U τ) from genSigma_def τ (f i)] at hAi
        obtain ⟨B, hBm, hBe⟩ := hAi
        exact ⟨B, hBm, by simpa [hi] using hBe.symm⟩
      · by_cases hik : i = k
        · have hEk := hE₁
          rw [show σ k = MeasurableSpace.comap (f k) (@borel U τ) from genSigma_def τ (f k)] at hEk
          obtain ⟨B, hBm, hBe⟩ := hEk
          exact ⟨B, hBm, by simpa [hi, hik] using hBe.symm⟩
        · exact ⟨univ, MeasurableSet.univ, by simp [hi, hik]⟩
    choose B hBm hBe using chooseB
    have hk_eq : E₁ = f k ⁻¹' B k := by simpa [lt_irrefl] using hBe k
    have hi_eq {i : ℕ} (hi : i < k) : A ⟨i, hi⟩ = f i ⁻¹' B i := by simpa [hi] using hBe i
    have hP1 : P (E₁ ∩ ⋂ i : Fin k, A i) =
        P (⋂ i ∈ insert k (Finset.range k), f i ⁻¹' B i) := by
      congr 1; ext ω
      simp only [mem_inter_iff, mem_iInter, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩ i (rfl | hi)
        · rwa [← hk_eq]
        · rw [← hi_eq hi]; exact h2 ⟨i, hi⟩
      · intro h; refine ⟨?_, fun j ↦ ?_⟩
        · rw [hk_eq]; exact h k (Or.inl rfl)
        · rw [hi_eq j.2]; exact h j.1 (Or.inr j.2)
    have hP2 : P (⋂ i : Fin k, A i) = P (⋂ i ∈ Finset.range k, f i ⁻¹' B i) := by
      congr 1; ext ω; simp only [mem_iInter, Finset.mem_range]
      exact ⟨fun h i hi ↦ by rw [← hi_eq hi]; exact h ⟨i, hi⟩,
        fun h j ↦ by rw [hi_eq j.2]; exact h j.1 j.2⟩
    have hP3 : P E₁ = P (f k ⁻¹' B k) := by rw [hk_eq]
    rw [hP1, hf_ind (insert k (Finset.range k)) B (fun i _ ↦ hBm i),
      Finset.prod_insert (by simp), hP2, hf_ind (Finset.range k) B (fun i _ ↦ hBm i), hP3]
  refine (Indep_iff _ _ P).mpr fun E₁ E₂ hE₁ hE₂ ↦ ?_
  refine @MeasurableSpace.induction_on_inter Ω (⨆ i < k, σ i)
    (fun s _ ↦ P (E₁ ∩ s) = P E₁ * P s) S hgen hpi (by simp) (fun _ ht ↦ hrec hE₁ ht)
    (fun t ht hih ↦ ?_) (fun u hd hu hih ↦ ?_) E₂ hE₂
  · have htm : MeasurableSet[mΩ] t := hpre_le _ ht
    have hsplit := measure_inter_add_sdiff E₁ htm (μ := P)
    rw [Set.sdiff_eq] at hsplit
    have h2 : P (E₁ ∩ t) + P (E₁ ∩ tᶜ) = P E₁ := by
      simpa [Set.inter_comm] using hsplit
    rw [hih] at h2
    have hmul : P E₁ * P t + P E₁ * P tᶜ = P E₁ := by
      rw [← mul_add, measure_add_measure_compl htm, measure_univ, mul_one]
    exact WithTop.add_left_cancel (ENNReal.mul_ne_top (measure_ne_top P E₁) (measure_ne_top P t))
      (h2.trans hmul.symm)
  · rw [Set.inter_iUnion, measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun i ↦ (hσ_le k _ hE₁).inter (hpre_le _ (hu i))),
      measure_iUnion hd (fun i ↦ hpre_le _ (hu i)), ← ENNReal.tsum_mul_left, tsum_congr hih]

private lemma indep_sup_of_indep_left {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒜 ℬ 𝒞 : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ) (h𝒞 : 𝒞 ≤ mΩ)
    (h𝒜ℬ : Indep 𝒜 ℬ P) (h𝒜ℬ𝒞 : Indep (𝒜 ⊔ ℬ) 𝒞 P) : Indep 𝒜 (ℬ ⊔ 𝒞) P := by
  let S : Set (Set Ω) := {E | ∃ B C, MeasurableSet[ℬ] B ∧ MeasurableSet[𝒞] C ∧ E = B ∩ C}
  have hgen : ℬ ⊔ 𝒞 = MeasurableSpace.generateFrom S := le_antisymm
    (sup_le (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, .univ,
        (inter_univ B).symm⟩)
      (fun C hC ↦ MeasurableSpace.measurableSet_generateFrom ⟨univ, C, .univ, hC,
        (univ_inter C).symm⟩))
    (MeasurableSpace.generateFrom_le (by rintro _ ⟨B, C, hB, hC, rfl⟩; exact
      ((le_sup_left : ℬ ≤ ℬ ⊔ 𝒞) _ hB).inter ((le_sup_right : 𝒞 ≤ ℬ ⊔ 𝒞) _ hC)))
  have hpi : IsPiSystem S := by
    rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, by ext; simp; tauto⟩
  have hBC_le : ℬ ⊔ 𝒞 ≤ mΩ := sup_le hℬ h𝒞
  refine (Indep_iff _ _ P).mpr fun A E hA hE ↦ ?_
  refine @MeasurableSpace.induction_on_inter Ω (ℬ ⊔ 𝒞) (fun s _ ↦ P (A ∩ s) = P A * P s)
    S hgen hpi (by simp) ?_ (fun t ht hih ↦ ?_) (fun u hd hu hih ↦ ?_) E hE
  · rintro _ ⟨B, C, hB, hC, rfl⟩
    rw [← Set.inter_assoc,
      (Indep_iff _ _ P).mp h𝒜ℬ𝒞 _ _ (((le_sup_left : 𝒜 ≤ 𝒜 ⊔ ℬ) _ hA).inter
        ((le_sup_right : ℬ ≤ 𝒜 ⊔ ℬ) _ hB)) hC,
      (Indep_iff _ _ P).mp h𝒜ℬ _ _ hA hB, mul_assoc,
      ← (Indep_iff _ _ P).mp h𝒜ℬ𝒞 _ _ ((le_sup_right : ℬ ≤ 𝒜 ⊔ ℬ) _ hB) hC]
  · have htm : MeasurableSet[mΩ] t := hBC_le _ ht
    have hsplit := measure_inter_add_sdiff A htm (μ := P)
    rw [Set.sdiff_eq] at hsplit
    have h2 : P (A ∩ t) + P (A ∩ tᶜ) = P A := by simpa [Set.inter_comm] using hsplit
    rw [hih] at h2
    have hmul : P A * P t + P A * P tᶜ = P A := by
      rw [← mul_add, measure_add_measure_compl htm, measure_univ, mul_one]
    exact WithTop.add_left_cancel
      (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P t)) (h2.trans hmul.symm)
  · rw [Set.inter_iUnion, measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun i ↦ (h𝒜 _ hA).inter (hBC_le _ (hu i))),
      measure_iUnion hd (fun i ↦ hBC_le _ (hu i)), ← ENNReal.tsum_mul_left, tsum_congr hih]

private lemma condExp_clm_apply_of_indep {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {F₁ G : MeasurableSpace Ω} (hF₁ : F₁ ≤ mΩ) (hG : G ≤ mΩ)
    (hind : Indep F₁ G P) {T : Ω → X →L[ℝ] X}
    (hT_meas : ∀ u : X, InL0Sub P F₁ (fun ω ↦ T ω u)) {C : ℝ} (hC : 0 ≤ C)
    (hT_bdd : ∀ᵐ ω ∂P, ‖T ω‖ ≤ C) {M : X →L[ℝ] X}
    (hM : ∀ u : X, ∫ ω, T ω u ∂P = M u) {y : Ω → X} (hyG : InL0Sub P G y)
    (hy_lp : MemLp y 2 P) :
    P[fun ω ↦ T ω (y ω) | G] =ᵐ[P] fun ω ↦ M (y ω) := by
  let : MeasurableSpace Ω := mΩ
  have hy_int : Integrable y P := hy_lp.integrable one_le_two
  have hT_int (u : X) : Integrable (fun ω ↦ T ω u) P := by
    refine ((integrable_const (C * ‖u‖)).mono' (hT_meas u).aestronglyMeasurable ?_)
    filter_upwards [hT_bdd] with ω hω
    exact ((T ω).le_opNorm u).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg u))
  have hT_const (u : X) : P[fun ω ↦ T ω u | G] =ᵐ[P] fun _ ↦ M u := by
    obtain ⟨_, hsm⟩ := inL0Sub_iff.mp (hT_meas u)
    let f' := hsm.mk (fun ω ↦ T ω u)
    have hae : (fun ω ↦ T ω u) =ᵐ[P] f' := ae_eq_of_ae_eq_trim hsm.ae_eq_mk
    have hind_f : P[f' | G] =ᵐ[P] fun _ ↦ ∫ ω, f' ω ∂P :=
      condExp_indep_eq hF₁ hG hsm.stronglyMeasurable_mk hind
    refine (condExp_congr_ae hae).trans (hind_f.trans (Eventually.of_forall fun _ ↦ ?_))
    rw [← integral_congr_ae hae, hM u]
  have hT_ind (u : X) {B : Set Ω} (hB : MeasurableSet[G] B) :
      P[fun ω ↦ T ω (B.indicator (fun _ ↦ u) ω) | G] =ᵐ[P]
        fun ω ↦ M (B.indicator (fun _ ↦ u) ω) := by
    have hBm : MeasurableSet[mΩ] B := hG _ hB
    have h_eq : (fun ω ↦ T ω (B.indicator (fun _ ↦ u) ω)) = B.indicator (fun ω ↦ T ω u) := by
      ext ω; by_cases hω : ω ∈ B <;> simp [hω]
    have h_eqM : (fun ω ↦ M (B.indicator (fun _ ↦ u) ω)) = B.indicator (fun _ ↦ M u) := by
      ext ω; by_cases hω : ω ∈ B <;> simp [hω]
    rw [h_eq, h_eqM]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hG ((hT_int u).indicator hBm)
      (fun _ _ _ ↦ ((integrable_const (M u)).indicator hBm).integrableOn) (fun A hA _ ↦ ?_)
      ((@stronglyMeasurable_const Ω X G _ (M u)).indicator hB).aestronglyMeasurable).symm
    have hAB : MeasurableSet[G] (A ∩ B) := hA.inter hB
    have hABm : MeasurableSet[mΩ] (A ∩ B) := hG _ hAB
    rw [setIntegral_indicator hBm, setIntegral_indicator hBm]
    exact (setIntegral_congr_ae hABm ((hT_const u).mono fun _ h _ ↦ h)).symm.trans
      (setIntegral_condExp hG (hT_int u) hAB)
  have hT_simp_int (s : @SimpleFunc Ω G X) : Integrable (fun ω ↦ T ω (s ω)) P := by
    have hs_in : InL0Sub P mΩ (fun ω ↦ T ω (s ω)) :=
      (inL0Sub_iff.mpr ⟨le_rfl, ((@SimpleFunc.stronglyMeasurable Ω X G _ s).mono
        hG).aestronglyMeasurable⟩).clm_apply (fun u ↦ (hT_meas u).mono hF₁ le_rfl)
    refine (integrable_const (C * ∑ c ∈ @SimpleFunc.range Ω X G s, ‖c‖)).mono'
      hs_in.aestronglyMeasurable (hT_bdd.mono fun ω hω ↦ ?_)
    have hsum_le : ‖s ω‖ ≤ ∑ c ∈ @SimpleFunc.range Ω X G s, ‖c‖ :=
      Finset.single_le_sum (f := fun c : X ↦ ‖c‖) (s := @SimpleFunc.range Ω X G s)
        (fun _ _ ↦ norm_nonneg _) (@SimpleFunc.mem_range_self Ω X G s ω)
    exact ((T ω).le_opNorm _).trans (mul_le_mul hω hsum_le (norm_nonneg _) hC)
  have hT_simp (s : @SimpleFunc Ω G X) :
      P[fun ω ↦ T ω (s ω) | G] =ᵐ[P] fun ω ↦ M (s ω) := by
    induction s using SimpleFunc.induction with
    | @const c B hB =>
      rw [show ⇑(@SimpleFunc.piecewise Ω X G B hB (@SimpleFunc.const Ω X G c)
          (@SimpleFunc.const Ω X G 0)) = B.indicator (fun _ ↦ c) by
        ext ω; by_cases hω : ω ∈ B <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, hω]]
      exact hT_ind c hB
    | @add f g _ hf hg =>
      rw [show (fun ω ↦ T ω ((f + g) ω)) = (fun ω ↦ T ω (f ω)) + fun ω ↦ T ω (g ω) from
        funext fun ω ↦ map_add (T ω) (f ω) (g ω),
        show (fun ω ↦ M ((f + g) ω)) = (fun ω ↦ M (f ω)) + fun ω ↦ M (g ω) from
        funext fun ω ↦ map_add M (f ω) (g ω)]
      exact (condExp_add (hT_simp_int f) (hT_simp_int g) G).trans (hf.add hg)
  obtain ⟨_, hyG_as⟩ := inL0Sub_iff.mp hyG
  let y' : Ω → X := hyG_as.mk y
  have hys : StronglyMeasurable[G] y' := hyG_as.stronglyMeasurable_mk
  have hya : y =ᵐ[P] y' := ae_eq_of_ae_eq_trim hyG_as.ae_eq_mk
  obtain ⟨fn, hfn_lim⟩ : ∃ fn : ℕ → @SimpleFunc Ω G X,
      Tendsto (fun n ↦ eLpNorm (⇑(fn n) - y) 1 P) atTop (𝓝 0) := by
    let : MeasurableSpace Ω := G
    let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
    let : SeparableSpace (insert (0 : X) (range y') : Set X) :=
      ((countable_singleton (0 : X)).isSeparable.union hys.isSeparable_range).separableSpace
    let fn : ℕ → SimpleFunc Ω X :=
      SimpleFunc.approxOn y' hys.measurable (insert 0 (range y')) 0 (mem_insert 0 (range y'))
    have hnt : eLpNorm y' 1 (P.trim hG) < ∞ := by
      rw [eLpNorm_trim hG hys, ← eLpNorm_congr_ae hya]
      exact (memLp_one_iff_integrable.mpr hy_int).eLpNorm_lt_top
    have ht1 : Tendsto (fun n ↦ eLpNorm (⇑(fn n) - y') 1 (P.trim hG)) atTop (𝓝 0) :=
      SimpleFunc.tendsto_approxOn_Lp_eLpNorm hys.measurable (mem_insert 0 (range y'))
        ENNReal.one_ne_top (Eventually.of_forall fun ω ↦
          subset_closure (mem_insert_of_mem 0 (mem_range_self ω))) (by simpa [sub_zero] using hnt)
    refine ⟨fn, ht1.congr fun n ↦ ?_⟩
    rw [eLpNorm_trim hG ((SimpleFunc.stronglyMeasurable (fn n)).sub hys)]
    exact eLpNorm_congr_ae (hya.mono fun _ hω ↦ by simp [hω])
  have hTy_asm : AEStronglyMeasurable[mΩ] (fun ω ↦ T ω (y ω)) P :=
    (hyG.mono hG le_rfl |>.clm_apply fun u ↦ (hT_meas u).mono hF₁ le_rfl).aestronglyMeasurable
  have hTy_int : Integrable (fun ω ↦ T ω (y ω)) P :=
    (hy_int.norm.const_mul C).mono' hTy_asm
      (hT_bdd.mono fun ω hω ↦ ((T ω).le_opNorm (y ω)).trans
        (mul_le_mul_of_nonneg_right hω (norm_nonneg _)))
  have hc0 : Tendsto (fun n ↦ ENNReal.ofReal (C + ‖M‖) * eLpNorm (⇑(fn n) - y) 1 P)
      atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hfn_lim (Or.inr ENNReal.ofReal_ne_top)
  have hle : eLpNorm (P[fun ω ↦ T ω (y ω) | G] - fun ω ↦ M (y ω)) 1 P ≤ 0 :=
    ge_of_tendsto hc0 (Eventually.of_forall fun n ↦ by
      have hdiff_ce : (P[fun ω ↦ T ω (y ω) | G] - fun ω ↦ M (fn n ω)) =ᵐ[P]
          P[fun ω ↦ T ω (y ω - fn n ω) | G] := by
        have hsub := condExp_sub hTy_int (hT_simp_int (fn n)) G
        filter_upwards [hsub, hT_simp (fn n)] with ω hs he
        rw [show P[fun ω' ↦ T ω' (y ω' - fn n ω') | G] ω =
            P[fun ω' ↦ T ω' (y ω') - T ω' (fn n ω') | G] ω by simp only [map_sub]]
        change P[fun ω' ↦ T ω' (y ω') | G] ω - M (fn n ω) = _
        rw [← he]
        exact hs.symm
      have hTy_fn_asm : AEStronglyMeasurable (fun ω ↦ T ω (y ω - fn n ω)) P :=
        (hTy_asm.sub (hT_simp_int (fn n)).aestronglyMeasurable).congr
          (ae_of_all _ fun ω ↦ by simp [map_sub])
      have h1 : eLpNorm (P[fun ω ↦ T ω (y ω) | G] - fun ω ↦ M (fn n ω)) 1 P ≤
          ENNReal.ofReal C * eLpNorm (⇑(fn n) - y) 1 P := by
        rw [eLpNorm_congr_ae hdiff_ce]
        refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
        have hpt_norm : ∀ᵐ ω ∂P, ‖T ω (y ω - fn n ω)‖ ≤ ‖(C • (⇑(fn n) - y)) ω‖ :=
          hT_bdd.mono fun ω hω ↦ by
            rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
            exact ((T ω).le_opNorm _).trans
              ((mul_le_mul_of_nonneg_right hω (norm_nonneg _)).trans_eq (by rw [norm_sub_rev]; rfl))
        exact (eLpNorm_mono_ae hTy_fn_asm hpt_norm).trans
          ((eLpNorm_const_smul_le' (c := C) (f := ⇑(fn n) - y)).trans_eq
            (by rw [Real.eNorm_of_nonneg hC]))
      have hM_fn_asm : AEStronglyMeasurable (fun ω ↦ M (fn n ω) - M (y ω)) P :=
        (M.continuous.comp_aestronglyMeasurable
          ((@SimpleFunc.stronglyMeasurable Ω X G _ (fn n)).mono hG).aestronglyMeasurable).sub
          (M.continuous.comp_aestronglyMeasurable hy_int.aestronglyMeasurable)
      have h2 : eLpNorm (fun ω ↦ M (fn n ω) - M (y ω)) 1 P ≤
          ENNReal.ofReal ‖M‖ * eLpNorm (⇑(fn n) - y) 1 P := by
        refine (eLpNorm_mono_ae hM_fn_asm (ae_of_all P fun ω ↦ ?_)).trans
          ((eLpNorm_const_smul_le' (c := ‖M‖) (f := ⇑(fn n) - y)).trans_eq
            (by rw [Real.eNorm_of_nonneg (norm_nonneg M)]))
        rw [← map_sub, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg M)]
        exact M.le_opNorm (fn n ω - y ω)
      have htri := eLpNorm_add_le
        (f := P[fun ω ↦ T ω (y ω) | G] - fun ω ↦ M (fn n ω))
        (g := fun ω ↦ M (fn n ω) - M (y ω)) (μ := P) (p := 1) le_rfl
      have hsum_eq : (P[fun ω ↦ T ω (y ω) | G] - fun ω ↦ M (fn n ω)) +
          (fun ω ↦ M (fn n ω) - M (y ω)) = P[fun ω ↦ T ω (y ω) | G] - fun ω ↦ M (y ω) := by
        ext ω; simp only [Pi.add_apply, Pi.sub_apply]; abel
      rw [hsum_eq] at htri
      refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
      rw [← add_mul, ← ENNReal.ofReal_add hC (norm_nonneg M)])
  exact ((eLpNorm_eq_zero_iff (f := P[fun ω ↦ T ω (y ω) | G] - fun ω ↦ M (y ω))
    one_ne_zero).mp (nonpos_iff_eq_zero.mp hle)).mono fun ω hω ↦ sub_eq_zero.mp hω

end IIDHelpers

/-- Corollary 3.1 (, `ZLCL-arXiv-2026-3-30.tex` L1055–1060): if
`{H(k)}` and `{v(k)}` are i.i.d. and mutually independent, `‖diagOp (H 0)‖ ≤ ρ₀` a.s., and
`∑_j E[‖H_j(0) x‖^2] > 0` for all `x ≠ 0`, then the algorithm is mean-square and almost surely
strongly consistent. -/
theorem corollary_xiaosirendetuilun {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    (hconn : (supportGraph A hA).Connected) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) (hc3 : Condition3 a b)
    {H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i} {v : ℕ → Ω → PiLp 2 Y} (f₀ : X) (fInit : NodeSpace V X)
    (hA1 : Assumption1 P H v) :
    let ℱ : Filtration ℕ mΩ := algFiltration H v
      (fun k ↦ strongOpBorel_def (NodeSpace V X) (PiLp 2 Y) ▸ (isRandomElement_iff.mp
        (isSOTRandomElement_iff.mp ((isSOTRandomElement_diagOp_iff_stackedOp (fun i ↦ H k i)).mpr
          ((assumption1_iff.mp hA1).1 k)))).1)
      (fun k ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
        ((assumption1_iff.mp hA1).2.1 k))).1)
    Assumption2 P ℱ v →
    IsIIDRandomElemSeq P (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
      (fun k ω ↦ diagOp fun i ↦ H k i ω) →
    IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (PiLp 2 Y)) v →
    ∀ {ρ₀ : ℝ}, 0 < ρ₀ → (∀ᵐ ω ∂P, ‖diagOp fun i ↦ H 0 i ω‖ ≤ ρ₀) →
    (∀ x : X, x ≠ 0 → 0 < ∑ j : V, ∫ ω, ‖H 0 j ω x‖ ^ 2 ∂P) →
    IsMeanSquareConsistent P (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀ ∧
      IsAlmostSurelyConsistent P (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀ := by
  classical
  intro ℱ hA2 hH_iid _ ρ₀ hρ hH0_bdd hH0_pos
  let τ := strongOpTopology (NodeSpace V X) (PiLp 2 Y)
  let Hk (k : ℕ) (ω : Ω) := diagOp fun i ↦ H k i ω
  have hH_sot (k : ℕ) : IsSOTRandomElement P (Hk k) :=
    (isSOTRandomElement_diagOp_iff_stackedOp (fun i ↦ H k i)).mpr ((assumption1_iff.mp hA1).1 k)
  have hHk_meas (k : ℕ) : @Measurable Ω (NodeSpace V X →L[ℝ] PiLp 2 Y) mΩ (@borel _ τ) (Hk k) :=
    (isRandomElement_iff.mp (isSOTRandomElement_iff.mp (hH_sot k))).1
  have hH_node_sot (k : ℕ) (j : V) : IsSOTRandomElement P (H k j) :=
    isSOTRandomElement_node_of_stackedOp ((assumption1_iff.mp hA1).1 k) j
  have hHk_bdd (k : ℕ) : ∀ᵐ ω ∂P, ‖Hk k ω‖ ≤ ρ₀ := by
    let B : Set (NodeSpace V X →L[ℝ] PiLp 2 Y) := {T | ‖T‖ ≤ ρ₀}
    have hBm : @MeasurableSet _ (@borel _ τ) B :=
      let : TopologicalSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := τ
      let : MeasurableSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := @borel _ τ
      have : BorelSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := ⟨rfl⟩
      (isClosed_strongOp_opNorm_le ρ₀).measurableSet
    have hP0 : P ((Hk 0) ⁻¹' B) = 1 := by
      have h0c : P ((Hk 0) ⁻¹' B)ᶜ = 0 := ae_iff.mp hH0_bdd
      have hm0 : MeasurableSet[mΩ] ((Hk 0) ⁻¹' B) := hHk_meas 0 hBm
      have hadd := measure_add_measure_compl hm0 (μ := P)
      rwa [h0c, add_zero, measure_univ] at hadd
    have hPk : P ((Hk k) ⁻¹' B) = 1 := by
      let : MeasurableSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := @borel _ τ
      have heq := congrArg (fun μ : Measure (NodeSpace V X →L[ℝ] PiLp 2 Y) ↦ μ B)
        ((isIIDRandomElemSeq_iff.mp hH_iid).2 k)
      rw [elemDist_def, elemDist_def, Measure.map_apply (hHk_meas k) hBm,
        Measure.map_apply (hHk_meas 0) hBm] at heq
      exact heq.trans hP0
    have hkc : P ((Hk k) ⁻¹' B)ᶜ = 0 := by
      rw [measure_compl (hHk_meas k hBm) (measure_ne_top P _), measure_univ, hPk, tsub_self]
    exact ae_iff.mpr hkc
  have hHj_int (k : ℕ) (j : V) (x : X) :
      Integrable (fun ω ↦ (H k j ω).adjoint (H k j ω x)) P := by
    refine (integrable_const (ρ₀ ^ 2 * ‖x‖)).mono'
      (inL0Sub_adjoint_comp_self_apply_of_isSOTRandomElement
        (hH_node_sot k j) x).aestronglyMeasurable
      ((hHk_bdd k).mono fun ω hω ↦ ?_)
    have h1 := norm_adjoint_comp_apply_le (fun i ↦ H k i ω) j x
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω 2)
      (norm_nonneg x))
  let Hbar (j : V) : X →L[ℝ] X := LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ ω, (H 0 j ω).adjoint (H 0 j ω x) ∂P
      map_add' := fun x y ↦ by
        simp_rw [map_add]
        exact integral_add (hHj_int 0 j x) (hHj_int 0 j y)
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smul, integral_smul] } (ρ₀ ^ 2) fun x ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hHj_int 0 j x).norm (integrable_const (ρ₀ ^ 2 * ‖x‖))
      ((hHk_bdd 0).mono fun ω hω ↦ (norm_adjoint_comp_apply_le (fun i ↦ H 0 i ω) j x).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω 2)
          (norm_nonneg x)))).trans_eq (by simp)
  have hHbar_pos (j : V) : (Hbar j).IsPositive := by
    have hsym (u w : X) : ⟪Hbar j u, w⟫_ℝ = ⟪u, Hbar j w⟫_ℝ := by
      have hL : ⟪Hbar j u, w⟫_ℝ = ∫ ω, ⟪H 0 j ω u, H 0 j ω w⟫_ℝ ∂P := by
        change ⟪∫ ω, (H 0 j ω).adjoint (H 0 j ω u) ∂P, w⟫_ℝ = _
        rw [real_inner_comm, ← integral_inner (hHj_int 0 j u) w]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; rw [real_inner_comm, adjoint_inner_left]
      have hR : ⟪u, Hbar j w⟫_ℝ = ∫ ω, ⟪H 0 j ω u, H 0 j ω w⟫_ℝ ∂P := by
        change ⟪u, ∫ ω, (H 0 j ω).adjoint (H 0 j ω w) ∂P⟫_ℝ = _
        rw [← integral_inner (hHj_int 0 j w) u]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; rw [adjoint_inner_right]
      exact hL.trans hR.symm
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_iff_isSymmetric.mpr hsym), fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply]
    change 0 ≤ ⟪∫ ω, (H 0 j ω).adjoint (H 0 j ω x) ∂P, x⟫_ℝ
    rw [real_inner_comm, ← integral_inner (hHj_int 0 j x) x]
    refine integral_nonneg fun ω ↦ ?_
    dsimp only; rw [real_inner_comm, adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hHbar_sum : IsStrictlyPositive (∑ j : V, Hbar j) := by
    refine isStrictlyPositive_iff.mpr ⟨isSelfAdjoint_sum Finset.univ fun j _ ↦
      isSelfAdjoint_iff_isSymmetric.mpr (hHbar_pos j).1, fun x hx ↦ ?_⟩
    rw [sum_apply, sum_inner]
    have hterm (j : V) : ⟪Hbar j x, x⟫_ℝ = ∫ ω, ‖H 0 j ω x‖ ^ 2 ∂P := by
      change ⟪∫ ω, (H 0 j ω).adjoint (H 0 j ω x) ∂P, x⟫_ℝ = _
      rw [real_inner_comm, ← integral_inner (hHj_int 0 j x) x]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [real_inner_comm, adjoint_inner_left, real_inner_self_eq_norm_sq]
    simp_rw [hterm]
    exact hH0_pos x hx
  have h_expect_eq (k : ℕ) (j : V) (x : X) :
      ∫ ω, (H k j ω).adjoint (H k j ω x) ∂P = Hbar j x := by
    refine ext_inner_right ℝ fun y ↦ ?_
    have hL : ⟪∫ ω, (H k j ω).adjoint (H k j ω x) ∂P, y⟫_ℝ =
        ∫ ω, ⟪y, (H k j ω).adjoint (H k j ω x)⟫_ℝ ∂P := by
      rw [real_inner_comm, ← integral_inner (hHj_int k j x) y]
    have hR : ⟪Hbar j x, y⟫_ℝ = ∫ ω, ⟪y, (H 0 j ω).adjoint (H 0 j ω x)⟫_ℝ ∂P := by
      change ⟪∫ ω, (H 0 j ω).adjoint (H 0 j ω x) ∂P, y⟫_ℝ = _
      rw [real_inner_comm, ← integral_inner (hHj_int 0 j x) y]
    rw [hL, hR]
    let φ : (NodeSpace V X →L[ℝ] PiLp 2 Y) → ℝ :=
      fun T ↦ ⟪T (singleNode j y), T (singleNode j x)⟫_ℝ
    have hφ_cont : @Continuous _ ℝ τ inferInstance φ := by
      let : TopologicalSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := τ
      exact continuous_inner.comp ((continuous_eval_strongOp (singleNode j y)).prodMk
        (continuous_eval_strongOp (singleNode j x)))
    have hφ_meas : @Measurable _ ℝ (@borel _ τ) (@borel ℝ inferInstance) φ :=
      BorelSpace.measurable_eq (α := ℝ) ▸ @Continuous.borel_measurable _ _ τ inferInstance _ hφ_cont
    have hφ_eval (m : ℕ) (ω : Ω) :
        φ (Hk m ω) = ⟪y, (H m j ω).adjoint (H m j ω x)⟫_ℝ := by
      simp only [φ, Hk, PiLp.inner_apply, diagOp_ofLp_apply, singleNode_ofLp_apply]
      refine (Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
        (fun h ↦ absurd (Finset.mem_univ j) h)).trans ?_
      simp [adjoint_inner_right]
    simp_rw [← hφ_eval]
    let : MeasurableSpace (NodeSpace V X →L[ℝ] PiLp 2 Y) := @borel _ τ
    rw [← MeasureTheory.integral_map_of_stronglyMeasurable (hHk_meas k)
        hφ_meas.stronglyMeasurable,
      ← MeasureTheory.integral_map_of_stronglyMeasurable (hHk_meas 0)
        hφ_meas.stronglyMeasurable]
    rw [← elemDist_def P τ (Hk k), ← elemDist_def P τ (Hk 0),
      (isIIDRandomElemSeq_iff.mp hH_iid).2 k]
  have hindep_prev (k : ℕ) : Indep (genSigma τ (Hk k)) (prevSigma ℱ k) P := by
    cases k with
    | zero => rw [prevSigma_zero]; exact indep_bot_right _
    | succ n =>
      rw [prevSigma_succ]; dsimp only [ℱ]; rw [algFiltration_apply]
      have hsup_eq : (⨆ i ≤ n, (genSigma τ (Hk i) ⊔ genSigma inferInstance (v i))) =
          (⨆ i < n + 1, genSigma τ (Hk i)) ⊔ (⨆ i ≤ n, genSigma inferInstance (v i)) := by
        refine le_antisymm (iSup₂_le fun i hi ↦ sup_le
          ((le_iSup₂ (f := fun j (_ : j < n + 1) ↦ genSigma τ (Hk j)) i
            (Nat.lt_succ_of_le hi)).trans le_sup_left)
          ((le_iSup₂ (f := fun j (_ : j ≤ n) ↦ genSigma inferInstance (v j)) i hi).trans
            le_sup_right))
          (sup_le (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Nat.lt_succ_iff.mp hi) le_sup_left)
            (iSup₂_le fun i hi ↦ le_iSup₂_of_le i hi le_sup_right))
      rw [hsup_eq]
      have hH_ind := indep_of_areMutuallyIndep_prefix (isIIDRandomElemSeq_iff.mp hH_iid).1 (n + 1)
      have hHV_ind : Indep (genSigma τ (Hk (n + 1)) ⊔ ⨆ i < n + 1, genSigma τ (Hk i))
          (⨆ i ≤ n, genSigma inferInstance (v i)) P := by
        refine indep_of_indep_of_le ((assumption1_iff.mp hA1).2.2)
          (sup_le ?_ (iSup₂_le fun i _ ↦ ?_))
          (iSup₂_le fun i _ ↦ le_iSup (fun j ↦ genSigma inferInstance (v j)) i)
        · refine le_iSup_of_le (n + 1) ?_
          rw [← genSigma_diagOp_eq_genSigma_stackedOp]
        · refine le_iSup_of_le i ?_
          rw [← genSigma_diagOp_eq_genSigma_stackedOp]
      exact indep_sup_of_indep_left ((genSigma_def τ _).symm ▸ (hHk_meas (n + 1)).comap_le)
        (iSup₂_le fun i _ ↦ (genSigma_def τ _).symm ▸ (hHk_meas i).comap_le)
        (iSup₂_le fun i _ ↦ (genSigma_def _ _).symm ▸ (isRandomElement_iff.mp
          (isNormRandomElement_iff.mp ((assumption1_iff.mp hA1).2.1 i))).1.comap_le)
        hH_ind hHV_ind
  have h_exc : ∀ x : ℕ → Ω → X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * 1)) x →
      IsLpBounded P 2 x → ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) -
        ∑ s ∈ Finset.Ico (k * 1) ((k + 1) * 1),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * 1)] ω‖ ^ 2 ∂P := by
    intro x hx_ad hx_bdd j
    refine (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦ (integral_eq_zero_of_ae ?_).symm
    have hIco : Finset.Ico (k * 1) ((k + 1) * 1) = {k} := by simp
    simp_rw [hIco, Finset.sum_singleton, Nat.mul_one]
    have hx_sub : InL0Sub P (prevSigma ℱ k) (x k) := by
      simpa using (isAdaptiveSeq_iff.mp hx_ad).2 k
    have hx_lp : MemLp (x k) 2 P :=
      (memLp_two_iff_integrable_sq_norm hx_sub.aestronglyMeasurable).mpr
        (by simpa using (isLpBounded_iff.mp hx_bdd).2.1 k)
    let T : Ω → X →L[ℝ] X := fun ω ↦ (H k j ω).adjoint ∘L H k j ω
    have hT_meas (u : X) : InL0Sub P (genSigma τ (Hk k)) (fun ω ↦ T ω u) :=
      (inL0Sub_adjoint_comp_self_apply_of_isSOTRandomElement (hH_node_sot k j) u).mono
        (by
          rw [genSigma_diagOp_eq_genSigma_stackedOp]
          exact genSigma_node_le_genSigma_stackedOp _ j)
        ((genSigma_def τ _).symm ▸ (hHk_meas k).comap_le)
    have hT_bdd : ∀ᵐ ω ∂P, ‖T ω‖ ≤ ρ₀ ^ 2 := (hHk_bdd k).mono fun ω hω ↦
      opNorm_le_bound (T ω) (by positivity) fun u ↦
        (norm_adjoint_comp_apply_le (fun i ↦ H k i ω) j u).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω 2) (norm_nonneg u))
    have hce := condExp_clm_apply_of_indep ((genSigma_def τ _).symm ▸ (hHk_meas k).comap_le)
      (prevSigma_le_ambient ℱ k) (hindep_prev k) hT_meas (by positivity) hT_bdd
      (fun u ↦ h_expect_eq k j u) hx_sub hx_lp
    filter_upwards [hce] with ω hω
    dsimp only [Pi.zero_apply]
    change ‖Hbar j (x k ω) - P[fun ω' ↦ T ω' (x k ω') | prevSigma ℱ k] ω‖ ^ 2 = 0
    rw [hω, sub_self, norm_zero, sq, mul_zero]
  have hU_m (k : ℕ) : Measurable (fun ω ↦ ‖(Hk k ω).adjoint ∘L Hk k ω‖) := by
    have heq : (fun ω ↦ ‖(Hk k ω).adjoint ∘L Hk k ω‖) = fun ω ↦ ‖Hk k ω‖ ^ 2 :=
      funext fun ω ↦ norm_adjoint_comp_self_eq (Hk k ω)
    rw [heq]
    exact ((BorelSpace.measurable_eq (α := ℝ) ▸
      measurable_strongOp_opNorm (Y := NodeSpace V X) (Z := PiLp 2 Y)).comp
        (strongOpBorel_def (NodeSpace V X) (PiLp 2 Y) ▸ hHk_meas k)).pow_const 2
  have hH_int (k : ℕ) : Integrable
      (fun ω ↦ ‖(Hk k ω).adjoint ∘L Hk k ω‖ ^ (2 ^ max 1 2)) P := by
    refine (integrable_const ((ρ₀ ^ 2) ^ (2 ^ max 1 2))).mono'
      ((hU_m k).pow_const _).aestronglyMeasurable ((hHk_bdd k).mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_adjoint_comp_self_eq]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hω 2) _
  have hH_mom (k : ℕ) : (fun ω ↦ (P[fun ω' ↦ ‖(Hk k ω').adjoint ∘L Hk k ω'‖ ^ (2 ^ max 1 2) |
      prevSigma ℱ k] ω) ^ ((1 : ℝ) / (2 ^ max 1 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀ ^ 2 := by
    have hpt : (fun ω ↦ ‖(Hk k ω).adjoint ∘L Hk k ω‖ ^ (2 ^ max 1 2)) ≤ᵐ[P]
        fun _ ↦ (ρ₀ ^ 2) ^ (2 ^ max 1 2) := (hHk_bdd k).mono fun ω hω ↦ by
      dsimp only
      rw [norm_adjoint_comp_self_eq (Hk k ω)]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hω 2) _
    filter_upwards [condExp_nonneg (m := prevSigma ℱ k) (μ := P)
        (ae_of_all _ fun ω ↦ pow_nonneg (norm_nonneg ((Hk k ω).adjoint ∘L Hk k ω)) _),
      condExp_mono (hH_int k) (integrable_const _) hpt] with ω h0 hle
    rw [condExp_const (prevSigma_le_ambient ℱ k)] at hle
    have hp := Real.rpow_le_rpow h0 hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ max 1 2 : ℕ))
    rwa [← Real.rpow_natCast (ρ₀ ^ 2) (2 ^ max 1 2), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity), Real.rpow_one] at hp
  let L := kroneckerId (X := X) (lapMatrix A)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ a k ^ 2) atTop (𝓝 0) :=
      (condition2_iff.mp hc2).1.tendsto_atTop_zero
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq ((condition1_iff.mp hc1).1 _).le, Real.sqrt_zero]
      using this
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ b k ^ 2) atTop (𝓝 0) :=
      (condition2_iff.mp hc2).2.tendsto_atTop_zero
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq ((condition1_iff.mp hc1).2.1 _).le, Real.sqrt_zero]
      using this
  have hlim_bd : Tendsto (fun k ↦ 4 * (a k * ρ₀ ^ 2 + b k * ‖L‖)) atTop (𝓝 0) := by
    simpa using ((ha_tend.mul_const (ρ₀ ^ 2)).add (hb_tend.mul_const ‖L‖)).const_mul 4
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hlim_bd.eventually (Iio_mem_nhds zero_lt_one))
  let Γ (k : ℕ) : ℝ := if k < s₀ then 4 * (a k * ρ₀ ^ 2 + b k * ‖L‖) else 0
  have hΓ_nn (k : ℕ) : 0 ≤ Γ k := by
    dsimp only [Γ]; split_ifs
    · have := (condition1_iff.mp hc1).1 k; have := (condition1_iff.mp hc1).2.1 k; positivity
    · exact le_rfl
  have hΓ_sum : Summable Γ := summable_of_ne_finset_zero (s := Finset.range s₀) fun k hk ↦ by
    dsimp only [Γ]
    split_ifs with h
    · exact absurd (Finset.mem_range.mpr h) hk
    · rfl
  have h_cond1 (k : ℕ) : P[fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
      (4 : ℝ) • algDriftOp A a b H k ω‖ | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + Γ k := by
    have hpt : (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
        (4 : ℝ) • algDriftOp A a b H k ω‖) ≤ᵐ[P] fun _ ↦ 1 + Γ k := by
      by_cases hks : k < s₀
      · filter_upwards [hHk_bdd k] with ω hω
        have hD_norm : ‖algDriftOp A a b H k ω‖ ≤ a k * ρ₀ ^ 2 + b k * ‖L‖ := by
          rw [algDriftOp_apply]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ((condition1_iff.mp hc1).1 k).le,
            Real.norm_of_nonneg ((condition1_iff.mp hc1).2.1 k).le, norm_adjoint_comp_self_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2)
            ((condition1_iff.mp hc1).1 k).le) le_rfl
        have h4D : ‖(4 : ℝ) • algDriftOp A a b H k ω‖ ≤ 4 * (a k * ρ₀ ^ 2 + b k * ‖L‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left hD_norm (by norm_num)
        have h1 : ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
            (4 : ℝ) • algDriftOp A a b H k ω‖ ≤ 1 + 4 * (a k * ρ₀ ^ 2 + b k * ‖L‖) :=
          (norm_sub_le _ _).trans (add_le_add norm_id_le h4D)
        simpa [Γ, hks] using h1
      · filter_upwards [hHk_bdd k] with ω hω
        have hle1 : 4 * (a k * ρ₀ ^ 2 + b k * ‖L‖) ≤ 1 := (hs₀ k (le_of_not_gt hks)).le
        have hsa : IsSelfAdjoint (ContinuousLinearMap.id ℝ (NodeSpace V X) -
            (4 : ℝ) • algDriftOp A a b H k ω) :=
          (isSelfAdjoint_iff'.mpr adjoint_id).sub (isSelfAdjoint_smul_real_conv 4 (by
            rw [algDriftOp_apply]; exact isSelfAdjoint_algDrift_conv hA (a k) (b k) _))
        have hΓ0 : Γ k = 0 := by simp [Γ, hks]
        rw [hΓ0, add_zero, isSelfAdjoint_opNorm_le_iff hsa]
        refine ⟨zero_le_one, fun z ↦ ?_⟩
        rw [sub_apply, id_apply, smul_apply, inner_sub_left, real_inner_self_eq_norm_sq,
          real_inner_smul_left]
        have hD0 : 0 ≤ ⟪algDriftOp A a b H k ω z, z⟫_ℝ := by
          rw [algDriftOp_apply, add_apply, smul_apply, smul_apply, inner_add_left,
            real_inner_smul_left, real_inner_smul_left, comp_apply, adjoint_inner_left,
            real_inner_self_eq_norm_sq]
          exact add_nonneg (mul_nonneg ((condition1_iff.mp hc1).1 k).le (sq_nonneg _))
            (mul_nonneg ((condition1_iff.mp hc1).2.1 k).le
              (by simpa [reApplyInnerSelf_apply] using (isPositive_kroneckerId_lapMatrix hA).2 z))
        have hDub : ⟪algDriftOp A a b H k ω z, z⟫_ℝ ≤ (a k * ρ₀ ^ 2 + b k * ‖L‖) * ‖z‖ ^ 2 := by
          have hnorm : ‖algDriftOp A a b H k ω‖ ≤ a k * ρ₀ ^ 2 + b k * ‖L‖ := by
            rw [algDriftOp_apply]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ((condition1_iff.mp hc1).1 k).le,
              Real.norm_of_nonneg ((condition1_iff.mp hc1).2.1 k).le, norm_adjoint_comp_self_eq]
            exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2)
              ((condition1_iff.mp hc1).1 k).le) le_rfl
          exact (real_inner_le_norm _ _).trans (((mul_le_mul_of_nonneg_right
            ((algDriftOp A a b H k ω).le_opNorm z) (norm_nonneg z)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)))
        rw [one_mul, abs_le]; constructor <;> nlinarith
    have hint14 : Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
        (4 : ℝ) • algDriftOp A a b H k ω‖) P := by
      have heq : (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
          (4 : ℝ) • algDriftOp A a b H k ω‖) = fun ω ↦
          ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - ((4 * a k) • ((Hk k ω).adjoint ∘L Hk k ω) +
            (4 * b k) • kroneckerId (X := X) (lapMatrix A))‖ := by
        ext ω; simp only [Hk, algDriftOp_apply, smul_add, smul_smul]
      rw [heq]
      refine (integrable_const (1 + Γ k)).mono'
        (genSigma_algDrift_norm_le hA (4 * a k) (4 * b k) (hH_sot k)) (hpt.mono fun ω hω ↦ ?_)
      have hpt_heq : ‖ContinuousLinearMap.id ℝ (NodeSpace V X) -
          ((4 * a k) • ((Hk k ω).adjoint ∘L Hk k ω) +
            (4 * b k) • kroneckerId (X := X) (lapMatrix A))‖ ≤ 1 + Γ k :=
        (congrFun heq ω).symm ▸ hω
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt_heq
    filter_upwards [condExp_mono hint14 (integrable_const _) hpt] with ω hω
    rwa [condExp_const (prevSigma_le_ambient ℱ k)] at hω
  exact theorem_vnknoklfl hA hconn hc1 hc2 hc3 f₀ fInit hA1 hA2 hHbar_pos hHbar_sum
    Nat.one_pos h_exc (pow_pos hρ 2) hH_int hH_mom hΓ_nn hΓ_sum h_cond1

end Papers.arxiv_2303_11789
