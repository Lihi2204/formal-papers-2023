module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2301_11388.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Trace-Class Operator Trace, Fredholm Determinant, and Complex Jacobi Formula
Self-contained Hilbert-space trace-class operator trace `opTrace`, two-edge block trace on
`TwoEdgeL2`, trace-class Fredholm determinant `opFredholmDet`, Hadamard/Lipschitz bounds,
multiplicativity, Sylvester commutation, invertibility criterion, and complex Jacobi variational
formula built directly on `Mathlib` and `TauCeti` under standard Lean axioms.
-/

public section

open Filter Finset Topology InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder lp

namespace Papers.arxiv_2301_11388

/-! ### Nuclear-Norm Arithmetic, Rank-One Bounds, and Hilbert–Schmidt Products -/

section NuclearBasics

variable {H H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
/-- Exact nuclear norm of a rank-one operator `rankOne ℂ v u`. -/
theorem nuclearENorm_rankOne_eq (v : H₂) (u : H₁) : (rankOne ℂ v u).nuclearENorm = ‖v‖ₑ * ‖u‖ₑ := by
  rw [rankOne_def, nuclearENorm_smulRight, mul_comm, ← ofReal_norm (innerSL ℂ u),
    innerSL_apply_norm, ofReal_norm]
/-- Upper bound `(rankOne ℂ v u).nuclearENorm ≤ ‖v‖ₑ * ‖u‖ₑ`. -/
theorem nuclearENorm_rankOne_le (v : H₂) (u : H₁) : (rankOne ℂ v u).nuclearENorm ≤ ‖v‖ₑ * ‖u‖ₑ :=
  le_of_eq (nuclearENorm_rankOne_eq v u)
/-- Every rank-one operator has finite nuclear norm. -/
theorem nuclearENorm_rankOne_lt_top (v : H₂) (u : H₁) : (rankOne ℂ v u).nuclearENorm < ∞ := by
  rw [nuclearENorm_rankOne_eq]; exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
private lemma enorm_id_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ‖ContinuousLinearMap.id ℂ E‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
/-- Left composition inequality `(B ∘L A).nuclearENorm ≤ ‖B‖ₑ * A.nuclearENorm`. -/
theorem nuclearENorm_comp_left_le (B : H₂ →L[ℂ] H₃) (A : H₁ →L[ℂ] H₂) :
    (B ∘L A).nuclearENorm ≤ ‖B‖ₑ * A.nuclearENorm :=
  (nuclearENorm_comp_comp_le B A (ContinuousLinearMap.id ℂ H₁)).trans
    ((mul_le_mul' le_rfl (enorm_id_le_one H₁)).trans_eq (mul_one _))
/-- Right composition inequality `(A ∘L B).nuclearENorm ≤ A.nuclearENorm * ‖B‖ₑ`. -/
theorem nuclearENorm_comp_right_le (A : H₂ →L[ℂ] H₃) (B : H₁ →L[ℂ] H₂) :
    (A ∘L B).nuclearENorm ≤ A.nuclearENorm * ‖B‖ₑ :=
  (nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H₃) A B).trans
    ((mul_le_mul' (mul_le_mul' (enorm_id_le_one H₃) le_rfl) le_rfl).trans_eq (by rw [one_mul]))
/-- Left composition preserves trace-class operators. -/
theorem nuclearENorm_comp_left_lt_top (B : H₂ →L[ℂ] H₃) {A : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) : (B ∘L A).nuclearENorm < ∞ :=
  (nuclearENorm_comp_left_le B A).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hA)
/-- Right composition preserves trace-class operators. -/
theorem nuclearENorm_comp_right_lt_top {A : H₂ →L[ℂ] H₃} (hA : A.nuclearENorm < ∞)
    (B : H₁ →L[ℂ] H₂) : (A ∘L B).nuclearENorm < ∞ :=
  (nuclearENorm_comp_right_le A B).trans_lt (ENNReal.mul_lt_top hA eNorm_lt_top)
private lemma fdRange_of_le {F : H₁ →L[ℂ] H₂} {W : Submodule ℂ H₂} [FiniteDimensional ℂ W]
    (hW : LinearMap.range F.toLinearMap ≤
      W) : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
  FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
/-- Every finite-rank operator has finite nuclear norm. -/
theorem nuclearENorm_lt_top_of_finiteDimensional {F : H₁ →L[ℂ] H₂}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  refine F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap)) ?_
  change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _; rw [Module.finrank_eq_rank]
/-- Any operator whose range lies in a finite-dimensional subspace is trace-class. -/
theorem nuclearENorm_lt_top_of_range_le {F : H₁ →L[ℂ] H₂} {W : Submodule ℂ H₂}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) : F.nuclearENorm < ∞ :=
  nuclearENorm_lt_top_of_finiteDimensional (fdRange_of_le hW)
private lemma nuc_smul_lt (c : ℂ) {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) :
    (c • A).nuclearENorm < ∞ := by rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
private lemma nuc_add_lt [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (hB : B.nuclearENorm < ∞) : (A + B).nuclearENorm < ∞ :=
  (nuclearENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
private lemma nuc_sub_lt [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]; exact nuc_add_lt hA (by simpa [nuclearENorm_neg] using hB)
private lemma nuc_add_toReal [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (hB : B.nuclearENorm < ∞) : (A + B).nuclearENorm.toReal ≤
      A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  rw [← ENNReal.toReal_add hA.ne hB.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA.ne, hB.ne⟩) (nuclearENorm_add_le A B)
private lemma nuc_sub_toReal [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm.toReal ≤
      A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  rw [sub_eq_add_neg]
  exact (nuc_add_toReal hA (by simpa [nuclearENorm_neg] using hB)).trans_eq
    (by rw [nuclearENorm_neg])
private lemma nuc_toReal_le_sub_add [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (hB : B.nuclearENorm < ∞) : A.nuclearENorm.toReal ≤
      (A - B).nuclearENorm.toReal + B.nuclearENorm.toReal := by
  simpa using nuc_add_toReal (nuc_sub_lt hA hB) hB
private lemma nuc_smul_toReal (c : ℂ) (A : H₁ →L[ℂ] H₂) :
    (c • A).nuclearENorm.toReal = ‖c‖ * A.nuclearENorm.toReal := by
  rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
private lemma nuc_comp_left_toReal (B : H₂ →L[ℂ] H₃) {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) :
    (B ∘L A).nuclearENorm.toReal ≤ ‖B‖ * A.nuclearENorm.toReal :=
  (ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hA.ne)
    (nuclearENorm_comp_left_le B A)).trans_eq <| by
    rw [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
private lemma nuc_comp_right_toReal {A : H₂ →L[ℂ] H₃} (hA : A.nuclearENorm < ∞) (B : H₁ →L[ℂ] H₂) :
    (A ∘L B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal * ‖B‖ :=
  (ENNReal.toReal_mono (ENNReal.mul_ne_top hA.ne eNorm_ne_top)
    (nuclearENorm_comp_right_le A B)).trans_eq <| by
    rw [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
private lemma tendsto_nuc_comp_left [CompleteSpace H₁] {α : Type*} {l : Filter α} (B : H₂ →L[ℂ] H₃)
    {F : α → H₁ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (hF : ∀ n, (F n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ (B ∘L F n - B ∘L A).nuclearENorm.toReal) l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
    (by simpa using hlim.const_mul ‖B‖)
  rw [show B ∘L F n - B ∘L A = B ∘L (F n - A) by ext x; simp]
  exact nuc_comp_left_toReal B (nuc_sub_lt (hF n) hA)
private lemma tendsto_nuc_comp_right [CompleteSpace H₂] {α : Type*} {l : Filter α}
    {F : α → H₂ →L[ℂ] H₃} {A : H₂ →L[ℂ] H₃} (B : H₁ →L[ℂ] H₂) (hA : A.nuclearENorm < ∞)
    (hF : ∀ n, (F n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ (F n ∘L B - A ∘L B).nuclearENorm.toReal) l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
    (by simpa using hlim.mul_const ‖B‖)
  rw [show F n ∘L B - A ∘L B = (F n - A) ∘L B by ext x; simp]
  exact nuc_comp_right_toReal (nuc_sub_lt (hF n) hA) B
private lemma tendsto_nuc_toReal_of_sub [CompleteSpace H] {α : Type*} {l : Filter α}
    {S : α → H →L[ℂ] H} {X : H →L[ℂ] H} (hX : X.nuclearENorm < ∞)
    (hS : ∀ᶠ n in l, (S n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (S n - X).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ (S n).nuclearENorm.toReal) l (𝓝 X.nuclearENorm.toReal) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hS, hlim.eventually (gt_mem_nhds hε)] with n hSn hn
  rw [Real.dist_eq, abs_lt]
  have h1 := nuc_toReal_le_sub_add hSn hX
  have h2 : X.nuclearENorm.toReal ≤ (S n - X).nuclearENorm.toReal + (S n).nuclearENorm.toReal := by
    conv_lhs => rw [show X = S n - (S n - X) by abel]
    linarith [nuc_sub_toReal hSn (nuc_sub_lt hSn hX)]
  constructor <;> linarith
private lemma hasSum_ite_mem_finset {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    [TopologicalSpace M] (s : Finset ι) (f : ι → M) :
    HasSum (fun i ↦ if i ∈ s then f i else 0) (∑ i ∈ s, f i) := by
  have hhs : HasSum (fun i ↦ if i ∈ s then f i else 0) (∑ i ∈ s, if i ∈ s then f i else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hhs
private lemma schmidt_summable_and_tsum [CompleteSpace H₁]
    {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) {ι : Type*} {e : ι → H₁} {f : ι → H₂} {σ : ι → ℝ}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) (hσ_pos : ∀ i, 0 < σ i)
    (hσ_null : Tendsto σ cofinite (𝓝 0))
    (hsum : HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) A)
    (hsing : ∀ n, (A.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n) :
    Summable σ ∧ (∑' i, σ i) = A.nuclearENorm.toReal := by
  classical
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hupper : A.nuclearENorm ≤ ∑' i : ι, ENNReal.ofReal (σ i) :=
    (nuclearENorm_le_tsum_of_hasSum hsum).trans_eq (tsum_congr fun i ↦ by
      rw [nuclearENorm_smul, nuclearENorm_rankOne_eq, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (hσ₀ i), hf.1 i, he.1 i, ENNReal.ofReal_one,
        mul_one, mul_one])
  have hlower : ∑' i : ι, ENNReal.ofReal (σ i) ≤ A.nuclearENorm := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    let k := Fintype.card s; let e0 : Fin k ≃ s := (Fintype.equivFin s).symm
    let eqv : Fin k ≃ s := (Tuple.sortDesc fun m : Fin k ↦ σ (e0 m).1).trans e0
    have hle (m : Fin k) : σ (eqv m).1 ≤ (A.singularValue m.1 : ℝ) := by
      rw [hsing m.1]
      refine TauCeti.le_decreasingRearrangement hσ_null.bddAbove_range_of_cofinite
        (s := (Finset.univ.filter fun j : Fin k ↦ j.1 < m.1 + 1).map
          (eqv.toEmbedding.trans (Function.Embedding.subtype _)))
        (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right m.2]) fun i hi ↦ ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact (Tuple.antitone_sortDesc fun m : Fin k ↦ σ (e0 m).1)
        (Nat.lt_succ_iff.1 (Finset.mem_filter.1 hj).2)
    calc ∑ i ∈ s, ENNReal.ofReal (σ i) = ∑ m : Fin k, ENNReal.ofReal (σ (eqv m).1) :=
          (Finset.sum_coe_sort s _).symm.trans (eqv.sum_comp _).symm
      _ ≤ ∑ m : Fin k, (A.singularValue m.1 : ℝ≥0∞) := Finset.sum_le_sum fun m _ ↦ by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hle m)
      _ = ∑ n ∈ Finset.range k, (A.singularValue n : ℝ≥0∞) :=
          Fin.sum_univ_eq_sum_range (fun n ↦ (A.singularValue n : ℝ≥0∞)) k
      _ ≤ A.nuclearENorm := (sum_le_tsum _).trans_eq A.nuclearENorm_def.symm
  have heq := le_antisymm hlower hupper
  have hsum_σ : Summable σ :=
    (ENNReal.summable_toReal (heq.symm ▸ hA.ne)).congr fun i ↦ ENNReal.toReal_ofReal (hσ₀ i)
  refine ⟨hsum_σ, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hσ₀ hsum_σ] at heq
  rw [← heq, ENNReal.toReal_ofReal (tsum_nonneg hσ₀)]
/-- **Hilbert–Schmidt product nuclear bound.** -/
theorem nuclearENorm_comp_hs_le [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    {ι₁ ι₂ : Type*} {b₁ : HilbertBasis ι₁ ℂ H₁} {b₂ : HilbertBasis ι₂ ℂ H₂}
    {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : A.hilbertSchmidtEnergy b₂ ≠ ∞) (hB : B.hilbertSchmidtEnergy b₁ ≠ ∞) :
    (A ∘L B).nuclearENorm ≤ ENNReal.ofReal (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm) := by
  let fA : ℓ²(ι₂, H₃) := ⟨fun j ↦ A (b₂ j), (A.hilbertSchmidtEnergy_ne_top_iff_memℓp b₂).1 hA⟩
  let fB : ℓ²(ι₂, H₁) := ⟨fun j ↦ adjoint B (b₂ j),
    ((adjoint B).hilbertSchmidtEnergy_ne_top_iff_memℓp b₂).1
      (by rwa [hilbertSchmidtEnergy_adjoint B b₁ b₂])⟩
  let R : ι₂ → H₁ →L[ℂ] H₃ := fun j ↦ (innerSL ℂ (fB j)).smulRight (fA j)
  have hmul : Summable fun j ↦ ‖fB j‖ * ‖fA j‖ := by
    simpa using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fB) (lp.toNorm fA)
  have hR_sum : Summable R :=
    .of_norm (by simpa [R, norm_smulRight_apply, innerSL_apply_norm] using hmul)
  have hR_hs : HasSum R (A ∘L B) := by
    suffices (∑' j, R j) = A ∘L B from this ▸ hR_sum.hasSum
    ext v; exact (hR_sum.hasSum.mapL (ContinuousLinearMap.apply ℂ H₃ v)).unique <|
      ((b₂.hasSum_repr (B v)).mapL A).congr_fun fun j ↦ by
        simp [R, fA, fB, b₂.repr_apply_apply, adjoint_inner_left]
  calc (A ∘L B).nuclearENorm ≤ ∑' j, (R j).nuclearENorm := nuclearENorm_le_tsum_of_hasSum hR_hs
    _ = ∑' j, ENNReal.ofReal (‖fB j‖ * ‖fA j‖) := tsum_congr fun j ↦ by
        rw [nuclearENorm_smulRight, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        simp [← ofReal_norm, innerSL_apply_norm]
    _ = ENNReal.ofReal (∑' j, ‖fB j‖ * ‖fA j‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmul).symm
    _ ≤ ENNReal.ofReal (‖fB‖ * ‖fA‖) := ENNReal.ofReal_le_ofReal (by
        simpa [lp.norm_toNorm] using lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
          (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fB) (lp.toNorm fA))
    _ = ENNReal.ofReal (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm) := by
        rw [← b₂.hilbertSchmidtNorm_columnOperator fB, b₂.columnOperator_mk _ _,
          hilbertSchmidtNorm_adjoint, ← b₂.hilbertSchmidtNorm_columnOperator fA,
          b₂.columnOperator_mk _ _, mul_comm]
/-- The composition of two Hilbert–Schmidt operators is trace-class. -/
theorem nuclearENorm_comp_hs_lt_top [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    {ι₁ ι₂ : Type*} {b₁ : HilbertBasis ι₁ ℂ H₁} {b₂ : HilbertBasis ι₂ ℂ H₂}
    {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : A.hilbertSchmidtEnergy b₂ ≠ ∞) (hB : B.hilbertSchmidtEnergy b₁ ≠ ∞) :
    (A ∘L B).nuclearENorm < ∞ :=
  (nuclearENorm_comp_hs_le hA hB).trans_lt ENNReal.ofReal_lt_top
/-- **Density of finite-rank operators in the trace-class ideal.** -/
theorem exists_finiteRank_tendsto_nuclearENorm [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) :
    ∃ F : ℕ → (H₁ →L[ℂ] H₂), (∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap)) ∧
      Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) atTop (𝓝 0) := by
  classical
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (A.isCompactOperator_of_nuclearENorm_ne_top hA.ne).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum := (schmidt_summable_and_tsum hA he hf hσ_pos hσ_null hsum hsing).1
  have hex (n : ℕ) : ∃ s : Finset ι, (∑' i, σ i) - (∑ i ∈ s, σ i) < ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.1 hσ_sum.hasSum) (((n : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨s, by have := hs s le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith⟩
  choose s hs using hex
  let F : ℕ → (H₁ →L[ℂ] H₂) := fun n ↦ ∑ i ∈ s n, (σ i : ℂ) • rankOne ℂ (f i) (e i)
  refine ⟨F, fun n ↦ ?_, ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (f '' (s n : Set ι))) :=
      FiniteDimensional.span_of_finite ℂ ((s n).finite_toSet.image f)
    refine fdRange_of_le (W := Submodule.span ℂ (f '' (s n : Set ι))) fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx]; simp only [F, FunLike.coe_sum, Finset.sum_apply, coe_coe, smul_apply, rankOne_apply]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
  · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div])
    let r : ι → ℝ := fun i ↦ if i ∈ s n then 0 else σ i
    have hr₀ (i : ι) : 0 ≤ r i := by dsimp [r]; split_ifs <;> linarith [hσ₀ i]
    have hr_sum : Summable r :=
      hσ_sum.of_nonneg_of_le hr₀ fun i ↦ by dsimp [r]; split_ifs <;> linarith [hσ₀ i]
    have hr_tsum : (∑' i : ι, r i) = (∑' i : ι, σ i) - ∑ i ∈ s n, σ i :=
      ((hσ_sum.hasSum.sub (hasSum_ite_mem_finset (s n) σ)).congr_fun (g := r)
        fun i ↦ by dsimp [r]; split_ifs <;> ring).tsum_eq
    have hdiff_le : (F n - A).nuclearENorm ≤
        ENNReal.ofReal ((∑' i : ι, σ i) - ∑ i ∈ s n, σ i) := by
      rw [← hr_tsum, ENNReal.ofReal_tsum_of_nonneg hr₀ hr_sum, ← neg_sub, nuclearENorm_neg]
      have hhs : HasSum (fun i ↦ if i ∈ s n then 0 else (σ i : ℂ) • rankOne ℂ (f i) (e i))
          (A - F n) :=
        (hsum.sub (hasSum_ite_mem_finset (s n) fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i))).congr_fun
          fun i ↦ by by_cases hi : i ∈ s n <;> simp [hi]
      refine (nuclearENorm_le_tsum_of_hasSum hhs).trans_eq (tsum_congr fun i ↦ ?_)
      by_cases hi : i ∈ s n; · simp [r, hi]
      · simp only [r, hi, ↓reduceIte, nuclearENorm_smul, nuclearENorm_rankOne_eq, ← ofReal_norm,
          Complex.norm_real, Real.norm_of_nonneg (hσ₀ i), hf.1 i, he.1 i, ENNReal.ofReal_one,
          mul_one]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_le).trans_eq
      (ENNReal.toReal_ofReal (hr_tsum ▸ tsum_nonneg hr₀))).trans (hs n).le

end NuclearBasics

/-! ### Section 1: Operator Trace `opTrace` and Two-Edge Block Trace -/

section OperatorTrace

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
/-- Canonical Hilbert-space operator trace (proved basis-independent on trace-class operators). -/
noncomputable def opTrace (A : H →L[ℂ] H) : ℂ :=
  ∑' i, ⟪(exists_hilbertBasis ℂ H).choose_spec.choose i,
    A ((exists_hilbertBasis ℂ H).choose_spec.choose i)⟫_ℂ
/-- Definitional unfolding of `opTrace`. -/
theorem opTrace_def (A : H →L[ℂ] H) :
    opTrace A = ∑' i, ⟪(exists_hilbertBasis ℂ H).choose_spec.choose i,
      A ((exists_hilbertBasis ℂ H).choose_spec.choose i)⟫_ℂ := by rw [opTrace]
private lemma schmidt_trace_core {ι κ : Type*} (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) {e f : κ → H} {σ : κ → ℝ} (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (hσ_pos : ∀ i, 0 < σ i) (hσ_null : Tendsto σ cofinite (𝓝 0))
    (hsum : HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) A)
    (hsing : ∀ n, (A.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n) :
    (Summable fun j ↦ ‖⟪b j, A (b j)⟫_ℂ‖) ∧ (∑' j, ‖⟪b j, A (b j)⟫_ℂ‖) ≤ A.nuclearENorm.toReal ∧
    (∑' j, ⟪b j, A (b j)⟫_ℂ) = ∑' i, (σ i : ℂ) * ⟪e i, f i⟫_ℂ := by
  have hσ₀ (i : κ) : 0 ≤ σ i := (hσ_pos i).le
  obtain ⟨hσ_sum, htsum_σ⟩ := schmidt_summable_and_tsum hA he hf hσ_pos hσ_null hsum hsing
  let term : κ → ι → ℂ := fun i j ↦ (σ i : ℂ) * ⟪e i, b j⟫_ℂ * ⟪b j, f i⟫_ℂ
  have hnorm_term (i : κ) (j : ι) :
      ‖term i j‖ ≤ σ i * ((‖⟪b j, e i⟫_ℂ‖ ^ 2 + ‖⟪b j, f i⟫_ℂ‖ ^ 2) / 2) := by
    dsimp only [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ₀ i),
      ← inner_conj_symm (e i) (b j), RCLike.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖⟪b j, e i⟫_ℂ‖ - ‖⟪b j, f i⟫_ℂ‖)]) (hσ₀ i)
  have hrow_maj (i : κ) :
      Summable fun j : ι ↦ σ i * ((‖⟪b j, e i⟫_ℂ‖ ^ 2 + ‖⟪b j, f i⟫_ℂ‖ ^ 2) / 2) :=
    (((b.summable_norm_sq_inner (e i)).add (b.summable_norm_sq_inner (f i))).div_const 2).mul_left _
  have hrow_norm_sum (i : κ) : Summable fun j : ι ↦ ‖term i j‖ :=
    (hrow_maj i).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hnorm_term i)
  have hrow_norm_le (i : κ) : (∑' j : ι, ‖term i j‖) ≤ σ i :=
    ((hrow_norm_sum i).tsum_le_tsum (hnorm_term i) (hrow_maj i)).trans_eq <| by
      rw [tsum_mul_left, tsum_div_const,
        (b.summable_norm_sq_inner (e i)).tsum_add (b.summable_norm_sq_inner (f i)),
        b.tsum_norm_sq_inner (e i), b.tsum_norm_sq_inner (f i), he.1 i, hf.1 i]; ring
  have hrow_tsum : Summable fun i : κ ↦ ∑' j : ι, ‖term i j‖ :=
    hσ_sum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_norm_le
  have hnorm_prod : Summable (Function.uncurry fun i j ↦ ‖term i j‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨hrow_norm_sum, hrow_tsum⟩
  have hnorm_sw : Summable (Function.uncurry fun j i ↦ ‖term i j‖) :=
    (Equiv.prodComm ι κ).summable_iff.2 hnorm_prod
  have hprod : Summable (Function.uncurry term) := .of_norm hnorm_prod
  have hdiag_eq (j : ι) : ⟪b j, A (b j)⟫_ℂ = ∑' i : κ, term i j :=
    (((hsum.mapL (ContinuousLinearMap.apply ℂ H (b j))).mapL (innerSL ℂ (b j))).congr_fun
      (g := fun i : κ ↦ term i j) fun i ↦ by
        simp only [innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_apply,
          rankOne_apply, inner_smul_right]; dsimp only [term]; ring).tsum_eq.symm
  have hcol_norm : Summable fun j : ι ↦ ∑' i : κ, ‖term i j‖ :=
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1 hnorm_sw).2
  have hdiag_le (j : ι) : ‖⟪b j, A (b j)⟫_ℂ‖ ≤ ∑' i : κ, ‖term i j‖ :=
    (hdiag_eq j).symm ▸ norm_tsum_le_tsum_norm (hnorm_sw.prod_factor j)
  have hdiag_sum : Summable fun j : ι ↦ ‖⟪b j, A (b j)⟫_ℂ‖ :=
    hcol_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiag_le
  refine ⟨hdiag_sum, (hdiag_sum.tsum_le_tsum hdiag_le hcol_norm).trans <|
    (Summable.tsum_comm' hnorm_prod hrow_norm_sum fun j ↦ hnorm_sw.prod_factor j) ▸
      (hrow_tsum.tsum_le_tsum hrow_norm_le hσ_sum).trans_eq htsum_σ, ?_⟩
  simp_rw [hdiag_eq]
  rw [Summable.tsum_comm' hprod (fun i ↦ hprod.prod_factor i)
    (fun j ↦ ((Equiv.prodComm ι κ).summable_iff.2 hprod).prod_factor j)]
  exact tsum_congr fun i ↦ by
    rw [show (fun j : ι ↦ term i j) = fun j : ι ↦ (σ i : ℂ) * (⟪e i, b j⟫_ℂ * ⟪b j, f i⟫_ℂ) by
      ext j; dsimp only [term]; ring, tsum_mul_left, b.tsum_inner_mul_inner (e i) (f i)]
/-- Diagonal absolute summability of a trace-class operator in any Hilbert basis. -/
theorem summable_norm_inner_of_nuclear {ι : Type*} (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) : Summable fun i ↦ ‖⟪b i, A (b i)⟫_ℂ‖ :=
  let ⟨_, _, _, _, _, he, hf, hp, hn, hs, hsg⟩ :=
    (A.isCompactOperator_of_nuclearENorm_ne_top hA.ne).exists_orthonormal_hasSum_rankOne
  (schmidt_trace_core b hA he hf hp hn hs hsg).1
/-- Diagonal `ℓ¹` bound by the trace norm in any Hilbert basis. -/
theorem tsum_norm_inner_le_nuclearENorm {ι : Type*} (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) : (∑' i, ‖⟪b i, A (b i)⟫_ℂ‖) ≤ A.nuclearENorm.toReal :=
  let ⟨_, _, _, _, _, he, hf, hp, hn, hs, hsg⟩ :=
    (A.isCompactOperator_of_nuclearENorm_ne_top hA.ne).exists_orthonormal_hasSum_rankOne
  (schmidt_trace_core b hA he hf hp hn hs hsg).2.1
/-- **Basis independence of `opTrace`:** `opTrace A = ∑' i, ⟪b i, A (b i)⟫_ℂ` for every `b`. -/
theorem opTrace_eq_tsum_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) : opTrace A = ∑' i, ⟪b i, A (b i)⟫_ℂ := by
  obtain ⟨_, _, _, _, _, he, hf, hp, hn, hs, hsg⟩ :=
    (A.isCompactOperator_of_nuclearENorm_ne_top hA.ne).exists_orthonormal_hasSum_rankOne
  rw [opTrace_def]
  exact (schmidt_trace_core (exists_hilbertBasis ℂ H).choose_spec.choose hA he hf hp hn hs hsg).2.2
    |>.trans (schmidt_trace_core b hA he hf hp hn hs hsg).2.2.symm
/-- Trace norm dominates the operator trace: `‖opTrace A‖ ≤ A.nuclearENorm.toReal`. -/
theorem norm_opTrace_le_nuclearENorm {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    ‖opTrace A‖ ≤ A.nuclearENorm.toReal := by
  let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose; rw [opTrace_def]
  exact (norm_tsum_le_tsum_norm (summable_norm_inner_of_nuclear b₀ hA)).trans
    (tsum_norm_inner_le_nuclearENorm b₀ hA)
/-- The operator trace of `0` vanishes. -/
@[simp] theorem opTrace_zero : opTrace (0 : H →L[ℂ] H) = 0 := by simp [opTrace_def]
/-- Negation law for `opTrace`. -/
@[simp] theorem opTrace_neg (A : H →L[ℂ] H) : opTrace (-A) = -opTrace A := by
  simp only [opTrace_def, neg_apply, inner_neg_right, tsum_neg]
/-- Scalar multiplication law for `opTrace`. -/
@[simp] theorem opTrace_smul (c : ℂ) (A : H →L[ℂ] H) : opTrace (c • A) = c * opTrace A := by
  simp only [opTrace_def, smul_apply, inner_smul_right, tsum_mul_left]
/-- Additivity of `opTrace` on trace-class operators. -/
theorem opTrace_add {A B : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    opTrace (A + B) = opTrace A + opTrace B := by
  let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
  rw [opTrace_def, opTrace_def, opTrace_def, ← (Summable.of_norm
    (summable_norm_inner_of_nuclear b₀ hA)).tsum_add
    (.of_norm (summable_norm_inner_of_nuclear b₀ hB))]
  exact tsum_congr fun i ↦ by simp [b₀, inner_add_right]
/-- Subtractivity of `opTrace` on trace-class operators. -/
theorem opTrace_sub {A B : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    opTrace (A - B) = opTrace A - opTrace B := by
  rw [sub_eq_add_neg, opTrace_add hA (by simpa [nuclearENorm_neg] using hB), opTrace_neg,
    sub_eq_add_neg]
private lemma opTrace_sum {α : Type*} (s : Finset α) {f : α → H →L[ℂ] H}
    (hf : ∀ a ∈ s, (f a).nuclearENorm < ∞) : opTrace (∑ a ∈ s, f a) = ∑ a ∈ s, opTrace (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      opTrace_add (hf a (Finset.mem_insert_self a t))
      ((nuclearENorm_sum_le t f).trans_lt <| ENNReal.sum_lt_top.2 fun x hx ↦
        hf x (Finset.mem_insert_of_mem hx)), ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]
/-- **Rank-one trace formula:** `opTrace (rankOne ℂ v u) = ⟪u, v⟫_ℂ`. -/
@[simp] theorem opTrace_rankOne (v u : H) : opTrace (rankOne ℂ v u) = ⟪u, v⟫_ℂ := by
  let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
  rw [opTrace_def, show (fun i ↦ ⟪b₀ i, rankOne ℂ v u (b₀ i)⟫_ℂ) =
    fun i ↦ ⟪u, b₀ i⟫_ℂ * ⟪b₀ i, v⟫_ℂ by ext i; simp [rankOne_apply, inner_smul_right]]
  exact b₀.tsum_inner_mul_inner u v
private lemma tendsto_opTrace_of_tendsto_nuc {α : Type*} {l : Filter α}
    {S : α → H →L[ℂ] H} {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (hS : ∀ᶠ n in l, (S n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (S n - A).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ opTrace (S n)) l (𝓝 (opTrace A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hS] with n hSn
  rw [Real.norm_of_nonneg (norm_nonneg _), ← opTrace_sub hSn hA]
  exact norm_opTrace_le_nuclearENorm (nuc_sub_lt hSn hA)
private lemma eq_sum_rankOne_of_range_le {F : H₁ →L[ℂ] H₂} {W : Submodule ℂ H₂}
    (hW : LinearMap.range F.toLinearMap ≤ W)
    (bW : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W) :
    F = ∑ i, rankOne ℂ (bW i : H₂) (adjoint F (bW i : H₂)) := by
  ext x; have hval := congrArg W.subtype (bW.sum_repr ⟨F x, hW ⟨x, rfl⟩⟩)
  simp only [map_sum, map_smul, Submodule.coe_subtype, bW.repr_apply_apply, Submodule.coe_inner,
    FunLike.coe_sum, Finset.sum_apply, rankOne_apply] at hval ⊢
  rw [← hval]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [adjoint_inner_left]
/-- **Finite-rank trace formula:** `opTrace F` equals `LinearMap.trace ℂ W` on `W ≥ range F`. -/
theorem opTrace_eq_linearMap_trace_restrict {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    opTrace F = LinearMap.trace ℂ W (F.toLinearMap.restrict (p := W) fun x _ ↦ hW ⟨x, rfl⟩) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W; let bW := stdOrthonormalBasis ℂ W
  have htr : opTrace F = ∑ i, ⟪(bW i : H), F (bW i : H)⟫_ℂ := by
    conv_lhs => rw [eq_sum_rankOne_of_range_le hW bW]
    rw [opTrace_sum _ fun _ _ ↦ nuclearENorm_rankOne_lt_top _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [opTrace_rankOne, adjoint_inner_left]
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ bW.toBasis, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [Matrix.diag]
    rw [LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply,
      bW.repr_apply_apply]; rfl
/-- **Cyclicity of `opTrace` for trace-class operators:** `opTrace (A ∘L T) = opTrace (T ∘L A)`. -/
theorem opTrace_comp_comm_of_nuclear (A : H₂ →L[ℂ] H₁) {T : H₁ →L[ℂ] H₂}
    (hT : T.nuclearENorm < ∞) : opTrace (A ∘L T) = opTrace (T ∘L A) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hT
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  refine tendsto_nhds_unique
    ((tendsto_opTrace_of_tendsto_nuc (nuclearENorm_comp_left_lt_top A hT)
      (Eventually.of_forall fun n ↦ nuclearENorm_comp_left_lt_top A (hF_fin n))
      (tendsto_nuc_comp_left A hT hF_fin hF_lim)).congr fun n ↦ ?_)
    (tendsto_opTrace_of_tendsto_nuc (nuclearENorm_comp_right_lt_top hT A)
      (Eventually.of_forall fun n ↦ nuclearENorm_comp_right_lt_top (hF_fin n) A)
      (tendsto_nuc_comp_right A hT hF_fin hF_lim))
  have := hF_fd n; let W := LinearMap.range (F n).toLinearMap
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let bW := stdOrthonormalBasis ℂ W; have hFn := eq_sum_rankOne_of_range_le (le_refl W) bW
  rw [show A ∘L F n = ∑ i, rankOne ℂ (A (bW i : H₂)) (adjoint (F n) (bW i : H₂)) by
      ext x; (conv_lhs => rw [hFn]); simp [map_sum, rankOne_apply],
    show F n ∘L A = ∑ i, rankOne ℂ (bW i : H₂) (adjoint A (adjoint (F n) (bW i : H₂))) by
      ext x; (conv_lhs => rw [hFn]); simp [rankOne_apply, adjoint_inner_left],
    opTrace_sum _ fun _ _ ↦ nuclearENorm_rankOne_lt_top _ _,
    opTrace_sum _ fun _ _ ↦ nuclearENorm_rankOne_lt_top _ _]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [opTrace_rankOne, opTrace_rankOne, ← adjoint_inner_left]
/-- **Cyclicity of `opTrace` for Hilbert–Schmidt pairs:** `opTrace (A ∘L B) = opTrace (B ∘L A)`. -/
theorem opTrace_comp_comm_of_hs {ι₁ ι₂ : Type*}
    {b₁ : HilbertBasis ι₁ ℂ H₁} {b₂ : HilbertBasis ι₂ ℂ H₂}
    {A : H₂ →L[ℂ] H₁} {B : H₁ →L[ℂ] H₂}
    (hA : A.hilbertSchmidtEnergy b₂ ≠ ∞) (hB : B.hilbertSchmidtEnergy b₁ ≠ ∞) :
    opTrace (A ∘L B) = opTrace (B ∘L A) := by
  rw [opTrace_eq_tsum_hilbertBasis b₁ (nuclearENorm_comp_hs_lt_top hA hB),
    opTrace_eq_tsum_hilbertBasis b₂ (nuclearENorm_comp_hs_lt_top hB hA)]
  let term : ι₁ → ι₂ → ℂ := fun i j ↦ ⟪b₁ i, A (b₂ j)⟫_ℂ * ⟪b₂ j, B (b₁ i)⟫_ℂ
  have hA_sw : Summable fun p : ι₂ × ι₁ ↦ ‖⟪b₁ p.2, A (b₂ p.1)⟫_ℂ‖ ^ 2 :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2
      ⟨fun j ↦ b₁.summable_norm_sq_inner (A (b₂ j)), by
        simpa only [b₁.tsum_norm_sq_inner] using
          (A.hilbertSchmidtEnergy_ne_top_iff_summable b₂).1 hA⟩
  have hA_prod : Summable fun p : ι₁ × ι₂ ↦ ‖⟪b₁ p.1, A (b₂ p.2)⟫_ℂ‖ ^ 2 :=
    (Equiv.prodComm ι₂ ι₁).summable_iff.1 hA_sw
  have hB_prod : Summable fun p : ι₁ × ι₂ ↦ ‖⟪b₂ p.2, B (b₁ p.1)⟫_ℂ‖ ^ 2 :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2
      ⟨fun i ↦ b₂.summable_norm_sq_inner (B (b₁ i)), by
        simpa only [b₂.tsum_norm_sq_inner] using
          (B.hilbertSchmidtEnergy_ne_top_iff_summable b₁).1 hB⟩
  have hprod : Summable (Function.uncurry term) := .of_norm <|
    ((hA_prod.add hB_prod).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      change ‖⟪b₁ p.1, A (b₂ p.2)⟫_ℂ * ⟪b₂ p.2, B (b₁ p.1)⟫_ℂ‖ ≤ _; rw [norm_mul]
      nlinarith [sq_nonneg (‖⟪b₁ p.1, A (b₂ p.2)⟫_ℂ‖ - ‖⟪b₂ p.2, B (b₁ p.1)⟫_ℂ‖)]
  have hprod_sw : Summable (Function.uncurry fun j i ↦ term i j) :=
    (Equiv.prodComm ι₂ ι₁).summable_iff.2 hprod
  have hleft (i : ι₁) : ⟪b₁ i, (A ∘L B) (b₁ i)⟫_ℂ = ∑' j : ι₂, term i j := by
    rw [comp_apply, ← adjoint_inner_left, ← b₂.tsum_inner_mul_inner (adjoint A (b₁ i)) (B (b₁ i))]
    exact tsum_congr fun _ ↦ by rw [adjoint_inner_left]
  have hright (j : ι₂) : ⟪b₂ j, (B ∘L A) (b₂ j)⟫_ℂ = ∑' i : ι₁, term i j := by
    rw [comp_apply, ← adjoint_inner_left, ← b₁.tsum_inner_mul_inner (adjoint B (b₂ j)) (A (b₂ j))]
    exact tsum_congr fun _ ↦ by rw [adjoint_inner_left, mul_comm]
  simp_rw [hleft, hright]
  exact (Summable.tsum_comm' hprod (fun i ↦ hprod.prod_factor i)
    (fun j ↦ hprod_sw.prod_factor j)).symm

/-! ### Two-Edge Coordinate Lifts, Projections, and Block Trace Identity -/
/-- Isometric embedding of the first half-line `HalfLineL2` into `TwoEdgeL2`. -/
noncomputable def edge0Lift : HalfLineL2 →L[ℂ] TwoEdgeL2 := LinearMap.mkContinuous
  { toFun u := WithLp.toLp 2 (u, 0)
    map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero 0).symm)
    map_smul' c _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c).symm) }
  1 fun u ↦ by rw [one_mul, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg u)]
/-- Pointwise evaluation of `edge0Lift`. -/
@[simp] theorem edge0Lift_apply (u : HalfLineL2) : edge0Lift u = WithLp.toLp 2 (u, 0) :=
  by rw [edge0Lift]; rfl
/-- Functional unfolding of `edge0Lift`. -/
theorem edge0Lift_def : (edge0Lift : HalfLineL2 → TwoEdgeL2) = fun u ↦ WithLp.toLp 2 (u, 0) :=
  funext edge0Lift_apply
/-- Isometric embedding of the second half-line `HalfLineL2` into `TwoEdgeL2`. -/
noncomputable def edge1Lift : HalfLineL2 →L[ℂ] TwoEdgeL2 := LinearMap.mkContinuous
  { toFun u := WithLp.toLp 2 (0, u)
    map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl)
    map_smul' c _ := WithLp.ofLp_injective 2 (Prod.ext (smul_zero c).symm rfl) }
  1 fun u ↦ by rw [one_mul, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg u)]
/-- Pointwise evaluation of `edge1Lift`. -/
@[simp] theorem edge1Lift_apply (u : HalfLineL2) : edge1Lift u = WithLp.toLp 2 (0, u) :=
  by rw [edge1Lift]; rfl
/-- Functional unfolding of `edge1Lift`. -/
theorem edge1Lift_def : (edge1Lift : HalfLineL2 → TwoEdgeL2) = fun u ↦ WithLp.toLp 2 (0, u) :=
  funext edge1Lift_apply
/-- Orthogonal coordinate projection from `TwoEdgeL2` onto the first half-line `HalfLineL2`. -/
noncomputable def edge0Proj : TwoEdgeL2 →L[ℂ] HalfLineL2 := LinearMap.mkContinuous
  { toFun x := (WithLp.ofLp x).1, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1 fun x ↦ by
    rw [one_mul, WithLp.prod_norm_eq_of_L2]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <|
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
/-- Pointwise evaluation of `edge0Proj`. -/
@[simp] theorem edge0Proj_apply (x : TwoEdgeL2) : edge0Proj x = (WithLp.ofLp x).1 :=
  by rw [edge0Proj]; rfl
/-- Functional unfolding of `edge0Proj`. -/
theorem edge0Proj_def : (edge0Proj : TwoEdgeL2 → HalfLineL2) = fun x ↦ (WithLp.ofLp x).1 :=
  funext edge0Proj_apply
/-- Orthogonal coordinate projection from `TwoEdgeL2` onto the second half-line `HalfLineL2`. -/
noncomputable def edge1Proj : TwoEdgeL2 →L[ℂ] HalfLineL2 := LinearMap.mkContinuous
  { toFun x := (WithLp.ofLp x).2, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1 fun x ↦ by
    rw [one_mul, WithLp.prod_norm_eq_of_L2]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <|
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
/-- Pointwise evaluation of `edge1Proj`. -/
@[simp] theorem edge1Proj_apply (x : TwoEdgeL2) : edge1Proj x = (WithLp.ofLp x).2 :=
  by rw [edge1Proj]; rfl
/-- Functional unfolding of `edge1Proj`. -/
theorem edge1Proj_def : (edge1Proj : TwoEdgeL2 → HalfLineL2) = fun x ↦ (WithLp.ofLp x).2 :=
  funext edge1Proj_apply
/-- **Two-edge block trace identity:** `opTrace T` is the sum of its two diagonal block traces. -/
theorem opTrace_twoEdge_eq_add {T : TwoEdgeL2 →L[ℂ] TwoEdgeL2} (hT : T.nuclearENorm < ∞) :
    opTrace T = opTrace (edge0Proj.comp (T.comp edge0Lift)) +
      opTrace (edge1Proj.comp (T.comp edge1Lift)) := by
  have h0 := nuclearENorm_comp_left_lt_top edge0Proj hT
  have h1 := nuclearENorm_comp_left_lt_top edge1Proj hT
  conv_lhs => rw [show T = edge0Lift.comp (edge0Proj.comp T) + edge1Lift.comp (edge1Proj.comp T) by
    ext x; apply WithLp.ofLp_injective; exact Prod.ext (by simp) (by simp)]
  rw [opTrace_add (nuclearENorm_comp_left_lt_top edge0Lift h0)
      (nuclearENorm_comp_left_lt_top edge1Lift h1),
    opTrace_comp_comm_of_nuclear edge0Lift h0, opTrace_comp_comm_of_nuclear edge1Lift h1]; rfl
end OperatorTrace
/-! ### Section 2: Finite-Rank Determinant, Hadamard Bound, and Lipschitz Estimate -/
section FiniteRankDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma differentiable_det_add_smul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ (A + z • B).det) := by
  have hdet (z : ℂ) : (A + z • B).det = ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, (A (σ i) i + z * B (σ i) i) := by
    rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [funext hdet]
  exact Differentiable.fun_sum fun _ _ ↦ Differentiable.const_mul
    (Differentiable.fun_finsetProd fun _ _ ↦
      (differentiable_const _).add (differentiable_id.mul_const _)) _
private lemma mapsTo_one_add {F : H →L[ℂ] H} {W : Submodule ℂ H}
    (hW : LinearMap.range F.toLinearMap ≤ W) :
    ∀ x ∈ W, (1 + F).toLinearMap x ∈ W := fun x hx ↦ by simpa using W.add_mem hx (hW ⟨x, rfl⟩)
private noncomputable def finRankDetOn (F : H →L[ℂ] H) (W : Submodule ℂ H)
    (hW : LinearMap.range F.toLinearMap ≤ W) : ℂ :=
  LinearMap.det ((1 + F).toLinearMap.restrict (mapsTo_one_add hW))
private lemma finRankDetOn_eq_of_le {F : H →L[ℂ] H} {W₁ W₂ : Submodule ℂ H}
    [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (h₁ : LinearMap.range F.toLinearMap ≤ W₁) (hle : W₁ ≤ W₂) :
    finRankDetOn F W₁ h₁ = finRankDetOn F W₂ (h₁.trans hle) := by
  let W₁' : Submodule ℂ W₂ := W₁.comap W₂.subtype
  let T₂ := (1 + F).toLinearMap.restrict (mapsTo_one_add (h₁.trans hle))
  have hinv : W₁' ≤ W₁'.comap T₂ := fun ⟨x, _⟩ hx₁ ↦ by
    change x + F x ∈ W₁; exact W₁.add_mem hx₁ (h₁ ⟨x, rfl⟩)
  have hQ : W₁'.mapQ W₁' T₂ hinv = 1 := by
    ext ⟨x, _⟩; apply (Submodule.Quotient.eq W₁').2
    change (x + F x) - x ∈ W₁; simpa using h₁ ⟨x, rfl⟩
  let eqv : W₁ ≃ₗ[ℂ] W₁' :=
    { toFun x := ⟨⟨x.1, hle x.2⟩, x.2⟩, invFun y := ⟨y.1.1, y.2⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  change LinearMap.det _ = LinearMap.det T₂
  rw [LinearMap.det_eq_det_mul_det W₁' T₂ hinv, hQ, map_one, mul_one,
    ← LinearMap.det_conj _ eqv.symm]; rfl
private noncomputable def finRankDet (F : H →L[ℂ] H) : ℂ := by
  classical
  exact if _ : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) then
    finRankDetOn F (LinearMap.range F.toLinearMap) le_rfl else 0
private lemma finRankDet_eq_finRankDetOn {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    finRankDet F = finRankDetOn F W hW := by
  classical
  have hfd := fdRange_of_le hW
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap ⊔ W : Submodule ℂ H) :=
    Submodule.finiteDimensional_sup _ _
  simp only [finRankDet, hfd, ↓reduceDIte]
  exact (finRankDetOn_eq_of_le le_rfl le_sup_left).trans
    (finRankDetOn_eq_of_le hW le_sup_right).symm
private lemma norm_finRankDet_le_exp [CompleteSpace H] {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    ‖finRankDet F‖ ≤ Real.exp F.nuclearENorm.toReal := by
  classical
  have hF_lt := nuclearENorm_lt_top_of_finiteDimensional hF
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (F.isCompactOperator_of_nuclearENorm_ne_top hF_lt.ne).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hf_mem (i : ι) : f i ∈ LinearMap.range F.toLinearMap := by
    have hFe : F (e i) = (σ i : ℂ) • f i :=
      (hsum.mapL (ContinuousLinearMap.apply ℂ H (e i))).unique <| by
        convert hasSum_ite_eq i ((σ i : ℂ) • f i) with j
        by_cases hji : j = i
        · subst hji; simp [inner_self_eq_norm_sq_to_K, he.1 j]
        · simp [hji, he.2 hji]
    refine ⟨((σ i)⁻¹ : ℂ) • e i, ?_⟩
    simp only [coe_coe, map_smul, hFe, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hσ_pos i).ne'), one_smul]
  have hι_fin : Finite ι :=
    (LinearIndependent.of_comp (LinearMap.range F.toLinearMap).subtype
      (by simpa [Function.comp_def] using hf.linearIndependent) :
      LinearIndependent ℂ (fun i : ι ↦ (⟨f i, hf_mem i⟩ : LinearMap.range F.toLinearMap))).finite
  cases nonempty_fintype ι
  let k := Fintype.card ι; let eqv : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range e ∪ Set.range f)
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range e).union (Set.finite_range f))
  have hF_apply (x : H) : F x = ∑ i : ι, ((σ i : ℂ) * ⟪e i, x⟫_ℂ) • f i := by
    have hx : F x = ∑ i : ι, ((σ i : ℂ) • rankOne ℂ (f i) (e i)) x :=
      (hsum.mapL (ContinuousLinearMap.apply ℂ H x)).unique (hasSum_fintype _)
    rw [hx]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, rankOne_apply, smul_smul]
  have hFW : LinearMap.range F.toLinearMap ≤ W := fun _ ⟨x, hx⟩ ↦ by
    rw [← hx, coe_coe, hF_apply]
    exact Submodule.sum_mem W fun i _ ↦
      Submodule.smul_mem W _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  let m := Module.finrank ℂ W
  have hkm : k ≤ m := by
    simpa [k, m] using (LinearIndependent.of_comp W.subtype he.linearIndependent :
      LinearIndependent ℂ fun i : ι ↦
        (⟨e i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩ : W)).fintype_card_le_finrank
  let s : Set (Fin m) := {j | j.1 < k}
  let v : Fin m → W := fun j ↦
    if hj : j.1 < k then ⟨e (eqv ⟨j.1, hj⟩), Submodule.subset_span (Or.inl ⟨_, rfl⟩)⟩ else 0
  have hv_s (j : s) : s.domRestrict v j =
      ⟨e (eqv ⟨j.1.1, j.2⟩), Submodule.subset_span (Or.inl ⟨_, rfl⟩)⟩ := by
    have hj : j.1.1 < k := j.2; change v j.1 = _; simp only [v, hj, ↓reduceDIte]
  have hv_on : Orthonormal ℂ (s.domRestrict v) :=
    ⟨fun j ↦ by rw [hv_s]; exact he.1 _, fun j₁ j₂ hj ↦ by
      change ⟪s.domRestrict v j₁, s.domRestrict v j₂⟫_ℂ = 0; rw [hv_s, hv_s]
      exact he.2 fun h ↦ hj (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin k → ℕ)
        (eqv.injective h))))⟩
  obtain ⟨be, hbe_w⟩ := hv_on.exists_orthonormalBasis_extension_of_card_eq (by simp [m])
  have hbe (j : Fin m) (hj : j.1 < k) : (be j : H) = e (eqv ⟨j.1, hj⟩) := by
    rw [hbe_w j hj]; simp only [v, hj, ↓reduceDIte]
  let d : Fin m → ℝ := fun j ↦ if hj : j.1 < k then σ (eqv ⟨j.1, hj⟩) else 0
  let T : W →ₗ[ℂ] W := (1 + F).toLinearMap.restrict (mapsTo_one_add hFW)
  have hcol (j : Fin m) : ‖(T ∘ be.toBasis) j‖ ≤ Real.exp (d j) := by
    change ‖(be j : H) + F (be j : H)‖ ≤ Real.exp (d j)
    have hbe_n : ‖(be j : H)‖ = 1 := be.orthonormal.1 j
    by_cases hj : j.1 < k
    · have hFbe : F (be j : H) = (σ (eqv ⟨j.1, hj⟩) : ℂ) • f (eqv ⟨j.1, hj⟩) := by
        rw [hF_apply, Finset.sum_eq_single (eqv ⟨j.1, hj⟩)]
        · rw [hbe j hj, inner_self_eq_norm_sq_to_K, he.1]; simp
        · intro i _ hne; rw [hbe j hj, he.2 hne, mul_zero, zero_smul]
        · simp
      rw [hFbe]
      calc ‖(be j : H) + (σ (eqv ⟨j.1, hj⟩) : ℂ) • f (eqv ⟨j.1, hj⟩)‖
          ≤ ‖(be j : H)‖ + ‖(σ (eqv ⟨j.1, hj⟩) : ℂ) • f (eqv ⟨j.1, hj⟩)‖ := norm_add_le _ _
        _ = 1 + d j := by
            rw [hbe_n, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ₀ _), hf.1, mul_one]
            simp [d, hj]
        _ ≤ Real.exp (d j) := by linarith [Real.add_one_le_exp (d j)]
    · have hFbe : F (be j : H) = 0 := by
        rw [hF_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        let j' : Fin m := ⟨(eqv.symm i).1, lt_of_lt_of_le (eqv.symm i).2 hkm⟩
        have hne : j' ≠ j := fun h ↦ hj (h ▸ (eqv.symm i).2)
        rw [← show (be j' : H) = e i by simpa [j'] using hbe j' (eqv.symm i).2,
          ← Submodule.coe_inner, be.orthonormal.2 hne, mul_zero, zero_smul]
      rw [hFbe, add_zero, hbe_n]; simp [d, hj]
  have hsum_d : ∑ j : Fin m, d j = F.nuclearENorm.toReal := by
    rw [← (schmidt_summable_and_tsum hF_lt he hf hσ_pos hσ_null hsum hsing).2,
      (hasSum_fintype σ).tsum_eq, ← eqv.sum_comp σ,
      show ∑ j : Fin m, d j = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), d j from
        (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
          simp [d, show ¬ j.1 < k by simpa using hj]).symm]
    exact Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun l _ ↦ ⟨⟨l.1, lt_of_lt_of_le l.2 hkm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
      (fun j hj ↦ by simp [d, (Finset.mem_filter.1 hj).2])
  rw [finRankDet_eq_finRankDetOn hFW, finRankDetOn]
  change ‖LinearMap.det T‖ ≤ Real.exp F.nuclearENorm.toReal
  rw [show LinearMap.det T = be.toBasis.det (T ∘ be.toBasis) by
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]]
  exact (be.norm_det_le_prod_norm _).trans <|
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hcol j).trans_eq <| by
      rw [← Real.exp_sum, hsum_d]
private lemma norm_finRankDet_sub_le [CompleteSpace H] {F G : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap))
    (hG : FiniteDimensional ℂ (LinearMap.range G.toLinearMap)) :
    ‖finRankDet F - finRankDet G‖ ≤
      (F - G).nuclearENorm.toReal *
        Real.exp (max F.nuclearENorm.toReal G.nuclearENorm.toReal + 1) := by
  classical
  let D := F - G
  let W : Submodule ℂ H := LinearMap.range F.toLinearMap ⊔ LinearMap.range G.toLinearMap
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_sup _ _
  have hFW : LinearMap.range F.toLinearMap ≤ W := le_sup_left
  have hGW : LinearMap.range G.toLinearMap ≤ W := le_sup_right
  have hDW : LinearMap.range D.toLinearMap ≤ W :=
    fun _ ⟨x, hx⟩ ↦ hx ▸ W.sub_mem (hFW ⟨x, rfl⟩) (hGW ⟨x, rfl⟩)
  by_cases hD0 : D = 0; · rw [sub_eq_zero.1 hD0]; simp
  · have hF_lt := nuclearENorm_lt_top_of_finiteDimensional hF
    have hG_lt := nuclearENorm_lt_top_of_finiteDimensional hG
    have hD_lt := nuclearENorm_lt_top_of_range_le hDW
    have hd_pos : 0 < D.nuclearENorm.toReal :=
      ENNReal.toReal_pos (mt (nuclearENorm_eq_zero D).1 hD0) hD_lt.ne
    let d := D.nuclearENorm.toReal; let M := max F.nuclearENorm.toReal G.nuclearENorm.toReal
    let g : ℂ → ℂ := fun z ↦ finRankDet (G + z • D)
    have hg_diff : Differentiable ℂ g := by
      let b := Module.finBasis ℂ W
      have hg_eq (z : ℂ) : g z =
          (LinearMap.toMatrix b b ((1 + G).toLinearMap.restrict (mapsTo_one_add hGW)) +
            z • LinearMap.toMatrix b b (D.toLinearMap.restrict (p :=
              W) fun x _ ↦ hDW ⟨x, rfl⟩)).det := by
        have hGDW : LinearMap.range (G + z • D).toLinearMap ≤ W :=
          fun _ ⟨x, hx⟩ ↦ hx ▸ W.add_mem (hGW ⟨x, rfl⟩) (W.smul_mem z (hDW ⟨x, rfl⟩))
        rw [show g z = finRankDet (G + z • D) from rfl, finRankDet_eq_finRankDetOn hGDW,
          finRankDetOn, ← LinearMap.det_toMatrix b, ← map_smul, ← map_add]
        congr 2; ext ⟨x, hx⟩; simp [add_assoc]
      rw [funext hg_eq]; exact differentiable_det_add_smul _ _
    have hderiv_bound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖deriv g (t : ℂ)‖ ≤ d * Real.exp (M + 1) := by
      let R := d⁻¹
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (inv_pos.2 hd_pos : 0 < R)
        hg_diff.diffContOnCl (C := Real.exp (M + 1)) fun z hz ↦ ?_).trans_eq
        (by rw [div_eq_mul_inv, inv_inv, mul_comm])
      have hz_dist : ‖z - (t : ℂ)‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      let w := z - (t : ℂ)
      have hdecomp : G + z • D = ((1 - t : ℝ) : ℂ) • G + (t : ℂ) • F + w • D := by
        rw [show z = (t : ℂ) + w by ring, add_smul, ← add_assoc]; congr 1; ext x
        simp only [D, add_apply, smul_apply, sub_apply, Complex.ofReal_sub, Complex.ofReal_one]
        module
      refine (norm_finRankDet_le_exp (fdRange_of_le (W := W) fun _ ⟨x, hx⟩ ↦
        hx ▸ W.add_mem (hGW ⟨x, rfl⟩) (W.smul_mem z (hDW ⟨x, rfl⟩)))).trans (Real.exp_le_exp.2 ?_)
      have htr := (nuc_add_toReal (nuc_add_lt (nuc_smul_lt ((1 - t : ℝ) : ℂ) hG_lt)
          (nuc_smul_lt (t : ℂ) hF_lt)) (nuc_smul_lt w hD_lt)).trans
        (add_le_add_left (nuc_add_toReal (nuc_smul_lt ((1 - t : ℝ) : ℂ) hG_lt)
          (nuc_smul_lt (t : ℂ) hF_lt)) _)
      rw [← hdecomp, nuc_smul_toReal, nuc_smul_toReal, nuc_smul_toReal, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1,
        hz_dist] at htr
      have hRd : R * d = 1 := inv_mul_cancel₀ hd_pos.ne'
      linarith [mul_le_mul_of_nonneg_left (le_max_right F.nuclearENorm.toReal G.nuclearENorm.toReal)
          (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left (le_max_left F.nuclearENorm.toReal G.nuclearENorm.toReal) ht.1]
    simpa [g, D] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) 1)
      (f := fun t : ℝ ↦ g (t : ℂ)) (f' := fun t : ℝ ↦ deriv g (t : ℂ)) (C := d * Real.exp (M + 1))
      (fun t _ ↦ ((hg_diff (t : ℂ)).hasDerivAt.comp_ofReal).hasDerivWithinAt) hderiv_bound
      (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)

end FiniteRankDet

/-! ### Fredholm Determinant `opFredholmDet`, Algebraic Laws, and Invertibility -/

section FredholmDetCore

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
private lemma norm_finRankDet_sub_le_of_near {A F G : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap))
    (hG : FiniteDimensional ℂ (LinearMap.range G.toLinearMap))
    (hFA : (F - A).nuclearENorm.toReal < 1) (hGA : (G - A).nuclearENorm.toReal < 1) :
    ‖finRankDet F - finRankDet G‖ ≤
      ((F - A).nuclearENorm.toReal + (G - A).nuclearENorm.toReal) *
        Real.exp (A.nuclearENorm.toReal + 2) := by
  have hFf := nuclearENorm_lt_top_of_finiteDimensional hF
  have hGf := nuclearENorm_lt_top_of_finiteDimensional hG
  have hFG : (F - G).nuclearENorm.toReal ≤
    (F - A).nuclearENorm.toReal + (G - A).nuclearENorm.toReal := by
    rw [show F - G = (F - A) - (G - A) by abel]
    exact nuc_sub_toReal (nuc_sub_lt hFf hA) (nuc_sub_lt hGf hA)
  exact (norm_finRankDet_sub_le hF hG).trans <| mul_le_mul hFG (Real.exp_le_exp.2 (by
    linarith [max_le (show F.nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 by
      linarith [nuc_toReal_le_sub_add hFf hA]) (show G.nuclearENorm.toReal ≤
        A.nuclearENorm.toReal + 1
      by linarith [nuc_toReal_le_sub_add hGf hA])]))
    (Real.exp_nonneg _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
private lemma tendsto_finRankDet_of_seq {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {F : ℕ → (H →L[ℂ] H)} (hF_fd : ∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap))
    (hF_lim : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) atTop (𝓝 0)) :
    ∃ L : ℂ, Tendsto (fun n ↦ finRankDet (F n)) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  let C := Real.exp (A.nuclearENorm.toReal + 2); have hC : 0 < C := Real.exp_pos _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hF_lim.eventually (gt_mem_nhds zero_lt_one)).and
    (hF_lim.eventually (gt_mem_nhds (div_pos hε (mul_pos two_pos hC)))))
  refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
  calc ‖finRankDet (F m) - finRankDet (F n)‖
      ≤ ((F m - A).nuclearENorm.toReal + (F n - A).nuclearENorm.toReal) * C :=
        norm_finRankDet_sub_le_of_near hA (hF_fd m) (hF_fd n) (hN m hm).1 (hN n hn).1
    _ < (ε / (2 * C) + ε / (2 * C)) * C :=
        mul_lt_mul_of_pos_right (add_lt_add (hN m hm).2 (hN n hn).2) hC
    _ = ε := by field_simp; ring
/-- **Fredholm determinant of a trace-class operator.** For `A.nuclearENorm < ∞`, `opFredholmDet A`
is the trace-norm limit of `\det((1 + F_n)|_{\mathrm{range}(F_n)})`; `0` when `A.nuclearENorm =
  ∞`. -/
noncomputable def opFredholmDet (A : H →L[ℂ] H) : ℂ :=
  if hA : A.nuclearENorm < ∞ then
    limUnder atTop fun n ↦
      LinearMap.det ((1 + (exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap.restrict
        (p := LinearMap.range ((exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap)
        fun x hx ↦ by simpa using Submodule.add_mem _ hx ⟨x, rfl⟩)
  else 0
/-- Definitional unfolding of `opFredholmDet`. -/
theorem opFredholmDet_def (A : H →L[ℂ] H) :
    opFredholmDet A = if hA : A.nuclearENorm < ∞ then
      limUnder atTop fun n ↦ LinearMap.det
        ((1 + (exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap.restrict
          (p := LinearMap.range ((exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap)
          fun x hx ↦ by simpa using Submodule.add_mem _ hx ⟨x, rfl⟩)
    else 0 := by rw [opFredholmDet]
/-- Totalized-value guard: `opFredholmDet A = 0` when `A.nuclearENorm = ∞`. -/
theorem opFredholmDet_of_nuclearENorm_eq_top {A : H →L[ℂ] H} (hA : A.nuclearENorm = ∞) :
    opFredholmDet A = 0 := by rw [opFredholmDet_def]; simp [hA]
private lemma tendsto_finRankDet_eq_opFredholmDet {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {F : ℕ → (H →L[ℂ] H)} (hF_fd : ∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap))
    (hF_lim : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ finRankDet (F n)) atTop (𝓝 (opFredholmDet A)) := by
  obtain ⟨L, hL⟩ := tendsto_finRankDet_of_seq hA hF_fd hF_lim
  let G := (exists_finiteRank_tendsto_nuclearENorm hA).choose
  obtain ⟨hG_fd, hG_lim⟩ := (exists_finiteRank_tendsto_nuclearENorm hA).choose_spec
  obtain ⟨L', hL'⟩ := tendsto_finRankDet_of_seq hA hG_fd hG_lim
  have hL'_eq : opFredholmDet A = L' := by
    rw [opFredholmDet_def]; simp only [hA, ↓reduceDIte]
    exact (hL'.congr fun n ↦ by
      have := hG_fd n
      exact finRankDet_eq_finRankDetOn (le_refl (LinearMap.range (G n).toLinearMap))).limUnder_eq
  have hdiff : Tendsto (fun n ↦ finRankDet (F n) - finRankDet (G n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun n ↦ ((F n - A).nuclearENorm.toReal +
        (G n - A).nuclearENorm.toReal) * Real.exp (A.nuclearENorm.toReal + 2)) ?_
      (by simpa using (hF_lim.add hG_lim).mul_const (Real.exp (A.nuclearENorm.toReal + 2)))
    filter_upwards [hF_lim.eventually (gt_mem_nhds zero_lt_one),
      hG_lim.eventually (gt_mem_nhds zero_lt_one)] with n hFn hGn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_finRankDet_sub_le_of_near hA (hF_fd n) (hG_fd n) hFn hGn
  rwa [hL'_eq, ← sub_eq_zero.1 (tendsto_nhds_unique (hL.sub hL') hdiff)]
/-- Finite-rank restriction formula for `opFredholmDet`. -/
theorem opFredholmDet_eq_det_restrict {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    opFredholmDet F = LinearMap.det ((1 + F).toLinearMap.restrict (p := W) fun x hx ↦ by
      simpa using W.add_mem hx (hW ⟨x, rfl⟩)) := by
  have hfd := fdRange_of_le hW
  have hfeq : opFredholmDet F = finRankDet F := tendsto_nhds_unique
    (tendsto_finRankDet_eq_opFredholmDet (nuclearENorm_lt_top_of_finiteDimensional hfd)
      (F := fun _ ↦ F) (fun _ ↦ hfd) (by simp)) tendsto_const_nhds
  rw [hfeq, finRankDet_eq_finRankDetOn hW, finRankDetOn]
/-- The Fredholm determinant of `0` equals `1`. -/
@[simp] theorem opFredholmDet_zero : opFredholmDet (0 : H →L[ℂ] H) = 1 := by
  have hle : LinearMap.range (0 : H →L[ℂ] H).toLinearMap ≤ (⊥ : Submodule ℂ H) := by simp
  rw [opFredholmDet_eq_det_restrict hle,
    show ((1 + (0 : H →L[ℂ] H)).toLinearMap.restrict (mapsTo_one_add hle)) = 1 by ext ⟨x, hx⟩,
    map_one]
/-- **Rank-one Fredholm determinant formula:** `opFredholmDet (rankOne ℂ x y) = 1 + ⟪y, x⟫_ℂ`. -/
@[simp] theorem opFredholmDet_rankOne (x y : H) : opFredholmDet (rankOne ℂ x y) = 1 + ⟪y, x⟫_ℂ := by
  by_cases hx : x = 0
  · subst hx; rw [show rankOne ℂ (0 : H) y = 0 by ext v; simp]; simp
  · let W := Submodule.span ℂ {x}
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
    have hW : LinearMap.range (rankOne ℂ x y).toLinearMap ≤ W :=
      fun _ ⟨v, hv⟩ ↦ hv ▸ Submodule.smul_mem W ⟪y, v⟫_ℂ (Submodule.subset_span rfl)
    rw [opFredholmDet_eq_det_restrict hW]
    let bx : Module.Basis (Fin 1) ℂ W :=
      (Module.Basis.span (linearIndependent_unique_iff.2 hx :
        LinearIndependent ℂ (fun _ : Fin 1 ↦ x))).map <|
        LinearEquiv.ofEq _ _ (by simp [W, Set.range_const])
    let T := (1 + rankOne ℂ x y).toLinearMap.restrict (mapsTo_one_add hW)
    change LinearMap.det T = 1 + ⟪y, x⟫_ℂ
    rw [← LinearMap.det_toMatrix bx, Matrix.det_unique, LinearMap.toMatrix_apply,
      show (default : Fin 1) = 0 from rfl,
      show T (bx 0) = (1 + ⟪y, x⟫_ℂ) • bx 0 from Subtype.ext <| by
        change (bx 0 : H) + ⟪y, (bx 0 : H)⟫_ℂ • x = (1 + ⟪y, x⟫_ℂ) • (bx 0 : H)
        rw [show (bx 0 : H) = x by simp [bx], add_smul, one_smul],
      map_smul, bx.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
/-- **Hadamard exponential bound:** `‖opFredholmDet A‖ ≤ Real.exp A.nuclearENorm.toReal`. -/
theorem norm_opFredholmDet_le_exp {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    ‖opFredholmDet A‖ ≤ Real.exp A.nuclearENorm.toReal := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  exact le_of_tendsto_of_tendsto (tendsto_finRankDet_eq_opFredholmDet hA hF_fd hF_lim).norm
    (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_nuc_toReal_of_sub hA
      (Eventually.of_forall fun n ↦ nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)) hF_lim))
    (Eventually.of_forall fun n ↦ norm_finRankDet_le_exp (hF_fd n))
/-- **Trace-norm local Lipschitz perturbation bound for `opFredholmDet`.** -/
theorem norm_opFredholmDet_sub_le {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : ‖opFredholmDet A - opFredholmDet B‖ ≤
      (A - B).nuclearENorm.toReal *
        Real.exp (max A.nuclearENorm.toReal B.nuclearENorm.toReal + 1) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  obtain ⟨G, hG_fd, hG_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hB
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hG_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hG_fd n)
  exact le_of_tendsto_of_tendsto
    ((tendsto_finRankDet_eq_opFredholmDet hA hF_fd hF_lim).sub
      (tendsto_finRankDet_eq_opFredholmDet hB hG_fd hG_lim)).norm
    ((tendsto_nuc_toReal_of_sub (nuc_sub_lt hA hB)
        (Eventually.of_forall fun n ↦ nuc_sub_lt (hF_fin n) (hG_fin n)) (by
          refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
            (by simpa using hF_lim.add hG_lim)
          rw [show F n - G n - (A - B) = (F n - A) - (G n - B) by abel]
          exact nuc_sub_toReal (nuc_sub_lt (hF_fin n) hA) (nuc_sub_lt (hG_fin n) hB))).mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_nuc_toReal_of_sub hA (Eventually.of_forall hF_fin) hF_lim).max
          (tendsto_nuc_toReal_of_sub hB (Eventually.of_forall hG_fin) hG_lim)).add
            tendsto_const_nhds)))
    (Eventually.of_forall fun n ↦ norm_finRankDet_sub_le (hF_fd n) (hG_fd n))
/-- **Trace-norm continuity of `opFredholmDet`.** -/
theorem tendsto_opFredholmDet_of_tendsto_nuclearENorm {α : Type*} {l : Filter α}
    {A_n : α → H →L[ℂ] H} {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (hAn : ∀ᶠ n in l, (A_n n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (A_n n - A).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ opFredholmDet (A_n n)) l (𝓝 (opFredholmDet A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun n ↦ (A_n n - A).nuclearENorm.toReal *
      Real.exp (A.nuclearENorm.toReal + 2)) ?_
    (by simpa using hlim.mul_const (Real.exp (A.nuclearENorm.toReal + 2)))
  filter_upwards [hAn, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hAn_lt hsmall
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have h1 : (A_n n).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 := by
    linarith [nuc_toReal_le_sub_add hAn_lt hA]
  have h2 : max (A_n n).nuclearENorm.toReal A.nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 :=
    max_le h1 (by linarith)
  exact (norm_opFredholmDet_sub_le hAn_lt hA).trans <| mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith)) ENNReal.toReal_nonneg
/-- **Multiplicativity:** `opFredholmDet (A + B + A ∘L B) = opFredholmDet A * opFredholmDet B`. -/
theorem opFredholmDet_mul_formula {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    opFredholmDet (A + B + A ∘L B) = opFredholmDet A * opFredholmDet B := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  obtain ⟨G, hG_fd, hG_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hB
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hG_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hG_fd n)
  have hG_bdd : ∀ᶠ n in atTop, ‖G n‖ ≤ ‖B‖ + 1 := by
    filter_upwards [hG_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hnorm : ‖G n - B‖ ≤ (G n - B).nuclearENorm.toReal := by
      have h2 := ENNReal.toReal_mono (nuc_sub_lt (hG_fin n) hB).ne (enorm_le_nuclearENorm _)
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    linarith [show ‖G n‖ ≤ ‖G n - B‖ + ‖B‖ by simpa using norm_add_le (G n - B) B]
  have hFG_lim : Tendsto (fun n ↦ (F n + G n + F n ∘L G n - (A + B + A ∘L B)).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (hF_lim.add hG_lim).add
        ((hF_lim.mul_const (‖B‖ + 1)).add (hG_lim.const_mul ‖A‖)))
    filter_upwards [hG_bdd] with n hGn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, show F n + G n + F n ∘L G n - (A + B + A ∘L B) =
      ((F n - A) + (G n - B)) + ((F n - A) ∘L G n + A ∘L (G n - B)) by ext x; simp; abel]
    have hFA := nuc_sub_lt (hF_fin n) hA; have hGB := nuc_sub_lt (hG_fin n) hB
    have h1 := nuclearENorm_comp_right_lt_top hFA (G n); have h2 :=
      nuclearENorm_comp_left_lt_top A hGB
    linarith [nuc_add_toReal (nuc_add_lt hFA hGB) (nuc_add_lt h1 h2), nuc_add_toReal hFA hGB,
      nuc_add_toReal h1 h2, (nuc_comp_right_toReal hFA (G n)).trans
        (mul_le_mul_of_nonneg_left hGn ENNReal.toReal_nonneg), nuc_comp_left_toReal A hGB]
  refine tendsto_nhds_unique
    ((tendsto_opFredholmDet_of_tendsto_nuclearENorm
      (nuc_add_lt (nuc_add_lt hA hB) (nuclearENorm_comp_left_lt_top A hB))
      (Eventually.of_forall fun n ↦ nuc_add_lt (nuc_add_lt (hF_fin n) (hG_fin n))
        (nuclearENorm_comp_left_lt_top (F n) (hG_fin n))) hFG_lim).congr fun n ↦ ?_)
    ((tendsto_opFredholmDet_of_tendsto_nuclearENorm hA (Eventually.of_forall hF_fin) hF_lim).mul
      (tendsto_opFredholmDet_of_tendsto_nuclearENorm hB (Eventually.of_forall hG_fin) hG_lim))
  let W : Submodule ℂ H := LinearMap.range (F n).toLinearMap ⊔ LinearMap.range (G n).toLinearMap
  have := hF_fd n; have := hG_fd n; have : FiniteDimensional ℂ W :=
    Submodule.finiteDimensional_sup _ _
  have hFW : LinearMap.range (F n).toLinearMap ≤ W := le_sup_left
  have hGW : LinearMap.range (G n).toLinearMap ≤ W := le_sup_right
  have hFGW : LinearMap.range (F n + G n + F n ∘L G n).toLinearMap ≤ W := fun _ ⟨x, hx⟩ ↦
    hx ▸ W.add_mem (W.add_mem (hFW ⟨x, rfl⟩) (hGW ⟨x, rfl⟩)) (hFW ⟨G n x, rfl⟩)
  rw [opFredholmDet_eq_det_restrict hFGW, opFredholmDet_eq_det_restrict hFW,
    opFredholmDet_eq_det_restrict hGW, ← LinearMap.det_comp]
  congr 1; ext ⟨x, hx⟩
  change x + (F n x + G n x + F n (G n x)) = (x + G n x) + F n (x + G n x); rw [map_add]; abel
/-- **Sylvester–Weinstein–Aronszajn identity (trace-class left factor).** -/
theorem opFredholmDet_comp_comm_of_left {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (B : H₂ →L[ℂ] H₁) : opFredholmDet (A ∘L B) = opFredholmDet (B ∘L A) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  refine tendsto_nhds_unique
    ((tendsto_opFredholmDet_of_tendsto_nuclearENorm (nuclearENorm_comp_right_lt_top hA B)
      (Eventually.of_forall fun n ↦ nuclearENorm_comp_right_lt_top (hF_fin n) B)
      (tendsto_nuc_comp_right B hA hF_fin hF_lim)).congr fun n ↦ ?_)
    (tendsto_opFredholmDet_of_tendsto_nuclearENorm (nuclearENorm_comp_left_lt_top B hA)
      (Eventually.of_forall fun n ↦ nuclearENorm_comp_left_lt_top B (hF_fin n))
      (tendsto_nuc_comp_left B hA hF_fin hF_lim))
  classical
  have := hF_fd n; let W₂ := LinearMap.range (F n).toLinearMap
  let W₁ := W₂.map B.toLinearMap; have : FiniteDimensional ℂ W₁ :=
    Module.Finite.map W₂ B.toLinearMap
  have hFB : LinearMap.range (F n ∘L B).toLinearMap ≤ W₂ := by rintro _ ⟨y, rfl⟩; exact ⟨B y, rfl⟩
  have hBF : LinearMap.range (B ∘L F n).toLinearMap ≤ W₁ := by
    rintro _ ⟨x, rfl⟩; exact ⟨F n x, ⟨x, rfl⟩, rfl⟩
  rw [opFredholmDet_eq_det_restrict hFB, opFredholmDet_eq_det_restrict hBF]
  let b₁ := Module.finBasis ℂ W₁; let b₂ := Module.finBasis ℂ W₂
  let F' : W₁ →ₗ[ℂ] W₂ :=
    { toFun x := ⟨F n x.1, ⟨x.1, rfl⟩⟩, map_add' _ _ := Subtype.ext (map_add (F n) _ _),
      map_smul' _ _ := Subtype.ext (map_smul (F n) _ _) }
  let B' : W₂ →ₗ[ℂ] W₁ :=
    { toFun y := ⟨B y.1, ⟨y.1, y.2, rfl⟩⟩, map_add' _ _ := Subtype.ext (map_add B _ _),
      map_smul' _ _ := Subtype.ext (map_smul B _ _) }
  rw [show ((1 + F n ∘L B).toLinearMap.restrict (mapsTo_one_add hFB)) = 1 + F'.comp B' by
      ext ⟨y, hy⟩; rfl,
    show ((1 + B ∘L F n).toLinearMap.restrict (mapsTo_one_add hBF)) = 1 + B'.comp F' by
      ext ⟨x, hx⟩; rfl,
    ← LinearMap.det_toMatrix b₂, ← LinearMap.det_toMatrix b₁, map_add, map_add,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp b₂ b₁ b₂, LinearMap.toMatrix_comp b₁ b₂ b₁]
  exact Matrix.det_one_add_mul_comm _ _
/-- **Sylvester–Weinstein–Aronszajn identity (trace-class right factor).** -/
theorem opFredholmDet_comp_comm_of_right (A : H₁ →L[ℂ] H₂) {B : H₂ →L[ℂ] H₁}
    (hB : B.nuclearENorm < ∞) : opFredholmDet (A ∘L B) = opFredholmDet (B ∘L A) :=
  (opFredholmDet_comp_comm_of_left hB A).symm
/-- **Sylvester–Weinstein–Aronszajn identity for Hilbert–Schmidt pairs.** -/
theorem opFredholmDet_comp_comm_of_hs {ι₁ ι₂ : Type*}
    {b₁ : HilbertBasis ι₁ ℂ H₁} {b₂ : HilbertBasis ι₂ ℂ H₂}
    {A : H₁ →L[ℂ] H₂} {B : H₂ →L[ℂ] H₁}
    (hA : A.hilbertSchmidtEnergy b₁ ≠ ∞) (hB : B.hilbertSchmidtEnergy b₂ ≠ ∞) :
    opFredholmDet (A ∘L B) = opFredholmDet (B ∘L A) := by
  classical
  let fA : ℓ²(ι₁, H₂) := ⟨fun i ↦ A (b₁ i), (A.hilbertSchmidtEnergy_ne_top_iff_memℓp b₁).1 hA⟩
  let A_S : Finset ι₁ → (H₁ →L[ℂ] H₂) := fun S ↦ b₁.columnOperator (∑ i ∈ S, lp.single 2 i (fA i))
  have hAS_tc (S : Finset ι₁) : (A_S S).nuclearENorm < ∞ := by
    simp only [A_S, map_sum, b₁.columnOperator_single]
    exact (nuclearENorm_sum_le S _).trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ by
      rw [nuclearENorm_smulRight]; exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
  have hdiff_eq (S : Finset ι₁) :
      A_S S - A = b₁.columnOperator ((∑ i ∈ S, lp.single 2 i (fA i)) - fA) := by
    rw [map_sub, b₁.columnOperator_mk A _]
  have hdiff_hs (S : Finset ι₁) : (A_S S - A).hilbertSchmidtEnergy b₁ ≠ ∞ := by
    rw [hdiff_eq, b₁.hilbertSchmidtEnergy_columnOperator]; exact ENNReal.pow_ne_top eNorm_ne_top
  have htail : Tendsto (fun S : Finset ι₁ ↦ (A_S S - A).hilbertSchmidtNorm) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fA)).congr fun S ↦ by
        rw [hdiff_eq, b₁.hilbertSchmidtNorm_columnOperator]
  have hto (S : Finset ι₁) : ENNReal.toReal (ENNReal.ofReal
      ((A_S S - A).hilbertSchmidtNorm * B.hilbertSchmidtNorm)) =
      (A_S S - A).hilbertSchmidtNorm * B.hilbertSchmidtNorm :=
    ENNReal.toReal_ofReal (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
  exact tendsto_nhds_unique
    ((tendsto_opFredholmDet_of_tendsto_nuclearENorm (nuclearENorm_comp_hs_lt_top hA hB)
      (Eventually.of_forall fun S ↦ nuclearENorm_comp_right_lt_top (hAS_tc S) B) (by
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_)
          (by simpa using htail.mul_const B.hilbertSchmidtNorm)
        rw [show A_S S ∘L B - A ∘L B = (A_S S - A) ∘L B by ext y; simp]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (nuclearENorm_comp_hs_le (hdiff_hs S) hB)).trans_eq (hto S))).congr
      fun S ↦ opFredholmDet_comp_comm_of_left (hAS_tc S) B)
    (tendsto_opFredholmDet_of_tendsto_nuclearENorm (nuclearENorm_comp_hs_lt_top hB hA)
      (Eventually.of_forall fun S ↦ nuclearENorm_comp_left_lt_top B (hAS_tc S)) (by
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_)
          (by simpa using htail.const_mul B.hilbertSchmidtNorm)
        rw [show B ∘L A_S S - B ∘L A = B ∘L (A_S S - A) by ext x; simp]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (nuclearENorm_comp_hs_le hB (hdiff_hs S))).trans_eq (by rw [mul_comm, hto S])))
/-- **Invertibility criterion:** for trace-class `A`, `1 + A` is invertible iff
`opFredholmDet A ≠ 0`. -/
theorem isUnit_one_add_iff_opFredholmDet_ne_zero {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    IsUnit (1 + A) ↔ opFredholmDet A ≠ 0 := by
  refine ⟨fun ⟨u, hu_eq⟩ ↦ ?_, fun hne ↦ ?_⟩
  · let B : H →L[ℂ] H := -(u.inv ∘L A)
    have hB : B.nuclearENorm < ∞ := by
      rw [show B = -(u.inv ∘L A) from rfl,
        nuclearENorm_neg]; exact nuclearENorm_comp_left_lt_top _ hA
    have hAB : A + B + A ∘L B = 0 := by
      have hmul : (1 + A) ∘L (1 + B) = 1 := by
        ext x; have hux : (1 + A) (u.inv (A x)) = A x := hu_eq ▸ congrArg (· (A x)) u.val_inv
        change (1 + A) (x + -(u.inv (A x))) = x; rw [map_add, map_neg, hux]; change x + A x + -A x =
          x; abel
      exact add_left_cancel ((hmul ▸ (show (1 + A) ∘L (1 + B) = 1 + (A + B + A ∘L B) by
        ext x; simp; abel)).symm.trans (add_zero 1).symm)
    exact left_ne_zero_of_mul_eq_one
      (by rw [← opFredholmDet_mul_formula hA hB, hAB, opFredholmDet_zero])
  · by_contra hnot
    have hnot_res : (-1 : ℂ) ∉ resolventSet ℂ A := fun hu ↦ hnot <| by
      rw [show 1 + A = -((algebraMap ℂ (H →L[ℂ] H) (-1)) - A) by
        ext x; change x + A x = -((-1 : ℂ) • x - A x); simp [sub_eq_add_neg, add_comm]]
      exact (spectrum.mem_resolventSet_iff.1 hu).neg
    obtain ⟨w, hw_mem, hw_ne⟩ :=
      (((A.isCompactOperator_of_nuclearENorm_ne_top hA.ne).hasEigenvalue_or_mem_resolventSet
        (by norm_num : (-1 : ℂ) ≠ 0)).resolve_right hnot_res).exists_hasEigenvector
    let v : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw_ne)]
    have h1Av : (1 + A) v = 0 := by
      rw [map_smul, show (1 + A) w = 0 by
        simp [add_apply, show A w = -w by simpa [Module.End.mem_eigenspace_iff] using hw_mem],
        smul_zero]
    let B : H →L[ℂ] H := -rankOne ℂ v v
    have hB : B.nuclearENorm < ∞ := by
      rw [show B = -rankOne ℂ v v from rfl, nuclearENorm_neg]; exact nuclearENorm_rankOne_lt_top v v
    have hAB : A + B + A ∘L B = A := by
      ext x; simp only [add_apply, comp_apply, B, neg_apply, map_neg]
      have h1 : A x + -rankOne ℂ v v x + -A (rankOne ℂ v v x) =
          A x - (1 + A) (rankOne ℂ v v x) := by
        change _ = A x - (rankOne ℂ v v x + A (rankOne ℂ v v x)); abel
      rw [h1, rankOne_apply, map_smul, h1Av, smul_zero, sub_zero]
    have hB_det : opFredholmDet B = 0 := by
      rw [← show rankOne ℂ v (-v) = B by ext x; simp [B, rankOne_apply], opFredholmDet_rankOne,
        inner_neg_left, inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
    exact hne (by rw [← hAB, opFredholmDet_mul_formula hA hB, hB_det, mul_zero])

end FredholmDetCore

/-! ### First-Order Trace Expansion and Complex Jacobi Variational Formula -/

section JacobiFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hasDerivAt_det_one_add_smul_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    HasDerivAt (fun z : ℂ ↦ ((1 : Matrix (Fin m) (Fin m) ℂ) + z • M).det) M.trace 0 := by
  let a : Equiv.Perm (Fin m) → Fin m → ℂ := fun σ i ↦ (1 : Matrix (Fin m) (Fin m) ℂ) (σ i) i
  have hdet (z : ℂ) : ((1 : Matrix (Fin m) (Fin m) ℂ) + z • M).det = ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, (a σ i + z * M (σ i) i) := by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; rfl
  have hstep : HasDerivAt (fun z : ℂ ↦ ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, (a σ i + z * M (σ i) i))
      (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∑ i ∈ Finset.univ,
        (∏ j ∈ Finset.univ.erase i, (a σ j + 0 * M (σ j) j)) * M (σ i) i) 0 :=
    HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ <| by
      simpa only [smul_eq_mul] using (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ by
        have hd := (hasDerivAt_const (0 : ℂ) (a σ i)).add
          ((hasDerivAt_id (0 : ℂ)).mul_const (M (σ i) i))
        rw [zero_add, one_mul] at hd
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
  have hval : (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∑ i ∈ Finset.univ,
      (∏ j ∈ Finset.univ.erase i, (a σ j + 0 * M (σ j) j)) * M (σ i) i) = M.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, zero_mul, add_zero,
        Matrix.trace, Matrix.diag]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have h1 : (∏ j ∈ Finset.univ.erase i, a 1 j) = 1 :=
          Finset.prod_eq_one fun j _ ↦ Matrix.one_apply_eq j
        rw [h1, one_mul]; rfl
    · intro σ _ hσ1
      obtain ⟨k, hk⟩ : ∃ k : Fin m, σ k ≠ k := by
        by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
      rw [Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
      by_cases hik : i = k
      · subst hik
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by
          simp [a, Matrix.one_apply_ne fun h ↦ hk (σ.injective h)]), zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩) (by
          simp [a, Matrix.one_apply_ne hk]), zero_mul]
    · simp
  exact hval ▸ hstep.congr_of_eventuallyEq (Eventually.of_forall hdet)
private lemma norm_opFredholmDet_smul_sub_one_add_trace_le_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) (z : ℂ) :
    ‖opFredholmDet (z • F) - (1 + z * opTrace F)‖ ≤
      ‖z‖ ^ 2 * F.nuclearENorm.toReal ^ 2 * Real.exp (‖z‖ * F.nuclearENorm.toReal + 2) := by
  classical
  by_cases hF0 : F = 0; · subst hF0; simp
  by_cases hz0 : z = 0; · subst hz0; simp
  have hF_fin := nuclearENorm_lt_top_of_finiteDimensional hF
  have hd_pos : 0 < F.nuclearENorm.toReal :=
    ENNReal.toReal_pos (mt (nuclearENorm_eq_zero F).1 hF0) hF_fin.ne
  let W := LinearMap.range F.toLinearMap
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W; let bW := stdOrthonormalBasis ℂ W
  let T₁ : W →ₗ[ℂ] W := F.toLinearMap.restrict (p := W) fun x _ ↦ ⟨x, rfl⟩
  let M := LinearMap.toMatrix bW.toBasis bW.toBasis T₁
  have hwf (w : ℂ) : LinearMap.range (w • F).toLinearMap ≤ W :=
    fun _ ⟨x, hx⟩ ↦ hx ▸ W.smul_mem w ⟨x, rfl⟩
  have hp_eq (w : ℂ) : opFredholmDet (w • F) = ((1 : Matrix _ _ ℂ) + w • M).det := by
    rw [opFredholmDet_eq_det_restrict (hwf w), show ((1 + w • F).toLinearMap.restrict
        (mapsTo_one_add (hwf w))) = 1 + w • T₁ by ext ⟨x, hx⟩; rfl,
      ← LinearMap.det_toMatrix bW.toBasis, map_add, map_smul, LinearMap.toMatrix_one]
  have hM_tr : M.trace = opTrace F := by
    rw [opTrace_eq_linearMap_trace_restrict (le_refl W),
      LinearMap.trace_eq_matrix_trace ℂ bW.toBasis]
  let p : ℂ → ℂ := fun w ↦ ((1 : Matrix _ _ ℂ) + w • M).det
  let h : ℂ → ℂ := fun w ↦ p w - (1 + w * M.trace)
  have hp_diff : Differentiable ℂ p := differentiable_det_add_smul 1 M
  have hh_diff : Differentiable ℂ h :=
    hp_diff.sub ((differentiable_const 1).add (differentiable_id.mul_const M.trace))
  have hh'0 : deriv h 0 = 0 := by
    have hd : HasDerivAt h (M.trace - (0 + 1 * M.trace)) 0 :=
      (hasDerivAt_det_one_add_smul_zero M).sub
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_id (0 : ℂ)).mul_const M.trace))
    rw [hd.deriv]; ring
  have hderiv_h (w : ℂ) : deriv h w = deriv p w - M.trace := by
    have hd := (hasDerivAt_const w (1 : ℂ)).add ((hasDerivAt_id w).mul_const M.trace)
    rw [zero_add, one_mul] at hd; exact ((hp_diff w).hasDerivAt.sub hd).deriv
  let d := F.nuclearENorm.toReal; let R := d⁻¹
  have hp2_bound (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) ‖z‖) :
      ‖deriv (deriv h) w‖ ≤ 2 * d ^ 2 * Real.exp (‖z‖ * d + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [show deriv (deriv h) w = iteratedDeriv 2 p w by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hderiv_h, deriv_sub_const]]
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (inv_pos.2 hd_pos : 0 < R)
      hp_diff.diffContOnCl (c := w) (C := Real.exp (‖z‖ * d + 1)) fun ζ hζ ↦ ?_).trans_eq ?_
    · change ‖((1 : Matrix _ _ ℂ) + ζ • M).det‖ ≤ _; rw [← hp_eq ζ]
      refine (norm_opFredholmDet_le_exp (nuc_smul_lt ζ hF_fin)).trans (Real.exp_le_exp.2 ?_)
      have hdist : ‖ζ - w‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      have hζ_le : ‖ζ‖ ≤ ‖z‖ + R := by
        linarith [show ‖ζ‖ ≤ ‖ζ - w‖ + ‖w‖ by simpa using norm_add_le (ζ - w) w]
      rw [nuc_smul_toReal]
      exact (mul_le_mul_of_nonneg_right hζ_le hd_pos.le).trans_eq
        (by rw [add_mul, inv_mul_cancel₀ hd_pos.ne'])
    · change (Nat.factorial 2 : ℝ) * Real.exp (‖z‖ * d + 1) / d⁻¹ ^ 2 = _
      rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num, inv_pow, div_inv_eq_mul]; ring
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖z‖ :=
    Metric.mem_closedBall_self (norm_nonneg z)
  have hh'_le (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) ‖z‖) :
      ‖deriv h w‖ ≤ (2 * d ^ 2 * Real.exp (‖z‖ * d + 1)) * ‖z‖ := by
    have hm1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (s := Metric.closedBall (0 : ℂ) ‖z‖) (fun ζ _ ↦ hh_diff.contDiff.differentiable_deriv_two ζ)
      hp2_bound (convex_closedBall 0 ‖z‖) h0_mem hw
    rw [hh'0, sub_zero, sub_zero] at hm1
    exact hm1.trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hw)
      (by positivity))
  have hh_le := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (s := Metric.closedBall (0 : ℂ) ‖z‖) (fun w _ ↦ hh_diff w) hh'_le
    (convex_closedBall 0 ‖z‖) h0_mem (by simp [Metric.mem_closedBall] : z ∈ _)
  rw [show h 0 = 0 by simp [h, p], sub_zero, sub_zero] at hh_le; rw [hp_eq z, ← hM_tr]
  calc ‖h z‖ ≤ ‖z‖ ^ 2 * d ^ 2 * (2 * Real.exp (‖z‖ * d + 1)) := by linarith
    _ ≤ ‖z‖ ^ 2 * d ^ 2 * Real.exp (‖z‖ * d + 2) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right
          (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
          (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; ring_nf)) (by positivity)
/-- **Quadratic first-order trace expansion for `z • A`.** -/
theorem norm_opFredholmDet_smul_sub_one_add_mul_opTrace_le
    {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) (z : ℂ) :
    ‖opFredholmDet (z • A) - (1 + z * opTrace A)‖ ≤
      ‖z‖ ^ 2 * A.nuclearENorm.toReal ^ 2 * Real.exp (‖z‖ * A.nuclearENorm.toReal + 2) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hFn_nlim := tendsto_nuc_toReal_of_sub hA (Eventually.of_forall hF_fin) hF_lim
  exact le_of_tendsto_of_tendsto
    ((tendsto_opFredholmDet_of_tendsto_nuclearENorm (nuc_smul_lt z hA)
      (Eventually.of_forall fun n ↦ nuc_smul_lt z (hF_fin n))
      (squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
        (fun n ↦ by rw [← smul_sub, nuc_smul_toReal]) (by simpa using hF_lim.const_mul ‖z‖))).sub
      ((tendsto_const_nhds (x := (1 : ℂ))).add
        ((tendsto_opTrace_of_tendsto_nuc hA (Eventually.of_forall hF_fin) hF_lim).const_mul
          z))).norm
    (((hFn_nlim.pow 2).const_mul (‖z‖ ^ 2)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((hFn_nlim.const_mul ‖z‖).add (tendsto_const_nhds (x := (2 : ℝ))))))
    (Eventually.of_forall fun n ↦ norm_opFredholmDet_smul_sub_one_add_trace_le_of_fd (hF_fd n) z)
/-- **Quadratic first-order trace expansion for `opFredholmDet A`.** -/
theorem norm_opFredholmDet_sub_one_add_opTrace_le {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    ‖opFredholmDet A - (1 + opTrace A)‖ ≤
      A.nuclearENorm.toReal ^ 2 * Real.exp (A.nuclearENorm.toReal + 2) := by
  simpa using norm_opFredholmDet_smul_sub_one_add_mul_opTrace_le hA 1
/-- **Derivative of `z ↦ opFredholmDet (z • A)` at `z = 0`.** -/
theorem hasDerivAt_opFredholmDet_smul_zero {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    HasDerivAt (fun z : ℂ ↦ opFredholmDet (z • A)) (opTrace A) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let d := A.nuclearENorm.toReal; let K := d ^ 2 * Real.exp (d + 2) + 1
  have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one (div_pos hε hK))] with z hz
  have hz_lt : ‖z‖ < min 1 (ε / K) := by simpa [Metric.mem_ball] using hz
  rw [zero_add, zero_smul, opFredholmDet_zero, smul_eq_mul, sub_sub]
  calc ‖opFredholmDet (z • A) - (1 + z * opTrace A)‖
      ≤ ‖z‖ ^ 2 * d ^ 2 * Real.exp (d + 2) :=
        (norm_opFredholmDet_smul_sub_one_add_mul_opTrace_le hA z).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add_left
            (mul_le_of_le_one_left ENNReal.toReal_nonneg (hz_lt.le.trans (min_le_left _ _))) 2))
            (by positivity))
    _ ≤ ‖z‖ * ((ε / K) * K) := by
        rw [show ‖z‖ ^ 2 * d ^ 2 * Real.exp (d + 2) =
          ‖z‖ * (‖z‖ * (d ^ 2 * Real.exp (d + 2))) by ring]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)).trans
          (mul_le_mul_of_nonneg_right (hz_lt.le.trans (min_le_right _ _)) hK.le)) (norm_nonneg z)
    _ = ε * ‖z‖ := by rw [div_mul_cancel₀ _ hK.ne', mul_comm]
/-- **Complex Jacobi variational formula for `opFredholmDet`.** -/
theorem hasDerivAt_opFredholmDet_of_tendsto_nuclearENorm
    {A : ℂ → (H →L[ℂ] H)} {A' : H →L[ℂ] H} {z₀ : ℂ}
    (hAz₀ : (A z₀).nuclearENorm < ∞) (hA' : A'.nuclearENorm < ∞)
    (hA_near : ∀ᶠ w in 𝓝 (0 : ℂ), (A (z₀ + w)).nuclearENorm < ∞)
    (hdiff : Tendsto (fun w : ℂ ↦ (w⁻¹ • (A (z₀ + w) - A z₀) - A').nuclearENorm.toReal)
      (𝓝[≠] (0 : ℂ)) (𝓝 0))
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + A z₀) :
    HasDerivAt (fun z : ℂ ↦ opFredholmDet (A z))
      (opFredholmDet (A z₀) * opTrace (u.inv ∘L A')) z₀ := by
  let B : ℂ → (H →L[ℂ] H) := fun w ↦ u.inv ∘L (A (z₀ + w) - A z₀); let B' := u.inv ∘L A'
  have huv (y : H) : (u : H →L[ℂ] H) (u.inv y) = y := congrArg (fun T : H →L[ℂ] H ↦ T y) u.val_inv
  have hB' := nuclearENorm_comp_left_lt_top u.inv hA'
  have hB_near : ∀ᶠ w in 𝓝 (0 : ℂ), (B w).nuclearENorm < ∞ :=
    hA_near.mono fun _ hw ↦ nuclearENorm_comp_left_lt_top u.inv (nuc_sub_lt hw hAz₀)
  have hB_diff : Tendsto (fun w : ℂ ↦ (w⁻¹ • B w - B').nuclearENorm.toReal)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun w ↦ ?_)
      (by simpa using hdiff.const_mul ‖u.inv‖)
    have hrew : w⁻¹ • B w - B' = u.inv ∘L (w⁻¹ • (A (z₀ + w) - A z₀) - A') := by ext y; simp [B, B']
    by_cases hw_lt : (w⁻¹ • (A (z₀ + w) - A z₀) - A').nuclearENorm < ∞
    · rw [hrew]; exact nuc_comp_left_toReal u.inv hw_lt
    · have htop : (w⁻¹ • (A (z₀ + w) - A z₀) - A').nuclearENorm = ∞ := top_unique (not_lt.1 hw_lt)
      have htop_B : (w⁻¹ • B w - B').nuclearENorm = ∞ := by
        by_contra hne; apply hw_lt
        rw [show w⁻¹ • (A (z₀ + w) - A z₀) - A' = (u : H →L[ℂ] H) ∘L (w⁻¹ • B w - B') by
          ext y; rw [hrew, comp_apply, comp_apply, huv]]
        exact nuclearENorm_comp_left_lt_top (u : H →L[ℂ] H) (lt_top_iff_ne_top.2 hne)
      simp [htop, htop_B]
  have hB0 : B 0 = 0 := by simp [B]
  have ho : (fun w : ℂ ↦ opFredholmDet (B w) - opFredholmDet (w • B')) =o[𝓝 0] (fun w : ℂ ↦ w) := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    let C := Real.exp (B'.nuclearENorm.toReal + 2); have hC : 0 < C := Real.exp_pos _
    filter_upwards [hB_near, eventually_nhdsWithin_iff.1 (hB_diff.eventually
      (gt_mem_nhds (lt_min zero_lt_one (div_pos hε hC)))),
      Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw_lt hw_p hw_b
    by_cases hw0 : w = 0; · subst hw0; simp [hB0]
    · specialize hw_p hw0
      have hw1 : ‖w‖ ≤ 1 := (by simpa [Metric.mem_ball] using hw_b : ‖w‖ < 1).le
      have hwB' := nuc_smul_lt w hB'
      have hsub_to : (B w - w • B').nuclearENorm.toReal =
          ‖w‖ * (w⁻¹ • B w - B').nuclearENorm.toReal := by
        rw [show B w - w • B' = w • (w⁻¹ • B w - B') by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hw0, one_smul], nuc_smul_toReal]
      have hwB'_le : (w • B').nuclearENorm.toReal ≤ B'.nuclearENorm.toReal := by
        rw [nuc_smul_toReal]; exact mul_le_of_le_one_left ENNReal.toReal_nonneg hw1
      have hBw_le : (B w).nuclearENorm.toReal ≤ B'.nuclearENorm.toReal + 1 := by
        have h1 := nuc_toReal_le_sub_add hw_lt hwB'
        have hprod1 : ‖w‖ * (w⁻¹ • B w - B').nuclearENorm.toReal ≤ 1 :=
          (mul_le_of_le_one_left ENNReal.toReal_nonneg hw1).trans (hw_p.le.trans (min_le_left _ _))
        linarith
      calc ‖opFredholmDet (B w) - opFredholmDet (w • B')‖ ≤ (‖w‖ * (ε / C)) * C :=
            (norm_opFredholmDet_sub_le hw_lt hwB').trans <| by
              rw [hsub_to]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_p.le.trans (min_le_right _ _))
                (norm_nonneg w)) (Real.exp_le_exp.2 (by
                  linarith [max_le hBw_le (hwB'_le.trans (by linarith))]))
                (Real.exp_nonneg _) (by positivity)
        _ = ε * ‖w‖ := by rw [mul_assoc, div_mul_cancel₀ _ hC.ne', mul_comm]
  have hB_deriv : HasDerivAt (fun w : ℂ ↦ opFredholmDet (B w)) (opTrace B') 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine (ho.add (hasDerivAt_iff_isLittleO_nhds_zero.1
      (hasDerivAt_opFredholmDet_smul_zero hB'))).congr' (Eventually.of_forall fun w ↦ by
      simp only [zero_add, zero_smul, opFredholmDet_zero, hB0]; abel) EventuallyEq.rfl
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (hasDerivAt_iff_isLittleO_nhds_zero.1
    (hB_deriv.const_mul (opFredholmDet (A z₀)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hB_near] with w hw
  have hid : A z₀ + B w + A z₀ ∘L B w = A (z₀ + w) := by
    ext y
    have h1 : B w y + A z₀ (B w y) = A (z₀ + w) y - A z₀ y := by
      change (1 + A z₀) (B w y) = (A (z₀ + w) - A z₀) y; rw [← hu]; exact huv _
    change A z₀ y + B w y + A z₀ (B w y) = A (z₀ + w) y; rw [add_assoc, h1]; abel
  simp only [zero_add, hB0, opFredholmDet_zero, mul_one]
  rw [← hid, opFredholmDet_mul_formula hAz₀ hw]

end JacobiFormula

end Papers.arxiv_2301_11388
