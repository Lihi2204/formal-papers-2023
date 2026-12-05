module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.VariationalCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Subproblem Optimality Conditions and Monotonicity on the Stiefel Manifold

This module formalizes the exact block-$k$ subproblem objective, formal subproblem subdifferential,
$\mathrm{BS}_k$-points (Definition 3.5), necessary block-$k$ optimality conditions (`eq:necessary`),
global-optimality inclusion $\mathrm{GlobalOpt} \subseteq \mathrm{BS}_k$ (Theorem 3.8(b)),
monotonicity $\mathrm{BS}_{k+1} \subseteq \mathrm{BS}_k$ (Theorem 3.8(c)), and
reverse-inclusion counterexamples (Theorem 3.8(d)) from Ganzhao Yuan, *"A Block Coordinate Descent
Method for Nonsmooth Composite Optimization under Orthogonality Constraints"* (`arXiv:2304.03641v4`,
`iclr2026_conference.tex`, Section 3 and Appendix F.3). Remaining
relations (including Theorem 3.8(a)) live in `Papers.«arxiv-2304.03641».StationarityRelations`.

## Main declarations

* `obcdExactERealObj`: subproblem objective $\mathcal{K}$ (`eq:maj:2`), identity evaluation,
  and equivalence with `obcdQuadERealObj`.
* `obcdExactSubgradSet`, `vecMat_reducedHessian_mulVec_sub_one`,
  `zero_mem_stiefelCanonicalGrad_obcdExactSubgradSet_one_iff`: formal Euclidean/Riemannian
  subproblem subgradients and block skew-symmetry at $V = I_k$.
* `IsBSkPoint`, `IsBlockNecessaryPoint`, `IsCoupledABSkPoint`: Definition 3.5 and the necessary
  block-$k$ stationarity condition `eq:necessary`.
* `IsBlockCompatibleWeight`, `isBlockCompatibleWeight_reducedHessian`,
  `isBlockCompatibleWeight_smul_one`, `isBSkPoint_of_succ`, `isBSkPoint_reducedHessian_of_succ`,
  `isBSkPoint_smul_one_of_succ`: $\mathrm{BS}_{k+1} \subseteq \mathrm{BS}_k$ (Theorem 3.8(c)).
* `euclMatLIE`, `innerLimitingSubdiff_comp_euclMatLIE_iff`, `blockUpdateLin`,
  `hasStrictFDerivAt_blockUpdate_eucl`, `adjoint_blockUpdateLin`: Frobenius isometry transport
  and linearization of the block update map.
* `isBSkPoint_of_isMinOn_compositeObj`, `nonvacuity_isBSkPoint_of_isMinOn_compositeObj`,
  `counterexample_theorem_relation_d_crit_not_bs2`,
  `counterexample_theorem_relation_d_bsk_not_globalMin`,
  `counterexample_theorem_relation_d_bs2_not_bs3`: Theorem 3.8(b), non-vacuity witness, and (d).

## Source correspondence (`iclr2026_conference.tex`, `arXiv:2304.03641v4`, Sec. 3 & App. F.3)

* `L667`, `L2791–2793` (`\label{eq:necessary}`) -> `obcdExactSubgradSet`,
  `vecMat_reducedHessian_mulVec_sub_one`,
  `zero_mem_stiefelCanonicalGrad_obcdExactSubgradSet_one_iff`.
* Definition 3.5 (`L681–685`) -> `obcdExactERealObj`, `IsBSkPoint`; `\label{eq:necessary}`
  (`L2793`) -> `IsBlockNecessaryPoint`, `IsCoupledABSkPoint`.
* Theorem 3.8(b)–(d) (`\label{theorem:relation}`, `L735–739, 2810–2830`) ->
  `isBSkPoint_of_isMinOn_compositeObj`, `isBSkPoint_of_succ`,
  `isBSkPoint_reducedHessian_of_succ`, `isBSkPoint_smul_one_of_succ`,
  `counterexample_theorem_relation_d_crit_not_bs2`,
  `counterexample_theorem_relation_d_bsk_not_globalMin`,
  `counterexample_theorem_relation_d_bs2_not_bs3`.
-/

public section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker NNReal Pointwise

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Subproblem Objectives, Formal Subdifferentials, and Stationarity Definitions -/

section Definitions

private lemma real_inner_eq_trace_transpose_mul {m p : ℕ} (A B : Matrix (Fin m) (Fin p) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : (∑ i ∈ s, g i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hg a (Finset.mem_insert_self a s), ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)⟩

private lemma ereal_add_coe_le_add_coe_iff {u v : EReal} (c : ℝ) :
    u + (c : EReal) ≤ v + (c : EReal) ↔ u ≤ v := by
  cases u with
  | bot => simp
  | top =>
    cases v with
    | bot => simp
    | top => simp
    | coe y => simp [← EReal.coe_add]
  | coe x =>
    cases v with
    | bot => simp
    | top => simp
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- Extended-real block-$k$ subproblem objective (`eq:maj:2`, Definition 3.5,
`iclr2026_conference.tex:483–486, 681–685`, `arXiv:2304.03641v4`):
$\mathcal{K}(V; X, \mathcal{B}) = h(V U_{\mathcal{B}}^\top X) +
\frac{1}{2}\|V - I_k\|_{Q + \theta I}^2 +
\langle V - I_k, [\nabla f(X) X^\top]_{\mathcal{B}\mathcal{B}} \rangle$. -/
noncomputable def obcdExactERealObj {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) : EReal :=
  rowSepPenalty hRow (V * ((blockIndMat B)ᵀ * X)) +
    (((1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
      ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ : ℝ) : EReal)

/-- Definitional expansion of `obcdExactERealObj`. -/
theorem obcdExactERealObj_def {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) :
    obcdExactERealObj gradfX hRow X B Q θ V =
      rowSepPenalty hRow (V * ((blockIndMat B)ᵀ * X)) +
        (((1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
          ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ : ℝ) : EReal) := by
  unfold obcdExactERealObj; rfl

@[simp]
theorem obcdExactERealObj_one {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ) :
    obcdExactERealObj gradfX hRow X B Q θ 1 = rowSepPenalty hRow ((blockIndMat B)ᵀ * X) := by
  rw [obcdExactERealObj_def, sub_self, Matrix.one_mul, weightedNormSq_def, Matrix.vec_zero,
    Matrix.mulVec_zero, zero_dotProduct, mul_zero, inner_zero_left, add_zero, EReal.coe_zero,
    add_zero]

/-- For symmetric `Q` and $V \in \mathrm{St}(k, k)$, `obcdExactERealObj` differs from
`obcdQuadERealObj (rowSepPenalty hRow)` by a constant independent of `V`. -/
theorem obcdExactERealObj_eq_obcdQuadERealObj_add {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    obcdExactERealObj gradfX hRow X B Q θ V =
      obcdQuadERealObj (rowSepPenalty hRow) ((blockIndMat B)ᵀ * X) Q
        (reducedLinearMat gradfX X B Q θ) V +
        (((1 / 2 : ℝ) * weightedNormSq Q 1 + θ * (k : ℝ) -
          ⟪(1 : Matrix (Fin k) (Fin k) ℝ),
            (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ : ℝ) : EReal) :=
  obcdExactEReal_eq_obcdQuadERealObj_add (rowSepPenalty hRow) gradfX X B hQ θ hV

/-- Equivalence of minimizers on $\mathrm{St}(k, k)$ between `obcdExactERealObj` and
`obcdQuadERealObj (rowSepPenalty hRow)` when `Q` is symmetric (`\label{lemma:2by2:reduction}`,
`iclr2026_conference.tex:532–546`, `arXiv:2304.03641v4`). -/
theorem isMinOn_obcdExactERealObj_iff_obcdQuadERealObj {n r k : ℕ}
    (gradfX : Matrix (Fin n) (Fin r) ℝ) (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    IsMinOn (obcdExactERealObj gradfX hRow X B Q θ) (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V ↔
      IsMinOn
        (obcdQuadERealObj (rowSepPenalty hRow) ((blockIndMat B)ᵀ * X) Q
          (reducedLinearMat gradfX X B Q θ))
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V :=
  isMinOn_obcdExactEReal_iff_obcdQuadERealObj (rowSepPenalty hRow) gradfX X B hQ θ hV

/-- Formal Euclidean subgradient set for the block-$k$ subproblem
(`iclr2026_conference.tex:667, 2791`, `arXiv:2304.03641v4`):
$\ddot{\mathbf{G}} = \mathrm{mat}((Q + \theta I)\,\mathrm{vec}(V - I_k)) +
U_{\mathcal{B}}^\top [\nabla f(X) + \partial h(X^+)] X^\top U_{\mathcal{B}}$. -/
noncomputable def obcdExactSubgradSet {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {G | ∃ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow)
      (blockUpdate X B V),
    G = vecMat ((Q + θ • 1) *ᵥ (V - 1).vec) +
      (blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ) * blockIndMat B}

/-- Definitional expansion of `obcdExactSubgradSet`. -/
theorem obcdExactSubgradSet_def {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) :
    obcdExactSubgradSet gradfX hRow X B Q θ V =
      {G | ∃ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow)
          (blockUpdate X B V),
        G = vecMat ((Q + θ • 1) *ᵥ (V - 1).vec) +
          (blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ) * blockIndMat B} := by
  unfold obcdExactSubgradSet; rfl

/-- Kronecker matricization identity (`\label{app:lemma:X:and:V:2}`,
`iclr2026_conference.tex:2478–2483`, `arXiv:2304.03641v4`):
$\mathrm{mat}(\underline{Q}\,\mathrm{vec}(V - I_k)) =
U_{\mathcal{B}}^\top \mathrm{mat}(H\,\mathrm{vec}(X^+ - X)) X^\top U_{\mathcal{B}}$. -/
theorem vecMat_reducedHessian_mulVec_sub_one {n r k : ℕ}
    (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) (V : Matrix (Fin k) (Fin k) ℝ) :
    vecMat (reducedHessian H X B *ᵥ (V - 1).vec) =
      (blockIndMat B)ᵀ * (vecMat (H *ᵥ (blockUpdate X B V - X).vec) * Xᵀ) * blockIndMat B := by
  set Z : Matrix (Fin k) (Fin r) ℝ := (blockIndMat B)ᵀ * X
  have hdiff : blockUpdate X B V - X = blockIndMat B * (V - 1) * Z := by
    rw [blockUpdate_def, add_sub_cancel_left]; simp only [Z, Matrix.mul_assoc]
  have hvec1 : (blockUpdate X B V - X).vec = (Zᵀ ⊗ₖ blockIndMat B) *ᵥ (V - 1).vec := by
    rw [hdiff, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  set U : Matrix (Fin n) (Fin r) ℝ := vecMat (H *ᵥ (blockUpdate X B V - X).vec)
  have hUvec : H *ᵥ (blockUpdate X B V - X).vec = U.vec := (vec_vecMat _).symm
  have htr : (Zᵀ ⊗ₖ blockIndMat B)ᵀ = (Zᵀ)ᵀ ⊗ₖ (blockIndMat B)ᵀ := by
    rw [← Matrix.kroneckerMap_transpose]
  rw [reducedHessian_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hvec1,
    hUvec, htr, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, vecMat_vec]
  simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- At $V = I_k$, vanishing of the formal Riemannian subgradient of `obcdExactSubgradSet`
(`iclr2026_conference.tex:667, 2791–2793`, `\label{eq:necessary}`,
`arXiv:2304.03641v4`) is equivalent to the block skew-symmetry condition `eq:necessary`. -/
theorem zero_mem_stiefelCanonicalGrad_obcdExactSubgradSet_one_iff {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ) :
    (0 : Matrix (Fin k) (Fin k) ℝ) ∈
        Matrix.stiefelCanonicalGrad 1 '' obcdExactSubgradSet (gradf X) hRow X B Q θ 1 ↔
      ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X,
        (blockIndMat B)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B = 0 := by
  rw [Set.mem_image, obcdExactSubgradSet_def]
  have hzero : vecMat ((Q + θ • 1) *ᵥ ((1 : Matrix (Fin k) (Fin k) ℝ) - 1).vec) = 0 := by
    ext i j; simp [sub_self, Matrix.vec_zero, vecMat_apply]
  refine ⟨fun ⟨Gsub, ⟨Hmat, hH, hGsub⟩, h0⟩ ↦ ?_, fun ⟨G, hG, hskew⟩ ↦ ?_⟩
  · rw [blockUpdate_one] at hH
    rw [hzero, zero_add] at hGsub
    let G := gradf X + Hmat
    have hG : G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X := by
      rw [mem_innerLimitingSubdiff_compositeObj_iff hf]
      simpa only [G, add_sub_cancel_left] using hH
    refine ⟨G, hG, ?_⟩
    rw [Matrix.stiefelCanonicalGrad_def, Matrix.one_mul, Matrix.mul_one, hGsub] at h0
    have htr : ((blockIndMat B)ᵀ * (G * Xᵀ) * blockIndMat B)ᵀ =
        (blockIndMat B)ᵀ * (X * Gᵀ) * blockIndMat B := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [htr] at h0
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h0
  · have hH : G - gradf X ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X :=
      (mem_innerLimitingSubdiff_compositeObj_iff hf hRow X G).mp hG
    refine ⟨(blockIndMat B)ᵀ * (G * Xᵀ) * blockIndMat B,
      ⟨G - gradf X, by rwa [blockUpdate_one], by rw [hzero, zero_add, add_sub_cancel]⟩, ?_⟩
    rw [Matrix.stiefelCanonicalGrad_def, Matrix.one_mul, Matrix.mul_one]
    have htr : ((blockIndMat B)ᵀ * (G * Xᵀ) * blockIndMat B)ᵀ =
        (blockIndMat B)ᵀ * (X * Gᵀ) * blockIndMat B := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [htr]
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using hskew

/-- Block-$k$ Stationary Point (`BS_k`-point, Definition 3.5,
`iclr2026_conference.tex:681–685`, `arXiv:2304.03641v4`):
$X \in \mathrm{St}(n, r)$ and
$I_k \in \arg\min_{V \in \mathrm{St}(k, k)} \mathcal{K}(V; X, \mathcal{B})$ for every $k$-element
working set $\mathcal{B} \in \mathrm{allKBlocks}\,n\,k$. -/
def IsBSkPoint {n r : ℕ} (k : ℕ) (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal)
    (Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
    ∀ B ∈ allKBlocks n k,
      IsMinOn (obcdExactERealObj gradfX hRow X B.toEmbedding (Q B) θ)
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) 1

/-- Definitional expansion of `IsBSkPoint`. -/
theorem isBSkPoint_def {n r : ℕ} (k : ℕ) (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal)
    (Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    IsBSkPoint k gradfX hRow Q θ X =
      (X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        ∀ B ∈ allKBlocks n k,
          IsMinOn (obcdExactERealObj gradfX hRow X B.toEmbedding (Q B) θ)
            (Matrix.stiefelMatrixSet (Fin k) (Fin k)) 1) := by
  unfold IsBSkPoint; rfl

@[simp]
theorem isBSkPoint_iff {n r : ℕ} {k : ℕ} {gradfX : Matrix (Fin n) (Fin r) ℝ}
    {hRow : (Fin r → ℝ) → EReal}
    {Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} {θ : ℝ}
    {X : Matrix (Fin n) (Fin r) ℝ} :
    IsBSkPoint k gradfX hRow Q θ X ↔
      X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        ∀ B ∈ allKBlocks n k,
          IsMinOn (obcdExactERealObj gradfX hRow X B.toEmbedding (Q B) θ)
            (Matrix.stiefelMatrixSet (Fin k) (Fin k)) 1 := by
  unfold IsBSkPoint; rfl

/-- Necessary block-$k$ first-order stationarity condition (`\label{eq:necessary}`,
`iclr2026_conference.tex:2793`, `arXiv:2304.03641v4`):
$X \in \mathrm{St}(n, r)$ and for every $\mathcal{B} \in \mathrm{allKBlocks}\,n\,k$ there exists
$G \in \partial F(X)$ with $U_{\mathcal{B}}^\top (G X^\top - X G^\top) U_{\mathcal{B}} = 0$. -/
def IsBlockNecessaryPoint {n r : ℕ} (k : ℕ) (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
    ∀ B ∈ allKBlocks n k,
      ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X,
        (blockIndMat B.toEmbedding)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding = 0

/-- Definitional expansion of `IsBlockNecessaryPoint`. -/
theorem isBlockNecessaryPoint_def {n r : ℕ} (k : ℕ) (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) :
    IsBlockNecessaryPoint k f hRow X =
      (X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        ∀ B ∈ allKBlocks n k,
          ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X,
            (blockIndMat B.toEmbedding)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding = 0) := by
  unfold IsBlockNecessaryPoint; rfl

@[simp]
theorem isBlockNecessaryPoint_iff {n r : ℕ} {k : ℕ} {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {hRow : (Fin r → ℝ) → EReal} {X : Matrix (Fin n) (Fin r) ℝ} :
    IsBlockNecessaryPoint k f hRow X ↔
      X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        ∀ B ∈ allKBlocks n k,
          ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X,
            (blockIndMat B.toEmbedding)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding = 0 := by
  unfold IsBlockNecessaryPoint; rfl

/-- Coupled-subgradient block-$k$ stationarity: $X \in \mathrm{St}(n, r)$ and there exists a
single $G \in \partial F(X)$ simultaneously satisfying
$U_{\mathcal{B}}^\top (G X^\top - X G^\top) U_{\mathcal{B}} = 0$ across all
$\mathcal{B} \in \mathrm{allKBlocks}\,n\,k$. -/
def IsCoupledABSkPoint {n r : ℕ} (k : ℕ) (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
    ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X,
      ∀ B ∈ allKBlocks n k,
        (blockIndMat B.toEmbedding)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding = 0

/-- Definitional expansion of `IsCoupledABSkPoint`. -/
theorem isCoupledABSkPoint_def {n r : ℕ} (k : ℕ) (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) :
    IsCoupledABSkPoint k f hRow X =
      (X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X,
          ∀ B ∈ allKBlocks n k,
            (blockIndMat B.toEmbedding)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding = 0) := by
  unfold IsCoupledABSkPoint; rfl

@[simp]
theorem isCoupledABSkPoint_iff {n r : ℕ} {k : ℕ} {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {hRow : (Fin r → ℝ) → EReal} {X : Matrix (Fin n) (Fin r) ℝ} :
    IsCoupledABSkPoint k f hRow X ↔
      X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X,
          ∀ B ∈ allKBlocks n k,
            (blockIndMat B.toEmbedding)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding = 0 := by
  unfold IsCoupledABSkPoint; rfl

/-- Coupled-subgradient block-$k$ stationarity implies `IsBlockNecessaryPoint`. -/
theorem IsCoupledABSkPoint.isBlockNecessaryPoint {n r k : ℕ} {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {hRow : (Fin r → ℝ) → EReal} {X : Matrix (Fin n) (Fin r) ℝ}
    (h : IsCoupledABSkPoint k f hRow X) :
    IsBlockNecessaryPoint k f hRow X := by
  rcases isCoupledABSkPoint_iff.mp h with ⟨hX, G, hG, hall⟩
  exact isBlockNecessaryPoint_iff.mpr ⟨hX, fun B hB ↦ ⟨G, hG, hall B hB⟩⟩

end Definitions

/-! ### 2. Monotonicity of Exact Block Stationarity ($\mathrm{BS}_{k+1} \subseteq \mathrm{BS}_k$) -/

section MonotonicityBSk

private lemma exists_orderEmb_extend {k n : ℕ} (hkn : k + 1 ≤ n) (B : Fin k ↪o Fin n) :
    ∃ (B' : Fin (k + 1) ↪o Fin n) (ι : Fin k ↪o Fin (k + 1)),
      ι.toEmbedding.trans B'.toEmbedding = B.toEmbedding := by
  classical
  let S : Finset (Fin n) := Finset.univ.map B.toEmbedding
  have hS_card : S.card = k := by simp [S]
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [hS_card, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, _, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let S' : Finset (Fin n) := insert a S
  have hS'_card : S'.card = k + 1 := by
    rw [Finset.card_insert_of_notMem haS, hS_card]
  let B' : Fin (k + 1) ↪o Fin n := Finset.orderEmbOfFin S' hS'_card
  have hB'_range : Set.range B' = (S' : Set (Fin n)) := Finset.range_orderEmbOfFin S' hS'_card
  have hsub : ∀ i : Fin k, ∃ m : Fin (k + 1), B' m = B i := fun i ↦ by
    have hmem : B i ∈ Set.range B' := by
      rw [hB'_range]; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (by simp [S]))
    exact hmem
  choose ιf hιf using hsub
  let ι : Fin k ↪o Fin (k + 1) := OrderEmbedding.ofStrictMono ιf fun i j hij ↦ by
    rw [← B'.lt_iff_lt, hιf i, hιf j]
    exact B.strictMono hij
  refine ⟨B', ι, Function.Embedding.ext fun i ↦ ?_⟩
  exact hιf i

private lemma blockIndMat_mul_trans {n m k : ℕ} (B' : Fin m ↪ Fin n) (ι : Fin k ↪ Fin m) :
    blockIndMat B' * blockIndMat ι = blockIndMat (ι.trans B') := by
  ext j i
  rw [Matrix.mul_apply, blockIndMat_apply]
  simp only [blockIndMat_apply, Function.Embedding.trans_apply]
  rw [Finset.sum_eq_single (ι i)
    (fun l _ hl ↦ by simp [Ne.symm hl])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp

private lemma frobenius_norm_blockIndMat_conj {m k : ℕ} (ι : Fin k ↪ Fin m)
    (Δ : Matrix (Fin k) (Fin k) ℝ) :
    ‖blockIndMat ι * Δ * (blockIndMat ι)ᵀ‖ = ‖Δ‖ := by
  calc ‖blockIndMat ι * Δ * (blockIndMat ι)ᵀ‖
      = ‖(blockIndMat ι * Δ * (blockIndMat ι)ᵀ)ᵀ‖ := (Matrix.frobenius_norm_transpose _).symm
    _ = ‖blockIndMat ι * (blockIndMat ι * Δ)ᵀ‖ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = ‖(blockIndMat ι * Δ)ᵀ‖ :=
          (blockIndMat_isOrthonormalCols ι).frobenius_norm_mul_left_eq _
    _ = ‖blockIndMat ι * Δ‖ := Matrix.frobenius_norm_transpose _
    _ = ‖Δ‖ := (blockIndMat_isOrthonormalCols ι).frobenius_norm_mul_left_eq _

private lemma ereal_swap_compl {a c : EReal} (ha : a ≠ ⊥) (hc : c ≠ ⊥) (q : ℝ) :
    (a + (q : EReal)) + c = (a + c) + (q : EReal) := by
  cases a with
  | bot => exact (ha rfl).elim
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot hc,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe x =>
    cases c with
    | bot => exact (hc rfl).elim
    | top =>
      rw [← EReal.coe_add, EReal.coe_add_top, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe y =>
      simp only [← EReal.coe_add]
      congr 1; ring

/-- Compatibility of subproblem quadratic weight families across working-set inclusions
`ι.trans B' = B`: embedding a $k \times k$ increment $\Delta$ into $(k+1) \times (k+1)$ via
$U_\iota \Delta U_\iota^\top$ preserves `weightedNormSq`. -/
def IsBlockCompatibleWeight {n : ℕ} {k : ℕ}
    (Q_succ : Fin (k + 1) ↪o Fin n → Matrix (Fin (k + 1) × Fin (k + 1))
      (Fin (k + 1) × Fin (k + 1)) ℝ)
    (Q_k : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) : Prop :=
  ∀ (B' : Fin (k + 1) ↪o Fin n) (B : Fin k ↪o Fin n) (ι : Fin k ↪o Fin (k + 1)),
    ι.toEmbedding.trans B'.toEmbedding = B.toEmbedding →
    ∀ Δ : Matrix (Fin k) (Fin k) ℝ,
      weightedNormSq (Q_succ B') (blockIndMat ι.toEmbedding * Δ * (blockIndMat ι.toEmbedding)ᵀ) =
        weightedNormSq (Q_k B) Δ

/-- Definitional expansion of `IsBlockCompatibleWeight`. -/
theorem isBlockCompatibleWeight_def {n k : ℕ}
    (Q_succ : Fin (k + 1) ↪o Fin n → Matrix (Fin (k + 1) × Fin (k + 1))
      (Fin (k + 1) × Fin (k + 1)) ℝ)
    (Q_k : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) :
    IsBlockCompatibleWeight Q_succ Q_k =
      (∀ (B' : Fin (k + 1) ↪o Fin n) (B : Fin k ↪o Fin n) (ι : Fin k ↪o Fin (k + 1)),
        ι.toEmbedding.trans B'.toEmbedding = B.toEmbedding →
        ∀ Δ : Matrix (Fin k) (Fin k) ℝ,
          weightedNormSq (Q_succ B')
            (blockIndMat ι.toEmbedding * Δ * (blockIndMat ι.toEmbedding)ᵀ) =
            weightedNormSq (Q_k B) Δ) := by
  unfold IsBlockCompatibleWeight; rfl

/-- The exact reduced Hessian choice $Q(\mathcal{B}) = \underline{Q}(H, X, \mathcal{B})$
(`eq:Q:set:1`) satisfies `IsBlockCompatibleWeight`. -/
theorem isBlockCompatibleWeight_reducedHessian {n r k : ℕ}
    (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    IsBlockCompatibleWeight (fun B' : Fin (k + 1) ↪o Fin n ↦ reducedHessian H X B'.toEmbedding)
      (fun B : Fin k ↪o Fin n ↦ reducedHessian H X B.toEmbedding) := by
  rw [isBlockCompatibleWeight_def]
  intro B' B ι hcomp Δ
  let V : Matrix (Fin k) (Fin k) ℝ := 1 + Δ
  let V' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    1 + blockIndMat ι.toEmbedding * Δ * (blockIndMat ι.toEmbedding)ᵀ
  have hsub : V - 1 = Δ := add_sub_cancel_left 1 Δ
  have hsub' : V' - 1 = blockIndMat ι.toEmbedding * Δ * (blockIndMat ι.toEmbedding)ᵀ :=
    add_sub_cancel_left 1 _
  have hupd : blockUpdate X B'.toEmbedding V' = blockUpdate X B.toEmbedding V := by
    rw [blockUpdate_def, blockUpdate_def, hsub', hsub]
    have hmul : blockIndMat B'.toEmbedding *
        (blockIndMat ι.toEmbedding * Δ * (blockIndMat ι.toEmbedding)ᵀ) *
        (blockIndMat B'.toEmbedding)ᵀ =
        blockIndMat B.toEmbedding * Δ * (blockIndMat B.toEmbedding)ᵀ := by
      have htr : (blockIndMat ι.toEmbedding)ᵀ * (blockIndMat B'.toEmbedding)ᵀ =
          (blockIndMat B.toEmbedding)ᵀ := by
        rw [← hcomp, ← Matrix.transpose_mul, blockIndMat_mul_trans]
      calc blockIndMat B'.toEmbedding *
              (blockIndMat ι.toEmbedding * Δ * (blockIndMat ι.toEmbedding)ᵀ) *
              (blockIndMat B'.toEmbedding)ᵀ
          = (blockIndMat B'.toEmbedding * blockIndMat ι.toEmbedding) * Δ *
              ((blockIndMat ι.toEmbedding)ᵀ * (blockIndMat B'.toEmbedding)ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = blockIndMat B.toEmbedding * Δ * (blockIndMat B.toEmbedding)ᵀ := by
              rw [blockIndMat_mul_trans, hcomp, htr]
    rw [hmul]
  have h1 := half_weightedNormSq_blockUpdate_sub_eq H X B'.toEmbedding V'
  have h2 := half_weightedNormSq_blockUpdate_sub_eq H X B.toEmbedding V
  rw [hupd, hsub'] at h1
  rw [hsub] at h2
  linarith

/-- Any constant scalar weight $Q(\mathcal{B}) = c \cdot I$ (`eq:Q:set:2`) satisfies
`IsBlockCompatibleWeight`. -/
theorem isBlockCompatibleWeight_smul_one {n k : ℕ} (c : ℝ) :
    IsBlockCompatibleWeight
      (fun _ : Fin (k + 1) ↪o Fin n ↦
        c • (1 : Matrix (Fin (k + 1) × Fin (k + 1)) (Fin (k + 1) × Fin (k + 1)) ℝ))
      (fun _ : Fin k ↪o Fin n ↦ c • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)) := by
  rw [isBlockCompatibleWeight_def]
  intro _ _ ι _ Δ
  rw [weightedNormSq_smul, weightedNormSq_one, weightedNormSq_smul, weightedNormSq_one,
    frobenius_norm_blockIndMat_conj]

/-- Monotonicity of exact block stationarity (Theorem 3.8(c), `\label{theorem:relation}`,
`iclr2026_conference.tex:737, 2828`, `arXiv:2304.03641v4`):
when $k + 1 \le n$, $h'$ avoids $\perp$, $h(X) \ne \top$, and the quadratic weights satisfy
`IsBlockCompatibleWeight`, every $\mathrm{BS}_{k+1}$-point is a $\mathrm{BS}_k$-point. -/
theorem isBSkPoint_of_succ {n r k : ℕ} (hkn : k + 1 ≤ n)
    (gradfX : Matrix (Fin n) (Fin r) ℝ) {hRow : (Fin r → ℝ) → EReal}
    (hbot : ∀ v, hRow v ≠ ⊥)
    {Q_succ : Fin (k + 1) ↪o Fin n → Matrix (Fin (k + 1) × Fin (k + 1))
      (Fin (k + 1) × Fin (k + 1)) ℝ}
    {Q_k : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : IsBlockCompatibleWeight Q_succ Q_k) (θ : ℝ)
    {X : Matrix (Fin n) (Fin r) ℝ} (hdom : rowSepPenalty hRow X ≠ ⊤)
    (hBS : IsBSkPoint (k + 1) gradfX hRow Q_succ θ X) :
    IsBSkPoint k gradfX hRow Q_k θ X := by
  rcases isBSkPoint_iff.mp hBS with ⟨hX, hmin_succ⟩
  refine isBSkPoint_iff.mpr ⟨hX, fun B _ ↦ isMinOn_iff.mpr fun V hV ↦ ?_⟩
  obtain ⟨B', ι, hcomp⟩ := exists_orderEmb_extend hkn B
  let V' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    blockUpdate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) ι.toEmbedding V
  have hV'_mem : V' ∈ Matrix.stiefelMatrixSet (Fin (k + 1)) (Fin (k + 1)) :=
    blockUpdate_mem_stiefelMatrixSet Matrix.isOrthonormalCols_one ι.toEmbedding hV
  have hV'_sub : V' - 1 =
      blockIndMat ι.toEmbedding * (V - 1) * (blockIndMat ι.toEmbedding)ᵀ := by
    rw [show V' = 1 + blockIndMat ι.toEmbedding * (V - 1) * (blockIndMat ι.toEmbedding)ᵀ * 1 from
      blockUpdate_def _ _ _, Matrix.mul_one, add_sub_cancel_left]
  have htr_comp : (blockIndMat ι.toEmbedding)ᵀ * (blockIndMat B'.toEmbedding)ᵀ =
      (blockIndMat B.toEmbedding)ᵀ := by
    rw [← hcomp, ← Matrix.transpose_mul, blockIndMat_mul_trans]
  have hupd_eq : blockUpdate X B'.toEmbedding V' = blockUpdate X B.toEmbedding V := by
    rw [blockUpdate_def, blockUpdate_def, hV'_sub]
    have hmul : blockIndMat B'.toEmbedding *
        (blockIndMat ι.toEmbedding * (V - 1) * (blockIndMat ι.toEmbedding)ᵀ) *
        (blockIndMat B'.toEmbedding)ᵀ =
        blockIndMat B.toEmbedding * (V - 1) * (blockIndMat B.toEmbedding)ᵀ := by
      calc blockIndMat B'.toEmbedding *
              (blockIndMat ι.toEmbedding * (V - 1) * (blockIndMat ι.toEmbedding)ᵀ) *
              (blockIndMat B'.toEmbedding)ᵀ
          = (blockIndMat B'.toEmbedding * blockIndMat ι.toEmbedding) * (V - 1) *
              ((blockIndMat ι.toEmbedding)ᵀ * (blockIndMat B'.toEmbedding)ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = blockIndMat B.toEmbedding * (V - 1) * (blockIndMat B.toEmbedding)ᵀ := by
              rw [blockIndMat_mul_trans, hcomp, htr_comp]
    rw [hmul]
  have hquad_eq : weightedNormSq (Q_succ B' + θ • 1) (V' - 1) =
      weightedNormSq (Q_k B + θ • 1) (V - 1) := by
    have hQc : weightedNormSq (Q_succ B')
        (blockIndMat ι.toEmbedding * (V - 1) * (blockIndMat ι.toEmbedding)ᵀ) =
        weightedNormSq (Q_k B) (V - 1) := by
      rw [isBlockCompatibleWeight_def] at hQ
      exact hQ B' B ι hcomp (V - 1)
    rw [weightedNormSq_add, weightedNormSq_add, hV'_sub, hQc,
      weightedNormSq_smul, weightedNormSq_one, weightedNormSq_smul, weightedNormSq_one,
      frobenius_norm_blockIndMat_conj]
  have hlin_eq : ⟪V' - 1,
        (blockIndMat B'.toEmbedding)ᵀ * (gradfX * Xᵀ) * blockIndMat B'.toEmbedding⟫_ℝ =
      ⟪V - 1, (blockIndMat B.toEmbedding)ᵀ * (gradfX * Xᵀ) * blockIndMat B.toEmbedding⟫_ℝ := by
    rw [hV'_sub, real_inner_eq_trace_transpose_mul, real_inner_eq_trace_transpose_mul]
    have h1 : (blockIndMat ι.toEmbedding * (V - 1) * (blockIndMat ι.toEmbedding)ᵀ)ᵀ *
        ((blockIndMat B'.toEmbedding)ᵀ * (gradfX * Xᵀ) * blockIndMat B'.toEmbedding) =
        blockIndMat ι.toEmbedding *
          ((V - 1)ᵀ * (blockIndMat B.toEmbedding)ᵀ * (gradfX * Xᵀ) *
            blockIndMat B'.toEmbedding) := by
      calc (blockIndMat ι.toEmbedding * (V - 1) * (blockIndMat ι.toEmbedding)ᵀ)ᵀ *
              ((blockIndMat B'.toEmbedding)ᵀ * (gradfX * Xᵀ) * blockIndMat B'.toEmbedding)
          = blockIndMat ι.toEmbedding * (V - 1)ᵀ *
              ((blockIndMat ι.toEmbedding)ᵀ * (blockIndMat B'.toEmbedding)ᵀ) *
              (gradfX * Xᵀ) * blockIndMat B'.toEmbedding := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = blockIndMat ι.toEmbedding *
              ((V - 1)ᵀ * (blockIndMat B.toEmbedding)ᵀ * (gradfX * Xᵀ) *
                blockIndMat B'.toEmbedding) := by
              rw [htr_comp]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (blockIndMat ι.toEmbedding)]
    have h2 : (V - 1)ᵀ * (blockIndMat B.toEmbedding)ᵀ * (gradfX * Xᵀ) *
        blockIndMat B'.toEmbedding * blockIndMat ι.toEmbedding =
        (V - 1)ᵀ * ((blockIndMat B.toEmbedding)ᵀ * (gradfX * Xᵀ) * blockIndMat B.toEmbedding) := by
      rw [Matrix.mul_assoc _ (blockIndMat B'.toEmbedding), blockIndMat_mul_trans, hcomp]
      simp only [Matrix.mul_assoc]
    rw [h2]
  have hcB_bot : complRowPenalty hRow X B.toEmbedding ≠ ⊥ := by
    rw [complRowPenalty_def]; exact finset_sum_ereal_ne_bot _ fun x _ ↦ hbot (X x)
  have hcB_top : complRowPenalty hRow X B.toEmbedding ≠ ⊤ := by
    intro htop; apply hdom
    rw [rowSepPenalty_eq_block_add_compl hRow X B.toEmbedding, htop,
      EReal.add_top_of_ne_bot (rowSepPenalty_ne_bot hbot _)]
  have hcB'_bot : complRowPenalty hRow X B'.toEmbedding ≠ ⊥ := by
    rw [complRowPenalty_def]; exact finset_sum_ereal_ne_bot _ fun x _ ↦ hbot (X x)
  have hcB'_top : complRowPenalty hRow X B'.toEmbedding ≠ ⊤ := by
    intro htop; apply hdom
    rw [rowSepPenalty_eq_block_add_compl hRow X B'.toEmbedding, htop,
      EReal.add_top_of_ne_bot (rowSepPenalty_ne_bot hbot _)]
  have hstep := isMinOn_iff.mp (hmin_succ B' (mem_allKBlocks n (k + 1) B')) V' hV'_mem
  set cB : ℝ := (complRowPenalty hRow X B.toEmbedding).toReal
  set cB' : ℝ := (complRowPenalty hRow X B'.toEmbedding).toReal
  have hcB_eq : complRowPenalty hRow X B.toEmbedding = (cB : EReal) :=
    (EReal.coe_toReal hcB_top hcB_bot).symm
  have hcB'_eq : complRowPenalty hRow X B'.toEmbedding = (cB' : EReal) :=
    (EReal.coe_toReal hcB'_top hcB'_bot).symm
  have hstep' : obcdExactERealObj gradfX hRow X B'.toEmbedding (Q_succ B') θ 1 + (cB' : EReal) ≤
      obcdExactERealObj gradfX hRow X B'.toEmbedding (Q_succ B') θ V' + (cB' : EReal) :=
    (ereal_add_coe_le_add_coe_iff cB').mpr hstep
  have hlhs : obcdExactERealObj gradfX hRow X B'.toEmbedding (Q_succ B') θ 1 + (cB' : EReal) =
      obcdExactERealObj gradfX hRow X B.toEmbedding (Q_k B) θ 1 + (cB : EReal) := by
    rw [obcdExactERealObj_one, obcdExactERealObj_one, ← hcB'_eq, ← hcB_eq,
      ← rowSepPenalty_eq_block_add_compl, ← rowSepPenalty_eq_block_add_compl]
  have hrhs : obcdExactERealObj gradfX hRow X B'.toEmbedding (Q_succ B') θ V' + (cB' : EReal) =
      obcdExactERealObj gradfX hRow X B.toEmbedding (Q_k B) θ V + (cB : EReal) := by
    rw [obcdExactERealObj_def, obcdExactERealObj_def, hquad_eq, hlin_eq, ← hcB'_eq, ← hcB_eq,
      ereal_swap_compl (rowSepPenalty_ne_bot hbot _) hcB'_bot,
      ereal_swap_compl (rowSepPenalty_ne_bot hbot _) hcB_bot,
      ← rowSepPenalty_blockUpdate, ← rowSepPenalty_blockUpdate, hupd_eq]
  rw [hlhs, hrhs] at hstep'
  exact (ereal_add_coe_le_add_coe_iff cB).mp hstep'

/-- Specialization of `isBSkPoint_of_succ` to the exact reduced Hessian
$Q(\mathcal{B}) = \underline{Q}(H, X, \mathcal{B})$ (`eq:Q:set:1`). -/
theorem isBSkPoint_reducedHessian_of_succ {n r k : ℕ} (hkn : k + 1 ≤ n)
    (gradfX : Matrix (Fin n) (Fin r) ℝ) (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥) (θ : ℝ)
    {X : Matrix (Fin n) (Fin r) ℝ} (hdom : rowSepPenalty hRow X ≠ ⊤)
    (hBS : IsBSkPoint (k + 1) gradfX hRow
      (fun B' ↦ reducedHessian H X B'.toEmbedding) θ X) :
    IsBSkPoint k gradfX hRow (fun B ↦ reducedHessian H X B.toEmbedding) θ X :=
  isBSkPoint_of_succ hkn gradfX hbot (isBlockCompatibleWeight_reducedHessian H X) θ hdom hBS

/-- Specialization of `isBSkPoint_of_succ` to a constant scalar quadratic weight
$Q(\mathcal{B}) = c \cdot I$ (`eq:Q:set:2`). -/
theorem isBSkPoint_smul_one_of_succ {n r k : ℕ} (hkn : k + 1 ≤ n)
    (gradfX : Matrix (Fin n) (Fin r) ℝ) {hRow : (Fin r → ℝ) → EReal}
    (hbot : ∀ v, hRow v ≠ ⊥) (c θ : ℝ)
    {X : Matrix (Fin n) (Fin r) ℝ} (hdom : rowSepPenalty hRow X ≠ ⊤)
    (hBS : IsBSkPoint (k + 1) gradfX hRow (fun _ ↦ c • 1) θ X) :
    IsBSkPoint k gradfX hRow (fun _ ↦ c • 1) θ X :=
  isBSkPoint_of_succ hkn gradfX hbot (isBlockCompatibleWeight_smul_one c) θ hdom hBS

end MonotonicityBSk

/-! ### 3. Frobenius Matrix Isometry Transport and Subproblem Criticality at $V = I_k$ -/

section SubproblemCriticality

/-- Linear isometry equivalence identifying `EuclideanSpace ℝ (Fin m × Fin p)` with
`Matrix (Fin m) (Fin p) ℝ` equipped with the Frobenius inner product. -/
@[expose] noncomputable def euclMatLIE (m p : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin p) ≃ₗᵢ[ℝ] Matrix (Fin m) (Fin p) ℝ :=
  { toFun := fun u ↦ Matrix.of fun i j ↦ u.ofLp (i, j)
    invFun := fun A ↦ WithLp.toLp 2 fun q ↦ A q.1 q.2
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun u ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.real_norm_sq_eq,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change u.ofLp (i, j) * u.ofLp (i, j) = u.ofLp (i, j) ^ 2; rw [sq] }

/-- Definitional expansion of `euclMatLIE`. -/
theorem euclMatLIE_def (m p : ℕ) :
    euclMatLIE m p =
      { toFun := fun u ↦ Matrix.of fun i j ↦ u.ofLp (i, j)
        invFun := fun A ↦ WithLp.toLp 2 fun q ↦ A q.1 q.2
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := (euclMatLIE m p).norm_map' } := rfl

/-- Entrywise evaluation of `euclMatLIE`. -/
@[simp]
theorem euclMatLIE_apply {m p : ℕ} (u : EuclideanSpace ℝ (Fin m × Fin p)) (i : Fin m)
    (j : Fin p) : euclMatLIE m p u i j = u.ofLp (i, j) := rfl

/-- Coordinatewise evaluation of `(euclMatLIE m p).symm`. -/
@[simp]
theorem euclMatLIE_symm_apply {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (q : Fin m × Fin p) :
    ((euclMatLIE m p).symm A).ofLp q = A q.1 q.2 := rfl

/-- `euclMatLIE` preserves real inner products. -/
theorem euclMatLIE_inner_eq {m p : ℕ} (u v : EuclideanSpace ℝ (Fin m × Fin p)) :
    ⟪euclMatLIE m p u, euclMatLIE m p v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change u.ofLp (i, j) * v.ofLp (i, j) = v.ofLp (i, j) * u.ofLp (i, j); ring

/-- `(euclMatLIE m p).symm` preserves real inner products. -/
theorem euclMatLIE_symm_inner_eq {m p : ℕ} (A B : Matrix (Fin m) (Fin p) ℝ) :
    ⟪(euclMatLIE m p).symm A, (euclMatLIE m p).symm B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [← euclMatLIE_inner_eq, (euclMatLIE m p).apply_symm_apply, (euclMatLIE m p).apply_symm_apply]

/-- Transport of `VariationalAnalysis.innerFrechetSubdiff` across `euclMatLIE`. -/
theorem innerFrechetSubdiff_comp_euclMatLIE_iff {m p : ℕ}
    (φ : Matrix (Fin m) (Fin p) ℝ → EReal) (X G : Matrix (Fin m) (Fin p) ℝ) :
    G ∈ VariationalAnalysis.innerFrechetSubdiff φ X ↔
      (euclMatLIE m p).symm G ∈
        VariationalAnalysis.innerFrechetSubdiff (φ ∘ euclMatLIE m p)
          ((euclMatLIE m p).symm X) := by
  let e := euclMatLIE m p
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [Function.comp_apply]
  rw [e.apply_symm_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h y hy
    have he : e y - X = e (y - e.symm X) := by rw [map_sub, e.apply_symm_apply]
    have hnorm : ‖e y - X‖ = ‖y - e.symm X‖ := by rw [he, e.norm_map]
    have hin : ⟪G, e y - X⟫_ℝ = ⟪e.symm G, y - e.symm X⟫_ℝ := by
      rw [he, ← e.apply_symm_apply G, euclMatLIE_inner_eq, e.symm_apply_apply]
    have hstep := h (e y) (hnorm.symm ▸ hy)
    rwa [hnorm, hin] at hstep
  · intro h Y hY
    have he : e.symm Y - e.symm X = e.symm (Y - X) := (map_sub e.symm Y X).symm
    have hnorm : ‖e.symm Y - e.symm X‖ = ‖Y - X‖ := by rw [he, e.symm.norm_map]
    have hin : ⟪e.symm G, e.symm Y - e.symm X⟫_ℝ = ⟪G, Y - X⟫_ℝ := by
      rw [he, ← euclMatLIE_symm_inner_eq]
    have hstep := h (e.symm Y) (hnorm.symm ▸ hY)
    rwa [e.apply_symm_apply, hnorm, hin] at hstep

/-- Transport of `VariationalAnalysis.innerLimitingSubdiff` across `euclMatLIE`. -/
theorem innerLimitingSubdiff_comp_euclMatLIE_iff {m p : ℕ}
    (φ : Matrix (Fin m) (Fin p) ℝ → EReal) (X G : Matrix (Fin m) (Fin p) ℝ) :
    G ∈ VariationalAnalysis.innerLimitingSubdiff φ X ↔
      (euclMatLIE m p).symm G ∈
        VariationalAnalysis.innerLimitingSubdiff (φ ∘ euclMatLIE m p)
          ((euclMatLIE m p).symm X) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  simp only [Function.comp_apply]
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, D, hD, hU, hval, hDt⟩
    refine ⟨fun k ↦ (euclMatLIE m p).symm (U k), fun k ↦ (euclMatLIE m p).symm (D k),
      fun k ↦ (innerFrechetSubdiff_comp_euclMatLIE_iff φ (U k) (D k)).mp (hD k),
      ((euclMatLIE m p).symm.continuous.tendsto X).comp hU, ?_,
      ((euclMatLIE m p).symm.continuous.tendsto G).comp hDt⟩
    simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hval
  · rintro ⟨u, d, hd, hu, hval, hdt⟩
    refine ⟨fun k ↦ euclMatLIE m p (u k), fun k ↦ euclMatLIE m p (d k), fun k ↦ ?_, ?_, hval, ?_⟩
    · exact (innerFrechetSubdiff_comp_euclMatLIE_iff φ (euclMatLIE m p (u k))
        (euclMatLIE m p (d k))).mpr
        (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hd k)
    · simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((euclMatLIE m p).continuous.tendsto ((euclMatLIE m p).symm X)).comp hu
    · simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((euclMatLIE m p).continuous.tendsto ((euclMatLIE m p).symm G)).comp hdt

/-- Transport of `VariationalAnalysis.innerFrechetNormalCone` across `euclMatLIE`. -/
theorem innerFrechetNormalCone_comp_euclMatLIE_iff {m p : ℕ}
    (S : Set (Matrix (Fin m) (Fin p) ℝ)) (X V : Matrix (Fin m) (Fin p) ℝ) :
    V ∈ VariationalAnalysis.innerFrechetNormalCone S X ↔
      (euclMatLIE m p).symm V ∈ VariationalAnalysis.innerFrechetNormalCone
        (euclMatLIE m p ⁻¹' S) ((euclMatLIE m p).symm X) := by
  let e := euclMatLIE m p
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  constructor
  · rintro ⟨hX, h⟩
    refine ⟨by simpa [e.apply_symm_apply] using hX, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy hyn ↦ ?_⟩
    have he : e y - X = e (y - e.symm X) := by rw [map_sub, e.apply_symm_apply]
    have hnorm : ‖e y - X‖ = ‖y - e.symm X‖ := by rw [he, e.norm_map]
    have hin : ⟪V, e y - X⟫_ℝ = ⟪e.symm V, y - e.symm X⟫_ℝ := by
      rw [he, ← e.apply_symm_apply V, euclMatLIE_inner_eq, e.symm_apply_apply]
    have hstep := hball (e y) hy (hnorm.symm ▸ hyn)
    rwa [hnorm, hin] at hstep
  · rintro ⟨hX, h⟩
    refine ⟨by simpa [e.apply_symm_apply] using hX, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun Y hY hYn ↦ ?_⟩
    have he : e.symm Y - e.symm X = e.symm (Y - X) := (map_sub e.symm Y X).symm
    have hnorm : ‖e.symm Y - e.symm X‖ = ‖Y - X‖ := by rw [he, e.symm.norm_map]
    have hin : ⟪e.symm V, e.symm Y - e.symm X⟫_ℝ = ⟪V, Y - X⟫_ℝ := by
      rw [he, ← euclMatLIE_symm_inner_eq]
    have hY' : e.symm Y ∈ e ⁻¹' S := by simpa [e.apply_symm_apply] using hY
    have hstep := hball (e.symm Y) hY' (hnorm.symm ▸ hYn)
    rwa [hnorm, hin] at hstep

/-- Transport of `VariationalAnalysis.innerLimitingNormalCone` across `euclMatLIE`. -/
theorem innerLimitingNormalCone_comp_euclMatLIE_iff {m p : ℕ}
    (S : Set (Matrix (Fin m) (Fin p) ℝ)) (X V : Matrix (Fin m) (Fin p) ℝ) :
    V ∈ VariationalAnalysis.innerLimitingNormalCone S X ↔
      (euclMatLIE m p).symm V ∈ VariationalAnalysis.innerLimitingNormalCone
        (euclMatLIE m p ⁻¹' S) ((euclMatLIE m p).symm X) := by
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
  constructor
  · rintro ⟨U, W, hU, hUt, hWt, hWmem⟩
    refine ⟨fun k ↦ (euclMatLIE m p).symm (U k), fun k ↦ (euclMatLIE m p).symm (W k),
      fun k ↦ by simpa [LinearIsometryEquiv.apply_symm_apply] using hU k,
      ((euclMatLIE m p).symm.continuous.tendsto X).comp hUt,
      ((euclMatLIE m p).symm.continuous.tendsto V).comp hWt,
      fun k ↦ (innerFrechetNormalCone_comp_euclMatLIE_iff S (U k) (W k)).mp (hWmem k)⟩
  · rintro ⟨u, w, hu, hut, hwt, hwmem⟩
    refine ⟨fun k ↦ euclMatLIE m p (u k), fun k ↦ euclMatLIE m p (w k), fun k ↦ hu k, ?_, ?_,
      fun k ↦ (innerFrechetNormalCone_comp_euclMatLIE_iff S (euclMatLIE m p (u k))
        (euclMatLIE m p (w k))).mpr
        (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hwmem k)⟩
    · simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((euclMatLIE m p).continuous.tendsto ((euclMatLIE m p).symm X)).comp hut
    · simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((euclMatLIE m p).continuous.tendsto ((euclMatLIE m p).symm V)).comp hwt

/-- Linearization `Δ ↦ U_B Δ (U_Bᵀ X)` of the block update map in Euclidean coordinates. -/
@[expose] noncomputable def blockUpdateLin {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) :
    EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (euclMatLIE n r).symm
        (blockIndMat B * euclMatLIE k k u * ((blockIndMat B)ᵀ * X))
      map_add' := fun A C ↦ by
        ext ⟨i, j⟩
        simp only [PiLp.add_apply, map_add, euclMatLIE_symm_apply, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by
        ext ⟨i, j⟩
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, euclMatLIE_symm_apply]
        have hsm : euclMatLIE k k (c • A) = c • euclMatLIE k k A := by
          ext a b; rfl
        rw [hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }

/-- Definitional expansion of `blockUpdateLin`. -/
theorem blockUpdateLin_def {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    blockUpdateLin X B =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ (euclMatLIE n r).symm
            (blockIndMat B * euclMatLIE k k u * ((blockIndMat B)ᵀ * X))
          map_add' := (blockUpdateLin X B).map_add'
          map_smul' := (blockUpdateLin X B).map_smul' } := rfl

/-- Evaluation of `blockUpdateLin`. -/
@[simp]
theorem blockUpdateLin_apply {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) (u : EuclideanSpace ℝ (Fin k × Fin k)) :
    blockUpdateLin X B u =
      (euclMatLIE n r).symm (blockIndMat B * euclMatLIE k k u * ((blockIndMat B)ᵀ * X)) := rfl

/-- Strict Fréchet differentiability of the Euclidean-coordinate block update map at $I_k$. -/
theorem hasStrictFDerivAt_blockUpdate_eucl {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) :
    HasStrictFDerivAt
      (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        (euclMatLIE n r).symm (blockUpdate X B (euclMatLIE k k u)))
      (blockUpdateLin X B) ((euclMatLIE k k).symm 1) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
      (euclMatLIE n r).symm (blockUpdate X B (euclMatLIE k k u))) =
      fun u ↦ (euclMatLIE n r).symm X + blockUpdateLin X B (u - (euclMatLIE k k).symm 1) := by
    have hsub : ∀ u : EuclideanSpace ℝ (Fin k × Fin k),
        euclMatLIE k k (u - (euclMatLIE k k).symm 1) = euclMatLIE k k u - 1 := fun u ↦ by
      ext a b; rfl
    ext u ⟨i, j⟩
    simp only [blockUpdate_def, blockUpdateLin_apply, PiLp.add_apply, euclMatLIE_symm_apply,
      Matrix.add_apply, Matrix.mul_assoc, hsub u]
  rw [heq]
  have hid := (blockUpdateLin X B).hasStrictFDerivAt.comp ((euclMatLIE k k).symm 1)
    ((hasStrictFDerivAt_id ((euclMatLIE k k).symm 1)).sub
      (hasStrictFDerivAt_const ((euclMatLIE k k).symm 1) ((euclMatLIE k k).symm 1)))
  have hzero :
      HasStrictFDerivAt (fun _ : EuclideanSpace ℝ (Fin k × Fin k) ↦ (euclMatLIE n r).symm X)
        (0 : EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r))
        ((euclMatLIE k k).symm 1) :=
    hasStrictFDerivAt_const _ _
  refine (hzero.add hid).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp

/-- Adjoint of `blockUpdateLin` in Frobenius matrix coordinates. -/
theorem adjoint_blockUpdateLin {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) (Hmat : Matrix (Fin n) (Fin r) ℝ) :
    euclMatLIE k k (ContinuousLinearMap.adjoint (blockUpdateLin X B)
        ((euclMatLIE n r).symm Hmat)) =
      (blockIndMat B)ᵀ * (Hmat * Xᵀ) * blockIndMat B := by
  apply (euclMatLIE k k).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine ext_inner_left ℝ fun δ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, blockUpdateLin_apply,
    euclMatLIE_symm_inner_eq, ← euclMatLIE_inner_eq δ, (euclMatLIE k k).apply_symm_apply,
    real_inner_eq_trace_transpose_mul, real_inner_eq_trace_transpose_mul]
  calc ((blockIndMat B * euclMatLIE k k δ * ((blockIndMat B)ᵀ * X))ᵀ * Hmat).trace
      = ((Xᵀ * blockIndMat B) * ((euclMatLIE k k δ)ᵀ * (blockIndMat B)ᵀ * Hmat)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (((euclMatLIE k k δ)ᵀ * (blockIndMat B)ᵀ * Hmat) * (Xᵀ * blockIndMat B)).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((euclMatLIE k k δ)ᵀ * ((blockIndMat B)ᵀ * (Hmat * Xᵀ) * blockIndMat B)).trace := by
          simp only [Matrix.mul_assoc]

/-- `C^1` regularity and zero Fréchet derivative at $I_k$ of the centered weighted quadratic
form `u ↦ weightedNormSq A (euclMatLIE k k u - 1)`. -/
theorem contDiff_and_hasFDerivAt_weightedNormSq_sub_one {k : ℕ}
    (A : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        weightedNormSq A (euclMatLIE k k u - 1)) ∧
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        weightedNormSq A (euclMatLIE k k u - 1))
        (0 : EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] ℝ) ((euclMatLIE k k).symm 1) := by
  let L₁ : EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] (Fin k × Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (euclMatLIE k k u).vec
        map_add' := fun a b ↦ funext fun ⟨j, i⟩ ↦ rfl
        map_smul' := fun c a ↦ funext fun ⟨j, i⟩ ↦ rfl }
  let L₂ : EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] (Fin k × Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ A *ᵥ (euclMatLIE k k u).vec
        map_add' := fun a b ↦ by
          have ha : (euclMatLIE k k (a + b)).vec =
              (euclMatLIE k k a).vec + (euclMatLIE k k b).vec :=
            funext fun ⟨j, i⟩ ↦ rfl
          rw [ha, Matrix.mulVec_add]
        map_smul' := fun c a ↦ by
          have hs : (euclMatLIE k k (c • a)).vec = c • (euclMatLIE k k a).vec :=
            funext fun ⟨j, i⟩ ↦ rfl
          rw [hs, Matrix.mulVec_smul]; rfl }
  have hfn : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
      weightedNormSq A (euclMatLIE k k u - 1)) =
      fun u ↦ ∑ p : Fin k × Fin k,
        L₁ (u - (euclMatLIE k k).symm 1) p * L₂ (u - (euclMatLIE k k).symm 1) p := by
    ext u
    have hsub : euclMatLIE k k u - 1 = euclMatLIE k k (u - (euclMatLIE k k).symm 1) := by
      ext a b; rfl
    rw [weightedNormSq_def, dotProduct, hsub]
    rfl
  rw [hfn]
  have hu : ∀ p : Fin k × Fin k,
      ContDiff ℝ 1 (fun u ↦ L₁ (u - (euclMatLIE k k).symm 1) p) ∧
        HasFDerivAt (fun u ↦ L₁ (u - (euclMatLIE k k).symm 1) p)
          ((ContinuousLinearMap.proj p).comp L₁) ((euclMatLIE k k).symm 1) := fun p ↦ by
    let clm := (ContinuousLinearMap.proj (R := ℝ) p).comp L₁
    exact ⟨clm.contDiff.comp (contDiff_id.sub contDiff_const),
      (clm.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)⟩
  have hv : ∀ p : Fin k × Fin k,
      ContDiff ℝ 1 (fun u ↦ L₂ (u - (euclMatLIE k k).symm 1) p) ∧
        HasFDerivAt (fun u ↦ L₂ (u - (euclMatLIE k k).symm 1) p)
          ((ContinuousLinearMap.proj p).comp L₂) ((euclMatLIE k k).symm 1) := fun p ↦ by
    let clm := (ContinuousLinearMap.proj (R := ℝ) p).comp L₂
    exact ⟨clm.contDiff.comp (contDiff_id.sub contDiff_const),
      (clm.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)⟩
  refine ⟨ContDiff.sum fun p _ ↦ (hu p).1.mul (hv p).1, ?_⟩
  have hsum := HasFDerivAt.sum fun p (_ : p ∈ (Finset.univ : Finset (Fin k × Fin k))) ↦
    (hu p).2.mul (hv p).2
  refine (hsum.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp)
  simp

/-- `C^1` regularity and Fréchet derivative at $I_k$ of `u ↦ ⟪euclMatLIE k k u - 1, M⟫_ℝ`. -/
theorem contDiff_and_hasFDerivAt_inner_sub_one {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        ⟪euclMatLIE k k u - 1, M⟫_ℝ) ∧
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        ⟪euclMatLIE k k u - 1, M⟫_ℝ)
        (innerSL ℝ ((euclMatLIE k k).symm M)) ((euclMatLIE k k).symm 1) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦ ⟪euclMatLIE k k u - 1, M⟫_ℝ) =
      fun u ↦ innerSL ℝ ((euclMatLIE k k).symm M) (u - (euclMatLIE k k).symm 1) := by
    ext u
    have hsub : euclMatLIE k k u - 1 = euclMatLIE k k (u - (euclMatLIE k k).symm 1) := by
      ext a b; rfl
    rw [innerSL_apply_apply, real_inner_comm, hsub, ← (euclMatLIE k k).apply_symm_apply M,
      euclMatLIE_inner_eq, (euclMatLIE k k).symm_apply_apply]
  rw [heq]
  exact ⟨(innerSL ℝ ((euclMatLIE k k).symm M)).contDiff.comp (contDiff_id.sub contDiff_const),
    ((innerSL ℝ ((euclMatLIE k k).symm M)).hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub_const _)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)⟩

end SubproblemCriticality

/-! ### 4. Global Optimality Implies $\mathrm{BS}_k$ and Reverse Inclusion Counterexamples -/

section TheoremRelationBD

/-- Theorem 3.8(b) (`\label{theorem:relation}`, `iclr2026_conference.tex:735, 2810–2824`):
every global minimizer $\bar{X} \in \mathrm{St}(n, r)$ of `compositeObj f hRow` with
$h(\bar{X}) \neq \top$ is an exact $\mathrm{BS}_k$-point for any `Q` majorizing `reducedHessian`
and any `0 ≤ θ`. -/
theorem isBSkPoint_of_isMinOn_compositeObj {n r k : ℕ} {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf) {hRow : (Fin r → ℝ) → EReal}
    (hbot : ∀ v, hRow v ≠ ⊥) {Xbar : Matrix (Fin n) (Fin r) ℝ}
    (hXbar : Xbar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hdom : rowSepPenalty hRow Xbar ≠ ⊤)
    (hmin : IsMinOn (compositeObj f hRow) (Matrix.stiefelMatrixSet (Fin n) (Fin r)) Xbar)
    {Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : ∀ B ∈ allKBlocks n k, (Q B - reducedHessian H Xbar B.toEmbedding).PosSemidef)
    {θ : ℝ} (hθ : 0 ≤ θ) : IsBSkPoint k (gradf Xbar) hRow Q θ Xbar := by
  refine isBSkPoint_iff.mpr ⟨hXbar, fun B hB ↦ isMinOn_iff.mpr fun V hV ↦ ?_⟩
  have hle := (isMinOn_iff.mp hmin _ (blockUpdate_mem_stiefelMatrixSet hXbar
    B.toEmbedding hV)).trans (hf.compositeObj_blockUpdate_le hRow Xbar B.toEmbedding V (hQ B hB))
  set cB : ℝ := (complRowPenalty hRow Xbar B.toEmbedding).toReal
  have hcB : complRowPenalty hRow Xbar B.toEmbedding = (cB : EReal) := (EReal.coe_toReal
    (fun ht ↦ hdom <| by rw [rowSepPenalty_eq_block_add_compl hRow Xbar B.toEmbedding, ht,
      EReal.add_top_of_ne_bot (rowSepPenalty_ne_bot hbot _)])
    (by rw [complRowPenalty_def]; exact finset_sum_ereal_ne_bot _ fun x _ ↦ hbot (Xbar x))).symm
  refine (ereal_add_coe_le_add_coe_iff cB).mp <| (ereal_add_coe_le_add_coe_iff (f Xbar)).mp ?_
  rw [obcdExactERealObj_one, ← hcB, ← rowSepPenalty_eq_block_add_compl,
    add_comm _ (f Xbar : EReal), ← compositeObj_def]
  have hθ_le : weightedNormSq (Q B) (V - 1) ≤ weightedNormSq (Q B + θ • 1) (V - 1) := by
    rw [weightedNormSq_add, weightedNormSq_smul, weightedNormSq_one]
    linarith [mul_nonneg hθ (sq_nonneg ‖V - 1‖)]
  refine hle.trans (le_of_le_of_eq (add_le_add_left (EReal.coe_le_coe_iff.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_left hθ_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)) _)) _) ?_)
  rw [rowSepPenalty_blockUpdate, hcB, obcdExactERealObj_def]
  cases h : rowSepPenalty hRow (V * ((blockIndMat B.toEmbedding)ᵀ * Xbar)) with
  | bot => exact ((rowSepPenalty_ne_bot hbot _) h).elim
  | top => simp only [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
  | coe x => simp only [← EReal.coe_add]; congr 1; ring

private lemma smoothBlockMajorization_frobInner {n r : ℕ} (G : Matrix (Fin n) (Fin r) ℝ) :
    SmoothBlockMajorization (fun Y ↦ ⟪G, Y⟫_ℝ) (fun _ ↦ G) 0 1 := by
  have hlin : (fun Y ↦ ⟪G, Y⟫_ℝ) = (G.frobeniusInnerCLM : Matrix (Fin n) (Fin r) ℝ → ℝ) := by
    ext Y; simp [Matrix.frobeniusInnerCLM_apply]
  exact ⟨hlin ▸ ContinuousLinearMap.contDiff _, continuous_const, fun _ ↦
    hlin ▸ ContinuousLinearMap.hasFDerivAt _, Matrix.isSymm_zero, Matrix.PosSemidef.zero,
    zero_lt_one, by simp, fun _ X B V ↦ by
      dsimp only; rw [weightedNormSq_def, Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero,
        inner_sub_left, real_inner_comm G (blockUpdate X B V), real_inner_comm G X]; linarith⟩

/-- Unconditional non-degenerate (`n = 2`, `r = 1`, `k = 2`) joint-hypothesis witness
instantiating `isBSkPoint_of_isMinOn_compositeObj`. -/
theorem nonvacuity_isBSkPoint_of_isMinOn_compositeObj :
    let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun Y ↦ -Y 0 0
    let gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![-1; 0]
    let hRow : (Fin 1 → ℝ) → EReal := fun _ ↦ 0
    let Xbar : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Q : Fin 2 ↪o Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ ↦ 0
    let θ : ℝ := 1
    SmoothBlockMajorization f gradf 0 1 ∧
      (∀ v, hRow v ≠ ⊥) ∧
      Xbar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      rowSepPenalty hRow Xbar ≠ ⊤ ∧
      IsMinOn (compositeObj f hRow) (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) Xbar ∧
      (∀ B ∈ allKBlocks 2 2, (Q B - reducedHessian 0 Xbar B.toEmbedding).PosSemidef) ∧
      0 ≤ θ ∧
      IsBSkPoint 2 (gradf Xbar) hRow Q θ Xbar := by
  intro f gradf hRow Xbar Q θ
  have hf : SmoothBlockMajorization f gradf 0 1 := (funext fun Y ↦ by
    simp [f, Fin.sum_univ_two] : f = fun Y ↦ ⟪!![-1; 0], Y⟫_ℝ) ▸ smoothBlockMajorization_frobInner _
  have hbot : ∀ v, hRow v ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot 0
  have hXbar : Xbar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, Xbar]
  have hrow0 : rowSepPenalty hRow = fun _ : Matrix (Fin 2) (Fin 1) ℝ ↦ (0 : EReal) := by
    ext Y; simp [hRow, rowSepPenalty_def]
  have hdom : rowSepPenalty hRow Xbar ≠ ⊤ := by
    rw [hrow0]; exact EReal.coe_ne_top 0
  have hmin : IsMinOn (compositeObj f hRow) (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) Xbar := by
    refine isMinOn_iff.mpr fun Y hY ↦ ?_
    have hYtY := congr_fun (congr_fun
      (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hY)) 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      ← sq] at hYtY
    have hY0 : Y 0 0 ≤ 1 := by nlinarith [sq_nonneg (Y 1 0)]
    rw [compositeObj_def, compositeObj_def, hrow0, add_zero, add_zero, EReal.coe_le_coe_iff]
    change -Xbar 0 0 ≤ -Y 0 0
    simpa [Xbar] using neg_le_neg hY0
  have hQ : ∀ B ∈ allKBlocks 2 2, (Q B - reducedHessian 0 Xbar B.toEmbedding).PosSemidef := by
    intro B _
    rw [reducedHessian_def]
    simp only [Q, Matrix.mul_zero, Matrix.zero_mul, sub_self]
    exact Matrix.PosSemidef.zero
  have hθ : 0 ≤ θ := zero_le_one
  exact ⟨hf, hbot, hXbar, hdom, hmin, hQ, hθ,
    isBSkPoint_of_isMinOn_compositeObj hf hbot hXbar hdom hmin hQ hθ⟩

private lemma basisCol_mem_stiefel {n : ℕ} (i₀ : Fin n) {s : ℝ} (hs : s ^ 2 = 1) :
    (Matrix.of fun i (_ : Fin 1) ↦ if i = i₀ then s else 0) ∈
      Matrix.stiefelMatrixSet (Fin n) (Fin 1) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i
  fin_cases j; simp [Matrix.mul_apply, ← sq, hs]

private lemma blockIndMat_refl_one (k : ℕ) :
    blockIndMat (OrderIso.refl (Fin k)).toOrderEmbedding.toEmbedding = 1 := by
  ext i j; simp [blockIndMat_apply, Matrix.one_apply, eq_comm]

/-- Theorem 3.8(d), Part 1 (`iclr2026_conference.tex:739, 2830`): a critical point need not be a
$\mathrm{BS}_2$-point (`n = 2, r = 1, k = 2`, $f(Y) = -Y_{00}$, $X = [-1, 0]^\top$,
$\theta = 1/4$). -/
theorem counterexample_theorem_relation_d_crit_not_bs2 :
    let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun Y ↦ -Y 0 0
    let gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![-1; 0]
    let hRow : (Fin 1 → ℝ) → EReal := fun _ ↦ 0
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 0]
    let Q : Fin 2 ↪o Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ ↦ 0
    SmoothBlockMajorization f gradf 0 1 ∧ IsCriticalPoint (compositeObj f hRow) X ∧
      ¬ IsBSkPoint 2 (gradf X) hRow Q (1 / 4) X := by
  intro f gradf hRow X Q
  have hf : SmoothBlockMajorization f gradf 0 1 := (funext fun Y ↦ by
    simp [f, Fin.sum_univ_two] : f = fun Y ↦ ⟪!![-1; 0], Y⟫_ℝ) ▸ smoothBlockMajorization_frobInner _
  have hX : X ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i
    fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num [X]
  have hrow0 : rowSepPenalty hRow = fun _ : Matrix (Fin 2) (Fin 1) ℝ ↦ (0 : EReal) := by
    ext Y; simp [hRow, rowSepPenalty_def]
  refine ⟨hf, (isCriticalPoint_iff_exists_symm_mul _ hX).mpr ⟨gradf X, ?_, 1, Matrix.isSymm_one,
    (Matrix.mul_one _).symm⟩, fun hBS ↦ ?_⟩
  · rw [mem_innerLimitingSubdiff_compositeObj_iff hf, sub_self, hrow0]
    apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun _ _ ↦ ⟨1, zero_lt_one, fun Y _ ↦ by
      rw [EReal.toReal_zero, inner_zero_left, add_zero, zero_sub, EReal.coe_nonpos]
      nlinarith [norm_nonneg (Y - X)]⟩⟩
  · let B₀ := (OrderIso.refl (Fin 2)).toOrderEmbedding
    have hstep := isMinOn_iff.mp ((isBSkPoint_iff.mp hBS).2 B₀ (mem_allKBlocks 2 2 B₀)) (-1)
      (by rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; simp)
    rw [obcdExactERealObj_one, obcdExactERealObj_def, hrow0] at hstep; dsimp only at hstep
    rw [zero_add, blockIndMat_refl_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      zero_add, weightedNormSq_smul, weightedNormSq_one, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      EReal.coe_nonneg] at hstep
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, gradf, X, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hstep
    norm_num at hstep

/-- Theorem 3.8(d), Part 2 (`iclr2026_conference.tex:739, 2830`): for all `n ≥ 2` and `2 ≤ k ≤ n`,
a $\mathrm{BS}_k$-point need not be a global minimizer (`r = 1`, $f(Y) = -Y_{00}$, $X = -e_0$,
$\theta = 4$, $Y_0 = e_0$). -/
theorem counterexample_theorem_relation_d_bsk_not_globalMin {n k : ℕ} (hn : 2 ≤ n) (_hk : 2 ≤ k)
    (_hkn : k ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let f : Matrix (Fin n) (Fin 1) ℝ → ℝ := fun Y ↦ -Y i₀ 0
    let gradf : Matrix (Fin n) (Fin 1) ℝ → Matrix (Fin n) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = i₀ then -1 else 0
    let hRow : (Fin 1 → ℝ) → EReal := fun _ ↦ 0
    let X : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = i₀ then -1 else 0
    let Y₀ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = i₀ then 1 else 0
    let Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ := fun _ ↦ 0
    SmoothBlockMajorization f gradf 0 1 ∧ X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin 1) ∧
      Y₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin 1) ∧ IsBSkPoint k (gradf X) hRow Q 4 X ∧
      compositeObj f hRow Y₀ < compositeObj f hRow X ∧
      ¬ IsMinOn (compositeObj f hRow) (Matrix.stiefelMatrixSet (Fin n) (Fin 1)) X := by
  intro i₀ f gradf hRow X Y₀ Q
  have hf : SmoothBlockMajorization f gradf 0 1 := (funext fun Y ↦ by
    simp [f, gradf] : f = fun Y ↦ ⟪gradf 0, Y⟫_ℝ) ▸ smoothBlockMajorization_frobInner _
  have hX := basisCol_mem_stiefel i₀ (by norm_num : (-1 : ℝ) ^ 2 = 1)
  have hY₀ := basisCol_mem_stiefel i₀ (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hBS : IsBSkPoint k (gradf X) hRow Q 4 X := by
    refine isBSkPoint_iff.mpr ⟨hX, fun B _ ↦ isMinOn_iff.mpr fun V hV ↦ ?_⟩
    rw [obcdExactERealObj_one, obcdExactERealObj_def, rowSepPenalty_def, rowSepPenalty_def,
      Finset.sum_const_zero, zero_add, EReal.coe_nonneg, zero_add, weightedNormSq_smul,
      weightedNormSq_one]
    have hconj : ∀ a b : Fin k, ((blockIndMat B.toEmbedding)ᵀ * (gradf X * Xᵀ) *
        blockIndMat B.toEmbedding) a b = if B a = i₀ ∧ B b = i₀ then 1 else 0 := fun a b ↦ by
      by_cases ha : B a = i₀ <;> by_cases hb : B b = i₀ <;>
        simp [Matrix.mul_apply, blockIndMat_apply, gradf, X, ha, hb]
    by_cases hmem : i₀ ∈ Set.range B.toEmbedding
    · obtain ⟨j₀, hj₀⟩ := hmem
      have hcol : ∑ a : Fin k, V a j₀ ^ 2 = 1 := by
        simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp
          (Matrix.mem_stiefelMatrixSet_iff.mp hV)) j₀) j₀
      have hVj_le : V j₀ j₀ ≤ 1 := by
        nlinarith [hcol ▸ Finset.single_le_sum (fun a _ ↦ sq_nonneg (V a j₀)) (Finset.mem_univ j₀)]
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      have hge := Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg (s := Finset.univ) fun a _ ↦
        mul_self_nonneg (V a b - (1 : Matrix (Fin k) (Fin k) ℝ) a b)) (Finset.mem_univ j₀)
      simp only [← sq, sub_sq, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_pow, one_pow,
        zero_pow two_ne_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcol,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sub_apply] at hge ⊢
      have hin : ⟪V - 1, (blockIndMat B.toEmbedding)ᵀ * (gradf X * Xᵀ) *
          blockIndMat B.toEmbedding⟫_ℝ = V j₀ j₀ - 1 := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [hconj, show ∀ a, B a = i₀ ↔ a = j₀
          from fun a ↦ ⟨fun h ↦ B.injective (h.trans hj₀.symm), fun h ↦ h ▸ hj₀⟩]
        rw [Finset.sum_eq_single j₀ (fun a _ ha ↦ by simp [ha]) (by simp),
          Finset.sum_eq_single j₀ (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
      linarith
    · have hne : ∀ a : Fin k, B a ≠ i₀ := fun a h ↦ hmem ⟨a, h⟩
      rw [show (blockIndMat B.toEmbedding)ᵀ * (gradf X * Xᵀ) * blockIndMat B.toEmbedding = 0 from
        by ext a b; rw [hconj]; simp [hne a], inner_zero_right, add_zero]; positivity
  have hlt : compositeObj f hRow Y₀ < compositeObj f hRow X := by
    simpa [compositeObj_def, rowSepPenalty_def, f, hRow, Y₀, X] using
      EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 : ℝ) < 1)
  exact ⟨hf, hX, hY₀, hBS, hlt, fun hm ↦ not_le_of_gt hlt (isMinOn_iff.mp hm Y₀ hY₀)⟩

private lemma stiefel2_l0_bound {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) {c : ℝ} (hc : 0 < c) :
    2 ≤ (if (V 0 0 + V 0 1) * c = 0 then (0 : ℝ) else 1) +
      (if (V 1 0 + V 1 1) * c = 0 then 0 else 1) + ‖V - 1‖ ^ 2 := by
  have hVVt := mul_eq_one_comm.mp
    (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hV))
  have h00 := congr_fun (congr_fun hVVt 0) 0; have h11 := congr_fun (congr_fun hVVt 1) 1
  have h01 := congr_fun (congr_fun hVVt 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, zero_ne_one, ↓reduceIte, ← sq] at h00 h11 h01
  have hnorm : ‖V - 1‖ ^ 2 = 4 - 2 * (V 0 0 + V 1 1) := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two, Matrix.one_apply]; linarith
  have hstep : ∀ {a b p q : ℝ}, a ^ 2 + b ^ 2 = 1 → p ^ 2 + q ^ 2 = 1 → a * p + b * q = 0 →
      (a + b) * c = 0 → (p + q) * c ≠ 0 ∧ 1 < 4 - 2 * (a + q) ∧ 1 < 4 - 2 * (b + p) :=
    fun {a b p q} ha hp hap hab ↦ by
      have hab0 : a + b = 0 := (mul_eq_zero.mp hab).resolve_right hc.ne'
      have ha2 : a ^ 2 = 1 / 2 := by rw [show b = -a by linarith] at ha; linarith
      have hpq : p = q := mul_left_cancel₀ (fun h : a = 0 ↦ by rw [h] at ha2; norm_num at ha2)
        (by rw [show b = -a by linarith] at hap; linarith)
      refine ⟨mul_ne_zero (fun h ↦ by rw [← hpq] at hp h; nlinarith) hc.ne', ?_, ?_⟩ <;>
        (by_contra hle; push Not at hle; nlinarith [sq_nonneg (a - q), sq_nonneg (b - p), hpq ▸ hp])
  by_cases hz0 : (V 0 0 + V 0 1) * c = 0
  · obtain ⟨hz1, h1, _⟩ := hstep h00 h11 h01 hz0; simp only [hz0, hz1, ↓reduceIte]; linarith
  · by_cases hz1 : (V 1 0 + V 1 1) * c = 0
    · obtain ⟨_, _, h2⟩ := hstep h11 h00 (by linarith) hz1; simp only [hz0, hz1, ↓reduceIte]
      linarith
    · simp only [hz0, hz1, ↓reduceIte]; linarith [sq_nonneg ‖V - 1‖]

/-- Theorem 3.8(d), Part 3 (`iclr2026_conference.tex:739, 2830`): a $\mathrm{BS}_2$-point need not
be a $\mathrm{BS}_3$-point (`n = 3, r = 1`, $f = 0$, $h = \|\cdot\|_0$,
$X = \frac{1}{\sqrt{3}}[1, 1, 1]^\top$, $\theta = 2$). -/
theorem counterexample_theorem_relation_d_bs2_not_bs3 :
    let c : ℝ := 1 / Real.sqrt 3
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
    let Q₂ : Fin 2 ↪o Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ ↦ 0
    let Q₃ : Fin 3 ↪o Fin 3 → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := fun _ ↦ 0
    X ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∧ IsBSkPoint 2 0 (l0RowPenalty 1) Q₂ 2 X ∧
      ¬ IsBSkPoint 3 0 (l0RowPenalty 1) Q₃ 2 X := by
  intro c X Q₂ Q₃
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 1 / 3 := by dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hX : X ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i
    fin_cases j; simp [X, Matrix.mul_apply, Fin.sum_univ_three]; nlinarith [hc_sq]
  have hBS2 : IsBSkPoint 2 0 (l0RowPenalty 1) Q₂ 2 X := by
    refine isBSkPoint_iff.mpr ⟨hX, fun B _ ↦ isMinOn_iff.mpr fun V hV ↦ ?_⟩
    rw [obcdExactERealObj_one, obcdExactERealObj_def, rowSepPenalty_l0RowPenalty_eq,
      rowSepPenalty_l0RowPenalty_eq, zero_add, weightedNormSq_smul, weightedNormSq_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, inner_zero_right, add_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff, one_mul, one_mul, show ((blockIndMat B.toEmbedding)ᵀ *
        X) = Matrix.of fun _ _ ↦ c from by ext i j; rw [blockIndMat_transpose_mul_apply]; rfl]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.mul_apply, hc_pos.ne',
      ↓reduceIte, show (1 / 2 : ℝ) * (2 * ‖V - 1‖ ^ 2) = ‖V - 1‖ ^ 2 by ring]
    simpa only [← add_mul, one_add_one_eq_two] using stiefel2_l0_bound hV hc_pos
  refine ⟨hX, hBS2, fun hBS3 ↦ ?_⟩
  let B₀ := (OrderIso.refl (Fin 3)).toOrderEmbedding
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    !![c, c, c; -c, (c + 1) / 2, (c - 1) / 2; -c, (c - 1) / 2, (c + 1) / 2]
  have hV : V ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 3) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [V, Matrix.mul_apply, Fin.sum_univ_three]; nlinarith [hc_sq])
  have hstep := isMinOn_iff.mp ((isBSkPoint_iff.mp hBS3).2 B₀ (mem_allKBlocks 3 3 B₀)) V hV
  rw [obcdExactERealObj_one, obcdExactERealObj_def, blockIndMat_refl_one, Matrix.transpose_one,
    Matrix.one_mul, zero_add, weightedNormSq_smul, weightedNormSq_one, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.zero_mul, inner_zero_right, add_zero, rowSepPenalty_l0RowPenalty_eq,
    rowSepPenalty_l0RowPenalty_eq, ← EReal.coe_add, EReal.coe_le_coe_iff, one_mul, one_mul,
    show V * X = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 from by
      ext i j; (fin_cases i <;> fin_cases j <;> simp [V, X, Matrix.mul_apply, Fin.sum_univ_three])
        <;> [nlinarith [hc_sq]; ring; ring],
    show (1 / 2 : ℝ) * (2 * ‖V - 1‖ ^ 2) = 4 - 4 * c from by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [V, Fin.sum_univ_three]; ring_nf; nlinarith [hc_sq]] at hstep
  simp only [Fin.sum_univ_three, Fin.sum_univ_one, X, Matrix.of_apply, hc_pos.ne', ↓reduceIte]
    at hstep; norm_num at hstep; nlinarith [hc_sq, hc_pos]
end TheoremRelationBD
end Papers.arxiv_2304_03641
