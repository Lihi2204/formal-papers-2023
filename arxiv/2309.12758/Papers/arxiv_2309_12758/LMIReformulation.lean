module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v1, https://arxiv.org/abs/2309.12758v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2309_12758.PolicyExistence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Exact LMI Reformulation and Saddle-Point Existence for DRMPC

Formalization of Section 5.1 (`Proposition 5.1`, `Remark 5.1`) and `\eqref{eq:innermax_iid}`
block decomposition of Robert D. McAllister and Peyman Mohajerin Esfahani, *Distributionally
Robust Model Predictive Control: Closed-loop Guarantees and Scalable Algorithms*,
`arXiv:2309.12758v1` (`paper.tex:912-964`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».diagBlock`, `IsLMIDualFeasible`, `isLMIDualFeasible_iff_paper`,
  `lmiObj`, `worstCaseCost_eq_innerBlockDiagCov_sum`, `worstCaseCost_eq_sInf_lmi`,
  `proposition_sdp`: block decomposition and LMI reformulation (`\label{prop:sdp}`).
- `Papers.«arxiv-2309.12758».saddlePointSet`, `remark_saddle`: saddle-point existence and
  compactness (`\label{rem:saddle}`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v1`):
- Section 5.1 (`916-951`): Proposition 5.1 (`\label{prop:sdp}`), Remark 5.1 (`\label{rem:saddle}`).
- Section 5.2 (`961-964`): block decomposition `\eqref{eq:innermax_iid}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12758

open Matrix
open scoped InnerProductSpace BigOperators MatrixOrder Matrix.Norms.Frobenius Topology

/-! ### 1. Block Extraction, LMI Reformulation, and Proposition 5.1 -/

section MatrixHelpers

/-- Extract the $k$-th $q \times q$ diagonal block $Z_k$ of a block matrix
$Z \in \mathbb{R}^{N q \times N q}$. -/
def diagBlock {N q : ℕ} (Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (k : Fin N) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun r c ↦ Z (k, r) (k, c)

theorem diagBlock_def {N q : ℕ} (Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (k : Fin N) :
    diagBlock Z k = Matrix.of fun r c ↦ Z (k, r) (k, c) := by rfl

@[simp, grind =]
theorem diagBlock_apply {N q : ℕ} (Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (k : Fin N)
    (r c : Fin q) : diagBlock Z k r c = Z (k, r) (k, c) := by rfl

private lemma diagBlock_sub {N q : ℕ} (Z₁ Z₂ : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (k : Fin N) : diagBlock (Z₁ - Z₂) k = diagBlock Z₁ k - diagBlock Z₂ k := by
  ext r c; simp [diagBlock_apply]

theorem diagBlock_posSemidef {N q : ℕ} {Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hZ : Z.PosSemidef) (k : Fin N) : (diagBlock Z k).PosSemidef := by
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v ↦ ?_⟩
  · ext r c; simpa [diagBlock_apply, conjTranspose_apply, star_trivial] using
      hZ.isHermitian.apply (k, r) (k, c)
  · let w : Fin N × Fin q → ℝ := fun (i, r) ↦ if i = k then v r else 0
    have hq := hZ.dotProduct_mulVec_nonneg w
    have heq : star w ⬝ᵥ (Z *ᵥ w) = star v ⬝ᵥ (diagBlock Z k *ᵥ v) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, diagBlock_apply]
      rw [Finset.sum_eq_single k (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [w, hi])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [w, ↓reduceIte]; congr 1
      rw [Finset.sum_eq_single k (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
    rwa [← heq]

theorem trace_mul_blockDiagCov {N q : ℕ}
    (Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (S : Fin N → Matrix (Fin q) (Fin q) ℝ) :
    (Z * blockDiagCov S).trace = ∑ k : Fin N, (diagBlock Z k * S k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    blockDiagCov_apply, diagBlock_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single k (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp

theorem frobenius_norm_sq_eq_trace {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem trace_mul_nonneg_of_posSemidef {α : Type*} [Fintype α]
    {X Y : Matrix α α ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  classical
  let SX := CFC.sqrt X; let SY := CFC.sqrt Y
  have hSX_t : SXᵀ = SX := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hSY_t : SYᵀ = SY := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have htr : (X * Y).trace = ((SX * SY)ᵀ * (SX * SY)).trace := by
    rw [← CFC.sqrt_mul_sqrt_self X hX.nonneg, ← CFC.sqrt_mul_sqrt_self Y hY.nonneg]
    change (SX * SX * (SY * SY)).trace = _
    rw [transpose_mul, hSX_t, hSY_t, Matrix.mul_assoc SX SX (SY * SY),
      Matrix.trace_mul_comm SX (SX * (SY * SY)), Matrix.mul_assoc SX (SY * SY) SX,
      Matrix.mul_assoc SY SY SX, ← Matrix.mul_assoc SX SY (SY * SX),
      Matrix.trace_mul_comm (SX * SY) (SY * SX)]
  rw [htr, ← frobenius_norm_sq_eq_trace]; exact sq_nonneg _

theorem posSemidef_transpose_mul_self_real {α β : Type*} [Fintype α] [Finite β]
    (M : Matrix α β ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    Matrix.posSemidef_self_mul_conjTranspose Mᵀ

private lemma dotProduct_mulVec_comm {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (a : β → ℝ) (b : α → ℝ) : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply]; ring

private lemma symm_dotProduct_mulVec {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : Mᵀ = M)
    (a b : α → ℝ) : a ⬝ᵥ (M *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec_comm, hM, dotProduct_comm]

private lemma fromBlocks_dotProduct_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A₁₁ : Matrix α α ℝ) (A₁₂ : Matrix α β ℝ) (A₂₁ : Matrix β α ℝ) (A₂₂ : Matrix β β ℝ)
    (v : α ⊕ β → ℝ) :
    star v ⬝ᵥ (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ v) =
      (v ∘ Sum.inl) ⬝ᵥ (A₁₁ *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inl) ⬝ᵥ (A₁₂ *ᵥ (v ∘ Sum.inr)) +
        ((v ∘ Sum.inr) ⬝ᵥ (A₂₁ *ᵥ (v ∘ Sum.inl)) +
          (v ∘ Sum.inr) ⬝ᵥ (A₂₂ *ᵥ (v ∘ Sum.inr))) := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | j) <;> rfl
  have hu : ((v ∘ Sum.inl) ⊕ᵥ (v ∘ Sum.inr)) ∘ Sum.inl = v ∘ Sum.inl := rfl
  have hw : ((v ∘ Sum.inl) ⊕ᵥ (v ∘ Sum.inr)) ∘ Sum.inr = v ∘ Sum.inr := rfl
  rw [hv, Matrix.fromBlocks_mulVec]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hu, hw,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma posSemidef_fromBlocks_lmi_iff {N n m q : ℕ}
    (Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (M : Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ) :
    (Matrix.fromBlocks Z Mᵀ M
      (1 : Matrix (CostOutIdx N n m) (CostOutIdx N n m) ℝ)).PosSemidef ↔
      (Z - Mᵀ * M).PosSemidef := by
  constructor
  · intro h
    have h' : (Matrix.fromBlocks Z Mᵀ Mᵀᴴ
        (1 : Matrix (CostOutIdx N n m) (CostOutIdx N n m) ℝ)).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one] using
      h'.schur_complement₂₂ (P := 1) Matrix.isHermitian_one (by simp)
  · intro hsub
    have hZ_herm : Z.IsHermitian := by
      simpa only [sub_add_cancel] using
        hsub.isHermitian.add (posSemidef_transpose_mul_self_real M).isHermitian
    refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, conjTranspose_one]
      have hMt : Mᴴ = Mᵀ := conjTranspose_eq_transpose_of_trivial M
      have hMtt : Mᵀᴴ = M := by simp [conjTranspose_eq_transpose_of_trivial]
      rw [show Zᴴ = Z from hZ_herm, hMt, hMtt]
    · have hcross : (v ∘ Sum.inr) ⬝ᵥ (M *ᵥ (v ∘ Sum.inl)) =
          (v ∘ Sum.inl) ⬝ᵥ (Mᵀ *ᵥ (v ∘ Sum.inr)) := dotProduct_mulVec_comm M _ _
      have hcross' : (M *ᵥ (v ∘ Sum.inl)) ⬝ᵥ (v ∘ Sum.inr) =
          (v ∘ Sum.inl) ⬝ᵥ (Mᵀ *ᵥ (v ∘ Sum.inr)) := (dotProduct_comm _ _).trans hcross
      have hsq : (v ∘ Sum.inl) ⬝ᵥ ((Mᵀ * M) *ᵥ (v ∘ Sum.inl)) =
          (M *ᵥ (v ∘ Sum.inl)) ⬝ᵥ (M *ᵥ (v ∘ Sum.inl)) := by
        rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_comm]
      have hquad : star v ⬝ᵥ (Matrix.fromBlocks Z Mᵀ M 1 *ᵥ v) =
          (v ∘ Sum.inl) ⬝ᵥ ((Z - Mᵀ * M) *ᵥ (v ∘ Sum.inl)) +
            (M *ᵥ (v ∘ Sum.inl) + v ∘ Sum.inr) ⬝ᵥ (M *ᵥ (v ∘ Sum.inl) + v ∘ Sum.inr) := by
        rw [fromBlocks_dotProduct_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, dotProduct_sub,
          add_dotProduct, dotProduct_add, dotProduct_add, hsq, hcross, hcross']
        ring
      rw [hquad]
      exact add_nonneg
        (by simpa only [star_trivial] using hsub.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

private lemma dotProduct_mulVec_le_trace_mul_dotProduct {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (v : Fin d → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ A.trace * (v ⬝ᵥ v) := by
  let B := CFC.sqrt A
  have hBt : Bᵀ = B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hlhs : v ⬝ᵥ (A *ᵥ v) = ∑ r : Fin d, (∑ c : Fin d, B r c * v c) ^ 2 := by
    rw [← hBB, ← Matrix.mulVec_mulVec, symm_dotProduct_mulVec hBt]
    simp only [dotProduct, Matrix.mulVec, sq]
  have htr : A.trace = ∑ r : Fin d, ∑ c : Fin d, B r c ^ 2 := by
    rw [← hBB]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      rw [show B c r = B r c from congrFun (congrFun hBt r) c, sq]
  rw [hlhs, htr, Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
  simpa only [Finset.sum_mul, dotProduct, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c ↦ B r c) v

private lemma exists_gelbrichDualFeasible {q : ℕ} {S_hat Z : Matrix (Fin q) (Fin q) ℝ}
    (hZ : Z.PosSemidef) :
    ∃ (γ : ℝ) (Y : Matrix (Fin q) (Fin q) ℝ), Optimization.IsGelbrichDualFeasible S_hat Z γ Y := by
  let γ : ℝ := Z.trace + 1
  have hZtr : 0 ≤ Z.trace := by
    simpa only [Matrix.one_mul] using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one hZ
  have hγ_pos : 0 < γ := by linarith
  let D : Matrix (Fin q) (Fin q) ℝ := γ • 1 - Z
  have hD_pd : D.PosDef := by
    refine (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨
      (Matrix.isHermitian_one.smul (by rfl : IsSelfAdjoint γ)).sub hZ.isHermitian, fun v hv ↦ ?_⟩
    have hv_pos : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hv
    have hle := dotProduct_mulVec_le_trace_mul_dotProduct hZ v
    simp only [D, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, γ]; linarith
  have hD_mul : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_pd.isUnit)
  have hD_symm : Dᵀ = D := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD_pd.isHermitian.eq
  let C : Matrix (Fin q) (Fin q) ℝ := γ • CFC.sqrt S_hat
  have hC_symm : Cᵀ = C := by
    simpa only [C, conjTranspose_eq_transpose_of_trivial] using
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S_hat)).isHermitian.smul
        (by rfl : IsSelfAdjoint γ)).eq
  let Y : Matrix (Fin q) (Fin q) ℝ := C * D⁻¹ * C
  refine ⟨γ, Y, (Optimization.isGelbrichDualFeasible_iff).mpr ⟨hγ_pos.le, hD_pd.posSemidef, ?_⟩⟩
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    have hCt : Cᴴ = C := by simpa only [conjTranspose_eq_transpose_of_trivial] using hC_symm
    have hDt : D⁻¹ᴴ = D⁻¹ := hD_pd.inv.isHermitian.eq
    have hYt : Yᴴ = Y := by simp only [Y, conjTranspose_mul, Matrix.mul_assoc, hCt, hDt]
    rw [hYt, hCt, show Dᴴ = D from hD_pd.isHermitian]
  · let z := D⁻¹ *ᵥ (C *ᵥ (v ∘ Sum.inl)) + v ∘ Sum.inr
    have hDz : D *ᵥ z = C *ᵥ (v ∘ Sum.inl) + D *ᵥ (v ∘ Sum.inr) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hD_mul, Matrix.one_mulVec]
    have h1 : (D⁻¹ *ᵥ (C *ᵥ (v ∘ Sum.inl))) ⬝ᵥ (C *ᵥ (v ∘ Sum.inl)) =
        (v ∘ Sum.inl) ⬝ᵥ (Y *ᵥ (v ∘ Sum.inl)) := by
      rw [dotProduct_comm, ← symm_dotProduct_mulVec hC_symm]
      simp only [Y, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have h2 : (D⁻¹ *ᵥ (C *ᵥ (v ∘ Sum.inl))) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) =
        (v ∘ Sum.inl) ⬝ᵥ (C *ᵥ (v ∘ Sum.inr)) := by
      rw [symm_dotProduct_mulVec hD_symm, Matrix.mulVec_mulVec, hD_mul, Matrix.one_mulVec,
        ← symm_dotProduct_mulVec hC_symm]
    have h3 : (v ∘ Sum.inr) ⬝ᵥ (C *ᵥ (v ∘ Sum.inl)) =
        (v ∘ Sum.inl) ⬝ᵥ (C *ᵥ (v ∘ Sum.inr)) := by
      rw [dotProduct_comm, ← symm_dotProduct_mulVec hC_symm]
    have hquad : star v ⬝ᵥ (Matrix.fromBlocks Y C C D *ᵥ v) = star z ⬝ᵥ (D *ᵥ z) := by
      rw [fromBlocks_dotProduct_mulVec, star_trivial, hDz, add_dotProduct, dotProduct_add,
        dotProduct_add, h1, h2, h3]
    exact hquad ▸ hD_pd.posSemidef.dotProduct_mulVec_nonneg z

end MatrixHelpers

section ExplicitSDP

variable {n m q : ℕ}
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
  (Zset : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
  (W : Set (DistSpace q)) (N : ℕ)

/-- Dual LMI feasibility for the full multi-stage DRMPC problem (`\eqref{eq:lmi}`,
`paper.tex:919-930`). -/
def IsLMIDualFeasible (S_hat : Matrix (Fin q) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (Y : Fin N → Matrix (Fin q) (Fin q) ℝ) (γ : Fin N → ℝ) : Prop :=
  let M := costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N
  θ ∈ feasiblePolicies A B G Zset Xf W N x ∧
    (∀ k : Fin N, 0 ≤ γ k ∧
      (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k).PosSemidef ∧
      (Matrix.fromBlocks (Y k) (γ k • CFC.sqrt S_hat) (γ k • CFC.sqrt S_hat)
        (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k)).PosSemidef) ∧
    (Matrix.fromBlocks Z Mᵀ M
      (1 : Matrix (CostOutIdx N n m) (CostOutIdx N n m) ℝ)).PosSemidef

theorem isLMIDualFeasible_def (S_hat : Matrix (Fin q) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (Y : Fin N → Matrix (Fin q) (Fin q) ℝ) (γ : Fin N → ℝ) :
    IsLMIDualFeasible A B G Q R P Zset Xf W N S_hat x θ Z Y γ =
      (θ ∈ feasiblePolicies A B G Zset Xf W N x ∧
        (∀ k : Fin N, 0 ≤ γ k ∧
          (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k).PosSemidef ∧
          (Matrix.fromBlocks (Y k) (γ k • CFC.sqrt S_hat) (γ k • CFC.sqrt S_hat)
            (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k)).PosSemidef) ∧
        (Matrix.fromBlocks Z (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ
          (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)
          (1 : Matrix (CostOutIdx N n m) (CostOutIdx N n m) ℝ)).PosSemidef) := by rfl

/-- Objective value of the dual LMI reformulation `\eqref{eq:lmi}` (`paper.tex:919`). -/
noncomputable def lmiObj (ε : ℝ) (S_hat : Matrix (Fin q) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (Y : Fin N → Matrix (Fin q) (Fin q) ℝ) (γ : Fin N → ℝ) : ℝ :=
  ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
      (costMatrixHu A B Q R P N).toEuclideanLin θ.2‖ ^ 2 +
    ∑ k : Fin N, ((ε ^ 2 - S_hat.trace) * γ k + (Y k).trace)

theorem lmiObj_def (ε : ℝ) (S_hat : Matrix (Fin q) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (Y : Fin N → Matrix (Fin q) (Fin q) ℝ) (γ : Fin N → ℝ) :
    lmiObj A B Q R P N ε S_hat x θ Y γ =
      ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
          (costMatrixHu A B Q R P N).toEuclideanLin θ.2‖ ^ 2 +
        ∑ k : Fin N, ((ε ^ 2 - S_hat.trace) * γ k + (Y k).trace) := by rfl

end ExplicitSDP

section ImplicitSDP

variable {n m q N : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {Zset : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
  {W : Set (DistSpace q)} {U : Set (InputSpace m)}

@[simp, grind =]
theorem isLMIDualFeasible_iff {S_hat : Matrix (Fin q) (Fin q) ℝ} {x : StateSpace n}
    {θ : PolicyParam N m q} {Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    {Y : Fin N → Matrix (Fin q) (Fin q) ℝ} {γ : Fin N → ℝ} :
    IsLMIDualFeasible A B G Q R P Zset Xf W N S_hat x θ Z Y γ ↔
      θ ∈ feasiblePolicies A B G Zset Xf W N x ∧
        (∀ k : Fin N, 0 ≤ γ k ∧
          (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k).PosSemidef ∧
          (Matrix.fromBlocks (Y k) (γ k • CFC.sqrt S_hat) (γ k • CFC.sqrt S_hat)
            (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k)).PosSemidef) ∧
        (Matrix.fromBlocks Z (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ
          (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)
          (1 : Matrix (CostOutIdx N n m) (CostOutIdx N n m) ℝ)).PosSemidef := by rfl

/-- Equivalence showing that for $q \ge 1$, the paper's LMI constraints `\eqref{eq:lmi}` without
explicit nonnegativity $0 \le \gamma_k$ coincide with `IsLMIDualFeasible`. -/
theorem isLMIDualFeasible_iff_paper (hq : 1 ≤ q) {S_hat : Matrix (Fin q) (Fin q) ℝ}
    {x : StateSpace n} {θ : PolicyParam N m q} {Z : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    {Y : Fin N → Matrix (Fin q) (Fin q) ℝ} {γ : Fin N → ℝ} :
    IsLMIDualFeasible A B G Q R P Zset Xf W N S_hat x θ Z Y γ ↔
      θ ∈ feasiblePolicies A B G Zset Xf W N x ∧
        (∀ k : Fin N,
          (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k).PosSemidef ∧
          (Matrix.fromBlocks (Y k) (γ k • CFC.sqrt S_hat) (γ k • CFC.sqrt S_hat)
            (γ k • (1 : Matrix (Fin q) (Fin q) ℝ) - diagBlock Z k)).PosSemidef) ∧
        (Matrix.fromBlocks Z (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ
          (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)
          (1 : Matrix (CostOutIdx N n m) (CostOutIdx N n m) ℝ)).PosSemidef := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  rw [isLMIDualFeasible_iff]
  refine ⟨fun ⟨hθ, hk, hZ⟩ ↦ ⟨hθ, fun k ↦ (hk k).2, hZ⟩, fun ⟨hθ, hk, hZ⟩ ↦ ?_⟩
  have hZpsd : Z.PosSemidef := by
    simpa only [sub_add_cancel] using ((posSemidef_fromBlocks_lmi_iff _ _).mp hZ).add
      (posSemidef_transpose_mul_self_real
        (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N))
  exact ⟨hθ, fun k ↦ (Optimization.isGelbrichDualFeasible_iff).mp
    ((Optimization.isGelbrichDualFeasible_iff_of_nonempty (diagBlock_posSemidef hZpsd k)).mpr
      (hk k)), hZ⟩

/-- Exact inner block decomposition `\eqref{eq:innermax_iid}` (`paper.tex:962-964`) of the
worst-case expected cost $V_d(x, \theta)$ over $\mathbb{B}_d^N$. -/
theorem worstCaseCost_eq_innerBlockDiagCov_sum
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} {S_hat : Matrix (Fin q) (Fin q) ℝ} (hε : 0 ≤ ε) (hS_hat : S_hat.PosSemidef)
    (x : StateSpace n) (θ : PolicyParam N m q) :
    let Hu := costMatrixHu A B Q R P N
    let Ztilde := (Hu * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ *
      (Hu * θ.1 + costMatrixHw (m := m) A G Q P N)
    worstCaseCost A B G Q R P (ε, S_hat) x θ =
      expectedCostL A B G Q R P x θ 0 +
        ∑ k : Fin N, sSup ((fun Sk ↦ (diagBlock Ztilde k * Sk).trace) ''
          MeasureTheory.gelbrichCovBall S_hat ε) := by
  intro Hu Ztilde
  have hB_ne : (MeasureTheory.gelbrichCovBall S_hat ε).Nonempty :=
    ⟨S_hat, MeasureTheory.self_mem_gelbrichCovBall hS_hat hε⟩
  have hB_comp := MeasureTheory.isCompact_gelbrichCovBall hS_hat ε
  have hcont_k (k : Fin N) : Continuous (fun Sk : Matrix (Fin q) (Fin q) ℝ ↦
      (diagBlock Ztilde k * Sk).trace) :=
    ((Matrix.traceLinearMap (Fin q) ℝ ℝ).comp
      (LinearMap.mulLeft ℝ (diagBlock Ztilde k))).continuous_of_finiteDimensional
  choose S_opt hS_opt_mem hS_opt_max using fun k ↦
    hB_comp.exists_isMaxOn hB_ne (hcont_k k).continuousOn
  have hk_sup (k : Fin N) :
      sSup ((fun Sk ↦ (diagBlock Ztilde k * Sk).trace) ''
          MeasureTheory.gelbrichCovBall S_hat ε) =
        (diagBlock Ztilde k * S_opt k).trace :=
    le_antisymm (csSup_le (hB_ne.image _) (by rintro _ ⟨Sk, hSk, rfl⟩; exact hS_opt_max k hSk))
      (le_csSup (hB_comp.image (hcont_k k)).bddAbove ⟨S_opt k, hS_opt_mem k, rfl⟩)
  have hL0 : expectedCostL A B G Q R P x θ 0 =
      ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
        (costMatrixHu A B Q R P N).toEuclideanLin θ.2‖ ^ 2 := by rw [expectedCostL_def]; simp
  have hL_block (S : Fin N → Matrix (Fin q) (Fin q) ℝ) :
      expectedCostL A B G Q R P x θ (blockDiagCov S) =
        expectedCostL A B G Q R P x θ 0 + ∑ k : Fin N, (diagBlock Ztilde k * S k).trace := by
    rw [expectedCostL_def, hL0]; congr 1; exact trace_mul_blockDiagCov Ztilde S
  rw [worstCaseCost_def]; simp_rw [hk_sup]
  have hle_opt : ∀ bfS ∈ horizonGelbrichSet N (ε, S_hat),
      expectedCostL A B G Q R P x θ bfS ≤ expectedCostL A B G Q R P x θ (blockDiagCov S_opt) := by
    rintro bfS hbfS; rcases (mem_horizonGelbrichSet_iff).mp hbfS with ⟨S, hS, rfl⟩
    rw [hL_block S, hL_block S_opt]; gcongr; exact hS_opt_max _ (hS _)
  have hopt_mem : blockDiagCov S_opt ∈ horizonGelbrichSet N (ε, S_hat) :=
    (mem_horizonGelbrichSet_iff).mpr ⟨S_opt, hS_opt_mem, rfl⟩
  rw [← hL_block S_opt]
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨_, hopt_mem⟩) ?_)
    (le_csSup ⟨_, by rintro _ ⟨bfS, hbfS, rfl⟩; exact hle_opt bfS hbfS⟩ ⟨_, hopt_mem, rfl⟩)
  rintro _ ⟨bfS, hbfS, rfl⟩; exact hle_opt bfS hbfS

private lemma isLMIDualFeasible_self_mul {S_hat : Matrix (Fin q) (Fin q) ℝ} {x : StateSpace n}
    {θ : PolicyParam N m q} (hθ : θ ∈ feasiblePolicies A B G Zset Xf W N x)
    {Y : Fin N → Matrix (Fin q) (Fin q) ℝ} {γ : Fin N → ℝ}
    (hdual : ∀ k : Fin N, Optimization.IsGelbrichDualFeasible S_hat
      (diagBlock ((costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ *
        (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)) k) (γ k) (Y k)) :
    let M := costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N
    IsLMIDualFeasible A B G Q R P Zset Xf W N S_hat x θ (Mᵀ * M) Y γ := by
  intro M
  have hZ_lmi : (Matrix.fromBlocks (Mᵀ * M) Mᵀ M
      (1 : Matrix (CostOutIdx N n m) (CostOutIdx N n m) ℝ)).PosSemidef := by
    rw [posSemidef_fromBlocks_lmi_iff, sub_self]; exact Matrix.PosSemidef.zero
  exact (isLMIDualFeasible_iff).mpr
    ⟨hθ, fun k ↦ (Optimization.isGelbrichDualFeasible_iff).mp (hdual k), hZ_lmi⟩

/-- Fixed-policy LMI strong duality: for any $\theta \in \Pi(x)$, $V_d(x, \theta)$ equals the
infimum of the dual LMI objective over $(Z, Y, \gamma)$ feasible for $\theta$. -/
theorem worstCaseCost_eq_sInf_lmi {ε : ℝ} {S_hat : Matrix (Fin q) (Fin q) ℝ} (hε : 0 < ε)
    (hS_hat : S_hat.PosSemidef) {x : StateSpace n} {θ : PolicyParam N m q}
    (hθ : θ ∈ feasiblePolicies A B G Zset Xf W N x) :
    let D_θ : Set ℝ := {v : ℝ | ∃ Z Y γ,
      IsLMIDualFeasible A B G Q R P Zset Xf W N S_hat x θ Z Y γ ∧
        lmiObj A B Q R P N ε S_hat x θ Y γ = v}
    IsGLB D_θ (worstCaseCost A B G Q R P (ε, S_hat) x θ) ∧
      worstCaseCost A B G Q R P (ε, S_hat) x θ = sInf D_θ := by
  intro D_θ
  let M := costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N
  let Ztilde := Mᵀ * M
  have hZtilde_psd : Ztilde.PosSemidef := posSemidef_transpose_mul_self_real M
  have hdecomp := worstCaseCost_eq_innerBlockDiagCov_sum A B G Q R P hε.le hS_hat x θ
  have hL0 : expectedCostL A B G Q R P x θ 0 =
      ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
        (costMatrixHu A B Q R P N).toEuclideanLin θ.2‖ ^ 2 := by rw [expectedCostL_def]; simp
  have hB_ne : (MeasureTheory.gelbrichCovBall S_hat ε).Nonempty :=
    ⟨S_hat, MeasureTheory.self_mem_gelbrichCovBall hS_hat hε.le⟩
  have hlower : ∀ v ∈ D_θ, worstCaseCost A B G Q R P (ε, S_hat) x θ ≤ v := by
    rintro v ⟨Z, Y, γ, hfeas, rfl⟩; rcases (isLMIDualFeasible_iff).mp hfeas with ⟨_, hk, hZ⟩
    have hZ_sub := (posSemidef_fromBlocks_lmi_iff Z M).mp hZ
    rw [hdecomp, hL0, lmiObj_def]; gcongr with k _
    refine csSup_le (hB_ne.image _) ?_
    rintro _ ⟨Sk, hSk, rfl⟩
    have hdiff := trace_mul_nonneg_of_posSemidef
      (diagBlock_sub Z Ztilde k ▸ diagBlock_posSemidef hZ_sub k)
      (MeasureTheory.mem_gelbrichCovBall_iff.mp hSk).1
    rw [Matrix.sub_mul, Matrix.trace_sub] at hdiff
    exact le_trans (by linarith) (Optimization.trace_mul_le_gelbrichCovBallDual hS_hat hSk
      ((Optimization.isGelbrichDualFeasible_iff).mpr (hk k)))
  have hD_ne : D_θ.Nonempty := by
    choose γ₀ Y₀ hdual₀ using fun k : Fin N ↦
      exists_gelbrichDualFeasible (S_hat := S_hat) (diagBlock_posSemidef hZtilde_psd k)
    exact ⟨_, Ztilde, Y₀, γ₀, isLMIDualFeasible_self_mul hθ hdual₀, rfl⟩
  have hglb : IsGLB D_θ (worstCaseCost A B G Q R P (ε, S_hat) x θ) := by
    refine ⟨hlower, fun b hb ↦ le_of_forall_pos_lt_add fun δ hδ ↦ ?_⟩
    have hk_ex : ∀ k : Fin N, ∃ γk Yk,
        Optimization.IsGelbrichDualFeasible S_hat (diagBlock Ztilde k) γk Yk ∧
        (ε ^ 2 - S_hat.trace) * γk + Yk.trace <
          sSup ((fun Sk ↦ (diagBlock Ztilde k * Sk).trace) ''
            MeasureTheory.gelbrichCovBall S_hat ε) + δ / ((N : ℝ) + 1) := by
      intro k; let Dk : Set ℝ := {v | ∃ γk Yk, Optimization.IsGelbrichDualFeasible S_hat
        (diagBlock Ztilde k) γk Yk ∧ v = (ε ^ 2 - S_hat.trace) * γk + Yk.trace}
      obtain ⟨γ₀, Y₀, hdual₀⟩ := exists_gelbrichDualFeasible (S_hat := S_hat)
        (diagBlock_posSemidef hZtilde_psd k)
      have hlt : sInf Dk < sSup ((fun Sk ↦ (diagBlock Ztilde k * Sk).trace) ''
          MeasureTheory.gelbrichCovBall S_hat ε) + δ / ((N : ℝ) + 1) := by
        rw [← Optimization.sSup_trace_mul_gelbrichCovBall_eq_sInf_lmi hε hS_hat
          (diagBlock_posSemidef hZtilde_psd k)]
        linarith [show (0 : ℝ) < δ / ((N : ℝ) + 1) by positivity]
      obtain ⟨v, ⟨γk, Yk, hdual, rfl⟩, hv⟩ :=
        exists_lt_of_csInf_lt (⟨_, γ₀, Y₀, hdual₀, rfl⟩ : Dk.Nonempty) hlt
      exact ⟨γk, Yk, hdual, hv⟩
    choose γ Y hdual hlt using hk_ex
    have hN_lt : (N : ℝ) * (δ / ((N : ℝ) + 1)) < δ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hsum_lt : ∑ k : Fin N, ((ε ^ 2 - S_hat.trace) * γ k + (Y k).trace) <
        (∑ k : Fin N, sSup ((fun Sk ↦ (diagBlock Ztilde k * Sk).trace) ''
          MeasureTheory.gelbrichCovBall S_hat ε)) + δ := by
      calc ∑ k : Fin N, ((ε ^ 2 - S_hat.trace) * γ k + (Y k).trace)
          ≤ ∑ k : Fin N, (sSup ((fun Sk ↦ (diagBlock Ztilde k * Sk).trace) ''
              MeasureTheory.gelbrichCovBall S_hat ε) + δ / ((N : ℝ) + 1)) :=
            Finset.sum_le_sum fun k _ ↦ (hlt k).le
        _ = (∑ k : Fin N, sSup ((fun Sk ↦ (diagBlock Ztilde k * Sk).trace) ''
              MeasureTheory.gelbrichCovBall S_hat ε)) + (N : ℝ) * (δ / ((N : ℝ) + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ < _ := by linarith
    have hobj_lt : lmiObj A B Q R P N ε S_hat x θ Y γ <
        worstCaseCost A B G Q R P (ε, S_hat) x θ + δ := by rw [lmiObj_def, hdecomp, hL0]; linarith
    exact (hb ⟨Ztilde, Y, γ, isLMIDualFeasible_self_mul hθ hdual, rfl⟩).trans_lt hobj_lt
  exact ⟨hglb, (hglb.csInf_eq hD_ne).symm⟩

/-- **Proposition 5.1** (`\label{prop:sdp}`, `paper.tex:916-945`): under Assumptions 2.1(ii) and
2.2, for every $x \in \mathcal{X}$, $\varepsilon > 0$, and $\widehat{\Sigma} \succeq 0$, the
DRMPC problem `\eqref{eq:dro}` is equivalent to the semidefinite program `\eqref{eq:lmi}`. -/
theorem proposition_sdp (hreg : DynamicsRegularities U W Zset Xf) (_hcost : PosSemidefCost Q R P)
    {x : StateSpace n} (hx : x ∈ feasibleSet A B G Zset Xf W N)
    {ε : ℝ} (hε : 0 < ε) {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosSemidef) :
    let D : Set ℝ := {v : ℝ | ∃ θ Z Y γ,
      IsLMIDualFeasible A B G Q R P Zset Xf W N S_hat x θ Z Y γ ∧
        lmiObj A B Q R P N ε S_hat x θ Y γ = v}
    IsGLB D (optimalValue A B G Q R P Zset Xf W N (ε, S_hat) x) ∧
      optimalValue A B G Q R P Zset Xf W N (ε, S_hat) x = sInf D := by
  intro D
  have hleast := isLeast_optimalValue (A := A) (B := B) (G := G) (Q := Q) (R := R) (P := P)
    hreg hε.le hS_hat hx (d := (ε, S_hat))
  obtain ⟨θ₀, hθ₀, hθ₀_eq⟩ := hleast.1
  have hD_ne : D.Nonempty := by
    let M₀ := costMatrixHu A B Q R P N * θ₀.1 + costMatrixHw (m := m) A G Q P N
    choose γ₀ Y₀ hdual₀ using fun k : Fin N ↦ exists_gelbrichDualFeasible (S_hat := S_hat)
      (diagBlock_posSemidef (posSemidef_transpose_mul_self_real M₀) k)
    exact ⟨_, θ₀, M₀ᵀ * M₀, Y₀, γ₀, isLMIDualFeasible_self_mul hθ₀ hdual₀, rfl⟩
  have hglb : IsGLB D (optimalValue A B G Q R P Zset Xf W N (ε, S_hat) x) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro v ⟨θ, Z, Y, γ, hfeas, rfl⟩
      have hθ := ((isLMIDualFeasible_iff).mp hfeas).1
      exact (hleast.2 ⟨θ, hθ, rfl⟩).trans
        ((worstCaseCost_eq_sInf_lmi (Q := Q) (R := R) (P := P) hε hS_hat hθ).1.1
          ⟨Z, Y, γ, hfeas, rfl⟩)
    · have hW_glb := (worstCaseCost_eq_sInf_lmi (Q := Q) (R := R) (P := P) hε hS_hat hθ₀).1
      exact (hW_glb.2 fun v ⟨Z, Y, γ, hfeas, hv⟩ ↦ hb ⟨θ₀, Z, Y, γ, hfeas, hv⟩).trans_eq hθ₀_eq
  exact ⟨hglb, (hglb.csInf_eq hD_ne).symm⟩

end ImplicitSDP

/-! ### 2. Minimax Saddle-Point Existence and Compactness (Remark 5.1) -/

section RemarkSaddleHelpers

private lemma convexOn_expectedCostL_policy {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : StateSpace n) {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS.PosSemidef) :
    ConvexOn ℝ Set.univ (fun θ : PolicyParam N m q ↦ expectedCostL A B G Q R P x θ bfS) := by
  let Hx := costMatrixHx (m := m) A Q P N
  let Hu := costMatrixHu A B Q R P N; let Hw := costMatrixHw (m := m) A G Q P N
  let S_half := CFC.sqrt bfS
  have hS_symm : S_halfᵀ = S_half := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg bfS)).isHermitian.eq
  let L₁ : PolicyParam N m q →ₗ[ℝ] EuclideanSpace ℝ (CostOutIdx N n m) :=
    { toFun := fun θ ↦ Hu.toEuclideanLin θ.2
      map_add' := fun _ _ ↦ (by simp [map_add])
      map_smul' := fun _ _ ↦ (by simp [map_smul]) }
  let L₂ : PolicyParam N m q →ₗ[ℝ] Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ :=
    { toFun := fun θ ↦ (Hu * θ.1) * S_half
      map_add' := fun _ _ ↦ (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ ↦ (by simp [Matrix.mul_smul, Matrix.smul_mul]) }
  have hfn : (fun θ : PolicyParam N m q ↦ expectedCostL A B G Q R P x θ bfS) =
      (fun θ ↦ ‖L₁ θ + Hx.toEuclideanLin x‖ ^ 2) + fun θ ↦ ‖L₂ θ + Hw * S_half‖ ^ 2 := by
    ext θ; simp only [Pi.add_apply, expectedCostL_def]; rw [add_comm (Hx.toEuclideanLin x)]
    congr 1; let M := Hu * θ.1 + Hw
    rw [show L₂ θ + Hw * S_half = M * S_half by simp [M, L₂, Matrix.add_mul],
      frobenius_norm_sq_eq_trace, transpose_mul, hS_symm, ← CFC.sqrt_mul_sqrt_self bfS hbfS.nonneg]
    calc (Mᵀ * M * (S_half * S_half)).trace
        = (S_half * (Mᵀ * M * S_half)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (S_half * Mᵀ * (M * S_half)).trace := by simp only [Matrix.mul_assoc]
  rw [hfn]
  exact ((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).comp_affineMap
      (L₁.toAffineMap + AffineMap.const ℝ _ (Hx.toEuclideanLin x))).add
    ((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).comp_affineMap
      (L₂.toAffineMap + AffineMap.const ℝ _ (Hw * S_half)))

theorem posSemidef_of_mem_horizonGelbrichSet {q N : ℕ} {d : AmbiguityParam q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfS ∈ horizonGelbrichSet N d) :
    bfS.PosSemidef := by
  rcases (mem_horizonGelbrichSet_iff).mp hbfS with ⟨S, hS, rfl⟩
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v ↦ ?_⟩
  · ext ⟨i, r⟩ ⟨j, c⟩; simp only [conjTranspose_apply, star_trivial, blockDiagCov_apply]
    by_cases hji : j = i
    · subst hji; simpa only [↓reduceIte, star_trivial] using
        (MeasureTheory.mem_gelbrichCovBall_iff.mp (hS j)).1.isHermitian.apply r c
    · simp [hji, Ne.symm hji]
  · simp only [star_trivial, dotProduct, Matrix.mulVec_apply, Matrix.row_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun blk _ ↦ ?_
    have hid := (MeasureTheory.mem_gelbrichCovBall_iff.mp (hS blk)).1.dotProduct_mulVec_nonneg
      fun r ↦ v (blk, r)
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum] at hid
    rwa [show ∑ r : Fin q, v (blk, r) * ∑ k : Fin N, ∑ c : Fin q,
          blockDiagCov S (blk, r) (k, c) * v (k, c) =
        ∑ r : Fin q, ∑ c : Fin q, v (blk, r) * (S blk r c * v (blk, c)) from
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum, Finset.sum_eq_single blk
          (fun k _ hk ↦ by simp [blockDiagCov_apply, Ne.symm hk])
          (fun hb ↦ absurd (Finset.mem_univ blk) hb), Finset.mul_sum]
        simp [blockDiagCov_apply]]

theorem continuous_expectedCostL_joint {n m q : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n) :
    Continuous (Function.uncurry (expectedCostL (N := N) A B G Q R P x)) := by
  let Hx := costMatrixHx (m := m) A Q P N
  let Hu := costMatrixHu A B Q R P N; let Hw := costMatrixHw (m := m) A G Q P N
  have heq : Function.uncurry (expectedCostL (N := N) A B G Q R P x) =
      fun p : PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ ↦
        ‖Hx.toEuclideanLin x + Hu.toEuclideanLin.toContinuousLinearMap p.1.2‖ ^ 2 +
          Matrix.trace (((Hu * p.1.1 + Hw)ᵀ * (Hu * p.1.1 + Hw)) * p.2) := by
    ext ⟨θ, bfS⟩; simp only [Function.uncurry_apply_pair, expectedCostL_def]; rfl
  rw [heq]
  have h1 : Continuous (fun p : PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ ↦
      ‖Hx.toEuclideanLin x + Hu.toEuclideanLin.toContinuousLinearMap p.1.2‖ ^ 2) :=
    ((continuous_const.add (Hu.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_snd.comp continuous_fst))).norm).pow 2
  let mulHu : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ →ₗ[ℝ]
      Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ :=
    { toFun := fun M ↦ Hu * M
      map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
  have hM_entry (i : CostOutIdx N n m) (j : Fin N × Fin q) :
      Continuous (fun p : PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ ↦
        (Hu * p.1.1 + Hw) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((mulHu.continuous_of_finiteDimensional.comp (continuous_fst.comp continuous_fst)).add
        continuous_const))
  have hM'_entry (i j : Fin N × Fin q) :
      Continuous (fun p : PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ ↦
        ((Hu * p.1.1 + Hw)ᵀ * (Hu * p.1.1 + Hw)) i j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  have h2 : Continuous (fun p : PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ ↦
      Matrix.trace (((Hu * p.1.1 + Hw)ᵀ * (Hu * p.1.1 + Hw)) * p.2)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
  exact h1.add h2

end RemarkSaddleHelpers

section ExplicitSaddle

variable {n m q : ℕ}
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
  (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
  (W : Set (DistSpace q)) (N : ℕ)

/-- Set of saddle points $(\theta^*, \mathbf{\Sigma}^*) \in \Pi(x) \times \mathbb{B}_d^N$ for
the min-max DRMPC problem `\eqref{eq:dro_L}` (`paper.tex:949-951`). -/
def saddlePointSet (d : AmbiguityParam q) (x : StateSpace n) :
    Set (PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :=
  {p | p.1 ∈ feasiblePolicies A B G Z Xf W N x ∧ p.2 ∈ horizonGelbrichSet N d ∧
    IsSaddlePointOn (feasiblePolicies A B G Z Xf W N x) (horizonGelbrichSet N d)
      (expectedCostL A B G Q R P x) p.1 p.2}

theorem saddlePointSet_def (d : AmbiguityParam q) (x : StateSpace n) :
    saddlePointSet A B G Q R P Z Xf W N d x =
      {p | p.1 ∈ feasiblePolicies A B G Z Xf W N x ∧ p.2 ∈ horizonGelbrichSet N d ∧
        IsSaddlePointOn (feasiblePolicies A B G Z Xf W N x) (horizonGelbrichSet N d)
          (expectedCostL A B G Q R P x) p.1 p.2} := by rfl

end ExplicitSaddle

section ImplicitSaddle

variable {n m q N : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
  {W : Set (DistSpace q)} {U : Set (InputSpace m)}

@[simp, grind =]
theorem mem_saddlePointSet_iff {d : AmbiguityParam q} {x : StateSpace n}
    {p : PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} :
    p ∈ saddlePointSet A B G Q R P Z Xf W N d x ↔
      p.1 ∈ feasiblePolicies A B G Z Xf W N x ∧ p.2 ∈ horizonGelbrichSet N d ∧
        IsSaddlePointOn (feasiblePolicies A B G Z Xf W N x) (horizonGelbrichSet N d)
          (expectedCostL A B G Q R P x) p.1 p.2 := by rfl

/-- **Remark 5.1** (`\label{rem:saddle}`, `paper.tex:949-951`): for every $x \in \mathcal{X}$
and $d = (\varepsilon, \widehat{\Sigma})$ with $\varepsilon \ge 0$ and $\widehat{\Sigma} \succeq 0$
(in particular, for every $d \in \mathcal{D}$), the set of saddle points of $L(x, \cdot, \cdot)$ on
$\Pi(x) \times \mathbb{B}_d^N$ is nonempty and compact. -/
theorem remark_saddle (hreg : DynamicsRegularities U W Z Xf) (_hcost : PosSemidefCost Q R P)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef)
    {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N) :
    (saddlePointSet A B G Q R P Z Xf W N d x).Nonempty ∧
      IsCompact (saddlePointSet A B G Q R P Z Xf W N d x) := by
  let PiX := feasiblePolicies A B G Z Xf W N x; let Bd := horizonGelbrichSet N d
  have hPi_comp := isCompact_feasiblePolicies (N := N) A B G hreg x
  have hPi_conv := convex_feasiblePolicies (N := N) A B G hreg x
  have hB_comp := isCompact_horizonGelbrichSet N hd2
  have hB_conv := convex_horizonGelbrichSet N hd2
  have hqconv : ∀ bfS ∈ Bd, QuasiconvexOn ℝ PiX (fun θ ↦ expectedCostL A B G Q R P x θ bfS) :=
    fun _ hbfS ↦ ((convexOn_expectedCostL_policy A B G Q R P x
      (posSemidef_of_mem_horizonGelbrichSet hbfS)).subset
      (Set.subset_univ _) hPi_conv).quasiconvexOn
  have hqconc : ∀ θ ∈ PiX, QuasiconcaveOn ℝ Bd (fun bfS ↦ expectedCostL A B G Q R P x θ bfS) := by
    intro θ _
    let Hu := costMatrixHu A B Q R P N
    let Ltr : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ →ₗ[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin N × Fin q) ℝ ℝ).comp
        (LinearMap.mulLeft ℝ ((Hu * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ *
          (Hu * θ.1 + costMatrixHw (m := m) A G Q P N)))
    let c₀ := ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x + Hu.toEuclideanLin θ.2‖ ^ 2
    rw [show (fun bfS ↦ expectedCostL A B G Q R P x θ bfS) = fun bfS ↦ Ltr bfS + c₀ by
      ext bfS; simp only [expectedCostL_def, c₀, Ltr, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply]; ring]
    exact ((Ltr.concaveOn hB_conv).add (concaveOn_const c₀ hB_conv)).quasiconcaveOn
  obtain ⟨θ, hθ, bfS, hbfS, hsaddle⟩ :=
    GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
      ((mem_feasibleSet_iff).mp hx) hPi_comp (nonempty_horizonGelbrichSet N hd1 hd2) hB_comp
      (continuous_expectedCostL_joint N A B G Q R P x).continuousOn hqconv hqconc
  refine ⟨⟨(θ, bfS), (mem_saddlePointSet_iff).mpr ⟨hθ, hbfS, hsaddle⟩⟩, ?_⟩
  have heq : saddlePointSet A B G Q R P Z Xf W N d x = (PiX ×ˢ Bd) ∩
      ⋂ θ' ∈ PiX, ⋂ bfS' ∈ Bd,
        {p : PolicyParam N m q × Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ |
          expectedCostL A B G Q R P x p.1 bfS' ≤ expectedCostL A B G Q R P x θ' p.2} := by
    ext ⟨θ₀, bfS₀⟩
    simp only [mem_saddlePointSet_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter,
      Set.mem_ofPred_eq, PiX, Bd]
    exact ⟨fun ⟨h1, h2, hs⟩ ↦ ⟨⟨h1, h2⟩, fun _ hθ' _ hbfS' ↦ hs _ hθ' _ hbfS'⟩,
      fun ⟨⟨h1, h2⟩, hs⟩ ↦ ⟨h1, h2, fun _ hθ' _ hbfS' ↦ hs _ hθ' _ hbfS'⟩⟩
  rw [heq]
  refine (hPi_comp.prod hB_comp).inter_right (isClosed_biInter fun _ _ ↦ isClosed_biInter fun _ _ ↦
    isClosed_le ((continuous_expectedCostL_joint N A B G Q R P x).comp
      (continuous_fst.prodMk continuous_const))
      ((continuous_expectedCostL_joint N A B G Q R P x).comp
        (continuous_const.prodMk continuous_snd)))

end ImplicitSaddle

end Papers.arxiv_2309_12758
