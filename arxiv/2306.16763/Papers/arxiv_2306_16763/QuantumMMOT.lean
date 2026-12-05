module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.EntropyResidual

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Strongly Correlated Quantum Physics MMOT Quadratic Objective

Formalization of the discretized strongly correlated electron system multi-marginal optimal
transport (MMOT) quadratic optimization problem over transport polytopes, its exact block gradient,
Fréchet differentiability on `BlockEuclidean`, and explicit block Lipschitz smoothness
(`HasBlockLipschitzGrad`).

## Main declarations

* `mmotObj`: quadratic MMOT objective
  `∑ i, ⟨Y_i, C + β Λ⁻¹⟩ + ∑_{i < j} ⟨Y_i, Λ⁻¹ Y_j C + β Λ⁻² Y_j⟩`.
* `mmotGrad`: exact block gradient
  `C + β Λ⁻¹ + ∑_{j > i} (Λ⁻¹ Y_j C + β Λ⁻² Y_j) + ∑_{j < i} (Λ⁻¹ Y_j Cᵀ + β Λ⁻² Y_j)`.
* `hasFDerivAt_mmotObj`: genuine Fréchet differentiability on `BlockEuclidean` with gradient
  `mmotGrad`.
* `hasBlockLipschitzGrad_mmotObj`: block Lipschitz smoothness with explicit Lipschitz constant
  `L = √N * (‖Λ⁻¹‖_∞ * ‖C‖_F + |β| * ‖Λ⁻²‖_∞)`.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):

* Section 5.1: `mmotObj`, `mmotGrad`, `hasFDerivAt_mmotObj`,
  `hasBlockLipschitzGrad_mmotObj`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2306_16763

section QuantumMMOT

/-- Strongly correlated quantum physics MMOT quadratic objective:
`f(Y) = ∑ i, ⟨Y_i, C + β Λ⁻¹⟩ + ∑_{i < j} ⟨Y_i, Λ⁻¹ Y_j C + β Λ⁻² Y_j⟩`, where `Λ = Diag ρ`. -/
noncomputable def mmotObj {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ) (β : ℝ)
    (Y : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) : ℝ :=
  let Λinv : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ (ρ k)⁻¹)
  let Λinv2 : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2)
  (∑ i : Fin N, matInner (Y i) (C + β • Λinv)) +
    ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
      matInner (Y i) (Λinv * Y j * C + β • (Λinv2 * Y j))

theorem mmotObj_def {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ) (β : ℝ)
    (Y : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    mmotObj C ρ β Y =
      (∑ i : Fin N, matInner (Y i) (C + β • Matrix.diagonal (fun k ↦ (ρ k)⁻¹))) +
        ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          matInner (Y i) (Matrix.diagonal (fun k ↦ (ρ k)⁻¹) * Y j * C +
            β • (Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2) * Y j)) := rfl

private lemma matInner_mul_right_adj {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin m) (Fin p) ℝ) :
    matInner D (A * B) = matInner (D * Bᵀ) A := by
  simp only [matInner_def, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma matInner_diagonal_symm {K : ℕ} (d : Fin K → ℝ)
    (A B : Matrix (Fin K) (Fin K) ℝ) :
    matInner A (Matrix.diagonal d * B) = matInner (Matrix.diagonal d * A) B := by
  simp only [matInner_def, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact block gradient `∇_i f(Y)` of `mmotObj`:
`C + β Λ⁻¹ + ∑_{j > i} (Λ⁻¹ Y_j C + β Λ⁻² Y_j) + ∑_{j < i} (Λ⁻¹ Y_j Cᵀ + β Λ⁻² Y_j)`. -/
noncomputable def mmotGrad {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ) (β : ℝ)
    (i : Fin N) (Y : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    Matrix (Fin K) (Fin K) ℝ :=
  let Λinv : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ (ρ k)⁻¹)
  let Λinv2 : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2)
  (C + β • Λinv) +
    (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
      (Λinv * Y j * C + β • (Λinv2 * Y j))) +
    (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
      (Λinv * Y j * Cᵀ + β • (Λinv2 * Y j)))

theorem mmotGrad_def {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ) (β : ℝ)
    (i : Fin N) (Y : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    mmotGrad C ρ β i Y =
      (C + β • Matrix.diagonal (fun k ↦ (ρ k)⁻¹)) +
        (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          (Matrix.diagonal (fun k ↦ (ρ k)⁻¹) * Y j * C +
            β • (Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2) * Y j))) +
        (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
          (Matrix.diagonal (fun k ↦ (ρ k)⁻¹) * Y j * Cᵀ +
            β • (Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2) * Y j))) := rfl

private lemma mmotObj_expand_add {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ) (β : ℝ)
    (Y H : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    mmotObj C ρ β (Y + H) - mmotObj C ρ β Y -
        blockInner (fun i ↦ mmotGrad C ρ β i Y) H =
      ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        matInner (H i) (Matrix.diagonal (fun k ↦ (ρ k)⁻¹) * H j * C +
          β • (Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2) * H j)) := by
  let Λinv := Matrix.diagonal (fun k : Fin K ↦ (ρ k)⁻¹)
  let Λinv2 := Matrix.diagonal (fun k : Fin K ↦ ((ρ k)⁻¹) ^ 2)
  let Q (A B : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
    matInner A (Λinv * B * C + β • (Λinv2 * B))
  have hQ_add_left : ∀ A₁ A₂ B, Q (A₁ + A₂) B = Q A₁ B + Q A₂ B := fun _ _ _ ↦
    matInner_add_left _ _ _
  have hQ_add_right : ∀ A B₁ B₂, Q A (B₁ + B₂) = Q A B₁ + Q A B₂ := fun A B₁ B₂ ↦ by
    dsimp only [Q]
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, matInner_add_right]
    ring
  have hQ_adj : ∀ A B, Q A B = matInner (Λinv * A * Cᵀ + β • (Λinv2 * A)) B := fun A B ↦ by
    dsimp only [Q]
    rw [matInner_add_right, matInner_smul_right, matInner_add_left, matInner_smul_left]
    have h1 : matInner A (Λinv * B * C) = matInner (Λinv * A * Cᵀ) B := by
      rw [matInner_mul_right_adj (Λinv * B) C A]
      calc matInner (A * Cᵀ) (Λinv * B)
          = matInner (Λinv * (A * Cᵀ)) B := matInner_diagonal_symm _ (A * Cᵀ) B
        _ = matInner (Λinv * A * Cᵀ) B := by rw [Matrix.mul_assoc]
    have h2 : matInner A (Λinv2 * B) = matInner (Λinv2 * A) B := matInner_diagonal_symm _ A B
    rw [h1, h2]
  have hlin :
      ∑ i : Fin N, matInner ((Y + H) i) (C + β • Λinv) -
        ∑ i : Fin N, matInner (Y i) (C + β • Λinv) =
      ∑ i : Fin N, matInner (C + β • Λinv) (H i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, matInner_add_left, matInner_comm (C + β • Λinv)]
    ring
  have hquad :
      (∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q ((Y + H) i) ((Y + H) j)) -
        (∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q (Y i) (Y j)) =
      (∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q (H i) (Y j)) +
        (∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q (Y i) (H j)) +
        (∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q (H i) (H j)) := by
    simp only [Pi.add_apply, hQ_add_left, hQ_add_right, Finset.sum_add_distrib]
    ring
  have hswap1 :
      ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q (H i) (Y j) =
      ∑ i : Fin N, matInner (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        (Λinv * Y j * C + β • (Λinv2 * Y j))) (H i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    induction (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j)
        using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, matInner_add_left, ih]
      dsimp only [Q]
      rw [matInner_comm (H i) (Λinv * Y a * C + β • (Λinv2 * Y a))]
  have hswap2 :
      ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q (Y i) (H j) =
      ∑ j : Fin N, matInner (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i : Fin N ↦ i < j),
        (Λinv * Y i * Cᵀ + β • (Λinv2 * Y i))) (H j) := by
    have hsplit :
        ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
          Q (Y i) (H j) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then Q (Y i) (H j) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    induction (Finset.univ : Finset (Fin N)).filter (fun i : Fin N ↦ i < j)
        using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, matInner_add_left, ih, hQ_adj]
  have hgrad : blockInner (fun i ↦ mmotGrad C ρ β i Y) H =
      (∑ i : Fin N, matInner (C + β • Λinv) (H i)) +
      (∑ i : Fin N, matInner (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        (Λinv * Y j * C + β • (Λinv2 * Y j))) (H i)) +
      (∑ i : Fin N, matInner (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
        (Λinv * Y j * Cᵀ + β • (Λinv2 * Y j))) (H i)) := by
    rw [blockInner_def]
    simp only [mmotGrad_def, matInner_add_left, Finset.sum_add_distrib]
    rfl
  rw [mmotObj_def, mmotObj_def]
  change (∑ i : Fin N, matInner ((Y + H) i) (C + β • Λinv) +
      ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        Q ((Y + H) i) ((Y + H) j)) -
      (∑ i : Fin N, matInner (Y i) (C + β • Λinv) +
      ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        Q (Y i) (Y j)) -
      blockInner (fun i ↦ mmotGrad C ρ β i Y) H =
      ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        Q (H i) (H j)
  linarith [hlin, hquad, hgrad, hswap1, hswap2]

private lemma mmot_term_matNorm_le {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ)
    (β : ℝ) (Mmat : Matrix (Fin K) (Fin K) ℝ) :
    let Λinv := Matrix.diagonal (fun k : Fin K ↦ (ρ k)⁻¹)
    let Λinv2 := Matrix.diagonal (fun k : Fin K ↦ ((ρ k)⁻¹) ^ 2)
    let M : ℝ := ‖fun k ↦ (ρ k)⁻¹‖ * matNorm C + |β| * ‖fun k ↦ ((ρ k)⁻¹) ^ 2‖
    matNorm (Λinv * Mmat * C + β • (Λinv2 * Mmat)) ≤ M * matNorm Mmat := by
  intro Λinv Λinv2 M
  have h1 : matNorm (Λinv * Mmat * C) ≤ ‖fun k ↦ (ρ k)⁻¹‖ * matNorm C * matNorm Mmat :=
    calc matNorm (Λinv * Mmat * C)
        ≤ matNorm (Λinv * Mmat) * matNorm C := matNorm_mul_le _ _
      _ ≤ (‖fun k ↦ (ρ k)⁻¹‖ * matNorm Mmat) * matNorm C :=
          mul_le_mul_of_nonneg_right (matNorm_diagonal_mul_le _ _) (matNorm_nonneg _)
      _ = ‖fun k ↦ (ρ k)⁻¹‖ * matNorm C * matNorm Mmat := by ring
  have h2 : matNorm (β • (Λinv2 * Mmat)) ≤
      |β| * ‖fun k ↦ ((ρ k)⁻¹) ^ 2‖ * matNorm Mmat :=
    calc matNorm (β • (Λinv2 * Mmat))
        = |β| * matNorm (Λinv2 * Mmat) := matNorm_smul _ _
      _ ≤ |β| * (‖fun k ↦ ((ρ k)⁻¹) ^ 2‖ * matNorm Mmat) :=
          mul_le_mul_of_nonneg_left (matNorm_diagonal_mul_le _ _) (abs_nonneg _)
      _ = |β| * ‖fun k ↦ ((ρ k)⁻¹) ^ 2‖ * matNorm Mmat := by ring
  have htri := matNorm_add_le (Λinv * Mmat * C) (β • (Λinv2 * Mmat))
  dsimp only [M]
  linarith

private lemma mmot_isLittleO_remainder {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ)
    (β : ℝ) (Y : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    (fun h : BlockEuclidean (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K) ↦
        (mmotObj C ρ β ∘
          (blockEquivEuclidean (m := fun _ : Fin N ↦ K) (n := fun _ : Fin N ↦ K)).symm)
          (blockEquivEuclidean Y + h) -
        (mmotObj C ρ β ∘
          (blockEquivEuclidean (m := fun _ : Fin N ↦ K) (n := fun _ : Fin N ↦ K)).symm)
          (blockEquivEuclidean Y) -
        (innerSL ℝ (blockEquivEuclidean (fun i ↦ mmotGrad C ρ β i Y))) h) =o[𝓝 0] id := by
  let m : Fin N → ℕ := fun _ ↦ K
  let n : Fin N → ℕ := fun _ ↦ K
  let Λinv : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ (ρ k)⁻¹)
  let Λinv2 : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2)
  let M : ℝ := ‖fun k ↦ (ρ k)⁻¹‖ * matNorm C + |β| * ‖fun k ↦ ((ρ k)⁻¹) ^ 2‖
  have hM_nn : 0 ≤ M := add_nonneg (mul_nonneg (norm_nonneg _) (matNorm_nonneg _))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hbound : ∀ h : BlockEuclidean m n,
      ‖(mmotObj C ρ β ∘ (blockEquivEuclidean (m := m) (n := n)).symm)
          (blockEquivEuclidean Y + h) -
        (mmotObj C ρ β ∘ (blockEquivEuclidean (m := m) (n := n)).symm)
          (blockEquivEuclidean Y) -
        (innerSL ℝ (blockEquivEuclidean (fun i ↦ mmotGrad C ρ β i Y))) h‖ ≤
      (N : ℝ) * M * ‖h‖ ^ 2 := by
    intro h
    let H : BlockMatrix m n := blockEquivEuclidean.symm h
    have hH_eq : blockEquivEuclidean H = h := blockEquivEuclidean.apply_symm_apply h
    have hYH : blockEquivEuclidean.symm (blockEquivEuclidean Y + h) = Y + H := by
      rw [← hH_eq, ← map_add, blockEquivEuclidean.symm_apply_apply]
    have hlin : (innerSL ℝ (blockEquivEuclidean (fun i ↦ mmotGrad C ρ β i Y))) h =
        blockInner (fun i ↦ mmotGrad C ρ β i Y) H := by
      rw [innerSL_apply_apply, ← hH_eq, inner_blockEquivEuclidean]
    rw [Function.comp_apply, hYH, Function.comp_apply, blockEquivEuclidean.symm_apply_apply,
      hlin, mmotObj_expand_add, Real.norm_eq_abs]
    have hterm : ∀ i j : Fin N,
        |matInner (H i) (Λinv * H j * C + β • (Λinv2 * H j))| ≤
          M * (matNorm (H i) * matNorm (H j)) := fun i j ↦ by
      have hnorm := mmot_term_matNorm_le C ρ β (H j)
      calc |matInner (H i) (Λinv * H j * C + β • (Λinv2 * H j))|
          ≤ matNorm (H i) * matNorm (Λinv * H j * C + β • (Λinv2 * H j)) :=
            abs_matInner_le_matNorm_mul _ _
        _ ≤ matNorm (H i) * (M * matNorm (H j)) :=
            mul_le_mul_of_nonneg_left hnorm (matNorm_nonneg _)
        _ = M * (matNorm (H i) * matNorm (H j)) := by ring
    calc |∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
            matInner (H i) (Λinv * H j * C + β • (Λinv2 * H j))|
        ≤ ∑ i : Fin N,
            |∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
              matInner (H i) (Λinv * H j * C + β • (Λinv2 * H j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
            |matInner (H i) (Λinv * H j * C + β • (Λinv2 * H j))| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
            M * (matNorm (H i) * matNorm (H j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, M * (matNorm (H i) * matNorm (H j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun j _ _ ↦
            mul_nonneg hM_nn (mul_nonneg (matNorm_nonneg _) (matNorm_nonneg _))
      _ = M * (∑ i : Fin N, matNorm (H i)) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ M * (Real.sqrt N * blockNorm H) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _)
            (sum_matNorm_le_sqrt_mul_blockNorm H) 2) hM_nn
      _ = (N : ℝ) * M * ‖h‖ ^ 2 := by
          have hnormH : blockNorm H = ‖h‖ := by rw [← norm_blockEquivEuclidean H, hH_eq]
          rw [hnormH, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : BlockEuclidean m n)
    (show (0 : ℝ) < c / (N * M + 1) by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have h1 : (N : ℝ) * M * ‖h‖ ≤ ((N : ℝ) * M + 1) * ‖h‖ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  have h2 : ((N : ℝ) * M + 1) * ‖h‖ < ((N : ℝ) * M + 1) * (c / ((N : ℝ) * M + 1)) :=
    mul_lt_mul_of_pos_left hh (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at h2
  have hle_c : (N : ℝ) * M * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    calc (N : ℝ) * M * ‖h‖ ^ 2
        = ((N : ℝ) * M * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (h1.trans h2.le) (norm_nonneg _)
  simpa only [id_eq] using (hbound h).trans hle_c

/-- Fréchet differentiability of `mmotObj` on `BlockEuclidean` with exact gradient `mmotGrad`. -/
theorem hasFDerivAt_mmotObj {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ) (β : ℝ)
    (Y : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    HasFDerivAt (mmotObj C ρ β ∘
        (blockEquivEuclidean (m := fun _ : Fin N ↦ K) (n := fun _ : Fin N ↦ K)).symm)
      (innerSL ℝ (blockEquivEuclidean (fun i ↦ mmotGrad C ρ β i Y)))
      (blockEquivEuclidean Y) :=
  (hasFDerivAt_iff_isLittleO_nhds_zero).2 (mmot_isLittleO_remainder C ρ β Y)

private lemma mmotGrad_sub_eq {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ)
    (β : ℝ) (i : Fin N) (Y Y' : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    let Λinv := Matrix.diagonal (fun k : Fin K ↦ (ρ k)⁻¹)
    let Λinv2 := Matrix.diagonal (fun k : Fin K ↦ ((ρ k)⁻¹) ^ 2)
    mmotGrad C ρ β i Y - mmotGrad C ρ β i Y' =
      (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        (Λinv * (Y j - Y' j) * C + β • (Λinv2 * (Y j - Y' j)))) +
      (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
        (Λinv * (Y j - Y' j) * Cᵀ + β • (Λinv2 * (Y j - Y' j)))) := by
  intro Λinv Λinv2
  simp only [mmotGrad_def]
  rw [add_sub_add_comm, add_sub_add_comm, sub_self, zero_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel

private lemma sum_matNorm_le {ι : Type*} {p q : ℕ} (s : Finset ι)
    (g : ι → Matrix (Fin p) (Fin q) ℝ) :
    matNorm (∑ x ∈ s, g x) ≤ ∑ x ∈ s, matNorm (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matNorm_add_le _ _).trans (add_le_add_right ih (matNorm (g a)))

private lemma mmotGrad_sub_matNorm_le {N K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ)
    (β : ℝ) (i : Fin N) (Y Y' : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)) :
    let M : ℝ := ‖fun k ↦ (ρ k)⁻¹‖ * matNorm C + |β| * ‖fun k ↦ ((ρ k)⁻¹) ^ 2‖
    matNorm (mmotGrad C ρ β i Y - mmotGrad C ρ β i Y') ≤
      Real.sqrt N * M * blockNorm (Y - Y') := by
  intro M
  let Λinv : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ (ρ k)⁻¹)
  let Λinv2 : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2)
  have hM_nn : 0 ≤ M := add_nonneg (mul_nonneg (norm_nonneg _) (matNorm_nonneg _))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hterm_lt : ∀ j : Fin N,
      matNorm (Λinv * (Y j - Y' j) * Cᵀ + β • (Λinv2 * (Y j - Y' j))) ≤
        M * matNorm (Y j - Y' j) := fun j ↦ by
    have h := mmot_term_matNorm_le Cᵀ ρ β (Y j - Y' j)
    rwa [matNorm_transpose] at h
  have hdisj : Disjoint ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j))
      ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact (lt_asymm hj1) hj2
  have hsum1 : matNorm (mmotGrad C ρ β i Y - mmotGrad C ρ β i Y') ≤
      matNorm (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        (Λinv * (Y j - Y' j) * C + β • (Λinv2 * (Y j - Y' j)))) +
      matNorm (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
        (Λinv * (Y j - Y' j) * Cᵀ + β • (Λinv2 * (Y j - Y' j)))) := by
    rw [mmotGrad_sub_eq]; exact matNorm_add_le _ _
  have hsum2 :
      matNorm (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        (Λinv * (Y j - Y' j) * C + β • (Λinv2 * (Y j - Y' j)))) +
      matNorm (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
        (Λinv * (Y j - Y' j) * Cᵀ + β • (Λinv2 * (Y j - Y' j)))) ≤
      (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        M * matNorm (Y j - Y' j)) +
      ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
        M * matNorm (Y j - Y' j) :=
    add_le_add
      ((sum_matNorm_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ mmot_term_matNorm_le C ρ β (Y j - Y' j)))
      ((sum_matNorm_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ hterm_lt j))
  have hsum3 :
      (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j),
        M * matNorm (Y j - Y' j)) +
      ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i),
        M * matNorm (Y j - Y' j) ≤ M * (Real.sqrt N * blockNorm (Y - Y')) := by
    rw [← Finset.sum_union hdisj]
    calc ∑ j ∈ ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ i < j)) ∪
          ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j < i)),
          M * matNorm (Y j - Y' j)
        ≤ ∑ j : Fin N, M * matNorm (Y j - Y' j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            mul_nonneg hM_nn (matNorm_nonneg _)
      _ = M * ∑ j : Fin N, matNorm ((Y - Y') j) := by rw [← Finset.mul_sum]; rfl
      _ ≤ M * (Real.sqrt N * blockNorm (Y - Y')) :=
          mul_le_mul_of_nonneg_left (sum_matNorm_le_sqrt_mul_blockNorm (Y - Y')) hM_nn
  calc matNorm (mmotGrad C ρ β i Y - mmotGrad C ρ β i Y')
      ≤ _ := hsum1
    _ ≤ _ := hsum2
    _ ≤ M * (Real.sqrt N * blockNorm (Y - Y')) := hsum3
    _ = Real.sqrt N * M * blockNorm (Y - Y') := by ring

/-- **Block Lipschitz smoothness of the MMOT objective**: for any cost matrix
`C : Matrix (Fin K) (Fin K) ℝ`, marginal `ρ : Fin K → ℝ`, penalty `β : ℝ`, and arbitrary
transport marginals `a, b`, `mmotObj C ρ β` satisfies `HasBlockLipschitzGrad` with explicit
Lipschitz constant `L = √N * (‖Λ⁻¹‖ * ‖C‖_F + |β| * ‖Λ⁻²‖)`. -/
theorem hasBlockLipschitzGrad_mmotObj {N K : ℕ} (a b : Fin N → Fin K → ℝ)
    (C : Matrix (Fin K) (Fin K) ℝ) (ρ : Fin K → ℝ) (β : ℝ) :
    let L : ℝ := Real.sqrt N * (‖fun k ↦ (ρ k)⁻¹‖ * matNorm C + |β| * ‖fun k ↦ ((ρ k)⁻¹) ^ 2‖)
    HasBlockLipschitzGrad a b L (mmotObj C ρ β) (mmotGrad C ρ β) := by
  refine hasBlockLipschitzGrad_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
    (mul_nonneg (norm_nonneg _) (matNorm_nonneg _))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))),
    fun Y _ ↦ hasFDerivAt_mmotObj C ρ β Y,
    fun i Y _ Y' _ ↦ mmotGrad_sub_matNorm_le C ρ β i Y Y'⟩

end QuantumMMOT

end Papers.arxiv_2306_16763
