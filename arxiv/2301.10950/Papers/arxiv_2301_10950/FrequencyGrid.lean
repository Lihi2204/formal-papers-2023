module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ish Kumar Jain, Rohith Reddy Vennam, Raghav
   Subbaraman, Dinesh Bharadia, "mmFlexible: Flexible Directional Frequency Multiplexing for
   Multi-user mmWave Networks", arXiv:2301.10950 (v1), https://arxiv.org/abs/2301.10950v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# Symmetric Discrete Frequency-Grid Normal Equations for Two-Beam Synthesis

This module formalizes the concrete $(2H + 1) \times 2$ discrete frequency-grid design matrix $A$,
exact Gram matrix $A^T A$ and its inverse $(A^T A)^{-1}$, the normal-equation solution
$x = (A^T A)^{-1} A^T b$, discrete least-squares optimality, and the $M = 2H \to \infty$ limit
derivation of the symmetric two-beam phase and delay formulas from Appendix A.1 (`th:2beamcase`)
of `arXiv:2301.10950v1`.

## Main declarations

* `Papers.arxiv_2301_10950.freqGridCoord`, `Papers.arxiv_2301_10950.sum_fin_freqGridCoord`:
  signed subcarrier coordinates $m_i = i - H \in \{-H, \dots, H\}$ and summation bijection.
* `Papers.arxiv_2301_10950.freqGridMatrix`, `Papers.arxiv_2301_10950.freqGridGram`,
  `Papers.arxiv_2301_10950.freqGridNormalInv`,
  `Papers.arxiv_2301_10950.freqGridMatrix_transpose_mul_self`,
  `Papers.arxiv_2301_10950.freqGridMatrix_gram_inv_eq`: concrete $(2H + 1) \times 2$ design
  matrix $A$, exact diagonal Gram matrix $A^T A$, and exact inverse $(A^T A)^{-1}$ for $H > 0$.
* `Papers.arxiv_2301_10950.twoBeamTargetVec`, `Papers.arxiv_2301_10950.twoBeamNormalSol`,
  `Papers.arxiv_2301_10950.twoBeamNormalSol_zero`,
  `Papers.arxiv_2301_10950.twoBeamNormalSol_one`,
  `Papers.arxiv_2301_10950.twoBeamDiscreteLeastSquares_decomp`,
  `Papers.arxiv_2301_10950.tendsto_twoBeamNormalSol_zero`,
  `Papers.arxiv_2301_10950.twoBeamNormalSol_delay_eq`: discrete two-beam target vector $b$,
  normal-equation solution $x = (A^T A)^{-1} A^T b$, exact least-squares decomposition, and
  asymptotic limit $\lim_{H \to \infty} x[1] = k\pi$ with exact delay identity.

## Source correspondence

* `th:2beamcase` proof (`eq:x_def`, `eq:phase2sol`, `eq:del2sol`, `9_appendix.tex:136-335`):
  `freqGridCoord`, `freqGridMatrix`, `freqGridMatrix_transpose_mul_self`,
  `freqGridMatrix_gram_inv_eq`, `twoBeamTargetVec`, `twoBeamNormalSol`, `twoBeamNormalSol_zero`,
  `twoBeamNormalSol_one`, `twoBeamDiscreteLeastSquares_decomp`, `tendsto_twoBeamNormalSol_zero`,
  `twoBeamNormalSol_delay_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10950

open scoped BigOperators Matrix

/-! ### Discrete Frequency-Grid Matrix $A$, Normal Equations $x = (A^T A)^{-1} A^T b$, and Limit -/

/-- Signed frequency bin coordinate $m_i = i - H \in \{-H, \dots, H\}$ for grid index
$i \in \mathrm{Fin}(2H + 1)$ ($M = 2H$). -/
def freqGridCoord (H : ℕ) (i : Fin (2 * H + 1)) : ℤ :=
  (i : ℤ) - (H : ℤ)

theorem freqGridCoord_def (H : ℕ) (i : Fin (2 * H + 1)) :
    freqGridCoord H i = (i : ℤ) - (H : ℤ) :=
  rfl

/-- Bijection transporting sums over `Fin (2 * H + 1)` via `freqGridCoord H` to sums over the
symmetric integer interval $[-H, H]$. -/
theorem sum_fin_freqGridCoord (H : ℕ) (g : ℤ → ℝ) :
    (∑ i : Fin (2 * H + 1), g (freqGridCoord H i)) =
      ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), g m := by
  refine Finset.sum_bij (fun (i : Fin (2 * H + 1)) _ ↦ freqGridCoord H i) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_Icc, freqGridCoord]
    omega
  · intro i₁ _ i₂ _ h
    simp only [freqGridCoord] at h
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨⟨(m + (H : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [freqGridCoord]
    omega
  · intro _ _
    rfl

private theorem sum_Icc_neg_succ (H : ℕ) (f : ℤ → ℝ) :
    (∑ m ∈ Finset.Icc (-((H : ℤ) + 1)) ((H : ℤ) + 1), f m) =
      f (-((H : ℤ) + 1)) + (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f m) + f ((H : ℤ) + 1) := by
  have h1 : -((H : ℤ) + 1) ≤ (H : ℤ) + 1 := by omega
  rw [← Finset.insert_Icc_right_eq_Icc_add_one h1, Finset.sum_insert (by simp)]
  have h2 : -((H : ℤ) + 1) ≤ (H : ℤ) := by omega
  rw [← Finset.insert_Icc_add_one_left_eq_Icc h2, Finset.sum_insert (by simp)]
  have hleft : -((H : ℤ) + 1) + 1 = -(H : ℤ) := by omega
  rw [hleft]
  ring

private theorem sum_Icc_neg_to_pos_one (H : ℕ) :
    (∑ _m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (1 : ℝ)) = 2 * (H : ℝ) + 1 := by
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have htoNat : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
  rw [htoNat]
  push_cast
  ring

private theorem sum_Icc_neg_to_pos_id (H : ℕ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (m : ℝ)) = 0 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.cast_succ, sum_Icc_neg_succ, ih]
    push_cast
    ring

private theorem sum_Icc_neg_to_pos_sq (H : ℕ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (m : ℝ) ^ 2) =
      (2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2) / 12 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.cast_succ, sum_Icc_neg_succ, ih]
    push_cast
    ring

/-- Discrete frequency-grid design matrix $A \in \mathbb{R}^{(2H+1) \times 2}$ with row $i$ equal to
$[1, m_i]$ for $m_i = i - H \in \{-H, \dots, H\}$ ($M = 2H$). -/
def freqGridMatrix (H : ℕ) : Matrix (Fin (2 * H + 1)) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else (freqGridCoord H i : ℝ)

@[simp]
theorem freqGridMatrix_apply (H : ℕ) (i : Fin (2 * H + 1)) (j : Fin 2) :
    freqGridMatrix H i j = if j = 0 then 1 else (freqGridCoord H i : ℝ) :=
  rfl

/-- Explicit diagonal Gram matrix
$A^T A = \mathrm{diag}\left(M + 1, \frac{M(M+1)(M+2)}{12}\right)$ for $M = 2H$. -/
noncomputable def freqGridGram (H : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 * (H : ℝ) + 1
    else if i = 1 ∧ j = 1 then (2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2) / 12
    else 0

/-- Explicit diagonal inverse
$(A^T A)^{-1} = \mathrm{diag}\left(\frac{1}{M + 1}, \frac{12}{M(M+1)(M+2)}\right)$ for $M = 2H$. -/
noncomputable def freqGridNormalInv (H : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / (2 * (H : ℝ) + 1)
    else if i = 1 ∧ j = 1 then 12 / ((2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2))
    else 0

@[simp]
theorem freqGridNormalInv_apply (H : ℕ) (i j : Fin 2) :
    freqGridNormalInv H i j =
      if i = 0 ∧ j = 0 then 1 / (2 * (H : ℝ) + 1)
      else if i = 1 ∧ j = 1 then 12 / ((2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2))
      else 0 :=
  rfl

/-- Exact computation of the $2 \times 2$ Gram matrix $A^T A$ on the symmetric grid
$m \in \{-H, \dots, H\}$ ($M = 2H$). -/
theorem freqGridMatrix_transpose_mul_self (H : ℕ) :
    (freqGridMatrix H)ᵀ * freqGridMatrix H = freqGridGram H := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (∑ _ : Fin (2 * H + 1), (1 : ℝ) * 1) = 2 * (H : ℝ) + 1
    simp only [mul_one]
    exact (sum_fin_freqGridCoord H (fun _ ↦ (1 : ℝ))).trans (sum_Icc_neg_to_pos_one H)
  · change (∑ x : Fin (2 * H + 1), (1 : ℝ) * (freqGridCoord H x : ℝ)) = 0
    simp only [one_mul]
    exact (sum_fin_freqGridCoord H (fun m ↦ (m : ℝ))).trans (sum_Icc_neg_to_pos_id H)
  · change (∑ x : Fin (2 * H + 1), (freqGridCoord H x : ℝ) * 1) = 0
    simp only [mul_one]
    exact (sum_fin_freqGridCoord H (fun m ↦ (m : ℝ))).trans (sum_Icc_neg_to_pos_id H)
  · change (∑ x : Fin (2 * H + 1), (freqGridCoord H x : ℝ) * (freqGridCoord H x : ℝ)) =
      (2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2) / 12
    have hsq : (∑ x : Fin (2 * H + 1), (freqGridCoord H x : ℝ) * (freqGridCoord H x : ℝ)) =
        ∑ x : Fin (2 * H + 1), (freqGridCoord H x : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsq]
    exact (sum_fin_freqGridCoord H (fun m ↦ (m : ℝ) ^ 2)).trans (sum_Icc_neg_to_pos_sq H)

/-- Exact inverse of the $2 \times 2$ Gram matrix $(A^T A)^{-1}$ for any $H > 0$. -/
theorem freqGridMatrix_gram_inv_eq {H : ℕ} (hH : 0 < H) :
    ((freqGridMatrix H)ᵀ * freqGridMatrix H)⁻¹ = freqGridNormalInv H := by
  rw [freqGridMatrix_transpose_mul_self]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  have hH' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have h1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (H : ℝ) + 2) ≠ 0 := by positivity
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    change 1 / (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 1) + 0 * 0 = 1
    field_simp [h1]
    ring
  · simp [Matrix.mul_apply, freqGridNormalInv, freqGridGram]
  · simp [Matrix.mul_apply, freqGridNormalInv, freqGridGram]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    change 0 * 0 + 12 / ((2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2)) *
        ((2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2) / 12) = 1
    field_simp [hH', h1, h2]
    ring

/-- Discrete target phase vector $b \in \mathbb{R}^{2H+1}$ for the symmetric two-beam problem on
$m \in \{-H, \dots, H\}$ ($M = 2H$), taking value $2\pi k - \phi$ on the $M/2$ negative subcarriers
$m < 0$ and $\phi$ on the $M/2 + 1$ non-negative subcarriers $m \ge 0$. -/
noncomputable def twoBeamTargetVec (H : ℕ) (ϕ : ℝ) (k : ℤ) : Fin (2 * H + 1) → ℝ :=
  fun i ↦ if freqGridCoord H i < 0 then (k : ℝ) * (2 * Real.pi) - ϕ else ϕ

theorem twoBeamTargetVec_def (H : ℕ) (ϕ : ℝ) (k : ℤ) (i : Fin (2 * H + 1)) :
    twoBeamTargetVec H ϕ k i =
      if freqGridCoord H i < 0 then (k : ℝ) * (2 * Real.pi) - ϕ else ϕ :=
  rfl

private theorem sum_Icc_twoBeamTarget (H : ℕ) (ϕ : ℝ) (k : ℤ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        if m < 0 then (k : ℝ) * (2 * Real.pi) - ϕ else ϕ) =
      ϕ + (k : ℝ) * (2 * (H : ℝ)) * Real.pi := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.cast_succ, sum_Icc_neg_succ, ih]
    have hneg : -((H : ℤ) + 1) < 0 := by omega
    have hpos : ¬ ((H : ℤ) + 1 < 0) := by omega
    simp only [hneg, hpos, ↓reduceIte]
    push_cast
    ring

private theorem sum_Icc_mul_twoBeamTarget (H : ℕ) (ϕ : ℝ) (k : ℤ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (m : ℝ) * (if m < 0 then (k : ℝ) * (2 * Real.pi) - ϕ else ϕ)) =
      (ϕ - (k : ℝ) * Real.pi) * ((2 * (H : ℝ)) * (2 * (H : ℝ) + 2) / 4) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.cast_succ, sum_Icc_neg_succ, ih]
    have hneg : -((H : ℤ) + 1) < 0 := by omega
    have hpos : ¬ ((H : ℤ) + 1 < 0) := by omega
    simp only [hneg, hpos, ↓reduceIte]
    push_cast
    ring

/-- First component $(A^T b)_0 = \phi + k M \pi$ ($M = 2H$) of the two-beam normal equations. -/
theorem freqGridMatrix_transpose_mulVec_twoBeamTarget_zero (H : ℕ) (ϕ : ℝ) (k : ℤ) :
    ((freqGridMatrix H)ᵀ *ᵥ twoBeamTargetVec H ϕ k) 0 =
      ϕ + (k : ℝ) * (2 * (H : ℝ)) * Real.pi := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, freqGridMatrix_apply,
    ↓reduceIte, one_mul, twoBeamTargetVec_def]
  exact (sum_fin_freqGridCoord H
    (fun m ↦ if m < 0 then (k : ℝ) * (2 * Real.pi) - ϕ else ϕ)).trans
      (sum_Icc_twoBeamTarget H ϕ k)

/-- Second component $(A^T b)_1 = (\phi - k\pi)\frac{M(M+2)}{4}$ ($M = 2H$) of the two-beam normal
equations. -/
theorem freqGridMatrix_transpose_mulVec_twoBeamTarget_one (H : ℕ) (ϕ : ℝ) (k : ℤ) :
    ((freqGridMatrix H)ᵀ *ᵥ twoBeamTargetVec H ϕ k) 1 =
      (ϕ - (k : ℝ) * Real.pi) * ((2 * (H : ℝ)) * (2 * (H : ℝ) + 2) / 4) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, freqGridMatrix_apply,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, twoBeamTargetVec_def]
  exact (sum_fin_freqGridCoord H
    (fun m ↦ (m : ℝ) * (if m < 0 then (k : ℝ) * (2 * Real.pi) - ϕ else ϕ))).trans
      (sum_Icc_mul_twoBeamTarget H ϕ k)

/-- Normal-equation solution $x = (A^T A)^{-1} A^T b \in \mathbb{R}^2$ for the symmetric two-beam
discrete system on $m \in \{-H, \dots, H\}$ ($M = 2H$). -/
noncomputable def twoBeamNormalSol (H : ℕ) (ϕ : ℝ) (k : ℤ) : Fin 2 → ℝ :=
  ((freqGridMatrix H)ᵀ * freqGridMatrix H)⁻¹ *ᵥ ((freqGridMatrix H)ᵀ *ᵥ twoBeamTargetVec H ϕ k)

/-- Exact first component $x[1] = \frac{\phi + k M \pi}{M + 1}$ ($M = 2H$) of the normal-equation
solution `twoBeamNormalSol H ϕ k` for $H > 0$. -/
theorem twoBeamNormalSol_zero {H : ℕ} (hH : 0 < H) (ϕ : ℝ) (k : ℤ) :
    twoBeamNormalSol H ϕ k 0 = (ϕ + (k : ℝ) * (2 * (H : ℝ)) * Real.pi) / (2 * (H : ℝ) + 1) := by
  unfold twoBeamNormalSol
  rw [freqGridMatrix_gram_inv_eq hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h00 : freqGridNormalInv H 0 0 = 1 / (2 * (H : ℝ) + 1) := by simp [freqGridNormalInv]
  have h01 : freqGridNormalInv H 0 1 = 0 := by simp [freqGridNormalInv]
  rw [h00, h01, zero_mul, add_zero, freqGridMatrix_transpose_mulVec_twoBeamTarget_zero]
  ring

/-- Exact second component $x[2] = \frac{3(\phi - k\pi)}{M + 1}$ ($M = 2H$) of the normal-equation
solution `twoBeamNormalSol H ϕ k` for $H > 0$. -/
theorem twoBeamNormalSol_one {H : ℕ} (hH : 0 < H) (ϕ : ℝ) (k : ℤ) :
    twoBeamNormalSol H ϕ k 1 = 3 * (ϕ - (k : ℝ) * Real.pi) / (2 * (H : ℝ) + 1) := by
  unfold twoBeamNormalSol
  rw [freqGridMatrix_gram_inv_eq hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h10 : freqGridNormalInv H 1 0 = 0 := by simp [freqGridNormalInv]
  have h11 : freqGridNormalInv H 1 1 =
      12 / ((2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2)) := by
    simp [freqGridNormalInv]
  rw [h10, h11, zero_mul, zero_add, freqGridMatrix_transpose_mulVec_twoBeamTarget_one]
  have hH' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have h1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (H : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hH', h1, h2]
  ring

/-- Exact discrete least-squares decomposition on the symmetric frequency grid $m \in \{-H, \dots,
H\}$ ($M = 2H$), proving that `twoBeamNormalSol H ϕ k` uniquely minimizes $\|A x - b\|_2^2$ for all
$x \in \mathbb{R}^2$ whenever $H > 0$. -/
theorem twoBeamDiscreteLeastSquares_decomp {H : ℕ} (hH : 0 < H) (ϕ : ℝ) (k : ℤ) (x : Fin 2 → ℝ) :
    let x_hat := twoBeamNormalSol H ϕ k
    let b := twoBeamTargetVec H ϕ k
    (∑ i : Fin (2 * H + 1), (freqGridMatrix H *ᵥ x - b) i ^ 2) =
      (∑ i : Fin (2 * H + 1), (freqGridMatrix H *ᵥ x_hat - b) i ^ 2) +
        (2 * (H : ℝ) + 1) * (x 0 - x_hat 0) ^ 2 +
        ((2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2) / 12) * (x 1 - x_hat 1) ^ 2 := by
  intro x_hat b
  let d₀ := x 0 - x_hat 0
  let d₁ := x 1 - x_hat 1
  have hrow : ∀ (y : Fin 2 → ℝ) (i : Fin (2 * H + 1)),
      (freqGridMatrix H *ᵥ y - b) i = y 0 + (freqGridCoord H i : ℝ) * y 1 - b i := by
    intro y i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, freqGridMatrix_apply]
  have hpoint : ∀ i : Fin (2 * H + 1),
      (freqGridMatrix H *ᵥ x - b) i ^ 2 =
        (freqGridMatrix H *ᵥ x_hat - b) i ^ 2 +
          (d₀ ^ 2 + 2 * d₀ * x_hat 0) * (1 : ℝ) +
          (d₁ ^ 2 + 2 * d₁ * x_hat 1) * (freqGridCoord H i : ℝ) ^ 2 +
          (2 * d₀ * d₁ + 2 * d₀ * x_hat 1 + 2 * d₁ * x_hat 0) * (freqGridCoord H i : ℝ) -
          2 * d₀ * b i -
          2 * d₁ * ((freqGridCoord H i : ℝ) * b i) := by
    intro i
    rw [hrow x i, hrow x_hat i]
    dsimp [d₀, d₁]
    ring
  simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum1 : (∑ _i : Fin (2 * H + 1), (1 : ℝ)) = 2 * (H : ℝ) + 1 :=
    (sum_fin_freqGridCoord H (fun _ ↦ (1 : ℝ))).trans (sum_Icc_neg_to_pos_one H)
  have hsumid : (∑ i : Fin (2 * H + 1), (freqGridCoord H i : ℝ)) = 0 :=
    (sum_fin_freqGridCoord H (fun m ↦ (m : ℝ))).trans (sum_Icc_neg_to_pos_id H)
  have hsumsq : (∑ i : Fin (2 * H + 1), (freqGridCoord H i : ℝ) ^ 2) =
      (2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2) / 12 :=
    (sum_fin_freqGridCoord H (fun m ↦ (m : ℝ) ^ 2)).trans (sum_Icc_neg_to_pos_sq H)
  have hsumb : (∑ i : Fin (2 * H + 1), b i) = ϕ + (k : ℝ) * (2 * (H : ℝ)) * Real.pi := by
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, freqGridMatrix_apply] using
      freqGridMatrix_transpose_mulVec_twoBeamTarget_zero H ϕ k
  have hsummb : (∑ i : Fin (2 * H + 1), (freqGridCoord H i : ℝ) * b i) =
      (ϕ - (k : ℝ) * Real.pi) * ((2 * (H : ℝ)) * (2 * (H : ℝ) + 2) / 4) := by
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, freqGridMatrix_apply] using
      freqGridMatrix_transpose_mulVec_twoBeamTarget_one H ϕ k
  rw [hsum1, hsumid, hsumsq, hsumb, hsummb]
  generalize (∑ i : Fin (2 * H + 1), (freqGridMatrix H *ᵥ x_hat - b) i ^ 2) = S
  have hx0 : x_hat 0 = (ϕ + (k : ℝ) * (2 * (H : ℝ)) * Real.pi) / (2 * (H : ℝ) + 1) :=
    twoBeamNormalSol_zero hH ϕ k
  have hx1 : x_hat 1 = 3 * (ϕ - (k : ℝ) * Real.pi) / (2 * (H : ℝ) + 1) :=
    twoBeamNormalSol_one hH ϕ k
  dsimp only [d₀, d₁]
  rw [hx0, hx1]
  have hM1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hM1]
  ring

/-- Limit of the discrete normal-equation phase estimate as the number of frequency bins
$M = 2H \to \infty$: $\lim_{H \to \infty} x[1] = k\pi$. -/
theorem tendsto_twoBeamNormalSol_zero (ϕ : ℝ) (k : ℤ) :
    Filter.Tendsto (fun H : ℕ ↦ twoBeamNormalSol H ϕ k 0)
      Filter.atTop (nhds ((k : ℝ) * Real.pi)) := by
  have hrewrite :
      (fun H : ℕ ↦ twoBeamNormalSol H ϕ k 0) =ᶠ[Filter.atTop]
        fun H : ℕ ↦ (k : ℝ) * Real.pi +
          (ϕ - (k : ℝ) * Real.pi) * (2 * (H : ℝ) + 1)⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop 0] with H hH
    rw [twoBeamNormalSol_zero hH]
    have hM1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hM1]
    ring
  rw [Filter.tendsto_congr' hrewrite]
  have hinv : Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ) + 1)⁻¹)
      Filter.atTop (nhds (0 : ℝ)) := by
    refine Filter.Tendsto.inv_tendsto_atTop ?_
    exact Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
      tendsto_const_nhds
  have hlim : Filter.Tendsto
      (fun H : ℕ ↦ (k : ℝ) * Real.pi + (ϕ - (k : ℝ) * Real.pi) * (2 * (H : ℝ) + 1)⁻¹)
      Filter.atTop (nhds ((k : ℝ) * Real.pi + (ϕ - (k : ℝ) * Real.pi) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  rw [mul_zero, add_zero] at hlim
  exact hlim

/-- Exact identity for the discrete normal-equation delay $\tau'_n = \frac{x[2]}{2\pi \Delta f}$
under $B = (M + 1)\Delta f = (2H + 1)\Delta f$ and $\phi = n\pi\sin(\theta_0)$ for every $H > 0$:
$\frac{x[2]}{2\pi \Delta f} = \frac{3}{2B}(n\sin(\theta_0) - k)$. -/
theorem twoBeamNormalSol_delay_eq {H : ℕ} (hH : 0 < H) {B Δf : ℝ} (hΔf : Δf ≠ 0)
    (hB : B = (2 * (H : ℝ) + 1) * Δf) (θ₀ : ℝ) (n : ℕ) (k : ℤ) :
    twoBeamNormalSol H ((n : ℝ) * Real.pi * Real.sin θ₀) k 1 / (2 * Real.pi * Δf) =
      (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k : ℝ)) := by
  rw [twoBeamNormalSol_one hH, hB]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpi, hΔf, hM1]

end Papers.arxiv_2301_10950
