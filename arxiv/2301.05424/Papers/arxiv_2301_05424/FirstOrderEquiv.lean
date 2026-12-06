module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "A Causal Formulation
   of Dissipative Relativistic Fluid Dynamics with or without Diffusion", arXiv:2301.05424 (v1),
   https://arxiv.org/abs/2301.05424v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05424.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First-Order Equivalence with Eckart and Landau Models

Formalization of Section 3 of `arXiv:2301.05424v1`: rest-frame dissipation matrices for the
Eckart and Landau models with Kluitenberg--de Groot--Mazur diffusion, velocity shifts,
thermodynamic shifts, Eulerian gradient reexpressions, the step-by-step transformation chain
(including the Step 5 repair of the diffusion thermodynamic shift), and `O(ε²)` first-order
equivalence.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_05424

open Asymptotics Filter PseudoEuclidean
open scoped BigOperators Matrix Topology

private theorem fin5_zero : (0 : Fin 5) = (0 : Fin 4).castSucc := rfl
private theorem fin5_four : (4 : Fin 5) = Fin.last 4 := rfl

private theorem matrix54_ext {A B : Matrix (Fin 5) (Fin 4) ℝ}
    (h00 : A 0 0 = B 0 0) (h0j : ∀ j : Fin 3, A 0 j.succ = B 0 j.succ)
    (hi0 : ∀ i : Fin 3, A i.succ.castSucc 0 = B i.succ.castSucc 0)
    (hij : ∀ i j : Fin 3, A i.succ.castSucc j.succ = B i.succ.castSucc j.succ)
    (h40 : A 4 0 = B 4 0) (h4j : ∀ j : Fin 3, A 4 j.succ = B 4 j.succ) : A = B := by
  ext a b
  cases a using Fin.lastCases with
  | last => cases b using Fin.cases with | zero => exact h40 | succ j => exact h4j j
  | cast a' =>
    cases a' using Fin.cases with
    | zero => cases b using Fin.cases with | zero => exact h00 | succ j => exact h0j j
    | succ i => cases b using Fin.cases with | zero => exact hi0 i | succ j => exact hij i j

/-- Assemble a `5 × 4` rest-frame dissipation matrix from its time, spatial, and particle
blocks. -/
def blockMat54 (a00 : ℝ) (a0j ai0 : Fin 3 → ℝ) (aij : Fin 3 → Fin 3 → ℝ)
    (a40 : ℝ) (a4j : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
    (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) a00 a0j)
      (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (ai0 i) (aij i)))
    (Fin.cons (α := fun _ ↦ ℝ) a40 a4j))

/-- Definitional unfolding of `blockMat54`. -/
theorem blockMat54_def : blockMat54 = fun a00 a0j ai0 aij a40 a4j ↦
    Matrix.of (Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) a00 a0j)
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (ai0 i) (aij i)))
      (Fin.cons (α := fun _ ↦ ℝ) a40 a4j)) := by rfl

/-- Entry formula for `blockMat54`. -/
@[simp] theorem blockMat54_apply (a00 : ℝ) (a0j ai0 : Fin 3 → ℝ) (aij : Fin 3 → Fin 3 → ℝ)
    (a40 : ℝ) (a4j : Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    blockMat54 a00 a0j ai0 aij a40 a4j a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) a00 a0j)
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (ai0 i) (aij i)))
      (Fin.cons (α := fun _ ↦ ℝ) a40 a4j) a b := by rfl

section BlockMat54
variable (a00 b00 : ℝ) (a0j b0j ai0 bi0 : Fin 3 → ℝ)
variable (aij bij : Fin 3 → Fin 3 → ℝ) (a40 b40 : ℝ) (a4j b4j : Fin 3 → ℝ)

private theorem blockMat54_zero_zero : blockMat54 a00 a0j ai0 aij a40 a4j 0 0 = a00 := by
  rw [blockMat54_apply, fin5_zero, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_zero]
private theorem blockMat54_zero_succ (j : Fin 3) :
    blockMat54 a00 a0j ai0 aij a40 a4j 0 j.succ = a0j j := by
  rw [blockMat54_apply, fin5_zero, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ]
private theorem blockMat54_succ_zero (i : Fin 3) :
    blockMat54 a00 a0j ai0 aij a40 a4j i.succ.castSucc 0 = ai0 i := by
  rw [blockMat54_apply, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_zero]
private theorem blockMat54_succ_succ (i j : Fin 3) :
    blockMat54 a00 a0j ai0 aij a40 a4j i.succ.castSucc j.succ = aij i j := by
  rw [blockMat54_apply, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_succ]
private theorem blockMat54_last_zero : blockMat54 a00 a0j ai0 aij a40 a4j 4 0 = a40 := by
  rw [blockMat54_apply, fin5_four, Fin.snoc_last, Fin.cons_zero]
private theorem blockMat54_last_succ (j : Fin 3) :
    blockMat54 a00 a0j ai0 aij a40 a4j 4 j.succ = a4j j := by
  rw [blockMat54_apply, fin5_four, Fin.snoc_last, Fin.cons_succ]

private theorem blockMat54_add :
    blockMat54 a00 a0j ai0 aij a40 a4j + blockMat54 b00 b0j bi0 bij b40 b4j =
      blockMat54 (a00 + b00) (fun j ↦ a0j j + b0j j) (fun i ↦ ai0 i + bi0 i)
        (fun i j ↦ aij i j + bij i j) (a40 + b40) (fun j ↦ a4j j + b4j j) := by
  apply matrix54_ext <;> intros <;>
    simp only [Matrix.add_apply, blockMat54_zero_zero, blockMat54_zero_succ, blockMat54_succ_zero,
      blockMat54_succ_succ, blockMat54_last_zero, blockMat54_last_succ]

private theorem blockMat54_sub :
    blockMat54 a00 a0j ai0 aij a40 a4j - blockMat54 b00 b0j bi0 bij b40 b4j =
      blockMat54 (a00 - b00) (fun j ↦ a0j j - b0j j) (fun i ↦ ai0 i - bi0 i)
        (fun i j ↦ aij i j - bij i j) (a40 - b40) (fun j ↦ a4j j - b4j j) := by
  apply matrix54_ext <;> intros <;>
    simp only [Matrix.sub_apply, blockMat54_zero_zero, blockMat54_zero_succ, blockMat54_succ_zero,
      blockMat54_succ_succ, blockMat54_last_zero, blockMat54_last_succ]

end BlockMat54

private theorem restFrameDissipationMat_eq_blockMat54 (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma θDot gradθ uDot du ψDot gradψ =
      blockMat54 (-χ * θDot + σ * ∑ k, du k k) (fun j ↦ χ * gradθ j - σ * uDot j)
        (fun i ↦ χ * gradθ i - σ * uDot i)
        (fun i j ↦ η * shearStrain du i j +
          if i = j then tildeZeta * ∑ k, du k k - χ * θDot else 0)
        (-μ * ψDot + tildeSigma * ∑ k, du k k) (fun j ↦ μ * gradψ j - tildeSigma * uDot j) := by
  apply matrix54_ext
  · rw [restFrameDissipationMat_zero_zero, blockMat54_zero_zero]
  · intro j; rw [restFrameDissipationMat_zero_succ, blockMat54_zero_succ]
  · intro i; rw [restFrameDissipationMat_succ_zero, blockMat54_succ_zero]
  · intro i j; rw [restFrameDissipationMat_succ_succ, blockMat54_succ_succ]
  · rw [restFrameDissipationMat_last_zero, blockMat54_last_zero]
  · intro j; rw [restFrameDissipationMat_last_succ, blockMat54_last_succ]

/-! ### 1. Eckart, KGM Diffusion, and Landau Rest-Frame Matrices -/

section ModelMatrices

/-- Eckart rest-frame dissipation matrix without diffusion. -/
noncomputable def eckartNoDiffMat (η ζ χ θ : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 0 (fun j ↦ χ * (gradθ j + θ * uDot j)) (fun i ↦ χ * (gradθ i + θ * uDot i))
    (fun i j ↦ η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0) 0 0

/-- Definitional unfolding of `eckartNoDiffMat`. -/
theorem eckartNoDiffMat_def : eckartNoDiffMat = fun η ζ χ θ gradθ uDot du ↦
    blockMat54 0 (fun j ↦ χ * (gradθ j + θ * uDot j)) (fun i ↦ χ * (gradθ i + θ * uDot i))
      (fun i j ↦ η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0) 0 0 := by rfl

/-- Expanded entry formula for `eckartNoDiffMat`. -/
@[simp] theorem eckartNoDiffMat_apply (η ζ χ θ : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    eckartNoDiffMat η ζ χ θ gradθ uDot du a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ χ * (gradθ j + θ * uDot j)))
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * (gradθ i + θ * uDot i))
          (fun j ↦ η * (du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)) +
            if i = j then ζ * ∑ k, du k k else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) 0 0) a b := by
  dsimp only [eckartNoDiffMat]; rw [blockMat54_apply]; simp only [shearStrain_apply]

section
variable (η ζ χ θ : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
/-- Top-left `(0, 0)` entry of `eckartNoDiffMat`. -/
theorem eckartNoDiffMat_zero_zero : eckartNoDiffMat η ζ χ θ gradθ uDot du 0 0 = 0 :=
  blockMat54_zero_zero _ _ _ _ _ _
/-- Top-right `(0, j + 1)` entry of `eckartNoDiffMat`. -/
theorem eckartNoDiffMat_zero_succ (j : Fin 3) :
    eckartNoDiffMat η ζ χ θ gradθ uDot du 0 j.succ = χ * (gradθ j + θ * uDot j) :=
  blockMat54_zero_succ _ _ _ _ _ _ j
/-- Spatial-time `(i + 1, 0)` entry of `eckartNoDiffMat`. -/
theorem eckartNoDiffMat_succ_zero (i : Fin 3) :
    eckartNoDiffMat η ζ χ θ gradθ uDot du i.succ.castSucc 0 = χ * (gradθ i + θ * uDot i) :=
  blockMat54_succ_zero _ _ _ _ _ _ i
/-- Spatial-spatial `(i + 1, j + 1)` entry of `eckartNoDiffMat`. -/
theorem eckartNoDiffMat_succ_succ (i j : Fin 3) :
    eckartNoDiffMat η ζ χ θ gradθ uDot du i.succ.castSucc j.succ =
      η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0 :=
  blockMat54_succ_succ _ _ _ _ _ _ i j
/-- Bottom-left `(4, 0)` entry of `eckartNoDiffMat`. -/
theorem eckartNoDiffMat_last_zero : eckartNoDiffMat η ζ χ θ gradθ uDot du 4 0 = 0 :=
  blockMat54_last_zero _ _ _ _ _ _
/-- Bottom-right `(4, j + 1)` entry of `eckartNoDiffMat`. -/
theorem eckartNoDiffMat_last_succ (j : Fin 3) :
    eckartNoDiffMat η ζ χ θ gradθ uDot du 4 j.succ = 0 := blockMat54_last_succ _ _ _ _ _ _ j
end

/-- Kluitenberg--de Groot--Mazur rest-frame particle diffusion matrix. -/
def kluitenbergDiffusionMat (μ : ℝ) (gradψ : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 0 0 0 0 0 (fun j ↦ μ * gradψ j)

/-- Definitional unfolding of `kluitenbergDiffusionMat`. -/
theorem kluitenbergDiffusionMat_def :
    kluitenbergDiffusionMat = fun μ gradψ ↦ blockMat54 0 0 0 0 0 (fun j ↦ μ * gradψ j) := by rfl

/-- Entry formula for `kluitenbergDiffusionMat`. -/
@[simp] theorem kluitenbergDiffusionMat_apply (μ : ℝ) (gradψ : Fin 3 → ℝ)
    (a : Fin 5) (b : Fin 4) :
    kluitenbergDiffusionMat μ gradψ a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) 0 0) (fun _ ↦ Fin.cons 0 0))
      (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ μ * gradψ j)) a b := by rfl

section
variable (μ : ℝ) (gradψ : Fin 3 → ℝ)
/-- Top-left `(0, 0)` entry of `kluitenbergDiffusionMat`. -/
theorem kluitenbergDiffusionMat_zero_zero : kluitenbergDiffusionMat μ gradψ 0 0 = 0 :=
  blockMat54_zero_zero _ _ _ _ _ _
/-- Top-right `(0, j + 1)` entry of `kluitenbergDiffusionMat`. -/
theorem kluitenbergDiffusionMat_zero_succ (j : Fin 3) :
    kluitenbergDiffusionMat μ gradψ 0 j.succ = 0 := blockMat54_zero_succ _ _ _ _ _ _ j
/-- Spatial-time `(i + 1, 0)` entry of `kluitenbergDiffusionMat`. -/
theorem kluitenbergDiffusionMat_succ_zero (i : Fin 3) :
    kluitenbergDiffusionMat μ gradψ i.succ.castSucc 0 = 0 := blockMat54_succ_zero _ _ _ _ _ _ i
/-- Spatial-spatial `(i + 1, j + 1)` entry of `kluitenbergDiffusionMat`. -/
theorem kluitenbergDiffusionMat_succ_succ (i j : Fin 3) :
    kluitenbergDiffusionMat μ gradψ i.succ.castSucc j.succ = 0 :=
  blockMat54_succ_succ _ _ _ _ _ _ i j
/-- Bottom-left `(4, 0)` entry of `kluitenbergDiffusionMat`. -/
theorem kluitenbergDiffusionMat_last_zero : kluitenbergDiffusionMat μ gradψ 4 0 = 0 :=
  blockMat54_last_zero _ _ _ _ _ _
/-- Bottom-right `(4, j + 1)` entry of `kluitenbergDiffusionMat`. -/
theorem kluitenbergDiffusionMat_last_succ (j : Fin 3) :
    kluitenbergDiffusionMat μ gradψ 4 j.succ = μ * gradψ j := blockMat54_last_succ _ _ _ _ _ _ j
end

/-- Eckart rest-frame dissipation matrix with KGM particle diffusion. -/
noncomputable def eckartDiffMat (η ζ χ μ θ : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  eckartNoDiffMat η ζ χ θ gradθ uDot du + kluitenbergDiffusionMat μ gradψ

/-- Definitional unfolding of `eckartDiffMat`. -/
theorem eckartDiffMat_def : eckartDiffMat = fun η ζ χ μ θ gradθ uDot du gradψ ↦
    eckartNoDiffMat η ζ χ θ gradθ uDot du + kluitenbergDiffusionMat μ gradψ := by rfl

/-- Expanded entry formula for `eckartDiffMat`. -/
@[simp] theorem eckartDiffMat_apply (η ζ χ μ θ : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ χ * (gradθ j + θ * uDot j)))
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * (gradθ i + θ * uDot i))
          (fun j ↦ η * (du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)) +
            if i = j then ζ * ∑ k, du k k else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) 0 0) a b +
      Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) 0 0) (fun _ ↦ Fin.cons 0 0))
        (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ μ * gradψ j)) a b := by
  dsimp only [eckartDiffMat]
  rw [Matrix.add_apply, eckartNoDiffMat_apply, kluitenbergDiffusionMat_apply]

section
variable (η ζ χ μ θ : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ)
/-- Top-left `(0, 0)` entry of `eckartDiffMat`. -/
theorem eckartDiffMat_zero_zero : eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ 0 0 = 0 := by
  dsimp only [eckartDiffMat]
  rw [Matrix.add_apply, eckartNoDiffMat_zero_zero, kluitenbergDiffusionMat_zero_zero, add_zero]
/-- Top-right `(0, j + 1)` entry of `eckartDiffMat`. -/
theorem eckartDiffMat_zero_succ (j : Fin 3) :
    eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ 0 j.succ = χ * (gradθ j + θ * uDot j) := by
  dsimp only [eckartDiffMat]
  rw [Matrix.add_apply, eckartNoDiffMat_zero_succ, kluitenbergDiffusionMat_zero_succ, add_zero]
/-- Spatial-time `(i + 1, 0)` entry of `eckartDiffMat`. -/
theorem eckartDiffMat_succ_zero (i : Fin 3) :
    eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ i.succ.castSucc 0 =
      χ * (gradθ i + θ * uDot i) := by
  dsimp only [eckartDiffMat]
  rw [Matrix.add_apply, eckartNoDiffMat_succ_zero, kluitenbergDiffusionMat_succ_zero, add_zero]
/-- Spatial-spatial `(i + 1, j + 1)` entry of `eckartDiffMat`. -/
theorem eckartDiffMat_succ_succ (i j : Fin 3) :
    eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ i.succ.castSucc j.succ =
      η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0 := by
  dsimp only [eckartDiffMat]
  rw [Matrix.add_apply, eckartNoDiffMat_succ_succ, kluitenbergDiffusionMat_succ_succ, add_zero]
/-- Bottom-left `(4, 0)` entry of `eckartDiffMat`. -/
theorem eckartDiffMat_last_zero : eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ 4 0 = 0 := by
  dsimp only [eckartDiffMat]
  rw [Matrix.add_apply, eckartNoDiffMat_last_zero, kluitenbergDiffusionMat_last_zero, add_zero]
/-- Bottom-right `(4, j + 1)` entry of `eckartDiffMat`. -/
theorem eckartDiffMat_last_succ (j : Fin 3) :
    eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ 4 j.succ = μ * gradψ j := by
  dsimp only [eckartDiffMat]
  rw [Matrix.add_apply, eckartNoDiffMat_last_succ, kluitenbergDiffusionMat_last_succ, zero_add]
end

/-- Landau--Lifshitz rest-frame dissipation matrix with diffusion. -/
noncomputable def landauDiffMat (η ζ χ μ θ h : ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (gradψ : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 0 0 0
    (fun i j ↦ η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0)
    0 (fun j ↦ (μ + χ * θ ^ 2 / h ^ 2) * gradψ j)

/-- Definitional unfolding of `landauDiffMat`. -/
theorem landauDiffMat_def : landauDiffMat = fun η ζ χ μ θ h du gradψ ↦
    blockMat54 0 0 0
      (fun i j ↦ η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0)
      0 (fun j ↦ (μ + χ * θ ^ 2 / h ^ 2) * gradψ j) := by rfl

/-- Expanded entry formula for `landauDiffMat`. -/
@[simp] theorem landauDiffMat_apply (η ζ χ μ θ h : ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (gradψ : Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) : landauDiffMat η ζ χ μ θ h du gradψ a b =
    Fin.snoc (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ ℝ) 0 0) (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) 0
        (fun j ↦ η * (du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)) +
          if i = j then ζ * ∑ k, du k k else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ (μ + χ * θ ^ 2 / h ^ 2) * gradψ j)) a b := by
  dsimp only [landauDiffMat]
  rw [blockMat54_apply]
  simp only [shearStrain_apply, Pi.zero_apply]

section
variable (η ζ χ μ θ h : ℝ) (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ)
/-- Top-left `(0, 0)` entry of `landauDiffMat`. -/
theorem landauDiffMat_zero_zero : landauDiffMat η ζ χ μ θ h du gradψ 0 0 = 0 :=
  blockMat54_zero_zero _ _ _ _ _ _
/-- Top-right `(0, j + 1)` entry of `landauDiffMat`. -/
theorem landauDiffMat_zero_succ (j : Fin 3) : landauDiffMat η ζ χ μ θ h du gradψ 0 j.succ = 0 :=
  blockMat54_zero_succ _ _ _ _ _ _ j
/-- Spatial-time `(i + 1, 0)` entry of `landauDiffMat`. -/
theorem landauDiffMat_succ_zero (i : Fin 3) :
    landauDiffMat η ζ χ μ θ h du gradψ i.succ.castSucc 0 = 0 := blockMat54_succ_zero _ _ _ _ _ _ i
/-- Spatial-spatial `(i + 1, j + 1)` entry of `landauDiffMat`. -/
theorem landauDiffMat_succ_succ (i j : Fin 3) :
    landauDiffMat η ζ χ μ θ h du gradψ i.succ.castSucc j.succ =
      η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0 :=
  blockMat54_succ_succ _ _ _ _ _ _ i j
/-- Bottom-left `(4, 0)` entry of `landauDiffMat`. -/
theorem landauDiffMat_last_zero : landauDiffMat η ζ χ μ θ h du gradψ 4 0 = 0 :=
  blockMat54_last_zero _ _ _ _ _ _
/-- Bottom-right `(4, j + 1)` entry of `landauDiffMat`. -/
theorem landauDiffMat_last_succ (j : Fin 3) :
    landauDiffMat η ζ χ μ θ h du gradψ 4 j.succ = (μ + χ * θ ^ 2 / h ^ 2) * gradψ j :=
  blockMat54_last_succ _ _ _ _ _ _ j
end

end ModelMatrices

/-! ### 2. First-Order Equivalence Transformations -/

section ShiftsAndReexpressions

/-- Rest-frame matrix increment corresponding to a velocity shift `Δu`. -/
noncomputable def velocityShiftMat (h : ℝ) (Δu : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 0 Δu Δu 0 0 (fun j ↦ (1 / h) * Δu j)

/-- Definitional unfolding of `velocityShiftMat`. -/
theorem velocityShiftMat_def : velocityShiftMat = fun h Δu ↦
    blockMat54 0 Δu Δu 0 0 (fun j ↦ (1 / h) * Δu j) := by rfl

/-- Entry formula for `velocityShiftMat`. -/
@[simp] theorem velocityShiftMat_apply (h : ℝ) (Δu : Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    velocityShiftMat h Δu a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) 0 Δu)
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (Δu i) 0))
      (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ (1 / h) * Δu j)) a b := by rfl

section
variable (h : ℝ) (Δu : Fin 3 → ℝ)
/-- Top-left `(0, 0)` entry of `velocityShiftMat`. -/
theorem velocityShiftMat_zero_zero : velocityShiftMat h Δu 0 0 = 0 :=
  blockMat54_zero_zero _ _ _ _ _ _
/-- Top-right `(0, j + 1)` entry of `velocityShiftMat`. -/
theorem velocityShiftMat_zero_succ (j : Fin 3) : velocityShiftMat h Δu 0 j.succ = Δu j :=
  blockMat54_zero_succ _ _ _ _ _ _ j
/-- Spatial-time `(i + 1, 0)` entry of `velocityShiftMat`. -/
theorem velocityShiftMat_succ_zero (i : Fin 3) :
    velocityShiftMat h Δu i.succ.castSucc 0 = Δu i := blockMat54_succ_zero _ _ _ _ _ _ i
/-- Spatial-spatial `(i + 1, j + 1)` entry of `velocityShiftMat`. -/
theorem velocityShiftMat_succ_succ (i j : Fin 3) :
    velocityShiftMat h Δu i.succ.castSucc j.succ = 0 := blockMat54_succ_succ _ _ _ _ _ _ i j
/-- Bottom-left `(4, 0)` entry of `velocityShiftMat`. -/
theorem velocityShiftMat_last_zero : velocityShiftMat h Δu 4 0 = 0 :=
  blockMat54_last_zero _ _ _ _ _ _
/-- Bottom-right `(4, j + 1)` entry of `velocityShiftMat`. -/
theorem velocityShiftMat_last_succ (j : Fin 3) :
    velocityShiftMat h Δu 4 j.succ = (1 / h) * Δu j := blockMat54_last_succ _ _ _ _ _ _ j
end

/-- Negating `Δu` negates `velocityShiftMat`. -/
theorem velocityShiftMat_neg (h : ℝ) (Δu : Fin 3 → ℝ) :
    velocityShiftMat h (-Δu) = -velocityShiftMat h Δu := by
  apply matrix54_ext <;> intros <;>
    simp only [Matrix.neg_apply, Pi.neg_apply, velocityShiftMat_zero_zero,
      velocityShiftMat_zero_succ, velocityShiftMat_succ_zero, velocityShiftMat_succ_succ,
      velocityShiftMat_last_zero, velocityShiftMat_last_succ, neg_zero, mul_neg]

/-- Additivity of `velocityShiftMat` in `Δu`. -/
theorem velocityShiftMat_add (h : ℝ) (Δu₁ Δu₂ : Fin 3 → ℝ) :
    velocityShiftMat h (Δu₁ + Δu₂) = velocityShiftMat h Δu₁ + velocityShiftMat h Δu₂ := by
  apply matrix54_ext <;> intros <;>
    simp only [Matrix.add_apply, Pi.add_apply, velocityShiftMat_zero_zero,
      velocityShiftMat_zero_succ, velocityShiftMat_succ_zero, velocityShiftMat_succ_succ,
      velocityShiftMat_last_zero, velocityShiftMat_last_succ, add_zero, mul_add]

/-- Zero velocity shift produces the zero matrix. -/
theorem velocityShiftMat_zero (h : ℝ) : velocityShiftMat h 0 = 0 := by
  apply matrix54_ext <;> intros <;>
    simp only [Matrix.zero_apply, Pi.zero_apply, velocityShiftMat_zero_zero,
      velocityShiftMat_zero_succ, velocityShiftMat_succ_zero, velocityShiftMat_succ_succ,
      velocityShiftMat_last_zero, velocityShiftMat_last_succ, mul_zero]

/-- Rest-frame matrix increment corresponding to a thermodynamic shift `(Δρ, Δp, Δn)`. -/
def thermoShiftMat (Δρ Δp Δn : ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 Δρ 0 0 (fun i j ↦ if i = j then Δp else 0) Δn 0

/-- Definitional unfolding of `thermoShiftMat`. -/
theorem thermoShiftMat_def : thermoShiftMat = fun Δρ Δp Δn ↦
    blockMat54 Δρ 0 0 (fun i j ↦ if i = j then Δp else 0) Δn 0 := by rfl

/-- Entry formula for `thermoShiftMat`. -/
@[simp] theorem thermoShiftMat_apply (Δρ Δp Δn : ℝ) (a : Fin 5) (b : Fin 4) :
    thermoShiftMat Δρ Δp Δn a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) Δρ 0)
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ if i = j then Δp else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) Δn 0) a b := by rfl

section
variable (Δρ Δp Δn : ℝ)
/-- Top-left `(0, 0)` entry of `thermoShiftMat`. -/
theorem thermoShiftMat_zero_zero : thermoShiftMat Δρ Δp Δn 0 0 = Δρ :=
  blockMat54_zero_zero _ _ _ _ _ _
/-- Top-right `(0, j + 1)` entry of `thermoShiftMat`. -/
theorem thermoShiftMat_zero_succ (j : Fin 3) : thermoShiftMat Δρ Δp Δn 0 j.succ = 0 :=
  blockMat54_zero_succ _ _ _ _ _ _ j
/-- Spatial-time `(i + 1, 0)` entry of `thermoShiftMat`. -/
theorem thermoShiftMat_succ_zero (i : Fin 3) :
    thermoShiftMat Δρ Δp Δn i.succ.castSucc 0 = 0 := blockMat54_succ_zero _ _ _ _ _ _ i
/-- Spatial-spatial `(i + 1, j + 1)` entry of `thermoShiftMat`. -/
theorem thermoShiftMat_succ_succ (i j : Fin 3) :
    thermoShiftMat Δρ Δp Δn i.succ.castSucc j.succ = if i = j then Δp else 0 :=
  blockMat54_succ_succ _ _ _ _ _ _ i j
/-- Bottom-left `(4, 0)` entry of `thermoShiftMat`. -/
theorem thermoShiftMat_last_zero : thermoShiftMat Δρ Δp Δn 4 0 = Δn :=
  blockMat54_last_zero _ _ _ _ _ _
/-- Bottom-right `(4, j + 1)` entry of `thermoShiftMat`. -/
theorem thermoShiftMat_last_succ (j : Fin 3) : thermoShiftMat Δρ Δp Δn 4 j.succ = 0 :=
  blockMat54_last_succ _ _ _ _ _ _ j
end

/-- Negating `(Δρ, Δp, Δn)` negates `thermoShiftMat`. -/
theorem thermoShiftMat_neg (Δρ Δp Δn : ℝ) :
    thermoShiftMat (-Δρ) (-Δp) (-Δn) = -thermoShiftMat Δρ Δp Δn := by
  apply matrix54_ext <;> intros <;>
    simp only [Matrix.neg_apply, thermoShiftMat_zero_zero, thermoShiftMat_zero_succ,
      thermoShiftMat_succ_zero, thermoShiftMat_succ_succ, thermoShiftMat_last_zero,
      thermoShiftMat_last_succ, neg_zero]
  split_ifs <;> simp

/-- Additivity of `thermoShiftMat` in `(Δρ, Δp, Δn)`. -/
theorem thermoShiftMat_add (Δρ₁ Δp₁ Δn₁ Δρ₂ Δp₂ Δn₂ : ℝ) :
    thermoShiftMat (Δρ₁ + Δρ₂) (Δp₁ + Δp₂) (Δn₁ + Δn₂) =
      thermoShiftMat Δρ₁ Δp₁ Δn₁ + thermoShiftMat Δρ₂ Δp₂ Δn₂ := by
  apply matrix54_ext <;> intros <;>
    simp only [Matrix.add_apply, thermoShiftMat_zero_zero, thermoShiftMat_zero_succ,
      thermoShiftMat_succ_zero, thermoShiftMat_succ_succ, thermoShiftMat_last_zero,
      thermoShiftMat_last_succ, add_zero]
  split_ifs <;> simp

/-- Polytropic thermodynamic shift compatibility `Δρ = m Δn + Δp / (γ - 1)`. -/
def IsPolyThermoShiftCompat (m γ Δρ Δp Δn : ℝ) : Prop := Δρ = m * Δn + Δp / (γ - 1)

/-- Definitional unfolding of `IsPolyThermoShiftCompat`. -/
theorem isPolyThermoShiftCompat_def :
    IsPolyThermoShiftCompat = fun m γ Δρ Δp Δn ↦ Δρ = m * Δn + Δp / (γ - 1) := by rfl

/-- Equivalence characterizing `IsPolyThermoShiftCompat`. -/
@[simp] theorem isPolyThermoShiftCompat_iff (m γ Δρ Δp Δn : ℝ) :
    IsPolyThermoShiftCompat m γ Δρ Δp Δn ↔ Δρ = m * Δn + Δp / (γ - 1) := by exact Iff.rfl

/-- Negation preserves `IsPolyThermoShiftCompat`. -/
theorem IsPolyThermoShiftCompat.neg {m γ Δρ Δp Δn : ℝ}
    (h : IsPolyThermoShiftCompat m γ Δρ Δp Δn) :
    IsPolyThermoShiftCompat m γ (-Δρ) (-Δp) (-Δn) := by
  rw [isPolyThermoShiftCompat_iff] at h ⊢; rw [h]; ring

/-- Addition preserves `IsPolyThermoShiftCompat`. -/
theorem IsPolyThermoShiftCompat.add {m γ Δρ₁ Δp₁ Δn₁ Δρ₂ Δp₂ Δn₂ : ℝ}
    (h₁ : IsPolyThermoShiftCompat m γ Δρ₁ Δp₁ Δn₁)
    (h₂ : IsPolyThermoShiftCompat m γ Δρ₂ Δp₂ Δn₂) :
    IsPolyThermoShiftCompat m γ (Δρ₁ + Δρ₂) (Δp₁ + Δp₂) (Δn₁ + Δn₂) := by
  rw [isPolyThermoShiftCompat_iff] at h₁ h₂ ⊢; rw [h₁, h₂]; ring

/-- Exact polytropic Eulerian gradient reexpression relations in the rest frame. -/
def IsEulerGradExact (γ m θ h θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ) : Prop :=
  θDot = -(γ - 1) * θ * ∑ k, du k k ∧
  ψDot = (γ - 1) * (m / θ) * ∑ k, du k k ∧
  ∀ j, (gradθ j + θ * uDot j) / θ ^ 2 + gradψ j / h = 0

/-- Definitional unfolding of `IsEulerGradExact`. -/
theorem isEulerGradExact_def : IsEulerGradExact = fun γ m θ h θDot gradθ uDot du ψDot gradψ ↦
    θDot = -(γ - 1) * θ * ∑ k, du k k ∧ ψDot = (γ - 1) * (m / θ) * ∑ k, du k k ∧
      ∀ j, (gradθ j + θ * uDot j) / θ ^ 2 + gradψ j / h = 0 := by rfl

/-- Equivalence characterizing `IsEulerGradExact`. -/
@[simp] theorem isEulerGradExact_iff (γ m θ h θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    IsEulerGradExact γ m θ h θDot gradθ uDot du ψDot gradψ ↔
      θDot = -(γ - 1) * θ * ∑ k, du k k ∧ ψDot = (γ - 1) * (m / θ) * ∑ k, du k k ∧
        ∀ j, (gradθ j + θ * uDot j) / θ ^ 2 + gradψ j / h = 0 := by exact Iff.rfl

end ShiftsAndReexpressions

/-! ### 3. Section 3 Explicit Transformation Chain and Reversible Equivalences -/

section TransformationChain

/-- Intermediate matrix after Step 1 velocity shift in Section 3. -/
noncomputable def eckartStep1Mat (η ζ χ θ h : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 0 (fun j ↦ χ * gradθ j) (fun i ↦ χ * gradθ i)
    (fun i j ↦ η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0)
    0 (fun j ↦ -(χ * θ / h) * uDot j)

/-- Definitional unfolding of `eckartStep1Mat`. -/
theorem eckartStep1Mat_def : eckartStep1Mat = fun η ζ χ θ h gradθ uDot du ↦
    blockMat54 0 (fun j ↦ χ * gradθ j) (fun i ↦ χ * gradθ i)
      (fun i j ↦ η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0)
      0 (fun j ↦ -(χ * θ / h) * uDot j) := by rfl

/-- Expanded entry formula for `eckartStep1Mat`. -/
@[simp] theorem eckartStep1Mat_apply (η ζ χ θ h : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    eckartStep1Mat η ζ χ θ h gradθ uDot du a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ χ * gradθ j))
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * gradθ i)
          (fun j ↦ η * (du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)) +
            if i = j then ζ * ∑ k, du k k else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ -(χ * θ / h) * uDot j)) a b := by
  dsimp only [eckartStep1Mat]; rw [blockMat54_apply]; simp only [shearStrain_apply]

/-- Intermediate matrix after Step 2 thermodynamic shift in Section 3. -/
noncomputable def eckartStep2Mat (η ζ χ m γ θ h θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 (-χ * θDot) (fun j ↦ χ * gradθ j) (fun i ↦ χ * gradθ i)
    (fun i j ↦ η * shearStrain du i j +
      if i = j then (ζ + tildeZeta1 γ m h χ θ) * ∑ k, du k k - χ * θDot else 0)
    ((χ * θ / h) * ∑ k, du k k) (fun j ↦ -(χ * θ / h) * uDot j)

/-- Definitional unfolding of `eckartStep2Mat`. -/
theorem eckartStep2Mat_def : eckartStep2Mat = fun η ζ χ m γ θ h θDot gradθ uDot du ↦
    blockMat54 (-χ * θDot) (fun j ↦ χ * gradθ j) (fun i ↦ χ * gradθ i)
      (fun i j ↦ η * shearStrain du i j +
        if i = j then (ζ + tildeZeta1 γ m h χ θ) * ∑ k, du k k - χ * θDot else 0)
      ((χ * θ / h) * ∑ k, du k k) (fun j ↦ -(χ * θ / h) * uDot j) := by rfl

/-- Expanded entry formula for `eckartStep2Mat`. -/
@[simp] theorem eckartStep2Mat_apply (η ζ χ m γ θ h θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    eckartStep2Mat η ζ χ m γ θ h θDot gradθ uDot du a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ ℝ) (-χ * θDot) (fun j ↦ χ * gradθ j))
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * gradθ i)
          (fun j ↦ η * (du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)) +
            if i = j then
              (ζ + -((γ - 1) * (2 - γ + m / h) * χ * θ)) * ∑ k, du k k - χ * θDot
            else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) ((χ * θ / h) * ∑ k, du k k)
        (fun j ↦ -(χ * θ / h) * uDot j)) a b := by
  dsimp only [eckartStep2Mat]; rw [blockMat54_apply]
  simp only [shearStrain_apply, tildeZeta1_apply]

/-- Intermediate matrix after Step 3 velocity shift in Section 3. -/
noncomputable def eckartStep3Mat (η ζ χ m γ θ h σ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 (-χ * θDot) (fun j ↦ χ * gradθ j - σ * uDot j) (fun i ↦ χ * gradθ i - σ * uDot i)
    (fun i j ↦ η * shearStrain du i j +
      if i = j then (ζ + tildeZeta1 γ m h χ θ) * ∑ k, du k k - χ * θDot else 0)
    ((χ * θ / h) * ∑ k, du k k) (fun j ↦ -((χ * θ + σ) / h) * uDot j)

/-- Definitional unfolding of `eckartStep3Mat`. -/
theorem eckartStep3Mat_def : eckartStep3Mat = fun η ζ χ m γ θ h σ θDot gradθ uDot du ↦
    blockMat54 (-χ * θDot) (fun j ↦ χ * gradθ j - σ * uDot j) (fun i ↦ χ * gradθ i - σ * uDot i)
      (fun i j ↦ η * shearStrain du i j +
        if i = j then (ζ + tildeZeta1 γ m h χ θ) * ∑ k, du k k - χ * θDot else 0)
      ((χ * θ / h) * ∑ k, du k k) (fun j ↦ -((χ * θ + σ) / h) * uDot j) := by rfl

/-- Expanded entry formula for `eckartStep3Mat`. -/
@[simp] theorem eckartStep3Mat_apply (η ζ χ m γ θ h σ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    eckartStep3Mat η ζ χ m γ θ h σ θDot gradθ uDot du a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ ℝ) (-χ * θDot) (fun j ↦ χ * gradθ j - σ * uDot j))
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * gradθ i - σ * uDot i)
          (fun j ↦ η * (du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)) +
            if i = j then
              (ζ + -((γ - 1) * (2 - γ + m / h) * χ * θ)) * ∑ k, du k k - χ * θDot
            else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) ((χ * θ / h) * ∑ k, du k k)
        (fun j ↦ -((χ * θ + σ) / h) * uDot j)) a b := by
  dsimp only [eckartStep3Mat]; rw [blockMat54_apply]
  simp only [shearStrain_apply, tildeZeta1_apply]

/-- Section 3 Step 1: velocity shift on `eckartNoDiffMat` produces `eckartStep1Mat`. -/
theorem eckartNoDiff_step1_eq (η ζ χ θ h : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) :
    eckartNoDiffMat η ζ χ θ gradθ uDot du + velocityShiftMat h (fun j ↦ -χ * θ * uDot j) =
      eckartStep1Mat η ζ χ θ h gradθ uDot du := by
  dsimp only [eckartNoDiffMat, velocityShiftMat, eckartStep1Mat]; rw [blockMat54_add]; congr 1
  · exact add_zero 0
  · ext j; ring
  · ext i; ring
  · ext i j; simp
  · exact add_zero 0
  · ext j; simp only [Pi.zero_apply]; ring

/-- Section 3 Step 2: thermodynamic shift on `eckartStep1Mat` produces `eckartStep2Mat`. -/
theorem eckartNoDiff_step2_eq (η ζ χ m γ θ h θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) :
    eckartStep1Mat η ζ χ θ h gradθ uDot du +
        thermoShiftMat (-χ * θDot) (tildeZeta1 γ m h χ θ * ∑ k, du k k - χ * θDot)
          ((χ * θ / h) * ∑ k, du k k) =
      eckartStep2Mat η ζ χ m γ θ h θDot gradθ uDot du := by
  dsimp only [eckartStep1Mat, thermoShiftMat, eckartStep2Mat]; rw [blockMat54_add]; congr 1
  · exact zero_add _
  · ext j; simp
  · ext i; simp
  · ext i j; split_ifs <;> ring
  · exact zero_add _
  · ext j; simp

/-- Polytropic thermodynamic shift compatibility for Step 2 when `θDot = -(γ - 1) θ ∇·u`. -/
theorem eckartNoDiff_step2_compat {m γ h χ θ θDot divu : ℝ}
    (hh : h ≠ 0) (hγ : γ ≠ 1) (hθDot : θDot = -(γ - 1) * θ * divu) :
    IsPolyThermoShiftCompat m γ (-χ * θDot)
      (tildeZeta1 γ m h χ θ * divu - χ * θDot) ((χ * θ / h) * divu) := by
  rw [isPolyThermoShiftCompat_iff, tildeZeta1_apply, hθDot]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hh, hγ1]; ring

/-- Section 3 Step 3: second velocity shift on `eckartStep2Mat` produces `eckartStep3Mat`. -/
theorem eckartNoDiff_step3_eq (η ζ χ m γ θ h σ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) :
    eckartStep2Mat η ζ χ m γ θ h θDot gradθ uDot du + velocityShiftMat h (fun j ↦ -σ * uDot j) =
      eckartStep3Mat η ζ χ m γ θ h σ θDot gradθ uDot du := by
  dsimp only [eckartStep2Mat, velocityShiftMat, eckartStep3Mat]; rw [blockMat54_add]; congr 1
  · exact add_zero _
  · ext j; ring
  · ext i; ring
  · ext i j; simp
  · exact add_zero _
  · ext j; ring

/-- Section 3 Step 4: second thermodynamic shift on `eckartStep3Mat` gives (3.2)
(`main.tex:349`). -/
theorem eckartNoDiff_step4_eq (η ζ χ m γ θ h σ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    eckartStep3Mat η ζ χ m γ θ h σ θDot gradθ uDot du +
        thermoShiftMat (σ * ∑ k, du k k) (tildeZeta2 γ m h σ * ∑ k, du k k)
          ((σ / h) * ∑ k, du k k) =
      restFrameDissipationMat η (ζ + tildeZeta1 γ m h χ θ + tildeZeta2 γ m h σ)
        σ χ 0 (tildeSigma σ χ θ h) θDot gradθ uDot du ψDot gradψ := by
  dsimp only [eckartStep3Mat, thermoShiftMat]
  rw [restFrameDissipationMat_eq_blockMat54, blockMat54_add]; congr 1
  · ext j; simp only [Pi.zero_apply, add_zero]
  · ext i; simp only [Pi.zero_apply, add_zero]
  · ext i j; split_ifs <;> ring
  · simp only [tildeSigma_apply]; ring
  · ext j; simp only [Pi.zero_apply, tildeSigma_apply]; ring

/-- Polytropic thermodynamic shift compatibility for Step 4. -/
theorem eckartNoDiff_step4_compat {m γ h σ divu : ℝ} (hh : h ≠ 0) (hγ : γ ≠ 1) :
    IsPolyThermoShiftCompat m γ (σ * divu) (tildeZeta2 γ m h σ * divu) ((σ / h) * divu) := by
  rw [isPolyThermoShiftCompat_iff, tildeZeta2_apply]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hh, hγ1]; ring

/-- Polytropic thermodynamic shift compatibility for Step 5 (repaired spatial diagonal
`+(γ - 1) m μ ψDot` replacing the literal print `-m (γ - 1) ψDot` in `main.tex` L383). -/
theorem diffusionStep_thermo_compat {m γ μ ψDot : ℝ} (hγ : γ ≠ 1) :
    IsPolyThermoShiftCompat m γ 0 ((γ - 1) * m * μ * ψDot) (-μ * ψDot) := by
  rw [isPolyThermoShiftCompat_iff]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]; ring

/-- Counterexample showing the literal `main.tex` L383 spatial diagonal `-m (γ - 1) ψDot`
fails `IsPolyThermoShiftCompat` at `m = 1, γ = 3 / 2, μ = 1, ψDot = 1`. -/
theorem diffusionStep_L383_counterexample :
    ¬ IsPolyThermoShiftCompat 1 (3 / 2) 0 (-1 * (3 / 2 - 1) * 1) (-1 * 1) := by
  rw [isPolyThermoShiftCompat_iff]; norm_num

/-- General failure of `IsPolyThermoShiftCompat` for the literal `main.tex` L383 print. -/
theorem not_isPolyThermoShiftCompat_L383 {m γ μ ψDot : ℝ}
    (hm : 0 < m) (hγ : 1 < γ) (hμ : 0 < μ) (hψ : ψDot ≠ 0) :
    ¬ IsPolyThermoShiftCompat m γ 0 (-m * (γ - 1) * ψDot) (-μ * ψDot) := by
  rw [isPolyThermoShiftCompat_iff]
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  intro hcompat
  have hid : m * (-μ * ψDot) + (-m * (γ - 1) * ψDot) / (γ - 1) = -(m * (μ + 1) * ψDot) := by
    field_simp [hγ1]; ring
  rw [hid] at hcompat
  have hprod : m * (μ + 1) * ψDot = 0 := by linarith
  exact hψ ((mul_eq_zero.mp hprod).resolve_left (mul_pos hm (by linarith)).ne')

/-- Matrix obtained after Step 6 Eulerian gradient reexpression of the diffusion term. -/
noncomputable def diffusionGradReexprMat (γ m θ μ : ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  blockMat54 0 0 0 (fun i j ↦ if i = j then tildeZeta3 γ m θ μ * ∑ k, du k k else 0)
    (-μ * ψDot) (fun j ↦ μ * gradψ j)

/-- Definitional unfolding of `diffusionGradReexprMat`. -/
theorem diffusionGradReexprMat_def : diffusionGradReexprMat = fun γ m θ μ du ψDot gradψ ↦
    blockMat54 0 0 0 (fun i j ↦ if i = j then tildeZeta3 γ m θ μ * ∑ k, du k k else 0)
      (-μ * ψDot) (fun j ↦ μ * gradψ j) := by rfl

/-- Expanded entry formula for `diffusionGradReexprMat`. -/
@[simp] theorem diffusionGradReexprMat_apply (γ m θ μ : ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    diffusionGradReexprMat γ m θ μ du ψDot gradψ a b = Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 4 → ℝ) (Fin.cons (α := fun _ ↦ ℝ) 0 0)
        (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) 0
          (fun j ↦ if i = j then ((γ - 1) ^ 2 * (m ^ 2 / θ) * μ) * ∑ k, du k k else 0)))
      (Fin.cons (α := fun _ ↦ ℝ) (-μ * ψDot) (fun j ↦ μ * gradψ j)) a b := by
  dsimp only [diffusionGradReexprMat]
  rw [blockMat54_apply]
  simp only [tildeZeta3_apply, Pi.zero_apply]

/-- Section 3 Step 5 + Step 6: under `ψDot = (γ - 1) (m / θ) ∇·u`, the repaired thermodynamic
shift on `kluitenbergDiffusionMat` equals `diffusionGradReexprMat`. -/
theorem diffusionStep_step6_eq {γ m θ μ : ℝ} (du : Fin 3 → Fin 3 → ℝ)
    {ψDot : ℝ} (gradψ : Fin 3 → ℝ) (hψ : ψDot = (γ - 1) * (m / θ) * ∑ k, du k k) :
    kluitenbergDiffusionMat μ gradψ +
        thermoShiftMat 0 ((γ - 1) * m * μ * ψDot) (-μ * ψDot) =
      diffusionGradReexprMat γ m θ μ du ψDot gradψ := by
  dsimp only [kluitenbergDiffusionMat, thermoShiftMat, diffusionGradReexprMat]
  rw [blockMat54_add]; congr 1
  · exact add_zero 0
  · ext j; simp
  · ext i; simp
  · ext i j; rw [hψ]; simp only [Pi.zero_apply, tildeZeta3_apply]; split_ifs <;> ring
  · exact zero_add _
  · ext j; simp

/-- Superposition of Step 4 ((3.2), `main.tex:349`) and Step 6 gives the exact
proposed rest-frame matrix (2.5)--(2.6) (`main.tex:231--250`). -/
theorem proposedMat_eq_step4_add_step6 (m γ θ h η ζ χ μ : ℝ) (θDot : ℝ)
    (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    let σ := sigmaCoeff m γ θ h η ζ χ μ
    restFrameDissipationMat η (ζ + tildeZeta1 γ m h χ θ + tildeZeta2 γ m h σ)
        σ χ 0 (tildeSigma σ χ θ h) θDot gradθ uDot du ψDot gradψ +
      diffusionGradReexprMat γ m θ μ du ψDot gradψ =
    restFrameDissipationMat η (tildeZeta m γ θ h η ζ χ μ) σ χ μ
      (tildeSigma σ χ θ h) θDot gradθ uDot du ψDot gradψ := by
  intro σ; dsimp only [diffusionGradReexprMat]
  rw [restFrameDissipationMat_eq_blockMat54, restFrameDissipationMat_eq_blockMat54]
  rw [blockMat54_add]
  congr 1
  · exact add_zero _
  · ext j; simp
  · ext i; simp
  · ext i j; rw [tildeZeta_eq_sum]; split_ifs <;> ring
  · ring
  · ext j; ring

/-- Combined velocity shift vector mapping `eckartDiffMat` to the proposed rest-frame matrix. -/
noncomputable def eckartToProposedVelShift (σ χ θ : ℝ) (uDot : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ -(χ * θ + σ) * uDot j
/-- Definitional unfolding of `eckartToProposedVelShift`. -/
theorem eckartToProposedVelShift_def :
    eckartToProposedVelShift = fun σ χ θ uDot j ↦ -(χ * θ + σ) * uDot j := by rfl
/-- Coordinate formula for `eckartToProposedVelShift`. -/
@[simp] theorem eckartToProposedVelShift_apply (σ χ θ : ℝ) (uDot : Fin 3 → ℝ) (j : Fin 3) :
    eckartToProposedVelShift σ χ θ uDot j = -(χ * θ + σ) * uDot j := by rfl

/-- Combined Eulerian-compatible energy shift `Δρ` mapping `eckartDiffMat` to proposed. -/
noncomputable def eckartToProposedDeltaRho (γ σ χ θ : ℝ) (du : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ((γ - 1) * χ * θ + σ) * ∑ k, du k k
/-- Definitional unfolding of `eckartToProposedDeltaRho`. -/
theorem eckartToProposedDeltaRho_def :
    eckartToProposedDeltaRho = fun γ σ χ θ du ↦ ((γ - 1) * χ * θ + σ) * ∑ k, du k k := by rfl
/-- Evaluation formula for `eckartToProposedDeltaRho`. -/
@[simp] theorem eckartToProposedDeltaRho_apply (γ σ χ θ : ℝ) (du : Fin 3 → Fin 3 → ℝ) :
    eckartToProposedDeltaRho γ σ χ θ du = ((γ - 1) * χ * θ + σ) * ∑ k, du k k := by rfl

/-- Combined Eulerian-compatible pressure shift `Δp` mapping `eckartDiffMat` to proposed. -/
noncomputable def eckartToProposedDeltaP (m γ θ h σ χ μ : ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) : ℝ :=
  (tildeZeta1 γ m h χ θ + (γ - 1) * χ * θ + tildeZeta2 γ m h σ) * ∑ k, du k k +
    (γ - 1) * m * μ * ψDot
/-- Definitional unfolding of `eckartToProposedDeltaP`. -/
theorem eckartToProposedDeltaP_def : eckartToProposedDeltaP = fun m γ θ h σ χ μ du ψDot ↦
    (tildeZeta1 γ m h χ θ + (γ - 1) * χ * θ + tildeZeta2 γ m h σ) * ∑ k, du k k +
      (γ - 1) * m * μ * ψDot := by rfl
/-- Expanded formula for `eckartToProposedDeltaP`. -/
@[simp] theorem eckartToProposedDeltaP_apply (m γ θ h σ χ μ : ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) : eckartToProposedDeltaP m γ θ h σ χ μ du ψDot =
    (-((γ - 1) * (2 - γ + m / h) * χ * θ) + (γ - 1) * χ * θ +
      (γ - 1) * (1 - m / h) * σ) * ∑ k, du k k + (γ - 1) * m * μ * ψDot := by
  dsimp only [eckartToProposedDeltaP]; simp only [tildeZeta1_apply, tildeZeta2_apply]

/-- Combined particle-density shift `Δn` mapping `eckartDiffMat` to proposed. -/
noncomputable def eckartToProposedDeltaN (σ χ θ h μ : ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) : ℝ :=
  tildeSigma σ χ θ h * ∑ k, du k k - μ * ψDot
/-- Definitional unfolding of `eckartToProposedDeltaN`. -/
theorem eckartToProposedDeltaN_def : eckartToProposedDeltaN = fun σ χ θ h μ du ψDot ↦
    tildeSigma σ χ θ h * ∑ k, du k k - μ * ψDot := by rfl
/-- Expanded formula for `eckartToProposedDeltaN`. -/
@[simp] theorem eckartToProposedDeltaN_apply (σ χ θ h μ : ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) :
    eckartToProposedDeltaN σ χ θ h μ du ψDot = (σ + χ * θ) / h * ∑ k, du k k - μ * ψDot := by
  dsimp only [eckartToProposedDeltaN]; simp only [tildeSigma_apply]

/-- The combined thermodynamic shift from Eckart to the proposed model satisfies
`IsPolyThermoShiftCompat` unconditionally whenever `h ≠ 0` and `γ ≠ 1`. -/
theorem eckartToProposed_thermoCompat {m γ θ h σ χ μ : ℝ}
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (hh : h ≠ 0) (hγ : γ ≠ 1) :
    IsPolyThermoShiftCompat m γ (eckartToProposedDeltaRho γ σ χ θ du)
      (eckartToProposedDeltaP m γ θ h σ χ μ du ψDot)
      (eckartToProposedDeltaN σ χ θ h μ du ψDot) := by
  rw [isPolyThermoShiftCompat_iff, eckartToProposedDeltaRho_apply,
    eckartToProposedDeltaP_apply, eckartToProposedDeltaN_apply]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hh, hγ1]; ring

/-- Exact algebraic equivalence from `eckartDiffMat` to the proposed rest-frame matrix
under `IsEulerGradExact`. -/
theorem eckartDiff_to_proposed_exact {m γ θ h η ζ χ μ θDot : ℝ}
    {gradθ uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ} {ψDot : ℝ} {gradψ : Fin 3 → ℝ}
    (hexact : IsEulerGradExact γ m θ h θDot gradθ uDot du ψDot gradψ) :
    let σ := sigmaCoeff m γ θ h η ζ χ μ
    eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ +
        velocityShiftMat h (eckartToProposedVelShift σ χ θ uDot) +
        thermoShiftMat (eckartToProposedDeltaRho γ σ χ θ du)
          (eckartToProposedDeltaP m γ θ h σ χ μ du ψDot)
          (eckartToProposedDeltaN σ χ θ h μ du ψDot) =
      restFrameDissipationMat η (tildeZeta m γ θ h η ζ χ μ) σ χ μ
        (tildeSigma σ χ θ h) θDot gradθ uDot du ψDot gradψ := by
  intro σ; rcases (isEulerGradExact_iff ..).mp hexact with ⟨hθDot, hψDot, _⟩
  dsimp only [eckartDiffMat, eckartNoDiffMat, kluitenbergDiffusionMat, velocityShiftMat,
    thermoShiftMat, eckartToProposedVelShift, eckartToProposedDeltaRho,
    eckartToProposedDeltaP, eckartToProposedDeltaN]
  rw [restFrameDissipationMat_eq_blockMat54, blockMat54_add, blockMat54_add, blockMat54_add]
  congr 1
  · rw [hθDot]; ring
  · ext j; simp only [Pi.zero_apply, eckartToProposedVelShift_apply]; ring
  · ext i; simp only [Pi.zero_apply, eckartToProposedVelShift_apply]; ring
  · ext i j; simp only [Pi.zero_apply, tildeZeta_eq_sum]
    split_ifs
    · rw [hθDot, hψDot, tildeZeta3_apply]; ring
    · ring
  · simp only [tildeSigma_apply]; ring
  · ext j; simp only [Pi.zero_apply, tildeSigma_apply]; ring

/-- Reverse exact equivalence from the proposed rest-frame matrix to `eckartDiffMat`. -/
theorem proposed_to_eckartDiff_exact {m γ θ h η ζ χ μ θDot : ℝ}
    {gradθ uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ} {ψDot : ℝ} {gradψ : Fin 3 → ℝ}
    (hexact : IsEulerGradExact γ m θ h θDot gradθ uDot du ψDot gradψ) :
    let σ := sigmaCoeff m γ θ h η ζ χ μ
    restFrameDissipationMat η (tildeZeta m γ θ h η ζ χ μ) σ χ μ
        (tildeSigma σ χ θ h) θDot gradθ uDot du ψDot gradψ +
        velocityShiftMat h (-eckartToProposedVelShift σ χ θ uDot) +
        thermoShiftMat (-eckartToProposedDeltaRho γ σ χ θ du)
          (-eckartToProposedDeltaP m γ θ h σ χ μ du ψDot)
          (-eckartToProposedDeltaN σ χ θ h μ du ψDot) =
      eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ := by
  intro σ
  rw [← eckartDiff_to_proposed_exact (η := η) (ζ := ζ) hexact,
    velocityShiftMat_neg, thermoShiftMat_neg]; abel

/-- Exact velocity shift equivalence from `eckartDiffMat` to `landauDiffMat` under
`IsEulerGradExact` (when `θ ≠ 0` and `h ≠ 0`). -/
theorem eckartDiff_to_landauDiff_exact {γ m θ h η ζ χ μ θDot : ℝ}
    {gradθ uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ} {ψDot : ℝ} {gradψ : Fin 3 → ℝ}
    (hexact : IsEulerGradExact γ m θ h θDot gradθ uDot du ψDot gradψ)
    (hθ : θ ≠ 0) (hh : h ≠ 0) :
    eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ +
        velocityShiftMat h (fun j ↦ -χ * (gradθ j + θ * uDot j)) =
      landauDiffMat η ζ χ μ θ h du gradψ := by
  rcases (isEulerGradExact_iff ..).mp hexact with ⟨_, _, hgrad⟩
  dsimp only [eckartDiffMat, eckartNoDiffMat, kluitenbergDiffusionMat, velocityShiftMat,
    landauDiffMat]
  rw [blockMat54_add, blockMat54_add]; congr 1
  · simp
  · ext j; simp only [Pi.zero_apply]; ring
  · ext i; simp only [Pi.zero_apply]; ring
  · ext i j; simp
  · simp
  · ext j
    have hgu : gradθ j + θ * uDot j = -(θ ^ 2 / h) * gradψ j := by
      have hj := hgrad j; field_simp [hθ, hh] at hj ⊢; linarith
    simp only [Pi.zero_apply]; rw [hgu]; field_simp [hh]; ring

/-- Reverse exact velocity shift equivalence from `landauDiffMat` to `eckartDiffMat`. -/
theorem landauDiff_to_eckartDiff_exact {γ m θ h η ζ χ μ θDot : ℝ}
    {gradθ uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ} {ψDot : ℝ} {gradψ : Fin 3 → ℝ}
    (hexact : IsEulerGradExact γ m θ h θDot gradθ uDot du ψDot gradψ)
    (hθ : θ ≠ 0) (hh : h ≠ 0) :
    landauDiffMat η ζ χ μ θ h du gradψ +
        velocityShiftMat h (fun j ↦ χ * (gradθ j + θ * uDot j)) =
      eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ := by
  have hneg : (fun j ↦ χ * (gradθ j + θ * uDot j)) =
      -(fun j ↦ -χ * (gradθ j + θ * uDot j)) := by ext j; simp
  rw [← eckartDiff_to_landauDiff_exact (η := η) (ζ := ζ) (μ := μ) hexact hθ hh,
    hneg, velocityShiftMat_neg]; abel

/-- Exact equivalence from the proposed rest-frame matrix to `landauDiffMat` by transitivity
through `eckartDiffMat`. -/
theorem proposed_to_landauDiff_exact {γ m θ h η ζ χ μ θDot : ℝ}
    {gradθ uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ} {ψDot : ℝ} {gradψ : Fin 3 → ℝ}
    (hexact : IsEulerGradExact γ m θ h θDot gradθ uDot du ψDot gradψ)
    (hθ : θ ≠ 0) (hh : h ≠ 0) :
    let σ := sigmaCoeff m γ θ h η ζ χ μ
    restFrameDissipationMat η (tildeZeta m γ θ h η ζ χ μ) σ χ μ
        (tildeSigma σ χ θ h) θDot gradθ uDot du ψDot gradψ +
        velocityShiftMat h (fun j ↦ -(χ * gradθ j - σ * uDot j)) +
        thermoShiftMat (-eckartToProposedDeltaRho γ σ χ θ du)
          (-eckartToProposedDeltaP m γ θ h σ χ μ du ψDot)
          (-eckartToProposedDeltaN σ χ θ h μ du ψDot) =
      landauDiffMat η ζ χ μ θ h du gradψ := by
  intro σ
  have hvel : (fun j ↦ -(χ * gradθ j - σ * uDot j)) =
      (-eckartToProposedVelShift σ χ θ uDot) + (fun j ↦ -χ * (gradθ j + θ * uDot j)) := by
    ext j; simp [eckartToProposedVelShift_apply]; ring
  rw [hvel, velocityShiftMat_add,
    ← eckartDiff_to_landauDiff_exact (η := η) (ζ := ζ) (μ := μ) hexact hθ hh,
    ← proposed_to_eckartDiff_exact (η := η) (ζ := ζ) hexact]; abel

/-- Reverse exact equivalence from `landauDiffMat` to the proposed rest-frame matrix. -/
theorem landauDiff_to_proposed_exact {γ m θ h η ζ χ μ θDot : ℝ}
    {gradθ uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ} {ψDot : ℝ} {gradψ : Fin 3 → ℝ}
    (hexact : IsEulerGradExact γ m θ h θDot gradθ uDot du ψDot gradψ)
    (hθ : θ ≠ 0) (hh : h ≠ 0) :
    let σ := sigmaCoeff m γ θ h η ζ χ μ
    landauDiffMat η ζ χ μ θ h du gradψ +
        velocityShiftMat h (fun j ↦ χ * gradθ j - σ * uDot j) +
        thermoShiftMat (eckartToProposedDeltaRho γ σ χ θ du)
          (eckartToProposedDeltaP m γ θ h σ χ μ du ψDot)
          (eckartToProposedDeltaN σ χ θ h μ du ψDot) =
      restFrameDissipationMat η (tildeZeta m γ θ h η ζ χ μ) σ χ μ
        (tildeSigma σ χ θ h) θDot gradθ uDot du ψDot gradψ := by
  intro σ
  have hneg : (fun j ↦ χ * gradθ j - σ * uDot j) =
      -(fun j ↦ -(χ * gradθ j - σ * uDot j)) := by ext j; simp only [Pi.neg_apply]; ring
  have hth : thermoShiftMat (eckartToProposedDeltaRho γ σ χ θ du)
        (eckartToProposedDeltaP m γ θ h σ χ μ du ψDot)
        (eckartToProposedDeltaN σ χ θ h μ du ψDot) =
      -thermoShiftMat (-eckartToProposedDeltaRho γ σ χ θ du)
        (-eckartToProposedDeltaP m γ θ h σ χ μ du ψDot)
        (-eckartToProposedDeltaN σ χ θ h μ du ψDot) := by
    rw [← thermoShiftMat_neg]; simp only [neg_neg]
  rw [← proposed_to_landauDiff_exact (η := η) (ζ := ζ) hexact hθ hh,
    hneg, velocityShiftMat_neg, hth]; abel

end TransformationChain

/-! ### 4. Eulerian Balance Derivation and Analytic `O(ε²)` Equivalence -/

section AnalyticEquivalence

/-- Rest-frame divergence of the Euler particle number current `∂_β (n U^β)`. -/
theorem restFrame_euler_number_div {n : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ n x) (hU : DifferentiableAt ℝ U x)
    (hrest : U x = restVelocity) (hdU0 : ∀ δ : Fin 4, spacetimeVecDeriv U x δ 0 = 0) :
    ∑ β : Fin 4, spacetimeDeriv (fun y ↦ eulerNumberCurrent (n y) (U y) β) x β =
      spacetimeDeriv n x 0 + n x * ∑ k : Fin 3, spacetimeVecDeriv U x k.succ k.succ := by
  have hterm : ∀ β : Fin 4, spacetimeDeriv (fun y ↦ eulerNumberCurrent (n y) (U y) β) x β =
      n x * spacetimeVecDeriv U x β β + U x β * spacetimeDeriv n x β := fun β ↦ by
    have hmul := hn.hasFDerivAt.mul ((differentiableAt_pi.mp hU) β).hasFDerivAt
    have hfn : (fun y ↦ eulerNumberCurrent (n y) (U y) β) = n * fun y ↦ U y β :=
      funext fun y ↦ eulerNumberCurrent_apply (n y) (U y) β
    rw [hfn, spacetimeDeriv_apply, hmul.fderiv, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← spacetimeDeriv_apply, ← spacetimeDeriv_apply,
      ← spacetimeVecDeriv_eq_spacetimeDeriv hU]
  simp_rw [hterm, hrest]
  rw [Fin.sum_univ_succ, restVelocity_zero, one_mul, hdU0 0, mul_zero, zero_add]
  simp only [restVelocity_succ, zero_mul, add_zero, Finset.mul_sum]

/-- Rest-frame energy divergence `∂_β T^{0β}` of the Euler stress-energy tensor. -/
theorem restFrame_euler_energy_div {ρ p : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hρ : DifferentiableAt ℝ ρ x) (hp : DifferentiableAt ℝ p x)
    (hU : DifferentiableAt ℝ U x) (hrest : U x = restVelocity)
    (hdU0 : ∀ δ : Fin 4, spacetimeVecDeriv U x δ 0 = 0) :
    ∑ β : Fin 4, spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) 0 β) x β =
      spacetimeDeriv ρ x 0 + (ρ x + p x) * ∑ k : Fin 3, spacetimeVecDeriv U x k.succ k.succ := by
  have hterm : ∀ β : Fin 4,
      spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) 0 β) x β =
        ((ρ x + p x) * U x 0) * spacetimeVecDeriv U x β β +
          U x β * ((ρ x + p x) * spacetimeVecDeriv U x β 0 +
            U x 0 * (spacetimeDeriv ρ x β + spacetimeDeriv p x β)) +
          spacetimeDeriv p x β * minkowskiMetric 0 β := fun β ↦ by
    have hf := (((hρ.hasFDerivAt.add hp.hasFDerivAt).mul
      ((differentiableAt_pi.mp hU) 0).hasFDerivAt).mul
      ((differentiableAt_pi.mp hU) β).hasFDerivAt).add
      (hp.hasFDerivAt.mul_const (minkowskiMetric 0 β))
    have hfn : (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) 0 β) =
        (((ρ + p) * fun y ↦ U y 0) * fun y ↦ U y β) + fun y ↦ p y * minkowskiMetric 0 β :=
      funext fun y ↦ eulerStressEnergy_eq (ρ y) (p y) (U y) 0 β
    have hU0 : (fderiv ℝ (fun y ↦ U y 0) x) (Pi.single β 1) = spacetimeVecDeriv U x β 0 := by
      rw [← spacetimeDeriv_apply, ← spacetimeVecDeriv_eq_spacetimeDeriv hU]
    have hUβ : (fderiv ℝ (fun y ↦ U y β) x) (Pi.single β 1) = spacetimeVecDeriv U x β β := by
      rw [← spacetimeDeriv_apply, ← spacetimeVecDeriv_eq_spacetimeDeriv hU]
    rw [hfn, spacetimeDeriv_apply, hf.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
      hU0, hUβ, ← spacetimeDeriv_apply]; ring
  simp_rw [hterm, hrest, restVelocity_zero, hdU0]
  rw [Fin.sum_univ_succ, restVelocity_zero, minkowskiMetric_self, minkowski13Sign_zero, hdU0 0]
  have htail : ∀ k : Fin 3, ((ρ x + p x) * 1) * spacetimeVecDeriv U x k.succ k.succ +
        restVelocity k.succ * ((ρ x + p x) * 0 + 1 * (spacetimeDeriv ρ x k.succ +
          spacetimeDeriv p x k.succ)) + spacetimeDeriv p x k.succ * minkowskiMetric 0 k.succ =
      (ρ x + p x) * spacetimeVecDeriv U x k.succ k.succ := fun k ↦ by
    rw [restVelocity_succ, minkowskiMetric_of_ne (Fin.succ_ne_zero k).symm]; ring
  simp_rw [htail, ← Finset.mul_sum]; ring

/-- Algebraic rest-frame identity expressing `dot θ + (γ - 1) θ div u` in terms of the
polytropic energy and particle-number balance residuals. -/
theorem poly_restFrame_thetaDot_residual_eq {m γ : ℝ} {ρ p n θ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hp : ∀ y, p y = n y * θ y)
    (heos : ∀ y, IsPolytropicEOS m γ (ρ y) (p y) (n y))
    (hn : DifferentiableAt ℝ n x) (hθ : DifferentiableAt ℝ θ x)
    (hnx : n x ≠ 0) (hγ : γ ≠ 1) (divu : ℝ) :
    spacetimeDeriv θ x 0 + (γ - 1) * θ x * divu =
      ((γ - 1) / n x) * ((spacetimeDeriv ρ x 0 + (ρ x + p x) * divu) -
        (m + θ x / (γ - 1)) * (spacetimeDeriv n x 0 + n x * divu)) := by
  have hpfn : p = n * θ := funext hp
  have hρfn : ρ = (fun y ↦ m * n y) + fun y ↦ p y * (γ - 1)⁻¹ :=
    funext fun y ↦ by rw [(isPolytropicEOS_iff ..).mp (heos y), div_eq_mul_inv]; rfl
  have hpdiff : DifferentiableAt ℝ p x := by rw [hpfn]; exact hn.mul hθ
  have hdp : spacetimeDeriv p x 0 = n x * spacetimeDeriv θ x 0 + θ x * spacetimeDeriv n x 0 := by
    rw [hpfn, spacetimeDeriv_apply, (hn.hasFDerivAt.mul hθ.hasFDerivAt).fderiv]
    simp [spacetimeDeriv_apply]
  have hdρ : spacetimeDeriv ρ x 0 =
      m * spacetimeDeriv n x 0 + spacetimeDeriv p x 0 / (γ - 1) := by
    rw [hρfn, spacetimeDeriv_apply,
      ((hn.hasFDerivAt.const_mul m).add (hpdiff.hasFDerivAt.mul_const (γ - 1)⁻¹)).fderiv]
    simp [spacetimeDeriv_apply, div_eq_mul_inv]; ring
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [hdρ, hdp, (isPolytropicEOS_iff ..).mp (heos x), hp x]; field_simp [hnx, hγ1]; ring

/-- Exact rest-frame Euler equations yield `θDot = -(γ - 1) θ ∇·u` for a polytropic gas. -/
theorem poly_restFrame_thetaDot_exact {m γ : ℝ} {ρ p n θ : (Fin 4 → ℝ) → ℝ}
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ∀ y, p y = n y * θ y) (heos : ∀ y, IsPolytropicEOS m γ (ρ y) (p y) (n y))
    (hn : DifferentiableAt ℝ n x) (hθ : DifferentiableAt ℝ θ x) (hU : DifferentiableAt ℝ U x)
    (hunit : ∀ᶠ y in nhds x, IsUnitTimelike (U y)) (hrest : U x = restVelocity)
    (hnx : n x ≠ 0) (hγ : γ ≠ 1)
    (hcons : SatisfiesConservationLaws ρ p n U (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) x) :
    spacetimeDeriv θ x 0 = -(γ - 1) * θ x * ∑ k : Fin 3, spacetimeVecDeriv U x k.succ k.succ := by
  have hpdiff : DifferentiableAt ℝ p x := by
    rw [show p = n * θ from funext hp]; exact hn.mul hθ
  have hρdiff : DifferentiableAt ℝ ρ x := by
    rw [show ρ = fun y ↦ m * n y + p y * (γ - 1)⁻¹ from
      funext fun y ↦ by rw [(isPolytropicEOS_iff ..).mp (heos y), div_eq_mul_inv]]
    exact (hn.const_mul m).add (hpdiff.mul_const (γ - 1)⁻¹)
  have hdU0 : ∀ δ, spacetimeVecDeriv U x δ 0 = 0 := fun δ ↦
    deriv_isUnitTimelike_orth_restVelocity_eventually hU hunit hrest δ
  rcases (satisfiesConservationLaws_eq ..).mp hcons with ⟨hE, hN⟩
  have hE0 := hE 0; simp only [add_zero] at hE0 hN
  rw [restFrame_euler_energy_div hρdiff hpdiff hU hrest hdU0] at hE0
  rw [restFrame_euler_number_div hn hU hrest hdU0] at hN
  have hres := poly_restFrame_thetaDot_residual_eq hp heos hn hθ hnx hγ
    (∑ k : Fin 3, spacetimeVecDeriv U x k.succ k.succ)
  rw [hE0, hN] at hres; linarith

/-- Rest-frame Eulerian balance residuals of order `O(ε)` imply `dot θ + (γ - 1) θ div u = O(ε)`
for polytropic fluids. -/
theorem poly_restFrame_thetaDot_of_euler {m γ n₀ θ₀ : ℝ}
    {ρ p n θ : ℝ → (Fin 4 → ℝ) → ℝ} {U : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ∀ ε y, p ε y = n ε y * θ ε y)
    (heos : ∀ ε y, IsPolytropicEOS m γ (ρ ε y) (p ε y) (n ε y))
    (hn : ∀ ε, DifferentiableAt ℝ (n ε) x) (hθ : ∀ ε, DifferentiableAt ℝ (θ ε) x)
    (hU : ∀ ε, DifferentiableAt ℝ (U ε) x) (hrest : ∀ ε, U ε x = restVelocity)
    (hdU0 : ∀ ε δ, spacetimeVecDeriv (U ε) x δ 0 = 0)
    (hnx : ∀ ε, n ε x = n₀) (hθx : ∀ ε, θ ε x = θ₀) (hn₀ : n₀ ≠ 0) (hγ : γ ≠ 1)
    (hE : (fun ε ↦ ∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ ε y) (p ε y) (U ε y) 0 β) x β)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hN : (fun ε ↦ ∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerNumberCurrent (n ε y) (U ε y) β) x β)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ spacetimeDeriv (θ ε) x 0 +
        (γ - 1) * θ ε x * ∑ k : Fin 3, spacetimeVecDeriv (U ε) x k.succ k.succ)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  have hE' : (fun ε ↦ spacetimeDeriv (ρ ε) x 0 +
      (ρ ε x + p ε x) * ∑ k : Fin 3, spacetimeVecDeriv (U ε) x k.succ k.succ)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    refine hE.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    have hpdiff : DifferentiableAt ℝ (p ε) x := by
      rw [show p ε = n ε * θ ε from funext (hp ε)]; exact (hn ε).mul (hθ ε)
    have hρdiff : DifferentiableAt ℝ (ρ ε) x := by
      rw [show ρ ε = fun y ↦ m * n ε y + p ε y * (γ - 1)⁻¹ from
        funext fun y ↦ by rw [(isPolytropicEOS_iff ..).mp (heos ε y), div_eq_mul_inv]]
      exact ((hn ε).const_mul m).add (hpdiff.mul_const (γ - 1)⁻¹)
    exact restFrame_euler_energy_div hρdiff hpdiff (hU ε) (hrest ε) (hdU0 ε)
  have hN' : (fun ε ↦ spacetimeDeriv (n ε) x 0 +
      n ε x * ∑ k : Fin 3, spacetimeVecDeriv (U ε) x k.succ k.succ)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    hN.congr' (Eventually.of_forall fun ε ↦
      restFrame_euler_number_div (hn ε) (hU ε) (hrest ε) (hdU0 ε)) EventuallyEq.rfl
  refine ((hE'.sub (hN'.const_mul_left (m + θ₀ / (γ - 1)))).const_mul_left
    ((γ - 1) / n₀)).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  rw [← hnx ε, ← hθx ε]
  exact (poly_restFrame_thetaDot_residual_eq (hp ε) (heos ε) (hn ε) (hθ ε)
    (by rw [hnx ε]; exact hn₀) hγ _).symm

/-- When `(η, ζ, χ, μ)` are `O(ε)` and `θ, θ⁻¹, h⁻¹, (polyDenom γ m h)⁻¹` are `O(1)`,
the effective viscosity coefficient `sigmaCoeff` is `O(ε)`. -/
theorem sigmaCoeff_isBigO {m γ : ℝ} {η ζ χ μ θ h : ℝ → ℝ}
    (hη : η =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hζ : ζ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hχ : χ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hμ : μ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hθ_bdd : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hh_inv : (fun ε ↦ (h ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hden_inv : (fun ε ↦ (polyDenom γ m (h ε))⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) :
    (fun ε ↦ sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  have hm_h : (fun ε ↦ 2 - γ + m / h ε) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (isBigO_const_one ℝ (2 - γ) (𝓝[>] (0 : ℝ))).add (hh_inv.const_mul_left m)
  have htz1 : (fun ε ↦ tildeZeta1 γ m (h ε) (χ ε) (θ ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    ((hm_h.const_mul_left (-(γ - 1))).mul (hχ.mul hθ_bdd)).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [tildeZeta1_apply]; ring)
      (Eventually.of_forall fun ε ↦ by ring)
  have htz3 : (fun ε ↦ tildeZeta3 γ m (θ ε) (μ ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    ((hθ_inv.const_mul_left ((γ - 1) ^ 2 * m ^ 2)).mul hμ).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [tildeZeta3_apply]; ring)
      (Eventually.of_forall fun ε ↦ by ring)
  exact ((((hη.const_mul_left (4 / 3)).add hζ).add htz1).add htz3 |>.mul hden_inv).congr'
    (Eventually.of_forall fun ε ↦ by dsimp only; simp only [sigmaCoeff_eq_div, div_eq_mul_inv])
    (Eventually.of_forall fun ε ↦ by ring)

private theorem blockMat54_isBigO {f00 : ℝ → ℝ} {f0j fi0 : ℝ → Fin 3 → ℝ}
    {fij : ℝ → Fin 3 → Fin 3 → ℝ} {f40 : ℝ → ℝ} {f4j : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    {l : Filter ℝ} (h00 : f00 =O[l] g) (h0j : ∀ j, (fun ε ↦ f0j ε j) =O[l] g)
    (hi0 : ∀ i, (fun ε ↦ fi0 ε i) =O[l] g) (hij : ∀ i j, (fun ε ↦ fij ε i j) =O[l] g)
    (h40 : f40 =O[l] g) (h4j : ∀ j, (fun ε ↦ f4j ε j) =O[l] g) (a : Fin 5) (b : Fin 4) :
    (fun ε ↦ blockMat54 (f00 ε) (f0j ε) (fi0 ε) (fij ε) (f40 ε) (f4j ε) a b) =O[l] g := by
  cases a using Fin.lastCases with
  | last => cases b using Fin.cases with
    | zero => simp_rw [← fin5_four, blockMat54_last_zero]; exact h40
    | succ j => simp_rw [← fin5_four, blockMat54_last_succ]; exact h4j j
  | cast a' => cases a' using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => simp_rw [← fin5_zero, blockMat54_zero_zero]; exact h00
      | succ j => simp_rw [← fin5_zero, blockMat54_zero_succ]; exact h0j j
    | succ i => cases b using Fin.cases with
      | zero => simp_rw [blockMat54_succ_zero]; exact hi0 i
      | succ j => simp_rw [blockMat54_succ_succ]; exact hij i j

/-- Analytic `O(ε²)` first-order equivalence between the proposed model, the Eckart model with
diffusion, and the Landau model with diffusion when dissipation coefficients and Eulerian
gradient reexpression residuals are `O(ε)`. -/
theorem proposed_firstOrderEquiv_eckart_and_landau {m γ : ℝ} (hγ : γ ≠ 1)
    {η ζ χ μ θ h : ℝ → ℝ} {θDot : ℝ → ℝ} {gradθ uDot : ℝ → Fin 3 → ℝ}
    {du : ℝ → Fin 3 → Fin 3 → ℝ} {ψDot : ℝ → ℝ} {gradψ : ℝ → Fin 3 → ℝ}
    (hη : η =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hζ : ζ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hχ : χ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hμ : μ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hθ_bdd : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hh_inv : (fun ε ↦ (h ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hden_inv : (fun ε ↦ (polyDenom γ m (h ε))⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0) (hh_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε ≠ 0)
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrg : ∀ j : Fin 3, (fun ε ↦ (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 + gradψ ε j / h ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    let σ := fun ε ↦ sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)
    let proposedMat := fun ε ↦ restFrameDissipationMat (η ε)
      (tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)) (σ ε) (χ ε) (μ ε)
      (tildeSigma (σ ε) (χ ε) (θ ε) (h ε)) (θDot ε) (gradθ ε) (uDot ε) (du ε) (ψDot ε) (gradψ ε)
    let eckartMat := fun ε ↦ eckartDiffMat (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    let landauMat := fun ε ↦ landauDiffMat (η ε) (ζ ε) (χ ε) (μ ε) (θ ε) (h ε) (du ε) (gradψ ε)
    let Δρ := fun ε ↦ eckartToProposedDeltaRho γ (σ ε) (χ ε) (θ ε) (du ε)
    let Δp := fun ε ↦ eckartToProposedDeltaP m γ (θ ε) (h ε) (σ ε) (χ ε) (μ ε) (du ε) (ψDot ε)
    let Δn := fun ε ↦ eckartToProposedDeltaN (σ ε) (χ ε) (θ ε) (h ε) (μ ε) (du ε) (ψDot ε)
    (σ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyThermoShiftCompat m γ (Δρ ε) (Δp ε) (Δn ε)) ∧
    (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (proposedMat ε - (eckartMat ε +
        velocityShiftMat (h ε) (eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε)) +
        thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (eckartMat ε +
        velocityShiftMat (h ε) (fun j ↦ -χ ε * (gradθ ε j + θ ε * uDot ε j)))) a b)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (proposedMat ε +
        velocityShiftMat (h ε) (fun j ↦ -(χ ε * gradθ ε j - σ ε * uDot ε j)) +
        thermoShiftMat (-Δρ ε) (-Δp ε) (-Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro σ proposedMat eckartMat landauMat Δρ Δp Δn
  have hσ := sigmaCoeff_isBigO hη hζ hχ hμ hθ_bdd hθ_inv hh_inv hden_inv
  have hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyThermoShiftCompat m γ (Δρ ε) (Δp ε) (Δn ε) :=
    hh_ne.mono fun ε hε ↦ eckartToProposed_thermoCompat (du ε) (ψDot ε) hε hγ
  have hχrθ : (fun ε ↦ -(χ ε * (θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    (hχ.mul hrθ).neg_left.congr' EventuallyEq.rfl (Eventually.of_forall fun ε ↦ (sq ε).symm)
  have hμrψ : (fun ε ↦ (γ - 1) * m * (μ ε * (ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    ((hμ.mul hrψ).const_mul_left ((γ - 1) * m)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun ε ↦ (sq ε).symm)
  have h0 : (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := isBigO_zero _ _
  have hEP_eq : ∀ ε, proposedMat ε - (eckartMat ε +
      velocityShiftMat (h ε) (eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε)) +
      thermoShiftMat (Δρ ε) (Δp ε) (Δn ε)) =
      blockMat54 (-(χ ε * (θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k))) 0 0
        (fun i j ↦ if i = j then -(χ ε * (θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k)) -
          (γ - 1) * m * (μ ε * (ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k)) else 0)
        0 0 := fun ε ↦ by
    dsimp only [proposedMat, eckartMat, eckartDiffMat, eckartNoDiffMat, kluitenbergDiffusionMat,
      velocityShiftMat, thermoShiftMat, Δρ, Δp, Δn, eckartToProposedVelShift,
      eckartToProposedDeltaRho, eckartToProposedDeltaP, eckartToProposedDeltaN]
    rw [restFrameDissipationMat_eq_blockMat54, blockMat54_add, blockMat54_add, blockMat54_add,
      blockMat54_sub]
    congr 1
    · ring
    · ext j; simp only [Pi.zero_apply, eckartToProposedVelShift_apply]; ring
    · ext i; simp only [Pi.zero_apply, eckartToProposedVelShift_apply]; ring
    · ext i j; simp only [Pi.zero_apply, tildeZeta_eq_sum, tildeZeta3_apply]; split_ifs <;> ring
    · simp only [tildeSigma_apply]; ring
    · ext j; simp only [Pi.zero_apply, tildeSigma_apply]; ring
  have hEP : ∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (proposedMat ε - (eckartMat ε +
        velocityShiftMat (h ε) (eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε)) +
        thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    fun a b ↦ by
      simp_rw [hEP_eq]
      refine blockMat54_isBigO hχrθ (fun _ ↦ h0) (fun _ ↦ h0) (fun i j ↦ ?_) h0 (fun _ ↦ h0) a b
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact hχrθ.sub hμrψ
      · simp only [hij, ↓reduceIte]; exact h0
  have hEL_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), landauMat ε - (eckartMat ε +
      velocityShiftMat (h ε) (fun j ↦ -χ ε * (gradθ ε j + θ ε * uDot ε j))) =
      blockMat54 0 0 0 0 0 (fun j ↦ χ ε * (θ ε ^ 2 * (h ε)⁻¹) *
        ((gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 + gradψ ε j / h ε)) := by
    filter_upwards [hθ_ne, hh_ne] with ε hθε hhε
    dsimp only [landauMat, eckartMat, landauDiffMat, eckartDiffMat, eckartNoDiffMat,
      kluitenbergDiffusionMat, velocityShiftMat]
    rw [blockMat54_add, blockMat54_add, blockMat54_sub]; congr 1
    · ring
    · ext j; simp only [Pi.zero_apply]; ring
    · ext i; simp only [Pi.zero_apply]; ring
    · ext i j; simp only [Pi.zero_apply]; ring
    · ring
    · ext j; simp only [Pi.zero_apply]; field_simp [hθε, hhε]; ring
  have hEL : ∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (eckartMat ε +
        velocityShiftMat (h ε) (fun j ↦ -χ ε * (gradθ ε j + θ ε * uDot ε j)))) a b)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := fun a b ↦ by
    have hfac : (fun ε ↦ θ ε ^ 2 * (h ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
      simpa [sq] using (hθ_bdd.mul hθ_bdd).mul hh_inv
    refine (blockMat54_isBigO h0 (fun _ ↦ h0) (fun _ ↦ h0) (fun _ _ ↦ h0) h0
      (fun j ↦ ((hχ.mul hfac).mul (hrg j)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun ε ↦ by dsimp only; ring)) a b).congr'
      (hEL_eq.mono fun ε hε ↦ (congr_arg (fun M : Matrix _ _ ℝ ↦ M a b) hε).symm)
      EventuallyEq.rfl
  have hPL : ∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (proposedMat ε +
        velocityShiftMat (h ε) (fun j ↦ -(χ ε * gradθ ε j - σ ε * uDot ε j)) +
        thermoShiftMat (-Δρ ε) (-Δp ε) (-Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    fun a b ↦ ((hEL a b).sub (hEP a b)).congr' (Eventually.of_forall fun ε ↦ by
      have hv : (fun j ↦ -(χ ε * gradθ ε j - σ ε * uDot ε j)) =
          (-eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε)) +
            (fun j ↦ -χ ε * (gradθ ε j + θ ε * uDot ε j)) := by
        ext j; simp [eckartToProposedVelShift_apply]; ring
      have hmat := congr_arg (fun M : Matrix (Fin 5) (Fin 4) ℝ ↦ M a b)
        (show velocityShiftMat (h ε) (fun j ↦ -(χ ε * gradθ ε j - σ ε * uDot ε j)) +
            thermoShiftMat (-Δρ ε) (-Δp ε) (-Δn ε) =
          -(velocityShiftMat (h ε) (eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε)) +
            thermoShiftMat (Δρ ε) (Δp ε) (Δn ε)) +
            velocityShiftMat (h ε) (fun j ↦ -χ ε * (gradθ ε j + θ ε * uDot ε j)) by
          rw [hv, velocityShiftMat_add, velocityShiftMat_neg, thermoShiftMat_neg]; abel)
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at hmat ⊢; linarith)
      EventuallyEq.rfl
  exact ⟨hσ, hcompat, hEP, hEL, hPL⟩

end AnalyticEquivalence

attribute [nolint defsWithUnderscore] blockMat54 eckartNoDiffMat kluitenbergDiffusionMat
  eckartDiffMat landauDiffMat velocityShiftMat thermoShiftMat IsPolyThermoShiftCompat
  IsEulerGradExact eckartStep1Mat eckartStep2Mat eckartStep3Mat diffusionGradReexprMat
  eckartToProposedVelShift eckartToProposedDeltaRho eckartToProposedDeltaP eckartToProposedDeltaN

end Papers.arxiv_2301_05424

end
