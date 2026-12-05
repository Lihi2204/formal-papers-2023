module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Analysis.Matrix.UnreducedTridiagonal
public import PaperLib.Analysis.ODE.SubwavelengthGauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Stability of the Non-Hermitian Skin Effect

This module defines the corner-perturbed tridiagonal matrix models, symmetric tridiagonal
similarity targets, spectral quantities, and stability constants for one-dimensional
non-Hermitian subwavelength resonator chains with an imaginary gauge potential from
Habib Ammari, Silvio Barandun, Bryn Davies, Erik Orvehed Hiltunen, and Ping Liu,
*Stability of the non-Hermitian skin effect* (`arXiv:2308.06124v1`).

It builds directly on the shared canonical carriers `ODE.gaugeCapMat`
(`PaperLib.Analysis.ODE.SubwavelengthGauge`), `Real.coth`
(`PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent`), `Matrix.tridiagToeplitz`
(`PaperLib.Analysis.Toeplitz.Tridiagonal`), `Matrix.IsTridiagonal`
(`PaperLib.LinearAlgebra.Determinant.Condensation`), and `Matrix.symTridiag`
(`PaperLib.Analysis.Matrix.TridiagonalSpectrum`).

## Main declarations

- `Papers.arxiv_2308_06124.cornerPerturbedToeplitz`: the tridiagonal Toeplitz matrix
  `T_N^{(a, b)}` built from `Matrix.tridiagToeplitz` plus corner diagonal corrections.
- `Papers.arxiv_2308_06124.perturbedCornerToeplitz`: the randomly perturbed tridiagonal matrix
  `\widehat{T}_N^{(a, b)}` with entrywise perturbations `(ε_η, ε_α, ε_β)`.
- `Papers.arxiv_2308_06124.symTridiagCorner`,
  `Papers.arxiv_2308_06124.perturbedSymTridiagCorner`, and
  `Papers.arxiv_2308_06124.tridiagPerturbation`: real symmetric tridiagonal matrices `A`,
  `\tilde{T}_N^{(a, b)}`, and `E = \tilde{T}_N^{(a, b)} - A` via `Matrix.symTridiag`.
- `Papers.arxiv_2308_06124.gaugeEig`, `Papers.arxiv_2308_06124.gaugeEigSourceLiteral`,
  `Papers.arxiv_2308_06124.unperturbedEig`, `Papers.arxiv_2308_06124.signedUnperturbedEig`,
  `Papers.arxiv_2308_06124.eigPolyFactor`, `Papers.arxiv_2308_06124.unperturbedEigvec`:
  unperturbed eigenvalues and eigenvectors.
- `Papers.arxiv_2308_06124.perturbationLevel`, `Papers.arxiv_2308_06124.eigStabConst`,
  `Papers.arxiv_2308_06124.eigStabConstSharp`,
  `Papers.arxiv_2308_06124.eigvecStabConstTwoSource`,
  `Papers.arxiv_2308_06124.eigvecStabConstTwo`, `Papers.arxiv_2308_06124.eigvecStabConstThree`,
  `Papers.arxiv_2308_06124.recurrenceHalfCoeff`, `Papers.arxiv_2308_06124.charRootPlus`,
  `Papers.arxiv_2308_06124.charRootMinus`, `Papers.arxiv_2308_06124.recurrenceInitOne`,
  `Papers.arxiv_2308_06124.recurrenceShiftZeta`,
  `Papers.arxiv_2308_06124.recurrenceConstAPlus`,
  `Papers.arxiv_2308_06124.recurrenceConstAMinus`, `Papers.arxiv_2308_06124.eigvecBoundFactor`,
  `Papers.arxiv_2308_06124.modeDecayRate`: stability constants and recurrence parameters.

## Source correspondence

- `\label{eq: cap mat ESI}`: `ODE.gaugeCapMat`.
- `\label{eq: eigenvalues capmat}`: `gaugeEig`, `gaugeEigSourceLiteral`.
- `\label{equ:toeplitzcornerperturbed1}`: `cornerPerturbedToeplitz`.
- `\label{equ:toeplitzallperturbed1}`: `perturbedCornerToeplitz`.
- `\label{equ:eigenvalueequ1}`, `\label{equ:eigenvectorequ1}`: `unperturbedEig`,
  `signedUnperturbedEig`, `unperturbedEigvec`.
- `\label{equ:eigenvaluestability1}`, `\label{equ:eigenvaluestability2}`: `perturbationLevel`,
  `eigStabConst`, `eigStabConstSharp`.
- `\label{equ:proofeigenvaluestability0}`: `symTridiagCorner`, `perturbedSymTridiagCorner`,
  `tridiagPerturbation`.
- `\label{equ:defiofpj1}`,
  `\label{equ:eigenvectorstability3}`: `eigPolyFactor`, `eigvecStabConstTwoSource`,
  `eigvecStabConstTwo`, `eigvecStabConstThree`, `charRootPlus`, `charRootMinus`,
  `eigvecBoundFactor`, `modeDecayRate`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_06124

/-! ### 1. Corner-Perturbed Tridiagonal Toeplitz Matrices -/

section Matrices

/-- The `N × N` tridiagonal Toeplitz matrix `T_N^{(a, b)}` with deterministic corner
perturbations `a, b`, subdiagonal `η`, diagonal `α`, and superdiagonal `β`, built from
`Matrix.tridiagToeplitz`. -/
def cornerPerturbedToeplitz (N : ℕ) (η α β a b : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.tridiagToeplitz N η α β +
    Matrix.diagonal fun i : Fin N ↦ (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0)

/-- Unfolding lemma for `cornerPerturbedToeplitz`. -/
theorem cornerPerturbedToeplitz_def (N : ℕ) (η α β a b : ℝ) :
    cornerPerturbedToeplitz N η α β a b =
      Matrix.tridiagToeplitz N η α β +
        Matrix.diagonal fun i : Fin N ↦
          (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0) := by rfl

/-- When `a = b = 0`, `cornerPerturbedToeplitz` reduces directly to `Matrix.tridiagToeplitz`. -/
@[simp]
theorem cornerPerturbedToeplitz_zero_corners (N : ℕ) (η α β : ℝ) :
    cornerPerturbedToeplitz N η α β 0 0 = Matrix.tridiagToeplitz N η α β := by
  rw [cornerPerturbedToeplitz_def]
  simp [Matrix.diagonal_zero]

/-- Entry evaluation for `cornerPerturbedToeplitz`. -/
@[simp]
theorem cornerPerturbedToeplitz_apply (N : ℕ) (η α β a b : ℝ) (i j : Fin N) :
    cornerPerturbedToeplitz N η α β a b i j =
      if i = j then
        α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0)
      else if i.1 = j.1 + 1 then η
      else if i.1 + 1 = j.1 then β
      else 0 := by
  rw [cornerPerturbedToeplitz_def, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.tridiagToeplitz_apply_self]
    simp only [↓reduceIte]
    ring
  · simp only [hij, ↓reduceIte, add_zero]
    by_cases h1 : i.1 = j.1 + 1
    · simp only [h1, ↓reduceIte]
      exact Matrix.tridiagToeplitz_apply_lower _ _ _ h1.symm
    · by_cases h2 : i.1 + 1 = j.1
      · simp only [h1, h2, ↓reduceIte]
        exact Matrix.tridiagToeplitz_apply_upper _ _ _ h2
      · simp only [h1, h2, ↓reduceIte]
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        exact Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (by omega)

/-- `cornerPerturbedToeplitz N η α β a b` is tridiagonal (`Matrix.IsTridiagonal`). -/
theorem isTridiagonal_cornerPerturbedToeplitz (N : ℕ) (η α β a b : ℝ) :
    (cornerPerturbedToeplitz N η α β a b).IsTridiagonal := by
  rw [cornerPerturbedToeplitz_def]
  refine Matrix.IsTridiagonal.add ?_ (Matrix.isTridiagonal_diagonal _)
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  exact Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hij

/-- The perturbed `N × N` tridiagonal matrix `\widehat{T}_N^{(a, b)}` with entrywise
perturbations `ε_η, ε_α, ε_β : Fin N → ℝ`. -/
def perturbedCornerToeplitz (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0) + εα i
    else if i.1 = j.1 + 1 then η + εη i
    else if i.1 + 1 = j.1 then β + εβ i
    else 0

/-- Unfolding lemma for `perturbedCornerToeplitz`. -/
theorem perturbedCornerToeplitz_def (N : ℕ) (η α β a b : ℝ) (εη εα εβ : Fin N → ℝ) :
    perturbedCornerToeplitz N η α β a b εη εα εβ = Matrix.of fun i j ↦
      if i = j then
        α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0) + εα i
      else if i.1 = j.1 + 1 then η + εη i
      else if i.1 + 1 = j.1 then β + εβ i
      else 0 := by rfl

/-- Entry evaluation for `perturbedCornerToeplitz`. -/
@[simp]
theorem perturbedCornerToeplitz_apply (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) (i j : Fin N) :
    perturbedCornerToeplitz N η α β a b εη εα εβ i j =
      if i = j then
        α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0) + εα i
      else if i.1 = j.1 + 1 then η + εη i
      else if i.1 + 1 = j.1 then β + εβ i
      else 0 := by rfl

/-- `perturbedCornerToeplitz` is tridiagonal (`Matrix.IsTridiagonal`). -/
theorem isTridiagonal_perturbedCornerToeplitz (N : ℕ) (η α β a b : ℝ) (εη εα εβ : Fin N → ℝ) :
    (perturbedCornerToeplitz N η α β a b εη εα εβ).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  have hij' : i ≠ j := Fin.ne_of_val_ne (by omega)
  have h1 : i.1 ≠ j.1 + 1 := by omega
  have h2 : i.1 + 1 ≠ j.1 := by omega
  simp [hij', h1, h2]

/-- The real symmetric tridiagonal matrix `A` with off-diagonal entries `√(η * β)` and
corner-shifted diagonal entries `α + a`, `α`, ..., `α + b`, constructed as `Matrix.symTridiag`. -/
noncomputable def symTridiagCorner (N : ℕ) (η α β a b : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.symTridiag N
    (fun i : Fin N ↦ α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0))
    (fun _ : Fin (N - 1) ↦ Real.sqrt (η * β))

/-- Unfolding lemma for `symTridiagCorner`. -/
theorem symTridiagCorner_def (N : ℕ) (η α β a b : ℝ) :
    symTridiagCorner N η α β a b = Matrix.symTridiag N
      (fun i : Fin N ↦ α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0))
      (fun _ : Fin (N - 1) ↦ Real.sqrt (η * β)) := by rfl

/-- Entry evaluation for `symTridiagCorner`. -/
@[simp]
theorem symTridiagCorner_apply (N : ℕ) (η α β a b : ℝ) (i j : Fin N) :
    symTridiagCorner N η α β a b i j =
      if i = j then
        α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0)
      else if i.1 = j.1 + 1 ∨ i.1 + 1 = j.1 then Real.sqrt (η * β)
      else 0 := by
  rw [symTridiagCorner_def]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.symTridiag_apply_self]
    simp only [↓reduceIte]
  · by_cases h1 : i.1 = j.1 + 1
    · have hsub : (⟨j.1 + 1, by omega⟩ : Fin N) = i := Fin.ext h1.symm
      have hj_eq : (⟨j.1, by omega⟩ : Fin N) = j := Fin.ext rfl
      have heq := Matrix.symTridiag_pred
        (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0))
        (fun _ : Fin (N - 1) ↦ Real.sqrt (η * β)) ⟨j.1, by omega⟩
      rw [hsub, hj_eq] at heq
      simp only [hij, ↓reduceIte, h1, true_or, heq]
    · by_cases h2 : i.1 + 1 = j.1
      · have hi_eq : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
        have hsup : (⟨i.1 + 1, by omega⟩ : Fin N) = j := Fin.ext h2
        have heq := Matrix.symTridiag_succ
          (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0))
          (fun _ : Fin (N - 1) ↦ Real.sqrt (η * β)) ⟨i.1, by omega⟩
        rw [hi_eq, hsup] at heq
        simp only [hij, ↓reduceIte, h2, or_true, heq]
      · have heq := Matrix.symTridiag_eq_zero_of_dist_gt_one
          (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0))
          (fun _ : Fin (N - 1) ↦ Real.sqrt (η * β)) hij h2 (fun h ↦ h1 h.symm)
        simp only [hij, ↓reduceIte, h1, h2, or_self, heq]

/-- `symTridiagCorner` is Hermitian (real symmetric). -/
theorem isHermitian_symTridiagCorner (N : ℕ) (η α β a b : ℝ) :
    (symTridiagCorner N η α β a b).IsHermitian :=
  Matrix.isHermitian_symTridiag N _ _

/-- The perturbed real symmetric tridiagonal matrix `\tilde{T}_N^{(a, b)}` whose `(j, j + 1)` and
`(j + 1, j)` entries are `√((β + ε_{β, j}) * (η + ε_{η, j + 1}))`, constructed via
`Matrix.symTridiag`. -/
noncomputable def perturbedSymTridiagCorner (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.symTridiag N
    (fun i : Fin N ↦ α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0) + εα i)
    (fun j : Fin (N - 1) ↦
      Real.sqrt ((β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩)))

/-- Unfolding lemma for `perturbedSymTridiagCorner`. -/
theorem perturbedSymTridiagCorner_def (N : ℕ) (η α β a b : ℝ) (εη εα εβ : Fin N → ℝ) :
    perturbedSymTridiagCorner N η α β a b εη εα εβ = Matrix.symTridiag N
      (fun i : Fin N ↦ α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0) + εα i)
      (fun j : Fin (N - 1) ↦
        Real.sqrt ((β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩))) := by rfl

/-- Entry evaluation for `perturbedSymTridiagCorner`. -/
@[simp]
theorem perturbedSymTridiagCorner_apply (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) (i j : Fin N) :
    perturbedSymTridiagCorner N η α β a b εη εα εβ i j =
      if i = j then
        α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0) + εα i
      else if i.1 = j.1 + 1 then
        Real.sqrt ((β + εβ j) * (η + εη i))
      else if i.1 + 1 = j.1 then
        Real.sqrt ((β + εβ i) * (η + εη j))
      else 0 := by
  rw [perturbedSymTridiagCorner_def]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.symTridiag_apply_self]
    simp only [↓reduceIte]
  · by_cases h1 : i.1 = j.1 + 1
    · simp only [hij, ↓reduceIte, h1]
      have hj0 : j.1 < N - 1 := by omega
      have hpred := Matrix.symTridiag_pred
        (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0) + εα x)
        (fun m : Fin (N - 1) ↦
          Real.sqrt ((β + εβ ⟨m.1, by omega⟩) * (η + εη ⟨m.1 + 1, by omega⟩)))
        ⟨j.1, hj0⟩
      have hmat : Matrix.symTridiag N
          (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0) + εα x)
          (fun m : Fin (N - 1) ↦
            Real.sqrt ((β + εβ ⟨m.1, by omega⟩) * (η + εη ⟨m.1 + 1, by omega⟩))) i j =
          Matrix.symTridiag N
          (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0) + εα x)
          (fun m : Fin (N - 1) ↦
            Real.sqrt ((β + εβ ⟨m.1, by omega⟩) * (η + εη ⟨m.1 + 1, by omega⟩)))
            ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩ := by
        congr 1; exact Fin.ext h1
      rw [hmat, hpred]
      have hf1 : β + εβ ⟨(⟨j.1, hj0⟩ : Fin (N - 1)).1, by omega⟩ = β + εβ j :=
        congrArg (fun x ↦ β + εβ x) (Fin.ext rfl)
      have hf2 : η + εη ⟨(⟨j.1, hj0⟩ : Fin (N - 1)).1 + 1, by omega⟩ = η + εη i :=
        congrArg (fun x ↦ η + εη x) (Fin.ext h1.symm)
      rw [hf1, hf2]
    · by_cases h2 : i.1 + 1 = j.1
      · simp only [hij, ↓reduceIte, h1, h2]
        have hi0 : i.1 < N - 1 := by omega
        have hsucc := Matrix.symTridiag_succ
          (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0) + εα x)
          (fun m : Fin (N - 1) ↦
            Real.sqrt ((β + εβ ⟨m.1, by omega⟩) * (η + εη ⟨m.1 + 1, by omega⟩)))
          ⟨i.1, hi0⟩
        have hmat : Matrix.symTridiag N
            (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0) + εα x)
            (fun m : Fin (N - 1) ↦
              Real.sqrt ((β + εβ ⟨m.1, by omega⟩) * (η + εη ⟨m.1 + 1, by omega⟩))) i j =
            Matrix.symTridiag N
            (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0) + εα x)
            (fun m : Fin (N - 1) ↦
              Real.sqrt ((β + εβ ⟨m.1, by omega⟩) * (η + εη ⟨m.1 + 1, by omega⟩)))
              ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
          congr 1; exact Fin.ext h2.symm
        rw [hmat, hsucc]
        have hf1 : β + εβ ⟨(⟨i.1, hi0⟩ : Fin (N - 1)).1, by omega⟩ = β + εβ i :=
          congrArg (fun x ↦ β + εβ x) (Fin.ext rfl)
        have hf2 : η + εη ⟨(⟨i.1, hi0⟩ : Fin (N - 1)).1 + 1, by omega⟩ = η + εη j :=
          congrArg (fun x ↦ η + εη x) (Fin.ext h2)
        rw [hf1, hf2]
      · have heq := Matrix.symTridiag_eq_zero_of_dist_gt_one
          (fun x : Fin N ↦ α + (if x.1 = 0 then a else 0) + (if x.1 + 1 = N then b else 0) + εα x)
          (fun m : Fin (N - 1) ↦
            Real.sqrt ((β + εβ ⟨m.1, by omega⟩) * (η + εη ⟨m.1 + 1, by omega⟩)))
          hij h2 (fun h ↦ h1 h.symm)
        simp only [hij, ↓reduceIte, h1, h2, heq]

/-- `perturbedSymTridiagCorner` is Hermitian (real symmetric). -/
theorem isHermitian_perturbedSymTridiagCorner (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) :
    (perturbedSymTridiagCorner N η α β a b εη εα εβ).IsHermitian :=
  Matrix.isHermitian_symTridiag N _ _

/-- The symmetric tridiagonal perturbation matrix `E = \tilde{T}_N^{(a, b)} - A`. -/
noncomputable def tridiagPerturbation (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  perturbedSymTridiagCorner N η α β a b εη εα εβ - symTridiagCorner N η α β a b

/-- Unfolding lemma for `tridiagPerturbation`. -/
theorem tridiagPerturbation_def (N : ℕ) (η α β a b : ℝ) (εη εα εβ : Fin N → ℝ) :
    tridiagPerturbation N η α β a b εη εα εβ =
      perturbedSymTridiagCorner N η α β a b εη εα εβ - symTridiagCorner N η α β a b := by rfl

/-- `tridiagPerturbation` expressed directly as `Matrix.symTridiag`. -/
theorem tridiagPerturbation_eq_symTridiag (N : ℕ) (η α β a b : ℝ) (εη εα εβ : Fin N → ℝ) :
    tridiagPerturbation N η α β a b εη εα εβ =
      Matrix.symTridiag N εα fun j : Fin (N - 1) ↦
        Real.sqrt ((β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩)) -
          Real.sqrt (η * β) := by
  rw [tridiagPerturbation_def, perturbedSymTridiagCorner_def, symTridiagCorner_def,
    Matrix.symTridiag_sub]
  congr 1
  ext i
  dsimp only [Pi.sub_apply]
  ring

/-- `tridiagPerturbation` is Hermitian (real symmetric). -/
theorem isHermitian_tridiagPerturbation (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) :
    (tridiagPerturbation N η α β a b εη εα εβ).IsHermitian :=
  (isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ).sub
    (isHermitian_symTridiagCorner N η α β a b)

/-- Entry evaluation for `tridiagPerturbation`. -/
@[simp]
theorem tridiagPerturbation_apply (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ) (i j : Fin N) :
    tridiagPerturbation N η α β a b εη εα εβ i j =
      if i = j then εα i
      else if i.1 = j.1 + 1 then
        Real.sqrt ((β + εβ j) * (η + εη i)) - Real.sqrt (η * β)
      else if i.1 + 1 = j.1 then
        Real.sqrt ((β + εβ i) * (η + εη j)) - Real.sqrt (η * β)
      else 0 := by
  simp only [tridiagPerturbation_def, Matrix.sub_apply, perturbedSymTridiagCorner_apply,
    symTridiagCorner_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    split_ifs
    all_goals first | (simp; done) | exfalso; tauto

end Matrices

/-! ### 2. Unperturbed Eigenvalues, Eigenvectors, and Stability Constants -/

section SpectralDefinitions

/-- The `k`-th eigenvalue (`0`-indexed by `k : Fin N`, corresponding to 1-based index `k.1 + 1`)
of the gauge capacitance matrix `ODE.gaugeCapMat N γ ℓ s` (repaired from `cos (k π / N)` in
`\label{eq: eigenvalues capmat}` to `cos ((k - 1) π / N)`): `λ_0 = 0` and
`λ_k = (γ / s) * coth (γ * ℓ / 2) + (2 * |γ| / s) * (exp (γ * ℓ / 2) / |exp (γ * ℓ) - 1|) *
cos (k * π / N)` for `1 ≤ k < N`. -/
noncomputable def gaugeEig (N : ℕ) (γ ℓ s : ℝ) (k : Fin N) : ℝ :=
  if k.1 = 0 then 0
  else (γ / s) * Real.coth (γ * ℓ / 2) +
    (2 * |γ| / s) * (Real.exp (γ * ℓ / 2) / |Real.exp (γ * ℓ) - 1|) *
      Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))

/-- Unfolding lemma for `gaugeEig`. -/
theorem gaugeEig_def (N : ℕ) (γ ℓ s : ℝ) (k : Fin N) :
    gaugeEig N γ ℓ s k =
      if k.1 = 0 then 0
      else (γ / s) * Real.coth (γ * ℓ / 2) +
        (2 * |γ| / s) * (Real.exp (γ * ℓ / 2) / |Real.exp (γ * ℓ) - 1|) *
          Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ)) := by rfl

/-- Evaluation of `gaugeEig` at `k = 0`. -/
@[simp]
theorem gaugeEig_zero (N : ℕ) (γ ℓ s : ℝ) (hN : 0 < N) :
    gaugeEig N γ ℓ s ⟨0, hN⟩ = 0 := by rfl

/-- The literal expression printed in `\label{eq: eigenvalues capmat}` (`\label{thm:gauge}`(i)),
using `cos ((k.1 + 1) * π / N)` (representing 1-based index `k ∈ {2, ..., N}`). -/
noncomputable def gaugeEigSourceLiteral (N : ℕ) (γ ℓ s : ℝ) (k : Fin N) : ℝ :=
  if k.1 = 0 then 0
  else (γ / s) * Real.coth (γ * ℓ / 2) +
    (2 * |γ| / s) * (Real.exp (γ * ℓ / 2) / |Real.exp (γ * ℓ) - 1|) *
      Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))

/-- Unfolding lemma for `gaugeEigSourceLiteral`. -/
theorem gaugeEigSourceLiteral_def (N : ℕ) (γ ℓ s : ℝ) (k : Fin N) :
    gaugeEigSourceLiteral N γ ℓ s k =
      if k.1 = 0 then 0
      else (γ / s) * Real.coth (γ * ℓ / 2) +
        (2 * |γ| / s) * (Real.exp (γ * ℓ / 2) / |Real.exp (γ * ℓ) - 1|) *
          Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by rfl

/-- The `k`-th unperturbed eigenvalue `λ_k` (`0`-indexed by `k : Fin N`, corresponding to
1-based index `k.1 + 1`) of `T_N^{(η, β)}`: `λ_0 = 0` and
`λ_k = α + 2 * √(η * β) * cos (π * k / N)` for `k ≥ 1`. -/
noncomputable def unperturbedEig (N : ℕ) (η α β : ℝ) (k : Fin N) : ℝ :=
  if k.1 = 0 then 0
  else α + 2 * Real.sqrt (η * β) * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ))

/-- Unfolding lemma for `unperturbedEig`. -/
theorem unperturbedEig_def (N : ℕ) (η α β : ℝ) (k : Fin N) :
    unperturbedEig N η α β k =
      if k.1 = 0 then 0
      else α + 2 * Real.sqrt (η * β) * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) := by rfl

/-- Evaluation of `unperturbedEig` at `k = 0`. -/
@[simp]
theorem unperturbedEig_zero (N : ℕ) (η α β : ℝ) (hN : 0 < N) :
    unperturbedEig N η α β ⟨0, hN⟩ = 0 := by rfl

/-- Evaluation of `unperturbedEig` for `k.1 ≠ 0`. -/
theorem unperturbedEig_of_ne_zero (N : ℕ) (η α β : ℝ) {k : Fin N} (hk : k.1 ≠ 0) :
    unperturbedEig N η α β k =
      α + 2 * Real.sqrt (η * β) * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) := by
  simp only [unperturbedEig_def, hk, ↓reduceIte]

/-- Signed unperturbed eigenvalue associated with `unperturbedEigvec N η β k` for any `η * β > 0`:
equals `unperturbedEig N η α β k` when `0 < η` and `α - 2 * √(η * β) * cos (π * k / N)` when
`η < 0`. -/
noncomputable def signedUnperturbedEig (N : ℕ) (η α β : ℝ) (k : Fin N) : ℝ :=
  if k.1 = 0 then 0
  else α + 2 * (if 0 < η then 1 else -1) * Real.sqrt (η * β) *
    Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ))

/-- Unfolding lemma for `signedUnperturbedEig`. -/
theorem signedUnperturbedEig_def (N : ℕ) (η α β : ℝ) (k : Fin N) :
    signedUnperturbedEig N η α β k =
      if k.1 = 0 then 0
      else α + 2 * (if 0 < η then 1 else -1) * Real.sqrt (η * β) *
        Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) := by rfl

/-- For `0 < η`, `signedUnperturbedEig` coincides with `unperturbedEig`. -/
theorem signedUnperturbedEig_of_pos (N : ℕ) {η : ℝ} (hη : 0 < η) (α β : ℝ) (k : Fin N) :
    signedUnperturbedEig N η α β k = unperturbedEig N η α β k := by
  simp only [signedUnperturbedEig_def, unperturbedEig_def, hη, ↓reduceIte, mul_one]

/-- Evaluation of `signedUnperturbedEig` at `k = 0`. -/
@[simp]
theorem signedUnperturbedEig_zero (N : ℕ) (η α β : ℝ) (hN : 0 < N) :
    signedUnperturbedEig N η α β ⟨0, hN⟩ = 0 := by rfl

/-- The trigonometric factor `p_j(λ_k)` (`0`-indexed by `j : ℕ` and `k : Fin N`) appearing in
the explicit eigenvectors of `T_N^{(η, β)}`:
`p_j(λ_k) = η * sin ((j + 1) * k * π / N) - η * √(η / β) * sin (j * k * π / N)`. -/
noncomputable def eigPolyFactor (N : ℕ) (η β : ℝ) (k : Fin N) (j : ℕ) : ℝ :=
  η * Real.sin (((j + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) -
    η * Real.sqrt (η / β) * Real.sin ((j : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ))

/-- Unfolding lemma for `eigPolyFactor`. -/
theorem eigPolyFactor_def (N : ℕ) (η β : ℝ) (k : Fin N) (j : ℕ) :
    eigPolyFactor N η β k j =
      η * Real.sin (((j + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) -
        η * Real.sqrt (η / β) * Real.sin ((j : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) := by rfl

/-- The explicit unperturbed eigenvector `x_k` (`0`-indexed by `k : Fin N`) of `T_N^{(η, β)}`:
`x_0 = 1` (all-ones vector) and `x_k^{(j)} = (√(η / β))^j * p_j(λ_k)` for `k ≥ 1`. -/
noncomputable def unperturbedEigvec (N : ℕ) (η β : ℝ) (k : Fin N) : Fin N → ℝ :=
  fun j ↦ if k.1 = 0 then 1 else (Real.sqrt (η / β)) ^ j.1 * eigPolyFactor N η β k j.1

/-- Unfolding lemma for `unperturbedEigvec`. -/
theorem unperturbedEigvec_def (N : ℕ) (η β : ℝ) (k : Fin N) (j : Fin N) :
    unperturbedEigvec N η β k j =
      if k.1 = 0 then 1 else (Real.sqrt (η / β)) ^ j.1 * eigPolyFactor N η β k j.1 := by rfl

/-- At `k = 0`, `unperturbedEigvec` is the constant all-ones vector. -/
@[simp]
theorem unperturbedEigvec_zero (N : ℕ) (η β : ℝ) (hN : 0 < N) :
    unperturbedEigvec N η β ⟨0, hN⟩ = fun _ ↦ 1 := by
  ext j; rw [unperturbedEigvec_def]; rfl

/-- For `k.1 ≠ 0`, entry `j` of `unperturbedEigvec` equals `(√(η / β))^j * eigPolyFactor`. -/
theorem unperturbedEigvec_of_ne_zero (N : ℕ) (η β : ℝ) {k : Fin N} (hk : k.1 ≠ 0) (j : Fin N) :
    unperturbedEigvec N η β k j = (Real.sqrt (η / β)) ^ j.1 * eigPolyFactor N η β k j.1 := by
  simp only [unperturbedEigvec_def, hk, ↓reduceIte]

/-- The maximum entrywise perturbation magnitude
`ε = max_{j} max (|ε_{η, j}|, max (|ε_{α, j}|, |ε_{β, j}|))`. -/
def perturbationLevel {N : ℕ} [NeZero N] (εη εα εβ : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |εη j| (max |εα j| |εβ j|)

/-- Unfolding lemma for `perturbationLevel`. -/
theorem perturbationLevel_def {N : ℕ} [NeZero N] (εη εα εβ : Fin N → ℝ) :
    perturbationLevel εη εα εβ =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |εη j| (max |εα j| |εβ j|) := by rfl

/-- `perturbationLevel` is nonnegative. -/
theorem perturbationLevel_nonneg {N : ℕ} [NeZero N] (εη εα εβ : Fin N → ℝ) :
    0 ≤ perturbationLevel εη εα εβ := by
  let j₀ : Fin N := 0
  have h0 : |εη j₀| ≤ max |εη j₀| (max |εα j₀| |εβ j₀|) := le_max_left _ _
  have h1 : max |εη j₀| (max |εα j₀| |εβ j₀|) ≤ perturbationLevel εη εα εβ := by
    rw [perturbationLevel_def]
    exact Finset.le_sup' (fun j ↦ max |εη j| (max |εα j| |εβ j|)) (Finset.mem_univ j₀)
  exact le_trans (abs_nonneg (εη j₀)) (le_trans h0 h1)

/-- Each entrywise perturbation is bounded by `perturbationLevel`. -/
theorem abs_le_perturbationLevel {N : ℕ} [NeZero N] (εη εα εβ : Fin N → ℝ) (j : Fin N) :
    |εη j| ≤ perturbationLevel εη εα εβ ∧
    |εα j| ≤ perturbationLevel εη εα εβ ∧
    |εβ j| ≤ perturbationLevel εη εα εβ := by
  have hle : max |εη j| (max |εα j| |εβ j|) ≤ perturbationLevel εη εα εβ := by
    rw [perturbationLevel_def]
    exact Finset.le_sup' (fun i ↦ max |εη i| (max |εα i| |εβ i|)) (Finset.mem_univ j)
  refine ⟨le_trans (le_max_left _ _) hle,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle⟩

/-- The source eigenvalue stability constant
`C_1(η, β, ε) = (|β| + |η| + ε) / √(β * η) + 1`. -/
noncomputable def eigStabConst (η β ε : ℝ) : ℝ :=
  (|β| + |η| + ε) / Real.sqrt (β * η) + 1

/-- Unfolding lemma for `eigStabConst`. -/
theorem eigStabConst_def (η β ε : ℝ) :
    eigStabConst η β ε = (|β| + |η| + ε) / Real.sqrt (β * η) + 1 := by rfl

/-- The corrected eigenvalue stability constant
`C_1'(η, β, ε) = 2 * (|β| + |η| + ε) / √(β * η) + 1`, accounting for the lower bound
`√((β + ε_β)(η + ε_η)) + √(β * η) ≥ √(β * η)` in the off-diagonal difference quotient. -/
noncomputable def eigStabConstSharp (η β ε : ℝ) : ℝ :=
  2 * (|β| + |η| + ε) / Real.sqrt (β * η) + 1

/-- Unfolding lemma for `eigStabConstSharp`. -/
theorem eigStabConstSharp_def (η β ε : ℝ) :
    eigStabConstSharp η β ε = 2 * (|β| + |η| + ε) / Real.sqrt (β * η) + 1 := by rfl

/-- The source eigenvector stability constant
`C_2^{src}(η, β, ε) = (|β| + |η| + ε) / (2 * √(β * η)) + 1` printed in
`\label{thm:eigenvectorstability1}`. -/
noncomputable def eigvecStabConstTwoSource (η β ε : ℝ) : ℝ :=
  (|β| + |η| + ε) / (2 * Real.sqrt (β * η)) + 1

/-- Unfolding lemma for `eigvecStabConstTwoSource`. -/
theorem eigvecStabConstTwoSource_def (η β ε : ℝ) :
    eigvecStabConstTwoSource η β ε = (|β| + |η| + ε) / (2 * Real.sqrt (β * η)) + 1 := by rfl

/-- Corrected constant `C_2'(η, β, ε) = eigStabConstSharp η β ε` bounding `|ε_k| / ε` in the
eigenvector perturbation recurrence. -/
noncomputable def eigvecStabConstTwo (η β ε : ℝ) : ℝ :=
  eigStabConstSharp η β ε

/-- Unfolding lemma for `eigvecStabConstTwo`. -/
theorem eigvecStabConstTwo_def (η β ε : ℝ) :
    eigvecStabConstTwo η β ε = eigStabConstSharp η β ε := by rfl

/-- Constant `C_3(η, β, ε) = (1 + 2 * C_2 * s + s^2) * (1 + s)` with `s = √(η / β)` from the
inhomogeneous term `I_1` of the eigenvector perturbation recurrence. -/
noncomputable def eigvecStabConstThree (η β ε : ℝ) : ℝ :=
  let s := Real.sqrt (η / β)
  (1 + 2 * eigvecStabConstTwo η β ε * s + s ^ 2) * (1 + s)

/-- Unfolding lemma for `eigvecStabConstThree`. -/
theorem eigvecStabConstThree_def (η β ε : ℝ) :
    eigvecStabConstThree η β ε =
      (1 + 2 * eigvecStabConstTwo η β ε * Real.sqrt (η / β) + Real.sqrt (η / β) ^ 2) *
        (1 + Real.sqrt (η / β)) := by rfl

/-- The half-coefficient `B_k = |cos (k * π / N)| + C_2 * ε / √(η * β)` of the three-term
recurrence for `M_j`. -/
noncomputable def recurrenceHalfCoeff (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  |Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| +
    eigvecStabConstTwo η β ε * ε / Real.sqrt (η * β)

/-- Unfolding lemma for `recurrenceHalfCoeff`. -/
theorem recurrenceHalfCoeff_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    recurrenceHalfCoeff N η β ε k =
      |Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| +
        eigvecStabConstTwo η β ε * ε / Real.sqrt (η * β) := by rfl

/-- The positive characteristic root `r_{k, +} = B_k + √(B_k^2 + 1)` of `r^2 = 2 * B_k * r + 1`. -/
noncomputable def charRootPlus (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  let b := recurrenceHalfCoeff N η β ε k
  b + Real.sqrt (b ^ 2 + 1)

/-- Unfolding lemma for `charRootPlus`. -/
theorem charRootPlus_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    charRootPlus N η β ε k =
      recurrenceHalfCoeff N η β ε k + Real.sqrt (recurrenceHalfCoeff N η β ε k ^ 2 + 1) := by rfl

/-- The negative characteristic root `r_{k, -} = B_k - √(B_k^2 + 1)` of `r^2 = 2 * B_k * r + 1`. -/
noncomputable def charRootMinus (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  let b := recurrenceHalfCoeff N η β ε k
  b - Real.sqrt (b ^ 2 + 1)

/-- Unfolding lemma for `charRootMinus`. -/
theorem charRootMinus_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    charRootMinus N η β ε k =
      recurrenceHalfCoeff N η β ε k - Real.sqrt (recurrenceHalfCoeff N η β ε k ^ 2 + 1) := by rfl

/-- The initial majorant `M_1` in the eigenvector perturbation recurrence. -/
noncomputable def recurrenceInitOne (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  let s := Real.sqrt (η / β)
  let c2 := eigvecStabConstTwo η β ε
  s * (1 + s) * (2 * c2 + s) + s + 2 * recurrenceHalfCoeff N η β ε k

/-- Unfolding lemma for `recurrenceInitOne`. -/
theorem recurrenceInitOne_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    recurrenceInitOne N η β ε k =
      Real.sqrt (η / β) * (1 + Real.sqrt (η / β)) *
        (2 * eigvecStabConstTwo η β ε + Real.sqrt (η / β)) +
        Real.sqrt (η / β) + 2 * recurrenceHalfCoeff N η β ε k := by rfl

/-- The shift `ζ = C_3 / (2 * B_k)` reducing the inhomogeneous recurrence for `M_j` to a
homogeneous recurrence for `M_j + ζ`. -/
noncomputable def recurrenceShiftZeta (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  eigvecStabConstThree η β ε / (2 * recurrenceHalfCoeff N η β ε k)

/-- Unfolding lemma for `recurrenceShiftZeta`. -/
theorem recurrenceShiftZeta_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    recurrenceShiftZeta N η β ε k =
      eigvecStabConstThree η β ε / (2 * recurrenceHalfCoeff N η β ε k) := by rfl

/-- The coefficient `a_+` of `r_{k, +}^j` in the closed-form solution for `M_j + ζ`. -/
noncomputable def recurrenceConstAPlus (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  let z := recurrenceShiftZeta N η β ε k
  let m1 := recurrenceInitOne N η β ε k
  ((m1 + z) - charRootMinus N η β ε k * (1 + z)) /
    (charRootPlus N η β ε k - charRootMinus N η β ε k)

/-- Unfolding lemma for `recurrenceConstAPlus`. -/
theorem recurrenceConstAPlus_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    recurrenceConstAPlus N η β ε k =
      ((recurrenceInitOne N η β ε k + recurrenceShiftZeta N η β ε k) -
          charRootMinus N η β ε k * (1 + recurrenceShiftZeta N η β ε k)) /
        (charRootPlus N η β ε k - charRootMinus N η β ε k) := by rfl

/-- The coefficient `a_-` of `r_{k, -}^j` in the closed-form solution for `M_j + ζ`. -/
noncomputable def recurrenceConstAMinus (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  let z := recurrenceShiftZeta N η β ε k
  let m1 := recurrenceInitOne N η β ε k
  (charRootPlus N η β ε k * (1 + z) - (m1 + z)) /
    (charRootPlus N η β ε k - charRootMinus N η β ε k)

/-- Unfolding lemma for `recurrenceConstAMinus`. -/
theorem recurrenceConstAMinus_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    recurrenceConstAMinus N η β ε k =
      (charRootPlus N η β ε k * (1 + recurrenceShiftZeta N η β ε k) -
          (recurrenceInitOne N η β ε k + recurrenceShiftZeta N η β ε k)) /
        (charRootPlus N η β ε k - charRootMinus N η β ε k) := by rfl

/-- The bound factor `ζ_{k, j}` on `|s^j * δ_j(λ_k)| / ε`. -/
noncomputable def eigvecBoundFactor (N : ℕ) (η β ε : ℝ) (k : Fin N) (j : ℕ) : ℝ :=
  (Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|))) ^ j *
    (recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
      recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j -
      recurrenceShiftZeta N η β ε k)

/-- Unfolding lemma for `eigvecBoundFactor`. -/
theorem eigvecBoundFactor_def (N : ℕ) (η β ε : ℝ) (k : Fin N) (j : ℕ) :
    eigvecBoundFactor N η β ε k j =
      (Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|))) ^ j *
        (recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
          recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j -
          recurrenceShiftZeta N η β ε k) := by rfl

/-- The exponential spatial decay factor
`q_k = √(η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|)) * r_{k, +}` governing mode `k` in
`\label{equ:eigenvectorstability3}`. -/
noncomputable def modeDecayRate (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℝ :=
  Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|)) * charRootPlus N η β ε k

/-- Unfolding lemma for `modeDecayRate`. -/
theorem modeDecayRate_def (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    modeDecayRate N η β ε k =
      Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|)) *
        charRootPlus N η β ε k := by rfl

end SpectralDefinitions

end Papers.arxiv_2308_06124
