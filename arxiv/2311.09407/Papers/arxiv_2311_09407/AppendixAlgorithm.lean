module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Paulin Fuente, Carlos Manuel López
   Arellano, Jaime Manuel Cabrera, "Singular Lagrangians and the Faddeev-Jackiw Formalism in
   Classical Mechanics", arXiv:2311.09407 (v2), https://arxiv.org/abs/2311.09407, DOI:
   https://doi.org/10.1007/s10773-024-05626-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09407.PendulumSpringsConstraint

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.ConstraintReduction
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Variational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix: Symbolic Construction of the Faddeev–Jackiw Matrix and Section 2.2 Verification

Formalization under standard Lean axioms of the Appendix (*Faddeev-Jackiw Code in Wolfram
Mathematica for Regular Systems*, lines 598–705) of Jorge Paulin Fuente, Carlos Manuel López
Arellano, and Jaime Manuel Cabrera, *Singular Lagrangians and the Faddeev-Jackiw Formalism in
Classical Mechanics* (`Main.tex`, `arXiv:2311.09407v2`).

## Main declarations

- **Piecewise triangular Faddeev–Jackiw entry operator**: `faddeevJackiwOperator`,
  `faddeevJackiwOperator_def`, `faddeevJackiwOperator_diag`, `faddeevJackiwOperator_of_gt`,
  `faddeevJackiwOperator_of_lt`, `faddeevJackiwOperator_skew`,
  `faddeevJackiwOperator_eq_faddeevJackiwMatrix`, `of_faddeevJackiwOperator`.
- **Symbolic Faddeev–Jackiw matrix and inversion procedures**: `faddeevJackiwMatrixAlgorithm`,
  `faddeevJackiwMatrixAlgorithm_fst`, `faddeevJackiwMatrixAlgorithm_snd_of_det_ne_zero`,
  `faddeevJackiwMatrixAlgorithm_snd_of_det_eq_zero`, `faddeevJackiwMatrixAlgorithm_eq_some_iff`,
  `faddeevJackiwMatrixAlgorithm_eq_none_iff`, and the dimension-checked wrapper
  `faddeevJackiwMatrixChecked` with `faddeevJackiwMatrixChecked_self`,
  `faddeevJackiwMatrixChecked_of_eq`, `faddeevJackiwMatrixChecked_of_ne`,
  `faddeevJackiwMatrixChecked_eq_none_iff`, and `faddeevJackiwMatrixChecked_eq_some_iff`.
- **Singular 5D pendulum-springs verification**:
  `faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm0`,
  `faddeevJackiwMatrixChecked_pendulumSpringsOneForm0`, together with the notebook screenshot
  variant `pendulumSpringsScreenshotOneForm0`, `pendulumSpringsScreenshotSymplectic0`,
  `faddeevJackiwMatrix_pendulumSpringsScreenshotOneForm0`,
  `det_pendulumSpringsScreenshotSymplectic0`, and
  `faddeevJackiwMatrixAlgorithm_pendulumSpringsScreenshotOneForm0`.
- **Extended nonsingular 6D pendulum-springs verification**:
  `appendixExtendedBlockA`, `appendixExtendedSymplecticMatrix`, `appendixExtendedInverseBlock`,
  `appendixExtendedInverseMatrix`, `faddeevJackiwMatrix_pendulumSpringsOneForm1_eq_appendix`,
  `appendix_det_faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_zero`,
  `faddeevJackiwBracketMatrix_pendulumSpringsOneForm1_eq_appendix`,
  `faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1`,
  `faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1_explicit`,
  `appendixExtendedInverseBlock_on_branch`, and
  `exists_appendix_pendulumSpringsOneForm1_benchmark`.

## Source correspondence

From `Main.tex` (`arXiv:2311.09407v2`, Appendix, lines 598–705):
- Algorithm 1, lines 609–617 & Figure `\label{codefaddeev}` (`fjmcode1.pdf`):
  `faddeevJackiwOperator`, `faddeevJackiwOperator_eq_faddeevJackiwMatrix`,
  `of_faddeevJackiwOperator`.
- Algorithm 1, lines 619–629 & Figure `\label{codefaddeev1}` (`FJMcode.pdf`):
  `faddeevJackiwMatrixAlgorithm`, `faddeevJackiwMatrixChecked`,
  `faddeevJackiwMatrixAlgorithm_eq_some_iff`, `faddeevJackiwMatrixAlgorithm_eq_none_iff`.
- Lines 657–673 & Figures `\label{codefaddeev2-1}`–`\label{codefaddeev2-2}` (`fjvars5.pdf`,
  `fjmcode5.pdf`): `faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm0` (and screenshot variant
  `pendulumSpringsScreenshotOneForm0`, where `p_2 l \cos x_3` appears in place of
  `p_2 l \sin x_3`, likewise yielding a singular symplectic matrix and empty inverse `{}`).
- Lines 675–703 & Figures `\label{codefaddeev3}`–`\label{codefaddeev5}` (`fjvars.pdf`,
  `fjmcode3.pdf`, `fjmcode4.pdf`): `faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1`,
  `faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1_explicit`, and
  `appendixExtendedInverseBlock_on_branch` confirming agreement with `\label{FJ1}`.
-/

public section

namespace Papers.arxiv_2311_09407

open Dynamics PaperLib.Dynamics
open scoped Matrix

private lemma app_diff_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  differentiableAt_apply (𝕜 := ℝ) j x

private lemma app_pd_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hij]; simp [hij]

private lemma app_diff_cos {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ Real.cos (y j)) x :=
  Real.differentiableAt_cos.comp x (app_diff_coord j x)

private lemma app_pd_cos {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ Real.cos (y j)) x =
      if i = j then -Real.sin (x j) else 0 := by
  change partialDeriv i (Real.cos ∘ fun y : Fin n → ℝ ↦ y j) x = _
  rw [partialDeriv_comp_real i Real.differentiableAt_cos (app_diff_coord j x), Real.deriv_cos,
    app_pd_coord]
  split_ifs <;> ring

private lemma app_fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma app_fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

private lemma app_fin6_block3_cases (K : Fin (5 + 1)) :
    K = Fin.castAdd 3 (0 : Fin 3) ∨ K = Fin.castAdd 3 (1 : Fin 3) ∨
      K = Fin.castAdd 3 (2 : Fin 3) ∨ K = (0 : Fin 3).addNat 3 ∨
      K = (1 : Fin 3).addNat 3 ∨ K = (2 : Fin 3).addNat 3 := by
  fin_cases K <;> decide

private lemma app_fin6_bnw_cases (K : Fin (5 + 1)) :
    K = Fin.castAdd 1 0 ∨ K = Fin.castAdd 1 1 ∨ K = Fin.castAdd 1 2 ∨
      K = Fin.castAdd 1 3 ∨ K = Fin.castAdd 1 4 ∨ K = Fin.natAdd 5 0 := by
  fin_cases K <;> decide

/-! ### 1. Piecewise triangular `FaddeevJackiwOperator` -/

section Operator

/-- Piecewise triangular Faddeev–Jackiw matrix-entry operator separating the diagonal case `i = j`,
the lower-triangular branch `j < i`, and the upper-triangular branch `i < j`. -/
noncomputable def faddeevJackiwOperator {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if i = j then 0
  else if j < i then -(partialDeriv j (fun y ↦ a y i) ξ - partialDeriv i (fun y ↦ a y j) ξ)
  else partialDeriv i (fun y ↦ a y j) ξ - partialDeriv j (fun y ↦ a y i) ξ

theorem faddeevJackiwOperator_def {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ)
    (i j : Fin n) :
    faddeevJackiwOperator a ξ i j =
      if i = j then 0
      else if j < i then -(partialDeriv j (fun y ↦ a y i) ξ - partialDeriv i (fun y ↦ a y j) ξ)
      else partialDeriv i (fun y ↦ a y j) ξ - partialDeriv j (fun y ↦ a y i) ξ := (rfl)

/-- Diagonal entries of `faddeevJackiwOperator` vanish identically. -/
theorem faddeevJackiwOperator_diag {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ)
    (i : Fin n) :
    faddeevJackiwOperator a ξ i i = 0 := by
  rw [faddeevJackiwOperator_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Lower-triangular evaluation rule of `faddeevJackiwOperator` when `j < i`. -/
theorem faddeevJackiwOperator_of_gt {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ)
    {i j : Fin n} (hji : j < i) :
    faddeevJackiwOperator a ξ i j =
      -(partialDeriv j (fun y ↦ a y i) ξ - partialDeriv i (fun y ↦ a y j) ξ) := by
  have hne : i ≠ j := ne_of_gt hji
  rw [faddeevJackiwOperator_def]
  simp [hne, hji]

/-- Upper-triangular evaluation rule of `faddeevJackiwOperator` when `i < j`. -/
theorem faddeevJackiwOperator_of_lt {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) :
    faddeevJackiwOperator a ξ i j =
      partialDeriv i (fun y ↦ a y j) ξ - partialDeriv j (fun y ↦ a y i) ξ := by
  have hne : i ≠ j := ne_of_lt hij
  have hnot : ¬ j < i := not_lt_of_gt hij
  rw [faddeevJackiwOperator_def]
  simp [hne, hnot]

/-- Entrywise agreement between the piecewise triangular operator `faddeevJackiwOperator` and the
exterior curl `faddeevJackiwMatrix`. -/
@[simp, grind =]
theorem faddeevJackiwOperator_eq_faddeevJackiwMatrix {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin n → ℝ) (i j : Fin n) :
    faddeevJackiwOperator a ξ i j = faddeevJackiwMatrix a ξ i j := by
  rw [faddeevJackiwOperator_def, faddeevJackiwMatrix_apply]
  split_ifs with hij hji
  · subst hij; exact (sub_self _).symm
  · ring
  · rfl

/-- Assembling `faddeevJackiwOperator a ξ` into a matrix yields `faddeevJackiwMatrix a ξ`. -/
theorem of_faddeevJackiwOperator {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    Matrix.of (faddeevJackiwOperator a ξ) = faddeevJackiwMatrix a ξ := by
  ext i j
  rw [Matrix.of_apply, faddeevJackiwOperator_eq_faddeevJackiwMatrix]

/-- Skew-symmetry of `faddeevJackiwOperator` under index transposition. -/
theorem faddeevJackiwOperator_skew {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ)
    (i j : Fin n) :
    faddeevJackiwOperator a ξ j i = -faddeevJackiwOperator a ξ i j := by
  rw [faddeevJackiwOperator_eq_faddeevJackiwMatrix, faddeevJackiwOperator_eq_faddeevJackiwMatrix,
    faddeevJackiwMatrix_apply, faddeevJackiwMatrix_apply]
  ring

end Operator

/-! ### 2. Symbolic `FaddeevJackiwMatrix` inversion and dimension-checked procedures -/

section Algorithm

/-- Symbolic Faddeev–Jackiw matrix construction and conditional inversion procedure: assembles
`fjm = Matrix.of (faddeevJackiwOperator a ξ)` and returns `(fjm, some fjm⁻¹)` when `fjm.det ≠ 0`
and `(fjm, none)` when `fjm.det = 0`. -/
noncomputable def faddeevJackiwMatrixAlgorithm {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ × Option (Matrix (Fin n) (Fin n) ℝ) :=
  let fjm := Matrix.of (faddeevJackiwOperator a ξ)
  @ite _ (fjm.det ≠ 0) (Classical.propDecidable _) (fjm, some fjm⁻¹) (fjm, none)

theorem faddeevJackiwMatrixAlgorithm_def {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    faddeevJackiwMatrixAlgorithm a ξ =
      let fjm := Matrix.of (faddeevJackiwOperator a ξ)
      @ite _ (fjm.det ≠ 0) (Classical.propDecidable _) (fjm, some fjm⁻¹) (fjm, none) := (rfl)

/-- The first output component of `faddeevJackiwMatrixAlgorithm a ξ` is unconditionally
`faddeevJackiwMatrix a ξ`. -/
@[simp, grind =]
theorem faddeevJackiwMatrixAlgorithm_fst {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    (faddeevJackiwMatrixAlgorithm a ξ).1 = faddeevJackiwMatrix a ξ := by
  classical
  rw [faddeevJackiwMatrixAlgorithm_def]
  dsimp only
  rw [of_faddeevJackiwOperator]
  split_ifs <;> rfl

/-- When `(faddeevJackiwMatrix a ξ).det ≠ 0`, the second output component of
`faddeevJackiwMatrixAlgorithm a ξ` returns `some (faddeevJackiwBracketMatrix a ξ)`. -/
theorem faddeevJackiwMatrixAlgorithm_snd_of_det_ne_zero {n : ℕ} {a : (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin n → ℝ} (h : (faddeevJackiwMatrix a ξ).det ≠ 0) :
    (faddeevJackiwMatrixAlgorithm a ξ).2 = some (faddeevJackiwBracketMatrix a ξ) := by
  classical
  rw [faddeevJackiwMatrixAlgorithm_def]
  dsimp only
  rw [of_faddeevJackiwOperator, ← faddeevJackiwBracketMatrix_def]
  simp [h]

/-- When `(faddeevJackiwMatrix a ξ).det = 0`, the second output component of
`faddeevJackiwMatrixAlgorithm a ξ` returns `none`. -/
theorem faddeevJackiwMatrixAlgorithm_snd_of_det_eq_zero {n : ℕ} {a : (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin n → ℝ} (h : (faddeevJackiwMatrix a ξ).det = 0) :
    (faddeevJackiwMatrixAlgorithm a ξ).2 = none := by
  classical
  rw [faddeevJackiwMatrixAlgorithm_def]
  dsimp only
  rw [of_faddeevJackiwOperator]
  simp [h]

/-- Full pair evaluation of `faddeevJackiwMatrixAlgorithm` on nonsingular points. -/
theorem faddeevJackiwMatrixAlgorithm_of_det_ne_zero {n : ℕ} {a : (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin n → ℝ} (h : (faddeevJackiwMatrix a ξ).det ≠ 0) :
    faddeevJackiwMatrixAlgorithm a ξ =
      (faddeevJackiwMatrix a ξ, some (faddeevJackiwBracketMatrix a ξ)) :=
  Prod.ext (faddeevJackiwMatrixAlgorithm_fst a ξ)
    (faddeevJackiwMatrixAlgorithm_snd_of_det_ne_zero h)

/-- Full pair evaluation of `faddeevJackiwMatrixAlgorithm` on singular points. -/
theorem faddeevJackiwMatrixAlgorithm_of_det_eq_zero {n : ℕ} {a : (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin n → ℝ} (h : (faddeevJackiwMatrix a ξ).det = 0) :
    faddeevJackiwMatrixAlgorithm a ξ = (faddeevJackiwMatrix a ξ, none) :=
  Prod.ext (faddeevJackiwMatrixAlgorithm_fst a ξ)
    (faddeevJackiwMatrixAlgorithm_snd_of_det_eq_zero h)

/-- Soundness and completeness of the nonsingular `some` branch of
`faddeevJackiwMatrixAlgorithm`. -/
theorem faddeevJackiwMatrixAlgorithm_eq_some_iff {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin n → ℝ) (F J : Matrix (Fin n) (Fin n) ℝ) :
    faddeevJackiwMatrixAlgorithm a ξ = (F, some J) ↔
      F = faddeevJackiwMatrix a ξ ∧ F.det ≠ 0 ∧ J = faddeevJackiwBracketMatrix a ξ ∧
        F * J = 1 ∧ J * F = 1 := by
  rw [Prod.ext_iff, faddeevJackiwMatrixAlgorithm_fst]
  by_cases hdet : (faddeevJackiwMatrix a ξ).det = 0
  · rw [faddeevJackiwMatrixAlgorithm_snd_of_det_eq_zero hdet]
    constructor
    · rintro ⟨_, hnone⟩; cases hnone
    · rintro ⟨rfl, hne, -⟩; exact absurd hdet hne
  · rw [faddeevJackiwMatrixAlgorithm_snd_of_det_ne_zero hdet]
    constructor
    · rintro ⟨hF, hJ⟩
      subst hF
      injection hJ with hJ'
      subst hJ'
      have hu : IsUnit (faddeevJackiwMatrix a ξ).det := Ne.isUnit hdet
      refine ⟨rfl, hdet, rfl, ?_, ?_⟩
      · rw [faddeevJackiwBracketMatrix_def, Matrix.mul_nonsing_inv _ hu]
      · rw [faddeevJackiwBracketMatrix_def, Matrix.nonsing_inv_mul _ hu]
    · rintro ⟨rfl, _, rfl, -, -⟩
      exact ⟨rfl, rfl⟩

/-- Soundness and completeness of the singular `none` branch of `faddeevJackiwMatrixAlgorithm`. -/
theorem faddeevJackiwMatrixAlgorithm_eq_none_iff {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    faddeevJackiwMatrixAlgorithm a ξ = (F, none) ↔
      F = faddeevJackiwMatrix a ξ ∧ F.det = 0 := by
  rw [Prod.ext_iff, faddeevJackiwMatrixAlgorithm_fst]
  by_cases hdet : (faddeevJackiwMatrix a ξ).det = 0
  · rw [faddeevJackiwMatrixAlgorithm_snd_of_det_eq_zero hdet]
    constructor
    · rintro ⟨hF, _⟩; subst hF; exact ⟨rfl, hdet⟩
    · rintro ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
  · rw [faddeevJackiwMatrixAlgorithm_snd_of_det_ne_zero hdet]
    constructor
    · rintro ⟨_, hsome⟩; cases hsome
    · rintro ⟨rfl, hzero⟩; exact absurd hzero hdet

/-- Length-guarded wrapper modeling the outer dimension check comparing the length `m` of the
one-form list against the length `n` of the coordinate list: returns `none` (unevaluated) when
`m ≠ n`, and `some (faddeevJackiwMatrixAlgorithm (h ▸ a) ξ)` when `h : m = n`. -/
noncomputable def faddeevJackiwMatrixChecked (m n : ℕ) (a : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) :
    Option (Matrix (Fin n) (Fin n) ℝ × Option (Matrix (Fin n) (Fin n) ℝ)) :=
  if h : m = n then some (faddeevJackiwMatrixAlgorithm (h ▸ a) ξ) else none

theorem faddeevJackiwMatrixChecked_def (m n : ℕ) (a : (Fin n → ℝ) → Fin m → ℝ) (ξ : Fin n → ℝ) :
    faddeevJackiwMatrixChecked m n a ξ =
      if h : m = n then some (faddeevJackiwMatrixAlgorithm (h ▸ a) ξ) else none := (rfl)

/-- On matching dimensions `m = n`, `faddeevJackiwMatrixChecked` evaluates
`faddeevJackiwMatrixAlgorithm`. -/
@[simp, grind =]
theorem faddeevJackiwMatrixChecked_self (n : ℕ) (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    faddeevJackiwMatrixChecked n n a ξ = some (faddeevJackiwMatrixAlgorithm a ξ) := by
  rw [faddeevJackiwMatrixChecked_def]
  simp

/-- When `h : m = n`, `faddeevJackiwMatrixChecked m n a ξ` evaluates
`some (faddeevJackiwMatrixAlgorithm (h ▸ a) ξ)`. -/
theorem faddeevJackiwMatrixChecked_of_eq {m n : ℕ} (h : m = n) (a : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) :
    faddeevJackiwMatrixChecked m n a ξ = some (faddeevJackiwMatrixAlgorithm (h ▸ a) ξ) := by
  subst h
  exact faddeevJackiwMatrixChecked_self m a ξ

/-- When `m ≠ n`, `faddeevJackiwMatrixChecked m n a ξ` returns `none` (unevaluated). -/
theorem faddeevJackiwMatrixChecked_of_ne {m n : ℕ} (h : m ≠ n) (a : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) :
    faddeevJackiwMatrixChecked m n a ξ = none := by
  rw [faddeevJackiwMatrixChecked_def]
  simp [h]

/-- `faddeevJackiwMatrixChecked m n a ξ` returns `none` if and only if `m ≠ n`. -/
theorem faddeevJackiwMatrixChecked_eq_none_iff (m n : ℕ) (a : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) :
    faddeevJackiwMatrixChecked m n a ξ = none ↔ m ≠ n := by
  rw [faddeevJackiwMatrixChecked_def]
  split_ifs with h <;> simp [h]

/-- `faddeevJackiwMatrixChecked m n a ξ` returns `some res` if and only if `m = n` and
`faddeevJackiwMatrixAlgorithm` evaluates to `res`. -/
theorem faddeevJackiwMatrixChecked_eq_some_iff (m n : ℕ) (a : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ)
    (res : Matrix (Fin n) (Fin n) ℝ × Option (Matrix (Fin n) (Fin n) ℝ)) :
    faddeevJackiwMatrixChecked m n a ξ = some res ↔
      ∃ h : m = n, faddeevJackiwMatrixAlgorithm (h ▸ a) ξ = res := by
  rw [faddeevJackiwMatrixChecked_def]
  split_ifs with h
  · subst h
    simp
  · constructor
    · intro hc; cases hc
    · rintro ⟨heq, _⟩; exact absurd heq h

end Algorithm

/-! ### 3. Singular 5D pendulum-springs verification and notebook screenshot variant -/

section Singular5DVerification

/-- On the initial 5-dimensional pendulum-springs one-form `pendulumSpringsOneForm0 l`,
`faddeevJackiwMatrixAlgorithm` returns `(pendulumSpringsSymplectic0 l ξ, none)` for all `l` and
`ξ`, confirming that the initial symplectic matrix is singular and produces an empty inverse. -/
theorem faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    faddeevJackiwMatrixAlgorithm (pendulumSpringsOneForm0 l) ξ =
      (pendulumSpringsSymplectic0 l ξ, none) := by
  have hdet : (faddeevJackiwMatrix (pendulumSpringsOneForm0 l) ξ).det = 0 := by
    rw [faddeevJackiwMatrix_pendulumSpringsOneForm0]
    exact det_pendulumSpringsSymplectic0 l ξ
  rw [faddeevJackiwMatrixAlgorithm_of_det_eq_zero hdet,
    faddeevJackiwMatrix_pendulumSpringsOneForm0]

/-- Dimension-checked execution on `pendulumSpringsOneForm0 l` succeeds on length `5 = 5` and
returns `(pendulumSpringsSymplectic0 l ξ, none)`. -/
theorem faddeevJackiwMatrixChecked_pendulumSpringsOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    faddeevJackiwMatrixChecked 5 5 (pendulumSpringsOneForm0 l) ξ =
      some (pendulumSpringsSymplectic0 l ξ, none) := by
  rw [faddeevJackiwMatrixChecked_self, faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm0]

/-- Notebook screenshot variant of the initial 5-dimensional one-form in which the third component
is entered with `cos(ξ 2)` in both momentum terms:
`![ξ 3, ξ 4, ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.cos (ξ 2), 0, 0]`. -/
noncomputable def pendulumSpringsScreenshotOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![ξ 3, ξ 4, ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.cos (ξ 2), 0, 0]

theorem pendulumSpringsScreenshotOneForm0_def (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsScreenshotOneForm0 l ξ =
      ![ξ 3, ξ 4, ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.cos (ξ 2), 0, 0] := (rfl)

@[simp, grind =]
theorem pendulumSpringsScreenshotOneForm0_apply (l : ℝ) (ξ : Fin 5 → ℝ) (i : Fin 5) :
    pendulumSpringsScreenshotOneForm0 l ξ i =
      (![ξ 3, ξ 4, ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.cos (ξ 2), 0, 0] : Fin 5 → ℝ) i :=
  (rfl)

/-- Explicit $5 \times 5$ symplectic matrix produced by `pendulumSpringsScreenshotOneForm0 l`. -/
noncomputable def pendulumSpringsScreenshotSymplectic0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, -1, 0;
     0, 0, 0, 0, -1;
     0, 0, 0, -l * Real.cos (ξ 2), -l * Real.cos (ξ 2);
     1, 0, l * Real.cos (ξ 2), 0, 0;
     0, 1, l * Real.cos (ξ 2), 0, 0]

theorem pendulumSpringsScreenshotSymplectic0_def (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsScreenshotSymplectic0 l ξ =
      !![0, 0, 0, -1, 0;
         0, 0, 0, 0, -1;
         0, 0, 0, -l * Real.cos (ξ 2), -l * Real.cos (ξ 2);
         1, 0, l * Real.cos (ξ 2), 0, 0;
         0, 1, l * Real.cos (ξ 2), 0, 0] := (rfl)

@[simp, grind =]
theorem pendulumSpringsScreenshotSymplectic0_apply (l : ℝ) (ξ : Fin 5 → ℝ) (i j : Fin 5) :
    pendulumSpringsScreenshotSymplectic0 l ξ i j =
      (!![0, 0, 0, -1, 0;
          0, 0, 0, 0, -1;
          0, 0, 0, -l * Real.cos (ξ 2), -l * Real.cos (ξ 2);
          1, 0, l * Real.cos (ξ 2), 0, 0;
          0, 1, l * Real.cos (ξ 2), 0, 0] : Matrix (Fin 5) (Fin 5) ℝ) i j := (rfl)

private lemma app_pd_screenshotOneForm0_two (l : ℝ) (ξ : Fin 5 → ℝ) (i : Fin 5) :
    partialDeriv i (fun y : Fin 5 → ℝ ↦
      y 3 * l * Real.cos (y 2) + y 4 * l * Real.cos (y 2)) ξ =
      (![0, 0, -(ξ 3 + ξ 4) * l * Real.sin (ξ 2),
        l * Real.cos (ξ 2), l * Real.cos (ξ 2)] : Fin 5 → ℝ) i := by
  have hsum : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y 3 + y 4) ξ :=
    (app_diff_coord 3 ξ).fun_add (app_diff_coord 4 ξ)
  rw [show (fun y : Fin 5 → ℝ ↦ y 3 * l * Real.cos (y 2) + y 4 * l * Real.cos (y 2)) =
      fun y ↦ l * ((y 3 + y 4) * Real.cos (y 2)) from funext fun y ↦ by ring,
    partialDeriv_const_mul, partialDeriv_mul i hsum (app_diff_cos 2 ξ),
    partialDeriv_add i (app_diff_coord 3 ξ) (app_diff_coord 4 ξ),
    app_pd_coord, app_pd_coord, app_pd_cos]
  rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring)

private lemma app_pd_screenshotOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) (i j : Fin 5) :
    partialDeriv i (fun y ↦ pendulumSpringsScreenshotOneForm0 l y j) ξ =
      (!![0, 0, 0, 0, 0;
          0, 0, 0, 0, 0;
          0, 0, -(ξ 3 + ξ 4) * l * Real.sin (ξ 2), 0, 0;
          1, 0, l * Real.cos (ξ 2), 0, 0;
          0, 1, l * Real.cos (ξ 2), 0, 0] : Matrix (Fin 5) (Fin 5) ℝ) i j := by
  rcases app_fin5_cases j with rfl | rfl | rfl | rfl | rfl
  · simp only [pendulumSpringsScreenshotOneForm0_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val, app_pd_coord]
    rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsScreenshotOneForm0_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val, app_pd_coord]
    rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsScreenshotOneForm0_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val, app_pd_screenshotOneForm0_two]
    rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsScreenshotOneForm0_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val, partialDeriv_const]
    rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsScreenshotOneForm0_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val, partialDeriv_const]
    rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp

/-- The Faddeev–Jackiw matrix of `pendulumSpringsScreenshotOneForm0 l` equals
`pendulumSpringsScreenshotSymplectic0 l`. -/
theorem faddeevJackiwMatrix_pendulumSpringsScreenshotOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    faddeevJackiwMatrix (pendulumSpringsScreenshotOneForm0 l) ξ =
      pendulumSpringsScreenshotSymplectic0 l ξ := by
  ext i j
  rw [faddeevJackiwMatrix_apply, app_pd_screenshotOneForm0, app_pd_screenshotOneForm0,
    pendulumSpringsScreenshotSymplectic0_apply]
  rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases app_fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; ring)

/-- `pendulumSpringsScreenshotSymplectic0 l ξ` has determinant `0` for all `l` and `ξ`. -/
theorem det_pendulumSpringsScreenshotSymplectic0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    (pendulumSpringsScreenshotSymplectic0 l ξ).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (pendulumSpringsScreenshotSymplectic0 l ξ).det := isUnit_iff_ne_zero.mpr hdet
  let v : Fin 5 → ℝ := ![-l * Real.cos (ξ 2), -l * Real.cos (ξ 2), 1, 0, 0]
  have hmul : (pendulumSpringsScreenshotSymplectic0 l ξ).mulVec v = 0 := by
    ext i
    rcases app_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.isValue,
        pendulumSpringsScreenshotSymplectic0_apply, Matrix.of_apply, Matrix.cons_val,
        Pi.zero_apply]; ring)
  have hv := congrArg (pendulumSpringsScreenshotSymplectic0 l ξ)⁻¹.mulVec hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hv
  have h2 := congrFun hv 2
  simp [v] at h2

/-- Executing `faddeevJackiwMatrixAlgorithm` on the screenshot variant
`pendulumSpringsScreenshotOneForm0 l` also returns
`(pendulumSpringsScreenshotSymplectic0 l ξ, none)` for all `l` and `ξ`. -/
theorem faddeevJackiwMatrixAlgorithm_pendulumSpringsScreenshotOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    faddeevJackiwMatrixAlgorithm (pendulumSpringsScreenshotOneForm0 l) ξ =
      (pendulumSpringsScreenshotSymplectic0 l ξ, none) := by
  have hdet : (faddeevJackiwMatrix (pendulumSpringsScreenshotOneForm0 l) ξ).det = 0 := by
    rw [faddeevJackiwMatrix_pendulumSpringsScreenshotOneForm0]
    exact det_pendulumSpringsScreenshotSymplectic0 l ξ
  rw [faddeevJackiwMatrixAlgorithm_of_det_eq_zero hdet,
    faddeevJackiwMatrix_pendulumSpringsScreenshotOneForm0]

end Singular5DVerification

/-! ### 4. Nonsingular 6D extended pendulum-springs verification -/

section Extended6DVerification

/-- Upper-right $3 \times 3$ block of the extended 6D pendulum-springs Faddeev–Jackiw matrix on
coordinates `z = (x, y, θ, p_x, p_y, λ) : Fin (5 + 1) → ℝ`. -/
noncomputable def appendixExtendedBlockA (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 2 * k * l * Real.cos (z 2);
     0, -1, 2 * k * l * Real.sin (z 2);
     -l * Real.cos (z 2), -l * Real.sin (z 2),
       2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2))]

theorem appendixExtendedBlockA_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    appendixExtendedBlockA k l z =
      !![-1, 0, 2 * k * l * Real.cos (z 2);
         0, -1, 2 * k * l * Real.sin (z 2);
         -l * Real.cos (z 2), -l * Real.sin (z 2),
           2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2))] := (rfl)

/-- Extended $6 \times 6$ skew-symmetric Faddeev–Jackiw matrix assembled as
`antiDiagSkewMatrix (appendixExtendedBlockA k l z)` on `Fin (5 + 1)`. -/
noncomputable def appendixExtendedSymplecticMatrix (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin (5 + 1)) (Fin (5 + 1)) ℝ :=
  antiDiagSkewMatrix (appendixExtendedBlockA k l z)

theorem appendixExtendedSymplecticMatrix_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    appendixExtendedSymplecticMatrix k l z =
      antiDiagSkewMatrix (appendixExtendedBlockA k l z) := (rfl)

/-- Explicit $6 \times 6$ entry table of `appendixExtendedSymplecticMatrix k l z`. -/
theorem appendixExtendedSymplecticMatrix_eq (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    appendixExtendedSymplecticMatrix k l z =
      !![0, 0, 0, -1, 0, 2 * k * l * Real.cos (z 2);
         0, 0, 0, 0, -1, 2 * k * l * Real.sin (z 2);
         0, 0, 0, -l * Real.cos (z 2), -l * Real.sin (z 2),
           2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2));
         1, 0, l * Real.cos (z 2), 0, 0, 0;
         0, 1, l * Real.sin (z 2), 0, 0, 0;
         -2 * k * l * Real.cos (z 2), -2 * k * l * Real.sin (z 2),
           -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)), 0, 0, 0] := by
  ext K L
  rw [appendixExtendedSymplecticMatrix_def]
  rcases app_fin6_block3_cases K with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases app_fin6_block3_cases L with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (rw [antiDiagSkewMatrix_castAdd_castAdd]; simp)
    | (rw [antiDiagSkewMatrix_castAdd_addNat, appendixExtendedBlockA_def]; simp)
    | (rw [antiDiagSkewMatrix_addNat_castAdd, appendixExtendedBlockA_def]; simp)
    | (rw [antiDiagSkewMatrix_addNat_addNat]; simp)

/-- The Faddeev–Jackiw matrix of `pendulumSpringsOneForm1 k l` equals
`appendixExtendedSymplecticMatrix k l z`. -/
theorem faddeevJackiwMatrix_pendulumSpringsOneForm1_eq_appendix (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z =
      appendixExtendedSymplecticMatrix k l z := by
  rw [pendulumSpringsOneForm1_def, appendixExtendedSymplecticMatrix_eq]
  ext K L
  rcases app_fin6_bnw_cases K with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases app_fin6_bnw_cases L with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd,
         faddeevJackiwMatrix_pendulumSpringsOneForm0, pendulumSpringsSymplectic0_apply]
       simp [bnwPhys_apply])
    | (rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd,
         partialDeriv_pendulumSpringsConstraintVec]
       simp [bnwPhys_apply])
    | (rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd,
         partialDeriv_pendulumSpringsConstraintVec]
       simp [bnwPhys_apply])
    | (rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd]
       simp)

/-- Upper-right $3 \times 3$ block of the inverse Faddeev–Jackiw matrix for the extended 6D
pendulum-springs system. -/
noncomputable def appendixExtendedInverseBlock (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let D := l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)
  !![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) / D,
     -(l * Real.sin (z 2) * Real.cos (z 2)) / D,
     -Real.cos (z 2) / (2 * k * D);
     -(l * Real.sin (z 2) * Real.cos (z 2)) / D,
     (l * Real.cos (z 2) ^ 2 + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)) / D,
     -Real.sin (z 2) / (2 * k * D);
     Real.cos (z 2) / D,
     Real.sin (z 2) / D,
     1 / (2 * k * l * D)]

theorem appendixExtendedInverseBlock_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    appendixExtendedInverseBlock k l z =
      let D := l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)
      !![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) / D,
         -(l * Real.sin (z 2) * Real.cos (z 2)) / D,
         -Real.cos (z 2) / (2 * k * D);
         -(l * Real.sin (z 2) * Real.cos (z 2)) / D,
         (l * Real.cos (z 2) ^ 2 + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)) / D,
         -Real.sin (z 2) / (2 * k * D);
         Real.cos (z 2) / D,
         Real.sin (z 2) / D,
         1 / (2 * k * l * D)] := (rfl)

/-- Extended $6 \times 6$ inverse Faddeev–Jackiw matrix assembled as
`antiDiagSkewMatrix (appendixExtendedInverseBlock k l z)` on `Fin (5 + 1)`. -/
noncomputable def appendixExtendedInverseMatrix (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin (5 + 1)) (Fin (5 + 1)) ℝ :=
  antiDiagSkewMatrix (appendixExtendedInverseBlock k l z)

theorem appendixExtendedInverseMatrix_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    appendixExtendedInverseMatrix k l z =
      antiDiagSkewMatrix (appendixExtendedInverseBlock k l z) := (rfl)

private lemma appendixExtendedBlockA_mul_transpose {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    appendixExtendedBlockA k l z * (appendixExtendedInverseBlock k l z).transpose = -1 := by
  have hcs := Real.cos_sq_add_sin_sq (z 2)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, appendixExtendedBlockA_def,
    appendixExtendedInverseBlock_def]
  dsimp only
  set D := l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) with hD_def
  rcases app_fin3_cases i with rfl | rfl | rfl <;>
    rcases app_fin3_cases j with rfl | rfl | rfl
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply_eq]
    field_simp [hk, hD]; rw [hD_def]; linear_combination -l * hcs
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
    field_simp [hk, hD]; ring
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
    field_simp [hk, hl, hD]; ring
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
    field_simp [hk, hD]; ring
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply_eq]
    field_simp [hk, hD]; rw [hD_def]; linear_combination -l * hcs
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
    field_simp [hk, hl, hD]; ring
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
    field_simp [hk, hD]; ring
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
    field_simp [hk, hD]; ring
  · simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      Matrix.neg_apply, Matrix.one_apply_eq]
    field_simp [hk, hl, hD]; rw [hD_def]; linear_combination -l * hcs

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0`, the
extended 6D Faddeev–Jackiw matrix `faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z` has
nonvanishing determinant. -/
theorem appendix_det_faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_zero {k l : ℝ}
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    (faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z).det ≠ 0 := by
  rw [faddeevJackiwMatrix_pendulumSpringsOneForm1_eq_appendix,
    appendixExtendedSymplecticMatrix_def]
  exact antiDiagSkewMatrix_det_ne_zero (appendixExtendedBlockA_mul_transpose hk hl hD)

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0`,
`faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l) z` equals
`appendixExtendedInverseMatrix k l z`. -/
theorem faddeevJackiwBracketMatrix_pendulumSpringsOneForm1_eq_appendix {k l : ℝ}
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l) z =
      appendixExtendedInverseMatrix k l z := by
  rw [faddeevJackiwBracketMatrix_def, faddeevJackiwMatrix_pendulumSpringsOneForm1_eq_appendix,
    appendixExtendedSymplecticMatrix_def, appendixExtendedInverseMatrix_def]
  exact antiDiagSkewMatrix_inv (appendixExtendedBlockA_mul_transpose hk hl hD)

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0`,
executing `faddeevJackiwMatrixAlgorithm` on `pendulumSpringsOneForm1 k l` takes the nonsingular
branch and returns `(faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z,
some (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l) z))`. -/
theorem faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1 {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    faddeevJackiwMatrixAlgorithm (pendulumSpringsOneForm1 k l) z =
      (faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z,
        some (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l) z)) :=
  faddeevJackiwMatrixAlgorithm_of_det_ne_zero
    (appendix_det_faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_zero hk hl hD)

/-- Explicit symbolic output of `faddeevJackiwMatrixAlgorithm (pendulumSpringsOneForm1 k l) z`
as `(appendixExtendedSymplecticMatrix k l z, some (appendixExtendedInverseMatrix k l z))`. -/
theorem faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1_explicit {k l : ℝ}
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    faddeevJackiwMatrixAlgorithm (pendulumSpringsOneForm1 k l) z =
      (appendixExtendedSymplecticMatrix k l z, some (appendixExtendedInverseMatrix k l z)) := by
  rw [faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1 hk hl hD,
    faddeevJackiwMatrix_pendulumSpringsOneForm1_eq_appendix,
    faddeevJackiwBracketMatrix_pendulumSpringsOneForm1_eq_appendix hk hl hD]

/-- Consistency of the symbolic `faddeevJackiwMatrixAlgorithm` inverse output with the polar
constraint-branch generalized Faddeev–Jackiw brackets when `r = Real.sqrt (z 0 ^ 2 + z 1 ^ 2)` is
positive, `Real.sin (z 2) = z 0 / r`, `Real.cos (z 2) = -z 1 / r`, `k ≠ 0`, `l ≠ 0`, and
`r + l ≠ 0`. -/
theorem appendixExtendedInverseBlock_on_branch {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) :
    let r := Real.sqrt (z 0 ^ 2 + z 1 ^ 2)
    0 < r → Real.sin (z 2) = z 0 / r → Real.cos (z 2) = -z 1 / r → r + l ≠ 0 →
      (faddeevJackiwMatrixAlgorithm (pendulumSpringsOneForm1 k l) z).2 =
        some (antiDiagSkewMatrix
          !![(r + l * z 0 ^ 2 / r ^ 2) / (r + l),
             (l * z 0 * z 1 / r ^ 2) / (r + l),
             z 1 / (2 * k * r * (r + l));
             (l * z 0 * z 1 / r ^ 2) / (r + l),
             (r + l * z 1 ^ 2 / r ^ 2) / (r + l),
             -z 0 / (2 * k * r * (r + l));
             -z 1 / (r * (r + l)),
             z 0 / (r * (r + l)),
             1 / (2 * k * l * (l + r))]) := by
  intro r hr hsin hcos hrl
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrsq : z 0 ^ 2 + z 1 ^ 2 = r ^ 2 :=
    (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  have hD_eq : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) = r + l := by
    rw [hsin, hcos]
    field_simp [hr0]
    linear_combination hrsq
  have hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0 := by rwa [hD_eq]
  rw [faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1_explicit hk hl hD,
    appendixExtendedInverseMatrix_def]
  dsimp only
  refine congrArg (fun M ↦ some (antiDiagSkewMatrix M)) ?_
  rw [appendixExtendedInverseBlock_def]
  dsimp only
  rw [hD_eq, hsin, hcos]
  ext i j
  rcases app_fin3_cases i with rfl | rfl | rfl <;>
    rcases app_fin3_cases j with rfl | rfl | rfl <;>
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]
  · field_simp [hr0, hrl]; linear_combination r * hrsq
  · field_simp [hr0, hrl]
  · field_simp [hk, hr0, hrl]
  · field_simp [hr0, hrl]
  · field_simp [hr0, hrl]; linear_combination r * hrsq
  · field_simp [hk, hr0, hrl]
  · field_simp [hr0, hrl]
  · field_simp [hr0, hrl]
  · rw [add_comm r l]

/-- Concrete positive-parameter benchmark (`k = 1`, `l = 1`, `z = ![0, 2, Real.pi, 0, 0, 0]`)
witnessing nonsingularity and explicit `some`-branch inversion of `pendulumSpringsOneForm1` on the
physical constraint surface. -/
theorem exists_appendix_pendulumSpringsOneForm1_benchmark :
    let z : Fin (5 + 1) → ℝ := ![0, 2, Real.pi, 0, 0, 0]
    pendulumSpringsConstraint 1 1 (bnwPhys z) = 0 ∧
      (faddeevJackiwMatrix (pendulumSpringsOneForm1 1 1) z).det ≠ 0 ∧
      faddeevJackiwMatrixAlgorithm (pendulumSpringsOneForm1 1 1) z =
        (faddeevJackiwMatrix (pendulumSpringsOneForm1 1 1) z,
          some (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 1 1) z)) ∧
      faddeevJackiwMatrixChecked 6 6 (pendulumSpringsOneForm1 1 1) z =
        some (appendixExtendedSymplecticMatrix 1 1 z, some (appendixExtendedInverseMatrix 1 1 z)) :=
  by
  intro z
  have hD : (1 : ℝ) + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0 := by
    simp [z, Real.sin_pi, Real.cos_pi]
    norm_num
  refine ⟨?_, appendix_det_faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_zero one_ne_zero
    one_ne_zero hD, faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1 one_ne_zero one_ne_zero hD,
    ?_⟩
  · simp [z, pendulumSpringsConstraint_apply, bnwPhys_apply, Real.sin_pi]
  · rw [faddeevJackiwMatrixChecked_self,
      faddeevJackiwMatrixAlgorithm_pendulumSpringsOneForm1_explicit one_ne_zero one_ne_zero hD]

end Extended6DVerification

end Papers.arxiv_2311_09407
