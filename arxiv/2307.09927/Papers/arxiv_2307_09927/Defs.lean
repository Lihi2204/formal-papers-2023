module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. S. Rakhimov, "Complete classification of
   two-dimensional associative and diassociative algebras over any basic field",
   arXiv:2307.09927v1, https://arxiv.org/abs/2307.09927v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Dialgebra.Basic
public import PaperLib.Algebra.Dialgebra.LeftSymmetric
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Structure Constants and Dialgebra Foundations

This module builds the paper-specific foundations for `arXiv:2307.09927v1` directly on the
canonical shared carriers from `PaperLib`:

- Two-dimensional structure-constant matrices `TwoDimAlgebra.StructMatrix F`, coordinate algebras
  `M.Alg`, standard basis `M.stdBasis`, basis-change action `M.changeBasis g`, and the
  isomorphism-orbit equivalence `M.nonempty_algEquiv_iff_exists_changeBasis` from
  `PaperLib.Algebra.TwoDimAlgebra.Basic`.
- Dialgebra classes `DialgebraRing`, `DialgebraModule`, `DiassociativeRing`, and `DialgebraEquiv`
  from `PaperLib.Algebra.Dialgebra.{Basic, LeftSymmetric}`.

## Main declarations

- `stabilizerMSC`, `algAutMulEquiv`: stabilizer subgroup in `GL (Fin 2) F` under `changeBasis`
  and its group isomorphism with `(M.Alg ≃ₙₐ[F] M.Alg)` (`(\ref{1})`, `main.tex:126`).
- `changeBasis_eq_iff`: explicit matrix-entry form `g * N = M * (g ⊗ g)` of `M.changeBasis g = N`
  (`(\ref{ISO1})`, `main.tex:130`).
- `IsAssocMSC`, `isAssocMSC_iff_poly`: associativity of `M.Alg` and the 12 polynomial equations
  `(\ref{GSEAs})` (`main.tex:565–586`).
- `Dialg2`, `IsDiasMSC`, `Dialg2.diassociativeRing`: two-dimensional dialgebras on
  `(A, B) : StructMatrix R × StructMatrix R` and the five diassociativity axioms `(\ref{DAA})`
  (`main.tex:185–208`).

## Formalization notes

- In `(\ref{DAA3})` (`main.tex:254`) and the AXIOM 5 header (`main.tex:1394`), the source prints
  `B(B \otimes I) - B(B \otimes I) = 0`; `IsDiasMSC` formalizes the intended fifth identity
  `B(B \otimes I) - B(I \otimes B) = 0` from `(\ref{DAA2})` (`main.tex:243`) and lines
  `1397–1406`.
- In `(\ref{SEAut3})` (`main.tex:1080`), the first equation prints `+\alpha_1 x` instead of
  `-\alpha_1 x` (formalized and disproved in `Automorphisms.lean`).
-/

public section

namespace Papers.arxiv_2307_09927

open Matrix TwoDimAlgebra TwoDimAlgebra.StructMatrix

section NonZeroAndEquiv

variable {F : Type*} [Field F]

/-- A `StructMatrix R` equals `StructMatrix.zero R` iff all eight entries vanish. -/
theorem structMatrix_eq_zero_iff {R : Type*} [Zero R] (M : StructMatrix R) :
    M = StructMatrix.zero R ↔
      M.α₁ = 0 ∧ M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0 ∧
      M.β₁ = 0 ∧ M.β₂ = 0 ∧ M.β₃ = 0 ∧ M.β₄ = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact StructMatrix.ext h1 h2 h3 h4 h5 h6 h7 h8

/-- `M.Alg` has non-trivial multiplication iff `M ≠ StructMatrix.zero F`. -/
theorem structMatrix_isNonZeroMul_iff_ne_zero (M : StructMatrix F) :
    NonAssocAlgebra.IsNonZeroMul M.Alg ↔ M ≠ StructMatrix.zero F := by
  rw [TwoDimAlgebra.StructMatrix.isNonZeroMul_alg_iff]
  simp only [ne_eq, structMatrix_eq_zero_iff]
  tauto

/-- Every `g : GL (Fin 2) F` has nonzero determinant `g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0`. -/
theorem gl_det_ne_zero (g : GL (Fin 2) F) : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := TwoDimAlgebra.gl2_mul_inv_entries g
  have hmul : (g 0 0 * g 1 1 - g 0 1 * g 1 0) *
      (g⁻¹ 0 0 * g⁻¹ 1 1 - g⁻¹ 0 1 * g⁻¹ 1 0) = 1 := by
    calc (g 0 0 * g 1 1 - g 0 1 * g 1 0) * (g⁻¹ 0 0 * g⁻¹ 1 1 - g⁻¹ 0 1 * g⁻¹ 1 0)
      _ = (g 0 0 * g⁻¹ 0 0 + g 0 1 * g⁻¹ 1 0) * (g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1) -
          (g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1) * (g 1 0 * g⁻¹ 0 0 + g 1 1 * g⁻¹ 1 0) := by ring
      _ = 1 := by rw [h00, h01, h10, h11]; ring
  intro hdet
  rw [hdet, zero_mul] at hmul
  exact zero_ne_one hmul

/-- Any `g : GL (Fin 2) F` equals `gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl_det_ne_zero g)`. -/
theorem gl_eq_gl2Mk (g : GL (Fin 2) F) :
    g = TwoDimAlgebra.gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl_det_ne_zero g) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TwoDimAlgebra.gl2Mk_0_0, TwoDimAlgebra.gl2Mk_0_1,
      TwoDimAlgebra.gl2Mk_1_0, TwoDimAlgebra.gl2Mk_1_1]

private theorem changeBasis_gl2Mk_match (a b c d : F) (hdet : a * d - b * c ≠ 0)
    (M : StructMatrix F) :
    let g := TwoDimAlgebra.gl2Mk a b c d hdet
    ((M.changeBasis g).α₁ = g⁻¹ 0 0 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
        M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
      g⁻¹ 0 1 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
        M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0)) ∧
    ((M.changeBasis g).α₂ = g⁻¹ 0 0 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
        M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
      g⁻¹ 0 1 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
        M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1)) ∧
    ((M.changeBasis g).α₃ = g⁻¹ 0 0 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
        M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
      g⁻¹ 0 1 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
        M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0)) ∧
    ((M.changeBasis g).α₄ = g⁻¹ 0 0 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
        M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
      g⁻¹ 0 1 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
        M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1)) ∧
    ((M.changeBasis g).β₁ = g⁻¹ 1 0 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
        M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
      g⁻¹ 1 1 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
        M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0)) ∧
    ((M.changeBasis g).β₂ = g⁻¹ 1 0 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
        M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
      g⁻¹ 1 1 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
        M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1)) ∧
    ((M.changeBasis g).β₃ = g⁻¹ 1 0 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
        M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
      g⁻¹ 1 1 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
        M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0)) ∧
    ((M.changeBasis g).β₄ = g⁻¹ 1 0 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
        M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
      g⁻¹ 1 1 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
        M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1)) := by
  dsimp only
  simp only [TwoDimAlgebra.gl2Mk_0_0, TwoDimAlgebra.gl2Mk_0_1,
    TwoDimAlgebra.gl2Mk_1_0, TwoDimAlgebra.gl2Mk_1_1,
    TwoDimAlgebra.gl2Mk_inv_0_0, TwoDimAlgebra.gl2Mk_inv_0_1,
    TwoDimAlgebra.gl2Mk_inv_1_0, TwoDimAlgebra.gl2Mk_inv_1_1,
    changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃, changeBasis_gl2Mk_α₄,
    changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃, changeBasis_gl2Mk_β₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem changeBasis_entries (g : GL (Fin 2) F) (M : StructMatrix F) :
    ((M.changeBasis g).α₁ = g⁻¹ 0 0 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
        M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
      g⁻¹ 0 1 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
        M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0)) ∧
    ((M.changeBasis g).α₂ = g⁻¹ 0 0 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
        M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
      g⁻¹ 0 1 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
        M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1)) ∧
    ((M.changeBasis g).α₃ = g⁻¹ 0 0 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
        M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
      g⁻¹ 0 1 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
        M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0)) ∧
    ((M.changeBasis g).α₄ = g⁻¹ 0 0 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
        M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
      g⁻¹ 0 1 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
        M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1)) ∧
    ((M.changeBasis g).β₁ = g⁻¹ 1 0 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
        M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
      g⁻¹ 1 1 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
        M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0)) ∧
    ((M.changeBasis g).β₂ = g⁻¹ 1 0 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
        M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
      g⁻¹ 1 1 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
        M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1)) ∧
    ((M.changeBasis g).β₃ = g⁻¹ 1 0 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
        M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
      g⁻¹ 1 1 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
        M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0)) ∧
    ((M.changeBasis g).β₄ = g⁻¹ 1 0 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
        M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
      g⁻¹ 1 1 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
        M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1)) := by
  simpa [← gl_eq_gl2Mk g] using
    changeBasis_gl2Mk_match (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl_det_ne_zero g) M

/-- Entry `α₁` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_α₁ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).α₁ = g⁻¹ 0 0 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
        M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
      g⁻¹ 0 1 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
        M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0) :=
  (changeBasis_entries g M).1

/-- Entry `α₂` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_α₂ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).α₂ = g⁻¹ 0 0 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
        M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
      g⁻¹ 0 1 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
        M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1) :=
  (changeBasis_entries g M).2.1

/-- Entry `α₃` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_α₃ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).α₃ = g⁻¹ 0 0 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
        M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
      g⁻¹ 0 1 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
        M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0) :=
  (changeBasis_entries g M).2.2.1

/-- Entry `α₄` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_α₄ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).α₄ = g⁻¹ 0 0 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
        M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
      g⁻¹ 0 1 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
        M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1) :=
  (changeBasis_entries g M).2.2.2.1

/-- Entry `β₁` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_β₁ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).β₁ = g⁻¹ 1 0 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
        M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
      g⁻¹ 1 1 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
        M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0) :=
  (changeBasis_entries g M).2.2.2.2.1

/-- Entry `β₂` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_β₂ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).β₂ = g⁻¹ 1 0 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
        M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
      g⁻¹ 1 1 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
        M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1) :=
  (changeBasis_entries g M).2.2.2.2.2.1

/-- Entry `β₃` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_β₃ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).β₃ = g⁻¹ 1 0 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
        M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
      g⁻¹ 1 1 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
        M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0) :=
  (changeBasis_entries g M).2.2.2.2.2.2.1

/-- Entry `β₄` of `M.changeBasis g` in terms of `g` and `g⁻¹`. -/
theorem changeBasis_β₄ (g : GL (Fin 2) F) (M : StructMatrix F) :
    (M.changeBasis g).β₄ = g⁻¹ 1 0 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
        M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
      g⁻¹ 1 1 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
        M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1) :=
  (changeBasis_entries g M).2.2.2.2.2.2.2

/-- Matrix-entry characterization `M.changeBasis g = N ↔ g * N = M * (g ⊗ g)` (`(\ref{ISO1})`,
`main.tex:130`). -/
theorem changeBasis_eq_iff (g : GL (Fin 2) F) (M N : StructMatrix F) :
    M.changeBasis g = N ↔
      (g 0 0 * N.α₁ + g 0 1 * N.β₁ =
        M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
          M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) ∧
      (g 0 0 * N.α₂ + g 0 1 * N.β₂ =
        M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
          M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) ∧
      (g 0 0 * N.α₃ + g 0 1 * N.β₃ =
        M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
          M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) ∧
      (g 0 0 * N.α₄ + g 0 1 * N.β₄ =
        M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
          M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) ∧
      (g 1 0 * N.α₁ + g 1 1 * N.β₁ =
        M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
          M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0) ∧
      (g 1 0 * N.α₂ + g 1 1 * N.β₂ =
        M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
          M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1) ∧
      (g 1 0 * N.α₃ + g 1 1 * N.β₃ =
        M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
          M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0) ∧
      (g 1 0 * N.α₄ + g 1 1 * N.β₄ =
        M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
          M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := TwoDimAlgebra.gl2_mul_inv_entries g
  obtain ⟨k00, k01, k10, k11⟩ := TwoDimAlgebra.gl2_inv_mul_entries g
  constructor
  · intro h
    rw [← h, changeBasis_α₁, changeBasis_α₂, changeBasis_α₃, changeBasis_α₄,
      changeBasis_β₁, changeBasis_β₂, changeBasis_β₃, changeBasis_β₄]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h00 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
          M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
        h01 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
          M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0)
    · linear_combination h00 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
          M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
        h01 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
          M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1)
    · linear_combination h00 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
          M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
        h01 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
          M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0)
    · linear_combination h00 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
          M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
        h01 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
          M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1)
    · linear_combination h10 * (M.α₁ * g 0 0 * g 0 0 + M.α₂ * g 0 0 * g 1 0 +
          M.α₃ * g 1 0 * g 0 0 + M.α₄ * g 1 0 * g 1 0) +
        h11 * (M.β₁ * g 0 0 * g 0 0 + M.β₂ * g 0 0 * g 1 0 +
          M.β₃ * g 1 0 * g 0 0 + M.β₄ * g 1 0 * g 1 0)
    · linear_combination h10 * (M.α₁ * g 0 0 * g 0 1 + M.α₂ * g 0 0 * g 1 1 +
          M.α₃ * g 1 0 * g 0 1 + M.α₄ * g 1 0 * g 1 1) +
        h11 * (M.β₁ * g 0 0 * g 0 1 + M.β₂ * g 0 0 * g 1 1 +
          M.β₃ * g 1 0 * g 0 1 + M.β₄ * g 1 0 * g 1 1)
    · linear_combination h10 * (M.α₁ * g 0 1 * g 0 0 + M.α₂ * g 0 1 * g 1 0 +
          M.α₃ * g 1 1 * g 0 0 + M.α₄ * g 1 1 * g 1 0) +
        h11 * (M.β₁ * g 0 1 * g 0 0 + M.β₂ * g 0 1 * g 1 0 +
          M.β₃ * g 1 1 * g 0 0 + M.β₄ * g 1 1 * g 1 0)
    · linear_combination h10 * (M.α₁ * g 0 1 * g 0 1 + M.α₂ * g 0 1 * g 1 1 +
          M.α₃ * g 1 1 * g 0 1 + M.α₄ * g 1 1 * g 1 1) +
        h11 * (M.β₁ * g 0 1 * g 0 1 + M.β₂ * g 0 1 * g 1 1 +
          M.β₃ * g 1 1 * g 0 1 + M.β₄ * g 1 1 * g 1 1)
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    ext
    · rw [changeBasis_α₁]
      linear_combination -g⁻¹ 0 0 * e1 - g⁻¹ 0 1 * e5 + k00 * N.α₁ + k01 * N.β₁
    · rw [changeBasis_α₂]
      linear_combination -g⁻¹ 0 0 * e2 - g⁻¹ 0 1 * e6 + k00 * N.α₂ + k01 * N.β₂
    · rw [changeBasis_α₃]
      linear_combination -g⁻¹ 0 0 * e3 - g⁻¹ 0 1 * e7 + k00 * N.α₃ + k01 * N.β₃
    · rw [changeBasis_α₄]
      linear_combination -g⁻¹ 0 0 * e4 - g⁻¹ 0 1 * e8 + k00 * N.α₄ + k01 * N.β₄
    · rw [changeBasis_β₁]
      linear_combination -g⁻¹ 1 0 * e1 - g⁻¹ 1 1 * e5 + k10 * N.α₁ + k11 * N.β₁
    · rw [changeBasis_β₂]
      linear_combination -g⁻¹ 1 0 * e2 - g⁻¹ 1 1 * e6 + k10 * N.α₂ + k11 * N.β₂
    · rw [changeBasis_β₃]
      linear_combination -g⁻¹ 1 0 * e3 - g⁻¹ 1 1 * e7 + k10 * N.α₃ + k11 * N.β₃
    · rw [changeBasis_β₄]
      linear_combination -g⁻¹ 1 0 * e4 - g⁻¹ 1 1 * e8 + k10 * N.α₄ + k11 * N.β₄

/-- Stabilizer subgroup of `M : StructMatrix F` in `GL (Fin 2) F` under `changeBasis`. -/
def stabilizerMSC (M : StructMatrix F) : Subgroup (GL (Fin 2) F) where
  carrier := {g : GL (Fin 2) F | M.changeBasis g = M}
  mul_mem' {g h} hg hh := by
    change M.changeBasis (g * h) = M
    rw [← changeBasis_mul, hg, hh]
  one_mem' := changeBasis_one M
  inv_mem' {g} hg := by
    change M.changeBasis g⁻¹ = M
    calc M.changeBasis g⁻¹ = (M.changeBasis g).changeBasis g⁻¹ := by rw [hg]
      _ = M.changeBasis (g * g⁻¹) := changeBasis_mul M g g⁻¹
      _ = M := by simp

@[simp] theorem mem_stabilizerMSC_iff (M : StructMatrix F) (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC M ↔ M.changeBasis g = M := Iff.rfl

private noncomputable def algEquivOfChangeBasis {M N : StructMatrix F} {g : GL (Fin 2) F}
    (h : M.changeBasis g = N) : N.Alg ≃ₙₐ[F] M.Alg where
  toFun v := ⟨g 0 0 * v.fst + g 0 1 * v.snd, g 1 0 * v.fst + g 1 1 * v.snd⟩
  invFun u := ⟨g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd, g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd⟩
  left_inv v := by
    change ⟨g⁻¹ 0 0 * (g 0 0 * v.fst + g 0 1 * v.snd) +
        g⁻¹ 0 1 * (g 1 0 * v.fst + g 1 1 * v.snd),
      g⁻¹ 1 0 * (g 0 0 * v.fst + g 0 1 * v.snd) +
        g⁻¹ 1 1 * (g 1 0 * v.fst + g 1 1 * v.snd)⟩ = v
    obtain ⟨k00, k01, k10, k11⟩ := TwoDimAlgebra.gl2_inv_mul_entries g
    ext <;> dsimp
    · linear_combination v.fst * k00 + v.snd * k01
    · linear_combination v.fst * k10 + v.snd * k11
  right_inv u := (M.changeBasisAlgEquiv g).left_inv u
  map_mul' v₁ v₂ := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := (changeBasis_eq_iff g M N).mp h
    ext <;> simp only [mul_fst, mul_snd]
    · linear_combination
        (v₁.fst * v₂.fst) * e1 + (v₁.fst * v₂.snd) * e2 +
        (v₁.snd * v₂.fst) * e3 + (v₁.snd * v₂.snd) * e4
    · linear_combination
        (v₁.fst * v₂.fst) * e5 + (v₁.fst * v₂.snd) * e6 +
        (v₁.snd * v₂.fst) * e7 + (v₁.snd * v₂.snd) * e8
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

private def algAutMatrix {M : StructMatrix F} (e : M.Alg ≃ₙₐ[F] M.Alg) :
    Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (e M.e₁).fst | 0, 1 => (e M.e₂).fst
    | 1, 0 => (e M.e₁).snd | 1, 1 => (e M.e₂).snd

private theorem algAutMatrix_apply (M : StructMatrix F) (e : M.Alg ≃ₙₐ[F] M.Alg) (v : M.Alg) :
    (e v).fst = algAutMatrix e 0 0 * v.fst + algAutMatrix e 0 1 * v.snd ∧
    (e v).snd = algAutMatrix e 1 0 * v.fst + algAutMatrix e 1 1 * v.snd := by
  have hlin : e v = v.fst • e M.e₁ + v.snd • e M.e₂ := by
    conv_lhs => rw [show v = v.fst • M.e₁ + v.snd • M.e₂ by ext <;> simp]
    simp [map_add, map_smul]
  constructor
  · have hf := congrArg Alg.fst hlin
    simpa [algAutMatrix, mul_comm] using hf
  · have hs := congrArg Alg.snd hlin
    simpa [algAutMatrix, mul_comm] using hs

private theorem algAutMatrix_mul (M : StructMatrix F) (e₁ e₂ : M.Alg ≃ₙₐ[F] M.Alg) :
    algAutMatrix (e₂.trans e₁) = algAutMatrix e₁ * algAutMatrix e₂ := by
  have h1 := algAutMatrix_apply M e₁ (e₂ M.e₁)
  have h2 := algAutMatrix_apply M e₁ (e₂ M.e₂)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [algAutMatrix, NonUnitalAlgEquiv.trans_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply]
  · exact h1.1
  · exact h2.1
  · exact h1.2
  · exact h2.2

private noncomputable def algAutToGL {M : StructMatrix F} (e : M.Alg ≃ₙₐ[F] M.Alg) :
    GL (Fin 2) F where
  val := algAutMatrix e
  inv := algAutMatrix e.symm
  val_inv := by
    rw [← algAutMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [algAutMatrix]
  inv_val := by
    rw [← algAutMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [algAutMatrix]

/-- Group isomorphism `(M.Alg ≃ₙₐ[F] M.Alg) ≃* stabilizerMSC M` (`(\ref{1})`, `main.tex:126`). -/
noncomputable def algAutMulEquiv (M : StructMatrix F) :
    (M.Alg ≃ₙₐ[F] M.Alg) ≃* stabilizerMSC M where
  toFun e := ⟨algAutToGL e, by
    rw [mem_stabilizerMSC_iff, changeBasis_eq_iff]
    let g := algAutToGL e
    have hf (x y : M.Alg) := congrArg Alg.fst (map_mul e x y)
    have hs (x y : M.Alg) := congrArg Alg.snd (map_mul e x y)
    have ha (x : M.Alg) := algAutMatrix_apply M e x
    have h00 := hf M.e₁ M.e₁
    have h01 := hf M.e₁ M.e₂
    have h10 := hf M.e₂ M.e₁
    have h11 := hf M.e₂ M.e₂
    have k00 := hs M.e₁ M.e₁
    have k01 := hs M.e₁ M.e₂
    have k10 := hs M.e₂ M.e₁
    have k11 := hs M.e₂ M.e₂
    rw [(ha (M.e₁ * M.e₁)).1] at h00
    rw [(ha (M.e₁ * M.e₂)).1] at h01
    rw [(ha (M.e₂ * M.e₁)).1] at h10
    rw [(ha (M.e₂ * M.e₂)).1] at h11
    rw [(ha (M.e₁ * M.e₁)).2] at k00
    rw [(ha (M.e₁ * M.e₂)).2] at k01
    rw [(ha (M.e₂ * M.e₁)).2] at k10
    rw [(ha (M.e₂ * M.e₂)).2] at k11
    simp only [e₁_mul_e₁, e₁_mul_e₂, e₂_mul_e₁, e₂_mul_e₂, mkVec_fst, mkVec_snd,
      mul_fst, mul_snd] at h00 h01 h10 h11 k00 k01 k10 k11
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using h00
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using h01
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using h10
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using h11
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using k00
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using k01
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using k10
    · simpa [g, algAutToGL, algAutMatrix, mul_assoc] using k11⟩
  invFun g := algEquivOfChangeBasis g.2
  left_inv e := by
    ext v
    · have ha := (algAutMatrix_apply M e v).1
      simpa [algEquivOfChangeBasis, algAutToGL, algAutMatrix] using ha.symm
    · have ha := (algAutMatrix_apply M e v).2
      simpa [algEquivOfChangeBasis, algAutToGL, algAutMatrix] using ha.symm
  right_inv g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [algAutToGL, algAutMatrix, algEquivOfChangeBasis]
  map_mul' e₁ e₂ := by
    ext i j
    have hmul : e₁ * e₂ = e₂.trans e₁ := rfl
    change (algAutToGL (e₁ * e₂)).1 i j = (algAutToGL e₁ * algAutToGL e₂).1 i j
    rw [hmul]
    exact congrFun (congrFun (algAutMatrix_mul M e₁ e₂) i) j

end NonZeroAndEquiv

section Associativity

variable {F : Type*} [Field F]

/-- Associativity predicate for a structure-constants matrix `M : StructMatrix F`. -/
@[expose] def IsAssocMSC (M : StructMatrix F) : Prop :=
  ∀ x y z : M.Alg, (x * y) * z = x * (y * z)

/-- Package an associative `M.Alg` as a `NonUnitalRing`. -/
abbrev algNonUnitalRing {M : StructMatrix F} (hM : IsAssocMSC M) : NonUnitalRing M.Alg where
  mul_assoc := hM

/-- Equivalence of `IsAssocMSC M` with the 12 polynomial equations `(\ref{GSEAs})`
(`main.tex:565–586`). -/
theorem isAssocMSC_iff_poly (M : StructMatrix F) :
    IsAssocMSC M ↔
      M.β₁ * (M.α₂ - M.α₃) = 0 ∧
      M.α₂ * M.β₂ - M.α₄ * M.β₁ = 0 ∧
      (M.α₁ - M.β₃) * M.α₂ - M.α₃ * (M.α₁ - M.β₂) = 0 ∧
      (M.α₁ - M.β₂) * M.α₄ - M.α₂ * (M.α₂ - M.β₄) = 0 ∧
      M.α₃ * M.β₃ - M.α₄ * M.β₁ = 0 ∧
      M.α₄ * (M.β₂ - M.β₃) = 0 ∧
      (M.α₁ - M.β₃) * M.α₄ - M.α₃ * (M.α₃ - M.β₄) = 0 ∧
      M.α₄ * (M.α₂ - M.α₃) = 0 ∧
      M.β₁ * (M.β₂ - M.β₃) = 0 ∧
      (M.α₂ - M.β₄) * M.β₁ - M.β₂ * (M.α₁ - M.β₂) = 0 ∧
      (M.α₃ - M.β₄) * M.β₁ - M.β₃ * (M.α₁ - M.β₃) = 0 ∧
      (M.α₃ - M.β₄) * M.β₂ - M.β₃ * (M.α₂ - M.β₄) = 0 := by
  constructor
  · intro h
    have h000 := congrArg Alg.fst (h M.e₁ M.e₁ M.e₁)
    have h001 := congrArg Alg.fst (h M.e₁ M.e₁ M.e₂)
    have h010 := congrArg Alg.fst (h M.e₁ M.e₂ M.e₁)
    have h011 := congrArg Alg.fst (h M.e₁ M.e₂ M.e₂)
    have h100 := congrArg Alg.fst (h M.e₂ M.e₁ M.e₁)
    have h101 := congrArg Alg.fst (h M.e₂ M.e₁ M.e₂)
    have h110 := congrArg Alg.fst (h M.e₂ M.e₂ M.e₁)
    have h111 := congrArg Alg.fst (h M.e₂ M.e₂ M.e₂)
    have g000 := congrArg Alg.snd (h M.e₁ M.e₁ M.e₁)
    have g001 := congrArg Alg.snd (h M.e₁ M.e₁ M.e₂)
    have g100 := congrArg Alg.snd (h M.e₂ M.e₁ M.e₁)
    have g101 := congrArg Alg.snd (h M.e₂ M.e₁ M.e₂)
    simp only [mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd] at h000 h001 h010 h011
    simp only [mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd] at h100 h101 h110 h111
    simp only [mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd] at g000 g001 g100 g101
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h000
    · linear_combination -h001
    · linear_combination h010
    · linear_combination -h011
    · linear_combination h100
    · linear_combination -h101
    · linear_combination h110
    · linear_combination h111
    · linear_combination -g000
    · linear_combination -g001
    · linear_combination g100
    · linear_combination g101
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ x y z
    ext <;> simp only [mul_fst, mul_snd]
    · linear_combination
        (x.fst * y.fst * z.fst) * (-e1) + (x.fst * y.fst * z.snd) * (-e2) +
        (x.fst * y.snd * z.fst) * e3 + (x.fst * y.snd * z.snd) * (-e4) +
        (x.snd * y.fst * z.fst) * e5 + (x.snd * y.fst * z.snd) * (-e6) +
        (x.snd * y.snd * z.fst) * e7 + (x.snd * y.snd * z.snd) * e8
    · linear_combination
        (x.fst * y.fst * z.fst) * (-e9) + (x.fst * y.fst * z.snd) * (-e10) +
        (x.fst * y.snd * z.fst) * e1 + (x.fst * y.snd * z.snd) * e2 +
        (x.snd * y.fst * z.fst) * e11 + (x.snd * y.fst * z.snd) * e12 +
        (x.snd * y.snd * z.fst) * (-e5) + (x.snd * y.snd * z.snd) * e6

/-- Associativity of `StructMatrix F` is invariant under `changeBasis g`. -/
theorem isAssocMSC_changeBasis_iff (g : GL (Fin 2) F) (M : StructMatrix F) :
    IsAssocMSC (M.changeBasis g) ↔ IsAssocMSC M := by
  let e : M.Alg ≃ₙₐ[F] (M.changeBasis g).Alg := M.changeBasisAlgEquiv g
  constructor
  · intro h x y z
    apply e.injective
    simp only [map_mul]
    exact h (e x) (e y) (e z)
  · intro h x y z
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    obtain ⟨c, rfl⟩ := e.surjective z
    simp only [← map_mul, h a b c]

end Associativity

section Dialgebras

/-- Coordinate dialgebra carrier on `R × R` determined by two `StructMatrix R` records `A B`
representing `dashv` and `vdash`. -/
@[ext] structure Dialg2 {R : Type*} (_A _B : StructMatrix R) where
  /-- First coordinate with respect to `(e₁, e₂)`. -/ fst : R
  /-- Second coordinate with respect to `(e₁, e₂)`. -/ snd : R

namespace Dialg2

section AddCommGroup

variable {R : Type*} [AddCommGroup R] (A B : StructMatrix R)

/-- Zero element of `Dialg2 A B`. -/
instance instZero : Zero (Dialg2 A B) := ⟨⟨0, 0⟩⟩

/-- Addition on `Dialg2 A B`. -/
instance instAdd : Add (Dialg2 A B) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

/-- Negation on `Dialg2 A B`. -/
instance instNeg : Neg (Dialg2 A B) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

/-- Subtraction on `Dialg2 A B`. -/
instance instSub : Sub (Dialg2 A B) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

@[simp] theorem zero_fst : (0 : Dialg2 A B).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : Dialg2 A B).snd = 0 := rfl
@[simp] theorem add_fst (u v : Dialg2 A B) : (u + v).fst = u.fst + v.fst := rfl
@[simp] theorem add_snd (u v : Dialg2 A B) : (u + v).snd = u.snd + v.snd := rfl
@[simp] theorem neg_fst (u : Dialg2 A B) : (-u).fst = -u.fst := rfl
@[simp] theorem neg_snd (u : Dialg2 A B) : (-u).snd = -u.snd := rfl
@[simp] theorem sub_fst (u v : Dialg2 A B) : (u - v).fst = u.fst - v.fst := rfl
@[simp] theorem sub_snd (u v : Dialg2 A B) : (u - v).snd = u.snd - v.snd := rfl

instance instAddCommGroup : AddCommGroup (Dialg2 A B) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

end AddCommGroup

section CommRing

variable {R : Type*} [CommRing R] (A B : StructMatrix R)

/-- Scalar multiplication by `R` on `Dialg2 A B`. -/
instance instSMul : SMul R (Dialg2 A B) := ⟨fun r u ↦ ⟨r * u.fst, r * u.snd⟩⟩

@[simp] theorem smul_fst (r : R) (u : Dialg2 A B) : (r • u).fst = r * u.fst := rfl
@[simp] theorem smul_snd (r : R) (u : Dialg2 A B) : (r • u).snd = r * u.snd := rfl

instance instModule : Module R (Dialg2 A B) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Left dialgebra product `dashv` on `Dialg2 A B`. -/
@[expose] def dashvOp (u v : Dialg2 A B) : Dialg2 A B :=
  ⟨A.α₁ * (u.fst * v.fst) + A.α₂ * (u.fst * v.snd) +
      A.α₃ * (u.snd * v.fst) + A.α₄ * (u.snd * v.snd),
   A.β₁ * (u.fst * v.fst) + A.β₂ * (u.fst * v.snd) +
      A.β₃ * (u.snd * v.fst) + A.β₄ * (u.snd * v.snd)⟩

/-- Right dialgebra product `vdash` on `Dialg2 A B`. -/
@[expose] def vdashOp (u v : Dialg2 A B) : Dialg2 A B :=
  ⟨B.α₁ * (u.fst * v.fst) + B.α₂ * (u.fst * v.snd) +
      B.α₃ * (u.snd * v.fst) + B.α₄ * (u.snd * v.snd),
   B.β₁ * (u.fst * v.fst) + B.β₂ * (u.fst * v.snd) +
      B.β₃ * (u.snd * v.fst) + B.β₄ * (u.snd * v.snd)⟩

instance instDialgebraRing : DialgebraRing (Dialg2 A B) where
  dashv := dashvOp A B
  vdash := vdashOp A B
  add_dashv _ _ _ := by ext <;> simp [dashvOp] <;> ring
  dashv_add _ _ _ := by ext <;> simp [dashvOp] <;> ring
  add_vdash _ _ _ := by ext <;> simp [vdashOp] <;> ring
  vdash_add _ _ _ := by ext <;> simp [vdashOp] <;> ring

instance instDialgebraModule : DialgebraModule R (Dialg2 A B) where
  smul_dashv _ _ _ := by ext <;> simp [DialgebraRing.dashv, dashvOp] <;> ring
  dashv_smul _ _ _ := by ext <;> simp [DialgebraRing.dashv, dashvOp] <;> ring
  smul_vdash _ _ _ := by ext <;> simp [DialgebraRing.vdash, vdashOp] <;> ring
  vdash_smul _ _ _ := by ext <;> simp [DialgebraRing.vdash, vdashOp] <;> ring

@[simp] theorem dashv_fst (u v : Dialg2 A B) :
    (DialgebraRing.dashv u v).fst =
      A.α₁ * (u.fst * v.fst) + A.α₂ * (u.fst * v.snd) +
        A.α₃ * (u.snd * v.fst) + A.α₄ * (u.snd * v.snd) := rfl

@[simp] theorem dashv_snd (u v : Dialg2 A B) :
    (DialgebraRing.dashv u v).snd =
      A.β₁ * (u.fst * v.fst) + A.β₂ * (u.fst * v.snd) +
        A.β₃ * (u.snd * v.fst) + A.β₄ * (u.snd * v.snd) := rfl

@[simp] theorem vdash_fst (u v : Dialg2 A B) :
    (DialgebraRing.vdash u v).fst =
      B.α₁ * (u.fst * v.fst) + B.α₂ * (u.fst * v.snd) +
        B.α₃ * (u.snd * v.fst) + B.α₄ * (u.snd * v.snd) := rfl

@[simp] theorem vdash_snd (u v : Dialg2 A B) :
    (DialgebraRing.vdash u v).snd =
      B.β₁ * (u.fst * v.fst) + B.β₂ * (u.fst * v.snd) +
        B.β₃ * (u.snd * v.fst) + B.β₄ * (u.snd * v.snd) := rfl

/-- First standard basis vector `(1, 0)` of `Dialg2 A B`. -/
@[expose] def e₁ : Dialg2 A B := ⟨1, 0⟩

/-- Second standard basis vector `(0, 1)` of `Dialg2 A B`. -/
@[expose] def e₂ : Dialg2 A B := ⟨0, 1⟩

@[simp] theorem e₁_fst : (e₁ A B).fst = 1 := rfl
@[simp] theorem e₁_snd : (e₁ A B).snd = 0 := rfl
@[simp] theorem e₂_fst : (e₂ A B).fst = 0 := rfl
@[simp] theorem e₂_snd : (e₂ A B).snd = 1 := rfl

/-- Standard `R`-basis `(e₁, e₂)` of `Dialg2 A B`. -/
noncomputable def basis : Module.Basis (Fin 2) R (Dialg2 A B) :=
  Module.Basis.ofEquivFun
    { toFun := fun u ↦ ![u.fst, u.snd]
      invFun := fun f ↦ ⟨f 0, f 1⟩
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp] theorem basis_zero : basis A B 0 = e₁ A B := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]

@[simp] theorem basis_one : basis A B 1 = e₂ A B := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]

@[simp] theorem basis_repr_zero (u : Dialg2 A B) : (basis A B).repr u 0 = u.fst := by
  simp [basis]

@[simp] theorem basis_repr_one (u : Dialg2 A B) : (basis A B).repr u 1 = u.snd := by
  simp [basis]

end CommRing

section Field

variable {F : Type*} [Field F] (A B : StructMatrix F)

/-- `Dialg2 A B` has vector-space dimension `2` over any field `F`. -/
theorem finrank_dialg2 : Module.finrank F (Dialg2 A B) = 2 := by
  rw [Module.finrank_eq_card_basis (basis A B), Fintype.card_fin]

end Field

end Dialg2

section Diassociativity

variable {F : Type*} [Field F]

/-- Diassociativity predicate (`(\ref{DAA})`, `main.tex:191–199`) for a pair `(A, B)` of
`StructMatrix F`. -/
@[expose] def IsDiasMSC (A B : StructMatrix F) : Prop :=
  (∀ x y z : Dialg2 A B,
    DialgebraRing.dashv (DialgebraRing.dashv x y) z =
      DialgebraRing.dashv x (DialgebraRing.dashv y z)) ∧
  (∀ x y z : Dialg2 A B,
    DialgebraRing.dashv x (DialgebraRing.dashv y z) =
      DialgebraRing.dashv x (DialgebraRing.vdash y z)) ∧
  (∀ x y z : Dialg2 A B,
    DialgebraRing.dashv (DialgebraRing.vdash x y) z =
      DialgebraRing.vdash x (DialgebraRing.dashv y z)) ∧
  (∀ x y z : Dialg2 A B,
    DialgebraRing.vdash (DialgebraRing.vdash x y) z =
      DialgebraRing.vdash (DialgebraRing.dashv x y) z) ∧
  (∀ x y z : Dialg2 A B,
    DialgebraRing.vdash (DialgebraRing.vdash x y) z =
      DialgebraRing.vdash x (DialgebraRing.vdash y z))

/-- Package a diassociative `Dialg2 A B` as a `DiassociativeRing`. -/
abbrev Dialg2.diassociativeRing {A B : StructMatrix F} (h : IsDiasMSC A B) :
    DiassociativeRing (Dialg2 A B) where
  dashv_assoc := h.1
  dashv_dashv_eq_dashv_vdash' := h.2.1
  vdash_dashv := h.2.2.1
  vdash_vdash_eq_dashv_vdash' := h.2.2.2.1
  vdash_assoc := h.2.2.2.2

end Diassociativity

end Dialgebras

end Papers.arxiv_2307_09927
