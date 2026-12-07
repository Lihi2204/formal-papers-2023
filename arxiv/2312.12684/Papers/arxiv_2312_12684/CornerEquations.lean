module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. W. Nijhoff, D. J. Zhang, "On the
   Lagrangian multiform structure of the extended lattice Boussinesq system", arXiv:2312.12684
   (v3), https://arxiv.org/abs/2312.12684v3, DOI: https://doi.org/10.46298/ocnmp.12759. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Basic
public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Multiform
public import Papers.arxiv_2312_12684.CubeAction
public import Papers.arxiv_2312_12684.Defs
public import Papers.arxiv_2312_12684.Lagrangians

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Corner Euler--Lagrange Equations and Potential Reduction for Extended lBSQ

This module formalizes the eight corner Euler--Lagrange equations of the elementary 3-cube action
for the lattice potential KdV (`N = 2`), pure lattice Boussinesq (`N = 3`), and extended lattice
Boussinesq (`(3.4)`--`(3.5)`) Lagrangians, separation of variables to the lattice potential KdV
equation, and potential reduction (`F_r, G_r`) to the 9-point scalar pure lBSQ equation in
Section 3 of Nijhoff and Zhang (`arXiv:2312.12684v3`) under standard Lean axioms.

## Main declarations

- **Lattice potential KdV corner Euler--Lagrange equations (`(3.4a)`--`(3.4b)`)**:
  `cornerELKdVU001`, `cornerELKdVU110`, `hasDerivAt_cubeActionKdV_u000`,
  `hasDerivAt_cubeActionKdV_u111`, `hasDerivAt_cubeActionKdV_u001`,
  `hasDerivAt_cubeActionKdV_u110`, `lpKdV_gauge_of_cornerELKdV_separated`,
  `lpKdV_of_cornerELKdV_separated`.
- **Pure and extended lBSQ corner Euler--Lagrange equations (`(3.5a)`--`(3.5d)`)**:
  `cornerELBSQU001`, `cornerELBSQCompiledU001`, `cornerELBSQU110`, `cornerELBSQU100`,
  `cornerELBSQU010`, `cornerELBSQU011`, `cornerELBSQU101`, `cornerELBSQ`,
  `hasDerivAt_cubeActionBSQ_corner`, `cornerELTriv`, `cornerELKdV`, `cornerELExtBSQ`,
  `hasDerivAt_cubeActionExtBSQ_corner_eq`.
- **Rewriting modulo lKP & potential reduction to 9-point pure lBSQ (`Section 3`)**:
  `potentialFr`, `shiftedPotentialG`, `potentialGr`,
  `cornerELBSQU001_sub_shiftR_lkpCube`, `cornerELBSQU110_add_shiftRInv_lkpCube`,
  `potentialFr_eq_of_pureBoussinesq3D`, `potentialGr_eq_of_pureBoussinesq3D`,
  `potentialGr_sub_eq_potentialFr_add_iff_fullBSQ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12684v3`):
- Section 3 (`\label{eq:CELe}`--`\label{eq:CELf}`, `\label{eq:CELa}`--
  `\label{eq:CELd}`, and the potential reduction to `\label{eq:fullBSQ}`).

## Formalization Notes

In `main.tex` (`arXiv:2312.12684v3`):
- Equation `(3.5c)` (`\label{eq:CELc}`, line 478) prints
  `+(p-q+\wh{\ol{u}}-\wt{\ol{u}})(p+q-\wh{\wt{\ol{u}}})` with `+` instead of `-`
  (`cornerELBSQCompiledU001` vs `cornerELBSQU001`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12684

open PaperLib

private theorem div_sq_swap (a b c d : ℝ) :
    (a ^ 2 - b ^ 2) / (a - b + c - d) = (b ^ 2 - a ^ 2) / (b - a + d - c) := by
  have h1 : -(b ^ 2 - a ^ 2) = a ^ 2 - b ^ 2 := by ring
  have h2 : -(b - a + d - c) = a - b + c - d := by ring
  rw [← h1, ← h2, neg_div_neg_eq]

private theorem div_cube_neg_swap (a b c d : ℝ) :
    (a ^ 3 - b ^ 3) / (a - b + c - d) = (b ^ 3 - a ^ 3) / (b - a + d - c) := by
  have h1 : -(b ^ 3 - a ^ 3) = a ^ 3 - b ^ 3 := by ring
  have h2 : -(b - a + d - c) = a - b + c - d := by ring
  rw [← h1, ← h2, neg_div_neg_eq]

/-! ### Corner Euler--Lagrange expressions for lKdV, pure lBSQ, and extended lBSQ -/

section CornerDefinitions

/-- Corner Euler--Lagrange expression for `cubeActionKdV` at `u₀₀₁ = u(n, m, l + 1)`. -/
noncomputable def cornerELKdVU001 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  (u n (m + 1) (l + 1) - q + (q ^ 2 - r ^ 2) / (q - r + u n m (l + 1) - u n (m + 1) l)) -
    (u (n + 1) m (l + 1) - p + (p ^ 2 - r ^ 2) / (p - r + u n m (l + 1) - u (n + 1) m l))

/-- Corner Euler--Lagrange expression for `cubeActionKdV` at `u₁₁₀ = u(n + 1, m + 1, l)`. -/
noncomputable def cornerELKdVU110 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  (-u (n + 1) m l - q +
      (q ^ 2 - r ^ 2) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l)) -
    (-u n (m + 1) l - p +
      (p ^ 2 - r ^ 2) / (p - r + u n (m + 1) (l + 1) - u (n + 1) (m + 1) l))

theorem cornerELKdVU001_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELKdVU001 p q r u n m l =
      (u n (m + 1) (l + 1) - q + (q ^ 2 - r ^ 2) / (q - r + u n m (l + 1) - u n (m + 1) l)) -
        (u (n + 1) m (l + 1) - p +
          (p ^ 2 - r ^ 2) / (p - r + u n m (l + 1) - u (n + 1) m l)) := rfl

theorem cornerELKdVU110_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELKdVU110 p q r u n m l =
      (-u (n + 1) m l - q +
          (q ^ 2 - r ^ 2) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l)) -
        (-u n (m + 1) l - p +
          (p ^ 2 - r ^ 2) / (p - r + u n (m + 1) (l + 1) - u (n + 1) (m + 1) l)) := rfl

/-- Repaired corner Euler--Lagrange expression for `cubeActionBSQ` at `u₀₀₁ = u(n, m, l + 1)`. -/
noncomputable def cornerELBSQU001 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  (r ^ 3 - p ^ 3) / (r - p + u (n + 1) m l - u n m (l + 1)) -
    (q ^ 3 - r ^ 3) / (q - r + u n m (l + 1) - u n (m + 1) l) -
    p * u (n + 1) m (l + 1) + q * u n (m + 1) (l + 1) -
    (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) * (p + q - u (n + 1) (m + 1) (l + 1)) +
    (r ^ 2 + r * p + p ^ 2) - (q ^ 2 + r * q + r ^ 2) +
    (q + r + u n m l) * (q + r - u n (m + 1) (l + 1)) -
    (r + p + u n m l) * (r + p - u (n + 1) m (l + 1))

/-- Compiled-source corner Euler--Lagrange display at `u₀₀₁` with `+` instead of `-` before
`(p - q + u₀₁₁ - u₁₀₁)(p + q - u₁₁₁)`. -/
noncomputable def cornerELBSQCompiledU001 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  (r ^ 3 - p ^ 3) / (r - p + u (n + 1) m l - u n m (l + 1)) -
    (q ^ 3 - r ^ 3) / (q - r + u n m (l + 1) - u n (m + 1) l) -
    p * u (n + 1) m (l + 1) + q * u n (m + 1) (l + 1) +
    (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) * (p + q - u (n + 1) (m + 1) (l + 1)) +
    (r ^ 2 + r * p + p ^ 2) - (q ^ 2 + r * q + r ^ 2) +
    (q + r + u n m l) * (q + r - u n (m + 1) (l + 1)) -
    (r + p + u n m l) * (r + p - u (n + 1) m (l + 1))

/-- Corner Euler--Lagrange expression for `cubeActionBSQ` at `u₁₁₀ = u(n + 1, m + 1, l)`. -/
noncomputable def cornerELBSQU110 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  (r ^ 3 - p ^ 3) / (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) -
    (q ^ 3 - r ^ 3) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) +
    p * u n (m + 1) l - q * u (n + 1) m l -
    (p - q + u n (m + 1) l - u (n + 1) m l) * (p + q + u n m l) +
    (r ^ 2 + r * p + p ^ 2) - (q ^ 2 + r * q + r ^ 2) +
    (q + r + u (n + 1) m l) * (q + r - u (n + 1) (m + 1) (l + 1)) -
    (r + p + u n (m + 1) l) * (r + p - u (n + 1) (m + 1) (l + 1))

/-- Cyclic corner Euler--Lagrange expression for `cubeActionBSQ` at `u₁₀₀ = u(n + 1, m, l)`. -/
noncomputable def cornerELBSQU100 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  cornerELBSQU001 q r p (fun x y z ↦ u z x y) m l n

/-- Cyclic corner Euler--Lagrange expression for `cubeActionBSQ` at `u₀₁₀ = u(n, m + 1, l)`. -/
noncomputable def cornerELBSQU010 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  cornerELBSQU001 r p q (fun x y z ↦ u y z x) l n m

/-- Cyclic corner Euler--Lagrange expression for `cubeActionBSQ` at `u₀₁₁ = u(n, m + 1, l + 1)`.
-/
noncomputable def cornerELBSQU011 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  cornerELBSQU110 q r p (fun x y z ↦ u z x y) m l n

/-- Cyclic corner Euler--Lagrange expression for `cubeActionBSQ` at `u₁₀₁ = u(n + 1, m, l + 1)`.
-/
noncomputable def cornerELBSQU101 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  cornerELBSQU110 r p q (fun x y z ↦ u y z x) l n m

theorem cornerELBSQU001_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU001 p q r u n m l =
      (r ^ 3 - p ^ 3) / (r - p + u (n + 1) m l - u n m (l + 1)) -
        (q ^ 3 - r ^ 3) / (q - r + u n m (l + 1) - u n (m + 1) l) -
        p * u (n + 1) m (l + 1) + q * u n (m + 1) (l + 1) -
        (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) *
          (p + q - u (n + 1) (m + 1) (l + 1)) +
        (r ^ 2 + r * p + p ^ 2) - (q ^ 2 + r * q + r ^ 2) +
        (q + r + u n m l) * (q + r - u n (m + 1) (l + 1)) -
        (r + p + u n m l) * (r + p - u (n + 1) m (l + 1)) := rfl

theorem cornerELBSQCompiledU001_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQCompiledU001 p q r u n m l =
      (r ^ 3 - p ^ 3) / (r - p + u (n + 1) m l - u n m (l + 1)) -
        (q ^ 3 - r ^ 3) / (q - r + u n m (l + 1) - u n (m + 1) l) -
        p * u (n + 1) m (l + 1) + q * u n (m + 1) (l + 1) +
        (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) *
          (p + q - u (n + 1) (m + 1) (l + 1)) +
        (r ^ 2 + r * p + p ^ 2) - (q ^ 2 + r * q + r ^ 2) +
        (q + r + u n m l) * (q + r - u n (m + 1) (l + 1)) -
        (r + p + u n m l) * (r + p - u (n + 1) m (l + 1)) := rfl

theorem cornerELBSQU110_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU110 p q r u n m l =
      (r ^ 3 - p ^ 3) / (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) -
        (q ^ 3 - r ^ 3) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) +
        p * u n (m + 1) l - q * u (n + 1) m l -
        (p - q + u n (m + 1) l - u (n + 1) m l) * (p + q + u n m l) +
        (r ^ 2 + r * p + p ^ 2) - (q ^ 2 + r * q + r ^ 2) +
        (q + r + u (n + 1) m l) * (q + r - u (n + 1) (m + 1) (l + 1)) -
        (r + p + u n (m + 1) l) * (r + p - u (n + 1) (m + 1) (l + 1)) := rfl

theorem cornerELBSQU100_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU100 p q r u n m l =
      cornerELBSQU001 q r p (fun x y z ↦ u z x y) m l n := rfl

theorem cornerELBSQU010_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU010 p q r u n m l =
      cornerELBSQU001 r p q (fun x y z ↦ u y z x) l n m := rfl

theorem cornerELBSQU011_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU011 p q r u n m l =
      cornerELBSQU110 q r p (fun x y z ↦ u z x y) m l n := rfl

theorem cornerELBSQU101_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU101 p q r u n m l =
      cornerELBSQU110 r p q (fun x y z ↦ u y z x) l n m := rfl

/-- Unified 8-corner Euler--Lagrange expression for `cubeActionBSQ` indexed by `k : Fin 8`. -/
noncomputable def cornerELBSQ (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : Fin 8 → ℝ
  | ⟨0, _⟩ => -lkpCube p q r u n m l
  | ⟨1, _⟩ => cornerELBSQU100 p q r u n m l
  | ⟨2, _⟩ => cornerELBSQU010 p q r u n m l
  | ⟨3, _⟩ => cornerELBSQU001 p q r u n m l
  | ⟨4, _⟩ => cornerELBSQU110 p q r u n m l
  | ⟨5, _⟩ => cornerELBSQU011 p q r u n m l
  | ⟨6, _⟩ => cornerELBSQU101 p q r u n m l
  | ⟨7, _⟩ => lkpCube p q r u n m l

/-- Unified 8-corner Euler--Lagrange expression for `cubeActionTriv` indexed by `k : Fin 8`. -/
noncomputable def cornerELTriv (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (p - q) / (p - q + u n (m + 1) l - u (n + 1) m l) -
      (r - p) / (r - p + u (n + 1) m l - u n m (l + 1))
  | ⟨2, _⟩ => (q - r) / (q - r + u n m (l + 1) - u n (m + 1) l) -
      (p - q) / (p - q + u n (m + 1) l - u (n + 1) m l)
  | ⟨3, _⟩ => (r - p) / (r - p + u (n + 1) m l - u n m (l + 1)) -
      (q - r) / (q - r + u n m (l + 1) - u n (m + 1) l)
  | ⟨4, _⟩ => (r - p) / (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) -
      (q - r) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l)
  | ⟨5, _⟩ => (p - q) / (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) -
      (r - p) / (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1))
  | ⟨6, _⟩ => (q - r) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) -
      (p - q) / (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1))
  | ⟨7, _⟩ => 0

/-- Unified 8-corner Euler--Lagrange expression for `cubeActionKdV` indexed by `k : Fin 8`. -/
noncomputable def cornerELKdV (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => cornerELKdVU001 q r p (fun x y z ↦ u z x y) m l n
  | ⟨2, _⟩ => cornerELKdVU001 r p q (fun x y z ↦ u y z x) l n m
  | ⟨3, _⟩ => cornerELKdVU001 p q r u n m l
  | ⟨4, _⟩ => cornerELKdVU110 p q r u n m l
  | ⟨5, _⟩ => cornerELKdVU110 q r p (fun x y z ↦ u z x y) m l n
  | ⟨6, _⟩ => cornerELKdVU110 r p q (fun x y z ↦ u y z x) l n m
  | ⟨7, _⟩ => 0

/-- Unified 8-corner Euler--Lagrange expression for `cubeActionExtBSQ` indexed by `k : Fin 8`.
-/
noncomputable def cornerELExtBSQ (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) (k : Fin 8) : ℝ :=
  c.α₁ * cornerELTriv p q r u n m l k +
    c.α₂ * cornerELKdV p q r u n m l k +
    c.α₃ * cornerELBSQ p q r u n m l k

theorem cornerELExtBSQ_def (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) (k : Fin 8) :
    cornerELExtBSQ c p q r u n m l k =
      c.α₁ * cornerELTriv p q r u n m l k +
        c.α₂ * cornerELKdV p q r u n m l k +
        c.α₃ * cornerELBSQ p q r u n m l k := rfl

@[simp] theorem cornerELExtBSQ_zero (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 0 = -c.α₃ * lkpCube p q r u n m l := by
  simp only [cornerELExtBSQ, cornerELTriv, cornerELKdV, cornerELBSQ, lkpCube_apply, quadDiff_apply]
  ring

@[simp] theorem cornerELExtBSQ_seven (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 7 = c.α₃ * lkpCube p q r u n m l := by
  simp only [cornerELExtBSQ, cornerELTriv, cornerELKdV, cornerELBSQ, lkpCube_apply, quadDiff_apply]
  ring

theorem cornerELExtBSQ_three (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 3 =
      c.α₁ * ((r - p) / (r - p + u (n + 1) m l - u n m (l + 1)) -
          (q - r) / (q - r + u n m (l + 1) - u n (m + 1) l)) +
        c.α₂ * cornerELKdVU001 p q r u n m l +
        c.α₃ * cornerELBSQU001 p q r u n m l := rfl

end CornerDefinitions

/-! ### Variational corner Euler--Lagrange theorems and separation of variables -/

section CornerVariational

private theorem cornerELExtBSQ_val0 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 0 = -c.α₃ * lkpCube p q r u n m l :=
  cornerELExtBSQ_zero c p q r u n m l

private theorem cornerELExtBSQ_val1 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 1 =
      c.α₁ * ((p - q) / (p - q + u n (m + 1) l - u (n + 1) m l) -
          (r - p) / (r - p + u (n + 1) m l - u n m (l + 1))) +
        c.α₂ * cornerELKdVU001 q r p (fun x y z ↦ u z x y) m l n +
        c.α₃ * cornerELBSQU100 p q r u n m l := rfl

private theorem cornerELExtBSQ_val2 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 2 =
      c.α₁ * ((q - r) / (q - r + u n m (l + 1) - u n (m + 1) l) -
          (p - q) / (p - q + u n (m + 1) l - u (n + 1) m l)) +
        c.α₂ * cornerELKdVU001 r p q (fun x y z ↦ u y z x) l n m +
        c.α₃ * cornerELBSQU010 p q r u n m l := rfl

private theorem cornerELExtBSQ_val3 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 3 =
      c.α₁ * ((r - p) / (r - p + u (n + 1) m l - u n m (l + 1)) -
          (q - r) / (q - r + u n m (l + 1) - u n (m + 1) l)) +
        c.α₂ * cornerELKdVU001 p q r u n m l +
        c.α₃ * cornerELBSQU001 p q r u n m l := rfl

private theorem cornerELExtBSQ_val4 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 4 =
      c.α₁ * ((r - p) / (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) -
          (q - r) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l)) +
        c.α₂ * cornerELKdVU110 p q r u n m l +
        c.α₃ * cornerELBSQU110 p q r u n m l := rfl

private theorem cornerELExtBSQ_val5 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 5 =
      c.α₁ * ((p - q) / (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) -
          (r - p) / (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1))) +
        c.α₂ * cornerELKdVU110 q r p (fun x y z ↦ u z x y) m l n +
        c.α₃ * cornerELBSQU011 p q r u n m l := rfl

private theorem cornerELExtBSQ_val6 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 6 =
      c.α₁ * ((q - r) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) -
          (p - q) / (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1))) +
        c.α₂ * cornerELKdVU110 r p q (fun x y z ↦ u y z x) l n m +
        c.α₃ * cornerELBSQU101 p q r u n m l := rfl

private theorem cornerELExtBSQ_val7 (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELExtBSQ c p q r u n m l 7 = c.α₃ * lkpCube p q r u n m l :=
  cornerELExtBSQ_seven c p q r u n m l

private theorem quadProj3D_single (i₀ i₁ i₂ i₃ k : Fin 8) :
    Dynamics.quadProj3D i₀ i₁ i₂ i₃ (Pi.single k (1 : ℝ)) =
      (if i₀ = k then 1 else 0, if i₁ = k then 1 else 0,
       if i₂ = k then 1 else 0, if i₃ = k then 1 else 0) := by
  simp only [Dynamics.quadProj3D_apply, Pi.single_apply]

private theorem cubeActionExtBSQ_fderiv_single (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) (k : Fin 8) :
    (((extBSQQuadFDeriv c q r (u (n + 1) m l) (u (n + 1) (m + 1) l)
          (u (n + 1) m (l + 1)) (u (n + 1) (m + 1) (l + 1))).comp
        (Dynamics.quadProj3D 1 4 6 7) -
      (extBSQQuadFDeriv c q r (u n m l) (u n (m + 1) l)
          (u n m (l + 1)) (u n (m + 1) (l + 1))).comp
        (Dynamics.quadProj3D 0 2 3 5)) +
     ((extBSQQuadFDeriv c r p (u n (m + 1) l) (u n (m + 1) (l + 1))
          (u (n + 1) (m + 1) l) (u (n + 1) (m + 1) (l + 1))).comp
        (Dynamics.quadProj3D 2 5 4 7) -
      (extBSQQuadFDeriv c r p (u n m l) (u n m (l + 1))
          (u (n + 1) m l) (u (n + 1) m (l + 1))).comp
        (Dynamics.quadProj3D 0 3 1 6)) +
     ((extBSQQuadFDeriv c p q (u n m (l + 1)) (u (n + 1) m (l + 1))
          (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) (l + 1))).comp
        (Dynamics.quadProj3D 3 6 5 7) -
      (extBSQQuadFDeriv c p q (u n m l) (u (n + 1) m l)
          (u n (m + 1) l) (u (n + 1) (m + 1) l)).comp
        (Dynamics.quadProj3D 0 1 2 4))) (Pi.single k 1) =
      cornerELExtBSQ c p q r u n m l k := by
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, quadProj3D_single, extBSQQuadFDeriv_apply]
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · have h0 : (⟨0, hk⟩ : Fin 8) = 0 := rfl
    rw [h0, cornerELExtBSQ_val0, lkpCube_apply]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, quadDiff_apply]; ring
  · have h1 : (⟨0 + 1, hk⟩ : Fin 8) = 1 := rfl
    rw [h1, cornerELExtBSQ_val1, cornerELKdVU001_def, cornerELBSQU100_def, cornerELBSQU001_def]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [div_sq_swap q p]; ring
  · have h2 : (⟨0 + 1 + 1, hk⟩ : Fin 8) = 2 := rfl
    rw [h2, cornerELExtBSQ_val2, cornerELKdVU001_def, cornerELBSQU010_def, cornerELBSQU001_def]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [div_sq_swap r q]; ring
  · have h3 : (⟨0 + 1 + 1 + 1, hk⟩ : Fin 8) = 3 := rfl
    rw [h3, cornerELExtBSQ_val3, cornerELKdVU001_def, cornerELBSQU001_def]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [div_sq_swap p r]; ring
  · have h4 : (⟨0 + 1 + 1 + 1 + 1, hk⟩ : Fin 8) = 4 := rfl
    rw [h4, cornerELExtBSQ_val4, cornerELKdVU110_def, cornerELBSQU110_def]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [div_sq_swap p r]; ring
  · have h5 : (⟨0 + 1 + 1 + 1 + 1 + 1, hk⟩ : Fin 8) = 5 := rfl
    rw [h5, cornerELExtBSQ_val5, cornerELKdVU110_def, cornerELBSQU011_def, cornerELBSQU110_def]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [div_sq_swap q p]; ring
  · have h6 : (⟨0 + 1 + 1 + 1 + 1 + 1 + 1, hk⟩ : Fin 8) = 6 := rfl
    rw [h6, cornerELExtBSQ_val6, cornerELKdVU110_def, cornerELBSQU101_def, cornerELBSQU110_def]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [div_sq_swap r q]; ring
  · have h7 : (⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hk⟩ : Fin 8) = 7 := rfl
    rw [h7, cornerELExtBSQ_val7, lkpCube_apply]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, quadDiff_apply]; ring
  · omega

/-- Exact 8-corner Euler--Lagrange perturbation derivative theorem for `cubeActionExtBSQ`. -/
theorem hasDerivAt_cubeActionExtBSQ_corner_eq (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0)
    (k : Fin 8) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeActionExtBSQ c p q r
        (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D
          (n + (Dynamics.cubeCornerOffset k).1)
          (m + (Dynamics.cubeCornerOffset k).2.1)
          (l + (Dynamics.cubeCornerOffset k).2.2) x y z)
        n m l)
      (cornerELExtBSQ c p q r u n m l k) 0 :=
  (Dynamics.hasDerivAt_cubeBoxAction3D_corner
    (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p) (lagrangianExtBSQ c p q) u n m l
    (hasFDerivAt_cubeActionExtBSQ c p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1) k).congr_deriv
    (cubeActionExtBSQ_fderiv_single c p q r u n m l k)

private theorem cubeActionKdV_eq_extBSQ (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionKdV p q r u n m l = cubeActionExtBSQ ⟨0, 1, 0⟩ p q r u n m l := by
  rw [cubeActionExtBSQ_eq_linear_comb]
  ring

private theorem cubeActionBSQ_eq_extBSQ (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionBSQ p q r u n m l = cubeActionExtBSQ ⟨0, 0, 1⟩ p q r u n m l := by
  rw [cubeActionExtBSQ_eq_linear_comb]
  ring

theorem hasDerivAt_cubeActionKdV_u000 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeActionKdV p q r
        (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D n m l x y z) n m l)
      0 0 := by
  simp_rw [cubeActionKdV_eq_extBSQ]
  have hd := hasDerivAt_cubeActionExtBSQ_corner_eq ⟨0, 1, 0⟩ p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 0
  simpa only [Dynamics.cubeCornerOffset_zero, add_zero, cornerELExtBSQ_def, cornerELTriv,
    cornerELKdV, cornerELBSQ, zero_mul, one_mul, zero_add] using hd

theorem hasDerivAt_cubeActionKdV_u111 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeActionKdV p q r
        (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D (n + 1) (m + 1) (l + 1) x y z) n m l)
      0 0 := by
  simp_rw [cubeActionKdV_eq_extBSQ]
  have hd := hasDerivAt_cubeActionExtBSQ_corner_eq ⟨0, 1, 0⟩ p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 7
  simpa only [Dynamics.cubeCornerOffset_seven, cornerELExtBSQ_def, cornerELTriv, cornerELKdV,
    cornerELBSQ, zero_mul, one_mul, zero_add, add_zero] using hd

theorem hasDerivAt_cubeActionKdV_u001 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeActionKdV p q r
        (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D n m (l + 1) x y z) n m l)
      (cornerELKdVU001 p q r u n m l) 0 := by
  simp_rw [cubeActionKdV_eq_extBSQ]
  have hd := hasDerivAt_cubeActionExtBSQ_corner_eq ⟨0, 1, 0⟩ p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 3
  simpa only [Dynamics.cubeCornerOffset_three, add_zero, cornerELExtBSQ_def, cornerELTriv,
    cornerELKdV, cornerELBSQ, zero_mul, one_mul, zero_add] using hd

theorem hasDerivAt_cubeActionKdV_u110 (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeActionKdV p q r
        (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D (n + 1) (m + 1) l x y z) n m l)
      (cornerELKdVU110 p q r u n m l) 0 := by
  simp_rw [cubeActionKdV_eq_extBSQ]
  have hd := hasDerivAt_cubeActionExtBSQ_corner_eq ⟨0, 1, 0⟩ p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 4
  simpa only [Dynamics.cubeCornerOffset_four, add_zero, cornerELExtBSQ_def, cornerELTriv,
    cornerELKdV, cornerELBSQ, zero_mul, one_mul, zero_add] using hd

/-- All eight corner Euler--Lagrange perturbation derivatives for `cubeActionBSQ`. -/
theorem hasDerivAt_cubeActionBSQ_corner (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0)
    (k : Fin 8) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeActionBSQ p q r
        (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D
          (n + (Dynamics.cubeCornerOffset k).1)
          (m + (Dynamics.cubeCornerOffset k).2.1)
          (l + (Dynamics.cubeCornerOffset k).2.2) x y z)
        n m l)
      (cornerELBSQ p q r u n m l k) 0 := by
  simp_rw [cubeActionBSQ_eq_extBSQ]
  have hd := hasDerivAt_cubeActionExtBSQ_corner_eq ⟨0, 0, 1⟩ p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 k
  simpa only [cornerELExtBSQ_def, zero_mul, one_mul, zero_add] using hd

/-- General gauge-shifted deduction of the lattice potential KdV quad equations on the `(q, r)`
plane from the separated corner Euler--Lagrange equations with `f_r = r₀ + u` and
`g_r = r₀ - \ol{u}` for an arbitrary `r`-dependent constant `r₀`. -/
theorem lpKdV_gauge_of_cornerELKdV_separated {q r r₀ : ℝ} {u : ℤ → ℤ → ℤ → ℝ} {n m l : ℤ}
    (hq0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hq1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (h1 : u n (m + 1) (l + 1) - q +
      (q ^ 2 - r ^ 2) / (q - r + u n m (l + 1) - u n (m + 1) l) = r₀ + u n m l)
    (h2 : -u (n + 1) m l - q +
      (q ^ 2 - r ^ 2) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) =
      r₀ - u (n + 1) (m + 1) (l + 1)) :
    LatticePotentialKdV2D q r
        (fun m' l' ↦ u n m' l' + ((r - r₀) / 2) * (m' + l' : ℤ)) m l ∧
      LatticePotentialKdV2D q r
        (fun m' l' ↦ u (n + 1) m' l' + ((r - r₀) / 2) * (m' + l' : ℤ)) m l := by
  rw [latticePotentialKdV2D_def, latticePotentialKdV2D_def]
  have e1 : (q ^ 2 - r ^ 2) / (q - r + u n m (l + 1) - u n (m + 1) l) =
      q + r₀ + u n m l - u n (m + 1) (l + 1) := by linarith
  have e2 : (q ^ 2 - r ^ 2) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) =
      q + r₀ + u (n + 1) m l - u (n + 1) (m + 1) (l + 1) := by linarith
  rw [div_eq_iff hq0] at e1
  rw [div_eq_iff hq1] at e2
  push_cast
  exact ⟨by linear_combination -e1, by linear_combination -e2⟩

/-- Deduction of the lattice potential KdV quad equations on the `(q, r)` plane from the separated
corner Euler--Lagrange equations with `f_r = r + u` and `g_r = r - u(n, m, l + 1)`. -/
theorem lpKdV_of_cornerELKdV_separated {q r : ℝ} {u : ℤ → ℤ → ℤ → ℝ} {n m l : ℤ}
    (hq0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hq1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (h1 : u n (m + 1) (l + 1) - q +
      (q ^ 2 - r ^ 2) / (q - r + u n m (l + 1) - u n (m + 1) l) = r + u n m l)
    (h2 : -u (n + 1) m l - q +
      (q ^ 2 - r ^ 2) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) =
      r - u (n + 1) (m + 1) (l + 1)) :
    LatticePotentialKdV2D q r (fun m' l' ↦ u n m' l') m l ∧
      LatticePotentialKdV2D q r (fun m' l' ↦ u (n + 1) m' l') m l := by
  simpa using lpKdV_gauge_of_cornerELKdV_separated (r₀ := r) hq0 hq1 h1 h2

end CornerVariational

/-! ### Rewriting modulo lKP and potential reduction to the 9-point pure lBSQ equation -/

section PotentialReduction

/-- Potential field expression `F_r` associated with the `u₀₀₁` corner equation. -/
noncomputable def potentialFr (q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  r ^ 2 + r * q + q ^ 2 - q * u n (m + 1) (l + 1) +
    (q ^ 3 - r ^ 3) / (q - r + u n m (l + 1) - u n (m + 1) l) -
    (r + q + u n m l) * (r + q - u n (m + 1) (l + 1)) -
    (r + q - u n (m + 1) (l + 2)) * (q - r + u n m (l + 2) - u n (m + 1) (l + 1))

/-- Doubly shifted potential field expression `\wt{\wh{G}}_r` associated with the `u₁₁₀` corner
equation. -/
noncomputable def shiftedPotentialG (q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  r ^ 2 + r * q + q ^ 2 + q * u (n + 1) m l +
    (q ^ 3 - r ^ 3) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) -
    (r + q + u (n + 1) m l) * (r + q - u (n + 1) (m + 1) (l + 1)) +
    (r + q + u (n + 1) m (l - 1)) * (r - q + u (n + 1) (m + 1) (l - 1) - u (n + 1) m l)

/-- Unshifted potential field expression `G_r` obtained by shifting `(n, m)` back by `(1, 1)`. -/
noncomputable def potentialGr (q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  shiftedPotentialG q r u (n - 1) (m - 1) l

theorem potentialFr_def (q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    potentialFr q r u n m l =
      r ^ 2 + r * q + q ^ 2 - q * u n (m + 1) (l + 1) +
        (q ^ 3 - r ^ 3) / (q - r + u n m (l + 1) - u n (m + 1) l) -
        (r + q + u n m l) * (r + q - u n (m + 1) (l + 1)) -
        (r + q - u n (m + 1) (l + 2)) * (q - r + u n m (l + 2) - u n (m + 1) (l + 1)) := rfl

theorem shiftedPotentialG_def (q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    shiftedPotentialG q r u n m l =
      r ^ 2 + r * q + q ^ 2 + q * u (n + 1) m l +
        (q ^ 3 - r ^ 3) / (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) -
        (r + q + u (n + 1) m l) * (r + q - u (n + 1) (m + 1) (l + 1)) +
        (r + q + u (n + 1) m (l - 1)) *
          (r - q + u (n + 1) (m + 1) (l - 1) - u (n + 1) m l) := rfl

theorem potentialGr_def (q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    potentialGr q r u n m l = shiftedPotentialG q r u (n - 1) (m - 1) l := rfl

/-- Rewriting the `u₀₀₁` corner Euler--Lagrange expression modulo `T_r Γ_{pqr}` as a difference
of potential expressions `F_r(p) - F_r(q)`. -/
theorem cornerELBSQU001_sub_shiftR_lkpCube (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU001 p q r u n m l - lkpCube p q r u n m (l + 1) =
      potentialFr p r (fun x y z ↦ u y x z) m n l - potentialFr q r u n m l := by
  rw [cornerELBSQU001_def, potentialFr_def, potentialFr_def, lkpCube_eq_shifted]
  simp only [quadDiff_apply]
  rw [div_cube_neg_swap r p (u (n + 1) m l) (u n m (l + 1)), show l + 1 + 1 = l + 2 by omega]
  ring

/-- Rewriting the `u₁₁₀` corner Euler--Lagrange expression modulo `T_r⁻¹ Γ_{pqr}` as a
difference of shifted potential expressions `\wt{\wh{G}}_r(p) - \wt{\wh{G}}_r(q)`. -/
theorem cornerELBSQU110_add_shiftRInv_lkpCube (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cornerELBSQU110 p q r u n m l + lkpCube p q r u n m (l - 1) =
      shiftedPotentialG p r (fun x y z ↦ u y x z) m n l - shiftedPotentialG q r u n m l := by
  rw [cornerELBSQU110_def, shiftedPotentialG_def, shiftedPotentialG_def, lkpCube_apply]
  simp only [quadDiff_apply]
  rw [div_cube_neg_swap r p (u (n + 1) (m + 1) l) (u n (m + 1) (l + 1)),
    show l - 1 + 1 = l by omega]
  ring

/-- Identification `F_r = 2 r² + v(n, m, l + 2) - w(n, m, l) - r u(n, m, l + 2)` on solutions of
the 3D coupled pure lattice Boussinesq system. -/
theorem potentialFr_eq_of_pureBoussinesq3D {p q r : ℝ} {u v w : ℤ → ℤ → ℤ → ℝ} {n m l : ℤ}
    (h00 : ExtBoussinesq3D ⟨0, 0, 1⟩ p q r u v w n m l)
    (h01 : ExtBoussinesq3D ⟨0, 0, 1⟩ p q r u v w n m (l + 1)) :
    potentialFr q r u n m l = 2 * r ^ 2 + v n m (l + 2) - w n m l - r * u n m (l + 2) := by
  have hA := h00.planeQR.eqA
  have hB := h01.planeQR.eqB
  simp only [dispPoly_apply, zero_mul, sub_zero, zero_add, one_mul] at hA
  rw [show l + 1 + 1 = l + 2 by omega] at hB
  rw [potentialFr_def, hA]
  linear_combination -hB

/-- Identification `G_r = 2 r² + v(n, m, l + 1) - w(n, m, l - 1) + r u(n, m, l - 1)` on
solutions of the 3D coupled pure lattice Boussinesq system. -/
theorem potentialGr_eq_of_pureBoussinesq3D {p q r : ℝ} {u v w : ℤ → ℤ → ℤ → ℝ} {n m l : ℤ}
    (h10 : ExtBoussinesq3D ⟨0, 0, 1⟩ p q r u v w n (m - 1) l)
    (h11 : ExtBoussinesq3D ⟨0, 0, 1⟩ p q r u v w n (m - 1) (l - 1)) :
    potentialGr q r u n m l =
      2 * r ^ 2 + v n m (l + 1) - w n m (l - 1) + r * u n m (l - 1) := by
  have hA := h10.planeQR.eqA
  have hC := h11.planeQR.eqC
  simp only [dispPoly_apply, zero_mul, sub_zero, zero_add, one_mul] at hA
  rw [show m - 1 + 1 = m by omega] at hA hC
  rw [show l - 1 + 1 = l by omega] at hC
  rw [potentialGr_def, shiftedPotentialG_def]
  rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega, hA]
  linear_combination -hC

/-- Eliminating the potential field `\ol{\ol{v}} - w` via `G_r - r \ub{u} = \ub{F}_r + r \ol{u}`
yields the 9-point scalar pure lattice Boussinesq equation on the `(q, r)` plane. -/
theorem potentialGr_sub_eq_potentialFr_add_iff_fullBSQ (q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    potentialGr q r u n m l - r * u n m (l - 1) =
      potentialFr q r u n m (l - 1) + r * u n m (l + 1) ↔
      FullBoussinesq2D ⟨0, 0, 1⟩ q r (fun m' l' ↦ u n m' l') m l := by
  rw [potentialGr_def, shiftedPotentialG_def, potentialFr_def, fullBoussinesq2D_def]
  simp only [dispPoly_apply, zero_mul, sub_zero, zero_add, one_mul]
  rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega,
    show l - 1 + 1 = l by omega, show l - 1 + 2 = l + 1 by omega]
  constructor <;> intro h <;> linear_combination -h

end PotentialReduction

end Papers.arxiv_2312_12684
