module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Dwivedi, Nitu Kumari, Ranjit
   Kumar Upadhyay, "Chaos synchronization: Using prey abundance to synchronize two chaotic GLV
   models", arXiv:2301.03557 (v1), https://arxiv.org/abs/2301.03557. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Core Definitions for the 3D Chaotic Generalized Lotka–Volterra Model

This module defines the three-dimensional generalized Lotka–Volterra (GLV) models, their
Jacobian matrices, equilibrium points, ecological octants, feedback-controlled dynamics, and
coupled five-dimensional drive–response systems studied in Dwivedi, Kumari, and Upadhyay
(`arXiv:2301.03557v1`), together with smoothness, Fréchet derivative, and divergence identities.

## Main declarations

* `Papers.arxiv_2301_03557.generalGlvField`: general $n$-species GLV vector field.
* `Papers.arxiv_2301_03557.glvBenchP`, `glvBenchQ`, `glvBenchR`: benchmark chaotic parameters
  $(p, q, r) = (2.9851, 3, 2)$.
* `Papers.arxiv_2301_03557.glvField`, `glvHT2Field`, `glvHT3Field`: the 3D GLV vector fields
  with linear, Holling type II, and Holling type III functional responses.
* `Papers.arxiv_2301_03557.glvJacobian`: exact $3 \times 3$ Jacobian matrix of `glvField`.
* `Papers.arxiv_2301_03557.eqX0`–`eqX4`, `nonnegOctant`, `posOctant`: the five equilibrium
  points and ecological octants.
* `Papers.arxiv_2301_03557.controlledGlvField`, `controlledGlvJacobian`: axial-equilibrium
  feedback-controlled GLV vector field and its Jacobian.
* `Papers.arxiv_2301_03557.activeCoupledField`, `activeCoupledJacobian`, `syncManifold`:
  five-dimensional drive–response system under active control and its synchronization manifold.
* `Papers.arxiv_2301_03557.contDiff_glvField`, `hasFDerivAt_glvField`,
  `coordJacobianMatrix_glvField`, `divergence_glvField`, `hasFDerivAt_controlledGlvField`:
  regularity, Jacobian, and divergence APIs.

## Source correspondence

- `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`):
  - Section `\label{sec2}` (L94–102): `generalGlvField`.
  - Section `\label{sec2.1}` (Model (1), L107–115): `glvField`, `glvBenchP`, `glvBenchQ`,
    `glvBenchR`.
  - Section `\label{sec2.2}` (Model (2), L170–177): `glvHT2Field`.
  - Section `\label{sec2.3}` (Model (3), L192–198): `glvHT3Field`.
  - Section `\label{sec3.4}` (Eqs. (21)–(24), L363–385): `glvJacobian`, `hasFDerivAt_glvField`,
    `coordJacobianMatrix_glvField`, `divergence_glvField`.
  - Section `\label{sec3.6}` (Eqs. (28)–(29), L416–446): `eqX0`, `eqX1`, `eqX2`, `eqX3`, `eqX4`,
    `nonnegOctant`, `posOctant`.
  - Section `\label{sec3.7}` (Eqs. (41), (43), L571–596): `controlledGlvField`,
    `controlledGlvJacobian`, `hasFDerivAt_controlledGlvField`.
  - Section `\label{sec4.1}` (Eqs. (50), (59), L645–660, L736–753): `activeCoupledField`,
    `activeCoupledJacobian`, `syncManifold`.

## Formalization Notes

In `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), equation (50) (L655) prints `x_{2d}` instead of
`x_{2r}` in the first response equation, and equation (59) (L747) prints `x_{2d}` and
`-1 + x_{1d} - \mu_1 x_{2d}` for entries `(4,1)` and `(4,4)` of the $5 \times 5$ Jacobian.
`activeCoupledField` and `activeCoupledJacobian` use the intended response dynamics matching
equations (53) (L687) and (62) (L787).
-/

public section

namespace Papers.arxiv_2301_03557

open PaperLib
open scoped ContDiff

/-! ### 1. General GLV Form and Benchmark Parameters -/

/-- The general $n$-species generalized Lotka–Volterra vector field
$\dot{x}_i = x_i (r_i + f_i(x))$. -/
def generalGlvField {n : ℕ} (r : Fin n → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i * (r i + f i x)

lemma generalGlvField_def {n : ℕ} (r : Fin n → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ) :
    generalGlvField r f = fun x i ↦ x i * (r i + f i x) := by rfl

@[simp] lemma generalGlvField_apply {n : ℕ} (r : Fin n → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    generalGlvField r f x i = x i * (r i + f i x) := by rfl

/-- Benchmark chaotic parameter $p = 2.9851$. -/
noncomputable def glvBenchP : ℝ := 29851 / 10000

/-- Benchmark chaotic parameter $q = 3$. -/
def glvBenchQ : ℝ := 3

/-- Benchmark chaotic parameter $r = 2$. -/
def glvBenchR : ℝ := 2

lemma glvBenchP_def : glvBenchP = 29851 / 10000 := by rfl
lemma glvBenchQ_def : glvBenchQ = 3 := by rfl
lemma glvBenchR_def : glvBenchR = 2 := by rfl

lemma glvBenchP_pos : 0 < glvBenchP := by rw [glvBenchP_def]; norm_num
lemma glvBenchQ_pos : 0 < glvBenchQ := by rw [glvBenchQ_def]; norm_num
lemma glvBenchR_pos : 0 < glvBenchR := by rw [glvBenchR_def]; norm_num
lemma glvBenchP_lt_glvBenchQ : glvBenchP < glvBenchQ := by
  rw [glvBenchP_def, glvBenchQ_def]; norm_num

/-! ### 2. Three-Dimensional GLV Models (Linear, Holling Type II, Holling Type III) -/

/-- Three-dimensional generalized Lotka–Volterra vector field with linear functional response:
$$\dot{x}_1 = x_1(1 - x_2 + r x_1 - p x_3 x_1),\quad
  \dot{x}_2 = x_2(-1 + x_1),\quad
  \dot{x}_3 = x_3(-q + p x_1^2).$$ -/
def glvField (p q r : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0),
    x 1 * (-1 + x 0),
    x 2 * (-q + p * (x 0) ^ 2)]

lemma glvField_def (p q r : ℝ) :
    glvField p q r = fun x ↦
      ![x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0),
        x 1 * (-1 + x 0),
        x 2 * (-q + p * (x 0) ^ 2)] := by rfl

@[simp] lemma glvField_zero (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvField p q r x 0 = x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0) := by rfl

@[simp] lemma glvField_one (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvField p q r x 1 = x 1 * (-1 + x 0) := by rfl

@[simp] lemma glvField_two (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvField p q r x 2 = x 2 * (-q + p * (x 0) ^ 2) := by rfl

/-- Three-dimensional GLV vector field with Holling type II (Cyrtoid) functional response between
prey and middle predator. -/
noncomputable def glvHT2Field (p q r d : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 - x 0 * x 1 / (x 0 + d) + r * (x 0) ^ 2 - p * (x 0) ^ 2 * x 2,
    -x 1 + x 1 * x 0 / (x 0 + d),
    -q * x 2 + p * x 2 * (x 0) ^ 2]

lemma glvHT2Field_def (p q r d : ℝ) :
    glvHT2Field p q r d = fun x ↦
      ![x 0 - x 0 * x 1 / (x 0 + d) + r * (x 0) ^ 2 - p * (x 0) ^ 2 * x 2,
        -x 1 + x 1 * x 0 / (x 0 + d),
        -q * x 2 + p * x 2 * (x 0) ^ 2] := by rfl

@[simp] lemma glvHT2Field_zero (p q r d : ℝ) (x : Fin 3 → ℝ) :
    glvHT2Field p q r d x 0 =
      x 0 - x 0 * x 1 / (x 0 + d) + r * (x 0) ^ 2 - p * (x 0) ^ 2 * x 2 := by rfl

@[simp] lemma glvHT2Field_one (p q r d : ℝ) (x : Fin 3 → ℝ) :
    glvHT2Field p q r d x 1 = -x 1 + x 1 * x 0 / (x 0 + d) := by rfl

@[simp] lemma glvHT2Field_two (p q r d : ℝ) (x : Fin 3 → ℝ) :
    glvHT2Field p q r d x 2 = -q * x 2 + p * x 2 * (x 0) ^ 2 := by rfl

/-- Three-dimensional GLV vector field with Holling type III (Sigmoid) functional response between
prey and top predator. -/
noncomputable def glvHT3Field (p q r d : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 - x 0 * x 1 + r * (x 0) ^ 2 - p * ((x 0) ^ 2 * x 2 / ((x 0) ^ 2 + d)),
    -x 1 + x 0 * x 1,
    -q * x 2 + p * ((x 0) ^ 2 * x 2 / ((x 0) ^ 2 + d))]

lemma glvHT3Field_def (p q r d : ℝ) :
    glvHT3Field p q r d = fun x ↦
      ![x 0 - x 0 * x 1 + r * (x 0) ^ 2 - p * ((x 0) ^ 2 * x 2 / ((x 0) ^ 2 + d)),
        -x 1 + x 0 * x 1,
        -q * x 2 + p * ((x 0) ^ 2 * x 2 / ((x 0) ^ 2 + d))] := by rfl

@[simp] lemma glvHT3Field_zero (p q r d : ℝ) (x : Fin 3 → ℝ) :
    glvHT3Field p q r d x 0 =
      x 0 - x 0 * x 1 + r * (x 0) ^ 2 - p * ((x 0) ^ 2 * x 2 / ((x 0) ^ 2 + d)) := by rfl

@[simp] lemma glvHT3Field_one (p q r d : ℝ) (x : Fin 3 → ℝ) :
    glvHT3Field p q r d x 1 = -x 1 + x 0 * x 1 := by rfl

@[simp] lemma glvHT3Field_two (p q r d : ℝ) (x : Fin 3 → ℝ) :
    glvHT3Field p q r d x 2 = -q * x 2 + p * ((x 0) ^ 2 * x 2 / ((x 0) ^ 2 + d)) := by rfl

/-! ### 3. Jacobian Matrix of the Linear-Response GLV Model -/

/-- The exact $3 \times 3$ Jacobian matrix of `glvField p q r` at `x`. -/
def glvJacobian (p q r : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - x 1 + 2 * r * x 0 - 2 * p * x 0 * x 2
    | 0, 1 => -x 0
    | 0, 2 => -p * (x 0) ^ 2
    | 1, 0 => x 1
    | 1, 1 => -1 + x 0
    | 1, 2 => 0
    | 2, 0 => 2 * p * x 0 * x 2
    | 2, 1 => 0
    | 2, 2 => -q + p * (x 0) ^ 2

lemma glvJacobian_def (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - x 1 + 2 * r * x 0 - 2 * p * x 0 * x 2
        | 0, 1 => -x 0
        | 0, 2 => -p * (x 0) ^ 2
        | 1, 0 => x 1
        | 1, 1 => -1 + x 0
        | 1, 2 => 0
        | 2, 0 => 2 * p * x 0 * x 2
        | 2, 1 => 0
        | 2, 2 => -q + p * (x 0) ^ 2 := by rfl

@[simp] lemma glvJacobian_00 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 0 0 = 1 - x 1 + 2 * r * x 0 - 2 * p * x 0 * x 2 := by rfl
@[simp] lemma glvJacobian_01 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 0 1 = -x 0 := by rfl
@[simp] lemma glvJacobian_02 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 0 2 = -p * (x 0) ^ 2 := by rfl
@[simp] lemma glvJacobian_10 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 1 0 = x 1 := by rfl
@[simp] lemma glvJacobian_11 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 1 1 = -1 + x 0 := by rfl
@[simp] lemma glvJacobian_12 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 1 2 = 0 := by rfl
@[simp] lemma glvJacobian_20 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 2 0 = 2 * p * x 0 * x 2 := by rfl
@[simp] lemma glvJacobian_21 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 2 1 = 0 := by rfl
@[simp] lemma glvJacobian_22 (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvJacobian p q r x 2 2 = -q + p * (x 0) ^ 2 := by rfl

/-! ### 4. Equilibrium Points and Ecological Octants -/

/-- The trivial equilibrium point $X_0^* = (0, 0, 0)$. -/
def eqX0 : Fin 3 → ℝ := ![0, 0, 0]

/-- The axial equilibrium point $X_1^* = (1, 1 + r, 0)$. -/
def eqX1 (r : ℝ) : Fin 3 → ℝ := ![1, 1 + r, 0]

/-- The planar equilibrium point $X_2^* = (\sqrt{q/p}, 0, (1 + r\sqrt{q/p}) / \sqrt{pq})$. -/
noncomputable def eqX2 (p q r : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (q / p), 0, (1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)]

/-- The fourth equilibrium point $X_3^* = (-1/r, 0, 0)$ (ecologically infeasible for $r > 0$). -/
noncomputable def eqX3 (r : ℝ) : Fin 3 → ℝ := ![-(1 / r), 0, 0]

/-- The fifth equilibrium point $X_4^* = (-\sqrt{q/p}, 0, (-1 + r\sqrt{q/p}) / \sqrt{pq})$
(ecologically infeasible for $p, q > 0$). -/
noncomputable def eqX4 (p q r : ℝ) : Fin 3 → ℝ :=
  ![-Real.sqrt (q / p), 0, (-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)]

lemma eqX0_def : eqX0 = ![0, 0, 0] := by rfl
lemma eqX1_def (r : ℝ) : eqX1 r = ![1, 1 + r, 0] := by rfl
lemma eqX2_def (p q r : ℝ) :
    eqX2 p q r =
      ![Real.sqrt (q / p), 0, (1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)] := by rfl
lemma eqX3_def (r : ℝ) : eqX3 r = ![-(1 / r), 0, 0] := by rfl
lemma eqX4_def (p q r : ℝ) :
    eqX4 p q r =
      ![-Real.sqrt (q / p), 0, (-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)] := by rfl

@[simp] lemma eqX0_zero : eqX0 0 = 0 := by rfl
@[simp] lemma eqX0_one : eqX0 1 = 0 := by rfl
@[simp] lemma eqX0_two : eqX0 2 = 0 := by rfl
lemma eqX0_eq_zero : eqX0 = 0 := by ext i; fin_cases i <;> rfl

@[simp] lemma eqX1_zero (r : ℝ) : eqX1 r 0 = 1 := by rfl
@[simp] lemma eqX1_one (r : ℝ) : eqX1 r 1 = 1 + r := by rfl
@[simp] lemma eqX1_two (r : ℝ) : eqX1 r 2 = 0 := by rfl

@[simp] lemma eqX2_zero (p q r : ℝ) : eqX2 p q r 0 = Real.sqrt (q / p) := by rfl
@[simp] lemma eqX2_one (p q r : ℝ) : eqX2 p q r 1 = 0 := by rfl
@[simp] lemma eqX2_two (p q r : ℝ) :
    eqX2 p q r 2 = (1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q) := by rfl

@[simp] lemma eqX3_zero (r : ℝ) : eqX3 r 0 = -(1 / r) := by rfl
@[simp] lemma eqX3_one (r : ℝ) : eqX3 r 1 = 0 := by rfl
@[simp] lemma eqX3_two (r : ℝ) : eqX3 r 2 = 0 := by rfl

@[simp] lemma eqX4_zero (p q r : ℝ) : eqX4 p q r 0 = -Real.sqrt (q / p) := by rfl
@[simp] lemma eqX4_one (p q r : ℝ) : eqX4 p q r 1 = 0 := by rfl
@[simp] lemma eqX4_two (p q r : ℝ) :
    eqX4 p q r 2 = (-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q) := by rfl

/-- The nonnegative ecological octant $\mathbb{R}_+^3 = \{x \in \mathbb{R}^3 \mid x_i \ge 0\}$. -/
def nonnegOctant : Set (Fin 3 → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- The strictly positive ecological octant $\{x \in \mathbb{R}^3 \mid x_i > 0\}$. -/
def posOctant : Set (Fin 3 → ℝ) := {x | ∀ i, 0 < x i}

lemma nonnegOctant_def : nonnegOctant = {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} := by rfl
lemma posOctant_def : posOctant = {x : Fin 3 → ℝ | ∀ i, 0 < x i} := by rfl

@[simp] lemma mem_nonnegOctant_iff {x : Fin 3 → ℝ} :
    x ∈ nonnegOctant ↔ ∀ i, 0 ≤ x i := by exact Iff.rfl

@[simp] lemma mem_posOctant_iff {x : Fin 3 → ℝ} :
    x ∈ posOctant ↔ ∀ i, 0 < x i := by exact Iff.rfl

/-! ### 5. Controlled Axial System and Active Coupled Drive–Response System -/

/-- The feedback-controlled 3D GLV vector field targeting the axial equilibrium
$X_1^* = (1, 1 + r, 0)$ with linear feedback gains $\mu_1, \mu_2, \mu_3$. -/
def controlledGlvField (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0) - μ₁ * (x 0 - 1),
    x 1 * (-1 + x 0) - μ₂ * (x 1 - (1 + r)),
    x 2 * (-q + p * (x 0) ^ 2) - μ₃ * x 2]

lemma controlledGlvField_def (p q r μ₁ μ₂ μ₃ : ℝ) :
    controlledGlvField p q r μ₁ μ₂ μ₃ = fun x ↦
      ![x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0) - μ₁ * (x 0 - 1),
        x 1 * (-1 + x 0) - μ₂ * (x 1 - (1 + r)),
        x 2 * (-q + p * (x 0) ^ 2) - μ₃ * x 2] := by rfl

@[simp] lemma controlledGlvField_zero (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) :
    controlledGlvField p q r μ₁ μ₂ μ₃ x 0 =
      x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0) - μ₁ * (x 0 - 1) := by rfl

@[simp] lemma controlledGlvField_one (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) :
    controlledGlvField p q r μ₁ μ₂ μ₃ x 1 = x 1 * (-1 + x 0) - μ₂ * (x 1 - (1 + r)) := by rfl

@[simp] lemma controlledGlvField_two (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) :
    controlledGlvField p q r μ₁ μ₂ μ₃ x 2 = x 2 * (-q + p * (x 0) ^ 2) - μ₃ * x 2 := by rfl

/-- The exact $3 \times 3$ Jacobian matrix of `controlledGlvField p q r μ₁ μ₂ μ₃` at `x`. -/
def controlledGlvJacobian (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  glvJacobian p q r x - Matrix.diagonal ![μ₁, μ₂, μ₃]

lemma controlledGlvJacobian_def (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) :
    controlledGlvJacobian p q r μ₁ μ₂ μ₃ x =
      glvJacobian p q r x - Matrix.diagonal ![μ₁, μ₂, μ₃] := by rfl

@[simp] lemma controlledGlvJacobian_apply (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    controlledGlvJacobian p q r μ₁ μ₂ μ₃ x i j =
      glvJacobian p q r x i j - Matrix.diagonal ![μ₁, μ₂, μ₃] i j := by rfl

/-- Five-dimensional coupled drive–response GLV vector field under active linear control
$u_1 = -\mu_1(x_{2r} - x_{2d})$ and $u_2 = -\mu_2(x_{3r} - x_{3d})$, with coordinates
`y = (x₁d, x₂d, x₃d, x₂r, x₃r)`. -/
def activeCoupledField (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![y 0 * (1 - y 1 + r * y 0 - p * y 2 * y 0),
    y 1 * (-1 + y 0),
    y 2 * (-q + p * (y 0) ^ 2),
    y 3 * (-1 + y 0) - μ₁ * (y 3 - y 1),
    y 4 * (-q + p * (y 0) ^ 2) - μ₂ * (y 4 - y 2)]

lemma activeCoupledField_def (p q r μ₁ μ₂ : ℝ) :
    activeCoupledField p q r μ₁ μ₂ = fun y ↦
      ![y 0 * (1 - y 1 + r * y 0 - p * y 2 * y 0),
        y 1 * (-1 + y 0),
        y 2 * (-q + p * (y 0) ^ 2),
        y 3 * (-1 + y 0) - μ₁ * (y 3 - y 1),
        y 4 * (-q + p * (y 0) ^ 2) - μ₂ * (y 4 - y 2)] := by rfl

@[simp] lemma activeCoupledField_zero (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) :
    activeCoupledField p q r μ₁ μ₂ y 0 = y 0 * (1 - y 1 + r * y 0 - p * y 2 * y 0) := by rfl

@[simp] lemma activeCoupledField_one (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) :
    activeCoupledField p q r μ₁ μ₂ y 1 = y 1 * (-1 + y 0) := by rfl

@[simp] lemma activeCoupledField_two (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) :
    activeCoupledField p q r μ₁ μ₂ y 2 = y 2 * (-q + p * (y 0) ^ 2) := by rfl

@[simp] lemma activeCoupledField_three (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) :
    activeCoupledField p q r μ₁ μ₂ y 3 = y 3 * (-1 + y 0) - μ₁ * (y 3 - y 1) := by rfl

@[simp] lemma activeCoupledField_four (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) :
    activeCoupledField p q r μ₁ μ₂ y 4 = y 4 * (-q + p * (y 0) ^ 2) - μ₂ * (y 4 - y 2) := by rfl

/-- Exact $5 \times 5$ Jacobian matrix of `activeCoupledField p q r μ₁ μ₂` at `y`. -/
def activeCoupledJacobian (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - y 1 + 2 * (r - p * y 2) * y 0
    | 0, 1 => -y 0
    | 0, 2 => -p * (y 0) ^ 2
    | 1, 0 => y 1
    | 1, 1 => -1 + y 0
    | 2, 0 => 2 * p * y 0 * y 2
    | 2, 2 => -q + p * (y 0) ^ 2
    | 3, 0 => y 3
    | 3, 1 => μ₁
    | 3, 3 => -1 + y 0 - μ₁
    | 4, 0 => 2 * p * y 4 * y 0
    | 4, 2 => μ₂
    | 4, 4 => -q + p * (y 0) ^ 2 - μ₂
    | _, _ => 0

lemma activeCoupledJacobian_def (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) :
    activeCoupledJacobian p q r μ₁ μ₂ y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - y 1 + 2 * (r - p * y 2) * y 0
        | 0, 1 => -y 0
        | 0, 2 => -p * (y 0) ^ 2
        | 1, 0 => y 1
        | 1, 1 => -1 + y 0
        | 2, 0 => 2 * p * y 0 * y 2
        | 2, 2 => -q + p * (y 0) ^ 2
        | 3, 0 => y 3
        | 3, 1 => μ₁
        | 3, 3 => -1 + y 0 - μ₁
        | 4, 0 => 2 * p * y 4 * y 0
        | 4, 2 => μ₂
        | 4, 4 => -q + p * (y 0) ^ 2 - μ₂
        | _, _ => 0 := by rfl

/-- The identical synchronization manifold $\Omega = \{y \in \mathbb{R}^5 \mid x_{2d} = x_{2r},\;
x_{3d} = x_{3r}\}$. -/
def syncManifold : Set (Fin 5 → ℝ) := {y | y 1 = y 3 ∧ y 2 = y 4}

lemma syncManifold_def : syncManifold = {y : Fin 5 → ℝ | y 1 = y 3 ∧ y 2 = y 4} := by rfl

@[simp] lemma mem_syncManifold_iff {y : Fin 5 → ℝ} :
    y ∈ syncManifold ↔ y 1 = y 3 ∧ y 2 = y 4 := by exact Iff.rfl

/-! ### 6. Smoothness, Fréchet Derivatives, and Divergence of the GLV Vector Field -/

/-- The 3D linear-response GLV vector field is smooth ($C^\infty$) of every regularity order. -/
theorem contDiff_glvField (p q r : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (glvField p q r) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ k (fun x : Fin 3 → ℝ ↦ x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0))
    fun_prop
  · change ContDiff ℝ k (fun x : Fin 3 → ℝ ↦ x 1 * (-1 + x 0))
    fun_prop
  · change ContDiff ℝ k (fun x : Fin 3 → ℝ ↦ x 2 * (-q + p * (x 0) ^ 2))
    fun_prop

/-- The Fréchet derivative of `glvField p q r` at `x` is given by `glvJacobian p q r x`. -/
theorem hasFDerivAt_glvField (p q r : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (glvField p q r)
      (LinearMap.toContinuousLinearMap (glvJacobian p q r x).mulVecLin) x := by
  let L : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (LinearMap.toContinuousLinearMap (glvJacobian p q r x).mulVecLin)
  have hpi : HasFDerivAt (glvField p q r) (ContinuousLinearMap.pi L) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    let π₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
    let π₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
    let π₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
    have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) π₀ x := π₀.hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) π₁ x := π₁.hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) π₂ x := π₂.hasFDerivAt
    fin_cases i
    · have hinner := (((hasFDerivAt_const (1 : ℝ) x).sub h1).add (h0.const_mul r)).sub
        ((h2.const_mul p).mul h0)
      refine (h0.mul hinner).congr_fderiv ?_
      ext v
      simp [L, π₀, π₁, π₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · refine (h1.mul ((hasFDerivAt_const (-1 : ℝ) x).add h0)).congr_fderiv ?_
      ext v
      simp [L, π₀, π₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have hsq : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 0) ^ 2) ((2 * (x 0) ^ 1) • π₀) x := by
        simpa [Nat.cast_ofNat] using h0.pow 2
      refine (h2.mul ((hasFDerivAt_const (-q) x).add (hsq.const_mul p))).congr_fderiv ?_
      ext v
      simp [L, π₀, π₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  refine hpi.congr_fderiv ?_
  ext v i
  simp [L]

/-- `glvField p q r` is everywhere differentiable on $\mathbb{R}^3$. -/
theorem differentiable_glvField (p q r : ℝ) : Differentiable ℝ (glvField p q r) :=
  fun x ↦ (hasFDerivAt_glvField p q r x).differentiableAt

/-- The coordinate Jacobian matrix of `glvField p q r` coincides with `glvJacobian p q r`. -/
theorem coordJacobianMatrix_glvField (p q r : ℝ) (x : Fin 3 → ℝ) :
    Dynamics.coordJacobianMatrix (glvField p q r) x = glvJacobian p q r x := by
  ext i j
  rw [Dynamics.coordJacobianMatrix_apply, Dynamics.partialDeriv_apply]
  have hproj : HasFDerivAt (fun y : Fin 3 → ℝ ↦ glvField p q r y i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (LinearMap.toContinuousLinearMap (glvJacobian p q r x).mulVecLin)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp x
        (hasFDerivAt_glvField p q r x)
  rw [hproj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply]

/-- Exact divergence of the 3D GLV vector field:
$\nabla \cdot H(x) = -q - x_2 + (2r + 1 + p x_1 - 2p x_3) x_1$. -/
theorem divergence_glvField (p q r : ℝ) (x : Fin 3 → ℝ) :
    Dynamics.divergence (glvField p q r) x =
      -q - x 1 + (2 * r + 1 + p * x 0 - 2 * p * x 2) * x 0 := by
  rw [Dynamics.divergence_def, Fin.sum_univ_three]
  have hcoord : ∀ i : Fin 3,
      Dynamics.partialDeriv i (fun y ↦ glvField p q r y i) x = glvJacobian p q r x i i := by
    intro i
    have h := congrFun (congrFun (coordJacobianMatrix_glvField p q r x) i) i
    simpa [Dynamics.coordJacobianMatrix_apply] using h
  rw [hcoord 0, hcoord 1, hcoord 2]
  simp only [Fin.isValue, glvJacobian_00, glvJacobian_11, glvJacobian_22]
  ring

/-- The Fréchet derivative of `controlledGlvField p q r μ₁ μ₂ μ₃` at `x` is given by
`controlledGlvJacobian p q r μ₁ μ₂ μ₃ x`. -/
theorem hasFDerivAt_controlledGlvField (p q r μ₁ μ₂ μ₃ : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (controlledGlvField p q r μ₁ μ₂ μ₃)
      (LinearMap.toContinuousLinearMap (controlledGlvJacobian p q r μ₁ μ₂ μ₃ x).mulVecLin) x := by
  have heq : controlledGlvField p q r μ₁ μ₂ μ₃ = fun y ↦
      glvField p q r y -
        (LinearMap.toContinuousLinearMap (Matrix.diagonal ![μ₁, μ₂, μ₃]).mulVecLin) y +
        ![μ₁, μ₂ * (1 + r), 0] := by
    funext y
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal] <;> ring
  rw [heq]
  have hsub := (hasFDerivAt_glvField p q r x).sub
    (LinearMap.toContinuousLinearMap (Matrix.diagonal ![μ₁, μ₂, μ₃]).mulVecLin).hasFDerivAt
  have hadd := hsub.add (hasFDerivAt_const (![μ₁, μ₂ * (1 + r), 0] : Fin 3 → ℝ) x)
  refine hadd.congr_fderiv ?_
  ext v i
  simp [controlledGlvJacobian]

/-- The Fréchet derivative of `activeCoupledField p q r μ₁ μ₂` at `y` is given by
`activeCoupledJacobian p q r μ₁ μ₂ y`. -/
theorem hasFDerivAt_activeCoupledField (p q r μ₁ μ₂ : ℝ) (y : Fin 5 → ℝ) :
    HasFDerivAt (activeCoupledField p q r μ₁ μ₂)
      (LinearMap.toContinuousLinearMap (activeCoupledJacobian p q r μ₁ μ₂ y).mulVecLin) y := by
  let L : Fin 5 → ((Fin 5 → ℝ) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (LinearMap.toContinuousLinearMap (activeCoupledJacobian p q r μ₁ μ₂ y).mulVecLin)
  have hpi : HasFDerivAt (activeCoupledField p q r μ₁ μ₂) (ContinuousLinearMap.pi L) y := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    let π : Fin 5 → ((Fin 5 → ℝ) →L[ℝ] ℝ) := fun j ↦ ContinuousLinearMap.proj (R := ℝ) j
    have hp : ∀ j : Fin 5, HasFDerivAt (fun z : Fin 5 → ℝ ↦ z j) (π j) y :=
      fun j ↦ (π j).hasFDerivAt
    fin_cases i
    · have hinner := (((hasFDerivAt_const (1 : ℝ) y).sub (hp 1)).add ((hp 0).const_mul r)).sub
        (((hp 2).const_mul p).mul (hp 0))
      refine ((hp 0).mul hinner).congr_fderiv ?_
      ext v
      simp [L, π, activeCoupledJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      ring
    · refine ((hp 1).mul ((hasFDerivAt_const (-1 : ℝ) y).add (hp 0))).congr_fderiv ?_
      ext v
      simp [L, π, activeCoupledJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    · have hsq : HasFDerivAt (fun z : Fin 5 → ℝ ↦ (z 0) ^ 2) ((2 * (y 0) ^ 1) • π 0) y := by
        simpa [Nat.cast_ofNat] using (hp 0).pow 2
      refine ((hp 2).mul ((hasFDerivAt_const (-q) y).add (hsq.const_mul p))).congr_fderiv ?_
      ext v
      simp [L, π, activeCoupledJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      ring
    · have h1 := (hp 3).mul ((hasFDerivAt_const (-1 : ℝ) y).add (hp 0))
      have h2 := ((hp 3).sub (hp 1)).const_mul μ₁
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      simp [L, π, activeCoupledJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      ring
    · have hsq : HasFDerivAt (fun z : Fin 5 → ℝ ↦ (z 0) ^ 2) ((2 * (y 0) ^ 1) • π 0) y := by
        simpa [Nat.cast_ofNat] using (hp 0).pow 2
      have h1 := (hp 4).mul ((hasFDerivAt_const (-q) y).add (hsq.const_mul p))
      have h2 := ((hp 4).sub (hp 2)).const_mul μ₂
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      simp [L, π, activeCoupledJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      ring
  refine hpi.congr_fderiv ?_
  ext v i
  simp [L]

end Papers.arxiv_2301_03557
