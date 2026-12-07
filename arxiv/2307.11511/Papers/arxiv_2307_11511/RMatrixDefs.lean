module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v2), https://arxiv.org/abs/2307.11511v2, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Definitions for the $D^{(2)}_3$ Spin Chain R-Matrix

This module defines the $6$-dimensional fundamental spin space (`Fin 6`, corresponding to
1-indexed states `1..6`), the $36 \times 36$ trigonometric $D^{(2)}_3$ R-matrix `rMat γ u`
following Jimbo (1986) and Nepomechie–Pimenta–Retore (2017) with normalization
$\mathbb{R}(u) = e^{-2u - 6i\gamma} R_J(e^u)$, the scalar prefactor `xi γ u`, the $U(1)$
generators `h1Mat`, `h2Mat`, the crossing matrix `vMat γ`, the quasiperiodicity / $Z_2$ matrix
`uMat`, the symmetry matrix `wMat u`, the diagonal twist matrix `kMat φ₁ φ₂`, and two- and
three-site tensor operations `permMat`, `swap21`, `partialTranspose1`, `partialTranspose2`,
`op12`, `op13`, `op23`.

## Main declarations

* `Papers.arxiv_2307_11511.barSpin`: charge-conjugation involution `a ↦ 5 - a` on `Fin 6`.
* `Papers.arxiv_2307_11511.h1Mat`, `Papers.arxiv_2307_11511.h2Mat`: $U(1)$ Cartan generators.
* `Papers.arxiv_2307_11511.vMat`, `Papers.arxiv_2307_11511.uMat`,
  `Papers.arxiv_2307_11511.wMat`, `Papers.arxiv_2307_11511.kMat`: symmetry and boundary twist
  matrices.
* `Papers.arxiv_2307_11511.permMat`, `Papers.arxiv_2307_11511.swap21`,
  `Papers.arxiv_2307_11511.partialTranspose1`, `Papers.arxiv_2307_11511.partialTranspose2`,
  `Papers.arxiv_2307_11511.op12`, `Papers.arxiv_2307_11511.op13`,
  `Papers.arxiv_2307_11511.op23`: two- and three-site tensor embedding and transpose operators.
* `Papers.arxiv_2307_11511.xi`, `Papers.arxiv_2307_11511.rEntryJ`,
  `Papers.arxiv_2307_11511.rMatJ`, `Papers.arxiv_2307_11511.rMat`: the $D^{(2)}_3$ R-matrix
  and its polynomial core.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v2`, Section 2.1, Eqs.
  `\eqref{YBE}`–`\eqref{RWsymmetry}`, `\eqref{twistmatrix}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_11511

open Complex Matrix

/-- Conjugated spin index `a ↦ 5 - a` on `Fin 6` (corresponding to `a ↦ 7 - a` in 1-based
indexing). -/
def barSpin (a : Fin 6) : Fin 6 := ⟨5 - a.val, by omega⟩

theorem barSpin_def (a : Fin 6) : barSpin a = ⟨5 - a.val, by omega⟩ := by rfl

@[simp]
theorem barSpin_val (a : Fin 6) : (barSpin a).val = 5 - a.val := by rfl

@[simp]
theorem barSpin_barSpin (a : Fin 6) : barSpin (barSpin a) = a := by
  ext; simp only [barSpin_val]; omega

@[simp] theorem barSpin_zero : barSpin 0 = 5 := by rfl
@[simp] theorem barSpin_one : barSpin 1 = 4 := by rfl
@[simp] theorem barSpin_two : barSpin 2 = 3 := by rfl
@[simp] theorem barSpin_three : barSpin 3 = 2 := by rfl
@[simp] theorem barSpin_four : barSpin 4 = 1 := by rfl
@[simp] theorem barSpin_five : barSpin 5 = 0 := by rfl

/-- Boolean predicate identifying the two weight-zero middle basis states (`2` and `3`, i.e., `3`
and `4` in 1-based indexing). -/
def isMidSpin (a : Fin 6) : Bool := decide (a = 2 ∨ a = 3)

theorem isMidSpin_def (a : Fin 6) : isMidSpin a = decide (a = 2 ∨ a = 3) := by rfl

@[simp] theorem isMidSpin_zero : isMidSpin 0 = false := by rfl
@[simp] theorem isMidSpin_one : isMidSpin 1 = false := by rfl
@[simp] theorem isMidSpin_two : isMidSpin 2 = true := by rfl
@[simp] theorem isMidSpin_three : isMidSpin 3 = true := by rfl
@[simp] theorem isMidSpin_four : isMidSpin 4 = false := by rfl
@[simp] theorem isMidSpin_five : isMidSpin 5 = false := by rfl

/-- First $U(1)$ charge on a single spin site (`+1` at `0`, `-1` at `5`, `0` elsewhere). -/
def h1Weight (a : Fin 6) : ℂ :=
  if a = 0 then 1 else if a = 5 then -1 else 0

/-- Second $U(1)$ charge on a single spin site (`+1` at `1`, `-1` at `4`, `0` elsewhere). -/
def h2Weight (a : Fin 6) : ℂ :=
  if a = 1 then 1 else if a = 4 then -1 else 0

theorem h1Weight_def (a : Fin 6) :
    h1Weight a = if a = 0 then 1 else if a = 5 then -1 else 0 := by rfl

theorem h2Weight_def (a : Fin 6) :
    h2Weight a = if a = 1 then 1 else if a = 4 then -1 else 0 := by rfl

@[simp]
theorem h1Weight_eq_apply (a : Fin 6) :
    h1Weight a = if a = 0 then 1 else if a = 5 then -1 else 0 := by rfl

@[simp]
theorem h2Weight_eq_apply (a : Fin 6) :
    h2Weight a = if a = 1 then 1 else if a = 4 then -1 else 0 := by rfl

/-- First $6 \times 6$ $U(1)$ Cartan generator `h₁ = e^{(1,1)} - e^{(6,6)}`. -/
def h1Mat : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal h1Weight

/-- Second $6 \times 6$ $U(1)$ Cartan generator `h₂ = e^{(2,2)} - e^{(5,5)}`. -/
def h2Mat : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal h2Weight

theorem h1Mat_def : h1Mat = Matrix.diagonal h1Weight := by rfl

theorem h2Mat_def : h2Mat = Matrix.diagonal h2Weight := by rfl

@[simp]
theorem h1Mat_apply (a b : Fin 6) :
    h1Mat a b = if a = b then h1Weight a else 0 := by
  simp only [h1Mat, Matrix.diagonal_apply]

@[simp]
theorem h2Mat_apply (a b : Fin 6) :
    h2Mat a b = if a = b then h2Weight a else 0 := by
  simp only [h2Mat, Matrix.diagonal_apply]

/-- Crossing matrix `V` with entries `e^{-3iγ}, e^{-iγ}, 1, 1, e^{iγ}, e^{3iγ}` on the
antidiagonal. -/
noncomputable def vMat (γ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b ↦
    if b = barSpin a then
      match a with
      | 0 => Complex.exp (-3 * Complex.I * γ)
      | 1 => Complex.exp (-Complex.I * γ)
      | 2 => 1
      | 3 => 1
      | 4 => Complex.exp (Complex.I * γ)
      | 5 => Complex.exp (3 * Complex.I * γ)
    else 0

theorem vMat_def (γ : ℂ) :
    vMat γ = Matrix.of fun a b ↦
      if b = barSpin a then
        match a with
        | 0 => Complex.exp (-3 * Complex.I * γ)
        | 1 => Complex.exp (-Complex.I * γ)
        | 2 => 1
        | 3 => 1
        | 4 => Complex.exp (Complex.I * γ)
        | 5 => Complex.exp (3 * Complex.I * γ)
      else 0 := by rfl

@[simp]
theorem vMat_apply (γ : ℂ) (a b : Fin 6) :
    vMat γ a b =
      if b = barSpin a then
        match a with
        | 0 => Complex.exp (-3 * Complex.I * γ)
        | 1 => Complex.exp (-Complex.I * γ)
        | 2 => 1
        | 3 => 1
        | 4 => Complex.exp (Complex.I * γ)
        | 5 => Complex.exp (3 * Complex.I * γ)
      else 0 := by rfl

/-- Quasiperiodicity and $Z_2$ symmetry matrix `U`, swapping the two middle basis states `2` and
`3` and fixing the remaining four states. -/
def uMat : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b ↦
    if isMidSpin a then (if b = barSpin a then 1 else 0)
    else (if b = a then 1 else 0)

theorem uMat_def :
    uMat = Matrix.of fun a b ↦
      if isMidSpin a then (if b = barSpin a then 1 else 0)
      else (if b = a then 1 else 0) := by rfl

@[simp]
theorem uMat_apply (a b : Fin 6) :
    uMat a b =
      if isMidSpin a then (if b = barSpin a then 1 else 0)
      else (if b = a then 1 else 0) := by rfl

/-- Spectral-parameter-dependent involution `W(u)` satisfying `W(u)² = 1` and
`W₁(u) W₂(0) R₁₂(u) W₁(u) W₂(0) = R₁₂(u)`. -/
noncomputable def wMat (u : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b ↦
    if a = 0 ∧ b = 4 then Complex.exp (-u)
    else if a = 1 ∧ b = 5 then -Complex.exp (-u)
    else if a = 2 ∧ b = 2 then 1
    else if a = 3 ∧ b = 3 then -1
    else if a = 4 ∧ b = 0 then Complex.exp u
    else if a = 5 ∧ b = 1 then -Complex.exp u
    else 0

theorem wMat_def (u : ℂ) :
    wMat u = Matrix.of fun a b ↦
      if a = 0 ∧ b = 4 then Complex.exp (-u)
      else if a = 1 ∧ b = 5 then -Complex.exp (-u)
      else if a = 2 ∧ b = 2 then 1
      else if a = 3 ∧ b = 3 then -1
      else if a = 4 ∧ b = 0 then Complex.exp u
      else if a = 5 ∧ b = 1 then -Complex.exp u
      else 0 := by rfl

@[simp]
theorem wMat_apply (u : ℂ) (a b : Fin 6) :
    wMat u a b =
      if a = 0 ∧ b = 4 then Complex.exp (-u)
      else if a = 1 ∧ b = 5 then -Complex.exp (-u)
      else if a = 2 ∧ b = 2 then 1
      else if a = 3 ∧ b = 3 then -1
      else if a = 4 ∧ b = 0 then Complex.exp u
      else if a = 5 ∧ b = 1 then -Complex.exp u
      else 0 := by rfl

/-- Diagonal twist matrix `K(φ₁, φ₂) = diag(e^{iφ₁}, e^{iφ₂}, 1, 1, e^{-iφ₂}, e^{-iφ₁})`. -/
noncomputable def kMat (φ₁ φ₂ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal fun a ↦
    Complex.exp (Complex.I * φ₁ * h1Weight a + Complex.I * φ₂ * h2Weight a)

theorem kMat_def (φ₁ φ₂ : ℂ) :
    kMat φ₁ φ₂ = Matrix.diagonal fun a ↦
      Complex.exp (Complex.I * φ₁ * h1Weight a + Complex.I * φ₂ * h2Weight a) := by rfl

@[simp]
theorem kMat_apply (φ₁ φ₂ : ℂ) (a b : Fin 6) :
    kMat φ₁ φ₂ a b = if a = b then
      Complex.exp (Complex.I * φ₁ * h1Weight a + Complex.I * φ₂ * h2Weight a) else 0 := by
  simp only [kMat, Matrix.diagonal_apply]

/-- Two-site permutation operator `P₁₂` on `n × n`. -/
def permMat (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    Matrix (n × n) (n × n) R :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem permMat_def (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    permMat n R = Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

@[simp]
theorem permMat_apply {n R : Type*} [Zero R] [One R] [DecidableEq n] (a b c d : n) :
    permMat n R (a, b) (c, d) = if a = d ∧ b = c then 1 else 0 := by rfl

/-- Swap two tensor factors of a bipartite matrix: `M₂₁ = P₁₂ M P₁₂`. -/
def swap21 {n R : Type*} (M : Matrix (n × n) (n × n) R) : Matrix (n × n) (n × n) R :=
  Matrix.of fun p q ↦ M (p.2, p.1) (q.2, q.1)

theorem swap21_def {n R : Type*} (M : Matrix (n × n) (n × n) R) :
    swap21 M = Matrix.of fun p q ↦ M (p.2, p.1) (q.2, q.1) := by rfl

@[simp]
theorem swap21_apply {n R : Type*} (M : Matrix (n × n) (n × n) R) (a b c d : n) :
    swap21 M (a, b) (c, d) = M (b, a) (d, c) := by rfl

/-- Partial transposition `M^{t₁}` in the first tensor factor. -/
def partialTranspose1 {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    Matrix (m × n) (m × n) R :=
  Matrix.of fun p q ↦ M (q.1, p.2) (p.1, q.2)

/-- Partial transposition `M^{t₂}` in the second tensor factor. -/
def partialTranspose2 {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    Matrix (m × n) (m × n) R :=
  Matrix.of fun p q ↦ M (p.1, q.2) (q.1, p.2)

theorem partialTranspose1_def {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    partialTranspose1 M = Matrix.of fun p q ↦ M (q.1, p.2) (p.1, q.2) := by rfl

theorem partialTranspose2_def {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    partialTranspose2 M = Matrix.of fun p q ↦ M (p.1, q.2) (q.1, p.2) := by rfl

@[simp]
theorem partialTranspose1_apply {m n R : Type*} (M : Matrix (m × n) (m × n) R)
    (a : m) (b : n) (c : m) (d : n) :
    partialTranspose1 M (a, b) (c, d) = M (c, b) (a, d) := by rfl

@[simp]
theorem partialTranspose2_apply {m n R : Type*} (M : Matrix (m × n) (m × n) R)
    (a : m) (b : n) (c : m) (d : n) :
    partialTranspose2 M (a, b) (c, d) = M (a, d) (c, b) := by rfl

/-- Embedding a two-site matrix into sites `(1, 2)` of a three-site space `n × n × n`. -/
def op12 {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R) :
    Matrix (n × n × n) (n × n × n) R :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embedding a two-site matrix into sites `(1, 3)` of a three-site space `n × n × n`. -/
def op13 {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R) :
    Matrix (n × n × n) (n × n × n) R :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0

/-- Embedding a two-site matrix into sites `(2, 3)` of a three-site space `n × n × n`. -/
def op23 {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R) :
    Matrix (n × n × n) (n × n × n) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

theorem op12_def {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R) :
    op12 M =
      Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := by rfl

theorem op13_def {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R) :
    op13 M =
      Matrix.of fun p q ↦ if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0 := by rfl

theorem op23_def {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R) :
    op23 M =
      Matrix.of fun p q ↦ if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := by rfl

@[simp]
theorem op12_apply {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R)
    (a b c d e f : n) :
    op12 M (a, b, c) (d, e, f) = if c = f then M (a, b) (d, e) else 0 := by rfl

@[simp]
theorem op13_apply {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R)
    (a b c d e f : n) :
    op13 M (a, b, c) (d, e, f) = if b = e then M (a, c) (d, f) else 0 := by rfl

@[simp]
theorem op23_apply {n R : Type*} [Zero R] [DecidableEq n] (M : Matrix (n × n) (n × n) R)
    (a b c d e f : n) :
    op23 M (a, b, c) (d, e, f) = if a = d then M (b, c) (e, f) else 0 := by rfl

/-- Scalar unitarity function `ξ(u) = 4 sinh(u + 2iγ) sinh(u + 4iγ)`. -/
noncomputable def xi (γ u : ℂ) : ℂ :=
  4 * Complex.sinh (u + 2 * Complex.I * γ) * Complex.sinh (u + 4 * Complex.I * γ)

theorem xi_def (γ u : ℂ) :
    xi γ u = 4 * Complex.sinh (u + 2 * Complex.I * γ) * Complex.sinh (u + 4 * Complex.I * γ) := by
  rfl

/-- Polynomial entry `R_J(q, x)_{a,b}^{c,d}` of Jimbo's $D^{(2)}_3$ R-matrix, where `q = e^{iγ}`
and `x = e^u` (so `k = q²` and `ξ_J = q⁸`). -/
noncomputable def rEntryJ (q x : ℂ) (a b c d : Fin 6) : ℂ :=
  let q2 := q ^ 2
  let q4 := q ^ 4
  let q8 := q ^ 8
  let eps := q4 - 1
  let p33 := fun y : ℂ ↦
    q2 * (y ^ 2 - 1) * (y ^ 2 - q8) - (1 / 2 : ℂ) * (q8 - 1) * y * (y + 1) * (y - q4)
  let p3344 := fun y : ℂ ↦ -(1 / 2 : ℂ) * eps ^ 2 * y * (y - 1) * (y - q4)
  let om := fun aa cc dd : Fin 6 ↦
    let f := (1 / 2 : ℂ) * eps * (x ^ 2 - 1) * (if cc = dd then x - q4 else x + q4)
    if aa = 0 then (if cc = dd then -q else q) * f
    else if aa = 5 then q ^ 3 * x * f
    else if aa = 1 then (if cc = dd then -(q ^ 3) else q ^ 3) * f
    else if aa = 4 then q * x * f
    else 0
  if a = c ∧ b = d then
    if a = b ∧ !isMidSpin a then (x ^ 2 - q4) * (x ^ 2 - q8)
    else if a ≠ b ∧ b ≠ barSpin a then q2 * (x ^ 2 - 1) * (x ^ 2 - q8)
    else if isMidSpin a && isMidSpin b then
      if a = b then p33 x else p33 (-x)
    else q4 * (x ^ 2 - q4) * (x ^ 2 - 1)
  else if !isMidSpin a && !isMidSpin b && decide (b ≠ barSpin a) then
    if c = b ∧ d = a then
      -eps * (if a < b then (1 : ℂ) else x ^ 2) * (x ^ 2 - q8)
    else 0
  else if !isMidSpin a && isMidSpin b then
    let xp : ℂ := if a < b then 1 else x ^ 2
    let cp := -eps * xp * (x ^ 2 - q8)
    let cm := -eps * x * (x ^ 2 - q8)
    if c = b ∧ d = a then (1 / 2 : ℂ) * (cp + cm)
    else if c = barSpin b ∧ d = a then (1 / 2 : ℂ) * (cp - cm)
    else 0
  else if isMidSpin a && !isMidSpin b then
    let xp : ℂ := if a < b then 1 else x ^ 2
    let cp := -eps * xp * (x ^ 2 - q8)
    let cm := -eps * x * (x ^ 2 - q8)
    if c = b ∧ d = a then (1 / 2 : ℂ) * (cp + cm)
    else if c = b ∧ d = barSpin a then (1 / 2 : ℂ) * (cp - cm)
    else 0
  else if isMidSpin a && isMidSpin b then
    if isMidSpin c && isMidSpin d then
      if c = barSpin a ∧ d = barSpin b then
        if a = b then p3344 x else p3344 (-x)
      else 0
    else if d = barSpin c && !isMidSpin c then om (barSpin c) b a
    else 0
  else if isMidSpin c && isMidSpin d then
    om a c d
  else if d = barSpin c && !isMidSpin c then
    if (a = 0 ∧ c = 5) ∨ (a = 4 ∧ c = 1) then
      (q2 - 1) * eps * (q ^ 6 + q4 + q2 + x ^ 2) * (if a = 0 then (1 : ℂ) else x ^ 2)
    else if (a = 5 ∧ c = 0) ∨ (a = 1 ∧ c = 4) then
      (q2 - 1) * eps * (q ^ 6 + (q4 + q2 + 1) * x ^ 2) * (if a = 5 then x ^ 2 else (1 : ℂ))
    else if (a = 0 ∧ c = 1) ∨ (a = 4 ∧ c = 5) then q ^ 6 * eps * (x ^ 2 - 1)
    else if (a = 0 ∧ c = 4) ∨ (a = 1 ∧ c = 5) then q4 * eps * (x ^ 2 - 1)
    else if (a = 5 ∧ c = 1) ∨ (a = 4 ∧ c = 0) then q4 * x ^ 2 * eps * (x ^ 2 - 1)
    else if (a = 5 ∧ c = 4) ∨ (a = 1 ∧ c = 0) then q2 * x ^ 2 * eps * (x ^ 2 - 1)
    else 0
  else 0

theorem rEntryJ_def (q x : ℂ) (a b c d : Fin 6) :
    rEntryJ q x a b c d =
      let q2 := q ^ 2
      let q4 := q ^ 4
      let q8 := q ^ 8
      let eps := q4 - 1
      let p33 := fun y : ℂ ↦
        q2 * (y ^ 2 - 1) * (y ^ 2 - q8) - (1 / 2 : ℂ) * (q8 - 1) * y * (y + 1) * (y - q4)
      let p3344 := fun y : ℂ ↦ -(1 / 2 : ℂ) * eps ^ 2 * y * (y - 1) * (y - q4)
      let om := fun aa cc dd : Fin 6 ↦
        let f := (1 / 2 : ℂ) * eps * (x ^ 2 - 1) * (if cc = dd then x - q4 else x + q4)
        if aa = 0 then (if cc = dd then -q else q) * f
        else if aa = 5 then q ^ 3 * x * f
        else if aa = 1 then (if cc = dd then -(q ^ 3) else q ^ 3) * f
        else if aa = 4 then q * x * f
        else 0
      if a = c ∧ b = d then
        if a = b ∧ !isMidSpin a then (x ^ 2 - q4) * (x ^ 2 - q8)
        else if a ≠ b ∧ b ≠ barSpin a then q2 * (x ^ 2 - 1) * (x ^ 2 - q8)
        else if isMidSpin a && isMidSpin b then
          if a = b then p33 x else p33 (-x)
        else q4 * (x ^ 2 - q4) * (x ^ 2 - 1)
      else if !isMidSpin a && !isMidSpin b && decide (b ≠ barSpin a) then
        if c = b ∧ d = a then
          -eps * (if a < b then (1 : ℂ) else x ^ 2) * (x ^ 2 - q8)
        else 0
      else if !isMidSpin a && isMidSpin b then
        let xp : ℂ := if a < b then 1 else x ^ 2
        let cp := -eps * xp * (x ^ 2 - q8)
        let cm := -eps * x * (x ^ 2 - q8)
        if c = b ∧ d = a then (1 / 2 : ℂ) * (cp + cm)
        else if c = barSpin b ∧ d = a then (1 / 2 : ℂ) * (cp - cm)
        else 0
      else if isMidSpin a && !isMidSpin b then
        let xp : ℂ := if a < b then 1 else x ^ 2
        let cp := -eps * xp * (x ^ 2 - q8)
        let cm := -eps * x * (x ^ 2 - q8)
        if c = b ∧ d = a then (1 / 2 : ℂ) * (cp + cm)
        else if c = b ∧ d = barSpin a then (1 / 2 : ℂ) * (cp - cm)
        else 0
      else if isMidSpin a && isMidSpin b then
        if isMidSpin c && isMidSpin d then
          if c = barSpin a ∧ d = barSpin b then
            if a = b then p3344 x else p3344 (-x)
          else 0
        else if d = barSpin c && !isMidSpin c then om (barSpin c) b a
        else 0
      else if isMidSpin c && isMidSpin d then
        om a c d
      else if d = barSpin c && !isMidSpin c then
        if (a = 0 ∧ c = 5) ∨ (a = 4 ∧ c = 1) then
          (q2 - 1) * eps * (q ^ 6 + q4 + q2 + x ^ 2) * (if a = 0 then (1 : ℂ) else x ^ 2)
        else if (a = 5 ∧ c = 0) ∨ (a = 1 ∧ c = 4) then
          (q2 - 1) * eps * (q ^ 6 + (q4 + q2 + 1) * x ^ 2) * (if a = 5 then x ^ 2 else (1 : ℂ))
        else if (a = 0 ∧ c = 1) ∨ (a = 4 ∧ c = 5) then q ^ 6 * eps * (x ^ 2 - 1)
        else if (a = 0 ∧ c = 4) ∨ (a = 1 ∧ c = 5) then q4 * eps * (x ^ 2 - 1)
        else if (a = 5 ∧ c = 1) ∨ (a = 4 ∧ c = 0) then q4 * x ^ 2 * eps * (x ^ 2 - 1)
        else if (a = 5 ∧ c = 4) ∨ (a = 1 ∧ c = 0) then q2 * x ^ 2 * eps * (x ^ 2 - 1)
        else 0
      else 0 := by rfl

/-- Polynomial core `R_J(q, x)` as a $36 \times 36$ matrix on `Fin 6 × Fin 6`. -/
noncomputable def rMatJ (q x : ℂ) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ :=
  Matrix.of fun p r ↦ rEntryJ q x p.1 p.2 r.1 r.2

theorem rMatJ_def (q x : ℂ) :
    rMatJ q x = Matrix.of fun p r ↦ rEntryJ q x p.1 p.2 r.1 r.2 := by rfl

@[simp]
theorem rMatJ_apply (q x : ℂ) (a b c d : Fin 6) :
    rMatJ q x (a, b) (c, d) = rEntryJ q x a b c d := by rfl

/-- Normalized $D^{(2)}_3$ trigonometric R-matrix `R(u) = e^{-2u - 6iγ} R_J(e^{iγ}, e^u)`. -/
noncomputable def rMat (γ u : ℂ) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ :=
  Complex.exp (-2 * u - 6 * Complex.I * γ) •
    rMatJ (Complex.exp (Complex.I * γ)) (Complex.exp u)

theorem rMat_def (γ u : ℂ) :
    rMat γ u = Complex.exp (-2 * u - 6 * Complex.I * γ) •
      rMatJ (Complex.exp (Complex.I * γ)) (Complex.exp u) := by rfl

@[simp]
theorem rMat_apply (γ u : ℂ) (a b c d : Fin 6) :
    rMat γ u (a, b) (c, d) =
      Complex.exp (-2 * u - 6 * Complex.I * γ) *
        rEntryJ (Complex.exp (Complex.I * γ)) (Complex.exp u) a b c d := by
  simp [rMat]

end Papers.arxiv_2307_11511
