module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pauline Kergus, Ion Victor Gosea, Mihaly
   Petreczky, "Loewner functions for bilinear systems", arXiv:2311.06125v2,
   https://arxiv.org/abs/2311.06125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06125.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preliminaries: The Bilinear Loewner Framework

This file formalizes Section 2.2 of Kergus, Gosea, and Petreczky,
*Loewner functions for bilinear systems* (`arXiv:2311.06125v2`).

## Main declarations

- `Papers.arxiv_2311_06125.BilinearSystem`: single-input single-output bilinear system in
  descriptor form $E\dot{x} = Ax + Nxu + Bu$, $y = Cx$.
- `Papers.arxiv_2311_06125.BilinearSystem.resolvent`,
  `Papers.arxiv_2311_06125.BilinearSystem.generalizedTransferFun`: resolvent
  $\Phi(s) = (sE - A)^{-1}$ and generalized transfer functions
  $H_l(s_1, \dots, s_l)$.
- `Papers.arxiv_2311_06125.BilinearSystem.reachabilityVec`,
  `Papers.arxiv_2311_06125.BilinearSystem.observabilityVec`,
  `Papers.arxiv_2311_06125.BilinearSystem.reachabilityMatrix`,
  `Papers.arxiv_2311_06125.BilinearSystem.observabilityMatrix`: generalized reachability and
  observability vectors and matrices (`\label{eq:reach_quad}`–`\label{eq:obs_Oj}`).
- `Papers.arxiv_2311_06125.BilinearSystem.loewnerMatrix`,
  `Papers.arxiv_2311_06125.BilinearSystem.shiftedLoewnerMatrix`,
  `Papers.arxiv_2311_06125.BilinearSystem.blfV`,
  `Papers.arxiv_2311_06125.BilinearSystem.blfW`,
  `Papers.arxiv_2311_06125.BilinearSystem.blfT`,
  `Papers.arxiv_2311_06125.BilinearSystem.blfReducedSystem`: Loewner matrices and reduced
  bilinear realization (`\label{eq:loewner_mat_quad}`–`\label{eq:model_BLF0}`).
- `Papers.arxiv_2311_06125.BilinearSystem.blfReducedSystem_interpolates_gtf`: interpolation of
  generalized transfer functions by the bilinear Loewner realization.

## Source correspondence

- `main.tex`, lines 157–280 (`arXiv:2311.06125v2`).
- Equations (12)–(22) (`\label{eq:bilinear_system}`–`\label{eq:model_BLF0}`), Lemma 1.

## Formalization notes

Equation (19) writes $C^T \Phi(\mu_1^{(j)}) \cdots$ where equation (12) defines $C$ as a row
operator ($y = Cx$ with $C^T \in \mathbb{R}^n$); the row vector in the observability matrix is
$C \Phi(\mu_1^{(j)}) \cdots$, matching lines 500 and 522–524.
-/

public section

namespace Papers.arxiv_2311_06125

open Matrix
open scoped Matrix

/-! ### Section 2.2: The bilinear Loewner framework -/

section BilinearLoewnerFramework

variable {R : Type*} [CommRing R]
variable {n : Type*}

/-- A single-input single-output (SISO) bilinear dynamical system in descriptor form
$E \dot{x} = A x + N x u + B u$, $y = C x$, corresponding to `\label{eq:bilinear_system}`.
Here $B \in R^n$ is a column vector and $C \in R^n$ represents the row vector mapping
$x \mapsto C \cdot x = \sum_i C_i x_i$. -/
@[ext]
structure BilinearSystem (R n : Type*) where
  /-- The descriptor matrix $E \in R^{n \times n}$. -/
  E : Matrix n n R
  /-- The linear state matrix $A \in R^{n \times n}$. -/
  A : Matrix n n R
  /-- The bilinear state-input matrix $N \in R^{n \times n}$. -/
  N : Matrix n n R
  /-- The input vector $B \in R^n$. -/
  B : n → R
  /-- The output row vector $C \in R^n$ (acting via dot product $y = C \cdot x$). -/
  C : n → R

/-- Viewing a bilinear system with $E = I$ as a SISO nonlinear input-affine system
$\dot{x} = Ax + (Nx + B)u$, $y = Cx$. -/
def BilinearSystem.toInputAffineSystem [Fintype n] (bil : BilinearSystem R n) :
    InputAffineSystem R n (Fin 1) (Fin 1) where
  f x := bil.A *ᵥ x
  g x := Matrix.of fun i _ ↦ (bil.N *ᵥ x + bil.B) i
  h x := fun _ ↦ bil.C ⬝ᵥ x

lemma BilinearSystem.toInputAffineSystem_f_def [Fintype n] (bil : BilinearSystem R n)
    (x : n → R) :
    bil.toInputAffineSystem.f x = bil.A *ᵥ x := by
  rfl

@[simp]
lemma BilinearSystem.toInputAffineSystem_f [Fintype n] (bil : BilinearSystem R n) (x : n → R) :
    bil.toInputAffineSystem.f x = bil.A *ᵥ x := by
  rw [BilinearSystem.toInputAffineSystem_f_def]

@[simp]
lemma BilinearSystem.toInputAffineSystem_g_mulVec [Fintype n] (bil : BilinearSystem R n)
    (x : n → R) (u : Fin 1 → R) :
    bil.toInputAffineSystem.g x *ᵥ u = u 0 • (bil.N *ᵥ x + bil.B) := by
  ext i
  simp [BilinearSystem.toInputAffineSystem, Matrix.mulVec, dotProduct, mul_comm]

lemma BilinearSystem.toInputAffineSystem_h_def [Fintype n] (bil : BilinearSystem R n)
    (x : n → R) :
    bil.toInputAffineSystem.h x = fun _ ↦ bil.C ⬝ᵥ x := by
  rfl

@[simp]
lemma BilinearSystem.toInputAffineSystem_h [Fintype n] (bil : BilinearSystem R n) (x : n → R) :
    bil.toInputAffineSystem.h x = fun _ ↦ bil.C ⬝ᵥ x := by
  rw [BilinearSystem.toInputAffineSystem_h_def]

/-- The resolvent $\Phi(s) = (sE - A)^{-1}$ of the matrix pencil $(A, E)$, corresponding to
`\label{eq:resolvent}`. -/
noncomputable def BilinearSystem.resolvent [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) : Matrix n n R :=
  (s • bil.E - bil.A)⁻¹

lemma BilinearSystem.resolvent_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) :
    bil.resolvent s = (s • bil.E - bil.A)⁻¹ := by
  rfl

/-- The iterated reachability chain vector
$\Phi(s_1) N \Phi(s_2) N \cdots N \Phi(s_l) B \in R^n$ for a nonempty list of frequencies
$[s_1, s_2, \dots, s_l]$, corresponding to the columns of `\label{eq:reach_Ri}`
(where the column for tuple $\{\lambda_m, \dots, \lambda_1\}$ is
`reachabilityVec [λ_m, ..., λ_1]`). For an empty list, returns $0$. -/
noncomputable def BilinearSystem.reachabilityVec [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (l : List R) : n → R :=
  l.rec (motive := fun _ ↦ n → R) 0 fun s rest ih ↦
    if rest.isEmpty then bil.resolvent s *ᵥ bil.B
    else bil.resolvent s *ᵥ (bil.N *ᵥ ih)

lemma BilinearSystem.reachabilityVec_nil_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) :
    bil.reachabilityVec [] = 0 := by
  rfl

@[simp]
lemma BilinearSystem.reachabilityVec_nil [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) :
    bil.reachabilityVec [] = 0 := by
  rw [BilinearSystem.reachabilityVec_nil_def]

lemma BilinearSystem.reachabilityVec_singleton_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) :
    bil.reachabilityVec [s] = bil.resolvent s *ᵥ bil.B := by
  rfl

@[simp]
lemma BilinearSystem.reachabilityVec_singleton [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) :
    bil.reachabilityVec [s] = bil.resolvent s *ᵥ bil.B := by
  rw [BilinearSystem.reachabilityVec_singleton_def]

lemma BilinearSystem.reachabilityVec_cons_cons_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s s' : R) (rest : List R) :
    bil.reachabilityVec (s :: s' :: rest) =
      bil.resolvent s *ᵥ (bil.N *ᵥ bil.reachabilityVec (s' :: rest)) := by
  rfl

@[simp]
lemma BilinearSystem.reachabilityVec_cons_cons [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s s' : R) (rest : List R) :
    bil.reachabilityVec (s :: s' :: rest) =
      bil.resolvent s *ᵥ (bil.N *ᵥ bil.reachabilityVec (s' :: rest)) := by
  rw [BilinearSystem.reachabilityVec_cons_cons_def]

/-- Auxiliary accumulator $v^T \Phi(s_1) N \cdots N \Phi(s_p)$ for defining the observability row
vector from left to right. -/
noncomputable def BilinearSystem.observabilityVecAux [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (l : List R) : n → R :=
  l.rec (motive := fun _ ↦ (n → R) → (n → R)) (fun w ↦ w)
    (fun s rest ih w ↦
      if rest.isEmpty then w ᵥ* bil.resolvent s
      else ih ((w ᵥ* bil.resolvent s) ᵥ* bil.N)) v

lemma BilinearSystem.observabilityVecAux_nil_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) :
    bil.observabilityVecAux v [] = v := by
  rfl

@[simp]
lemma BilinearSystem.observabilityVecAux_nil [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) :
    bil.observabilityVecAux v [] = v := by
  rw [BilinearSystem.observabilityVecAux_nil_def]

lemma BilinearSystem.observabilityVecAux_singleton_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (s : R) :
    bil.observabilityVecAux v [s] = v ᵥ* bil.resolvent s := by
  rfl

@[simp]
lemma BilinearSystem.observabilityVecAux_singleton [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (s : R) :
    bil.observabilityVecAux v [s] = v ᵥ* bil.resolvent s := by
  rw [BilinearSystem.observabilityVecAux_singleton_def]

lemma BilinearSystem.observabilityVecAux_cons_cons_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (s s' : R) (rest : List R) :
    bil.observabilityVecAux v (s :: s' :: rest) =
      bil.observabilityVecAux ((v ᵥ* bil.resolvent s) ᵥ* bil.N) (s' :: rest) := by
  rfl

@[simp]
lemma BilinearSystem.observabilityVecAux_cons_cons [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (s s' : R) (rest : List R) :
    bil.observabilityVecAux v (s :: s' :: rest) =
      bil.observabilityVecAux ((v ᵥ* bil.resolvent s) ᵥ* bil.N) (s' :: rest) := by
  rw [BilinearSystem.observabilityVecAux_cons_cons_def]

/-- Right-appending a frequency to `observabilityVecAux` multiplies on the right by
$N \Phi(s_{\mathrm{last}})$. -/
lemma BilinearSystem.observabilityVecAux_append_singleton [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (L : List R) (hL : L ≠ []) (s_last : R) :
    bil.observabilityVecAux v (L ++ [s_last]) =
      ((bil.observabilityVecAux v L) ᵥ* bil.N) ᵥ* bil.resolvent s_last := by
  induction L generalizing v with
  | nil => exact (hL rfl).elim
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      rw [BilinearSystem.observabilityVecAux_cons_cons,
        BilinearSystem.observabilityVecAux_singleton,
        BilinearSystem.observabilityVecAux_singleton]
    | cons s' rest' =>
      have h_ih := ih ((v ᵥ* bil.resolvent s) ᵥ* bil.N) (List.cons_ne_nil _ _)
      simp only [List.cons_append] at h_ih ⊢
      rw [BilinearSystem.observabilityVecAux_cons_cons,
        BilinearSystem.observabilityVecAux_cons_cons, h_ih]

/-- Linking identity between `observabilityVecAux` and `reachabilityVec` across a split frequency
list $L_1 \mathbin{+\!+} L_2$. -/
lemma BilinearSystem.observabilityVecAux_dotProduct_reachabilityVec [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (L₁ : List R) (h₁ : L₁ ≠ [])
    (L₂ : List R) (h₂ : L₂ ≠ []) :
    bil.observabilityVecAux v L₁ ⬝ᵥ (bil.N *ᵥ bil.reachabilityVec L₂) =
      v ⬝ᵥ bil.reachabilityVec (L₁ ++ L₂) := by
  induction L₁ generalizing v with
  | nil => exact (h₁ rfl).elim
  | cons s rest₁ ih =>
    cases rest₁ with
    | nil =>
      cases L₂ with
      | nil => exact (h₂ rfl).elim
      | cons s₂ rest₂ =>
        simp only [List.cons_append, List.nil_append]
        rw [BilinearSystem.observabilityVecAux_singleton,
          BilinearSystem.reachabilityVec_cons_cons, ← Matrix.dotProduct_mulVec]
    | cons s' rest' =>
      have h_ih := ih ((v ᵥ* bil.resolvent s) ᵥ* bil.N) (List.cons_ne_nil _ _)
      simp only [List.cons_append] at h_ih ⊢
      rw [BilinearSystem.observabilityVecAux_cons_cons, h_ih,
        BilinearSystem.reachabilityVec_cons_cons, ← Matrix.dotProduct_mulVec,
        ← Matrix.dotProduct_mulVec]

/-- Duality between `observabilityVecAux` applied to $B$ and `reachabilityVec`. -/
lemma BilinearSystem.observabilityVecAux_dotProduct_B [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (v : n → R) (L : List R) (hL : L ≠ []) :
    bil.observabilityVecAux v L ⬝ᵥ bil.B = v ⬝ᵥ bil.reachabilityVec L := by
  induction L generalizing v with
  | nil => exact (hL rfl).elim
  | cons s rest ih =>
    cases rest with
    | nil =>
      rw [BilinearSystem.observabilityVecAux_singleton,
        BilinearSystem.reachabilityVec_singleton, ← Matrix.dotProduct_mulVec]
    | cons s' rest' =>
      rw [BilinearSystem.observabilityVecAux_cons_cons,
        ih ((v ᵥ* bil.resolvent s) ᵥ* bil.N) (List.cons_ne_nil _ _),
        BilinearSystem.reachabilityVec_cons_cons, ← Matrix.dotProduct_mulVec,
        ← Matrix.dotProduct_mulVec]

/-- The iterated observability chain row vector
$C \Phi(\mu_1) N \Phi(\mu_2) N \cdots N \Phi(\mu_p) \in R^n$ for a nonempty list of frequencies
$[\mu_1, \mu_2, \dots, \mu_p]$, corresponding to the rows of `\label{eq:obs_Oj}`.
For an empty list, returns $0$. -/
noncomputable def BilinearSystem.observabilityVec [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (l : List R) : n → R :=
  l.rec (motive := fun _ ↦ n → R) 0 fun s rest _ ↦
    bil.observabilityVecAux bil.C (s :: rest)

lemma BilinearSystem.observabilityVec_nil_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) :
    bil.observabilityVec [] = 0 := by
  rfl

@[simp]
lemma BilinearSystem.observabilityVec_nil [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) :
    bil.observabilityVec [] = 0 := by
  rw [BilinearSystem.observabilityVec_nil_def]

lemma BilinearSystem.observabilityVec_singleton_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) :
    bil.observabilityVec [s] = bil.C ᵥ* bil.resolvent s := by
  rfl

@[simp]
lemma BilinearSystem.observabilityVec_singleton [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) :
    bil.observabilityVec [s] = bil.C ᵥ* bil.resolvent s := by
  rw [BilinearSystem.observabilityVec_singleton_def]

lemma BilinearSystem.observabilityVec_cons_cons [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s s' : R) (rest : List R) :
    bil.observabilityVec (s :: s' :: rest) =
      bil.observabilityVecAux ((bil.C ᵥ* bil.resolvent s) ᵥ* bil.N) (s' :: rest) := by
  rfl

lemma BilinearSystem.observabilityVec_append_singleton [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {L : List R} (hL : L ≠ []) (s_last : R) :
    bil.observabilityVec (L ++ [s_last]) =
      ((bil.observabilityVec L) ᵥ* bil.N) ᵥ* bil.resolvent s_last := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons s rest =>
    exact bil.observabilityVecAux_append_singleton bil.C (s :: rest) (List.cons_ne_nil _ _)
      s_last

/-- The $l$-th order generalized transfer function
$H_l(s_1, s_2, \dots, s_l) = C \Phi(s_1) N \Phi(s_2) N \cdots N \Phi(s_l) B$, taking a list
$[s_1, s_2, \dots, s_l]$ of frequencies (and returning $0$ on the empty list). -/
noncomputable def BilinearSystem.generalizedTransferFun [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : List R) : R :=
  bil.C ⬝ᵥ bil.reachabilityVec s

lemma BilinearSystem.generalizedTransferFun_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : List R) :
    bil.generalizedTransferFun s = bil.C ⬝ᵥ bil.reachabilityVec s := by
  rfl

lemma BilinearSystem.generalizedTransferFun_singleton_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) :
    bil.generalizedTransferFun [s] = bil.C ⬝ᵥ (bil.resolvent s *ᵥ bil.B) := by
  rfl

@[simp]
lemma BilinearSystem.generalizedTransferFun_singleton [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (s : R) :
    bil.generalizedTransferFun [s] = bil.C ⬝ᵥ (bil.resolvent s *ᵥ bil.B) := by
  rw [BilinearSystem.generalizedTransferFun_singleton_def]

/-- Duality between `observabilityVec` and `reachabilityVec`: for any nonempty frequency list $s$,
$H_l(s) = \mathcal{O}(s) B = C \mathcal{R}(s)$. -/
lemma BilinearSystem.observabilityVec_dotProduct_B [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {s : List R} (hs : s ≠ []) :
    bil.observabilityVec s ⬝ᵥ bil.B = bil.generalizedTransferFun s := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons s₁ rest =>
    exact bil.observabilityVecAux_dotProduct_B bil.C (s₁ :: rest) (List.cons_ne_nil _ _)

/-- Factoring $H_{p+m}(L_1 \mathbin{+\!+} L_2) = \mathcal{O}(L_1) N \mathcal{R}(L_2)$ across any
split into nonempty left and right frequency tuples $L_1, L_2$. -/
lemma BilinearSystem.observabilityVec_dotProduct_N_reachabilityVec [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {L₁ L₂ : List R} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    bil.observabilityVec L₁ ⬝ᵥ (bil.N *ᵥ bil.reachabilityVec L₂) =
      bil.generalizedTransferFun (L₁ ++ L₂) := by
  cases L₁ with
  | nil => exact (h₁ rfl).elim
  | cons s₁ rest₁ =>
    exact bil.observabilityVecAux_dotProduct_reachabilityVec bil.C (s₁ :: rest₁)
      (List.cons_ne_nil _ _) L₂ h₂

/-- The generalized reachability matrix $\mathcal{R} \in R^{n \times k}$ whose $j$-th column is
the reachability chain
vector for the $j$-th right tuple `rightTuples j`. -/
noncomputable def BilinearSystem.reachabilityMatrix [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (rightTuples : k → List R) : Matrix n k R :=
  Matrix.of fun x j ↦ bil.reachabilityVec (rightTuples j) x

lemma BilinearSystem.reachabilityMatrix_apply_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (rightTuples : k → List R) (x : n) (j : k) :
    bil.reachabilityMatrix rightTuples x j = bil.reachabilityVec (rightTuples j) x := by
  rfl

@[simp]
lemma BilinearSystem.reachabilityMatrix_apply [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (rightTuples : k → List R) (x : n) (j : k) :
    bil.reachabilityMatrix rightTuples x j = bil.reachabilityVec (rightTuples j) x := by
  rw [BilinearSystem.reachabilityMatrix_apply_def]

lemma BilinearSystem.reachabilityMatrix_mulVec_single [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (rightTuples : k → List R) (j : k) :
    bil.reachabilityMatrix rightTuples *ᵥ Pi.single j 1 =
      bil.reachabilityVec (rightTuples j) := by
  ext x
  simp [Matrix.mulVec_single]

/-- The generalized observability matrix $\mathcal{O} \in R^{q \times n}$ whose $i$-th row is
the observability chain row vector
for the $i$-th left tuple `leftTuples i`. -/
noncomputable def BilinearSystem.observabilityMatrix [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} (leftTuples : q → List R) : Matrix q n R :=
  Matrix.of fun i x ↦ bil.observabilityVec (leftTuples i) x

lemma BilinearSystem.observabilityMatrix_apply_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} (leftTuples : q → List R) (i : q) (x : n) :
    bil.observabilityMatrix leftTuples i x = bil.observabilityVec (leftTuples i) x := by
  rfl

@[simp]
lemma BilinearSystem.observabilityMatrix_apply [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} (leftTuples : q → List R) (i : q) (x : n) :
    bil.observabilityMatrix leftTuples i x = bil.observabilityVec (leftTuples i) x := by
  rw [BilinearSystem.observabilityMatrix_apply_def]

lemma BilinearSystem.single_vecMul_observabilityMatrix [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} [Fintype q] [DecidableEq q]
    (leftTuples : q → List R) (i : q) :
    Pi.single i (1 : R) ᵥ* bil.observabilityMatrix leftTuples =
      bil.observabilityVec (leftTuples i) := by
  ext x
  simp [Matrix.single_vecMul]

/-- The bilinear Loewner matrix $\mathbb{L} = -\mathcal{O} E \mathcal{R} \in R^{q \times k}$. -/
noncomputable def BilinearSystem.loewnerMatrix [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q k : Type*}
    (leftTuples : q → List R) (rightTuples : k → List R) : Matrix q k R :=
  -(bil.observabilityMatrix leftTuples * bil.E * bil.reachabilityMatrix rightTuples)

lemma BilinearSystem.loewnerMatrix_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q k : Type*}
    (leftTuples : q → List R) (rightTuples : k → List R) :
    bil.loewnerMatrix leftTuples rightTuples =
      -(bil.observabilityMatrix leftTuples * bil.E * bil.reachabilityMatrix rightTuples) := by
  rfl

/-- The shifted bilinear Loewner matrix
$\mathbb{L}_s = -\mathcal{O} A \mathcal{R} \in R^{q \times k}$. -/
noncomputable def BilinearSystem.shiftedLoewnerMatrix [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q k : Type*}
    (leftTuples : q → List R) (rightTuples : k → List R) : Matrix q k R :=
  -(bil.observabilityMatrix leftTuples * bil.A * bil.reachabilityMatrix rightTuples)

lemma BilinearSystem.shiftedLoewnerMatrix_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q k : Type*}
    (leftTuples : q → List R) (rightTuples : k → List R) :
    bil.shiftedLoewnerMatrix leftTuples rightTuples =
      -(bil.observabilityMatrix leftTuples * bil.A * bil.reachabilityMatrix rightTuples) := by
  rfl

/-- The BLF input vector $\mathbf{V} = \mathcal{O} B \in R^q$ (equation (21)). -/
noncomputable def BilinearSystem.blfV [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} (leftTuples : q → List R) : q → R :=
  bil.observabilityMatrix leftTuples *ᵥ bil.B

lemma BilinearSystem.blfV_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} (leftTuples : q → List R) :
    bil.blfV leftTuples = bil.observabilityMatrix leftTuples *ᵥ bil.B := by
  rfl

lemma BilinearSystem.blfV_apply_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} (leftTuples : q → List R) (i : q) :
    bil.blfV leftTuples i = bil.observabilityVec (leftTuples i) ⬝ᵥ bil.B := by
  rfl

@[simp]
lemma BilinearSystem.blfV_apply [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q : Type*} (leftTuples : q → List R) (i : q) :
    bil.blfV leftTuples i = bil.observabilityVec (leftTuples i) ⬝ᵥ bil.B := by
  rw [BilinearSystem.blfV_apply_def]

/-- The BLF output row vector $\mathbf{W} = C \mathcal{R} \in R^k$ (equation (21)). -/
noncomputable def BilinearSystem.blfW [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (rightTuples : k → List R) : k → R :=
  bil.C ᵥ* bil.reachabilityMatrix rightTuples

lemma BilinearSystem.blfW_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (rightTuples : k → List R) :
    bil.blfW rightTuples = bil.C ᵥ* bil.reachabilityMatrix rightTuples := by
  rfl

lemma BilinearSystem.blfW_apply_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (rightTuples : k → List R) (j : k) :
    bil.blfW rightTuples j = bil.generalizedTransferFun (rightTuples j) := by
  rfl

@[simp]
lemma BilinearSystem.blfW_apply [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (rightTuples : k → List R) (j : k) :
    bil.blfW rightTuples j = bil.generalizedTransferFun (rightTuples j) := by
  rw [BilinearSystem.blfW_apply_def]

/-- The BLF bilinear coupling matrix $\mathbf{T} = \mathcal{O} N \mathcal{R} \in R^{q \times k}$
(equation (21)). -/
noncomputable def BilinearSystem.blfT [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q k : Type*}
    (leftTuples : q → List R) (rightTuples : k → List R) : Matrix q k R :=
  bil.observabilityMatrix leftTuples * bil.N * bil.reachabilityMatrix rightTuples

lemma BilinearSystem.blfT_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q k : Type*}
    (leftTuples : q → List R) (rightTuples : k → List R) :
    bil.blfT leftTuples rightTuples =
      bil.observabilityMatrix leftTuples * bil.N * bil.reachabilityMatrix rightTuples := by
  rfl

@[simp]
lemma BilinearSystem.blfT_apply [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {q k : Type*}
    (leftTuples : q → List R) (rightTuples : k → List R) (i : q) (j : k) :
    bil.blfT leftTuples rightTuples i j =
      bil.observabilityVec (leftTuples i) ⬝ᵥ
        (bil.N *ᵥ bil.reachabilityVec (rightTuples j)) := by
  unfold BilinearSystem.blfT
  change (bil.observabilityVec (leftTuples i) ᵥ* bil.N) ⬝ᵥ
    bil.reachabilityVec (rightTuples j) = _
  rw [← Matrix.dotProduct_mulVec]

/-- When $q = k$ (square Loewner pencil), the quintuple
$(-\mathbb{L}, -\mathbb{L}_s, \mathbf{T}, \mathbf{V}, \mathbf{W})$ defines the reduced bilinear
model
$-\mathbb{L}\dot{x}_r = -\mathbb{L}_s x_r + \mathbf{T} x_r u + \mathbf{V} u$,
$y_r = \mathbf{W} x_r$. -/
noncomputable def BilinearSystem.blfReducedSystem [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    BilinearSystem R k where
  E := -bil.loewnerMatrix leftTuples rightTuples
  A := -bil.shiftedLoewnerMatrix leftTuples rightTuples
  N := bil.blfT leftTuples rightTuples
  B := bil.blfV leftTuples
  C := bil.blfW rightTuples

@[simp]
lemma BilinearSystem.blfReducedSystem_E [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).E =
      bil.observabilityMatrix leftTuples * bil.E * bil.reachabilityMatrix rightTuples := by
  simp [BilinearSystem.blfReducedSystem, BilinearSystem.loewnerMatrix]

@[simp]
lemma BilinearSystem.blfReducedSystem_A [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).A =
      bil.observabilityMatrix leftTuples * bil.A * bil.reachabilityMatrix rightTuples := by
  simp [BilinearSystem.blfReducedSystem, BilinearSystem.shiftedLoewnerMatrix]

lemma BilinearSystem.blfReducedSystem_N_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).N =
      bil.blfT leftTuples rightTuples := by
  rfl

@[simp]
lemma BilinearSystem.blfReducedSystem_N [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).N =
      bil.blfT leftTuples rightTuples := by
  rw [BilinearSystem.blfReducedSystem_N_def]

lemma BilinearSystem.blfReducedSystem_B_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).B = bil.blfV leftTuples := by
  rfl

@[simp]
lemma BilinearSystem.blfReducedSystem_B [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).B = bil.blfV leftTuples := by
  rw [BilinearSystem.blfReducedSystem_B_def]

lemma BilinearSystem.blfReducedSystem_C_def [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).C = bil.blfW rightTuples := by
  rfl

@[simp]
lemma BilinearSystem.blfReducedSystem_C [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) :
    (bil.blfReducedSystem leftTuples rightTuples).C = bil.blfW rightTuples := by
  rw [BilinearSystem.blfReducedSystem_C_def]

/-- Pencil factorization for the reduced bilinear Loewner system:
$s (-\mathbb{L}) - (-\mathbb{L}_s) = \mathcal{O} (sE - A) \mathcal{R}$. -/
lemma BilinearSystem.blfReducedSystem_pencil [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} (leftTuples rightTuples : k → List R) (s : R) :
    s • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A =
      bil.observabilityMatrix leftTuples * (s • bil.E - bil.A) *
        bil.reachabilityMatrix rightTuples := by
  rw [BilinearSystem.blfReducedSystem_E, BilinearSystem.blfReducedSystem_A]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- In a prefix-closed right multi-tuple family, the $j$-th column of
$(s(-\mathbb{L}) - (-\mathbb{L}_s)) e_j$ at the head frequency $s$ of `rightTuples j` simplifies to
$\mathbf{V}$ when `rightTuples j = [s]`, or to $\mathbf{T} e_{j'}$ when
`rightTuples j = s :: rightTuples j'`. -/
lemma BilinearSystem.blfReducedSystem_reachability_step_base [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    {j : k} {s : R} (hj : rightTuples j = [s])
    (hs : IsUnit (s • bil.E - bil.A).det)
    (h_reg : IsUnit (s • (bil.blfReducedSystem leftTuples rightTuples).E -
      (bil.blfReducedSystem leftTuples rightTuples).A).det) :
    (bil.blfReducedSystem leftTuples rightTuples).reachabilityVec [s] = Pi.single j 1 := by
  let red := bil.blfReducedSystem leftTuples rightTuples
  have h_mul : (s • red.E - red.A) *ᵥ Pi.single j 1 = red.B := by
    rw [bil.blfReducedSystem_pencil, ← Matrix.mulVec_mulVec,
      BilinearSystem.reachabilityMatrix_mulVec_single, hj,
      BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right _ _ hs,
      BilinearSystem.blfReducedSystem_B, BilinearSystem.blfV_def]
  rw [BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def, ← h_mul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_reg, Matrix.one_mulVec]

/-- Inductive reachability step for the BLF reduced system along a right tuple prefix
`rightTuples j = s :: rightTuples j'`. -/
lemma BilinearSystem.blfReducedSystem_reachability_step_cons [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    {j j' : k} {s s' : R} {rest : List R}
    (hj' : rightTuples j' = s' :: rest)
    (hj : rightTuples j = s :: s' :: rest)
    (hs : IsUnit (s • bil.E - bil.A).det)
    (h_reg : IsUnit (s • (bil.blfReducedSystem leftTuples rightTuples).E -
      (bil.blfReducedSystem leftTuples rightTuples).A).det)
    (ih : (bil.blfReducedSystem leftTuples rightTuples).reachabilityVec (s' :: rest) =
      Pi.single j' 1) :
    (bil.blfReducedSystem leftTuples rightTuples).reachabilityVec (s :: s' :: rest) =
      Pi.single j 1 := by
  let red := bil.blfReducedSystem leftTuples rightTuples
  have h_mul : (s • red.E - red.A) *ᵥ Pi.single j 1 = red.N *ᵥ Pi.single j' 1 := by
    rw [bil.blfReducedSystem_pencil, ← Matrix.mulVec_mulVec,
      BilinearSystem.reachabilityMatrix_mulVec_single, hj,
      BilinearSystem.reachabilityVec_cons_cons, BilinearSystem.resolvent_def,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right _ _ hs,
      BilinearSystem.blfReducedSystem_N, BilinearSystem.blfT_def, ← Matrix.mulVec_mulVec,
      BilinearSystem.reachabilityMatrix_mulVec_single, hj', Matrix.mulVec_mulVec]
  rw [BilinearSystem.reachabilityVec_cons_cons, ih, BilinearSystem.resolvent_def, ← h_mul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_reg, Matrix.one_mulVec]

/-- Base observability step for the BLF reduced system at a singleton left tuple
`leftTuples i = [μ]`. -/
lemma BilinearSystem.blfReducedSystem_observability_step_base [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    {i : k} {μ : R} (hi : leftTuples i = [μ])
    (hμ : IsUnit (μ • bil.E - bil.A).det)
    (h_reg : IsUnit (μ • (bil.blfReducedSystem leftTuples rightTuples).E -
      (bil.blfReducedSystem leftTuples rightTuples).A).det) :
    (bil.blfReducedSystem leftTuples rightTuples).observabilityVec [μ] = Pi.single i 1 := by
  let red := bil.blfReducedSystem leftTuples rightTuples
  have hcancel : (bil.C ᵥ* (μ • bil.E - bil.A)⁻¹) ᵥ* (μ • bil.E - bil.A) = bil.C := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hμ, Matrix.vecMul_one]
  have h_mul : Pi.single i (1 : R) ᵥ* (μ • red.E - red.A) = red.C := by
    rw [bil.blfReducedSystem_pencil, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      BilinearSystem.single_vecMul_observabilityMatrix, hi,
      BilinearSystem.observabilityVec_singleton, BilinearSystem.resolvent_def, hcancel,
      BilinearSystem.blfReducedSystem_C, BilinearSystem.blfW_def]
  rw [BilinearSystem.observabilityVec_singleton, BilinearSystem.resolvent_def, ← h_mul,
    Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h_reg, Matrix.vecMul_one]

/-- Inductive observability step for the BLF reduced system along a left tuple extension
`leftTuples i = leftTuples i' ++ [μ]`. -/
lemma BilinearSystem.blfReducedSystem_observability_step_snoc [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    {i i' : k} {μ : R} {L : List R} (hL : L ≠ [])
    (hi' : leftTuples i' = L)
    (hi : leftTuples i = L ++ [μ])
    (hμ : IsUnit (μ • bil.E - bil.A).det)
    (h_reg : IsUnit (μ • (bil.blfReducedSystem leftTuples rightTuples).E -
      (bil.blfReducedSystem leftTuples rightTuples).A).det)
    (ih : (bil.blfReducedSystem leftTuples rightTuples).observabilityVec L =
      Pi.single i' 1) :
    (bil.blfReducedSystem leftTuples rightTuples).observabilityVec (L ++ [μ]) =
      Pi.single i 1 := by
  let red := bil.blfReducedSystem leftTuples rightTuples
  have hcancel :
      (((bil.observabilityVec L) ᵥ* bil.N) ᵥ* (μ • bil.E - bil.A)⁻¹) ᵥ*
        (μ • bil.E - bil.A) = (bil.observabilityVec L) ᵥ* bil.N := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hμ, Matrix.vecMul_one]
  have h_mul : Pi.single i (1 : R) ᵥ* (μ • red.E - red.A) =
      Pi.single i' (1 : R) ᵥ* red.N := by
    rw [bil.blfReducedSystem_pencil, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      BilinearSystem.single_vecMul_observabilityMatrix, hi,
      BilinearSystem.observabilityVec_append_singleton bil hL μ, BilinearSystem.resolvent_def,
      hcancel, BilinearSystem.blfReducedSystem_N, BilinearSystem.blfT_def,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      BilinearSystem.single_vecMul_observabilityMatrix, hi']
  rw [BilinearSystem.observabilityVec_append_singleton red hL μ, ih,
    BilinearSystem.resolvent_def, ← h_mul, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ h_reg, Matrix.vecMul_one]

omit [CommRing R] in
/-- A right multi-tuple family `tuples : k → List R` is suffix-closed if
every tuple is nonempty and every proper nonempty tail of a tuple belongs to the family. -/
def IsSuffixClosed {k : Type*} (tuples : k → List R) : Prop :=
  (∀ j : k, tuples j ≠ []) ∧
    ∀ (j : k) (s s' : R) (rest : List R),
      tuples j = s :: s' :: rest → ∃ j' : k, tuples j' = s' :: rest

omit [CommRing R] in
lemma isSuffixClosed_def {k : Type*} (tuples : k → List R) :
    IsSuffixClosed tuples =
      ((∀ j : k, tuples j ≠ []) ∧
        ∀ (j : k) (s s' : R) (rest : List R),
          tuples j = s :: s' :: rest → ∃ j' : k, tuples j' = s' :: rest) := by
  rfl

omit [CommRing R] in
/-- A left multi-tuple family `tuples : k → List R` is prefix-closed if
every tuple is nonempty and dropping the last entry of any tuple of length $\ge 2$ yields a tuple
in the family. -/
def IsPrefixClosed {k : Type*} (tuples : k → List R) : Prop :=
  (∀ i : k, tuples i ≠ []) ∧
    ∀ (i : k) (L : List R) (μ : R),
      L ≠ [] → tuples i = L ++ [μ] → ∃ i' : k, tuples i' = L

omit [CommRing R] in
lemma isPrefixClosed_def {k : Type*} (tuples : k → List R) :
    IsPrefixClosed tuples =
      ((∀ i : k, tuples i ≠ []) ∧
        ∀ (i : k) (L : List R) (μ : R),
          L ≠ [] → tuples i = L ++ [μ] → ∃ i' : k, tuples i' = L) := by
  rfl

/-- By induction on tuple length using `blfReducedSystem_reachability_step_base` and
`blfReducedSystem_reachability_step_cons`, every suffix-closed right multi-tuple family under
pencil regularity satisfies `red.reachabilityVec (rightTuples j) = Pi.single j 1`. -/
theorem BilinearSystem.blfReducedSystem_reachabilityVec_eq_single [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    (hRight : IsSuffixClosed rightTuples)
    (h_bil_reg : ∀ j : k, ∀ s ∈ rightTuples j, IsUnit (s • bil.E - bil.A).det)
    (h_red_reg : ∀ j : k, ∀ s ∈ rightTuples j,
      IsUnit (s • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A).det) :
    ∀ j : k, (bil.blfReducedSystem leftTuples rightTuples).reachabilityVec (rightTuples j) =
      Pi.single j 1 := by
  have h_len : ∀ m : ℕ, ∀ j : k, (rightTuples j).length = m →
      (bil.blfReducedSystem leftTuples rightTuples).reachabilityVec (rightTuples j) =
        Pi.single j 1 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      exact (hRight.1 j (List.eq_nil_of_length_eq_zero hj)).elim
    | succ m ih =>
      intro j hj
      rcases hL : rightTuples j with _ | ⟨s, tail⟩
      · exact (hRight.1 j hL).elim
      · rcases tail with _ | ⟨s', rest⟩
        · have hs_mem : s ∈ rightTuples j := by simp [hL]
          exact bil.blfReducedSystem_reachability_step_base leftTuples rightTuples hL
            (h_bil_reg j s hs_mem) (h_red_reg j s hs_mem)
        · obtain ⟨j', hj'⟩ := hRight.2 j s s' rest hL
          have hlen' : (rightTuples j').length = m := by
            have h1 : (rightTuples j).length = (s' :: rest).length + 1 := by simp [hL]
            rw [hj']
            omega
          have h_ih : (bil.blfReducedSystem leftTuples rightTuples).reachabilityVec (s' :: rest) =
              Pi.single j' 1 := by
            rw [← hj']
            exact ih j' hlen'
          have hs_mem : s ∈ rightTuples j := by simp [hL]
          exact bil.blfReducedSystem_reachability_step_cons leftTuples rightTuples hj' hL
            (h_bil_reg j s hs_mem) (h_red_reg j s hs_mem) h_ih
  intro j
  exact h_len (rightTuples j).length j rfl

/-- The reachability matrix of the BLF reduced system at a suffix-closed regular right multi-tuple
family is the identity matrix (full rank $k$). -/
theorem BilinearSystem.blfReducedSystem_reachabilityMatrix_eq_one [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    (hRight : IsSuffixClosed rightTuples)
    (h_bil_reg : ∀ j : k, ∀ s ∈ rightTuples j, IsUnit (s • bil.E - bil.A).det)
    (h_red_reg : ∀ j : k, ∀ s ∈ rightTuples j,
      IsUnit (s • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A).det) :
    (bil.blfReducedSystem leftTuples rightTuples).reachabilityMatrix rightTuples = 1 := by
  ext i j
  rw [BilinearSystem.reachabilityMatrix_apply,
    bil.blfReducedSystem_reachabilityVec_eq_single leftTuples rightTuples hRight
      h_bil_reg h_red_reg j,
    Matrix.one_apply, Pi.single_apply]

/-- By induction on tuple length using `blfReducedSystem_observability_step_base` and
`blfReducedSystem_observability_step_snoc`, every prefix-closed left multi-tuple family under
pencil regularity satisfies `red.observabilityVec (leftTuples i) = Pi.single i 1`. -/
theorem BilinearSystem.blfReducedSystem_observabilityVec_eq_single [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    (hLeft : IsPrefixClosed leftTuples)
    (h_bil_reg : ∀ i : k, ∀ μ ∈ leftTuples i, IsUnit (μ • bil.E - bil.A).det)
    (h_red_reg : ∀ i : k, ∀ μ ∈ leftTuples i,
      IsUnit (μ • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A).det) :
    ∀ i : k, (bil.blfReducedSystem leftTuples rightTuples).observabilityVec (leftTuples i) =
      Pi.single i 1 := by
  have h_len : ∀ m : ℕ, ∀ i : k, (leftTuples i).length = m →
      (bil.blfReducedSystem leftTuples rightTuples).observabilityVec (leftTuples i) =
        Pi.single i 1 := by
    intro m
    induction m with
    | zero =>
      intro i hi
      exact (hLeft.1 i (List.eq_nil_of_length_eq_zero hi)).elim
    | succ m ih =>
      intro i hi
      have hne : leftTuples i ≠ [] := hLeft.1 i
      let L := (leftTuples i).dropLast
      let μ := (leftTuples i).getLast hne
      have hL_app : leftTuples i = L ++ [μ] := (List.dropLast_append_getLast hne).symm
      rcases hL_cases : L with _ | ⟨s, rest⟩
      · have hi_sing : leftTuples i = [μ] := by simpa [hL_cases] using hL_app
        have hμ_mem : μ ∈ leftTuples i := by simp [hi_sing]
        rw [hi_sing]
        exact bil.blfReducedSystem_observability_step_base leftTuples rightTuples hi_sing
          (h_bil_reg i μ hμ_mem) (h_red_reg i μ hμ_mem)
      · have hL_app' : leftTuples i = (s :: rest) ++ [μ] := by simpa [hL_cases] using hL_app
        have hL_ne : s :: rest ≠ [] := List.cons_ne_nil _ _
        obtain ⟨i', hi'⟩ := hLeft.2 i (s :: rest) μ hL_ne hL_app'
        have hlen' : (leftTuples i').length = m := by
          have h1 : (leftTuples i).length = (s :: rest).length + 1 := by simp [hL_app']
          rw [hi']
          omega
        have h_ih : (bil.blfReducedSystem leftTuples rightTuples).observabilityVec (s :: rest) =
            Pi.single i' 1 := by
          rw [← hi']
          exact ih i' hlen'
        have hμ_mem : μ ∈ leftTuples i := by simp [hL_app']
        rw [hL_app']
        exact bil.blfReducedSystem_observability_step_snoc leftTuples rightTuples hL_ne hi' hL_app'
          (h_bil_reg i μ hμ_mem) (h_red_reg i μ hμ_mem) h_ih
  intro i
  exact h_len (leftTuples i).length i rfl

/-- The observability matrix of the BLF reduced system at a prefix-closed regular left multi-tuple
family is the identity matrix (full rank $k$). -/
theorem BilinearSystem.blfReducedSystem_observabilityMatrix_eq_one [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    (hLeft : IsPrefixClosed leftTuples)
    (h_bil_reg : ∀ i : k, ∀ μ ∈ leftTuples i, IsUnit (μ • bil.E - bil.A).det)
    (h_red_reg : ∀ i : k, ∀ μ ∈ leftTuples i,
      IsUnit (μ • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A).det) :
    (bil.blfReducedSystem leftTuples rightTuples).observabilityMatrix leftTuples = 1 := by
  ext i j
  rw [BilinearSystem.observabilityMatrix_apply,
    bil.blfReducedSystem_observabilityVec_eq_single leftTuples rightTuples hLeft
      h_bil_reg h_red_reg i,
    Matrix.one_apply, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Lemma 1 (`\label{eq:model_BLF0}`, Eq. (22), from Antoulas, Gosea, Ionita 2016): for
prefix-closed left multi-tuples and suffix-closed right multi-tuples (`\label{eq:tuples}`,
Eq. (15)), assuming the original pencil $(A, E)$ and the Loewner pencil $(-\mathbb{L}_s,
-\mathbb{L})$ are regular at all tuple frequencies, the reduced bilinear system
`red = (-IL, -sIL, T, V, W)` has identity (full-rank $k$) reachability and observability matrices
(hence is a minimal order-$k$ realization) and interpolates the generalized transfer functions of
`bil` at `rightTuples j`, `leftTuples i`, and all concatenated tuples
`leftTuples i ++ rightTuples j`. -/
theorem BilinearSystem.blfReducedSystem_interpolates_gtf [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) {k : Type*} [Fintype k] [DecidableEq k]
    (leftTuples rightTuples : k → List R)
    (hLeft : IsPrefixClosed leftTuples)
    (hRight : IsSuffixClosed rightTuples)
    (h_bil_left : ∀ i : k, ∀ μ ∈ leftTuples i, IsUnit (μ • bil.E - bil.A).det)
    (h_bil_right : ∀ j : k, ∀ s ∈ rightTuples j, IsUnit (s • bil.E - bil.A).det)
    (h_red_left : ∀ i : k, ∀ μ ∈ leftTuples i,
      IsUnit (μ • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A).det)
    (h_red_right : ∀ j : k, ∀ s ∈ rightTuples j,
      IsUnit (s • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A).det) :
    let red := bil.blfReducedSystem leftTuples rightTuples
    red.reachabilityMatrix rightTuples = 1 ∧
      red.observabilityMatrix leftTuples = 1 ∧
      (∀ j : k, red.generalizedTransferFun (rightTuples j) =
        bil.generalizedTransferFun (rightTuples j)) ∧
      (∀ i : k, red.generalizedTransferFun (leftTuples i) =
        bil.generalizedTransferFun (leftTuples i)) ∧
      (∀ i j : k, red.generalizedTransferFun (leftTuples i ++ rightTuples j) =
        bil.generalizedTransferFun (leftTuples i ++ rightTuples j)) := by
  intro red
  have hR_vec := bil.blfReducedSystem_reachabilityVec_eq_single leftTuples rightTuples
    hRight h_bil_right h_red_right
  have hO_vec := bil.blfReducedSystem_observabilityVec_eq_single leftTuples rightTuples
    hLeft h_bil_left h_red_left
  refine ⟨bil.blfReducedSystem_reachabilityMatrix_eq_one leftTuples rightTuples hRight
      h_bil_right h_red_right,
    bil.blfReducedSystem_observabilityMatrix_eq_one leftTuples rightTuples hLeft
      h_bil_left h_red_left,
    ?_, ?_, ?_⟩
  · intro j
    rw [BilinearSystem.generalizedTransferFun_def, hR_vec j, BilinearSystem.blfReducedSystem_C,
      dotProduct_single, mul_one, BilinearSystem.blfW_apply]
  · intro i
    have hi_ne := hLeft.1 i
    rw [← red.observabilityVec_dotProduct_B hi_ne, hO_vec i, BilinearSystem.blfReducedSystem_B,
      single_dotProduct, one_mul, BilinearSystem.blfV_apply,
      bil.observabilityVec_dotProduct_B hi_ne]
  · intro i j
    have hi_ne := hLeft.1 i
    have hj_ne := hRight.1 j
    rw [← red.observabilityVec_dotProduct_N_reachabilityVec hi_ne hj_ne, hO_vec i, hR_vec j,
      BilinearSystem.blfReducedSystem_N, single_dotProduct, one_mul]
    have hcol : (bil.blfT leftTuples rightTuples *ᵥ Pi.single j 1) i =
        bil.blfT leftTuples rightTuples i j := by
      simp [Matrix.mulVec_single]
    rw [hcol, BilinearSystem.blfT_apply,
      bil.observabilityVec_dotProduct_N_reachabilityVec hi_ne hj_ne]

/-- Convert a descriptor bilinear system $E \dot{x} = Ax + Nxu + Bu$, $y = Cx$ with nonsingular
descriptor matrix $E$ to standard state-space form $\dot{x} = E^{-1} A x + E^{-1} N x u +
E^{-1} B u$, $y = C x$. -/
noncomputable def BilinearSystem.toStandard [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) : BilinearSystem R n where
  E := 1
  A := bil.E⁻¹ * bil.A
  N := bil.E⁻¹ * bil.N
  B := bil.E⁻¹ *ᵥ bil.B
  C := bil.C

@[simp]
lemma BilinearSystem.toStandard_E [Fintype n] [DecidableEq n] (bil : BilinearSystem R n) :
    bil.toStandard.E = 1 := by
  rfl

@[simp]
lemma BilinearSystem.toStandard_A [Fintype n] [DecidableEq n] (bil : BilinearSystem R n) :
    bil.toStandard.A = bil.E⁻¹ * bil.A := by
  rfl

@[simp]
lemma BilinearSystem.toStandard_N [Fintype n] [DecidableEq n] (bil : BilinearSystem R n) :
    bil.toStandard.N = bil.E⁻¹ * bil.N := by
  rfl

@[simp]
lemma BilinearSystem.toStandard_B [Fintype n] [DecidableEq n] (bil : BilinearSystem R n) :
    bil.toStandard.B = bil.E⁻¹ *ᵥ bil.B := by
  rfl

@[simp]
lemma BilinearSystem.toStandard_C [Fintype n] [DecidableEq n] (bil : BilinearSystem R n) :
    bil.toStandard.C = bil.C := by
  rfl

/-- Pencil factorization under descriptor-to-standard conversion:
$s I - E^{-1} A = E^{-1} (s E - A)$ whenever $E$ is invertible. -/
lemma BilinearSystem.toStandard_pencil [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (hE : IsUnit bil.E.det) (s : R) :
    s • (1 : Matrix n n R) - bil.toStandard.A = bil.E⁻¹ * (s • bil.E - bil.A) := by
  rw [BilinearSystem.toStandard_A, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ hE]

/-- Regularity of the pencil $(A, E)$ at $s$ is preserved under descriptor-to-standard conversion
whenever $E$ is invertible. -/
lemma BilinearSystem.toStandard_pencil_det_isUnit [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (hE : IsUnit bil.E.det) (s : R) :
    IsUnit (s • (1 : Matrix n n R) - bil.toStandard.A).det ↔
      IsUnit (s • bil.E - bil.A).det := by
  rw [bil.toStandard_pencil hE s, Matrix.det_mul]
  have hEinv : IsUnit bil.E⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hE.ringInverse
  constructor
  · intro h
    exact isUnit_of_mul_isUnit_right h
  · intro h
    exact hEinv.mul h

/-- Resolvent transformation under descriptor-to-standard conversion:
$(s I - E^{-1} A)^{-1} = (s E - A)^{-1} E$ whenever $E$ and $s E - A$ are invertible. -/
lemma BilinearSystem.toStandard_resolvent [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (hE : IsUnit bil.E.det) {s : R}
    (hs : IsUnit (s • bil.E - bil.A).det) :
    bil.toStandard.resolvent s = bil.resolvent s * bil.E := by
  rw [BilinearSystem.resolvent_def, BilinearSystem.toStandard_E, bil.toStandard_pencil hE s,
    BilinearSystem.resolvent_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s • bil.E - bil.A),
    Matrix.mul_nonsing_inv _ hs, Matrix.one_mul, Matrix.nonsing_inv_mul _ hE]

/-- Reachability vectors are invariant under descriptor-to-standard conversion whenever $E$ and
all pencil evaluations along the frequency list are invertible. -/
theorem BilinearSystem.toStandard_reachabilityVec [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (hE : IsUnit bil.E.det) :
    ∀ (L : List R), (∀ s ∈ L, IsUnit (s • bil.E - bil.A).det) →
      bil.toStandard.reachabilityVec L = bil.reachabilityVec L
  | [], _ => rfl
  | [s], hL => by
    have hs : IsUnit (s • bil.E - bil.A).det := hL s (by simp)
    rw [BilinearSystem.reachabilityVec_singleton, BilinearSystem.reachabilityVec_singleton,
      bil.toStandard_resolvent hE hs, BilinearSystem.toStandard_B, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE, Matrix.mul_one]
  | s :: s' :: rest, hL => by
    have hs : IsUnit (s • bil.E - bil.A).det := hL s (by simp)
    have htail : ∀ t ∈ s' :: rest, IsUnit (t • bil.E - bil.A).det := fun t ht ↦
      hL t (List.mem_cons_of_mem s ht)
    rw [BilinearSystem.reachabilityVec_cons_cons, BilinearSystem.reachabilityVec_cons_cons,
      bil.toStandard_reachabilityVec hE (s' :: rest) htail, bil.toStandard_resolvent hE hs,
      BilinearSystem.toStandard_N, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mul_assoc bil.E, Matrix.mul_nonsing_inv _ hE, Matrix.one_mul,
      ← Matrix.mulVec_mulVec]

/-- Generalized transfer functions are invariant under descriptor-to-standard conversion whenever
$E$ and all pencil evaluations along the frequency list are invertible. -/
theorem BilinearSystem.toStandard_generalizedTransferFun [Fintype n] [DecidableEq n]
    (bil : BilinearSystem R n) (hE : IsUnit bil.E.det) {L : List R}
    (hL : ∀ s ∈ L, IsUnit (s • bil.E - bil.A).det) :
    bil.toStandard.generalizedTransferFun L = bil.generalizedTransferFun L := by
  rw [BilinearSystem.generalizedTransferFun_def, BilinearSystem.generalizedTransferFun_def,
    BilinearSystem.toStandard_C, bil.toStandard_reachabilityVec hE L hL]

end BilinearLoewnerFramework

end Papers.arxiv_2311_06125
