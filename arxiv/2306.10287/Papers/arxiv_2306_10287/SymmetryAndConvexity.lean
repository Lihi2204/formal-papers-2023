/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia Horenko, Lukas Pospisil,
   "Linearly-scalable learning of smooth low-dimensional patterns with permutation-aided
   entropic dimension reduction", arXiv:2306.10287 (v1), https://arxiv.org/abs/2306.10287, DOI:
   https://doi.org/10.2140/camcos.2024.19.87. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10287.Defs
public import Mathlib.Analysis.Convex.Function

/-!
# Symmetries and Convexity of Permutation-Aided Entropic Dimension Reduction

This module formalizes Theorem 1(1), Theorem 1(2)(a), Theorem 1(2)(b), and Theorem 1(3) of
Horenko and Pospisil (`arXiv:2306.10287v1`):
- **Product property (Theorem 1(1))**: the matrix product of two permutation matrices in
  $\mathbb{P}^{(T \times T)}$ is a permutation matrix;
- **Data-permutation equivariance (Theorem 1(2)(a))**: if $(W^*, P^*)$ solves the joint problem for
  data $X$ and $Q \in \mathbb{P}^{(T \times T)}$, then $(W^*, P^* Q^\dagger)$ solves the problem
  for permuted data $Q X$;
- **Periodic translation and exchange symmetries (Theorem 1(2)(b))**: for the periodic
  forward-difference operator $\Delta$, both periodic cyclic shifts $Q_{\mathrm{shift}, k}$ and the
  order-inverting exchange matrix $Q_{\mathrm{exch}}$ satisfy
  $Q^\dagger \Delta^\dagger \Delta Q = \Delta^\dagger \Delta$, so $(W^*, Q P^*)$ is also a joint
  minimizer for the same data $X$;
- **Convexity of continuous relaxation (Theorem 1(3))**: the set of doubly stochastic matrices
  $\mathcal{B}_T \subset \mathbb{R}^{T \times T}$ is convex, and for every $W \ge 0$ both
  $P \mapsto \mathbb{E}_W[S](W, P)$ and $P \mapsto F^\epsilon_W[S^\epsilon](W, P)$ are convex on
  $\mathcal{B}_T$.

## Main declarations

- `Papers.arxiv_2306_10287.theorem_1_1_product_property`: product closure of
  $\mathbb{P}^{(T \times T)}$.
- `Papers.arxiv_2306_10287.theorem_1_2a_data_permutation_equivariance`,
  `Papers.arxiv_2306_10287.theorem_1_2a_data_permutation_equivariance_iff`: equivariance (and
  bidirectional characterization) of joint minimizers under left multiplication of $X$ by a
  permutation matrix $Q$.
- `Papers.arxiv_2306_10287.periodicShiftPerm`,
  `Papers.arxiv_2306_10287.periodicShiftMatrix`: cyclic shift permutation and matrix.
- `Papers.arxiv_2306_10287.periodicShiftMatrix_conj_laplacian`: invariance of
  $\Delta^\dagger \Delta$ under cyclic shifts.
- `Papers.arxiv_2306_10287.exchangePerm`, `Papers.arxiv_2306_10287.exchangeMatrix`:
  order-inverting reversal permutation and exchange matrix.
- `Papers.arxiv_2306_10287.exchangeMatrix_conj_laplacian`: invariance of
  $\Delta^\dagger \Delta$ under order reversal.
- `Papers.arxiv_2306_10287.theorem_1_2b_periodic_shift_solution`,
  `Papers.arxiv_2306_10287.theorem_1_2b_exchange_solution`: invariance of joint minimizers under
  cyclic shifts and order reversal.
- `Papers.arxiv_2306_10287.theorem_1_3_convex_doublyStochastic`: convexity of
  `doublyStochastic ℝ (Fin T)`.
- `Papers.arxiv_2306_10287.theorem_1_3_convexOn_expectedNonSmoothness`: convexity of
  $P \mapsto \mathbb{E}_W[S](W, P)$ on `doublyStochastic ℝ (Fin T)` for $W \ge 0$.
- `Papers.arxiv_2306_10287.theorem_1_3_convexOn_functional`: convexity of
  $P \mapsto F^\epsilon_W[S^\epsilon](W, P)$ on `doublyStochastic ℝ (Fin T)` for $W \ge 0$.

## Source correspondence

- `SER.tex` lines 184–194 (`\label{theorem:theone}` items (1)–(3)).
- `SER.tex` lines 209–342 (proof of Theorem 1(1)–(3)).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Algorithm 1 line 409).
-/

public section

namespace Papers.arxiv_2306_10287

open Finset Matrix

/-! ### Theorem 1(1): Product property of permutation matrices -/

/-- Product property (Theorem 1(1) of Horenko and Pospisil, `arXiv:2306.10287v1`): the matrix
product of two permutation matrices in $\mathbb{R}^{T \times T}$ is a permutation matrix. -/
theorem theorem_1_1_product_property {T : ℕ} {P₁ P₂ : Matrix (Fin T) (Fin T) ℝ}
    (h₁ : isPermutationMatrix P₁) (h₂ : isPermutationMatrix P₂) :
    isPermutationMatrix (P₁ * P₂) :=
  h₁.mul h₂

/-! ### Theorem 1(2)(a): Data-permutation equivariance -/

private lemma col_mul_eq_mulVec {T D : ℕ} (Q : Matrix (Fin T) (Fin T) ℝ)
    (X : Matrix (Fin T) (Fin D) ℝ) (d : Fin D) :
    (fun t ↦ (Q * X) t d) = Q *ᵥ fun s ↦ X s d := by
  ext t
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma patternNonSmoothness_mul_transpose_mul_left {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) {Q : Matrix (Fin T) (Fin T) ℝ}
    (hQ : isPermutationMatrix Q) (d : Fin D) :
    patternNonSmoothness (Q * X) Δ (P * Qᵀ) d = patternNonSmoothness X Δ P d := by
  rw [patternNonSmoothness_def, patternNonSmoothness_def, col_mul_eq_mulVec]
  have hvec : (P * Qᵀ) *ᵥ (Q *ᵥ fun s ↦ X s d) = P *ᵥ fun s ↦ X s d := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ.transpose_mul_self, Matrix.mul_one]
  rw [hvec]

private lemma expectedNonSmoothness_mul_transpose_mul_left {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (W : Fin D → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) {Q : Matrix (Fin T) (Fin T) ℝ}
    (hQ : isPermutationMatrix Q) :
    expectedNonSmoothness (Q * X) Δ W (P * Qᵀ) = expectedNonSmoothness X Δ W P := by
  simp only [expectedNonSmoothness_def, patternNonSmoothness_mul_transpose_mul_left X Δ P hQ]

private lemma entropicRegularizedFunctional_mul_transpose_mul_left {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (W : Fin D → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) {Q : Matrix (Fin T) (Fin T) ℝ}
    (hQ : isPermutationMatrix Q) :
    entropicRegularizedFunctional (Q * X) Δ ε W (P * Qᵀ) =
      entropicRegularizedFunctional X Δ ε W P := by
  simp only [entropicRegularizedFunctional_def,
    expectedNonSmoothness_mul_transpose_mul_left X Δ W P hQ]

/-- Fixed-`W` permutation equivariance (Theorem 1(2)(a) of `arXiv:2306.10287v1`): if $P^*$
minimizes the expected non-smoothness $\mathbb{E}_W[S](W, P)$ over $\mathbb{P}^{(T \times T)}$
for data $X$ and $Q \in \mathbb{P}^{(T \times T)}$, then $P^* Q^\dagger$ minimizes
$\mathbb{E}_W[S](W, P)$ over $\mathbb{P}^{(T \times T)}$ for permuted data $Q X$. -/
theorem theorem_1_2a_expectedNonSmoothness_equivariance {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (W : Fin D → ℝ)
    {P_opt Q : Matrix (Fin T) (Fin T) ℝ}
    (hP_opt : isPermutationMatrix P_opt) (hQ : isPermutationMatrix Q)
    (hmin : ∀ P, isPermutationMatrix P →
      expectedNonSmoothness X Δ W P_opt ≤ expectedNonSmoothness X Δ W P) :
    isPermutationMatrix (P_opt * Qᵀ) ∧
      ∀ P, isPermutationMatrix P →
        expectedNonSmoothness (Q * X) Δ W (P_opt * Qᵀ) ≤
          expectedNonSmoothness (Q * X) Δ W P := by
  refine ⟨hP_opt.mul hQ.transpose, fun P hP ↦ ?_⟩
  have hPQ : isPermutationMatrix (P * Q) := hP.mul hQ
  have hcancel : (P * Q) * Qᵀ = P := by
    rw [Matrix.mul_assoc, hQ.mul_transpose_self, Matrix.mul_one]
  calc
    expectedNonSmoothness (Q * X) Δ W (P_opt * Qᵀ)
        = expectedNonSmoothness X Δ W P_opt :=
      expectedNonSmoothness_mul_transpose_mul_left X Δ W P_opt hQ
    _ ≤ expectedNonSmoothness X Δ W (P * Q) := hmin (P * Q) hPQ
    _ = expectedNonSmoothness (Q * X) Δ W ((P * Q) * Qᵀ) :=
      (expectedNonSmoothness_mul_transpose_mul_left X Δ W (P * Q) hQ).symm
    _ = expectedNonSmoothness (Q * X) Δ W P := by rw [hcancel]

/-- Data-permutation equivariance (Theorem 1(2)(a) of `arXiv:2306.10287v1`): if $(W^*, P^*)$ is a
joint minimizer of $F^\epsilon_W[S^\epsilon](W, P)$ for data $X$ and
$Q \in \mathbb{P}^{(T \times T)}$ is a permutation matrix, then $(W^*, P^* Q^\dagger)$ is a joint
minimizer for permuted data $Q X$. -/
theorem theorem_1_2a_data_permutation_equivariance {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ)
    {W_opt : Fin D → ℝ} {P_opt Q : Matrix (Fin T) (Fin T) ℝ}
    (hmin : IsJointMinimizer X Δ ε W_opt P_opt) (hQ : isPermutationMatrix Q) :
    IsJointMinimizer (Q * X) Δ ε W_opt (P_opt * Qᵀ) := by
  rcases (isJointMinimizer_iff X Δ ε W_opt P_opt).mp hmin with ⟨hW_opt, hP_opt, hle⟩
  refine (isJointMinimizer_iff (Q * X) Δ ε W_opt (P_opt * Qᵀ)).mpr
    ⟨hW_opt, hP_opt.mul hQ.transpose, fun W P hW hP ↦ ?_⟩
  have hPQ : isPermutationMatrix (P * Q) := hP.mul hQ
  have hcancel : (P * Q) * Qᵀ = P := by
    rw [Matrix.mul_assoc, hQ.mul_transpose_self, Matrix.mul_one]
  calc
    entropicRegularizedFunctional (Q * X) Δ ε W_opt (P_opt * Qᵀ)
        = entropicRegularizedFunctional X Δ ε W_opt P_opt :=
      entropicRegularizedFunctional_mul_transpose_mul_left X Δ ε W_opt P_opt hQ
    _ ≤ entropicRegularizedFunctional X Δ ε W (P * Q) := hle W (P * Q) hW hPQ
    _ = entropicRegularizedFunctional (Q * X) Δ ε W ((P * Q) * Qᵀ) :=
      (entropicRegularizedFunctional_mul_transpose_mul_left X Δ ε W (P * Q) hQ).symm
    _ = entropicRegularizedFunctional (Q * X) Δ ε W P := by rw [hcancel]

/-- Bidirectional data-permutation equivariance (Theorem 1(2)(a) of `arXiv:2306.10287v1`): for a
permutation matrix $Q \in \mathbb{P}^{(T \times T)}$, $(W^*, P^* Q^\dagger)$ is a joint minimizer
for permuted data $Q X$ if and only if $(W^*, P^*)$ is a joint minimizer for data $X$. -/
theorem theorem_1_2a_data_permutation_equivariance_iff {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ)
    (W_opt : Fin D → ℝ) (P_opt : Matrix (Fin T) (Fin T) ℝ)
    {Q : Matrix (Fin T) (Fin T) ℝ} (hQ : isPermutationMatrix Q) :
    IsJointMinimizer (Q * X) Δ ε W_opt (P_opt * Qᵀ) ↔
      IsJointMinimizer X Δ ε W_opt P_opt := by
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ theorem_1_2a_data_permutation_equivariance X Δ ε hmin hQ⟩
  have h := theorem_1_2a_data_permutation_equivariance (Q * X) Δ ε hmin hQ.transpose
  have hQX : Qᵀ * (Q * X) = X := by
    rw [← Matrix.mul_assoc, hQ.transpose_mul_self, Matrix.one_mul]
  have hPQ : P_opt * Qᵀ * Qᵀᵀ = P_opt := by
    rw [Matrix.transpose_transpose, Matrix.mul_assoc, hQ.transpose_mul_self, Matrix.mul_one]
  rwa [hQX, hPQ] at h

/-! ### Polarization helper for symmetric quadratic forms -/

private lemma symm_eq_of_dotProduct_mulVec_eq {T : ℕ} {A B : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hquad : ∀ v : Fin T → ℝ, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) :
    A = B := by
  have polar (M : Matrix (Fin T) (Fin T) ℝ) (hM : M.IsSymm) (u w : Fin T → ℝ) :
      2 * (u ⬝ᵥ (M *ᵥ w)) =
        (u + w) ⬝ᵥ (M *ᵥ (u + w)) - u ⬝ᵥ (M *ᵥ u) - w ⬝ᵥ (M *ᵥ w) := by
    have hwu : w ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ w) := by
      calc
        w ⬝ᵥ (M *ᵥ u) = (w ᵥ* M) ⬝ᵥ u := Matrix.dotProduct_mulVec w M u
        _ = (w ᵥ* Mᵀ) ⬝ᵥ u := by rw [hM]
        _ = (M *ᵥ w) ⬝ᵥ u := by rw [Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (M *ᵥ w) := dotProduct_comm _ _
    have hexp :
        (u + w) ⬝ᵥ (M *ᵥ (u + w)) =
          u ⬝ᵥ (M *ᵥ u) + u ⬝ᵥ (M *ᵥ w) + (w ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w)) := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    linarith
  have hbilin : ∀ u w : Fin T → ℝ, u ⬝ᵥ (A *ᵥ w) = u ⬝ᵥ (B *ᵥ w) := by
    intro u w
    have h1 := polar A hA u w
    have h2 := polar B hB u w
    rw [hquad (u + w), hquad u, hquad w] at h1
    linarith
  ext i j
  have hij := hbilin (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one, dotProduct, Pi.single_apply] using hij

private lemma transpose_mul_self_isSymm {T : ℕ} (Δ : Matrix (Fin T) (Fin T) ℝ) :
    (Δᵀ * Δ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma conj_transpose_mul_self_isSymm {T : ℕ}
    (Δ Q : Matrix (Fin T) (Fin T) ℝ) :
    (Qᵀ * Δᵀ * Δ * Q).IsSymm := by
  rw [Matrix.IsSymm, Matrix.mul_assoc Qᵀ Δᵀ Δ, Matrix.mul_assoc Qᵀ (Δᵀ * Δ) Q,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (transpose_mul_self_isSymm Δ).eq]
  simp only [Matrix.mul_assoc]

private lemma dotProduct_conj_transpose_mul_self_mulVec {T : ℕ}
    (Δ Q : Matrix (Fin T) (Fin T) ℝ) (v : Fin T → ℝ) :
    v ⬝ᵥ ((Qᵀ * Δᵀ * Δ * Q) *ᵥ v) = vecNormSq (Δ *ᵥ (Q *ᵥ v)) := by
  calc
    v ⬝ᵥ ((Qᵀ * Δᵀ * Δ * Q) *ᵥ v)
        = v ⬝ᵥ ((Qᵀ * ((Δᵀ * Δ) * Q)) *ᵥ v) := by
          simp [Matrix.mul_assoc]
    _ = v ⬝ᵥ (Qᵀ *ᵥ (((Δᵀ * Δ) * Q) *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
    _ = (v ᵥ* Qᵀ) ⬝ᵥ (((Δᵀ * Δ) * Q) *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
    _ = (Q *ᵥ v) ⬝ᵥ ((Δᵀ * Δ) *ᵥ (Q *ᵥ v)) := by
          rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = vecNormSq (Δ *ᵥ (Q *ᵥ v)) := by
          rw [dotProduct_transpose_mul_self_mulVec, vecNormSq_def]

private lemma conj_laplacian_of_vecNormSq_invariant {T : ℕ}
    (Δ Q : Matrix (Fin T) (Fin T) ℝ)
    (hinv : ∀ v : Fin T → ℝ, vecNormSq (Δ *ᵥ (Q *ᵥ v)) = vecNormSq (Δ *ᵥ v)) :
    Qᵀ * Δᵀ * Δ * Q = Δᵀ * Δ := by
  refine symm_eq_of_dotProduct_mulVec_eq
    (conj_transpose_mul_self_isSymm Δ Q) (transpose_mul_self_isSymm Δ) fun v ↦ ?_
  rw [dotProduct_conj_transpose_mul_self_mulVec, hinv v, vecNormSq_def,
    ← dotProduct_transpose_mul_self_mulVec]

/-! ### Theorem 1(2)(b): Periodic translation and order-inverting symmetries -/

/-- Periodic translation (cyclic shift by `k` positions) on `Fin T`:
$i \mapsto (i + k) \bmod T$. -/
def periodicShiftPerm (T : ℕ) (k : ℕ) : Equiv.Perm (Fin T) where
  toFun i := ⟨(i.val + k) % T, Nat.mod_lt _ i.pos⟩
  invFun i := ⟨(i.val + (T - k % T)) % T, Nat.mod_lt _ i.pos⟩
  left_inv i := by
    ext
    dsimp only
    have hT : 0 < T := i.pos
    have hk : k % T < T := Nat.mod_lt k hT
    calc
      ((i.val + k) % T + (T - k % T)) % T
          = ((i.val + k % T) + (T - k % T)) % T := by simp [Nat.add_mod]
      _ = (i.val + T) % T := by
          congr 1
          omega
      _ = i.val % T := Nat.add_mod_right _ _
      _ = i.val := Nat.mod_eq_of_lt i.isLt
  right_inv i := by
    ext
    dsimp only
    have hT : 0 < T := i.pos
    have hk : k % T < T := Nat.mod_lt k hT
    calc
      ((i.val + (T - k % T)) % T + k) % T
          = ((i.val + (T - k % T)) + k % T) % T := by simp [Nat.add_mod]
      _ = (i.val + T) % T := by
          congr 1
          omega
      _ = i.val % T := Nat.add_mod_right _ _
      _ = i.val := Nat.mod_eq_of_lt i.isLt

/-- Definitional expansion of `periodicShiftPerm`. -/
lemma periodicShiftPerm_def (T k : ℕ) (i : Fin T) :
    periodicShiftPerm T k i = ⟨(i.val + k) % T, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- Coordinate value of `periodicShiftPerm`. -/
@[simp]
lemma periodicShiftPerm_val (T k : ℕ) (i : Fin T) :
    (periodicShiftPerm T k i).val = (i.val + k) % T := by
  rfl

/-- Periodic translation (cyclic shift) matrix $Q \in \mathbb{R}^{T \times T}$ associated with
`periodicShiftPerm T k`. -/
def periodicShiftMatrix (T : ℕ) (k : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  (periodicShiftPerm T k).permMatrix ℝ

/-- Definitional expansion of `periodicShiftMatrix`. -/
lemma periodicShiftMatrix_def (T k : ℕ) :
    periodicShiftMatrix T k = (periodicShiftPerm T k).permMatrix ℝ := by
  rfl

/-- Multiplying a vector by `periodicShiftMatrix T k` cyclically shifts its entries. -/
@[simp]
lemma periodicShiftMatrix_mulVec (T k : ℕ) (v : Fin T → ℝ) :
    periodicShiftMatrix T k *ᵥ v = v ∘ periodicShiftPerm T k := by
  rw [periodicShiftMatrix_def, Matrix.permMatrix_mulVec]

/-- Every periodic shift matrix is a permutation matrix. -/
@[simp]
lemma periodicShiftMatrix_isPermutationMatrix (T k : ℕ) :
    isPermutationMatrix (periodicShiftMatrix T k) := by
  rw [periodicShiftMatrix_def]
  exact permMatrix_isPermutationMatrix _

private lemma nextMod_periodicShiftPerm {T : ℕ} (k : ℕ) (i : Fin T) :
    nextMod (periodicShiftPerm T k i) = periodicShiftPerm T k (nextMod i) := by
  ext
  simp only [nextMod_val, periodicShiftPerm_val]
  calc
    ((i.val + k) % T + 1) % T = ((i.val + k) + 1) % T := by simp [Nat.add_mod]
    _ = ((i.val + 1) + k) % T := by
      congr 1
      omega
    _ = ((i.val + 1) % T + k) % T := by simp [Nat.add_mod]

/-- Cyclic-shift invariance of the periodic Laplacian $\Delta^\dagger \Delta$ (Theorem 1(2)(b)
of `arXiv:2306.10287v1`): $Q^\dagger \Delta^\dagger \Delta Q = \Delta^\dagger \Delta$ for
$Q = \mathrm{periodicShiftMatrix}\;T\;k$. -/
theorem periodicShiftMatrix_conj_laplacian (T k : ℕ) :
    (periodicShiftMatrix T k)ᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T *
        periodicShiftMatrix T k =
      (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T := by
  refine conj_laplacian_of_vecNormSq_invariant
    (periodicDiffMatrix T) (periodicShiftMatrix T k) fun v ↦ ?_
  simp only [vecNormSq_def, periodicDiffMatrix_mulVec_apply, periodicShiftMatrix_mulVec,
    Function.comp_apply]
  simp_rw [← nextMod_periodicShiftPerm]
  exact Equiv.sum_comp (periodicShiftPerm T k) fun i ↦ (v (nextMod i) - v i) ^ 2

/-- Order-inverting (reversal / exchange) permutation on `Fin T`: $i \mapsto T - 1 - i$. -/
def exchangePerm (T : ℕ) : Equiv.Perm (Fin T) where
  toFun := @Fin.rev T
  invFun := @Fin.rev T
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Definitional expansion of `exchangePerm`. -/
lemma exchangePerm_def (T : ℕ) (i : Fin T) :
    exchangePerm T i = Fin.rev i := by
  rfl

/-- Application of `exchangePerm`. -/
@[simp]
lemma exchangePerm_apply (T : ℕ) (i : Fin T) :
    exchangePerm T i = Fin.rev i := by
  rfl

/-- Order-inverting (exchange / flipping) matrix $Q \in \mathbb{R}^{T \times T}$ associated with
`exchangePerm T`. -/
def exchangeMatrix (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  (exchangePerm T).permMatrix ℝ

/-- Definitional expansion of `exchangeMatrix`. -/
lemma exchangeMatrix_def (T : ℕ) :
    exchangeMatrix T = (exchangePerm T).permMatrix ℝ := by
  rfl

/-- Multiplying a vector by `exchangeMatrix T` reverses the order of its entries. -/
@[simp]
lemma exchangeMatrix_mulVec (T : ℕ) (v : Fin T → ℝ) :
    exchangeMatrix T *ᵥ v = v ∘ Fin.rev := by
  rw [exchangeMatrix_def, Matrix.permMatrix_mulVec]
  rfl

/-- Every exchange matrix is a permutation matrix. -/
@[simp]
lemma exchangeMatrix_isPermutationMatrix (T : ℕ) :
    isPermutationMatrix (exchangeMatrix T) := by
  rw [exchangeMatrix_def]
  exact permMatrix_isPermutationMatrix _

private lemma nextMod_rev_nextMod {T : ℕ} (i : Fin T) :
    nextMod (Fin.rev (nextMod i)) = Fin.rev i := by
  ext
  simp only [nextMod_val, Fin.val_rev]
  have hT : 0 < T := i.pos
  have hi : i.val < T := i.isLt
  by_cases hlt : i.val + 1 < T
  · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    omega
  · have heq : i.val + 1 = T := by omega
    rw [heq, Nat.mod_self]
    have heq2 : T - (0 + 1) + 1 = T := by omega
    rw [heq2, Nat.mod_self]
    omega

/-- Order-reversal invariance of the periodic Laplacian $\Delta^\dagger \Delta$ (Theorem 1(2)(b)
of `arXiv:2306.10287v1`): $Q^\dagger \Delta^\dagger \Delta Q = \Delta^\dagger \Delta$ for the
exchange matrix $Q = \mathrm{exchangeMatrix}\;T$. -/
theorem exchangeMatrix_conj_laplacian (T : ℕ) :
    (exchangeMatrix T)ᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T *
        exchangeMatrix T =
      (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T := by
  refine conj_laplacian_of_vecNormSq_invariant
    (periodicDiffMatrix T) (exchangeMatrix T) fun v ↦ ?_
  let σ : Equiv.Perm (Fin T) := (periodicShiftPerm T 1).trans (exchangePerm T)
  have hσ_apply (i : Fin T) : σ i = Fin.rev (nextMod i) := by
    simp only [σ, Equiv.trans_apply, exchangePerm_apply]
    congr 1
    ext
    simp [periodicShiftPerm_val, nextMod_val]
  have hterm (i : Fin T) :
      ((periodicDiffMatrix T *ᵥ (exchangeMatrix T *ᵥ v)) i) ^ 2 =
        ((periodicDiffMatrix T *ᵥ v) (σ i)) ^ 2 := by
    have hdiff :
        (periodicDiffMatrix T *ᵥ (exchangeMatrix T *ᵥ v)) i =
          -((periodicDiffMatrix T *ᵥ v) (σ i)) := by
      simp only [periodicDiffMatrix_mulVec_apply, exchangeMatrix_mulVec, Function.comp_apply,
        hσ_apply]
      conv_lhs => rw [← nextMod_rev_nextMod i]
      ring
    rw [hdiff, neg_sq]
  rw [vecNormSq_def, vecNormSq_def]
  simp_rw [hterm]
  exact Equiv.sum_comp σ fun i ↦ ((periodicDiffMatrix T *ᵥ v) i) ^ 2

private lemma jointMinimizer_mul_left_of_conj_laplacian {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (ε : ℝ)
    {W_opt : Fin D → ℝ} {P_opt Q : Matrix (Fin T) (Fin T) ℝ}
    (hmin : IsJointMinimizer X (periodicDiffMatrix T) ε W_opt P_opt)
    (hQ : isPermutationMatrix Q)
    (hconj : Qᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T * Q =
      (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T) :
    IsJointMinimizer X (periodicDiffMatrix T) ε W_opt (Q * P_opt) := by
  rcases (isJointMinimizer_iff X (periodicDiffMatrix T) ε W_opt P_opt).mp hmin with
    ⟨hW_opt, hP_opt, hle⟩
  refine (isJointMinimizer_iff X (periodicDiffMatrix T) ε W_opt (Q * P_opt)).mpr
    ⟨hW_opt, hQ.mul hP_opt, fun W P hW hP ↦ ?_⟩
  have hpat (d : Fin D) :
      patternNonSmoothness X (periodicDiffMatrix T) (Q * P_opt) d =
        patternNonSmoothness X (periodicDiffMatrix T) P_opt d := by
    rw [patternNonSmoothness_eq_dotProduct, patternNonSmoothness_eq_dotProduct]
    have hmat :
        (Q * P_opt)ᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T * (Q * P_opt) =
          P_optᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T * P_opt := by
      calc
        (Q * P_opt)ᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T * (Q * P_opt)
            = P_optᵀ * (Qᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T * Q) * P_opt := by
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
        _ = P_optᵀ * ((periodicDiffMatrix T)ᵀ * periodicDiffMatrix T) * P_opt := by rw [hconj]
        _ = P_optᵀ * (periodicDiffMatrix T)ᵀ * periodicDiffMatrix T * P_opt := by
              simp only [Matrix.mul_assoc]
    rw [hmat]
  have hfun :
      entropicRegularizedFunctional X (periodicDiffMatrix T) ε W_opt (Q * P_opt) =
        entropicRegularizedFunctional X (periodicDiffMatrix T) ε W_opt P_opt := by
    simp only [entropicRegularizedFunctional_def, expectedNonSmoothness_def, hpat]
  rw [hfun]
  exact hle W P hW hP

/-- Periodic translation invariance of joint minimizers (Theorem 1(2)(b) of
`arXiv:2306.10287v1`): if $(W^*, P^*)$ is a joint minimizer for data $X$ and the periodic
forward-difference operator $\Delta$, then $(W^*, Q_{\mathrm{shift}, k} P^*)$ is also a joint
minimizer for every cyclic shift $k \in \mathbb{N}$. -/
theorem theorem_1_2b_periodic_shift_solution {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (ε : ℝ) (k : ℕ)
    {W_opt : Fin D → ℝ} {P_opt : Matrix (Fin T) (Fin T) ℝ}
    (hmin : IsJointMinimizer X (periodicDiffMatrix T) ε W_opt P_opt) :
    IsJointMinimizer X (periodicDiffMatrix T) ε W_opt (periodicShiftMatrix T k * P_opt) :=
  jointMinimizer_mul_left_of_conj_laplacian X ε hmin
    (periodicShiftMatrix_isPermutationMatrix T k) (periodicShiftMatrix_conj_laplacian T k)

/-- Order-inverting (exchange) invariance of joint minimizers (Theorem 1(2)(b) of
`arXiv:2306.10287v1`): if $(W^*, P^*)$ is a joint minimizer for data $X$ and the periodic
forward-difference operator $\Delta$, then $(W^*, Q_{\mathrm{exch}} P^*)$ is also a joint
minimizer. -/
theorem theorem_1_2b_exchange_solution {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (ε : ℝ)
    {W_opt : Fin D → ℝ} {P_opt : Matrix (Fin T) (Fin T) ℝ}
    (hmin : IsJointMinimizer X (periodicDiffMatrix T) ε W_opt P_opt) :
    IsJointMinimizer X (periodicDiffMatrix T) ε W_opt (exchangeMatrix T * P_opt) :=
  jointMinimizer_mul_left_of_conj_laplacian X ε hmin
    (exchangeMatrix_isPermutationMatrix T) (exchangeMatrix_conj_laplacian T)

/-! ### Theorem 1(3): Convexity of the continuous relaxation -/

/-- Convexity of the Birkhoff polytope (Theorem 1(3) of `arXiv:2306.10287v1`, first part):
the set of doubly stochastic matrices `doublyStochastic ℝ (Fin T)` is convex. -/
theorem theorem_1_3_convex_doublyStochastic (T : ℕ) :
    Convex ℝ (doublyStochastic ℝ (Fin T) : Set (Matrix (Fin T) (Fin T) ℝ)) :=
  convex_doublyStochastic

private lemma convexOn_patternNonSmoothness {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (d : Fin D) :
    ConvexOn ℝ Set.univ (fun P : Matrix (Fin T) (Fin T) ℝ ↦ patternNonSmoothness X Δ P d) := by
  refine ⟨convex_univ, fun P₀ _ P₁ _ a b ha hb hab ↦ ?_⟩
  let x : Fin T → ℝ := fun t ↦ X t d
  let u : Fin T → ℝ := Δ *ᵥ (P₀ *ᵥ x)
  let w : Fin T → ℝ := Δ *ᵥ (P₁ *ᵥ x)
  have hlin : Δ *ᵥ ((a • P₀ + b • P₁) *ᵥ x) = a • u + b • w := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [patternNonSmoothness_def, smul_eq_mul]
  change ∑ t : Fin T, (Δ *ᵥ ((a • P₀ + b • P₁) *ᵥ x)) t ^ 2 ≤
    a * ∑ t : Fin T, u t ^ 2 + b * ∑ t : Fin T, w t ^ 2
  rw [hlin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff :
      (a * u t ^ 2 + b * w t ^ 2) - (a * u t + b * w t) ^ 2 =
        a * b * (u t - w t) ^ 2 := by
    calc
      (a * u t ^ 2 + b * w t ^ 2) - (a * u t + b * w t) ^ 2
          = (a * u t ^ 2 + b * w t ^ 2) * (a + b) - (a * u t + b * w t) ^ 2 := by
            rw [hab, mul_one]
      _ = a * b * (u t - w t) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (u t - w t) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma convexOn_expectedNonSmoothness {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) {W : Fin D → ℝ}
    (hW : ∀ d, 0 ≤ W d) :
    ConvexOn ℝ Set.univ (fun P : Matrix (Fin T) (Fin T) ℝ ↦ expectedNonSmoothness X Δ W P) := by
  have hsum :
      ConvexOn ℝ Set.univ (fun P : Matrix (Fin T) (Fin T) ℝ ↦
        ∑ d ∈ (Finset.univ : Finset (Fin D)), W d * patternNonSmoothness X Δ P d) := by
    induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
    | empty =>
      simp_rw [Finset.sum_empty]
      exact convexOn_const (0 : ℝ) convex_univ
    | @insert d s hd ih =>
      have hterm : ConvexOn ℝ Set.univ
          (fun P : Matrix (Fin T) (Fin T) ℝ ↦ W d * patternNonSmoothness X Δ P d) := by
        simpa only [smul_eq_mul] using (convexOn_patternNonSmoothness X Δ d).smul (hW d)
      simp_rw [Finset.sum_insert hd]
      exact hterm.add ih
  simp_rw [expectedNonSmoothness_def]
  exact hsum

/-- Convexity of the expected non-smoothness functional in $P$ over doubly stochastic matrices
(Theorem 1(3) of `arXiv:2306.10287v1`): for every data matrix $X$, operator $\Delta$, and
nonnegative feature weights $W \ge 0$, the map $P \mapsto \mathbb{E}_W[S](W, P)$ is convex on
`doublyStochastic ℝ (Fin T)`. -/
theorem theorem_1_3_convexOn_expectedNonSmoothness {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) {W : Fin D → ℝ}
    (hW : ∀ d, 0 ≤ W d) :
    ConvexOn ℝ (doublyStochastic ℝ (Fin T) : Set (Matrix (Fin T) (Fin T) ℝ))
      (fun P ↦ expectedNonSmoothness X Δ W P) := by
  have huniv := convexOn_expectedNonSmoothness X Δ hW
  exact ⟨theorem_1_3_convex_doublyStochastic T,
    fun P₀ _ P₁ _ a b ha hb hab ↦
      huniv.2 (Set.mem_univ P₀) (Set.mem_univ P₁) ha hb hab⟩

/-- Convexity of the regularized functional in $P$ over doubly stochastic matrices (Theorem 1(3)
of `arXiv:2306.10287v1`, second part): for every data matrix $X$, operator $\Delta$,
regularization parameter $\epsilon \in \mathbb{R}$, and nonnegative feature weights $W \ge 0$,
the map $P \mapsto F^\epsilon_W[S^\epsilon](W, P)$ is convex on `doublyStochastic ℝ (Fin T)`. -/
theorem theorem_1_3_convexOn_functional {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) {W : Fin D → ℝ}
    (hW : ∀ d, 0 ≤ W d) :
    ConvexOn ℝ (doublyStochastic ℝ (Fin T) : Set (Matrix (Fin T) (Fin T) ℝ))
      (fun P ↦ entropicRegularizedFunctional X Δ ε W P) := by
  have huniv : ConvexOn ℝ Set.univ
      (fun P : Matrix (Fin T) (Fin T) ℝ ↦ entropicRegularizedFunctional X Δ ε W P) := by
    simp_rw [entropicRegularizedFunctional_def]
    exact (convexOn_expectedNonSmoothness X Δ hW).add
      (convexOn_const (shannonEntropyTerm ε W) convex_univ)
  exact ⟨theorem_1_3_convex_doublyStochastic T,
    fun P₀ _ P₁ _ a b ha hb hab ↦
      huniv.2 (Set.mem_univ P₀) (Set.mem_univ P₁) ha hb hab⟩

end Papers.arxiv_2306_10287
