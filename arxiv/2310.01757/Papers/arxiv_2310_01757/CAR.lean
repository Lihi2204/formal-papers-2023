module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Montoison, Dominique Orban, Michael
   A. Saunders, "MinAres: An Iterative Solver for Symmetric Linear Systems",
   arXiv:2310.01757, https://arxiv.org/abs/2310.01757, DOI: https://doi.org/10.1137/23m1605454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01757.ConjugateFamilies

import Mathlib.Algebra.Order.Star.Real

/-!
# Explicit Conjugate $A$-Residuals (`cAr`) Iteration and Krylov Optimality

Formalizes the explicit Conjugate $A$-Residuals (`cAr`) algorithm (Algorithm 6.3), its
auxiliary matrix-vector product invariants (Lemma 6.2 parts (b)–(e)), its exact
equivalence to the $s = 3$ power-weighted conjugate direction iteration `Matrix.conjDirIter A b 3`,
the residual identity $r_k = b - A x_k$, and the Krylov-subspace optimality and uniqueness of the
`cAr` iterates for minimizing the $A$-residual norm $\|A (b - A y)\|$ over $\mathcal{K}_k(A, b)$.

## Main declarations

- Explicit `cAr` state, scalars, and step (Algorithm 6.3): `Papers.arxiv_2310_01757.CArState`,
  `Papers.arxiv_2310_01757.carStateRho`, `Papers.arxiv_2310_01757.carStateAlpha`,
  `Papers.arxiv_2310_01757.carInit`, `Papers.arxiv_2310_01757.carStep`,
  `Papers.arxiv_2310_01757.carIter`, `Papers.arxiv_2310_01757.carX`,
  `Papers.arxiv_2310_01757.carR`, `Papers.arxiv_2310_01757.carP`,
  `Papers.arxiv_2310_01757.carS`, `Papers.arxiv_2310_01757.carQ`,
  `Papers.arxiv_2310_01757.carT`, `Papers.arxiv_2310_01757.carU`,
  `Papers.arxiv_2310_01757.carRho`, `Papers.arxiv_2310_01757.carAlpha`,
  `Papers.arxiv_2310_01757.carBeta`.
- Auxiliary invariants (Lemma 6.2 parts (b)–(e)) and power identities:
  `Papers.arxiv_2310_01757.carIter_aux_eq`, `Papers.arxiv_2310_01757.carS_eq_apply_carR`,
  `Papers.arxiv_2310_01757.carQ_eq_apply_carP`, `Papers.arxiv_2310_01757.carT_eq_apply_carS`,
  `Papers.arxiv_2310_01757.carU_eq_apply_carQ`,
  `Papers.arxiv_2310_01757.carRho_eq_inner_pow_three`,
  `Papers.arxiv_2310_01757.norm_sq_carU_eq_inner_pow_four`.
- Equivalence to `conjDirIter A b 3`, residual invariant, and Krylov optimality:
  `Papers.arxiv_2310_01757.carIter_eq_conjDirIter`,
  `Papers.arxiv_2310_01757.carR_eq_sub_apply_carX`,
  `Papers.arxiv_2310_01757.carX_isMinOn_norm_A_residual`,
  `Papers.arxiv_2310_01757.carX_eq_of_isMinOn_norm_A_residual`.

## Source correspondence

- `minares.tex` (`arXiv:2310.01757`, Section 6):
  - Algorithm 6.3: `CArState`, `carStateRho`, `carStateAlpha`, `carInit`, `carStep`, `carIter`,
    `carX`, `carR`, `carP`, `carS`, `carQ`, `carT`, `carU`, `carRho`, `carAlpha`, `carBeta`,
    `carIter_eq_conjDirIter`, `carR_eq_sub_apply_carX`, `carX_isMinOn_norm_A_residual`,
    `carX_eq_of_isMinOn_norm_A_residual`.
  - Lemma 6.2 parts (b)–(e) (part (a) bridges `cAr` and `MinAres` in
    `MinAresEquiv.lean`): `carIter_aux_eq`, `carS_eq_apply_carR`, `carQ_eq_apply_carP`,
    `carT_eq_apply_carS`, `carU_eq_apply_carQ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix PaperLib.Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Local Matrix and Norm Helpers -/

section Helpers

private lemma isSymm_of_posDef {I : Type*} {A : Matrix I I ℝ} (hA : A.PosDef) : A.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian

private lemma norm_le_of_sq_le {I : Type*} [Fintype I] {u v : EuclideanSpace ℝ I}
    (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  nlinarith [norm_nonneg u, norm_nonneg v]

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_mul_apply (A B : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_pow_succ_apply (A : Matrix I I ℝ) (m : ℕ) (v : EuclideanSpace ℝ I) :
    (A ^ (m + 1)).toEuclideanLin v = A.toEuclideanLin ((A ^ m).toEuclideanLin v) := by
  rw [pow_succ', toEuclideanLin_mul_apply]

private lemma toEuclideanLin_pow_two_apply (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 2).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin v) := by
  rw [sq, toEuclideanLin_mul_apply]

private lemma toEuclideanLin_pow_three_apply (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 3).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin v)) := by
  rw [toEuclideanLin_pow_succ_apply, toEuclideanLin_pow_two_apply]

private lemma toEuclideanLin_pow_four_apply (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 4).toEuclideanLin v =
      A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin v))) := by
  rw [toEuclideanLin_pow_succ_apply, toEuclideanLin_pow_three_apply]

private lemma inner_toEuclideanLin_symm {A : Matrix I I ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

end Helpers

/-! ### 2. Explicit `cAr` Algorithm State and Iteration (Algorithm 6.3) -/

section CArAlgorithm

/-- Full seven-vector iteration state `(x, r, p, s, q, t, u)` of the Conjugate $A$-Residuals
(`cAr`) method on `EuclideanSpace ℝ I`. -/
@[ext]
structure CArState (I : Type*) where
  /-- Current iterate $x_k$. -/
  x : EuclideanSpace ℝ I
  /-- Current residual $r_k = b - A x_k$. -/
  r : EuclideanSpace ℝ I
  /-- Current $A^4$-conjugate search direction $p_k$. -/
  p : EuclideanSpace ℝ I
  /-- Current $A$-residual $s_k = A r_k$. -/
  s : EuclideanSpace ℝ I
  /-- Current $A$-transformed direction $q_k = A p_k$. -/
  q : EuclideanSpace ℝ I
  /-- Current $A^2$-residual $t_k = A s_k = A^2 r_k$. -/
  t : EuclideanSpace ℝ I
  /-- Current $A^2$-transformed direction $u_k = A q_k = A^2 p_k$. -/
  u : EuclideanSpace ℝ I

variable {I : Type*} [Fintype I]

/-- Scalar $\rho = \langle s, t \rangle$ of a `CArState`. -/
def carStateRho (st : CArState I) : ℝ := ⟪st.s, st.t⟫_ℝ

/-- Definitional expansion of `carStateRho`. -/
theorem carStateRho_def (st : CArState I) : carStateRho st = ⟪st.s, st.t⟫_ℝ := by rfl

/-- Step size $\alpha = \rho / \|u\|^2$ of a `CArState` (totalized to `0` when $u = 0$). -/
def carStateAlpha (st : CArState I) : ℝ := carStateRho st / ‖st.u‖ ^ 2

/-- Definitional expansion of `carStateAlpha`. -/
theorem carStateAlpha_def (st : CArState I) :
    carStateAlpha st = carStateRho st / ‖st.u‖ ^ 2 := by rfl

variable [DecidableEq I]

/-- Initial `cAr` state from $x_0 = 0$: $r_0 = p_0 = b$, $s_0 = q_0 = A b$, and
$t_0 = u_0 = A (A b)$. -/
def carInit (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : CArState I :=
  let s₀ := A.toEuclideanLin b
  let t₀ := A.toEuclideanLin s₀
  ⟨0, b, b, s₀, s₀, t₀, t₀⟩

/-- Definitional expansion of `carInit`. -/
theorem carInit_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carInit A b =
      ⟨0, b, b, A.toEuclideanLin b, A.toEuclideanLin b,
        A.toEuclideanLin (A.toEuclideanLin b), A.toEuclideanLin (A.toEuclideanLin b)⟩ := by rfl

@[simp, grind =] theorem carInit_x (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (carInit A b).x = 0 := by rfl
@[simp, grind =] theorem carInit_r (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (carInit A b).r = b := by rfl
@[simp, grind =] theorem carInit_p (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (carInit A b).p = b := by rfl
@[simp, grind =] theorem carInit_s (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (carInit A b).s = A.toEuclideanLin b := by rfl
@[simp, grind =] theorem carInit_q (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (carInit A b).q = A.toEuclideanLin b := by rfl
@[simp, grind =] theorem carInit_t (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (carInit A b).t = A.toEuclideanLin (A.toEuclideanLin b) := by rfl
@[simp, grind =] theorem carInit_u (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (carInit A b).u = A.toEuclideanLin (A.toEuclideanLin b) := by rfl

/-- One iteration of the Conjugate $A$-Residuals (`cAr`) method (Algorithm 6.3), requiring a
single matrix-vector product $t' = A s'$. -/
def carStep (A : Matrix I I ℝ) (st : CArState I) : CArState I :=
  let α := carStateAlpha st
  let x' := st.x + α • st.p
  let r' := st.r - α • st.q
  let s' := st.s - α • st.u
  let t' := A.toEuclideanLin s'
  let β := ⟪s', t'⟫_ℝ / carStateRho st
  ⟨x', r', r' + β • st.p, s', s' + β • st.q, t', t' + β • st.u⟩

/-- Definitional expansion of `carStep`. -/
theorem carStep_def (A : Matrix I I ℝ) (st : CArState I) :
    carStep A st =
      let α := carStateAlpha st
      let x' := st.x + α • st.p
      let r' := st.r - α • st.q
      let s' := st.s - α • st.u
      let t' := A.toEuclideanLin s'
      let β := ⟪s', t'⟫_ℝ / carStateRho st
      ⟨x', r', r' + β • st.p, s', s' + β • st.q, t', t' + β • st.u⟩ := by rfl

@[simp, grind =] theorem carStep_x (A : Matrix I I ℝ) (st : CArState I) :
    (carStep A st).x = st.x + carStateAlpha st • st.p := by rfl
@[simp, grind =] theorem carStep_r (A : Matrix I I ℝ) (st : CArState I) :
    (carStep A st).r = st.r - carStateAlpha st • st.q := by rfl
@[simp, grind =] theorem carStep_s (A : Matrix I I ℝ) (st : CArState I) :
    (carStep A st).s = st.s - carStateAlpha st • st.u := by rfl
@[simp, grind =] theorem carStep_t (A : Matrix I I ℝ) (st : CArState I) :
    (carStep A st).t = A.toEuclideanLin (st.s - carStateAlpha st • st.u) := by rfl
@[simp, grind =] theorem carStep_p (A : Matrix I I ℝ) (st : CArState I) :
    (carStep A st).p =
      (carStep A st).r + (carStateRho (carStep A st) / carStateRho st) • st.p := by rfl
@[simp, grind =] theorem carStep_q (A : Matrix I I ℝ) (st : CArState I) :
    (carStep A st).q =
      (carStep A st).s + (carStateRho (carStep A st) / carStateRho st) • st.q := by rfl
@[simp, grind =] theorem carStep_u (A : Matrix I I ℝ) (st : CArState I) :
    (carStep A st).u =
      (carStep A st).t + (carStateRho (carStep A st) / carStateRho st) • st.u := by rfl

/-- The `k`-th state of the `cAr` iteration starting from `carInit A b`. -/
def carIter (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : CArState I :=
  (carStep A)^[k] (carInit A b)

/-- Definitional expansion of `carIter`. -/
theorem carIter_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carIter A b k = (carStep A)^[k] (carInit A b) := by rfl

@[simp, grind =] theorem carIter_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carIter A b 0 = carInit A b := by rfl

/-- Step recurrence for `carIter`. -/
theorem carIter_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carIter A b (k + 1) = carStep A (carIter A b k) := by
  rw [carIter_def, carIter_def, Function.iterate_succ_apply']

/-- The `k`-th `cAr` iterate $x_k$. -/
def carX (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (carIter A b k).x
/-- The `k`-th `cAr` residual $r_k$. -/
def carR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (carIter A b k).r
/-- The `k`-th `cAr` search direction $p_k$. -/
def carP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (carIter A b k).p
/-- The `k`-th `cAr` $A$-residual $s_k$. -/
def carS (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (carIter A b k).s
/-- The `k`-th `cAr` transformed search direction $q_k$. -/
def carQ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (carIter A b k).q
/-- The `k`-th `cAr` $A^2$-residual $t_k$. -/
def carT (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (carIter A b k).t
/-- The `k`-th `cAr` $A^2$-transformed search direction $u_k$. -/
def carU (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (carIter A b k).u
/-- The `k`-th `cAr` scalar $\rho_k = \langle s_k, t_k \rangle$. -/
def carRho (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  carStateRho (carIter A b k)
/-- The `k`-th `cAr` step size $\alpha_k = \rho_k / \|u_k\|^2$. -/
def carAlpha (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  carStateAlpha (carIter A b k)
/-- The `k`-th `cAr` conjugation scalar $\beta_k = \rho_{k+1} / \rho_k$. -/
def carBeta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  carRho A b (k + 1) / carRho A b k

/-- Definitional expansion of `carX`. -/
theorem carX_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carX A b k = (carIter A b k).x := by rfl
/-- Definitional expansion of `carR`. -/
theorem carR_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carR A b k = (carIter A b k).r := by rfl
/-- Definitional expansion of `carP`. -/
theorem carP_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carP A b k = (carIter A b k).p := by rfl
/-- Definitional expansion of `carS`. -/
theorem carS_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carS A b k = (carIter A b k).s := by rfl
/-- Definitional expansion of `carQ`. -/
theorem carQ_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carQ A b k = (carIter A b k).q := by rfl
/-- Definitional expansion of `carT`. -/
theorem carT_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carT A b k = (carIter A b k).t := by rfl
/-- Definitional expansion of `carU`. -/
theorem carU_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carU A b k = (carIter A b k).u := by rfl
/-- Definitional expansion of `carRho`. -/
theorem carRho_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carRho A b k = ⟪carS A b k, carT A b k⟫_ℝ := by rfl
/-- Definitional expansion of `carAlpha`. -/
theorem carAlpha_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carAlpha A b k = carRho A b k / ‖carU A b k‖ ^ 2 := by rfl
/-- Definitional expansion of `carBeta`. -/
theorem carBeta_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carBeta A b k = carRho A b (k + 1) / carRho A b k := by rfl

@[simp, grind =] theorem carX_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carX A b 0 = 0 := by rfl
@[simp, grind =] theorem carR_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carR A b 0 = b := by rfl
@[simp, grind =] theorem carP_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carP A b 0 = b := by rfl
@[simp, grind =] theorem carS_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carS A b 0 = A.toEuclideanLin b := by rfl
@[simp, grind =] theorem carQ_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carQ A b 0 = A.toEuclideanLin b := by rfl
@[simp, grind =] theorem carT_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carT A b 0 = A.toEuclideanLin (A.toEuclideanLin b) := by rfl
@[simp, grind =] theorem carU_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carU A b 0 = A.toEuclideanLin (A.toEuclideanLin b) := by rfl

@[simp, grind =] theorem carX_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carX A b (k + 1) = carX A b k + carAlpha A b k • carP A b k := by
  rw [carX_def, carIter_succ, carStep_x]; rfl
@[simp, grind =] theorem carR_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carR A b (k + 1) = carR A b k - carAlpha A b k • carQ A b k := by
  rw [carR_def, carIter_succ, carStep_r]; rfl
@[simp, grind =] theorem carS_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carS A b (k + 1) = carS A b k - carAlpha A b k • carU A b k := by
  rw [carS_def, carIter_succ, carStep_s]; rfl
@[simp, grind =] theorem carT_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carT A b (k + 1) = A.toEuclideanLin (carS A b (k + 1)) := by
  rw [carT_def, carS_def, carIter_succ, carStep_t, carStep_s]
@[simp, grind =] theorem carP_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carP A b (k + 1) = carR A b (k + 1) + carBeta A b k • carP A b k := by
  change (carIter A b (k + 1)).p =
    (carIter A b (k + 1)).r +
      (carStateRho (carIter A b (k + 1)) / carStateRho (carIter A b k)) • (carIter A b k).p
  rw [carIter_succ, carStep_p]
@[simp, grind =] theorem carQ_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carQ A b (k + 1) = carS A b (k + 1) + carBeta A b k • carQ A b k := by
  change (carIter A b (k + 1)).q =
    (carIter A b (k + 1)).s +
      (carStateRho (carIter A b (k + 1)) / carStateRho (carIter A b k)) • (carIter A b k).q
  rw [carIter_succ, carStep_q]
@[simp, grind =] theorem carU_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carU A b (k + 1) = carT A b (k + 1) + carBeta A b k • carU A b k := by
  change (carIter A b (k + 1)).u =
    (carIter A b (k + 1)).t +
      (carStateRho (carIter A b (k + 1)) / carStateRho (carIter A b k)) • (carIter A b k).u
  rw [carIter_succ, carStep_u]

end CArAlgorithm

/-! ### 3. Auxiliary Invariants (Lemma 6.2) and Equivalence to `conjDirIter` -/

section CArBridge
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Auxiliary vector invariants of the `cAr` iteration (Lemma 6.2 parts (b)–(e)):
for every matrix `A`, right-hand side `b`, and step index `k`, $s_k = A r_k$, $q_k = A p_k$,
$t_k = A s_k$, and $u_k = A q_k$. -/
theorem carIter_aux_eq (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carS A b k = A.toEuclideanLin (carR A b k) ∧
    carQ A b k = A.toEuclideanLin (carP A b k) ∧
    carT A b k = A.toEuclideanLin (carS A b k) ∧
    carU A b k = A.toEuclideanLin (carQ A b k) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hs, hq, -, hu⟩
    have hs' : carS A b (k + 1) = A.toEuclideanLin (carR A b (k + 1)) := by
      rw [carS_succ, carR_succ, map_sub, map_smul, hs, hu]
    have ht' : carT A b (k + 1) = A.toEuclideanLin (carS A b (k + 1)) := carT_succ A b k
    have hq' : carQ A b (k + 1) = A.toEuclideanLin (carP A b (k + 1)) := by
      rw [carQ_succ, carP_succ, map_add, map_smul, hs', hq]
    have hu' : carU A b (k + 1) = A.toEuclideanLin (carQ A b (k + 1)) := by
      rw [carU_succ, carQ_succ, map_add, map_smul, ht', hu]
    exact ⟨hs', hq', ht', hu'⟩

/-- Invariant $s_k = A r_k$ along the `cAr` iteration (Lemma 6.2(b)). -/
theorem carS_eq_apply_carR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carS A b k = A.toEuclideanLin (carR A b k) := (carIter_aux_eq A b k).1

/-- Invariant $q_k = A p_k$ along the `cAr` iteration (Lemma 6.2(c)). -/
theorem carQ_eq_apply_carP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carQ A b k = A.toEuclideanLin (carP A b k) := (carIter_aux_eq A b k).2.1

/-- Invariant $t_k = A s_k$ along the `cAr` iteration (Lemma 6.2(d)). -/
theorem carT_eq_apply_carS (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carT A b k = A.toEuclideanLin (carS A b k) := (carIter_aux_eq A b k).2.2.1

/-- Invariant $u_k = A q_k$ along the `cAr` iteration (Lemma 6.2(e)). -/
theorem carU_eq_apply_carQ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    carU A b k = A.toEuclideanLin (carQ A b k) := (carIter_aux_eq A b k).2.2.2

/-- Power-weighted residual energy identity $\rho_k = \langle r_k, A^3 r_k \rangle$ for
symmetric `A`. -/
theorem carRho_eq_inner_pow_three {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    carRho A b k = ⟪carR A b k, (A ^ 3).toEuclideanLin (carR A b k)⟫_ℝ := by
  rw [carRho_def, carT_eq_apply_carS, carS_eq_apply_carR, ← inner_toEuclideanLin_symm hA,
    toEuclideanLin_pow_three_apply]

/-- Squared-norm identity $\|u_k\|^2 = \langle p_k, A^4 p_k \rangle$ for symmetric `A`. -/
theorem norm_sq_carU_eq_inner_pow_four {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    ‖carU A b k‖ ^ 2 = ⟪carP A b k, (A ^ 4).toEuclideanLin (carP A b k)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, carU_eq_apply_carQ, carQ_eq_apply_carP,
    ← inner_toEuclideanLin_symm hA, ← inner_toEuclideanLin_symm hA, toEuclideanLin_pow_four_apply]

private lemma carIter_eq_conjDirIter_state {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    carX A b k = conjDirX A b 3 k ∧
    carR A b k = conjDirR A b 3 k ∧
    carP A b k = conjDirP A b 3 k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hx, hr, hp⟩
    have hrho : carRho A b k = conjDirStepRho A b 3 k := by
      rw [carRho_eq_inner_pow_three hA, hr, conjDirStepRho_def, conjDirRho_def, conjDirR_def]
    have hα : carAlpha A b k = conjDirStepAlpha A b 3 k := by
      rw [carAlpha_def, hrho, norm_sq_carU_eq_inner_pow_four hA, hp, conjDirStepAlpha_def,
        conjDirAlpha_def, conjDirStepRho_def, conjDirP_def]
    have hx' : carX A b (k + 1) = conjDirX A b 3 (k + 1) := by
      rw [carX_succ, conjDirX_succ, hx, hα, hp]
    have hr' : carR A b (k + 1) = conjDirR A b 3 (k + 1) := by
      rw [carR_succ, conjDirR_succ, hr, hα, carQ_eq_apply_carP, hp]
    have hrho' : carRho A b (k + 1) = conjDirStepRho A b 3 (k + 1) := by
      rw [carRho_eq_inner_pow_three hA, hr', conjDirStepRho_def, conjDirRho_def, conjDirR_def]
    have hβ : carBeta A b k = conjDirStepBeta A b 3 k := by
      rw [carBeta_def, hrho', hrho, conjDirStepBeta_def, conjDirBeta_def,
        conjDirStepRho_def, conjDirStepRho_def]
    exact ⟨hx', hr', by rw [carP_succ, conjDirP_succ, hr', hβ, hp]⟩

/-- Exact equivalence between the explicit `cAr` iteration and the $s = 3$ power-weighted
conjugate direction iteration for every real symmetric matrix `A`. -/
theorem carIter_eq_conjDirIter {A : Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I)
    (k : ℕ) :
    carX A b k = conjDirX A b 3 k ∧
    carR A b k = conjDirR A b 3 k ∧
    carP A b k = conjDirP A b 3 k ∧
    carRho A b k = conjDirStepRho A b 3 k ∧
    carAlpha A b k = conjDirStepAlpha A b 3 k ∧
    carBeta A b k = conjDirStepBeta A b 3 k := by
  have hst := carIter_eq_conjDirIter_state hA b k
  have hst' := carIter_eq_conjDirIter_state hA b (k + 1)
  have hrho : carRho A b k = conjDirStepRho A b 3 k := by
    rw [carRho_eq_inner_pow_three hA, hst.2.1, conjDirStepRho_def, conjDirRho_def, conjDirR_def]
  have hrho' : carRho A b (k + 1) = conjDirStepRho A b 3 (k + 1) := by
    rw [carRho_eq_inner_pow_three hA, hst'.2.1, conjDirStepRho_def, conjDirRho_def, conjDirR_def]
  have hα : carAlpha A b k = conjDirStepAlpha A b 3 k := by
    rw [carAlpha_def, hrho, norm_sq_carU_eq_inner_pow_four hA, hst.2.2, conjDirStepAlpha_def,
      conjDirAlpha_def, conjDirStepRho_def, conjDirP_def]
  have hβ : carBeta A b k = conjDirStepBeta A b 3 k := by
    rw [carBeta_def, hrho', hrho, conjDirStepBeta_def, conjDirBeta_def,
      conjDirStepRho_def, conjDirStepRho_def]
  exact ⟨hst.1, hst.2.1, hst.2.2, hrho, hα, hβ⟩

/-- Residual invariant $r_k = b - A x_k$ along the `cAr` iteration for symmetric `A`. -/
theorem carR_eq_sub_apply_carX {A : Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I)
    (k : ℕ) :
    carR A b k = b - A.toEuclideanLin (carX A b k) := by
  have h := carIter_eq_conjDirIter hA b k
  rw [h.2.1, h.1, conjDirR_def, conjDirX_def, conjDirIter_r_eq]

private lemma norm_A_residual_le_iff_powQuadObj_three_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b x y : EuclideanSpace ℝ I) :
    ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤ ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖ ↔
      powQuadObj A b 3 x ≤ powQuadObj A b 3 y := by
  have hx :=
    (carQuadObj_eq_half_sq_norm_A_residual A b x).symm.trans (carQuadObj_eq_powQuadObj hA b x)
  have hy :=
    (carQuadObj_eq_half_sq_norm_A_residual A b y).symm.trans (carQuadObj_eq_powQuadObj hA b y)
  refine ⟨fun h ↦ ?_, fun h ↦ norm_le_of_sq_le (by linarith)⟩
  have hsq : ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ^ 2 ≤
      ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖ ^ 2 := by
    nlinarith [norm_nonneg (A.toEuclideanLin (b - A.toEuclideanLin x))]
  linarith

/-- Krylov-subspace optimality of `cAr`: for positive-definite `A` and every `k`, the iterate
`carX A b k` belongs to $\mathcal{K}_k(A, b)$ and minimizes the $A$-residual norm
$\|A (b - A y)\|$ over $y \in \mathcal{K}_k(A, b)$. -/
theorem carX_isMinOn_norm_A_residual {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (k : ℕ) :
    carX A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
      ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
        ‖A.toEuclideanLin (b - A.toEuclideanLin (carX A b k))‖ ≤
          ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖ := by
  have hsym := isSymm_of_posDef hA
  have hx := (carIter_eq_conjDirIter hsym b k).1
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [hx, conjDirX_def]; exact conjDirIter_x_mem_krylovSubspace A b 3 k
  · rw [norm_A_residual_le_iff_powQuadObj_three_le hsym, hx, conjDirX_def]
    exact conjDirIter_isMinOn_krylovSubspace hA b 3 k y hy

/-- Uniqueness of the `cAr` Krylov-subspace minimizer: for positive-definite `A`, any
$x \in \mathcal{K}_k(A, b)$ minimizing $\|A (b - A y)\|$ over $\mathcal{K}_k(A, b)$ equals
`carX A b k`. -/
theorem carX_eq_of_isMinOn_norm_A_residual {A : Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (k : ℕ) {x : EuclideanSpace ℝ I}
    (hx : x ∈ Module.End.krylovSubspace A.toEuclideanLin b k)
    (hmin : ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
      ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤ ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖) :
    x = carX A b k := by
  have hsym := isSymm_of_posDef hA
  rw [(carIter_eq_conjDirIter hsym b k).1, conjDirX_def]
  exact conjDirIter_eq_of_isMinOn_krylovSubspace hA b 3 k hx
    (fun y hy ↦ (norm_A_residual_le_iff_powQuadObj_three_le hsym b x y).mp (hmin y hy))

end CArBridge

end Papers.arxiv_2310_01757
