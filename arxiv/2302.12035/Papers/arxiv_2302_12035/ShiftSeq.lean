module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_12035.Basic
public import Papers.arxiv_2302_12035.Cholesky

/-!
# Shifted Moment Sequences, Pre-Classical Inheritance, and the Structure Matrix `Φ_n`

This module formalizes shifted and iterated shifted moment sequences `σ` and `σ^{(k)}`,
their moment functionals `φ^k u` and Hankel matrices `G_n^{(k)}`, inheritance of the second-order
moment recurrence and pre-classical character, and the `(n + 3) × (n + 1)` polynomial-multiplication
matrix `Φ_n` connecting `G_n^{(1)}` and `G_n`.

## Main declarations

* `OrthogonalPolynomial.shiftSeq`, `OrthogonalPolynomial.iterShiftSeq`,
  `OrthogonalPolynomial.momentFunctional_shiftSeq`,
  `OrthogonalPolynomial.momentFunctional_iterShiftSeq`,
  `OrthogonalPolynomial.hankelMat_shiftSeq_apply`,
  `OrthogonalPolynomial.hankelMat_iterShiftSeq_apply`,
  `OrthogonalPolynomial.hankelMat_succ_eq_borderSymm`:
  shifted and iterated shifted moment sequences, corresponding left-multiplied moment functionals,
  and Hankel matrix entries/bordering.
* `OrthogonalPolynomial.satisfiesMomentRecurrence_shiftSeq`,
  `OrthogonalPolynomial.shiftSeq_eq_neg_recurrence`,
  `OrthogonalPolynomial.isPreClassicalSeq_shiftSeq`,
  `OrthogonalPolynomial.satisfiesMomentRecurrence_iterShiftSeq`,
  `OrthogonalPolynomial.isPreClassicalSeq_iterShiftSeq`,
  `OrthogonalPolynomial.not_isPreClassicalSeq_shiftSeq_diracSeq`,
  `OrthogonalPolynomial.isPreClassicalSeq_shiftSeq_chebyshevUSeq`:
  recurrence inheritance, negated recurrence expression for `σ_n`, pre-classicality under
  `σ_0 ≠ 0`, Chebyshev witness, and Dirac counterexample.
* `OrthogonalPolynomial.matrixPhi`, `OrthogonalPolynomial.matrixPhi_zero`,
  `OrthogonalPolynomial.matrixPhi_succ`, `OrthogonalPolynomial.vecToPoly_matrixPhi_mulVec`,
  `OrthogonalPolynomial.hankelMat_shiftSeq_mulVec_snoc_snoc`,
  `OrthogonalPolynomial.hankelMat_shiftSeq_mulVec_of_two_le`:
  the banded `(n + 3) × (n + 1)` matrix `Φ_n`, its recursive block structure, polynomial
  multiplication under `vecToPoly`, and the Hankel identity `G_n^{(1)} [v; 0; 0] = G_n Φ_{n-2} v`.

## Source correspondence

Corresponds to parts of Section 5 of
`main.tex`:
* Subsection `\label{characterizations}` (Hahn-type characterization, lines 937–956):
  `shiftSeq`, `momentFunctional_shiftSeq`, `hankelMat_shiftSeq_apply`,
  `hankelMat_succ_eq_borderSymm`.
* Theorem `\label{th:sigmapreclassical}` and `\label{eq:sigmas}` (lines 958–986):
  `satisfiesMomentRecurrence_shiftSeq`, `shiftSeq_eq_neg_recurrence`, `isPreClassicalSeq_shiftSeq`,
  `not_isPreClassicalSeq_shiftSeq_diracSeq`, `isPreClassicalSeq_shiftSeq_chebyshevUSeq`.
* Iterated shifted sequences and Hankel matrices (`\label{def:Gn2}`, lines 1280–1370):
  `iterShiftSeq`, `momentFunctional_iterShiftSeq`,
  `hankelMat_iterShiftSeq_apply`, `satisfiesMomentRecurrence_iterShiftSeq`,
  `isPreClassicalSeq_iterShiftSeq`.
* Subsection `First structure relation`, and Lemma `\label{eq:GPhi}`
  (lines 1388–1499): `matrixPhi`, `matrixPhi_zero`, `matrixPhi_succ`, `vecToPoly_matrixPhi_mulVec`,
  `hankelMat_shiftSeq_mulVec_snoc_snoc`, `hankelMat_shiftSeq_mulVec_of_two_le`.

## Formalization Notes

* In Theorem `\label{th:sigmapreclassical}` (line 958), concluding that the shifted sequence
  `σ_n = a * μ_{n+2} + b * μ_{n+1} + c * μ_n` is pre-classical when `μ` is pre-classical requires
  the normalization condition `σ_0 ≠ 0` from Definition `\label{def:classical sequence}` (which
  holds automatically when `μ` is classical, but need not hold for general pre-classical `μ`). For
  the pre-classical Dirac delta sequence `diracSeq` (`a = 0`, `b = 1`, `c = 0`, `d = 1`, `e = 0`),
  `shiftSeq 0 1 0 diracSeq` is identically zero and therefore not pre-classical
  (`not_isPreClassicalSeq_shiftSeq_diracSeq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_12035

open PaperLib Polynomial
open scoped Matrix

namespace OrthogonalPolynomial

/-! ### 1. Shifted and Iterated Shifted Moment Sequences -/

/-- The shifted moment sequence `σ_n = a * μ_{n+2} + b * μ_{n+1} + c * μ_n` attached to real
parameters `a, b, c` and a sequence `μ : ℕ → ℝ`. -/
def shiftSeq (a b c : ℝ) (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  a * μ (n + 2) + b * μ (n + 1) + c * μ n

theorem shiftSeq_def (a b c : ℝ) (μ : ℕ → ℝ) :
    shiftSeq a b c μ = fun n ↦ a * μ (n + 2) + b * μ (n + 1) + c * μ n := rfl

@[simp, grind =]
theorem shiftSeq_apply (a b c : ℝ) (μ : ℕ → ℝ) (n : ℕ) :
    shiftSeq a b c μ n = a * μ (n + 2) + b * μ (n + 1) + c * μ n := rfl

/-- The `k`-th iterated shifted moment sequence `σ^{(k)}` defined recursively by
`σ^{(0)} = μ` and `σ^{(k+1)} = shiftSeq a b c σ^{(k)}`. -/
def iterShiftSeq (a b c : ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, μ => μ
  | k + 1, μ => shiftSeq a b c (iterShiftSeq a b c k μ)

theorem iterShiftSeq_def (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ) :
    iterShiftSeq a b c k μ = match k with
      | 0 => μ
      | m + 1 => shiftSeq a b c (iterShiftSeq a b c m μ) :=
  match k with | 0 => rfl | _ + 1 => rfl

@[simp, grind =]
theorem iterShiftSeq_zero (a b c : ℝ) (μ : ℕ → ℝ) :
    iterShiftSeq a b c 0 μ = μ := rfl

@[simp, grind =]
theorem iterShiftSeq_succ (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ) :
    iterShiftSeq a b c (k + 1) μ = shiftSeq a b c (iterShiftSeq a b c k μ) := rfl

/-- One step of `iterShiftSeq` equals `shiftSeq`. -/
theorem iterShiftSeq_one (a b c : ℝ) (μ : ℕ → ℝ) :
    iterShiftSeq a b c 1 μ = shiftSeq a b c μ := rfl

/-- Pointwise evaluation of `iterShiftSeq a b c (k + 1) μ`. -/
theorem iterShiftSeq_succ_apply (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ) (n : ℕ) :
    iterShiftSeq a b c (k + 1) μ n =
      a * iterShiftSeq a b c k μ (n + 2) + b * iterShiftSeq a b c k μ (n + 1) +
        c * iterShiftSeq a b c k μ n := rfl

/-- Pointwise evaluation of `iterShiftSeq` at `k = 0`. -/
theorem iterShiftSeq_zero_apply (a b c : ℝ) (μ : ℕ → ℝ) (n : ℕ) :
    iterShiftSeq a b c 0 μ n = μ n := rfl

/-- `iterShiftSeq a b c k` equals `k`-fold iteration of `shiftSeq a b c`. -/
theorem iterShiftSeq_eq_iterate (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ) :
    iterShiftSeq a b c k μ = (shiftSeq a b c)^[k] μ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterShiftSeq_succ, Function.iterate_succ_apply', ih]

/-- Composition law
`iterShiftSeq a b c (k + m) μ = iterShiftSeq a b c k (iterShiftSeq a b c m μ)`. -/
theorem iterShiftSeq_add (a b c : ℝ) (k m : ℕ) (μ : ℕ → ℝ) :
    iterShiftSeq a b c (k + m) μ = iterShiftSeq a b c k (iterShiftSeq a b c m μ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, iterShiftSeq_succ, ih, iterShiftSeq_succ]

/-- Shifting the input sequence at step `0`:
`iterShiftSeq a b c (k + 1) μ = iterShiftSeq a b c k (shiftSeq a b c μ)`. -/
theorem iterShiftSeq_succ_right (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ) :
    iterShiftSeq a b c (k + 1) μ = iterShiftSeq a b c k (shiftSeq a b c μ) := by
  simpa [iterShiftSeq_one] using iterShiftSeq_add a b c k 1 μ

/-- The moment functional of `shiftSeq a b c μ` is left multiplication of
`Polynomial.momentFunctional μ` by `C a * X ^ 2 + C b * X + C c`. -/
theorem momentFunctional_shiftSeq (a b c : ℝ) (μ : ℕ → ℝ) :
    Polynomial.momentFunctional (shiftSeq a b c μ) =
      mulLeft (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
        (Polynomial.momentFunctional μ) := by
  rw [Polynomial.linearMap_ext_X_pow]
  intro n
  rw [Polynomial.momentFunctional_X_pow, shiftSeq_apply, mulLeft_apply]
  have hpoly :
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) *
          Polynomial.X ^ n =
        a • (Polynomial.X ^ (n + 2) : ℝ[X]) + b • (Polynomial.X ^ (n + 1) : ℝ[X]) +
          c • (Polynomial.X ^ n : ℝ[X]) := by
    simp only [Polynomial.smul_eq_C_mul]
    ring
  rw [hpoly, map_add, map_add, map_smul, map_smul, map_smul,
    Polynomial.momentFunctional_X_pow, Polynomial.momentFunctional_X_pow,
    Polynomial.momentFunctional_X_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- The moment functional of `iterShiftSeq a b c k μ` is left multiplication of
`Polynomial.momentFunctional μ` by `(C a * X ^ 2 + C b * X + C c) ^ k`. -/
theorem momentFunctional_iterShiftSeq (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ) :
    Polynomial.momentFunctional (iterShiftSeq a b c k μ) =
      mulLeft
        ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ k)
        (Polynomial.momentFunctional μ) := by
  induction k with
  | zero => simp [pow_zero, mulLeft_one]
  | succ k ih =>
    rw [iterShiftSeq_succ, momentFunctional_shiftSeq, ih, ← mulLeft_mul, ← pow_succ']

/-- Entry `(i, j)` of the Hankel matrix `G_n^{(1)}` associated with `shiftSeq a b c μ`. -/
theorem hankelMat_shiftSeq_apply (a b c : ℝ) (μ : ℕ → ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    hankelMat (shiftSeq a b c μ) n i j =
      a * μ ((i : ℕ) + (j : ℕ) + 2) + b * μ ((i : ℕ) + (j : ℕ) + 1) +
        c * μ ((i : ℕ) + (j : ℕ)) := by
  rw [hankelMat_apply, shiftSeq_apply]

/-- Entry `(i, j)` of the Hankel matrix `G_n^{(k)}` associated with `iterShiftSeq a b c k μ`. -/
theorem hankelMat_iterShiftSeq_apply (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ) (n : ℕ)
    (i j : Fin (n + 1)) :
    hankelMat (iterShiftSeq a b c k μ) n i j = iterShiftSeq a b c k μ ((i : ℕ) + (j : ℕ)) :=
  hankelMat_apply (iterShiftSeq a b c k μ) n i j

/-- Entry `(i, j)` of `G_n^{(k)}` expressed via left multiplication by `φ^k` on the moment
functional of `μ`. -/
theorem hankelMat_iterShiftSeq_apply_eq_momentFunctional (a b c : ℝ) (k : ℕ) (μ : ℕ → ℝ)
    (n : ℕ) (i j : Fin (n + 1)) :
    hankelMat (iterShiftSeq a b c k μ) n i j =
      Polynomial.momentFunctional μ
        ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ k *
          Polynomial.X ^ ((i : ℕ) + (j : ℕ))) := by
  rw [hankelMat_apply, ← Polynomial.momentFunctional_X_pow (iterShiftSeq a b c k μ),
    momentFunctional_iterShiftSeq, mulLeft_apply]

/-- Recursive bordering of the `(n + 2) × (n + 2)` Hankel matrix `hankelMat μ (n + 1)` from
`hankelMat μ n` and `hankelBorderVec μ n`. -/
theorem hankelMat_succ_eq_borderSymm (μ : ℕ → ℝ) (n : ℕ) :
    hankelMat μ (n + 1) =
      Matrix.borderSymm (hankelMat μ n) (hankelBorderVec μ n) (μ (2 * n + 2)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [Matrix.borderSymm_last_last, hankelMat_apply, Fin.val_last]
    congr 1; omega
  · simp only [Matrix.borderSymm_last_castSucc, hankelBorderVec_apply, hankelMat_apply,
      Fin.val_last, Fin.val_castSucc]
  · simp only [Matrix.borderSymm_castSucc_last, hankelBorderVec_apply, hankelMat_apply,
      Fin.val_castSucc, Fin.val_last]
    congr 1; omega
  · simp [Matrix.borderSymm_castSucc_castSucc, hankelMat_apply]

/-! ### 2. Inheritance of Moment Recurrences and Pre-Classical Sequences -/

/-- If `μ` satisfies the second-order moment recurrence with parameters `(a, b, c, d, e)`, then
`shiftSeq a b c μ` satisfies the moment recurrence with `(a, b, c, d + 2 * a, e + b)`. -/
theorem satisfiesMomentRecurrence_shiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) :
    SatisfiesMomentRecurrence (shiftSeq a b c μ) a b c (d + 2 * a) (e + b) := by
  rcases h with ⟨hpos, hnd, hrec⟩
  refine ⟨hpos, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hn2 := hnd (n + 2)
    push_cast at hn2
    rwa [show (n : ℝ) * a + (d + 2 * a) = ((n : ℝ) + 2) * a + d by ring]
  · cases n with
    | zero =>
      have h0 := hrec 0
      have h1 := hrec 1
      have h2 := hrec 2
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.zero_sub, shiftSeq_apply] at h0 h1 h2 ⊢
      push_cast at h1 h2
      linear_combination a * h2 + b * h1 + c * h0
    | succ k =>
      have hk := hrec (k + 1)
      have hk1 := hrec (k + 2)
      have hk2 := hrec (k + 3)
      simp only [Nat.add_sub_cancel, shiftSeq_apply] at hk hk1 hk2 ⊢
      push_cast at hk hk1 hk2 ⊢
      linear_combination a * hk2 + b * hk1 + c * hk

/-- Whenever `μ` satisfies the moment recurrence with parameters `(a, b, c, d, e)`,
`σ_n = -(n * a + d) * μ_{n+2} - (n * b + e) * μ_{n+1} - n * c * μ_n` for all `n : ℕ`. -/
theorem shiftSeq_eq_neg_recurrence {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    shiftSeq a b c μ n =
      -((n : ℝ) * a + d) * μ (n + 2) - ((n : ℝ) * b + e) * μ (n + 1) - (n : ℝ) * c * μ n := by
  have h1 := h.2.2 (n + 1)
  rw [Nat.add_sub_cancel] at h1
  push_cast at h1
  rw [shiftSeq_apply]
  linarith

/-- If `μ` satisfies the moment recurrence with parameters `(a, b, c, d, e)` and
`shiftSeq a b c μ 0 ≠ 0`, then `shiftSeq a b c μ` is a pre-classical sequence. -/
theorem isPreClassicalSeq_shiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) (hσ0 : shiftSeq a b c μ 0 ≠ 0) :
    IsPreClassicalSeq (shiftSeq a b c μ) :=
  ⟨hσ0, a, b, c, d + 2 * a, e + b, satisfiesMomentRecurrence_shiftSeq h⟩

/-- The Dirac delta sequence satisfies the second-order moment recurrence with parameters
`a = 0, b = 1, c = 0, d = 1, e = 0`. -/
theorem satisfiesMomentRecurrence_diracSeq :
    SatisfiesMomentRecurrence diracSeq 0 1 0 1 0 := by
  refine ⟨by norm_num, fun n ↦ by norm_num, fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ k => simp

/-- Shifting `diracSeq` by `a = 0, b = 1, c = 0` yields the identically zero sequence. -/
theorem shiftSeq_diracSeq (n : ℕ) : shiftSeq 0 1 0 diracSeq n = 0 := by
  simp

/-- Counterexample showing that `σ_0 ≠ 0` cannot be omitted from pre-classical inheritance:
although `diracSeq` is pre-classical (with `a = 0, b = 1, c = 0, d = 1, e = 0`), its shifted
sequence `shiftSeq 0 1 0 diracSeq` is identically zero and therefore not pre-classical. -/
theorem not_isPreClassicalSeq_shiftSeq_diracSeq :
    ¬ IsPreClassicalSeq (shiftSeq 0 1 0 diracSeq) := fun h ↦
  h.1 (shiftSeq_diracSeq 0)

/-- Positive non-vacuity witness: shifting `chebyshevUSeq` by its recurrence parameters
`a = -1, b = 0, c = 1` produces a pre-classical sequence. -/
theorem isPreClassicalSeq_shiftSeq_chebyshevUSeq :
    IsPreClassicalSeq (shiftSeq (-1) 0 1 chebyshevUSeq) := by
  refine isPreClassicalSeq_shiftSeq satisfiesMomentRecurrence_chebyshevUSeq ?_
  have hrec1 := satisfiesMomentRecurrence_chebyshevUSeq.2.2 1
  simp only [Nat.cast_one, one_mul, mul_zero, add_zero, zero_mul, Nat.sub_self] at hrec1
  have h0 : chebyshevUSeq 0 ≠ 0 := isClassicalSeq_chebyshevUSeq.1.1
  rw [shiftSeq_apply]
  intro hzero
  have h1 : (-1 : ℝ) * chebyshevUSeq 2 + chebyshevUSeq 0 = 0 := by linarith
  have h2 : (-4 : ℝ) * chebyshevUSeq 2 + chebyshevUSeq 0 = 0 := by linarith
  apply h0
  linarith

/-- By induction on `k`, if `μ` satisfies the moment recurrence with `(a, b, c, d, e)`, then
`iterShiftSeq a b c k μ` satisfies the moment recurrence with
`(a, b, c, d + 2 * k * a, e + k * b)`. -/
theorem satisfiesMomentRecurrence_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) (k : ℕ) :
    SatisfiesMomentRecurrence (iterShiftSeq a b c k μ) a b c (d + 2 * (k : ℝ) * a)
      (e + (k : ℝ) * b) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iterShiftSeq_succ]
    have hstep := satisfiesMomentRecurrence_shiftSeq ih
    rwa [show (d + 2 * (k : ℝ) * a) + 2 * a = d + 2 * ((k + 1 : ℕ) : ℝ) * a by push_cast; ring,
      show (e + (k : ℝ) * b) + b = e + ((k + 1 : ℕ) : ℝ) * b by push_cast; ring] at hstep

/-- If `μ` satisfies the moment recurrence with `(a, b, c, d, e)` and
`iterShiftSeq a b c k μ 0 ≠ 0`, then `iterShiftSeq a b c k μ` is pre-classical. -/
theorem isPreClassicalSeq_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) {k : ℕ}
    (hσ0 : iterShiftSeq a b c k μ 0 ≠ 0) :
    IsPreClassicalSeq (iterShiftSeq a b c k μ) :=
  ⟨hσ0, a, b, c, d + 2 * (k : ℝ) * a, e + (k : ℝ) * b,
    satisfiesMomentRecurrence_iterShiftSeq h k⟩

/-! ### 3. The Banded Matrix `Φ_n` and the First-Structure Hankel Relation -/

/-- The `(n + 3) × (n + 1)` banded Toeplitz matrix `Φ_n` associated with quadratic polynomial
`a X^2 + b X + c`, having `c` on the main diagonal, `b` on the first subdiagonal, and `a` on the
second subdiagonal. -/
def matrixPhi (a b c : ℝ) (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then c
    else if (i : ℕ) = (j : ℕ) + 1 then b
    else if (i : ℕ) = (j : ℕ) + 2 then a
    else 0

theorem matrixPhi_def (a b c : ℝ) (n : ℕ) :
    matrixPhi a b c n = Matrix.of (fun (i : Fin (n + 3)) (j : Fin (n + 1)) ↦
      if (i : ℕ) = (j : ℕ) then c
      else if (i : ℕ) = (j : ℕ) + 1 then b
      else if (i : ℕ) = (j : ℕ) + 2 then a
      else 0) := rfl

@[simp, grind =]
theorem matrixPhi_apply (a b c : ℝ) (n : ℕ) (i : Fin (n + 3)) (j : Fin (n + 1)) :
    matrixPhi a b c n i j =
      if (i : ℕ) = (j : ℕ) then c
      else if (i : ℕ) = (j : ℕ) + 1 then b
      else if (i : ℕ) = (j : ℕ) + 2 then a
      else 0 := rfl

/-- Base case `Φ_0 = [c, b, a]ᵀ`. -/
@[simp, grind =]
theorem matrixPhi_zero (a b c : ℝ) :
    matrixPhi a b c 0 = Matrix.of ![![c], ![b], ![a]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Block recursive formula for `matrixPhi a b c (n + 1)` bordered from `matrixPhi a b c n` by
zero bottom-left row and right column `[0, ..., 0, c, b, a]ᵀ`. -/
theorem matrixPhi_succ (a b c : ℝ) (n : ℕ) :
    matrixPhi a b c (n + 1) = Matrix.of (fun (i : Fin (n + 4)) (j : Fin (n + 2)) ↦
      Fin.lastCases
        (Fin.lastCases a (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases
          (Fin.snoc (α := fun _ ↦ ℝ)
            (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin (n + 1) ↦ (0 : ℝ)) c) b i')
          (fun j' ↦ matrixPhi a b c n i' j')
          j)
        i) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [matrixPhi_apply]
  · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, matrixPhi_apply,
      Fin.val_last, Fin.val_castSucc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, matrixPhi_apply,
      Fin.val_castSucc, Fin.val_last]
    refine Fin.lastCases ?_ (fun i'' ↦ ?_) i'
    · simp only [Fin.snoc_last, Fin.val_last, ite_true]
      rw [ite_eq_right (by omega)]
    · refine Fin.lastCases ?_ (fun i''' ↦ ?_) i''
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ite_true]
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp [matrixPhi_apply]

theorem matrixPhi_succ_castSucc_castSucc (a b c : ℝ) (n : ℕ) (i : Fin (n + 3))
    (j : Fin (n + 1)) :
    matrixPhi a b c (n + 1) i.castSucc j.castSucc = matrixPhi a b c n i j := by
  simp [matrixPhi_apply]

theorem matrixPhi_succ_last_castSucc (a b c : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    matrixPhi a b c (n + 1) (Fin.last (n + 3)) j.castSucc = 0 := by
  rw [matrixPhi_succ]
  simp

theorem matrixPhi_succ_castSucc_last (a b c : ℝ) (n : ℕ) (i : Fin (n + 3)) :
    matrixPhi a b c (n + 1) i.castSucc (Fin.last (n + 1)) =
      Fin.snoc (α := fun _ ↦ ℝ)
        (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin (n + 1) ↦ (0 : ℝ)) c) b i := by
  rw [matrixPhi_succ]
  simp

theorem matrixPhi_succ_last_last (a b c : ℝ) (n : ℕ) :
    matrixPhi a b c (n + 1) (Fin.last (n + 3)) (Fin.last (n + 1)) = a := by
  rw [matrixPhi_succ]
  simp

/-- Multiplication on the left by `matrixPhi a b c n` corresponds under `vecToPoly` to
multiplication by the quadratic polynomial `C a * X ^ 2 + C b * X + C c`. -/
theorem vecToPoly_matrixPhi_mulVec (a b c : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) :
    vecToPoly ((matrixPhi a b c n).mulVec v) =
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) *
        vecToPoly v := by
  rw [vecToPoly_def, vecToPoly_def, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : ∀ i : Fin (n + 3),
      Polynomial.C (matrixPhi a b c n i j * v j) * Polynomial.X ^ (i : ℕ) =
        (if (i : ℕ) = (j : ℕ) then
            Polynomial.C (c * v j) * Polynomial.X ^ (i : ℕ) else 0) +
          (if (i : ℕ) = (j : ℕ) + 1 then
            Polynomial.C (b * v j) * Polynomial.X ^ (i : ℕ) else 0) +
          (if (i : ℕ) = (j : ℕ) + 2 then
            Polynomial.C (a * v j) * Polynomial.X ^ (i : ℕ) else 0) := by
    intro i
    rw [matrixPhi_apply]
    by_cases h0 : (i : ℕ) = (j : ℕ)
    · simp [h0]
    · by_cases h1 : (i : ℕ) = (j : ℕ) + 1
      · simp [h1]
      · by_cases h2 : (i : ℕ) = (j : ℕ) + 2
        · simp [h2]
        · simp [h0, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hj0 :
      (∑ i : Fin (n + 3),
          if (i : ℕ) = (j : ℕ) then Polynomial.C (c * v j) * Polynomial.X ^ (i : ℕ) else 0) =
        Polynomial.C (c * v j) * Polynomial.X ^ (j : ℕ) := by
    rw [Finset.sum_eq_single ⟨(j : ℕ), by omega⟩]
    · simp
    · intro i _ hne
      rw [ite_eq_right (fun h ↦ hne (Fin.ext h))]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hj1 :
      (∑ i : Fin (n + 3),
          if (i : ℕ) = (j : ℕ) + 1 then
            Polynomial.C (b * v j) * Polynomial.X ^ (i : ℕ) else 0) =
        Polynomial.C (b * v j) * Polynomial.X ^ ((j : ℕ) + 1) := by
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, by omega⟩]
    · simp
    · intro i _ hne
      rw [ite_eq_right (fun h ↦ hne (Fin.ext h))]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hj2 :
      (∑ i : Fin (n + 3),
          if (i : ℕ) = (j : ℕ) + 2 then
            Polynomial.C (a * v j) * Polynomial.X ^ (i : ℕ) else 0) =
        Polynomial.C (a * v j) * Polynomial.X ^ ((j : ℕ) + 2) := by
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 2, by omega⟩]
    · simp
    · intro i _ hne
      rw [ite_eq_right (fun h ↦ hne (Fin.ext h))]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hj0, hj1, hj2]
  simp only [map_mul]
  ring

/-- Injectivity of left multiplication by `matrixPhi a b c n` whenever `|a| + |b| + |c| > 0`. -/
theorem matrixPhi_mulVec_injective {a b c : ℝ} (hpos : |a| + |b| + |c| > 0) (n : ℕ) :
    Function.Injective (matrixPhi a b c n).mulVec := by
  intro u v huv
  have hpoly := congrArg vecToPoly huv
  rw [vecToPoly_matrixPhi_mulVec, vecToPoly_matrixPhi_mulVec] at hpoly
  have hφ : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c :
      ℝ[X]) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    have h0' := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2 h1 h0'
    norm_num at h2 h1 h0'
    rw [h2, h1, h0'] at hpos
    norm_num at hpos
  exact vecToPoly_injective n (mul_left_cancel₀ hφ hpoly)

/-- Fundamental matrix identity relating the Hankel matrix of `shiftSeq a b c μ` to the Hankel
matrix of `μ` and `matrixPhi a b c n`:
`G_{n+2}^{(1)} *ᵥ [v; 0; 0] = G_{n+2} *ᵥ (Φ_n *ᵥ v)`. -/
theorem hankelMat_shiftSeq_mulVec_snoc_snoc (a b c : ℝ) (μ : ℕ → ℝ) (n : ℕ)
    (v : Fin (n + 1) → ℝ) :
    (hankelMat (shiftSeq a b c μ) (n + 2)).mulVec (Fin.snoc (Fin.snoc v 0) 0) =
      (hankelMat μ (n + 2)).mulVec ((matrixPhi a b c n).mulVec v) := by
  ext i
  let e : Fin (n + 3) → ℝ := Pi.single i 1
  have he_dot : ∀ w : Fin (n + 3) → ℝ, w i = dotProduct e w := fun w ↦ by
    simp [e, dotProduct, Pi.single_apply]
  rw [he_dot ((hankelMat (shiftSeq a b c μ) (n + 2)).mulVec (Fin.snoc (Fin.snoc v 0) 0)),
    he_dot ((hankelMat μ (n + 2)).mulVec ((matrixPhi a b c n).mulVec v)),
    hankelMat_def, hankelMat_def, ← momentFunctional_vecToPoly_mul,
    ← momentFunctional_vecToPoly_mul, vecToPoly_snoc_zero, vecToPoly_snoc_zero,
    momentFunctional_shiftSeq, mulLeft_apply, mul_left_comm, vecToPoly_matrixPhi_mulVec]

/-- Indexed variant of `hankelMat_shiftSeq_mulVec_snoc_snoc` for arbitrary `n ≥ 2`. -/
theorem hankelMat_shiftSeq_mulVec_of_two_le (a b c : ℝ) (μ : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (v : Fin (n - 1) → ℝ) :
    (hankelMat (shiftSeq a b c μ) n).mulVec
        ((Fin.snoc (Fin.snoc v 0) 0) ∘ Fin.cast (by omega)) =
      (hankelMat μ n).mulVec
        (((matrixPhi a b c (n - 2)).mulVec (v ∘ Fin.cast (by omega))) ∘ Fin.cast (by omega)) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  exact hankelMat_shiftSeq_mulVec_snoc_snoc a b c μ m v

end OrthogonalPolynomial

end Papers.arxiv_2302_12035

end
