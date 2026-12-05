module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Skuratovskii, "Extended Special
   Linear group $ESL_2(\mathbb{F})$ and square roots in matrix groups $SL_2(\mathbb{F})$,
   $SL_2(\mathbb{Z})$, $ESL_2(\mathbb{F})$, $GL_2(\mathbb{F}_p)$", arXiv:2307.13873,
   https://arxiv.org/abs/2307.13873. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13873/README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2307_13873.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Cube Roots and General `n`-th Roots of `2 × 2` Matrices

Formalizes the higher-power matrix root section of `arXiv:2307.13873`: the Cayley–Hamilton
reduction for `2 × 2` cube roots (including the repaired non-singular hypothesis and singular
cases), the three-case cube-root classification over fields, the two-variable complete and power
symmetric polynomials `h_n`, `p_n` and their unique elementary-symmetric representations `Q_n`,
`P_n`, the power-reduction recurrence sequences `s_n`, `t_n`, and the general `n`-th root
inclusion theorem for non-scalar `2 × 2` matrices. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2307_13873.pow_three_eq_fin_two`, `trace_pow_three_fin_two`:
  Cayley–Hamilton cube identity and trace identity for `2 × 2` matrices.
- `Papers.arxiv_2307_13873.cube_root_formula_of_ne_zero`,
  `cube_root_mem_span_of_ne_zero`, `cube_root_mem_span_of_not_isScalarMatrix`:
  repaired cube-root formula and span membership.
- `Papers.arxiv_2307_13873.cubeRoots_zero_eq`, `cubeRoots_cube_smul_one_eq`,
  `cubeRoots_subset_of_not_cube_smul_one`: three-case cube-root classification.
- `Papers.arxiv_2307_13873.completeSymm2`, `powerSymm2`, `lucasQPoly`, `lucasPPoly`,
  `lucasQ`, `lucasP`, `aeval_esymm_fin_two_injective`, `existsUnique_lucasQPoly`,
  `existsUnique_lucasPPoly`: two-variable symmetric polynomials (bridged to
  `MvPolynomial.hsymm`, `MvPolynomial.psum`, and `LinearRecurrence.lucasU` /
  `LinearRecurrence.lucasV`) and unique representations.
- `Papers.arxiv_2307_13873.powCoeffS`, `powCoeffT`, `pow_eq_powCoeffS_smul_add_powCoeffT`,
  `powCoeffS_recurrence`, `powCoeffT_recurrence`, `powCoeffS_succ_eq_lucasQ`,
  `powCoeffT_add_two_eq_lucasQ`, `trace_pow_eq_lucasP`: power-reduction recurrence sequences.
- `Papers.arxiv_2307_13873.nthRoots_subset_of_not_isScalarMatrix`, `nthRoots_subset_zmod`:
  general `n`-th root inclusion theorem.

## Source correspondence

- `main.tex` (`arXiv:2307.13873v1`):
  - Hypothesis & Proposition (lines 1910–1980): `pow_three_eq_fin_two`,
    `trace_pow_three_fin_two`, `cube_root_formula_of_ne_zero`, `cube_root_mem_span_of_ne_zero`,
    `cube_root_mem_span_of_not_isScalarMatrix`, `exists_cube_root_one_not_mem_span`,
    `eq_neg_trace_pow_three_smul_one_of_sq_trace_eq_det`,
    `pow_three_eq_zero_iff_det_and_trace_eq_zero`.
  - Cube-root classification Proposition (lines 1986–2029): `cubeRoots_zero_eq`,
    `cubeRoots_cube_smul_one_eq`, `cubeRoots_subset_of_not_cube_smul_one`.
  - Symmetric polynomials `h_n`, `p_n`, `Q_n`, `P_n` (lines 2036–2043): `completeSymm2`,
    `powerSymm2`, `lucasQPoly`, `lucasPPoly`, `aeval_esymm_lucasQPoly`, `aeval_esymm_lucasPPoly`,
    `existsUnique_lucasQPoly`, `existsUnique_lucasPPoly`.
  - Recurrence Lemma (lines 2048–2075): `powCoeffST`, `powCoeffS`, `powCoeffT`,
    `pow_eq_powCoeffS_smul_add_powCoeffT`, `powCoeffS_recurrence`, `powCoeffT_recurrence`.
  - General `n`-th root Theorem (lines 2077–2151): `powCoeffS_succ_eq_lucasQ`,
    `powCoeffT_add_two_eq_lucasQ`, `lucasP_add_two_eq`, `trace_pow_eq_lucasP`,
    `nthRoots_subset_of_not_isScalarMatrix`, `nthRoots_subset_zmod`.
-/

public section

namespace Papers.arxiv_2307_13873

open Matrix

/-! ### Cube-Root Identities, Repaired Hypothesis, and Singular Cases -/

section CubeRootIdentities

variable {R : Type*} [CommRing R] {K : Type*} [Field K]

/-- Cayley–Hamilton reduction for the cube of a `2 × 2` matrix over any commutative ring. -/
theorem pow_three_eq_fin_two (B : Matrix (Fin 2) (Fin 2) R) :
    B ^ 3 = (B.trace ^ 2 - B.det) • B - (B.trace * B.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have h3 : B ^ 3 = B.trace • B ^ 2 - B.det • B := by
    simpa [pow_one] using Matrix.pow_add_two_fin_two B 1
  rw [h3, Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two B, smul_sub, smul_smul, smul_smul,
    ← sq, sub_smul, sub_right_comm]

/-- Trace of the cube of a `2 × 2` matrix in terms of its trace and determinant. -/
theorem trace_pow_three_fin_two (B : Matrix (Fin 2) (Fin 2) R) :
    (B ^ 3).trace = B.trace ^ 3 - 3 * B.det * B.trace := by
  rw [pow_three_eq_fin_two B, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Singular cube-root case: if `B ^ 3 = A` and `(tr B) ^ 2 = det B`, then
`A = -(tr B) ^ 3 • 1`. -/
theorem eq_neg_trace_pow_three_smul_one_of_sq_trace_eq_det
    {A B : Matrix (Fin 2) (Fin 2) R}
    (hB : B ^ 3 = A) (hsq : B.trace ^ 2 = B.det) :
    A = (-(B.trace ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [← hB, pow_three_eq_fin_two B, ← hsq, sub_self, zero_smul, zero_sub, ← neg_smul]
  congr 1
  ring

/-- Trace equation in the singular cube-root case `(tr B) ^ 2 = det B`. -/
theorem two_mul_trace_pow_three_add_trace_eq_zero_of_sq_trace_eq_det
    {A B : Matrix (Fin 2) (Fin 2) R}
    (hB : B ^ 3 = A) (hsq : B.trace ^ 2 = B.det) :
    2 * B.trace ^ 3 + A.trace = 0 := by
  rw [eq_neg_trace_pow_three_smul_one_of_sq_trace_eq_det hB hsq, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Trace equation `(tr B) ^ 3 + tr A / 2 = 0` in the singular cube-root case when `2 ≠ 0`. -/
theorem trace_pow_three_add_half_trace_eq_zero_of_sq_trace_eq_det
    {A B : Matrix (Fin 2) (Fin 2) K}
    (hB : B ^ 3 = A) (hsq : B.trace ^ 2 = B.det) (h2 : (2 : K) ≠ 0) :
    B.trace ^ 3 + A.trace / 2 = 0 := by
  have h := two_mul_trace_pow_three_add_trace_eq_zero_of_sq_trace_eq_det hB hsq
  have hdiv : (2 * B.trace ^ 3 + A.trace) / 2 = 0 := by rw [h, zero_div]
  rwa [add_div, mul_div_cancel_left₀ _ h2] at hdiv

/-- Repaired cube-root formula: if `B ^ 3 = A` and `(tr B) ^ 2 - det B ≠ 0`, then
`B = ((tr B) ^ 2 - det B)⁻¹ • (A + (tr B * det B) • 1)`. -/
theorem cube_root_formula_of_ne_zero {A B : Matrix (Fin 2) (Fin 2) K}
    (hB : B ^ 3 = A) (hden : B.trace ^ 2 - B.det ≠ 0) :
    B = (B.trace ^ 2 - B.det)⁻¹ •
      (A + (B.trace * B.det) • (1 : Matrix (Fin 2) (Fin 2) K)) := by
  have hlin : A + (B.trace * B.det) • (1 : Matrix (Fin 2) (Fin 2) K) =
      (B.trace ^ 2 - B.det) • B := by
    rw [← hB, pow_three_eq_fin_two B, sub_add_cancel]
  rw [hlin, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- Repaired span hypothesis: any cube root `B` of `A` with `(tr B) ^ 2 - det B ≠ 0` lies in
`Submodule.span K {A, 1}`. -/
theorem cube_root_mem_span_of_ne_zero {A B : Matrix (Fin 2) (Fin 2) K}
    (hB : B ^ 3 = A) (hden : B.trace ^ 2 - B.det ≠ 0) :
    B ∈ Submodule.span K
      ({A, (1 : Matrix (Fin 2) (Fin 2) K)} : Set (Matrix (Fin 2) (Fin 2) K)) := by
  rw [cube_root_formula_of_ne_zero hB hden]
  have hA : A ∈ Submodule.span K
      ({A, (1 : Matrix (Fin 2) (Fin 2) K)} : Set (Matrix (Fin 2) (Fin 2) K)) :=
    Submodule.subset_span (Set.mem_insert A _)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K) ∈ Submodule.span K
      ({A, (1 : Matrix (Fin 2) (Fin 2) K)} : Set (Matrix (Fin 2) (Fin 2) K)) :=
    Submodule.subset_span (Set.mem_insert_of_mem A (Set.mem_singleton _))
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hA (Submodule.smul_mem _ _ h1))

/-- Every cube root of a non-scalar `2 × 2` matrix `A` over a field `K` lies in
`Submodule.span K {A, 1}`. -/
theorem cube_root_mem_span_of_not_isScalarMatrix {A B : Matrix (Fin 2) (Fin 2) K}
    (hB : B ^ 3 = A) (hA : ¬ IsScalarMatrix A) :
    B ∈ Submodule.span K
      ({A, (1 : Matrix (Fin 2) (Fin 2) K)} : Set (Matrix (Fin 2) (Fin 2) K)) := by
  apply cube_root_mem_span_of_ne_zero hB
  intro hden
  apply hA
  rw [isScalarMatrix_iff]
  exact ⟨-(B.trace ^ 3),
    eq_neg_trace_pow_three_smul_one_of_sq_trace_eq_det hB (sub_eq_zero.mp hden)⟩

private def cubeRootOneCounterexample (R' : Type*) [CommRing R'] : Matrix (Fin 2) (Fin 2) R' :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => -1

/-- Counterexample showing that the non-singularity / non-scalar hypothesis is necessary for
`B ∈ Submodule.span K {A, 1}`: over every field `K`, there is `B ∈ SL_2(K)` with `B ^ 3 = 1`,
`(tr B) ^ 2 - det B = 0`, and `B ∉ Submodule.span K {1, 1}`. -/
theorem exists_cube_root_one_not_mem_span (K' : Type*) [Field K'] :
    ∃ B : Matrix (Fin 2) (Fin 2) K',
      B.det = 1 ∧ B ^ 3 = 1 ∧ B.trace ^ 2 - B.det = 0 ∧
        B ∉ Submodule.span K'
          ({(1 : Matrix (Fin 2) (Fin 2) K'), (1 : Matrix (Fin 2) (Fin 2) K')} :
            Set (Matrix (Fin 2) (Fin 2) K')) := by
  let B : Matrix (Fin 2) (Fin 2) K' := cubeRootOneCounterexample K'
  have hdet : B.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [B, cubeRootOneCounterexample]
  have htr : B.trace = -1 := by
    rw [Matrix.trace_fin_two]
    simp [B, cubeRootOneCounterexample]
  have hsq : B.trace ^ 2 - B.det = 0 := by
    rw [htr, hdet]
    ring
  have hcube : B ^ 3 = 1 := by
    rw [pow_three_eq_fin_two B, hsq, zero_smul, zero_sub, htr, hdet]
    simp
  have hnotmem : B ∉ Submodule.span K'
      ({(1 : Matrix (Fin 2) (Fin 2) K'), (1 : Matrix (Fin 2) (Fin 2) K')} :
        Set (Matrix (Fin 2) (Fin 2) K')) := by
    rw [Set.pair_eq_singleton, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h01 : (c • (1 : Matrix (Fin 2) (Fin 2) K')) 0 1 = B 0 1 :=
      congrFun (congrFun hc 0) 1
    simp [B, cubeRootOneCounterexample] at h01
  exact ⟨B, hdet, hcube, hsq, hnotmem⟩

/-- A `2 × 2` matrix over a field satisfies `B ^ 3 = 0` if and only if both its determinant
and its trace vanish. -/
theorem pow_three_eq_zero_iff_det_and_trace_eq_zero (B : Matrix (Fin 2) (Fin 2) K) :
    B ^ 3 = 0 ↔ B.det = 0 ∧ B.trace = 0 := by
  constructor
  · intro hB
    have hdet3 : B.det ^ 3 = 0 := by
      rw [← Matrix.det_pow, hB, Matrix.det_zero]
    have hdet : B.det = 0 := eq_zero_of_pow_eq_zero hdet3
    have htr3 : B.trace ^ 3 = 0 := by
      have htr := congrArg Matrix.trace hB
      rw [trace_pow_three_fin_two B, hdet, mul_zero, zero_mul, sub_zero, Matrix.trace_zero] at htr
      exact htr
    exact ⟨hdet, eq_zero_of_pow_eq_zero htr3⟩
  · rintro ⟨hdet, htr⟩
    rw [pow_three_eq_fin_two B, hdet, htr]
    simp

end CubeRootIdentities

/-! ### Three-Case Cube-Root Classification -/

section CubeRootClassification

variable {K : Type*} [Field K]

/-- Case 1 of the cube-root classification: the cube roots of `0` are precisely the matrices
with determinant `0` and trace `0`. -/
theorem cubeRoots_zero_eq :
    {B : Matrix (Fin 2) (Fin 2) K | B ^ 3 = 0} =
      {B : Matrix (Fin 2) (Fin 2) K | B.det = 0 ∧ B.trace = 0} := by
  ext B
  exact pow_three_eq_zero_iff_det_and_trace_eq_zero B

/-- Case 2 of the cube-root classification: for `c ≠ 0`, the cube roots of `c ^ 3 • 1` are the
`c`-multiples of the cube roots of `1`. -/
theorem cubeRoots_cube_smul_one_eq {c : K} (hc : c ≠ 0) :
    {B : Matrix (Fin 2) (Fin 2) K | B ^ 3 = (c ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K)} =
      (fun B ↦ c • B) '' {B : Matrix (Fin 2) (Fin 2) K | B ^ 3 = 1} := by
  ext B
  constructor
  · intro hB
    refine ⟨c⁻¹ • B, ?_, ?_⟩
    · change (c⁻¹ • B) ^ 3 = 1
      rw [smul_pow, hB, smul_smul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_smul]
    · simp only [smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨B', hB', rfl⟩
    change (c • B') ^ 3 = (c ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K)
    rw [smul_pow, hB']

/-- Case 3 of the cube-root classification: if `A` is not of the form `c ^ 3 • 1`, then every
cube root `B` of `A` is given by the rational expression in `A`, `a = tr B`, and `b = det B`
with `b ^ 3 = det A` and `a ^ 3 - 3 * a * b = tr A`. -/
theorem cubeRoots_subset_of_not_cube_smul_one {A : Matrix (Fin 2) (Fin 2) K}
    (hA : ∀ c : K, A ≠ (c ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K)) :
    {B : Matrix (Fin 2) (Fin 2) K | B ^ 3 = A} ⊆
      {B : Matrix (Fin 2) (Fin 2) K |
        ∃ a b : K, a = B.trace ∧ a ^ 2 - b ≠ 0 ∧
          B = (a ^ 2 - b)⁻¹ • (A + (a * b) • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
          b ^ 3 = A.det ∧ a ^ 3 - 3 * a * b = A.trace} := by
  intro B hB
  change B ^ 3 = A at hB
  have hden : B.trace ^ 2 - B.det ≠ 0 := by
    intro h0
    have hAeq := eq_neg_trace_pow_three_smul_one_of_sq_trace_eq_det hB (sub_eq_zero.mp h0)
    have hpow : -(B.trace ^ 3) = (-B.trace) ^ 3 := by ring
    rw [hpow] at hAeq
    exact hA (-B.trace) hAeq
  refine ⟨B.trace, B.det, rfl, hden, cube_root_formula_of_ne_zero hB hden, ?_, ?_⟩
  · rw [← Matrix.det_pow, hB]
  · rw [← hB, trace_pow_three_fin_two B]
    ring

end CubeRootClassification

/-! ### Two-Variable Symmetric Polynomials `h_n`, `p_n`, `Q_n`, `P_n` -/

section SymmetricPolynomials

variable {R : Type*} [CommRing R]

/-- The complete homogeneous symmetric polynomial `h_n(x, y) = ∑_{k=0}^n x^k y^{n-k}` in two
variables over `R`, defined via `MvPolynomial.hsymm (Fin 2) R n`. -/
noncomputable def completeSymm2 (n : ℕ) : MvPolynomial (Fin 2) R :=
  MvPolynomial.hsymm (Fin 2) R n

theorem completeSymm2_def (n : ℕ) :
    (completeSymm2 n : MvPolynomial (Fin 2) R) =
      ∑ k ∈ Finset.range (n + 1), MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (n - k) := by
  have h := TauCeti.eval_hsymm_fin_two
    (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) R), MvPolynomial.X 1]) n
  have hmap : MvPolynomial.eval ![MvPolynomial.X 0, MvPolynomial.X 1]
      (MvPolynomial.hsymm (Fin 2) (MvPolynomial (Fin 2) R) n) =
        MvPolynomial.hsymm (Fin 2) R n := by
    have h1 : MvPolynomial.hsymm (Fin 2) (MvPolynomial (Fin 2) R) n =
        MvPolynomial.map (algebraMap R (MvPolynomial (Fin 2) R))
          (MvPolynomial.hsymm (Fin 2) R n) := by
      rw [MvPolynomial.map_hsymm]
    rw [h1, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    have hfun : (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R) =
        ![MvPolynomial.X 0, MvPolynomial.X 1] := by
      ext i; fin_cases i <;> rfl
    rw [← hfun]
    exact MvPolynomial.aeval_X_left_apply (MvPolynomial.hsymm (Fin 2) R n)
  rw [completeSymm2]
  calc
    MvPolynomial.hsymm (Fin 2) R n
        = MvPolynomial.eval ![MvPolynomial.X 0, MvPolynomial.X 1]
            (MvPolynomial.hsymm (Fin 2) (MvPolynomial (Fin 2) R) n) := hmap.symm
    _ = ∑ i ∈ Finset.range (n + 1),
          (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) R), MvPolynomial.X 1] 0) ^ i *
            (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) R), MvPolynomial.X 1] 1) ^ (n - i) := h
    _ = ∑ k ∈ Finset.range (n + 1), MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (n - k) := by
          simp

@[simp]
theorem completeSymm2_zero : (completeSymm2 0 : MvPolynomial (Fin 2) R) = 1 := by
  simp [completeSymm2]

@[simp]
theorem completeSymm2_one :
    (completeSymm2 1 : MvPolynomial (Fin 2) R) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [completeSymm2, Fin.sum_univ_two]

private theorem completeSymm2_succ_eq_mul_add (n : ℕ) :
    (completeSymm2 (n + 1) : MvPolynomial (Fin 2) R) =
      MvPolynomial.X 0 * completeSymm2 n + MvPolynomial.X 1 ^ (n + 1) := by
  rw [completeSymm2_def, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  rw [completeSymm2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.succ_sub_succ, pow_succ']
  ring

/-- Three-term recurrence for the two-variable complete homogeneous symmetric polynomials `h_n`. -/
theorem completeSymm2_add_two (n : ℕ) :
    (completeSymm2 (n + 2) : MvPolynomial (Fin 2) R) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * completeSymm2 (n + 1) -
        (MvPolynomial.X 0 * MvPolynomial.X 1) * completeSymm2 n := by
  have h1 := completeSymm2_succ_eq_mul_add (R := R) (n + 1)
  have h2 := completeSymm2_succ_eq_mul_add (R := R) n
  linear_combination h1 - MvPolynomial.X 1 * h2

/-- The power-sum symmetric polynomial `p_n(x, y) = x^n + y^n` in two variables over `R`,
defined via `MvPolynomial.psum (Fin 2) R n`. -/
noncomputable def powerSymm2 (n : ℕ) : MvPolynomial (Fin 2) R :=
  MvPolynomial.psum (Fin 2) R n

theorem powerSymm2_def (n : ℕ) :
    (powerSymm2 n : MvPolynomial (Fin 2) R) = MvPolynomial.X 0 ^ n + MvPolynomial.X 1 ^ n := by
  simp [powerSymm2, MvPolynomial.psum, Fin.sum_univ_two]

@[simp]
theorem powerSymm2_zero : (powerSymm2 0 : MvPolynomial (Fin 2) R) = 2 := by
  simp [powerSymm2_def, one_add_one_eq_two]

@[simp]
theorem powerSymm2_one :
    (powerSymm2 1 : MvPolynomial (Fin 2) R) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [powerSymm2_def]

/-- Three-term recurrence for the two-variable power-sum symmetric polynomials `p_n`. -/
theorem powerSymm2_add_two (n : ℕ) :
    (powerSymm2 (n + 2) : MvPolynomial (Fin 2) R) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * powerSymm2 (n + 1) -
        (MvPolynomial.X 0 * MvPolynomial.X 1) * powerSymm2 n := by
  simp only [powerSymm2_def]
  ring

/-- Polynomial `Q_n(u, v)` expressing `h_n(x, y)` in terms of `e_1 = x + y` and `e_2 = x * y`,
defined via `LinearRecurrence.lucasU`. -/
noncomputable def lucasQPoly (n : ℕ) : MvPolynomial (Fin 2) R :=
  LinearRecurrence.lucasU (MvPolynomial.X 0) (MvPolynomial.X 1) (n + 1)

@[simp]
theorem lucasQPoly_zero : (lucasQPoly 0 : MvPolynomial (Fin 2) R) = 1 := by
  simp [lucasQPoly]

@[simp]
theorem lucasQPoly_one : (lucasQPoly 1 : MvPolynomial (Fin 2) R) = MvPolynomial.X 0 := by
  simp [lucasQPoly]

@[simp]
theorem lucasQPoly_add_two (n : ℕ) :
    (lucasQPoly (n + 2) : MvPolynomial (Fin 2) R) =
      MvPolynomial.X 0 * lucasQPoly (n + 1) - MvPolynomial.X 1 * lucasQPoly n := by
  simp [lucasQPoly, LinearRecurrence.lucasU_add_two]

/-- Polynomial `P_n(u, v)` expressing `p_n(x, y)` in terms of `e_1 = x + y` and `e_2 = x * y`,
defined via `LinearRecurrence.lucasV`. -/
noncomputable def lucasPPoly (n : ℕ) : MvPolynomial (Fin 2) R :=
  LinearRecurrence.lucasV (MvPolynomial.X 0) (MvPolynomial.X 1) n

@[simp]
theorem lucasPPoly_zero : (lucasPPoly 0 : MvPolynomial (Fin 2) R) = 2 := by
  simp [lucasPPoly]

@[simp]
theorem lucasPPoly_one : (lucasPPoly 1 : MvPolynomial (Fin 2) R) = MvPolynomial.X 0 := by
  simp [lucasPPoly]

@[simp]
theorem lucasPPoly_add_two (n : ℕ) :
    (lucasPPoly (n + 2) : MvPolynomial (Fin 2) R) =
      MvPolynomial.X 0 * lucasPPoly (n + 1) - MvPolynomial.X 1 * lucasPPoly n := by
  simp [lucasPPoly, LinearRecurrence.lucasV_add_two]

/-- Scalar evaluation `Q_n(a, b)` of `lucasQPoly n` (coinciding with
`LinearRecurrence.lucasU a b (n + 1)`). -/
noncomputable def lucasQ (n : ℕ) (a b : R) : R :=
  LinearRecurrence.lucasU a b (n + 1)

theorem lucasQ_def (n : ℕ) (a b : R) :
    lucasQ n a b = MvPolynomial.eval ![a, b] (lucasQPoly n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasQ]
  | one => simp [lucasQ]
  | more n ih0 ih1 =>
    rw [lucasQ, LinearRecurrence.lucasU_add_two, lucasQPoly_add_two, map_sub, map_mul, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← ih0, ← ih1]
    rfl

@[simp]
theorem lucasQ_zero (a b : R) : lucasQ 0 a b = 1 := by
  simp [lucasQ]

@[simp]
theorem lucasQ_one (a b : R) : lucasQ 1 a b = a := by
  simp [lucasQ]

@[simp]
theorem lucasQ_add_two (n : ℕ) (a b : R) :
    lucasQ (n + 2) a b = a * lucasQ (n + 1) a b - b * lucasQ n a b := by
  simp [lucasQ, LinearRecurrence.lucasU_add_two]

/-- Scalar evaluation `P_n(a, b)` of `lucasPPoly n` (coinciding with
`LinearRecurrence.lucasV a b n`). -/
noncomputable def lucasP (n : ℕ) (a b : R) : R :=
  LinearRecurrence.lucasV a b n

theorem lucasP_def (n : ℕ) (a b : R) :
    lucasP n a b = MvPolynomial.eval ![a, b] (lucasPPoly n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasP]
  | one => simp [lucasP]
  | more n ih0 ih1 =>
    rw [lucasP, LinearRecurrence.lucasV_add_two, lucasPPoly_add_two, map_sub, map_mul, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← ih0, ← ih1]
    rfl

@[simp]
theorem lucasP_zero (a b : R) : lucasP 0 a b = 2 := by
  simp [lucasP]

@[simp]
theorem lucasP_one (a b : R) : lucasP 1 a b = a := by
  simp [lucasP]

@[simp]
theorem lucasP_add_two (n : ℕ) (a b : R) :
    lucasP (n + 2) a b = a * lucasP (n + 1) a b - b * lucasP n a b := by
  simp [lucasP, LinearRecurrence.lucasV_add_two]

/-- First elementary symmetric polynomial in two variables: `e_1 = X 0 + X 1`. -/
private theorem esymm_fin_two_one :
    MvPolynomial.esymm (Fin 2) R 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [MvPolynomial.esymm_one, Fin.sum_univ_two]

/-- Second elementary symmetric polynomial in two variables: `e_2 = X 0 * X 1`. -/
private theorem esymm_fin_two_two :
    MvPolynomial.esymm (Fin 2) R 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [MvPolynomial.esymm_eq_multiset_esymm, Finset.esymm_map_val]
  have hp : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    simpa [hcard] using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  rw [hp, Finset.sum_singleton, Fin.prod_univ_two]

/-- Substituting `(e_1, e_2)` into `lucasQPoly n` yields the complete symmetric polynomial
`completeSymm2 n`. -/
theorem aeval_esymm_lucasQPoly (n : ℕ) :
    MvPolynomial.aeval ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2]
      (lucasQPoly (R := R) n) = completeSymm2 (R := R) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp [MvPolynomial.esymm_one, Fin.sum_univ_two]
  | more n ih0 ih1 =>
    rw [lucasQPoly_add_two, map_sub, map_mul, map_mul, ih0, ih1,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, esymm_fin_two_one, esymm_fin_two_two, completeSymm2_add_two]

/-- Substituting `(e_1, e_2)` into `lucasPPoly n` yields the power-sum symmetric polynomial
`powerSymm2 n`. -/
theorem aeval_esymm_lucasPPoly (n : ℕ) :
    MvPolynomial.aeval ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2]
      (lucasPPoly (R := R) n) = powerSymm2 (R := R) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp [MvPolynomial.esymm_one, Fin.sum_univ_two]
  | more n ih0 ih1 =>
    rw [lucasPPoly_add_two, map_sub, map_mul, map_mul, ih0, ih1,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, esymm_fin_two_one, esymm_fin_two_two, powerSymm2_add_two]

/-- The elementary-symmetric evaluation algebra homomorphism `p ↦ p(e_1, e_2)` on two-variable
polynomials over any commutative ring is injective. -/
theorem aeval_esymm_fin_two_injective :
    Function.Injective
      (MvPolynomial.aeval ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2] :
        MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) := by
  have hfn : ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2] =
      fun i : Fin 2 ↦ MvPolynomial.esymm (Fin 2) R ((i : ℕ) + 1) := by
    funext i
    fin_cases i <;> rfl
  intro p q hpq
  apply MvPolynomial.esymmAlgHom_fin_injective (R := R) (le_refl 2)
  apply Subtype.ext
  simpa only [MvPolynomial.esymmAlgHom_apply, ← hfn] using hpq

/-- Existence and uniqueness of `Q_n` such that `Q_n(e_1, e_2) = h_n`. -/
theorem existsUnique_lucasQPoly (n : ℕ) :
    ∃! Q : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2] Q =
        completeSymm2 n :=
  ⟨lucasQPoly n, aeval_esymm_lucasQPoly n, fun _ hQ ↦
    aeval_esymm_fin_two_injective (hQ.trans (aeval_esymm_lucasQPoly n).symm)⟩

/-- Existence and uniqueness of `P_n` such that `P_n(e_1, e_2) = p_n`. -/
theorem existsUnique_lucasPPoly (n : ℕ) :
    ∃! P : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2] P =
        powerSymm2 n :=
  ⟨lucasPPoly n, aeval_esymm_lucasPPoly n, fun _ hP ↦
    aeval_esymm_fin_two_injective (hP.trans (aeval_esymm_lucasPPoly n).symm)⟩

/-- Evaluation of `Q_n` at `(x + y, x * y)` equals `h_n(x, y)`. -/
theorem lucasQ_add_mul_eq_sum (n : ℕ) (x y : R) :
    lucasQ n (x + y) (x * y) = ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) := by
  have h := congrArg (MvPolynomial.eval ![x, y]) (aeval_esymm_lucasQPoly (R := R) n)
  have hcomp :
      MvPolynomial.eval ![x, y]
          (MvPolynomial.aeval ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2]
            (lucasQPoly (R := R) n)) =
        lucasQ n (x + y) (x * y) := by
    rw [lucasQ_def, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
    have hfun : (fun i : Fin 2 ↦ MvPolynomial.eval ![x, y]
          (![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2] i)) =
        ![x + y, x * y] := by
      funext i
      fin_cases i
      · simp
      · simp [esymm_fin_two_two]
    have hcomp_id : (MvPolynomial.eval ![x, y]).comp
        (algebraMap R (MvPolynomial (Fin 2) R)) = RingHom.id R := by
      ext r
      simp
    rw [hfun, hcomp_id]
    rfl
  rw [hcomp, completeSymm2_def] at h
  simpa [map_sum] using h

/-- Evaluation of `P_n` at `(x + y, x * y)` equals `x ^ n + y ^ n`. -/
theorem lucasP_add_mul_eq_pow_add_pow (n : ℕ) (x y : R) :
    lucasP n (x + y) (x * y) = x ^ n + y ^ n := by
  have h := congrArg (MvPolynomial.eval ![x, y]) (aeval_esymm_lucasPPoly (R := R) n)
  have hcomp :
      MvPolynomial.eval ![x, y]
          (MvPolynomial.aeval ![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2]
            (lucasPPoly (R := R) n)) =
        lucasP n (x + y) (x * y) := by
    rw [lucasP_def, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
    have hfun : (fun i : Fin 2 ↦ MvPolynomial.eval ![x, y]
          (![MvPolynomial.esymm (Fin 2) R 1, MvPolynomial.esymm (Fin 2) R 2] i)) =
        ![x + y, x * y] := by
      funext i
      fin_cases i
      · simp
      · simp [esymm_fin_two_two]
    have hcomp_id : (MvPolynomial.eval ![x, y]).comp
        (algebraMap R (MvPolynomial (Fin 2) R)) = RingHom.id R := by
      ext r
      simp
    rw [hfun, hcomp_id]
    rfl
  rw [hcomp, powerSymm2_def] at h
  simpa using h

end SymmetricPolynomials

/-! ### Power-Reduction Recurrence Sequences `s_n`, `t_n` -/

section PowerReduction

variable {R : Type*} [CommRing R]

/-- Simultaneous recurrence pair `(s_n, t_n)` for reducing `B ^ n = s_n • B + t_n • 1`. -/
def powCoeffST (B : Matrix (Fin 2) (Fin 2) R) : ℕ → R × R
  | 0 => (0, 1)
  | n + 1 => (B.trace * (powCoeffST B n).1 + (powCoeffST B n).2, -B.det * (powCoeffST B n).1)

@[simp]
theorem powCoeffST_zero (B : Matrix (Fin 2) (Fin 2) R) : powCoeffST B 0 = (0, 1) := by
  rfl

theorem powCoeffST_succ (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffST B (n + 1) =
      (B.trace * (powCoeffST B n).1 + (powCoeffST B n).2, -B.det * (powCoeffST B n).1) := by
  rfl

/-- Coefficient `s_n` of `B` in the Cayley–Hamilton reduction `B ^ n = s_n • B + t_n • 1`. -/
def powCoeffS (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) : R :=
  (powCoeffST B n).1

theorem powCoeffS_def (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffS B n = (powCoeffST B n).1 := by
  rfl

/-- Coefficient `t_n` of `1` in the Cayley–Hamilton reduction `B ^ n = s_n • B + t_n • 1`. -/
def powCoeffT (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) : R :=
  (powCoeffST B n).2

theorem powCoeffT_def (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffT B n = (powCoeffST B n).2 := by
  rfl

@[simp]
theorem powCoeffS_zero (B : Matrix (Fin 2) (Fin 2) R) : powCoeffS B 0 = 0 := by
  rfl

@[simp]
theorem powCoeffT_zero (B : Matrix (Fin 2) (Fin 2) R) : powCoeffT B 0 = 1 := by
  rfl

theorem powCoeffS_succ (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffS B (n + 1) = B.trace * powCoeffS B n + powCoeffT B n := by
  rfl

theorem powCoeffT_succ (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffT B (n + 1) = -B.det * powCoeffS B n := by
  rfl

@[simp]
theorem powCoeffS_one (B : Matrix (Fin 2) (Fin 2) R) : powCoeffS B 1 = 1 := by
  rw [powCoeffS_succ, powCoeffS_zero, powCoeffT_zero, mul_zero, zero_add]

@[simp]
theorem powCoeffT_one (B : Matrix (Fin 2) (Fin 2) R) : powCoeffT B 1 = 0 := by
  rw [powCoeffT_succ, powCoeffS_zero, mul_zero]

@[simp]
theorem powCoeffS_two (B : Matrix (Fin 2) (Fin 2) R) : powCoeffS B 2 = B.trace := by
  rw [powCoeffS_succ, powCoeffS_one, powCoeffT_one, mul_one, add_zero]

@[simp]
theorem powCoeffT_two (B : Matrix (Fin 2) (Fin 2) R) : powCoeffT B 2 = -B.det := by
  rw [powCoeffT_succ, powCoeffS_one, mul_one]

/-- Cayley–Hamilton linear reduction `B ^ n = s_n • B + t_n • 1` for every `n : ℕ`. -/
theorem pow_eq_powCoeffS_smul_add_powCoeffT (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    B ^ n = powCoeffS B n • B + powCoeffT B n • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← sq,
      Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two B, smul_sub, smul_smul, smul_smul,
      powCoeffS_succ, powCoeffT_succ, add_smul, neg_mul, neg_smul,
      mul_comm (powCoeffS B n), mul_comm (powCoeffS B n)]
    abel

/-- The sequence `s_n` satisfies the characteristic recurrence of `B`. -/
theorem powCoeffS_recurrence (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffS B (n + 2) - B.trace * powCoeffS B (n + 1) + B.det * powCoeffS B n = 0 := by
  rw [powCoeffS_succ, powCoeffT_succ]
  ring

/-- The sequence `t_n` satisfies the characteristic recurrence of `B`. -/
theorem powCoeffT_recurrence (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffT B (n + 2) - B.trace * powCoeffT B (n + 1) + B.det * powCoeffT B n = 0 := by
  rw [powCoeffT_succ, powCoeffT_succ, powCoeffS_succ]
  ring

/-- Closed form `s_{n+1} = Q_n(tr B, det B)`. -/
theorem powCoeffS_succ_eq_lucasQ (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffS B (n + 1) = lucasQ n B.trace B.det := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp
  | more n ih0 ih1 =>
    have hrec := powCoeffS_recurrence B (n + 1)
    rw [lucasQ_add_two, ← ih0, ← ih1]
    linear_combination hrec

/-- Closed form `t_{n+2} = -det B * Q_n(tr B, det B)`. -/
theorem powCoeffT_add_two_eq_lucasQ (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    powCoeffT B (n + 2) = -B.det * lucasQ n B.trace B.det := by
  rw [powCoeffT_succ, powCoeffS_succ_eq_lucasQ]

/-- Identity `P_{n+2}(a, b) = a * Q_{n+1}(a, b) - 2 * b * Q_n(a, b)`. -/
theorem lucasP_add_two_eq (n : ℕ) (a b : R) :
    lucasP (n + 2) a b = a * lucasQ (n + 1) a b - 2 * b * lucasQ n a b := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
    ring
  | one =>
    simp
    ring
  | more n ih0 ih1 =>
    have hp := lucasP_add_two (n + 2) a b
    have hq1 := lucasQ_add_two n a b
    have hq2 := lucasQ_add_two (n + 1) a b
    change lucasP (n + 4) a b = a * lucasQ (n + 3) a b - 2 * b * lucasQ (n + 2) a b
    change lucasP (n + 3) a b = a * lucasQ (n + 2) a b - 2 * b * lucasQ (n + 1) a b at ih1
    rw [hp, ih1, ih0, hq2, hq1]
    ring

/-- Trace of the `n`-th power of a `2 × 2` matrix in terms of `P_n(tr B, det B)`. -/
theorem trace_pow_eq_lucasP (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (B ^ n).trace = lucasP n B.trace B.det := by
  match n with
  | 0 =>
    rw [pow_zero, Matrix.trace_one, Fintype.card_fin, lucasP_zero]
    simp
  | 1 =>
    rw [pow_one, lucasP_one]
  | n + 2 =>
    rw [pow_eq_powCoeffS_smul_add_powCoeffT B (n + 2), Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, powCoeffS_succ_eq_lucasQ,
      powCoeffT_add_two_eq_lucasQ, lucasP_add_two_eq]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring

end PowerReduction

/-! ### General `n`-th Root Inclusion Theorem -/

section NthRootTheorem

variable {K : Type*} [Field K]

/-- General `n`-th root inclusion theorem over any field `K`: for `2 ≤ n` and any non-scalar
`2 × 2` matrix `A`, every `n`-th root `B` of `A` satisfies `Q_{n-1}(tr B, det B) ≠ 0`,
`B = Q_{n-1}(a, b)⁻¹ • (A + (b * Q_{n-2}(a, b)) • 1)`, `b ^ n = det A`, and
`P_n(a, b) = tr A` for `a = tr B`, `b = det B`. -/
theorem nthRoots_subset_of_not_isScalarMatrix {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : ¬ IsScalarMatrix A) :
    {B : Matrix (Fin 2) (Fin 2) K | B ^ n = A} ⊆
      {B : Matrix (Fin 2) (Fin 2) K |
        ∃ a b : K, a = B.trace ∧ lucasQ (n - 1) a b ≠ 0 ∧
          B = (lucasQ (n - 1) a b)⁻¹ •
            (A + (b * lucasQ (n - 2) a b) • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
          b ^ n = A.det ∧ lucasP n a b = A.trace} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro B hB
  change B ^ (m + 2) = A at hB
  have hred : A = lucasQ (m + 1) B.trace B.det • B +
      (-B.det * lucasQ m B.trace B.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [← hB, pow_eq_powCoeffS_smul_add_powCoeffT B (m + 2), powCoeffS_succ_eq_lucasQ,
      powCoeffT_add_two_eq_lucasQ]
  have hden : lucasQ (m + 1) B.trace B.det ≠ 0 := by
    intro h0
    apply hA
    rw [isScalarMatrix_iff]
    refine ⟨-B.det * lucasQ m B.trace B.det, ?_⟩
    simpa [h0] using hred
  have hlin : A + (B.det * lucasQ m B.trace B.det) • (1 : Matrix (Fin 2) (Fin 2) K) =
      lucasQ (m + 1) B.trace B.det • B := by
    rw [hred, add_assoc, ← add_smul]
    have hzero : -B.det * lucasQ m B.trace B.det + B.det * lucasQ m B.trace B.det = 0 := by ring
    rw [hzero, zero_smul, add_zero]
  have hformula : B = (lucasQ (m + 1) B.trace B.det)⁻¹ •
      (A + (B.det * lucasQ m B.trace B.det) • (1 : Matrix (Fin 2) (Fin 2) K)) := by
    rw [hlin, smul_smul, inv_mul_cancel₀ hden, one_smul]
  refine ⟨B.trace, B.det, rfl, ?_, ?_, ?_, ?_⟩
  · simpa using hden
  · simpa using hformula
  · rw [← Matrix.det_pow, hB]
  · rw [← trace_pow_eq_lucasP B (m + 2), hB]

/-- Every `n`-th root (`2 ≤ n`) of a non-scalar `2 × 2` matrix `A` over a field `K` lies in
`Submodule.span K {A, 1}`. -/
theorem nthRoots_mem_span_of_not_isScalarMatrix {n : ℕ} (hn : 2 ≤ n)
    {A B : Matrix (Fin 2) (Fin 2) K} (hA : ¬ IsScalarMatrix A) (hB : B ^ n = A) :
    B ∈ Submodule.span K
      ({A, (1 : Matrix (Fin 2) (Fin 2) K)} : Set (Matrix (Fin 2) (Fin 2) K)) := by
  rcases nthRoots_subset_of_not_isScalarMatrix hn hA hB with ⟨a, b, _, _, hformula, _, _⟩
  rw [hformula]
  have hAmem : A ∈ Submodule.span K
      ({A, (1 : Matrix (Fin 2) (Fin 2) K)} : Set (Matrix (Fin 2) (Fin 2) K)) :=
    Submodule.subset_span (Set.mem_insert A _)
  have h1mem : (1 : Matrix (Fin 2) (Fin 2) K) ∈ Submodule.span K
      ({A, (1 : Matrix (Fin 2) (Fin 2) K)} : Set (Matrix (Fin 2) (Fin 2) K)) :=
    Submodule.subset_span (Set.mem_insert_of_mem A (Set.mem_singleton _))
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hAmem (Submodule.smul_mem _ _ h1mem))

/-- Specialization of the general `n`-th root inclusion theorem to `ZMod p` (`p` prime) for
`3 ≤ n` and any non-scalar `2 × 2` matrix `A`. -/
theorem nthRoots_subset_zmod {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : ∀ c : ZMod p, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    {B : Matrix (Fin 2) (Fin 2) (ZMod p) | B ^ n = A} ⊆
      {B : Matrix (Fin 2) (Fin 2) (ZMod p) |
        ∃ a b : ZMod p, a = B.trace ∧ lucasQ (n - 1) a b ≠ 0 ∧
          B = (lucasQ (n - 1) a b)⁻¹ •
            (A + (b * lucasQ (n - 2) a b) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ∧
          b ^ n = A.det ∧ lucasP n a b = A.trace} := by
  have hnotscal : ¬ IsScalarMatrix A := by
    rw [isScalarMatrix_iff]
    push Not
    exact hA
  exact nthRoots_subset_of_not_isScalarMatrix (by omega) hnotscal

end NthRootTheorem

end Papers.arxiv_2307_13873
