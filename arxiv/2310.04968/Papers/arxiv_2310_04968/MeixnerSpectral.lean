module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2310_04968.EigenSystem
public import Papers.arxiv_2310_04968.MvMeixnerOrthogonality
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Weighted $L^2(W)$ Symmetry, Completeness, and Singular Orthogonal Eigenbases

Lean 4 formalization of the weighted $L^2(W)$ inner product, self-adjointness of
$\widetilde{\mathcal{H}}$, polynomial completeness, and existence of a
complete orthogonal polynomial eigenbasis in the singular coalescing-parameter regime from
Sections 5.2, 5.4, and 5.6 of Ryu Sasaki, *Multivariate Meixner
polynomials as Birth and Death polynomials* (`arXiv:2310.04968v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_04968.meixnerInner`: weighted $L^2(W)$ inner product on
  `MvPolynomial (Fin n) ℝ`, with `meixnerInner_mvMeixnerDiffOpPoly_symm` and
  `meixnerInner_eq_zero_of_eigenpoly_ne`.
* `Papers.arxiv_2310_04968.linearIndependent_mvMeixnerPoly`,
  `Papers.arxiv_2310_04968.span_mvMeixnerPoly_eq_restrictTotalDegree`,
  `Papers.arxiv_2310_04968.span_mvMeixnerPoly_eq_top`,
  `Papers.arxiv_2310_04968.isEigenpolynomial_iff_mem_span_spectrum`: completeness theorem.
* `Papers.arxiv_2310_04968.exists_orthogonal_eigenpoly_basis_restrictTotalDegree`,
  `Papers.arxiv_2310_04968.exists_complete_orthogonal_eigenpoly_family`: orthogonal polynomial
  eigenbases on `MvPolynomial.restrictTotalDegree (Fin n) ℝ M` and across $\mathbb{N}_0^n$
  without parameter distinctness.

## Source correspondence

* Section 5.2 (`\label{HtMeix}`, `main.tex` lines 516–532) and Section 5.4 (`\label{eigproof}`,
  `main.tex` lines 760–767): `meixnerInner`, `meixnerInner_self_mvMeixnerDiffOpPoly_nonneg`,
  `meixnerInner_mvMeixnerDiffOpPoly_symm`, `meixnerInner_eq_zero_of_eigenpoly_ne`,
  `linearIndependent_mvMeixnerPoly`, `span_mvMeixnerPoly_eq_restrictTotalDegree`,
  `span_mvMeixnerPoly_eq_top`, `isEigenpolynomial_iff_mem_span_spectrum`.
* Section 5.6 (`\label{theo:sing}`, `main.tex` lines 939–953):
  `exists_orthogonal_eigenpoly_basis_restrictTotalDegree`,
  `exists_complete_orthogonal_eigenpoly_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04968

open Finset MvPolynomial

/-! ### Weighted $L^2(W)$ Inner Product and Symmetry of $\widetilde{\mathcal{H}}$ -/

section WeightedInnerProduct

variable {n : ℕ}

/-- Weighted $L^2(W)$ inner product
$\langle P, Q \rangle_W = \sum_{\mathbf{x} \in \mathbb{N}_0^n}
W(\beta, \mathbf{c}; \mathbf{x}) P(\mathbf{x}) Q(\mathbf{x})$
on `MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def meixnerInner (β : ℝ) (c : Fin n → ℝ)
    (P Q : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑' x : Fin n → ℕ,
    mvMeixnerWeight β c x * MvPolynomial.eval (fun i ↦ (x i : ℝ)) P *
      MvPolynomial.eval (fun i ↦ (x i : ℝ)) Q

/-- Defining formula for `meixnerInner`. -/
theorem meixnerInner_def (β : ℝ) (c : Fin n → ℝ) (P Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P Q =
      ∑' x : Fin n → ℕ,
        mvMeixnerWeight β c x * MvPolynomial.eval (fun i ↦ (x i : ℝ)) P *
          MvPolynomial.eval (fun i ↦ (x i : ℝ)) Q :=
  rfl

/-- Symmetry of `meixnerInner`. -/
theorem meixnerInner_comm (β : ℝ) (c : Fin n → ℝ) (P Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P Q = meixnerInner β c Q P := by
  rw [meixnerInner_def, meixnerInner_def]; exact tsum_congr fun x ↦ by ring

/-- Left zero vanishes under `meixnerInner`. -/
@[simp] theorem meixnerInner_zero_left (β : ℝ) (c : Fin n → ℝ) (Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c 0 Q = 0 := by simp [meixnerInner_def]

/-- Right zero vanishes under `meixnerInner`. -/
@[simp] theorem meixnerInner_zero_right (β : ℝ) (c : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P 0 = 0 := by simp [meixnerInner_def]

/-- Left additivity of `meixnerInner`. -/
theorem meixnerInner_add_left {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P₁ P₂ Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c (P₁ + P₂) Q = meixnerInner β c P₁ Q + meixnerInner β c P₂ Q := by
  rw [meixnerInner_def, meixnerInner_def, meixnerInner_def,
    ← (summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum P₁ Q).tsum_add
      (summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum P₂ Q)]
  exact tsum_congr fun x ↦ by simp only [map_add]; ring

/-- Right additivity of `meixnerInner`. -/
theorem meixnerInner_add_right {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P Q₁ Q₂ : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P (Q₁ + Q₂) = meixnerInner β c P Q₁ + meixnerInner β c P Q₂ := by
  rw [meixnerInner_comm, meixnerInner_add_left hβ hc0 hc_sum, meixnerInner_comm β c Q₁,
    meixnerInner_comm β c Q₂]

/-- Left scalar linearity of `meixnerInner`. -/
theorem meixnerInner_smul_left (β : ℝ) (c : Fin n → ℝ) (r : ℝ)
    (P Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c (r • P) Q = r * meixnerInner β c P Q := by
  rw [meixnerInner_def, meixnerInner_def, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp only [smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; ring

/-- Right scalar linearity of `meixnerInner`. -/
theorem meixnerInner_smul_right (β : ℝ) (c : Fin n → ℝ) (r : ℝ)
    (P Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P (r • Q) = r * meixnerInner β c P Q := by
  rw [meixnerInner_comm, meixnerInner_smul_left, meixnerInner_comm]

/-- Left finite-sum linearity of `meixnerInner`. -/
theorem meixnerInner_sum_left {ι : Type*} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) (Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c (∑ i ∈ s, f i) Q = ∑ i ∈ s, meixnerInner β c (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, meixnerInner_add_left hβ hc0 hc_sum, ih, Finset.sum_insert ha]

/-- Nonnegativity of `meixnerInner β c P P`. -/
theorem meixnerInner_self_nonneg {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i ≤ 1)
    (P : MvPolynomial (Fin n) ℝ) :
    0 ≤ meixnerInner β c P P := by
  rw [meixnerInner_def]
  refine tsum_nonneg fun x ↦ ?_
  rw [mul_assoc]
  exact mul_nonneg (mvMeixnerWeight_nonneg hβ hc0 hc_sum x) (mul_self_nonneg _)

/-- Positive definiteness of `meixnerInner`: when `0 < β`, `∀ i, 0 < c i`, and `∑ i, c i < 1`,
`meixnerInner β c P P = 0` if and only if `P = 0`. -/
theorem meixnerInner_self_eq_zero_iff {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P P = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ mvPolynomial_eq_zero_of_eval_natCast fun x ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hc0 : ∀ i : Fin n, 0 ≤ c i := fun i ↦ (hc_pos i).le
  have hsum := summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum P P
  have hnn : ∀ y : Fin n → ℕ,
      0 ≤ mvMeixnerWeight β c y * MvPolynomial.eval (fun i ↦ (y i : ℝ)) P *
        MvPolynomial.eval (fun i ↦ (y i : ℝ)) P := fun y ↦ by
    rw [mul_assoc]
    exact mul_nonneg (mvMeixnerWeight_nonneg hβ hc0 hc_sum.le y) (mul_self_nonneg _)
  rw [meixnerInner_def] at h0
  have hx : mvMeixnerWeight β c x * MvPolynomial.eval (fun i ↦ (x i : ℝ)) P *
      MvPolynomial.eval (fun i ↦ (x i : ℝ)) P = 0 :=
    le_antisymm (h0 ▸ hsum.le_tsum x (fun y _ ↦ hnn y)) (hnn x)
  rw [mul_assoc] at hx
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
    (mvMeixnerWeight_pos hβ hc_pos hc_sum x).ne')

private lemma eval_aeval_shift_natCast (j : Fin n) (x : Fin n → ℕ)
    (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ))
        (MvPolynomial.aeval (fun k : Fin n ↦ MvPolynomial.X k + if k = j then 1 else 0) P) =
      MvPolynomial.eval (fun i : Fin n ↦ ((x + (Pi.single j 1 : Fin n → ℕ)) i : ℝ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, map_add, eval_X, hp]; congr 1
    by_cases hkj : k = j <;> simp [hkj]

private lemma deathRate_mul_eval_aeval_sub_natCast (c : Fin n → ℝ) (j : Fin n) (x : Fin n → ℕ)
    (P : MvPolynomial (Fin n) ℝ) :
    meixnerDeathRate c j x * MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ))
        (MvPolynomial.aeval (fun k : Fin n ↦ MvPolynomial.X k - if k = j then 1 else 0) P) =
      meixnerDeathRate c j x * latticeShiftDown j
        (fun y : Fin n → ℕ ↦ MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ)) P) x := by
  by_cases hxj : x j = 0
  · simp [meixnerDeathRate_apply, hxj]
  · congr 1; rw [latticeShiftDown_of_ne_zero j _ hxj]
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, aeval_X, map_sub, eval_X, hp]; congr 1
      by_cases hkj : k = j
      · subst hkj; simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hxj)]
      · simp [hkj]

private lemma meixnerInner_mvMeixnerDiffOpPoly_eq_dirichlet {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P (mvMeixnerDiffOpPoly β c Q) =
      ∑ j : Fin n, ∑' x : Fin n → ℕ,
        mvMeixnerWeight β c x * meixnerBirthRate β j x *
          (MvPolynomial.eval (fun i ↦ (x i : ℝ)) P -
            MvPolynomial.eval (fun i ↦ ((x + (Pi.single j 1 : Fin n → ℕ)) i : ℝ)) P) *
          (MvPolynomial.eval (fun i ↦ (x i : ℝ)) Q -
            MvPolynomial.eval (fun i ↦ ((x + (Pi.single j 1 : Fin n → ℕ)) i : ℝ)) Q) := by
  have hc0 : ∀ i : Fin n, 0 ≤ c i := fun i ↦ (hc_pos i).le
  have hDB := satisfiesDetailedBalance_meixner β (fun i ↦ (hc_pos i).ne')
  let p : (Fin n → ℕ) → ℝ := fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) P
  let q : (Fin n → ℕ) → ℝ := fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) Q
  let LB : MvPolynomial (Fin n) ℝ := MvPolynomial.C β + ∑ i : Fin n, MvPolynomial.X i
  let LD : Fin n → MvPolynomial (Fin n) ℝ := fun j ↦ MvPolynomial.C (c j)⁻¹ * MvPolynomial.X j
  let shUp (S : MvPolynomial (Fin n) ℝ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval
      (fun k : Fin n ↦ MvPolynomial.X k + if k = j then (1 : MvPolynomial (Fin n) ℝ) else 0) S
  let shDn (S : MvPolynomial (Fin n) ℝ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval
      (fun k : Fin n ↦ MvPolynomial.X k - if k = j then (1 : MvPolynomial (Fin n) ℝ) else 0) S
  let f1 (j : Fin n) (x : Fin n → ℕ) :=
    mvMeixnerWeight β c x * meixnerBirthRate β j x * p x * (q x - q (x + Pi.single j 1))
  let f2 (j : Fin n) (x : Fin n → ℕ) :=
    mvMeixnerWeight β c x * meixnerDeathRate c j x * p x * (q x - latticeShiftDown j q x)
  let g1 (j : Fin n) (x : Fin n → ℕ) :=
    mvMeixnerWeight β c x * meixnerBirthRate β j x * p (x + Pi.single j 1) *
      (q (x + Pi.single j 1) - q x)
  have hs_f1 (j : Fin n) : Summable (f1 j) :=
    (summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (LB * P) (Q - shUp Q j)).congr fun x ↦ by
      simp only [f1, p, q, LB, shUp, map_add, map_mul, map_sub, map_sum, MvPolynomial.eval_C,
        MvPolynomial.eval_X, eval_aeval_shift_natCast, meixnerBirthRate_apply]; ring
  have hs_f2 (j : Fin n) : Summable (f2 j) :=
    (summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (LD j * P) (Q - shDn Q j)).congr fun x ↦ by
      have hd := deathRate_mul_eval_aeval_sub_natCast c j x Q
      rw [meixnerDeathRate_apply] at hd
      simp only [f2, p, q, LD, shDn, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
        meixnerDeathRate_apply]
      linear_combination -(mvMeixnerWeight β c x * MvPolynomial.eval (fun i ↦ (x i : ℝ)) P) * hd
  have hs_g1 (j : Fin n) : Summable (g1 j) :=
    (summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (LB * shUp P j) (shUp Q j - Q)).congr
      fun x ↦ by
        simp only [g1, p, q, LB, shUp, map_add, map_mul, map_sub, map_sum, MvPolynomial.eval_C,
          MvPolynomial.eval_X, eval_aeval_shift_natCast, meixnerBirthRate_apply]; ring
  have hshift (j : Fin n) : (∑' x : Fin n → ℕ, f2 j x) = ∑' x : Fin n → ℕ, g1 j x := by
    have htr := tsum_mul_latticeShiftUp j (f2 j) (fun _ ↦ (1 : ℝ))
    have hL : (∑' x : Fin n → ℕ, 1 * latticeShiftUp j (f2 j) x) = ∑' x, g1 j x :=
      tsum_congr fun x ↦ by
        have hdb := hDB j x
        rw [one_mul, latticeShiftUp_apply]; simp only [f2, g1, latticeShiftDown_add_single]
        linear_combination (p (x + Pi.single j 1) * (q (x + Pi.single j 1) - q x)) * (-hdb)
    have hR : (∑' y : Fin n → ℕ, latticeShiftDown j (fun _ ↦ (1 : ℝ)) y * f2 j y) =
        ∑' y, f2 j y := tsum_congr fun y ↦ by
      by_cases hy : y j = 0 <;> simp [f2, meixnerDeathRate_apply, hy]
    linarith [htr, hL, hR]
  rw [meixnerInner_def]
  have hbody : (fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * p x *
        MvPolynomial.eval (fun i ↦ (x i : ℝ)) (mvMeixnerDiffOpPoly β c Q)) =
      fun x ↦ ∑ j : Fin n, (f1 j x + f2 j x) := funext fun x ↦ by
    rw [eval_natCast_mvMeixnerDiffOpPoly, bdDiffOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f1, f2, p, q]; ring
  change (∑' x : Fin n → ℕ, mvMeixnerWeight β c x * p x *
    MvPolynomial.eval (fun i ↦ (x i : ℝ)) (mvMeixnerDiffOpPoly β c Q)) = _
  rw [hbody, Summable.tsum_finsetSum fun j _ ↦ (hs_f1 j).add (hs_f2 j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hs_f1 j).tsum_add (hs_f2 j), hshift j, ← (hs_f1 j).tsum_add (hs_g1 j)]
  exact tsum_congr fun x ↦ by dsimp only [f1, g1, p, q]; ring

/-- Weighted $L^2(W)$ nonnegativity (positive semi-definiteness) of `mvMeixnerDiffOpPoly β c`. -/
theorem meixnerInner_self_mvMeixnerDiffOpPoly_nonneg {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P : MvPolynomial (Fin n) ℝ) :
    0 ≤ meixnerInner β c P (mvMeixnerDiffOpPoly β c P) := by
  rw [meixnerInner_mvMeixnerDiffOpPoly_eq_dirichlet hβ hc_pos hc_sum P P]
  refine Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun x ↦ ?_
  rw [mul_assoc _ (_ - _) (_ - _)]
  exact mul_nonneg (mul_nonneg (mvMeixnerWeight_pos hβ hc_pos hc_sum x).le
    ((isBirthDeathRates_meixner hβ hc_pos).B_pos j x).le) (mul_self_nonneg _)

/-- Self-adjointness of `mvMeixnerDiffOpPoly β c` with respect to `meixnerInner β c`,
holding for ALL parameters `0 < β`, `0 < c i`, `∑ i, c i < 1` without requiring `c` to be
injective (`main.tex` lines 531–532, 765–766). -/
theorem meixnerInner_mvMeixnerDiffOpPoly_symm {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P Q : MvPolynomial (Fin n) ℝ) :
    meixnerInner β c P (mvMeixnerDiffOpPoly β c Q) =
      meixnerInner β c (mvMeixnerDiffOpPoly β c P) Q := by
  rw [meixnerInner_mvMeixnerDiffOpPoly_eq_dirichlet hβ hc_pos hc_sum P Q,
    meixnerInner_comm β c (mvMeixnerDiffOpPoly β c P) Q,
    meixnerInner_mvMeixnerDiffOpPoly_eq_dirichlet hβ hc_pos hc_sum Q P]
  exact Finset.sum_congr rfl fun j _ ↦ tsum_congr fun x ↦ by ring

/-- Eigenpolynomials of `mvMeixnerDiffOpPoly β c` with distinct eigenvalues are orthogonal in
$L^2(W)$ (without requiring `Function.Injective c`). -/
theorem meixnerInner_eq_zero_of_eigenpoly_ne {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {P Q : MvPolynomial (Fin n) ℝ} {lam₁ lam₂ : ℝ}
    (hP : mvMeixnerDiffOpPoly β c P = MvPolynomial.C lam₁ * P)
    (hQ : mvMeixnerDiffOpPoly β c Q = MvPolynomial.C lam₂ * Q)
    (hne : lam₁ ≠ lam₂) :
    meixnerInner β c P Q = 0 := by
  have hsymm := meixnerInner_mvMeixnerDiffOpPoly_symm hβ hc_pos hc_sum P Q
  rw [hP, hQ, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
    meixnerInner_smul_left, meixnerInner_smul_right] at hsymm
  exact (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * meixnerInner β c P Q = 0)).resolve_left
    (sub_ne_zero.mpr hne)

end WeightedInnerProduct

/-! ### Completeness Theorem -/

section Completeness

variable {n : ℕ}

private lemma linearIndependent_of_meixnerInner_orthonormal {ι : Type*} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {v : ι → MvPolynomial (Fin n) ℝ}
    (hortho : ∀ i j : ι, i ≠ j → meixnerInner β c (v i) (v j) = 0)
    (hdiag : ∀ i : ι, meixnerInner β c (v i) (v i) ≠ 0) :
    LinearIndependent ℝ v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  have hinner : meixnerInner β c (∑ i ∈ s, g i • v i) (v i₀) = 0 := by
    rw [hg, meixnerInner_zero_left]
  rw [meixnerInner_sum_left hβ (fun i ↦ (hc_pos i).le) hc_sum] at hinner
  simp_rw [meixnerInner_smul_left] at hinner
  have hterm : ∑ i ∈ s, g i * meixnerInner β c (v i) (v i₀) =
      g i₀ * meixnerInner β c (v i₀) (v i₀) :=
    Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hortho i i₀ hi, mul_zero])
      (fun h ↦ (h hi₀).elim)
  rw [hterm] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right (hdiag i₀)

/-- Linear independence of multivariate Meixner polynomials for any `IsIlievParam c u`. -/
theorem linearIndependent_mvMeixnerPoly_of_isIlievParam {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    LinearIndependent ℝ (fun m : Fin n → ℕ ↦ mvMeixnerPoly β u m) := by
  refine linearIndependent_of_meixnerInner_orthonormal hβ hc_pos hc_sum (fun m m' hne ↦ ?_)
    (fun m ↦ ?_)
  · rw [meixnerInner_def,
      tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam hβ hc_pos hc_sum hu m m']
    simp [hne.symm]
  · rw [meixnerInner_def,
      tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam hβ hc_pos hc_sum hu m m]
    simp only [↓reduceIte, ne_eq, one_div, inv_eq_zero]
    exact (mvMeixnerDualWeight_pos hβ (mvMeixnerDualParam_pos hc_pos hc_sum u) m).ne'

/-- Linear independence of the canonical multivariate Meixner polynomials. -/
theorem linearIndependent_mvMeixnerPoly {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) :
    LinearIndependent ℝ (fun m : Fin n → ℕ ↦ mvMeixnerPoly β (canonicalMeixnerParam c) m) :=
  linearIndependent_mvMeixnerPoly_of_isIlievParam hβ hc_pos hc_sum
    (isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj)

private noncomputable def vecLeEquivFinsuppLe (n M : ℕ) :
    {m : Fin n → ℕ // ∑ i : Fin n, m i ≤ M} ≃ {s : Fin n →₀ ℕ // s.degree ≤ M} where
  toFun m := ⟨Finsupp.equivFunOnFinite.symm m.1, by
    simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using m.2⟩
  invFun s := ⟨s.1, by simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using s.2⟩
  left_inv _ := Subtype.ext (Finsupp.equivFunOnFinite.right_inv _)
  right_inv _ := Subtype.ext (Finsupp.equivFunOnFinite.left_inv _)

private lemma finite_restrictTotalDegree (n M : ℕ) :
    Module.Finite ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M) := by
  classical
  let _ : Fintype {m : Fin n → ℕ // ∑ i : Fin n, m i ≤ M} :=
    Fintype.subtype (finVecSumLe n M) fun _ ↦ mem_finVecSumLe
  let _ : Fintype {s : Fin n →₀ ℕ // s.degree ≤ M} := Fintype.ofEquiv _ (vecLeEquivFinsuppLe n M)
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ M)

private lemma finrank_restrictTotalDegree_eq_card_finVecSumLe (n M : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M) =
      (finVecSumLe n M).card := by
  classical
  let _ : Fintype {m : Fin n → ℕ // ∑ i : Fin n, m i ≤ M} :=
    Fintype.subtype (finVecSumLe n M) fun _ ↦ mem_finVecSumLe
  let _ : Fintype {s : Fin n →₀ ℕ // s.degree ≤ M} := Fintype.ofEquiv _ (vecLeEquivFinsuppLe n M)
  have hcard : Fintype.card {s : Fin n →₀ ℕ // s.degree ≤ M} = (finVecSumLe n M).card :=
    (Fintype.card_congr (vecLeEquivFinsuppLe n M).symm).trans
      (Fintype.subtype_card (finVecSumLe n M) fun _ ↦ mem_finVecSumLe)
  exact (Module.finrank_eq_card_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ M)).trans
    hcard

private lemma span_restrictTotalDegree_of_linearIndependent {n M : ℕ}
    (Q : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ m : Fin n → ℕ, (Q m).totalDegree ≤ ∑ i : Fin n, m i)
    (hlin : LinearIndependent ℝ Q) :
    Submodule.span ℝ ((fun m : {m : Fin n → ℕ // ∑ i, m i ≤ M} ↦ Q m.1) '' Set.univ) =
      MvPolynomial.restrictTotalDegree (Fin n) ℝ M := by
  classical
  let _ : Fintype {m : Fin n → ℕ // ∑ i : Fin n, m i ≤ M} :=
    Fintype.subtype (finVecSumLe n M) fun _ ↦ mem_finVecSumLe
  let V := MvPolynomial.restrictTotalDegree (Fin n) ℝ M
  have _ : Module.Finite ℝ V := finite_restrictTotalDegree n M
  let v : {m : Fin n → ℕ // ∑ i : Fin n, m i ≤ M} → V := fun m ↦
    ⟨Q m.1, (MvPolynomial.mem_restrictTotalDegree (Fin n) M (Q m.1)).mpr ((hdeg m.1).trans m.2)⟩
  have hv_lin : LinearIndependent ℝ v :=
    (hlin.comp Subtype.val Subtype.val_injective).of_comp V.subtype
  have hcard : Fintype.card {m : Fin n → ℕ // ∑ i : Fin n, m i ≤ M} = Module.finrank ℝ V := by
    rw [Fintype.subtype_card (finVecSumLe n M) _, finrank_restrictTotalDegree_eq_card_finVecSumLe]
  have hmap := congrArg (Submodule.map V.subtype) (hv_lin.span_eq_top_of_card_eq_finrank' hcard)
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hmap
  simpa [Set.image_univ, Function.comp_def, v] using hmap

/-- Degree-slice completeness for any `IsIlievParam c u`. -/
theorem span_mvMeixnerPoly_eq_restrictTotalDegree_of_isIlievParam {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (M : ℕ) :
    Submodule.span ℝ
        ((fun m : {m : Fin n → ℕ // ∑ i, m i ≤ M} ↦ mvMeixnerPoly β u m.1) '' Set.univ) =
      MvPolynomial.restrictTotalDegree (Fin n) ℝ M :=
  span_restrictTotalDegree_of_linearIndependent (mvMeixnerPoly β u)
    (totalDegree_mvMeixnerPoly_le β u)
    (linearIndependent_mvMeixnerPoly_of_isIlievParam hβ hc_pos hc_sum hu)

/-- Degree-slice completeness for the canonical multivariate Meixner
polynomials. -/
theorem span_mvMeixnerPoly_eq_restrictTotalDegree {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (M : ℕ) :
    Submodule.span ℝ ((fun m : {m : Fin n → ℕ // ∑ i, m i ≤ M} ↦
        mvMeixnerPoly β (canonicalMeixnerParam c) m.1) '' Set.univ) =
      MvPolynomial.restrictTotalDegree (Fin n) ℝ M :=
  span_mvMeixnerPoly_eq_restrictTotalDegree_of_isIlievParam hβ hc_pos hc_sum
    (isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj) M

private lemma span_eq_top_of_span_restrictTotalDegree
    (Q : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ)
    (hspan : ∀ M : ℕ, Submodule.span ℝ
        ((fun m : {m : Fin n → ℕ // ∑ i, m i ≤ M} ↦ Q m.1) '' Set.univ) =
      MvPolynomial.restrictTotalDegree (Fin n) ℝ M) :
    Submodule.span ℝ (Set.range Q) = ⊤ := by
  rw [eq_top_iff]; intro P _
  have hmem : P ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ P.totalDegree :=
    (MvPolynomial.mem_restrictTotalDegree (Fin n) P.totalDegree P).mpr le_rfl
  rw [← hspan P.totalDegree] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨m, -, rfl⟩; exact ⟨m.1, rfl⟩

/-- Global polynomial completeness for any `IsIlievParam c u`. -/
theorem span_mvMeixnerPoly_eq_top_of_isIlievParam {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    Submodule.span ℝ (Set.range (mvMeixnerPoly β u)) = ⊤ :=
  span_eq_top_of_span_restrictTotalDegree (mvMeixnerPoly β u)
    (span_mvMeixnerPoly_eq_restrictTotalDegree_of_isIlievParam hβ hc_pos hc_sum hu)

/-- Global polynomial completeness: the canonical multivariate Meixner
polynomials span all of `MvPolynomial (Fin n) ℝ`. -/
theorem span_mvMeixnerPoly_eq_top {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) :
    Submodule.span ℝ (Set.range (mvMeixnerPoly β (canonicalMeixnerParam c))) = ⊤ :=
  span_mvMeixnerPoly_eq_top_of_isIlievParam hβ hc_pos hc_sum
    (isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj)

/-- Complete eigenpolynomial characterization: under `0 < β`, `0 < c i`,
`∑ i, c i < 1`, and `Function.Injective c`, a polynomial `P` satisfies
$\widetilde{\mathcal{H}} P = \lambda P$ if and only if $P$ lies in the span of the multivariate
Meixner polynomials $P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{X})$ with
$\mathcal{E}(\mathbf{m}) = \lambda$. -/
theorem isEigenpolynomial_iff_mem_span_spectrum {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (lam : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    mvMeixnerDiffOpPoly β c P = MvPolynomial.C lam * P ↔
      P ∈ Submodule.span ℝ
        (mvMeixnerPoly β (canonicalMeixnerParam c) ''
          {m : Fin n → ℕ | meixnerSpectrum c m = lam}) := by
  let u := canonicalMeixnerParam c
  constructor
  · intro heig
    have hP_mem : P ∈ Submodule.span ℝ (Set.range (mvMeixnerPoly β u)) := by
      rw [span_mvMeixnerPoly_eq_top hβ hc_pos hc_sum hc_inj]; trivial
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_mem
    have hzero :
        (∑ m ∈ f.support, (f m * (meixnerSpectrum c m - lam)) • mvMeixnerPoly β u m) = 0 := by
      rw [← sub_eq_zero.mpr heig]
      conv_rhs =>
        rw [← hf, Finsupp.sum, map_sum, ← MvPolynomial.smul_eq_C_mul, Finset.smul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, mvMeixnerDiffOpPoly_mvMeixnerPoly hβ hc_pos hc_sum hc_inj m,
        ← MvPolynomial.smul_eq_C_mul, smul_smul, smul_smul, mul_comm lam, ← sub_smul, ← mul_sub]
    have hcoeff := (linearIndependent_iff'.mp
      (linearIndependent_mvMeixnerPoly hβ hc_pos hc_sum hc_inj))
      f.support (fun m ↦ f m * (meixnerSpectrum c m - lam)) hzero
    rw [← hf, Finsupp.sum]
    refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨m, sub_eq_zero.mp
      ((mul_eq_zero.mp (hcoeff m hm)).resolve_left (Finsupp.mem_support_iff.mp hm)), rfl⟩
  · intro hmem
    induction hmem using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, hm, rfl⟩ := h
      rw [← Set.mem_ofPred_eq.mp hm]
      exact mvMeixnerDiffOpPoly_mvMeixnerPoly hβ hc_pos hc_sum hc_inj m
    | zero => simp
    | add _ _ _ _ hp hq => simp [map_add, mul_add, hp, hq]
    | smul a _ _ hp =>
      rw [map_smul, hp, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, smul_comm]

end Completeness

/-! ### Singular Case Orthogonal Eigenbasis -/

section SingularSpectrum

/-- Private wrapper around `MvPolynomial.restrictTotalDegree (Fin n) ℝ M` used locally to build
a finite-dimensional inner product space from `meixnerInner` without registering any orphan
instance on `MvPolynomial.restrictTotalDegree`. -/
private structure MeixnerPolySubspace (n M : ℕ) where
  val : MvPolynomial.restrictTotalDegree (Fin n) ℝ M

private def meixnerPolySubspaceRawEquiv (n M : ℕ) :
    MeixnerPolySubspace n M ≃ MvPolynomial.restrictTotalDegree (Fin n) ℝ M where
  toFun p := p.val
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instAddCommGroupMeixnerPolySubspace (n M : ℕ) :
    AddCommGroup (MeixnerPolySubspace n M) :=
  (meixnerPolySubspaceRawEquiv n M).addCommGroup

private noncomputable instance instModuleMeixnerPolySubspace (n M : ℕ) :
    Module ℝ (MeixnerPolySubspace n M) :=
  (meixnerPolySubspaceRawEquiv n M).addEquiv.module ℝ

private noncomputable def meixnerPolySubspaceEquiv (n M : ℕ) :
    MeixnerPolySubspace n M ≃ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin n) ℝ M :=
  (meixnerPolySubspaceRawEquiv n M).addEquiv.linearEquiv ℝ

private lemma finiteDimensional_meixnerPolySubspace (n M : ℕ) :
    Module.Finite ℝ (MeixnerPolySubspace n M) := by
  have _ := finite_restrictTotalDegree n M
  exact (meixnerPolySubspaceEquiv n M).symm.finiteDimensional

@[instance_reducible]
private noncomputable def meixnerPolySubspaceCore {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (M : ℕ) : InnerProductSpace.Core ℝ (MeixnerPolySubspace n M) where
  inner p q := meixnerInner β c (p.val : MvPolynomial (Fin n) ℝ) q.val
  conj_inner_symm p q := by
    simp only [starRingEnd_apply, star_trivial]; exact meixnerInner_comm β c q.val p.val
  re_inner_nonneg p := by
    simp only [RCLike.re_to_real]
    exact meixnerInner_self_nonneg hβ (fun i ↦ (hc_pos i).le) hc_sum.le p.val
  add_left p q r := meixnerInner_add_left hβ (fun i ↦ (hc_pos i).le) hc_sum p.val q.val r.val
  smul_left p q r := by
    simp only [starRingEnd_apply, star_trivial]; exact meixnerInner_smul_left β c r p.val q.val
  definite p hp := by
    have h0 := (meixnerInner_self_eq_zero_iff hβ hc_pos hc_sum p.val).mp hp
    cases p; congr 1; exact Subtype.ext h0

private noncomputable def meixnerDiffOpEnd {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (M : ℕ) :
    MeixnerPolySubspace n M →ₗ[ℝ] MeixnerPolySubspace n M :=
  (meixnerPolySubspaceEquiv n M).symm.toLinearMap ∘ₗ
    ((mvMeixnerDiffOpPoly β c).restrict fun _ hp ↦
      mvMeixnerDiffOpPoly_mem_restrictTotalDegree β c M hp) ∘ₗ
    (meixnerPolySubspaceEquiv n M).toLinearMap

private structure OrthoSliceData {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (d : ℕ)
    (U : Submodule ℝ (MeixnerPolySubspace n d)) (ι : Type*) where
  vec : ι → MvPolynomial (Fin n) ℝ
  lam : ι → ℝ
  eig : ∀ i, mvMeixnerDiffOpPoly β c (vec i) = MvPolynomial.C (lam i) * vec i
  mem : ∀ i, vec i ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d
  ortho_ne : ∀ i j, i ≠ j → meixnerInner β c (vec i) (vec j) = 0
  ortho_self : ∀ i, meixnerInner β c (vec i) (vec i) = 1
  perp : ∀ i (p : MeixnerPolySubspace n d), p ∈ U →
    meixnerInner β c (p.val : MvPolynomial (Fin n) ℝ) (vec i) = 0

private noncomputable def buildOrthoEigenbasis {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (d : ℕ) (U : Submodule ℝ (MeixnerPolySubspace n d))
    (hU_inv : ∀ p ∈ U, meixnerDiffOpEnd β c d p ∈ U) (ι : Type*) [Fintype ι]
    (hdim_sum : Module.finrank ℝ U + Fintype.card ι =
      Module.finrank ℝ (MeixnerPolySubspace n d)) :
    OrthoSliceData β c d U ι := by
  classical
  let core := meixnerPolySubspaceCore hβ hc_pos hc_sum d
  let _ : InnerProductSpace.Core ℝ (MeixnerPolySubspace n d) := core
  let _ : NormedAddCommGroup (MeixnerPolySubspace n d) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (MeixnerPolySubspace n d) := InnerProductSpace.ofCore core.toCore
  have _ : FiniteDimensional ℝ (MeixnerPolySubspace n d) :=
    finiteDimensional_meixnerPolySubspace n d
  let T := meixnerDiffOpEnd β c d
  have hT : T.IsSymmetric := fun p q ↦
    (meixnerInner_mvMeixnerDiffOpPoly_symm hβ hc_pos hc_sum p.val q.val).symm
  let W := Uᗮ
  have hW_inv : ∀ p ∈ W, T p ∈ W := fun p hp q hq ↦ by
    have hsym : @inner ℝ (MeixnerPolySubspace n d) _ q (T p) =
        @inner ℝ (MeixnerPolySubspace n d) _ (T q) p := (hT q p).symm
    rw [hsym]; exact hp (T q) (hU_inv q hq)
  let TW : W →ₗ[ℝ] W := T.restrict hW_inv
  have hTW : TW.IsSymmetric := hT.restrict_invariant hW_inv
  have hdim_W : Module.finrank ℝ W = Fintype.card ι :=
    Submodule.finrank_add_finrank_orthogonal' hdim_sum
  let bW := hTW.eigenvectorBasis hdim_W
  let e := Fintype.equivFin ι
  refine ⟨fun i ↦ ((bW (e i) : MeixnerPolySubspace n d).val : MvPolynomial (Fin n) ℝ),
    fun i ↦ hTW.eigenvalues hdim_W (e i), fun i ↦ ?_,
    fun i ↦ ((bW (e i) : MeixnerPolySubspace n d).val).2,
    fun i j hij ↦ ?_, fun i ↦ ?_, fun i p hp ↦ (bW (e i)).2 p hp⟩
  · have happly := congrArg
      (fun w : W ↦ ((w : MeixnerPolySubspace n d).val : MvPolynomial (Fin n) ℝ))
      (hTW.apply_eigenvectorBasis hdim_W (e i))
    rw [← MvPolynomial.smul_eq_C_mul]
    exact happly
  · have horth := orthonormal_iff_ite.mp bW.orthonormal (e i) (e j)
    simp only [e.injective.ne hij, ↓reduceIte] at horth
    exact horth
  · have horth := orthonormal_iff_ite.mp bW.orthonormal (e i) (e i)
    simp only [↓reduceIte] at horth
    exact horth

/-- Existence of an $L^2(W)$-orthonormal eigenpolynomial basis of
`MvPolynomial.restrictTotalDegree (Fin n) ℝ M` for `mvMeixnerDiffOpPoly β c` without assuming
distinctness of `{c i}`. -/
theorem exists_orthogonal_eigenpoly_basis_restrictTotalDegree {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (M : ℕ) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M)))
        ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M))
      (lam : Fin (Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M)) → ℝ),
      (∀ i, mvMeixnerDiffOpPoly β c (b i : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.C (lam i) * (b i : MvPolynomial (Fin n) ℝ)) ∧
      ∀ i j, meixnerInner β c (b i : MvPolynomial (Fin n) ℝ) (b j : MvPolynomial (Fin n) ℝ) =
        if i = j then 1 else 0 := by
  have _ := finite_restrictTotalDegree n M
  let r := Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M)
  have hdim : Module.finrank ℝ (⊥ : Submodule ℝ (MeixnerPolySubspace n M)) +
      Fintype.card (Fin r) = Module.finrank ℝ (MeixnerPolySubspace n M) := by
    rw [finrank_bot, zero_add, Fintype.card_fin, (meixnerPolySubspaceEquiv n M).finrank_eq]
  let data := buildOrthoEigenbasis hβ hc_pos hc_sum M ⊥
    (fun _ hp ↦ by rw [Submodule.mem_bot] at hp; rw [hp, map_zero]; exact Submodule.zero_mem _)
    (Fin r) hdim
  let v : Fin r → MvPolynomial.restrictTotalDegree (Fin n) ℝ M := fun i ↦
    ⟨data.vec i, data.mem i⟩
  have hv_lin : LinearIndependent ℝ v :=
    (linearIndependent_of_meixnerInner_orthonormal hβ hc_pos hc_sum data.ortho_ne
      fun i ↦ by rw [data.ortho_self i]; exact one_ne_zero).of_comp
      (MvPolynomial.restrictTotalDegree (Fin n) ℝ M).subtype
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv_lin (Fintype.card_fin _),
    data.lam, fun i ↦ ?_, fun i j ↦ ?_⟩
  · simpa [v, coe_basisOfLinearIndependentOfCardEqFinrank'] using data.eig i
  · by_cases hij : i = j
    · subst hij; simpa [v, coe_basisOfLinearIndependentOfCardEqFinrank'] using data.ortho_self i
    · simpa [v, coe_basisOfLinearIndependentOfCardEqFinrank', hij] using data.ortho_ne i j hij

private noncomputable def prevDegreeSubmodule (n : ℕ) :
    (d : ℕ) → Submodule ℝ (MeixnerPolySubspace n d)
  | 0 => ⊥
  | k + 1 =>
    ((meixnerPolySubspaceEquiv n (k + 1)).symm.toLinearMap ∘ₗ
      Submodule.inclusion (MvPolynomial.restrictTotalDegree_mono (Fin n) ℝ
        (Nat.le_succ k))).range

private lemma mem_prevDegreeSubmodule_succ {n k : ℕ} (p : MeixnerPolySubspace n (k + 1)) :
    p ∈ prevDegreeSubmodule n (k + 1) ↔
      (p.val : MvPolynomial (Fin n) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ k := by
  simp only [prevDegreeSubmodule, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨q, hq⟩
    have hval : p.val =
        ⟨q.1, MvPolynomial.restrictTotalDegree_mono (Fin n) ℝ (Nat.le_succ k) q.2⟩ :=
      congrArg MeixnerPolySubspace.val hq.symm
    simp [hval]
  · intro hp; exact ⟨⟨p.val.1, hp⟩, by cases p; rfl⟩

private lemma mem_prevDegreeSubmodule_of_lt {n d₁ d₂ : ℕ} (hlt : d₁ < d₂)
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d₁) :
    ⟨⟨P, MvPolynomial.restrictTotalDegree_mono (Fin n) ℝ hlt.le hP⟩⟩ ∈
      prevDegreeSubmodule n d₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
  exact (mem_prevDegreeSubmodule_succ _).mpr
    (MvPolynomial.restrictTotalDegree_mono (Fin n) ℝ (by omega) hP)

private lemma prevDegreeSubmodule_invariant {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (d : ℕ)
    (p : MeixnerPolySubspace n d) (hp : p ∈ prevDegreeSubmodule n d) :
    meixnerDiffOpEnd β c d p ∈ prevDegreeSubmodule n d := by
  rcases d with _ | k
  · rw [prevDegreeSubmodule, Submodule.mem_bot] at hp
    rw [hp, map_zero]; exact Submodule.zero_mem _
  · rw [mem_prevDegreeSubmodule_succ] at hp ⊢
    exact mvMeixnerDiffOpPoly_mem_restrictTotalDegree β c k hp

private lemma card_finVecSumLe_eq_add_card_finVecSumEq (n d : ℕ) :
    (if d = 0 then 0 else (finVecSumLe n (d - 1)).card) + (finVecSumEq n d).card =
      (finVecSumLe n d).card := by
  rcases d with _ | k
  · simp only [↓reduceIte, zero_add]; congr 1; ext v
    simp only [mem_finVecSumEq, mem_finVecSumLe]; omega
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hdisj : Disjoint (finVecSumLe n k) (finVecSumEq n (k + 1)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [mem_finVecSumLe] at h1; rw [mem_finVecSumEq] at h2; omega
    have hunion : finVecSumLe n k ∪ finVecSumEq n (k + 1) = finVecSumLe n (k + 1) := by
      ext v; simp only [Finset.mem_union, mem_finVecSumLe, mem_finVecSumEq]; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma finrank_prevDegreeSubmodule (n d : ℕ) :
    Module.finrank ℝ (prevDegreeSubmodule n d) =
      if d = 0 then 0 else (finVecSumLe n (d - 1)).card := by
  rcases d with _ | k
  · rw [prevDegreeSubmodule, finrank_bot]; simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    let e : MvPolynomial.restrictTotalDegree (Fin n) ℝ k ≃ₗ[ℝ]
        prevDegreeSubmodule n (k + 1) :=
      LinearEquiv.ofInjective
        ((meixnerPolySubspaceEquiv n (k + 1)).symm.toLinearMap ∘ₗ
          Submodule.inclusion (MvPolynomial.restrictTotalDegree_mono (Fin n) ℝ (Nat.le_succ k)))
        ((meixnerPolySubspaceEquiv n (k + 1)).symm.injective.comp
          (Submodule.inclusion_injective _))
    rw [← e.finrank_eq, finrank_restrictTotalDegree_eq_card_finVecSumLe]

/-- Singular-case orthogonal polynomial eigenbasis theorem (`\label{theo:sing}`,
`main.tex` lines 939–953): assuming ONLY `0 < β`, `∀ i, 0 < c i`, and `∑ i, c i < 1` (without
requiring `Function.Injective c`), there exist a complete family of polynomials
`Q : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ` and eigenvalues `lam : (Fin n → ℕ) → ℝ` such that
every `Q m` is a `lam m`-eigenpolynomial of `mvMeixnerDiffOpPoly β c` of total degree at most
`|m|`, the family is $L^2(W)$-orthonormal, its degree-`≤ M` slices span
`MvPolynomial.restrictTotalDegree (Fin n) ℝ M` for every `M`, and the full family spans
`MvPolynomial (Fin n) ℝ`. -/
theorem exists_complete_orthogonal_eigenpoly_family {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1) :
    ∃ (Q : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ) (lam : (Fin n → ℕ) → ℝ),
      (∀ m, mvMeixnerDiffOpPoly β c (Q m) = MvPolynomial.C (lam m) * Q m) ∧
      (∀ m, (Q m).totalDegree ≤ ∑ i : Fin n, m i) ∧
      (∀ m m', meixnerInner β c (Q m) (Q m') = if m = m' then 1 else 0) ∧
      (∀ M, Submodule.span ℝ ((fun m : {m : Fin n → ℕ // ∑ i, m i ≤ M} ↦ Q m.1) '' Set.univ) =
        MvPolynomial.restrictTotalDegree (Fin n) ℝ M) ∧
      Submodule.span ℝ (Set.range Q) = ⊤ := by
  classical
  let slice (d : ℕ) :
      OrthoSliceData β c d (prevDegreeSubmodule n d)
        {m : Fin n → ℕ // ∑ i : Fin n, m i = d} :=
    let _ : Fintype {m : Fin n → ℕ // ∑ i : Fin n, m i = d} :=
      Fintype.subtype (finVecSumEq n d) fun _ ↦ mem_finVecSumEq
    buildOrthoEigenbasis hβ hc_pos hc_sum d (prevDegreeSubmodule n d)
      (prevDegreeSubmodule_invariant β c d)
      {m : Fin n → ℕ // ∑ i : Fin n, m i = d} (by
        rw [finrank_prevDegreeSubmodule, Fintype.subtype_card (finVecSumEq n d) _,
          (meixnerPolySubspaceEquiv n d).finrank_eq,
          finrank_restrictTotalDegree_eq_card_finVecSumLe]
        exact card_finVecSumLe_eq_add_card_finVecSumEq n d)
  let Q : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ := fun m ↦ (slice (∑ i : Fin n, m i)).vec ⟨m, rfl⟩
  let lam : (Fin n → ℕ) → ℝ := fun m ↦ (slice (∑ i : Fin n, m i)).lam ⟨m, rfl⟩
  have hQ_eig : ∀ m, mvMeixnerDiffOpPoly β c (Q m) = MvPolynomial.C (lam m) * Q m :=
    fun m ↦ (slice (∑ i : Fin n, m i)).eig ⟨m, rfl⟩
  have hQ_deg : ∀ m, (Q m).totalDegree ≤ ∑ i : Fin n, m i := fun m ↦
    (MvPolynomial.mem_restrictTotalDegree (Fin n) (∑ i, m i) _).mp
      ((slice (∑ i : Fin n, m i)).mem ⟨m, rfl⟩)
  have hcast : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : {m : Fin n → ℕ // ∑ i : Fin n, m i = d₁}),
      (slice d₁).vec x = (slice d₂).vec ⟨x.1, x.2.trans h⟩ := by
    rintro d₁ _ rfl _; rfl
  have hperp : ∀ {m m' : Fin n → ℕ}, ∑ i : Fin n, m i < ∑ i : Fin n, m' i →
      meixnerInner β c (Q m) (Q m') = 0 := fun {m m'} hlt ↦
    (slice (∑ i : Fin n, m' i)).perp ⟨m', rfl⟩
      ⟨⟨Q m, MvPolynomial.restrictTotalDegree_mono (Fin n) ℝ hlt.le
        ((slice (∑ i : Fin n, m i)).mem ⟨m, rfl⟩)⟩⟩
      (mem_prevDegreeSubmodule_of_lt hlt ((slice (∑ i : Fin n, m i)).mem ⟨m, rfl⟩))
  have hQ_ortho_ne : ∀ m m', m ≠ m' → meixnerInner β c (Q m) (Q m') = 0 := by
    intro m m' hne
    rcases lt_trichotomy (∑ i : Fin n, m i) (∑ i : Fin n, m' i) with hlt | heq | hgt
    · exact hperp hlt
    · dsimp only [Q]; rw [hcast heq.symm ⟨m', rfl⟩]
      exact (slice (∑ i : Fin n, m i)).ortho_ne ⟨m, rfl⟩ ⟨m', heq.symm⟩
        fun h ↦ hne (congrArg Subtype.val h)
    · rw [meixnerInner_comm]; exact hperp hgt
  have hQ_ortho_self : ∀ m, meixnerInner β c (Q m) (Q m) = 1 :=
    fun m ↦ (slice (∑ i : Fin n, m i)).ortho_self ⟨m, rfl⟩
  have hQ_ortho : ∀ m m', meixnerInner β c (Q m) (Q m') = if m = m' then 1 else 0 := by
    intro m m'; split_ifs with h
    · subst h; exact hQ_ortho_self m
    · exact hQ_ortho_ne m m' h
  have hQ_span_M : ∀ M,
      Submodule.span ℝ ((fun m : {m : Fin n → ℕ // ∑ i, m i ≤ M} ↦ Q m.1) '' Set.univ) =
        MvPolynomial.restrictTotalDegree (Fin n) ℝ M := fun M ↦
    span_restrictTotalDegree_of_linearIndependent Q hQ_deg
      (linearIndependent_of_meixnerInner_orthonormal hβ hc_pos hc_sum hQ_ortho_ne
        fun m ↦ by rw [hQ_ortho_self m]; exact one_ne_zero)
  exact ⟨Q, lam, hQ_eig, hQ_deg, hQ_ortho, hQ_span_M,
    span_eq_top_of_span_restrictTotalDegree Q hQ_span_M⟩

end SingularSpectrum

end Papers.arxiv_2310_04968
