module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Hu, "Algebraic automatic continued
   fractions in characteristic $2$ II", arXiv:2301.09958 (v1), https://arxiv.org/abs/2301.09958.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2301_09958.FamilyGMatrix

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Renormalization Theory and Shift Lemmas for Family $\mathcal{G}$

This module formalizes the renormalization map, shift identities, and Lemmas 3.2–3.4 from
Subsection 3.2 of Yining Hu, *Algebraic automatic continued fractions in characteristic $2$ II*
(`arXiv:2301.09958v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.09958».scaleScalar`, `Papers.«arxiv-2301.09958».renormPair`,
  `Papers.«arxiv-2301.09958».smallLIter`, `Papers.«arxiv-2301.09958».bigL`,
  `Papers.«arxiv-2301.09958».coeffCIter`, `Papers.«arxiv-2301.09958».c₁Inv`: scalar
  renormalization factor $l$, shifted base pair $(m'_0, w'_0) = (m_{1s(k-1)}, w_{1s(k-1)})$,
  iterated factors $l^{(q)}, L_q, c_j^{(q)}$, and canonical inverse $c_1^{-1}$.
- `Papers.«arxiv-2301.09958».det_matM_eq_detD_pow`,
  `Papers.«arxiv-2301.09958».traceR_renormPair`,
  `Papers.«arxiv-2301.09958».coMat_renormPair`,
  `Papers.«arxiv-2301.09958».scaleScalar_renormPair`,
  `Papers.«arxiv-2301.09958».coeffC_renormPair`,
  `Papers.«arxiv-2301.09958».bigL_succ_eq_pow_mul`: shift laws $d' = d^{2^k}$, $r' = lr$,
  $co' = l \cdot co$, $l' = l^{2^k}$, $c'_j = d^{(2^k-1)2^{j-1}} l^{-(2^j-1)} c_j$, and
  $L_{i+1} = L_i^{2^k} l$.
- `Papers.«arxiv-2301.09958».coeffCIter_mul_c₁Inv_pow` (Lemma 3.2, `\label{lem:cjc1}`),
  `Papers.«arxiv-2301.09958».coeffCIter_one_succ_mul_c₁Inv_pow` (Lemma 3.3, `\label{lem:c1qc1}`),
  `Papers.«arxiv-2301.09958».matM_replicate_eq_bigL_smul_add_sum` (Lemma 3.4, `\label{lem:sk}`).

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Subsection 3.2 (lines 801–923): definitions of $l, m'_0, l^{(i)}, L_i, c_j^{(i)}$, shift
  identities (lines 818–829), Lemma 3.2 (`\label{lem:cjc1}`, Eq. `\label{eq:cjc1}`), Lemma 3.3
  (`\label{lem:c1qc1}`, Eq. `\label{eq:c1qc1}`), and Lemma 3.4 (`\label{lem:sk}`, Eq.
  `\label{eq:grec}`).
-/

public section

namespace Papers.arxiv_2301_09958

section Renormalization

variable {R : Type*} [CommRing R]

private lemma ringInverse_mul_of_isUnit {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  have h1 : (a * b) * (Ring.inverse a * Ring.inverse b) = 1 := by
    calc (a * b) * (Ring.inverse a * Ring.inverse b)
        = (a * Ring.inverse a) * (b * Ring.inverse b) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel a ha, Ring.mul_inverse_cancel b hb, mul_one]
  calc Ring.inverse (a * b)
      = Ring.inverse (a * b) * ((a * b) * (Ring.inverse a * Ring.inverse b)) := by
        rw [h1, mul_one]
    _ = (Ring.inverse (a * b) * (a * b)) * (Ring.inverse a * Ring.inverse b) := by ring
    _ = Ring.inverse a * Ring.inverse b := by
        rw [Ring.inverse_mul_cancel _ (ha.mul hb), one_mul]

private lemma ringInverse_pow_of_isUnit {a : R} (ha : IsUnit a) (m : ℕ) :
    Ring.inverse (a ^ m) = Ring.inverse a ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ringInverse_mul_of_isUnit (ha.pow m) ha, ih]

private lemma isUnit_ringInverse_of_isUnit {a : R} (ha : IsUnit a) : IsUnit (Ring.inverse a) := by
  rcases ha with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  exact u⁻¹.isUnit

/-- Determinant power law: for every word `s`, $\det(m_{1s}) = d^{2^{|s|}}$ and
$\det(w_{1s}) = d^{2^{|s|}}$. -/
theorem det_matM_eq_detD_pow (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    (matM m₀ w₀ s).det = detD m₀ w₀ ^ (2 ^ s.length) ∧
      (matW m₀ w₀ s).det = detD m₀ w₀ ^ (2 ^ s.length) := by
  induction s using List.reverseRecOn with
  | nil =>
    simp only [matM_nil, matW_nil, List.length_nil, pow_zero, pow_one, detD_def]
    exact ⟨trivial, (det_matM₁_eq_det_matW₁ m₀ w₀).symm⟩
  | append_singleton t b ih =>
    rcases ih with ⟨ihM, ihW⟩
    rw [List.length_append, List.length_singleton, pow_succ']
    cases b
    · rw [matM_concat_false, matW_concat_false, Matrix.det_mul, Matrix.det_mul, ihM, ihW,
        ← sq, ← pow_mul, mul_comm (2 ^ t.length) 2]
      exact ⟨rfl, rfl⟩
    · rw [matM_concat_true, matW_concat_true, Matrix.det_mul, Matrix.det_mul, ihM, ihW,
        ← sq, ← pow_mul, mul_comm (2 ^ t.length) 2]
      exact ⟨rfl, rfl⟩

/-- Scalar renormalization factor $l = r^{2^{|s|}-1-e(s)} \det(co)^{e(s)/2}$. When `s` has even
digit parity, `scaleFactor m₀ w₀ s = scaleScalar m₀ w₀ s • 1`. -/
def scaleScalar (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) : R :=
  traceR m₀ w₀ ^ (2 ^ s.length - 1 - expE s) * (coMat m₀ w₀).det ^ (expE s / 2)

/-- Unfolding equation for `scaleScalar`. -/
theorem scaleScalar_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    scaleScalar m₀ w₀ s =
      traceR m₀ w₀ ^ (2 ^ s.length - 1 - expE s) * (coMat m₀ w₀).det ^ (expE s / 2) := by
  rfl

/-- Symmetry of `scaleScalar` under swapping `m₀` and `w₀`. -/
theorem scaleScalar_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    scaleScalar w₀ m₀ s = scaleScalar m₀ w₀ s := by
  simp [scaleScalar_def, traceR_swap, coMat_swap]

/-- Renormalization shift on a pair of base matrices `(m₀, w₀)` by `s.dropLast`:
$(m'_0, w'_0) = (m_{1s(k-1)}, w_{1s(k-1)})$. -/
def renormPair (s : List Bool) (p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R :=
  (matM p.1 p.2 s.dropLast, matW p.1 p.2 s.dropLast)

/-- Unfolding equation for `renormPair`. -/
theorem renormPair_def (s : List Bool)
    (p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) :
    renormPair s p = (matM p.1 p.2 s.dropLast, matW p.1 p.2 s.dropLast) := by rfl

/-- Iterated scalar factor $l^{(q)}$ along the renormalization orbit of `(m₀, w₀)`. -/
def smallLIter (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q : ℕ) : R :=
  let p := (renormPair s)^[q] (m₀, w₀)
  scaleScalar p.1 p.2 s

/-- Unfolding equation for `smallLIter`. -/
theorem smallLIter_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q : ℕ) :
    smallLIter m₀ w₀ s q =
      scaleScalar ((renormPair s)^[q] (m₀, w₀)).1 ((renormPair s)^[q] (m₀, w₀)).2 s := by
  rfl

private lemma smallLIter_zero (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    smallLIter m₀ w₀ s 0 = scaleScalar m₀ w₀ s := by rfl

private lemma smallLIter_succ_shift (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q : ℕ) :
    smallLIter m₀ w₀ s (q + 1) =
      smallLIter (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q := by
  simp [smallLIter, Function.iterate_succ_apply]

/-- Cumulative renormalization product $L_0 = 1$, $L_{q+1} = L_q \cdot l^{(q)}$. -/
def bigL (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) : ℕ → R
  | 0 => 1
  | q + 1 => bigL m₀ w₀ s q * smallLIter m₀ w₀ s q

@[simp, grind =]
theorem bigL_zero (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) : bigL m₀ w₀ s 0 = 1 := by
  rfl

@[simp, grind =]
theorem bigL_succ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q : ℕ) :
    bigL m₀ w₀ s (q + 1) = bigL m₀ w₀ s q * smallLIter m₀ w₀ s q := by rfl

/-- Iterated coefficient matrix $c_j^{(q)}$ at renormalization depth `q`. -/
noncomputable def coeffCIter (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q j : ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  let p := (renormPair s)^[q] (m₀, w₀)
  coeffC p.1 p.2 s j

/-- Unfolding equation for `coeffCIter`. -/
theorem coeffCIter_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q j : ℕ) :
    coeffCIter m₀ w₀ s q j =
      coeffC ((renormPair s)^[q] (m₀, w₀)).1 ((renormPair s)^[q] (m₀, w₀)).2 s j := by
  rfl

private lemma coeffCIter_zero (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (j : ℕ) :
    coeffCIter m₀ w₀ s 0 j = coeffC m₀ w₀ s j := by rfl

private lemma coeffCIter_succ_shift (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool)
    (q j : ℕ) :
    coeffCIter m₀ w₀ s (q + 1) j =
      coeffCIter (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q j := by
  simp [coeffCIter, Function.iterate_succ_apply]

/-- Canonical matrix inverse $c_1^{-1}$ of `coeffC m₀ w₀ s 1` when $d, r, \det(co)$ are units. -/
noncomputable def c₁Inv (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    Matrix (Fin 2) (Fin 2) R :=
  if digitParity (s.take 1) then
    Ring.inverse (detD m₀ w₀) • coMat m₀ w₀
  else
    (Ring.inverse (detD m₀ w₀) * traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R)

/-- Unfolding equation for `c₁Inv`. -/
theorem c₁Inv_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    c₁Inv m₀ w₀ s =
      if digitParity (s.take 1) then
        Ring.inverse (detD m₀ w₀) • coMat m₀ w₀
      else
        (Ring.inverse (detD m₀ w₀) * traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R) := by rfl

/-- Iterated inverse matrix $(c_1^{(q)})^{-1}$ at renormalization depth `q`. -/
noncomputable def c₁InvIter (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q : ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  let p := (renormPair s)^[q] (m₀, w₀)
  c₁Inv p.1 p.2 s

private lemma c₁InvIter_zero (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    c₁InvIter m₀ w₀ s 0 = c₁Inv m₀ w₀ s := by rfl

private lemma c₁InvIter_succ_shift (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q : ℕ) :
    c₁InvIter m₀ w₀ s (q + 1) =
      c₁InvIter (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q := by
  simp [c₁InvIter, Function.iterate_succ_apply]

private lemma scalar_eq_smul_one' (r : R) :
    Matrix.scalar (Fin 2) r = r • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- First base matrix of `renormPair s (m₀, w₀)` is `matM m₀ w₀ s` when `s` ends in `true`. -/
theorem matM₁_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {s : List Bool}
    (hs_last : s.getLast? = some true) :
    matM₁ (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 = matM m₀ w₀ s := by
  simpa [renormPair_def] using matM_shift_of_last_true m₀ w₀ hs_last []

/-- Second base matrix of `renormPair s (m₀, w₀)` is `matW m₀ w₀ s` when `s` ends in `true`. -/
theorem matW₁_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {s : List Bool}
    (hs_last : s.getLast? = some true) :
    matW₁ (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 = matW m₀ w₀ s := by
  simpa [renormPair_def] using matW_shift_of_last_true m₀ w₀ hs_last []

/-- Shifted determinant identity $d' = d^{2^k}$ under `renormPair`. -/
theorem detD_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {s : List Bool}
    (hs_last : s.getLast? = some true) :
    detD (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 = detD m₀ w₀ ^ (2 ^ s.length) := by
  rw [detD_def, matM₁_renormPair m₀ w₀ hs_last, (det_matM_eq_detD_pow m₀ w₀ s).1]

/-- Invertibility of `scaleScalar m₀ w₀ s` whenever $r$ and $\det(co)$ are units. -/
theorem isUnit_scaleScalar (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool) :
    IsUnit (scaleScalar m₀ w₀ s) :=
  (hr.pow _).mul (hco.pow _)

variable [CharP R 2]

private lemma mat_add_self' (M : Matrix (Fin 2) (Fin 2) R) : M + M = 0 := by
  ext i j; simp [CharTwo.add_self_eq_zero]

/-- When `s` has even digit parity, `scaleFactor m₀ w₀ s = scaleScalar m₀ w₀ s • 1`. -/
theorem scaleFactor_eq_scaleScalar_smul (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {s : List Bool}
    (hp : digitParity s = false) :
    scaleFactor m₀ w₀ s = scaleScalar m₀ w₀ s • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hev : Even (expE s) := (even_expE_iff s).mpr hp
  rw [scaleFactor_def, scaleScalar_def, coMat_pow_even m₀ w₀ hev, smul_smul]

/-- In characteristic $2$, every power of `coInv` has trace zero. -/
theorem trace_coInv_pow_eq_zero (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    (coInv m₀ w₀ ^ k).trace = 0 := by
  rw [coInv_def, smul_pow, Matrix.trace_smul, smul_eq_mul]
  rcases Nat.even_or_odd k with hev | hodd
  · rw [coMat_pow_even m₀ w₀ hev, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, (CharTwo.two_eq_zero : (2 : R) = 0), smul_eq_mul, mul_zero, mul_zero]
  · rw [coMat_pow_odd m₀ w₀ hodd, Matrix.trace_smul, trace_coMat, smul_eq_mul, mul_zero, mul_zero]

/-- In characteristic $2$, every coefficient matrix `coeffC m₀ w₀ s j` has trace zero. -/
theorem trace_coeffC_eq_zero (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (j : ℕ) :
    (coeffC m₀ w₀ s j).trace = 0 := by
  rw [coeffC_def, Matrix.trace_smul, trace_coInv_pow_eq_zero, smul_eq_mul, mul_zero]

/-- Whenever $d, r, \det(co)$ are units, `coeffC m₀ w₀ s 1` and `c₁Inv m₀ w₀ s` are two-sided
inverses. -/
theorem coeffC_one_mul_c₁Inv (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs : 1 ≤ s.length) :
    coeffC m₀ w₀ s 1 * c₁Inv m₀ w₀ s = 1 ∧ c₁Inv m₀ w₀ s * coeffC m₀ w₀ s 1 = 1 := by
  obtain ⟨b, t, hst⟩ : ∃ b t, s = b :: t := by
    cases s with
    | nil => simp at hs
    | cons b t => exact ⟨b, t, rfl⟩
  subst hst
  cases b
  · simp only [coeffC_def, c₁Inv_def, List.take_succ_cons, List.take_zero, digitParity_singleton,
      expE_singleton, pow_zero, pow_one, Bool.false_eq_true, ↓reduceIte,
      mul_smul_comm, mul_one, smul_smul]
    rw [show (2 : ℕ) - 1 - 0 = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl,
      pow_zero, pow_one, pow_one]
    have hprod : (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) *
        (Ring.inverse (detD m₀ w₀) * traceR m₀ w₀) = 1 := by
      calc (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) *
            (Ring.inverse (detD m₀ w₀) * traceR m₀ w₀)
          = (detD m₀ w₀ * Ring.inverse (detD m₀ w₀)) *
              (Ring.inverse (traceR m₀ w₀) * traceR m₀ w₀) := by ring
        _ = 1 := by rw [Ring.mul_inverse_cancel _ hd, Ring.inverse_mul_cancel _ hr, mul_one]
    have hprod' : (Ring.inverse (detD m₀ w₀) * traceR m₀ w₀) *
        (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) = 1 := by rwa [mul_comm]
    rw [hprod', hprod, one_smul]
    exact ⟨rfl, rfl⟩
  · simp only [coeffC_def, c₁Inv_def, List.take_succ_cons, List.take_zero, digitParity_singleton,
      expE_singleton, Nat.sub_self, pow_zero, pow_one, ↓reduceIte,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [coInv_mul_coMat m₀ w₀ hco, coMat_mul_coInv m₀ w₀ hco, mul_one,
      Ring.inverse_mul_cancel _ hd, Ring.mul_inverse_cancel _ hd, one_smul]
    exact ⟨rfl, rfl⟩

omit [CharP R 2] in
private theorem coeffC_one_comm_c₁Inv (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    {s : List Bool} (hs : 1 ≤ s.length) :
    coeffC m₀ w₀ s 1 * c₁Inv m₀ w₀ s = c₁Inv m₀ w₀ s * coeffC m₀ w₀ s 1 := by
  obtain ⟨b, t, hst⟩ : ∃ b t, s = b :: t := by
    cases s with | nil => simp at hs | cons b t => exact ⟨b, t, rfl⟩
  subst hst
  cases b
  · simp only [coeffC_def, c₁Inv_def, List.take_succ_cons, List.take_zero, digitParity_singleton,
      expE_singleton, Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one, Nat.sub_self,
      mul_smul_comm, mul_one, smul_smul]
    rw [mul_comm]
  · simp only [coeffC_def, c₁Inv_def, List.take_succ_cons, List.take_zero, digitParity_singleton,
      expE_singleton, ↓reduceIte, pow_zero, pow_one, Nat.sub_self, smul_mul_assoc, mul_smul_comm,
      smul_smul, coInv_mul_coMat_comm]
    rw [mul_comm]

/-- Shifted trace identity $r' = l \cdot r$ under `renormPair`. -/
theorem traceR_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) {s : List Bool}
    (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    traceR (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 =
      scaleScalar m₀ w₀ s * traceR m₀ w₀ := by
  have hM := (matM_eq_of_digitParity_false hr hco hs_len hs_even).1
  rw [traceR_def, matM₁_renormPair m₀ w₀ hs_last, hM, scaleFactor_eq_scaleScalar_smul m₀ w₀ hs_even,
    mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum,
    Finset.sum_eq_zero (fun j _ ↦ trace_coeffC_eq_zero m₀ w₀ s j), add_zero, smul_eq_mul,
    ← traceR_def]

/-- Shifted commutator identity $co' = l \cdot co$ under `renormPair`. -/
theorem coMat_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) {s : List Bool}
    (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    coMat (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 =
      scaleScalar m₀ w₀ s • coMat m₀ w₀ := by
  rcases matM_eq_of_digitParity_false hr hco hs_len hs_even with ⟨hM, hW⟩
  rw [coMat_def, matM₁_renormPair m₀ w₀ hs_last, matW₁_renormPair m₀ w₀ hs_last,
    traceR_renormPair m₀ w₀ hr hco hs_len hs_even hs_last, hM, hW,
    scaleFactor_eq_scaleScalar_smul m₀ w₀ hs_even, mul_smul_comm, mul_one, mul_smul_comm, mul_one,
    ← smul_add, scalar_eq_smul_one', ← smul_smul, ← smul_add]
  congr 1
  set S := ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j
  calc (matM₁ m₀ w₀ + S) + (matW₁ m₀ w₀ + S) + traceR m₀ w₀ • (1 : Matrix (Fin 2) (Fin 2) R)
      = (matM₁ m₀ w₀ + matW₁ m₀ w₀ + (S + S)) + Matrix.scalar (Fin 2) (traceR m₀ w₀) := by
        rw [scalar_eq_smul_one']; abel
    _ = coMat m₀ w₀ := by rw [mat_add_self', add_zero, ← coMat_def]

/-- Shifted commutator determinant `(coMat p'.1 p'.2).det = scaleScalar m₀ w₀ s ^ 2 * det(co)`. -/
theorem det_coMat_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) {s : List Bool}
    (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    (coMat (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2).det =
      scaleScalar m₀ w₀ s ^ 2 * (coMat m₀ w₀).det := by
  rw [coMat_renormPair m₀ w₀ hr hco hs_len hs_even hs_last, Matrix.det_smul, Fintype.card_fin]

/-- Preservation of unit invertibility of $d, r, \det(co)$ under `renormPair`. -/
theorem isUnit_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    IsUnit (detD (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2) ∧
      IsUnit (traceR (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2) ∧
      IsUnit (coMat (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2).det := by
  have hl := isUnit_scaleScalar m₀ w₀ hr hco s
  refine ⟨?_, ?_, ?_⟩
  · rw [detD_renormPair m₀ w₀ hs_last]; exact hd.pow _
  · rw [traceR_renormPair m₀ w₀ hr hco hs_len hs_even hs_last]; exact hl.mul hr
  · rw [det_coMat_renormPair m₀ w₀ hr hco hs_len hs_even hs_last]; exact (hl.pow 2).mul hco

/-- Shifted inverse commutator $co'^{-1} = l^{-1} \cdot co^{-1}$. -/
theorem coInv_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) {s : List Bool}
    (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    coInv (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 =
      Ring.inverse (scaleScalar m₀ w₀ s) • coInv m₀ w₀ := by
  have hl := isUnit_scaleScalar m₀ w₀ hr hco s
  rw [coInv_def, det_coMat_renormPair m₀ w₀ hr hco hs_len hs_even hs_last,
    coMat_renormPair m₀ w₀ hr hco hs_len hs_even hs_last,
    ringInverse_mul_of_isUnit (hl.pow 2) hco, ringInverse_pow_of_isUnit hl 2, sq,
    coInv_def, smul_smul, smul_smul]
  congr 1
  calc Ring.inverse (scaleScalar m₀ w₀ s) * Ring.inverse (scaleScalar m₀ w₀ s) *
        Ring.inverse (coMat m₀ w₀).det * scaleScalar m₀ w₀ s
      = Ring.inverse (scaleScalar m₀ w₀ s) *
          (Ring.inverse (scaleScalar m₀ w₀ s) * scaleScalar m₀ w₀ s) *
          Ring.inverse (coMat m₀ w₀).det := by ring
    _ = Ring.inverse (scaleScalar m₀ w₀ s) * Ring.inverse (coMat m₀ w₀).det := by
          rw [Ring.inverse_mul_cancel _ hl, mul_one]

/-- Shifted scalar factor identity $l' = l^{2^k}$ under `renormPair`. -/
theorem scaleScalar_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) {s : List Bool}
    (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    scaleScalar (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s =
      scaleScalar m₀ w₀ s ^ (2 ^ s.length) := by
  have hev : Even (expE s) := (even_expE_iff s).mpr hs_even
  have hexp_le := expE_le_two_pow_sub_one s
  have hpow1 : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
  have hsum_exp : (2 ^ s.length - 1 - expE s) + 2 * (expE s / 2) = 2 ^ s.length - 1 := by
    rcases hev with ⟨m, hm⟩
    have hm' : expE s / 2 = m := by omega
    rw [hm']; omega
  rw [scaleScalar_def, traceR_renormPair m₀ w₀ hr hco hs_len hs_even hs_last,
    det_coMat_renormPair m₀ w₀ hr hco hs_len hs_even hs_last, mul_pow, mul_pow, ← pow_mul]
  calc (scaleScalar m₀ w₀ s ^ (2 ^ s.length - 1 - expE s) *
          traceR m₀ w₀ ^ (2 ^ s.length - 1 - expE s)) *
        (scaleScalar m₀ w₀ s ^ (2 * (expE s / 2)) * (coMat m₀ w₀).det ^ (expE s / 2))
      = scaleScalar m₀ w₀ s ^ ((2 ^ s.length - 1 - expE s) + 2 * (expE s / 2)) *
          (traceR m₀ w₀ ^ (2 ^ s.length - 1 - expE s) * (coMat m₀ w₀).det ^ (expE s / 2)) := by
          rw [pow_add]; ring
    _ = scaleScalar m₀ w₀ s ^ (2 ^ s.length - 1) * scaleScalar m₀ w₀ s := by
          rw [hsum_exp, ← scaleScalar_def]
    _ = scaleScalar m₀ w₀ s ^ (2 ^ s.length) := by
          rw [← pow_succ, Nat.sub_add_cancel hpow1]

/-- Shifted coefficient identity $c'_j = d^{(2^k - 1) 2^{j-1}} \cdot l^{-(2^j - 1)} \cdot c_j$
for $j \le |s|$ under `renormPair`. -/
theorem coeffC_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) {s : List Bool}
    (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) {j : ℕ} (hj : j ≤ s.length) :
    coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s j =
      (detD m₀ w₀ ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) *
          Ring.inverse (scaleScalar m₀ w₀ s) ^ (2 ^ j - 1)) •
        coeffC m₀ w₀ s j := by
  have hl := isUnit_scaleScalar m₀ w₀ hr hco s
  have hexp_le := two_pow_sub_expE_take_ge hj
  have hpowj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hpowk : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
  have hd_exp : 2 ^ s.length * 2 ^ (j - 1) = (2 ^ s.length - 1) * 2 ^ (j - 1) + 2 ^ (j - 1) := by
    calc 2 ^ s.length * 2 ^ (j - 1) = ((2 ^ s.length - 1) + 1) * 2 ^ (j - 1) := by
          rw [Nat.sub_add_cancel hpowk]
      _ = (2 ^ s.length - 1) * 2 ^ (j - 1) + 2 ^ (j - 1) := by ring
  have hl_exp : (2 ^ j - 1 - expE (s.take j)) + expE (s.take j) = 2 ^ j - 1 :=
    Nat.sub_add_cancel hexp_le
  rw [coeffC_def, detD_renormPair m₀ w₀ hs_last,
    traceR_renormPair m₀ w₀ hr hco hs_len hs_even hs_last,
    coInv_renormPair m₀ w₀ hr hco hs_len hs_even hs_last,
    ringInverse_mul_of_isUnit hl hr, mul_pow, smul_pow, ← pow_mul, hd_exp, pow_add,
    smul_smul, coeffC_def, smul_smul]
  congr 1
  calc (detD m₀ w₀ ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) * detD m₀ w₀ ^ (2 ^ (j - 1))) *
        (Ring.inverse (scaleScalar m₀ w₀ s) ^ (2 ^ j - 1 - expE (s.take j)) *
          Ring.inverse (traceR m₀ w₀) ^ (2 ^ j - 1 - expE (s.take j))) *
        Ring.inverse (scaleScalar m₀ w₀ s) ^ expE (s.take j)
      = (detD m₀ w₀ ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) *
          (Ring.inverse (scaleScalar m₀ w₀ s) ^ (2 ^ j - 1 - expE (s.take j)) *
            Ring.inverse (scaleScalar m₀ w₀ s) ^ expE (s.take j))) *
        (detD m₀ w₀ ^ (2 ^ (j - 1)) *
          Ring.inverse (traceR m₀ w₀) ^ (2 ^ j - 1 - expE (s.take j))) := by ring
    _ = (detD m₀ w₀ ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) *
          Ring.inverse (scaleScalar m₀ w₀ s) ^ (2 ^ j - 1)) *
        (detD m₀ w₀ ^ (2 ^ (j - 1)) *
          Ring.inverse (traceR m₀ w₀) ^ (2 ^ j - 1 - expE (s.take j))) := by
          rw [← pow_add, hl_exp]

/-- Specialization of `coeffC_renormPair` at `j = 1`:
$c'_1 = d^{2^k - 1} l^{-1} c_1$. -/
theorem coeffC_one_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) {s : List Bool}
    (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s 1 =
      (detD m₀ w₀ ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀ w₀ s)) •
        coeffC m₀ w₀ s 1 := by
  simpa using coeffC_renormPair m₀ w₀ hr hco hs_len hs_even hs_last hs_len

/-- Shifted inverse $c'^{-1}_1 = d^{-(2^k - 1)} l \cdot c_1^{-1}$. -/
theorem c₁Inv_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) :
    c₁Inv (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s =
      (Ring.inverse (detD m₀ w₀) ^ (2 ^ s.length - 1) * scaleScalar m₀ w₀ s) • c₁Inv m₀ w₀ s := by
  have hpowk : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
  have hinv_pow : Ring.inverse (detD m₀ w₀) ^ (2 ^ s.length) =
      Ring.inverse (detD m₀ w₀) * Ring.inverse (detD m₀ w₀) ^ (2 ^ s.length - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpowk]
  rw [c₁Inv_def, detD_renormPair m₀ w₀ hs_last, ringInverse_pow_of_isUnit hd (2 ^ s.length),
    hinv_pow, traceR_renormPair m₀ w₀ hr hco hs_len hs_even hs_last,
    coMat_renormPair m₀ w₀ hr hco hs_len hs_even hs_last, c₁Inv_def]
  cases digitParity (s.take 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul]
    congr 1; ring
  · simp only [↓reduceIte, smul_smul]
    congr 1; ring

/-- Unit-preservation invariants across all renormalization depths `q : ℕ`. -/
theorem isUnit_renormIter (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    IsUnit (detD ((renormPair s)^[q] (m₀, w₀)).1 ((renormPair s)^[q] (m₀, w₀)).2) ∧
      IsUnit (traceR ((renormPair s)^[q] (m₀, w₀)).1 ((renormPair s)^[q] (m₀, w₀)).2) ∧
      IsUnit (coMat ((renormPair s)^[q] (m₀, w₀)).1 ((renormPair s)^[q] (m₀, w₀)).2).det := by
  induction q generalizing m₀ w₀ with
  | zero => exact ⟨hd, hr, hco⟩
  | succ q ih =>
    have hstep := isUnit_renormPair m₀ w₀ hd hr hco hs_len hs_even hs_last
    simpa only [Function.iterate_succ_apply] using
      ih (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 hstep.1 hstep.2.1 hstep.2.2

/-- Exact power formula for `smallLIter`: $l^{(q)} = l^{2^{q |s|}}$. -/
theorem smallLIter_eq_pow (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    smallLIter m₀ w₀ s q = scaleScalar m₀ w₀ s ^ (2 ^ (q * s.length)) := by
  induction q with
  | zero => simp [smallLIter_zero]
  | succ q ih =>
    have hu := isUnit_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last q
    have hstep := scaleScalar_renormPair ((renormPair s)^[q] (m₀, w₀)).1
      ((renormPair s)^[q] (m₀, w₀)).2 hu.2.1 hu.2.2 hs_len hs_even hs_last
    have hiter : (renormPair s)^[q + 1] (m₀, w₀) = renormPair s ((renormPair s)^[q] (m₀, w₀)) :=
      Function.iterate_succ_apply' _ q _
    change scaleScalar ((renormPair s)^[q + 1] (m₀, w₀)).1
        ((renormPair s)^[q + 1] (m₀, w₀)).2 s = _
    rw [hiter, hstep]
    change smallLIter m₀ w₀ s q ^ (2 ^ s.length) = _
    rw [ih, ← pow_mul, ← pow_add, Nat.succ_mul]

/-- Invertibility of `smallLIter` and `bigL` at every renormalization depth `q : ℕ`. -/
theorem isUnit_bigL (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    IsUnit (smallLIter m₀ w₀ s q) ∧ IsUnit (bigL m₀ w₀ s q) := by
  have hl_all : ∀ k, IsUnit (smallLIter m₀ w₀ s k) := fun k ↦ by
    rw [smallLIter_eq_pow m₀ w₀ hd hr hco hs_len hs_even hs_last k]
    exact (isUnit_scaleScalar m₀ w₀ hr hco s).pow _
  have hL_all : ∀ k, IsUnit (bigL m₀ w₀ s k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [bigL_succ]; exact ih.mul (hl_all k)
  exact ⟨hl_all q, hL_all q⟩

/-- Renormalization identity $L_{q+1} = L_q^{2^k} \cdot l$ for `bigL`. -/
theorem bigL_succ_eq_pow_mul (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    bigL m₀ w₀ s (q + 1) = bigL m₀ w₀ s q ^ (2 ^ s.length) * scaleScalar m₀ w₀ s := by
  induction q generalizing m₀ w₀ with
  | zero => simp [smallLIter_zero]
  | succ q ih =>
    have hstep := isUnit_renormPair m₀ w₀ hd hr hco hs_len hs_even hs_last
    have ih' := ih (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 hstep.1 hstep.2.1 hstep.2.2
    have hrel : ∀ i, bigL (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s i *
        scaleScalar m₀ w₀ s = bigL m₀ w₀ s (i + 1) := fun i ↦ by
      induction i with
      | zero => simp [smallLIter_zero]
      | succ i ihi =>
        rw [bigL_succ _ _ _ i, mul_right_comm, ihi, ← smallLIter_succ_shift, ← bigL_succ]
    have h2 : bigL m₀ w₀ s (q + 2) =
        bigL (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s (q + 1) *
          scaleScalar m₀ w₀ s := (hrel (q + 1)).symm
    rw [h2, ih', ← hrel q, mul_pow, scaleScalar_renormPair m₀ w₀ hr hco hs_len hs_even hs_last]

omit [CharP R 2] in
/-- Shift relation $L'_q \cdot l = L_{q+1}$ for `bigL` under `renormPair`. -/
theorem bigL_renormPair_mul (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (q : ℕ) :
    bigL (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q * scaleScalar m₀ w₀ s =
      bigL m₀ w₀ s (q + 1) := by
  induction q with
  | zero => simp [smallLIter_zero]
  | succ q ih =>
    rw [bigL_succ _ _ _ q, mul_right_comm, ih, ← smallLIter_succ_shift, ← bigL_succ]

omit [CharP R 2] in
/-- Explicit inverse shift $L'_q = L_{q+1} \cdot l^{-1}$. -/
theorem bigL_renormPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool) (q : ℕ) :
    bigL (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q =
      bigL m₀ w₀ s (q + 1) * Ring.inverse (scaleScalar m₀ w₀ s) := by
  have hl := isUnit_scaleScalar m₀ w₀ hr hco s
  calc bigL (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q
      = (bigL (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q * scaleScalar m₀ w₀ s) *
          Ring.inverse (scaleScalar m₀ w₀ s) := by
            rw [mul_assoc, Ring.mul_inverse_cancel _ hl, mul_one]
    _ = bigL m₀ w₀ s (q + 1) * Ring.inverse (scaleScalar m₀ w₀ s) := by
          rw [bigL_renormPair_mul]

/-- Orbit identity for `coInv` across renormalization steps: $(co^{(q)})^{-1} = L_q^{-1} \cdot
co^{-1}$. -/
theorem coInv_renormIter (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    coInv ((renormPair s)^[q] (m₀, w₀)).1 ((renormPair s)^[q] (m₀, w₀)).2 =
      Ring.inverse (bigL m₀ w₀ s q) • coInv m₀ w₀ := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hu := isUnit_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last q
    have hlq := (isUnit_bigL m₀ w₀ hd hr hco hs_len hs_even hs_last q).1
    have hLq := (isUnit_bigL m₀ w₀ hd hr hco hs_len hs_even hs_last q).2
    have hiter : (renormPair s)^[q + 1] (m₀, w₀) = renormPair s ((renormPair s)^[q] (m₀, w₀)) :=
      Function.iterate_succ_apply' _ q _
    rw [hiter, coInv_renormPair _ _ hu.2.1 hu.2.2 hs_len hs_even hs_last, ih, smul_smul,
      bigL_succ, ringInverse_mul_of_isUnit hLq hlq, mul_comm (Ring.inverse (bigL m₀ w₀ s q))]
    rfl

/-- Ratio invariance across renormalization depths: for all $1 \le j \le |s|$ and all $q \ge 0$,
$\frac{c_j^{(q)} / L_q}{(c_1^{(q)} / L_q)^{2^{j-1}}} = \frac{c_j}{c_1^{2^{j-1}}}$, written both in
inverse-quotient form and in the multiplicative form $c_j^{(q)} / L_q = (c_1^{(q)} / L_q)^{2^{j-1}}
\cdot (c_j \cdot c_1^{-2^{j-1}})$. -/
theorem coeffCIter_mul_c₁Inv_pow (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ s.length) (q : ℕ) :
    (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j) *
        (bigL m₀ w₀ s q • c₁InvIter m₀ w₀ s q) ^ (2 ^ (j - 1)) =
      coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1)) ∧
      Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j =
        (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ (j - 1)) *
          (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1))) := by
  have hL : ∀ m₀' w₀' : Matrix (Fin 2) (Fin 2) R,
      IsUnit (detD m₀' w₀') → IsUnit (traceR m₀' w₀') → IsUnit (coMat m₀' w₀').det →
      ∀ q', (Ring.inverse (bigL m₀' w₀' s q') • coeffCIter m₀' w₀' s q' j) *
          (bigL m₀' w₀' s q' • c₁InvIter m₀' w₀' s q') ^ (2 ^ (j - 1)) =
        coeffC m₀' w₀' s j * c₁Inv m₀' w₀' s ^ (2 ^ (j - 1)) := by
    intro m₀' w₀' hd' hr' hco' q'
    induction q' generalizing m₀' w₀' with
    | zero => simp [coeffCIter_zero, c₁InvIter_zero]
    | succ q' ih =>
      have hstep := isUnit_renormPair m₀' w₀' hd' hr' hco' hs_len hs_even hs_last
      have ih' := ih (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2
        hstep.1 hstep.2.1 hstep.2.2
      have hl' := isUnit_scaleScalar m₀' w₀' hr' hco' s
      have hLprime : bigL (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s q' *
          scaleScalar m₀' w₀' s = bigL m₀' w₀' s (q' + 1) :=
        bigL_renormPair_mul m₀' w₀' s q'
      have hinv_Lq1 : Ring.inverse (bigL m₀' w₀' s (q' + 1)) =
          Ring.inverse (bigL (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s q') *
            Ring.inverse (scaleScalar m₀' w₀' s) := by
        rw [← hLprime, ringInverse_mul_of_isUnit
          (isUnit_bigL _ _ hstep.1 hstep.2.1 hstep.2.2 hs_len hs_even hs_last q').2 hl']
      have hpow_j : 2 ^ j = 2 * 2 ^ (j - 1) := by
        calc 2 ^ j = 2 ^ ((j - 1) + 1) := by rw [Nat.sub_add_cancel hj1]
          _ = 2 * 2 ^ (j - 1) := pow_succ' 2 (j - 1)
      have hbase_step :
          (Ring.inverse (scaleScalar m₀' w₀' s) •
              coeffC (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s j) *
            (scaleScalar m₀' w₀' s •
              c₁Inv (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s) ^ (2 ^ (j - 1)) =
            coeffC m₀' w₀' s j * c₁Inv m₀' w₀' s ^ (2 ^ (j - 1)) := by
        rw [coeffC_renormPair m₀' w₀' hr' hco' hs_len hs_even hs_last hj2,
          c₁Inv_renormPair m₀' w₀' hd' hr' hco' hs_len hs_even hs_last, smul_smul, smul_smul,
          smul_pow, mul_pow, mul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
        have hdd : detD m₀' w₀' ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) *
            (Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1)) ^ (2 ^ (j - 1)) = 1 := by
          rw [← pow_mul, ← mul_pow, Ring.mul_inverse_cancel _ hd', one_pow]
        have hll : Ring.inverse (scaleScalar m₀' w₀' s) *
            Ring.inverse (scaleScalar m₀' w₀' s) ^ (2 ^ j - 1) *
            (scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)) *
              scaleScalar m₀' w₀' s ^ (2 ^ (j - 1))) = 1 := by
          calc Ring.inverse (scaleScalar m₀' w₀' s) *
                Ring.inverse (scaleScalar m₀' w₀' s) ^ (2 ^ j - 1) *
                (scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)) * scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)))
              = Ring.inverse (scaleScalar m₀' w₀' s) ^ (2 ^ j - 1 + 1) *
                  scaleScalar m₀' w₀' s ^ (2 ^ (j - 1) + 2 ^ (j - 1)) := by
                    rw [mul_comm (Ring.inverse (scaleScalar m₀' w₀' s)), ← pow_succ]
                    rw [← pow_add]
            _ = Ring.inverse (scaleScalar m₀' w₀' s) ^ (2 ^ j) *
                  scaleScalar m₀' w₀' s ^ (2 ^ j) := by
                    rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← two_mul, ← hpow_j]
            _ = 1 := by rw [← mul_pow, Ring.inverse_mul_cancel _ hl', one_pow]
        have hscal : (Ring.inverse (scaleScalar m₀' w₀' s) *
              (detD m₀' w₀' ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) *
                Ring.inverse (scaleScalar m₀' w₀' s) ^ (2 ^ j - 1))) *
              (scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)) *
                ((Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1)) ^ (2 ^ (j - 1)) *
                  scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)))) = 1 := by
          calc (Ring.inverse (scaleScalar m₀' w₀' s) *
                (detD m₀' w₀' ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) *
                  Ring.inverse (scaleScalar m₀' w₀' s) ^ (2 ^ j - 1))) *
                (scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)) *
                  ((Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1)) ^ (2 ^ (j - 1)) *
                    scaleScalar m₀' w₀' s ^ (2 ^ (j - 1))))
              = (detD m₀' w₀' ^ ((2 ^ s.length - 1) * 2 ^ (j - 1)) *
                  (Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1)) ^ (2 ^ (j - 1))) *
                (Ring.inverse (scaleScalar m₀' w₀' s) *
                  Ring.inverse (scaleScalar m₀' w₀' s) ^ (2 ^ j - 1) *
                  (scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)) *
                    scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)))) := by ring
            _ = 1 := by rw [hdd, hll, mul_one]
        rw [hscal, one_smul]
      rw [coeffCIter_succ_shift, c₁InvIter_succ_shift, hinv_Lq1, ← hLprime,
        mul_comm (bigL (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s q')
          (scaleScalar m₀' w₀' s),
        ← smul_smul (scaleScalar m₀' w₀' s), smul_pow, mul_comm (Ring.inverse _) (Ring.inverse _),
        ← smul_smul (Ring.inverse (scaleScalar m₀' w₀' s)), smul_mul_assoc,
        mul_smul_comm (scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)))]
      rw [smul_pow] at ih'
      rw [smul_pow]
      calc Ring.inverse (scaleScalar m₀' w₀' s) •
            (scaleScalar m₀' w₀' s ^ (2 ^ (j - 1)) •
              ((Ring.inverse (bigL (renormPair s (m₀', w₀')).1
                  (renormPair s (m₀', w₀')).2 s q') •
                  coeffCIter (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s q' j) *
                (bigL (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s q' ^ (2 ^ (j - 1)) •
                  c₁InvIter (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s q' ^
                    (2 ^ (j - 1)))))
          = (Ring.inverse (scaleScalar m₀' w₀' s) •
              coeffC (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s j) *
              (scaleScalar m₀' w₀' s •
                c₁Inv (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s) ^
                (2 ^ (j - 1)) := by
              rw [ih', smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm, ← smul_smul]
        _ = coeffC m₀' w₀' s j * c₁Inv m₀' w₀' s ^ (2 ^ (j - 1)) := hbase_step
  have hdiv := hL m₀ w₀ hd hr hco q
  refine ⟨hdiv, ?_⟩
  have huq := isUnit_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last q
  have hLq := (isUnit_bigL m₀ w₀ hd hr hco hs_len hs_even hs_last q).2
  have hprod_id2 :
      (bigL m₀ w₀ s q • c₁InvIter m₀ w₀ s q) ^ (2 ^ (j - 1)) *
        (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ (j - 1)) = 1 := by
    have hcomm_qi : Commute (c₁InvIter m₀ w₀ s q) (coeffCIter m₀ w₀ s q 1) :=
      (coeffC_one_comm_c₁Inv _ _ hs_len).symm
    rw [smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow,
      Ring.mul_inverse_cancel _ hLq, one_pow, one_smul, ← hcomm_qi.mul_pow]
    dsimp only [c₁InvIter, coeffCIter]
    rw [(coeffC_one_mul_c₁Inv _ _ huq.1 huq.2.1 huq.2.2 hs_len).2, one_pow]
  have hco_eq : coInv ((renormPair s)^[q] (m₀, w₀)).1 ((renormPair s)^[q] (m₀, w₀)).2 =
      Ring.inverse (bigL m₀ w₀ s q) • coInv m₀ w₀ :=
    coInv_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last q
  have hcomm_c : coeffC m₀ w₀ s j * coeffCIter m₀ w₀ s q 1 =
      coeffCIter m₀ w₀ s q 1 * coeffC m₀ w₀ s j := by
    simp only [coeffCIter, coeffC_def, hco_eq, smul_pow, smul_smul, smul_mul_assoc,
      mul_smul_comm, coInv_pow_comm, mul_comm]
  have hcomm_inv : c₁Inv m₀ w₀ s * coeffCIter m₀ w₀ s q 1 =
      coeffCIter m₀ w₀ s q 1 * c₁Inv m₀ w₀ s := by
    simp only [coeffCIter, coeffC_def, c₁Inv_def, hco_eq]
    cases digitParity (s.take 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, smul_pow, smul_smul, smul_mul_assoc,
        mul_smul_comm]
      congr 1
      · ring
      · rw [one_mul, mul_one]
    · simp only [↓reduceIte, smul_pow, smul_smul, smul_mul_assoc, mul_smul_comm]
      congr 1
      · ring
      · simpa [pow_one] using (coInv_pow_mul_coMat_comm m₀ w₀ (expE (s.take 1)) 1).symm
  calc Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j
      = (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j) * 1 := (mul_one _).symm
    _ = (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j) *
          ((bigL m₀ w₀ s q • c₁InvIter m₀ w₀ s q) ^ (2 ^ (j - 1)) *
            (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ (j - 1))) := by
          rw [hprod_id2]
    _ = ((Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j) *
            (bigL m₀ w₀ s q • c₁InvIter m₀ w₀ s q) ^ (2 ^ (j - 1))) *
          (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ (j - 1)) := by
          rw [mul_assoc]
    _ = (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1))) *
          (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ (j - 1)) := by rw [hdiv]
    _ = (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ (j - 1)) *
          (coeffC m₀ w₀ s j * c₁Inv m₀ w₀ s ^ (2 ^ (j - 1))) := by
          have hc1 : Commute (coeffC m₀ w₀ s j)
              (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) :=
            Commute.smul_right hcomm_c _
          have hc2 : Commute (c₁Inv m₀ w₀ s)
              (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) :=
            Commute.smul_right hcomm_inv _
          exact ((hc1.mul_left (hc2.pow_left _)).pow_right _).eq

/-- Step recurrence ratio for `coeffCIter`: for all $q \ge 0$,
$\frac{c_1^{(q+1)} / L_{q+1}}{(c_1^{(q)} / L_q)^{2^k}} = \frac{c'_1 / l}{c_1^{2^k}}$, together with
its closed-form expression depending on `digitParity (s.take 1)`. -/
theorem coeffCIter_one_succ_mul_c₁Inv_pow (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) (q : ℕ) :
    let ratio :=
      Ring.inverse (scaleScalar m₀ w₀ s) •
        coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s 1 *
        c₁Inv m₀ w₀ s ^ (2 ^ s.length)
    (Ring.inverse (bigL m₀ w₀ s (q + 1)) • coeffCIter m₀ w₀ s (q + 1) 1) =
        (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ s.length) * ratio ∧
      ratio =
        if digitParity (s.take 1) then
          (Ring.inverse (scaleScalar m₀ w₀ s) ^ 2) • coMat m₀ w₀ ^ (2 ^ s.length - 1)
        else
          (traceR m₀ w₀ ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀ w₀ s) ^ 2) •
            (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hl := isUnit_scaleScalar m₀ w₀ hr hco s
  have hstep1 : ∀ (m₀' w₀' : Matrix (Fin 2) (Fin 2) R),
      IsUnit (detD m₀' w₀') → IsUnit (traceR m₀' w₀') → IsUnit (coMat m₀' w₀').det →
      coeffC (renormPair s (m₀', w₀')).1 (renormPair s (m₀', w₀')).2 s 1 *
        c₁Inv m₀' w₀' s ^ (2 ^ s.length) =
        if digitParity (s.take 1) then
          Ring.inverse (scaleScalar m₀' w₀' s) • coMat m₀' w₀' ^ (2 ^ s.length - 1)
        else
          (traceR m₀' w₀' ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀' w₀' s)) •
            (1 : Matrix (Fin 2) (Fin 2) R) := by
    intro m₀' w₀' hd' hr' hco'
    have hpowk : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
    have hc1pow : c₁Inv m₀' w₀' s ^ (2 ^ s.length) =
        c₁Inv m₀' w₀' s * c₁Inv m₀' w₀' s ^ (2 ^ s.length - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpowk]
    rw [coeffC_one_renormPair m₀' w₀' hr' hco' hs_len hs_even hs_last, smul_mul_assoc, hc1pow,
      ← mul_assoc (coeffC m₀' w₀' s 1), (coeffC_one_mul_c₁Inv m₀' w₀' hd' hr' hco' hs_len).1,
      one_mul, c₁Inv_def]
    cases digitParity (s.take 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, smul_pow, one_pow, smul_smul, mul_pow]
      congr 1
      calc (detD m₀' w₀' ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀' w₀' s)) *
            (Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1) *
              traceR m₀' w₀' ^ (2 ^ s.length - 1))
          = (detD m₀' w₀' ^ (2 ^ s.length - 1) *
              Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1)) *
            (traceR m₀' w₀' ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀' w₀' s)) := by
              ring
        _ = traceR m₀' w₀' ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀' w₀' s) := by
            rw [← mul_pow, Ring.mul_inverse_cancel _ hd', one_pow, one_mul]
    · simp only [↓reduceIte, smul_pow, smul_smul]
      congr 1
      calc (detD m₀' w₀' ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀' w₀' s)) *
            Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1)
          = (detD m₀' w₀' ^ (2 ^ s.length - 1) *
              Ring.inverse (detD m₀' w₀') ^ (2 ^ s.length - 1)) *
            Ring.inverse (scaleScalar m₀' w₀' s) := by ring
        _ = Ring.inverse (scaleScalar m₀' w₀' s) := by
            rw [← mul_pow, Ring.mul_inverse_cancel _ hd', one_pow, one_mul]
  have hratio_eq :
      Ring.inverse (scaleScalar m₀ w₀ s) •
        coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s 1 *
        c₁Inv m₀ w₀ s ^ (2 ^ s.length) =
        if digitParity (s.take 1) then
          (Ring.inverse (scaleScalar m₀ w₀ s) ^ 2) • coMat m₀ w₀ ^ (2 ^ s.length - 1)
        else
          (traceR m₀ w₀ ^ (2 ^ s.length - 1) * Ring.inverse (scaleScalar m₀ w₀ s) ^ 2) •
            (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [smul_mul_assoc, hstep1 m₀ w₀ hd hr hco]
    cases digitParity (s.take 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, sq]
      congr 1; ring
    · simp only [↓reduceIte, smul_smul, sq]
  have horbit : ∀ q',
      coeffCIter m₀ w₀ s (q' + 1) 1 * c₁InvIter m₀ w₀ s q' ^ (2 ^ s.length) =
        coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s 1 *
          c₁Inv m₀ w₀ s ^ (2 ^ s.length) := by
    intro q'
    induction q' with
    | zero => rfl
    | succ q' ih =>
      have hu := isUnit_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last q'
      have hstep := isUnit_renormPair _ _ hu.1 hu.2.1 hu.2.2 hs_len hs_even hs_last
      have hiter1 : (renormPair s)^[q' + 2] (m₀, w₀) =
          renormPair s ((renormPair s)^[q' + 1] (m₀, w₀)) := Function.iterate_succ_apply' _ _ _
      have hiter0 : (renormPair s)^[q' + 1] (m₀, w₀) =
          renormPair s ((renormPair s)^[q'] (m₀, w₀)) := Function.iterate_succ_apply' _ _ _
      have hnext : coeffCIter m₀ w₀ s (q' + 2) 1 * c₁InvIter m₀ w₀ s (q' + 1) ^ (2 ^ s.length) =
          coeffCIter m₀ w₀ s (q' + 1) 1 * c₁InvIter m₀ w₀ s q' ^ (2 ^ s.length) := by
        change coeffC ((renormPair s)^[q' + 2] (m₀, w₀)).1
            ((renormPair s)^[q' + 2] (m₀, w₀)).2 s 1 *
            c₁Inv ((renormPair s)^[q' + 1] (m₀, w₀)).1
              ((renormPair s)^[q' + 1] (m₀, w₀)).2 s ^ (2 ^ s.length) =
          coeffC ((renormPair s)^[q' + 1] (m₀, w₀)).1
            ((renormPair s)^[q' + 1] (m₀, w₀)).2 s 1 *
            c₁Inv ((renormPair s)^[q'] (m₀, w₀)).1
              ((renormPair s)^[q'] (m₀, w₀)).2 s ^ (2 ^ s.length)
        rw [hiter1, hiter0, hstep1 _ _ hstep.1 hstep.2.1 hstep.2.2,
          hstep1 _ _ hu.1 hu.2.1 hu.2.2,
          traceR_renormPair _ _ hu.2.1 hu.2.2 hs_len hs_even hs_last,
          coMat_renormPair _ _ hu.2.1 hu.2.2 hs_len hs_even hs_last,
          scaleScalar_renormPair _ _ hu.2.1 hu.2.2 hs_len hs_even hs_last]
        have hu_l := isUnit_scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
          ((renormPair s)^[q'] (m₀, w₀)).2 hu.2.1 hu.2.2 s
        have hpowk : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
        have hinv_lpow : Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
            ((renormPair s)^[q'] (m₀, w₀)).2 s) ^ (2 ^ s.length) =
            Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
              ((renormPair s)^[q'] (m₀, w₀)).2 s) ^ (2 ^ s.length - 1) *
              Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                ((renormPair s)^[q'] (m₀, w₀)).2 s) := by
          rw [← pow_succ, Nat.sub_add_cancel hpowk]
        cases digitParity (s.take 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_pow]
          rw [ringInverse_pow_of_isUnit hu_l (2 ^ s.length), hinv_lpow]
          congr 1
          calc (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                  ((renormPair s)^[q'] (m₀, w₀)).2 s ^ (2 ^ s.length - 1) *
                traceR ((renormPair s)^[q'] (m₀, w₀)).1
                  ((renormPair s)^[q'] (m₀, w₀)).2 ^ (2 ^ s.length - 1)) *
              (Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                  ((renormPair s)^[q'] (m₀, w₀)).2 s) ^ (2 ^ s.length - 1) *
                Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                  ((renormPair s)^[q'] (m₀, w₀)).2 s))
              = (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                    ((renormPair s)^[q'] (m₀, w₀)).2 s ^ (2 ^ s.length - 1) *
                  Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                    ((renormPair s)^[q'] (m₀, w₀)).2 s) ^ (2 ^ s.length - 1)) *
                (traceR ((renormPair s)^[q'] (m₀, w₀)).1
                    ((renormPair s)^[q'] (m₀, w₀)).2 ^ (2 ^ s.length - 1) *
                  Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                    ((renormPair s)^[q'] (m₀, w₀)).2 s)) := by ring
            _ = _ := by rw [← mul_pow, Ring.mul_inverse_cancel _ hu_l, one_pow, one_mul]
        · simp only [↓reduceIte, smul_pow, smul_smul]
          rw [ringInverse_pow_of_isUnit hu_l (2 ^ s.length), hinv_lpow]
          congr 1
          calc (Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                  ((renormPair s)^[q'] (m₀, w₀)).2 s) ^ (2 ^ s.length - 1) *
                Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                  ((renormPair s)^[q'] (m₀, w₀)).2 s)) *
              scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                ((renormPair s)^[q'] (m₀, w₀)).2 s ^ (2 ^ s.length - 1)
              = (Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                    ((renormPair s)^[q'] (m₀, w₀)).2 s) ^ (2 ^ s.length - 1) *
                  scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                    ((renormPair s)^[q'] (m₀, w₀)).2 s ^ (2 ^ s.length - 1)) *
                Ring.inverse (scaleScalar ((renormPair s)^[q'] (m₀, w₀)).1
                  ((renormPair s)^[q'] (m₀, w₀)).2 s) := by ring
            _ = _ := by rw [← mul_pow, Ring.inverse_mul_cancel _ hu_l, one_pow, one_mul]
      exact hnext.trans ih
  have huq := isUnit_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last q
  have hLq := (isUnit_bigL m₀ w₀ hd hr hco hs_len hs_even hs_last q).2
  have hLq1_eq := bigL_succ_eq_pow_mul m₀ w₀ hd hr hco hs_len hs_even hs_last q
  have hinv_Lq1 : Ring.inverse (bigL m₀ w₀ s (q + 1)) =
      Ring.inverse (bigL m₀ w₀ s q) ^ (2 ^ s.length) * Ring.inverse (scaleScalar m₀ w₀ s) := by
    rw [hLq1_eq, ringInverse_mul_of_isUnit (hLq.pow _) hl, ringInverse_pow_of_isUnit hLq _]
  have hcomm_ratio :
      (coeffCIter m₀ w₀ s q 1) ^ (2 ^ s.length) *
        (c₁InvIter m₀ w₀ s q) ^ (2 ^ s.length) = 1 := by
    have hcm : Commute (coeffCIter m₀ w₀ s q 1) (c₁InvIter m₀ w₀ s q) :=
      coeffC_one_comm_c₁Inv _ _ hs_len
    rw [← hcm.mul_pow]
    dsimp only [coeffCIter, c₁InvIter]
    rw [(coeffC_one_mul_c₁Inv _ _ huq.1 huq.2.1 huq.2.2 hs_len).1, one_pow]
  have hcoq := coInv_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last q
  have hcoq1 := coInv_renormIter m₀ w₀ hd hr hco hs_len hs_even hs_last (q + 1)
  have hcomm_iter : coeffCIter m₀ w₀ s (q + 1) 1 * coeffCIter m₀ w₀ s q 1 =
      coeffCIter m₀ w₀ s q 1 * coeffCIter m₀ w₀ s (q + 1) 1 := by
    simp only [coeffCIter, coeffC_def, hcoq, hcoq1, smul_pow, smul_smul, smul_mul_assoc,
      mul_smul_comm, mul_comm]
  refine ⟨?_, hratio_eq⟩
  calc Ring.inverse (bigL m₀ w₀ s (q + 1)) • coeffCIter m₀ w₀ s (q + 1) 1
      = Ring.inverse (bigL m₀ w₀ s (q + 1)) • (coeffCIter m₀ w₀ s (q + 1) 1 * 1) := by
        rw [mul_one]
    _ = Ring.inverse (bigL m₀ w₀ s (q + 1)) •
          (coeffCIter m₀ w₀ s (q + 1) 1 *
            (coeffCIter m₀ w₀ s q 1 ^ (2 ^ s.length) * c₁InvIter m₀ w₀ s q ^ (2 ^ s.length))) := by
        rw [hcomm_ratio]
    _ = (Ring.inverse (bigL m₀ w₀ s q) ^ (2 ^ s.length) * Ring.inverse (scaleScalar m₀ w₀ s)) •
          (coeffCIter m₀ w₀ s q 1 ^ (2 ^ s.length) *
            (coeffCIter m₀ w₀ s (q + 1) 1 * c₁InvIter m₀ w₀ s q ^ (2 ^ s.length))) := by
        rw [hinv_Lq1, ← mul_assoc, (Commute.pow_right hcomm_iter (2 ^ s.length)).eq, mul_assoc]
    _ = (Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q 1) ^ (2 ^ s.length) *
          (Ring.inverse (scaleScalar m₀ w₀ s) •
            coeffC (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s 1 *
            c₁Inv m₀ w₀ s ^ (2 ^ s.length)) := by
        rw [smul_pow, horbit q, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Renormalized matrix expansion along repeated periods: for every $i \ge 1$,
$m_{1 s^i} = L_i \cdot (m_1 + \sum_{q=0}^{i-1} \sum_{j=1}^k c_j^{(q)} / L_q)$. -/
theorem matM_replicate_eq_bigL_smul_add_sum (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit (detD m₀ w₀)) (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs_len : 1 ≤ s.length) (hs_even : digitParity s = false)
    (hs_last : s.getLast? = some true) {i : ℕ} (hi : 1 ≤ i) :
    matM m₀ w₀ (List.replicate i s).flatten =
      bigL m₀ w₀ s i •
        (matM₁ m₀ w₀ +
          ∑ q ∈ Finset.range i, ∑ j ∈ Finset.Icc 1 s.length,
            Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j) := by
  induction i, hi using Nat.le_induction generalizing m₀ w₀ with
  | base =>
    have hM := (matM_eq_of_digitParity_false hr hco hs_len hs_even).1
    simp only [List.replicate_one, List.flatten_singleton, Finset.range_one, Finset.sum_singleton,
      bigL_zero, Ring.inverse_one, one_smul, coeffCIter_zero, bigL_succ, smallLIter_zero,
      one_mul]
    rw [hM, scaleFactor_eq_scaleScalar_smul m₀ w₀ hs_even, mul_smul_comm, mul_one]
  | succ i hi ih =>
    have hstep := isUnit_renormPair m₀ w₀ hd hr hco hs_len hs_even hs_last
    have ih' := ih (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 hstep.1 hstep.2.1 hstep.2.2
    have hshift_mat :
        matM (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 (List.replicate i s).flatten =
          matM m₀ w₀ (List.replicate (i + 1) s).flatten := by
      have h := matM_shift_of_last_true m₀ w₀ hs_last (List.replicate i s).flatten
      simpa only [renormPair_def, List.replicate_succ, List.flatten_cons] using h
    have hM1 := (matM_eq_of_digitParity_false hr hco hs_len hs_even).1
    rw [← hshift_mat, ih', bigL_renormPair m₀ w₀ hr hco s i, matM₁_renormPair m₀ w₀ hs_last, hM1,
      scaleFactor_eq_scaleScalar_smul m₀ w₀ hs_even, mul_smul_comm, mul_one]
    have hl := isUnit_scaleScalar m₀ w₀ hr hco s
    have hsum_shift :
        (∑ q ∈ Finset.range i, ∑ j ∈ Finset.Icc 1 s.length,
          Ring.inverse (bigL (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q) •
            coeffCIter (renormPair s (m₀, w₀)).1 (renormPair s (m₀, w₀)).2 s q j) =
          scaleScalar m₀ w₀ s •
            ∑ q ∈ Finset.range i, ∑ j ∈ Finset.Icc 1 s.length,
              Ring.inverse (bigL m₀ w₀ s (q + 1)) • coeffCIter m₀ w₀ s (q + 1) j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bigL_renormPair m₀ w₀ hr hco s q,
        ringInverse_mul_of_isUnit
          (isUnit_bigL m₀ w₀ hd hr hco hs_len hs_even hs_last (q + 1)).2
          (isUnit_ringInverse_of_isUnit hl),
        ← coeffCIter_succ_shift]
      have hinv_inv : Ring.inverse (Ring.inverse (scaleScalar m₀ w₀ s)) = scaleScalar m₀ w₀ s := by
        rcases hl with ⟨u, hu⟩
        rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
      rw [hinv_inv, mul_comm (Ring.inverse (bigL m₀ w₀ s (q + 1))), smul_smul]
    rw [hsum_shift, ← smul_add, smul_smul]
    have hscal : (bigL m₀ w₀ s (i + 1) * Ring.inverse (scaleScalar m₀ w₀ s)) *
        scaleScalar m₀ w₀ s = bigL m₀ w₀ s (i + 1) := by
      rw [mul_assoc, Ring.inverse_mul_cancel _ hl, mul_one]
    rw [hscal]
    congr 1
    rw [Finset.sum_range_succ' (fun q ↦ ∑ j ∈ Finset.Icc 1 s.length,
        Ring.inverse (bigL m₀ w₀ s q) • coeffCIter m₀ w₀ s q j) i,
      bigL_zero, Ring.inverse_one]
    simp only [one_smul, coeffCIter_zero]
    abel

end Renormalization

end Papers.arxiv_2301_09958
