module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitar Trenev, Pauline J Ollitrault,
   Stuart M. Harwood, Tanvi P. Gujarati, Sumathy Raman, Antonio Mezzacapo, Sarah Mostame,
   "Refining resource estimation for the quantum computation of vibrational molecular spectra
   through Trotter error analysis", arXiv:2311.03719, https://arxiv.org/abs/2311.03719, DOI:
   https://doi.org/10.22331/q-2025-02-11-1630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nested Commutators and Weighted Pauli Strings

This module formalizes Section 3.2 of Trenev et al.,
`arXiv:2311.03719`, establishing the algebraic evaluation of nested commutators for pairwise
commuting or anti-commuting operators and for weighted multi-qubit Pauli strings.

## Main definitions

* `Papers.arxiv_2311_03719.nestedCommutator`: the `p`-fold nested ring commutator
  `[P_p, [..., [P_1, P_0]...]]`.
* `Papers.arxiv_2311_03719.orderedProd`: the reverse-ordered product `P_p * ... * P_1 * P_0`.
* `Papers.arxiv_2311_03719.antiCommCount`: the number of indices `j < i` for which
  `P_j * P_i = -(P_i * P_j)`.
* `Papers.arxiv_2311_03719.AllOddAntiComm`: the odd-parity anti-commutation condition across
  `i ∈ {1, ..., p}`.
* `Papers.arxiv_2311_03719.hermitianPauliString`: the Hermitian `n`-qubit Pauli string
  `i^{|a ∧ b|} X^a Z^b` built on `Cslib.Quantum.pauliString`.
* `Papers.arxiv_2311_03719.WeightedPauliString`: a real-weighted multi-qubit Pauli string
  `c * P(a, b)` with matrix realization `WeightedPauliString.toMatrix`.

## Main results

* `Papers.arxiv_2311_03719.nestedCommutator_eq_pow_two_mul_orderedProd` and
  `Papers.arxiv_2311_03719.nestedCommutator_eq_zero_of_not_allOddAntiComm`:
  Proposition 1 (`\label{prop:zero_or_not}`, `main.tex:651-665`).
* `Papers.arxiv_2311_03719.nestedCommutator_weightedPauliString_eq_zero_iff`:
  Proposition 2 (`\label{prop:zero_iff}`, `main.tex:706-714`).
* `Papers.arxiv_2311_03719.l2_opNorm_nestedCommutator_weightedPauliString_of_allOdd`,
  `Papers.arxiv_2311_03719.l2_opNorm_nestedCommutator_weightedPauliString_of_not_allOdd`, and
  `Papers.arxiv_2311_03719.card_strictLowerPairs`:
  norm dichotomy and `p(p + 1) / 2` pair-check bound (`main.tex:727`).
-/

public section

namespace Papers.arxiv_2311_03719

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### General nested commutators in an associative ring -/

/-- The `p`-fold nested commutator `[P_p, [P_{p-1}, ..., [P_1, P_0]...]]` in a ring `R`. -/
def nestedCommutator {R : Type*} [Ring R] : ∀ {p : ℕ}, (Fin (p + 1) → R) → R
  | 0, P => P 0
  | p + 1, P => ⁅P (Fin.last (p + 1)), nestedCommutator (fun k : Fin (p + 1) ↦ P k.castSucc)⁆

/-- The reverse-ordered product `P_p * P_{p-1} * ... * P_1 * P_0`. -/
def orderedProd {R : Type*} [Mul R] : ∀ {p : ℕ}, (Fin (p + 1) → R) → R
  | 0, P => P 0
  | p + 1, P => P (Fin.last (p + 1)) * orderedProd (fun k : Fin (p + 1) ↦ P k.castSucc)

@[simp]
theorem nestedCommutator_zero {R : Type*} [Ring R] (P : Fin 1 → R) :
    nestedCommutator P = P 0 := by
  rfl

@[simp]
theorem nestedCommutator_succ {R : Type*} [Ring R] {p : ℕ} (P : Fin (p + 2) → R) :
    nestedCommutator P =
      ⁅P (Fin.last (p + 1)), nestedCommutator (fun k : Fin (p + 1) ↦ P k.castSucc)⁆ := by
  rfl

@[simp]
theorem orderedProd_zero {R : Type*} [Mul R] (P : Fin 1 → R) :
    orderedProd P = P 0 := by
  rfl

@[simp]
theorem orderedProd_succ {R : Type*} [Mul R] {p : ℕ} (P : Fin (p + 2) → R) :
    orderedProd P =
      P (Fin.last (p + 1)) * orderedProd (fun k : Fin (p + 1) ↦ P k.castSucc) := by
  rfl

/-- Number of indices `j < i` such that `P j` anti-commutes with `P i`, matching
`\mathrm{cardinality}(\{j : P_j P_i = -P_i P_j, j < i\})` in `main.tex:658`. -/
noncomputable def antiCommCount {R : Type*} [Ring R] {p : ℕ} (P : Fin (p + 1) → R)
    (i : Fin (p + 1)) : ℕ :=
  Set.ncard {j : Fin (p + 1) | j < i ∧ P j * P i = -(P i * P j)}

/-- A sequence of operators satisfies pairwise commutation or anti-commutation
(`P_i P_j = ± P_j P_i` for all `i, j`). -/
def PairwiseCommOrAntiComm {R : Type*} [Ring R] {p : ℕ} (P : Fin (p + 1) → R) : Prop :=
  ∀ i j : Fin (p + 1), P i * P j = P j * P i ∨ P i * P j = -(P j * P i)

/-- The odd-parity anti-commutation condition of Proposition 1: every `P_i` (`1 ≤ i ≤ p`)
anti-commutes with an odd number of earlier operators `P_j` (`j < i`). -/
def AllOddAntiComm {R : Type*} [Ring R] {p : ℕ} (P : Fin (p + 1) → R) : Prop :=
  ∀ i : Fin (p + 1), 0 < i.val → antiCommCount P i % 2 = 1

/-- Characterization of `antiCommCount` as the `Set.ncard` of earlier anti-commuting indices. -/
theorem antiCommCount_eq_ncard {R : Type*} [Ring R] {p : ℕ} (P : Fin (p + 1) → R)
    (i : Fin (p + 1)) :
    antiCommCount P i = Set.ncard {j : Fin (p + 1) | j < i ∧ P j * P i = -(P i * P j)} := by
  rfl

/-- Characterization of `AllOddAntiComm` in terms of `antiCommCount`. -/
theorem allOddAntiComm_iff {R : Type*} [Ring R] {p : ℕ} (P : Fin (p + 1) → R) :
    AllOddAntiComm P ↔ ∀ i : Fin (p + 1), 0 < i.val → antiCommCount P i % 2 = 1 := by
  rfl

private lemma neg_one_pow_mul_comm {R : Type*} [Ring R] (k : ℕ) (x : R) :
    (-1 : R) ^ k * x = x * (-1 : R) ^ k :=
  ((Commute.neg_one_left x).pow_left k).eq

private lemma ncard_antiComm_castSucc {R : Type*} [Ring R] {p : ℕ}
    (P : Fin (p + 2) → R) (i : Fin (p + 1)) :
    antiCommCount (fun k : Fin (p + 1) ↦ P k.castSucc) i = antiCommCount P i.castSucc := by
  unfold antiCommCount
  let s : Set (Fin (p + 1)) :=
    {j | j < i ∧ P j.castSucc * P i.castSucc = -(P i.castSucc * P j.castSucc)}
  let t : Set (Fin (p + 2)) :=
    {j | j < i.castSucc ∧ P j * P i.castSucc = -(P i.castSucc * P j)}
  change Set.ncard s = Set.ncard t
  have hImg : Fin.castSucc '' s = t := by
    ext j
    constructor
    · rintro ⟨k, ⟨hki, hkanti⟩, rfl⟩
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hki, hkanti⟩
    · rintro ⟨hji, hjanti⟩
      have hjlt : j.val < p + 1 := lt_trans hji i.isLt
      refine ⟨⟨j.val, hjlt⟩, ⟨hji, ?_⟩, Fin.ext rfl⟩
      have hjEq : Fin.castSucc ⟨j.val, hjlt⟩ = j := Fin.ext rfl
      rw [hjEq]
      exact hjanti
  rw [← hImg, Set.ncard_image_of_injective _ (Fin.castSucc_injective _)]

private lemma ncard_antiComm_last {R : Type*} [Ring R] {p : ℕ} (P : Fin (p + 2) → R) :
    antiCommCount P (Fin.last (p + 1)) =
      Set.ncard {j : Fin (p + 1) |
        P j.castSucc * P (Fin.last (p + 1)) = -(P (Fin.last (p + 1)) * P j.castSucc)} := by
  unfold antiCommCount
  let s : Set (Fin (p + 1)) :=
    {j | P j.castSucc * P (Fin.last (p + 1)) = -(P (Fin.last (p + 1)) * P j.castSucc)}
  let t : Set (Fin (p + 2)) :=
    {j | j < Fin.last (p + 1) ∧ P j * P (Fin.last (p + 1)) = -(P (Fin.last (p + 1)) * P j)}
  change Set.ncard t = Set.ncard s
  have hImg : Fin.castSucc '' s = t := by
    ext j
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Fin.castSucc_lt_last k, hk⟩
    · rintro ⟨hjlt, hjanti⟩
      refine ⟨⟨j.val, hjlt⟩, ?_, Fin.ext rfl⟩
      change P (Fin.castSucc ⟨j.val, hjlt⟩) * P (Fin.last (p + 1)) =
        -(P (Fin.last (p + 1)) * P (Fin.castSucc ⟨j.val, hjlt⟩))
      have hjEq : Fin.castSucc ⟨j.val, hjlt⟩ = j := Fin.ext rfl
      rw [hjEq]
      exact hjanti
  rw [← hImg, Set.ncard_image_of_injective _ (Fin.castSucc_injective _)]

private lemma orderedProd_mul_comm_sign {R : Type*} [Ring R] :
    ∀ {p : ℕ} (P : Fin (p + 1) → R) (Q : R),
      (∀ j : Fin (p + 1), P j * Q = Q * P j ∨ P j * Q = -(Q * P j)) →
      orderedProd P * Q =
        (-1 : R) ^ (Set.ncard {j : Fin (p + 1) | P j * Q = -(Q * P j)}) * (Q * orderedProd P)
  | 0, P, Q, hPQ => by
    simp only [orderedProd_zero]
    by_cases hAnti : P 0 * Q = -(Q * P 0)
    · have hSet : {j : Fin 1 | P j * Q = -(Q * P j)} = Set.univ := by
        ext j
        fin_cases j
        simpa using hAnti
      rw [hSet, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, pow_one, neg_one_mul]
      exact hAnti
    · have hComm : P 0 * Q = Q * P 0 := (hPQ 0).resolve_right hAnti
      have hSet : {j : Fin 1 | P j * Q = -(Q * P j)} = ∅ := by
        ext j
        fin_cases j
        simpa using hAnti
      rw [hSet, Set.ncard_empty, pow_zero, one_mul]
      exact hComm
  | p + 1, P, Q, hPQ => by
    let P' : Fin (p + 1) → R := fun k ↦ P k.castSucc
    have ih := orderedProd_mul_comm_sign P' Q (fun j ↦ hPQ j.castSucc)
    let s : Set (Fin (p + 2)) := {j | P j * Q = -(Q * P j)}
    let sInit : Set (Fin (p + 1)) := {j | P' j * Q = -(Q * P' j)}
    by_cases hL : P (Fin.last (p + 1)) * Q = -(Q * P (Fin.last (p + 1)))
    · have hSplit : s = Fin.castSucc '' sInit ∪ {Fin.last (p + 1)} := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [s, hL]
        · intro k
          simp [s, sInit, P', Fin.castSucc_ne_last]
      have hDisj : Disjoint (Fin.castSucc '' sInit) {Fin.last (p + 1)} := by
        rw [Set.disjoint_left]
        rintro _ ⟨k, _, rfl⟩ hx2
        exact Fin.castSucc_ne_last k hx2
      have hCard : Set.ncard s = Set.ncard sInit + 1 := by
        rw [hSplit, Set.ncard_union_eq hDisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ (Fin.castSucc_injective _), Set.ncard_singleton]
      calc
        orderedProd P * Q = P (Fin.last (p + 1)) * (orderedProd P' * Q) := by
          rw [orderedProd_succ, mul_assoc]
        _ = P (Fin.last (p + 1)) * ((-1 : R) ^ Set.ncard sInit * (Q * orderedProd P')) := by
          rw [ih]
        _ = (-1 : R) ^ Set.ncard sInit * ((P (Fin.last (p + 1)) * Q) * orderedProd P') := by
          rw [← mul_assoc, ← neg_one_pow_mul_comm, mul_assoc, mul_assoc]
        _ = (-1 : R) ^ Set.ncard sInit * (-(Q * P (Fin.last (p + 1))) * orderedProd P') := by
          rw [hL]
        _ = (-1 : R) ^ Set.ncard s * (Q * orderedProd P) := by
          rw [hCard, pow_succ, orderedProd_succ]
          simp [P', mul_assoc]
    · have hComm : P (Fin.last (p + 1)) * Q = Q * P (Fin.last (p + 1)) :=
        (hPQ (Fin.last (p + 1))).resolve_right hL
      have hSplit : s = Fin.castSucc '' sInit := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [s, hL, Fin.castSucc_ne_last]
        · intro k
          simp [s, sInit, P']
      have hCard : Set.ncard s = Set.ncard sInit := by
        rw [hSplit, Set.ncard_image_of_injective _ (Fin.castSucc_injective _)]
      calc
        orderedProd P * Q = P (Fin.last (p + 1)) * (orderedProd P' * Q) := by
          rw [orderedProd_succ, mul_assoc]
        _ = P (Fin.last (p + 1)) * ((-1 : R) ^ Set.ncard sInit * (Q * orderedProd P')) := by
          rw [ih]
        _ = (-1 : R) ^ Set.ncard sInit * ((P (Fin.last (p + 1)) * Q) * orderedProd P') := by
          rw [← mul_assoc, ← neg_one_pow_mul_comm, mul_assoc, mul_assoc]
        _ = (-1 : R) ^ Set.ncard sInit * ((Q * P (Fin.last (p + 1))) * orderedProd P') := by
          rw [hComm]
        _ = (-1 : R) ^ Set.ncard s * (Q * orderedProd P) := by
          rw [hCard, orderedProd_succ]
          simp [P', mul_assoc]

private theorem nestedCommutator_dichotomy {R : Type*} [Ring R] :
    ∀ {p : ℕ} (P : Fin (p + 1) → R),
      PairwiseCommOrAntiComm P →
      (AllOddAntiComm P → nestedCommutator P = (2 : R) ^ p * orderedProd P) ∧
      (¬ AllOddAntiComm P → nestedCommutator P = 0)
  | 0, P, _ => by
    have hAll : AllOddAntiComm P := by
      intro i hi
      omega
    exact ⟨fun _ ↦ by simp, fun hNot ↦ absurd hAll hNot⟩
  | p + 1, P, hP => by
    let P' : Fin (p + 1) → R := fun k ↦ P k.castSucc
    have hP' : PairwiseCommOrAntiComm P' := fun i j ↦ hP i.castSucc j.castSucc
    have ⟨ihPos, ihNeg⟩ := nestedCommutator_dichotomy P' hP'
    have hAll_iff :
        AllOddAntiComm P ↔ AllOddAntiComm P' ∧ antiCommCount P (Fin.last (p + 1)) % 2 = 1 := by
      constructor
      · intro hAll
        refine ⟨fun i hi ↦ ?_, hAll (Fin.last (p + 1)) (Nat.succ_pos p)⟩
        rw [ncard_antiComm_castSucc]
        exact hAll i.castSucc hi
      · rintro ⟨hInit, hLast⟩ i
        refine Fin.lastCases ?_ ?_ i
        · intro _
          exact hLast
        · intro k hk
          rw [← ncard_antiComm_castSucc]
          exact hInit k hk
    have hCommSign :
        orderedProd P' * P (Fin.last (p + 1)) =
          (-1 : R) ^ antiCommCount P (Fin.last (p + 1)) *
            (P (Fin.last (p + 1)) * orderedProd P') := by
      rw [ncard_antiComm_last]
      exact orderedProd_mul_comm_sign P' (P (Fin.last (p + 1)))
        (fun j ↦ hP j.castSucc (Fin.last (p + 1)))
    have hTwoComm : ∀ x : R, (2 : R) ^ p * x = x * (2 : R) ^ p := fun x ↦
      ((Commute.ofNat_left 2 x).pow_left p).eq
    constructor
    · intro hAll
      rcases hAll_iff.mp hAll with ⟨hInit, hLast⟩
      have hInner : nestedCommutator P' = (2 : R) ^ p * orderedProd P' := ihPos hInit
      have hNeg : (-1 : R) ^ antiCommCount P (Fin.last (p + 1)) = -1 :=
        Odd.neg_one_pow (Nat.odd_iff.mpr hLast)
      rw [nestedCommutator_succ, show (fun k : Fin (p + 1) ↦ P k.castSucc) = P' from rfl,
        hInner, Ring.lie_def, orderedProd_succ]
      calc
        P (Fin.last (p + 1)) * ((2 : R) ^ p * orderedProd P') -
            (2 : R) ^ p * orderedProd P' * P (Fin.last (p + 1))
            = (2 : R) ^ p * (P (Fin.last (p + 1)) * orderedProd P') -
              (2 : R) ^ p * (orderedProd P' * P (Fin.last (p + 1))) := by
                rw [← mul_assoc, ← hTwoComm, mul_assoc, mul_assoc]
        _ = (2 : R) ^ p * (P (Fin.last (p + 1)) * orderedProd P') -
              (2 : R) ^ p * (-(P (Fin.last (p + 1)) * orderedProd P')) := by
                rw [hCommSign, hNeg, neg_one_mul]
        _ = (2 : R) ^ (p + 1) * (P (Fin.last (p + 1)) * orderedProd P') := by
                rw [mul_neg, sub_neg_eq_add, ← two_mul, ← mul_assoc, pow_succ']
    · intro hNotAll
      by_cases hInit : AllOddAntiComm P'
      · have hLast : antiCommCount P (Fin.last (p + 1)) % 2 ≠ 1 := fun h ↦
          hNotAll (hAll_iff.mpr ⟨hInit, h⟩)
        have hEven : Even (antiCommCount P (Fin.last (p + 1))) :=
          Nat.even_iff.mpr (by omega)
        have hOne : (-1 : R) ^ antiCommCount P (Fin.last (p + 1)) = 1 := hEven.neg_one_pow
        have hInner : nestedCommutator P' = (2 : R) ^ p * orderedProd P' := ihPos hInit
        rw [nestedCommutator_succ, show (fun k : Fin (p + 1) ↦ P k.castSucc) = P' from rfl,
          hInner, Ring.lie_def]
        calc
          P (Fin.last (p + 1)) * ((2 : R) ^ p * orderedProd P') -
              (2 : R) ^ p * orderedProd P' * P (Fin.last (p + 1))
              = (2 : R) ^ p * (P (Fin.last (p + 1)) * orderedProd P') -
                (2 : R) ^ p * (orderedProd P' * P (Fin.last (p + 1))) := by
                  rw [← mul_assoc, ← hTwoComm, mul_assoc, mul_assoc]
          _ = (2 : R) ^ p * (P (Fin.last (p + 1)) * orderedProd P') -
                (2 : R) ^ p * (P (Fin.last (p + 1)) * orderedProd P') := by
                  rw [hCommSign, hOne, one_mul]
          _ = 0 := sub_self _
      · have hInner : nestedCommutator P' = 0 := ihNeg hInit
        rw [nestedCommutator_succ, show (fun k : Fin (p + 1) ↦ P k.castSucc) = P' from rfl,
          hInner, Ring.lie_def, mul_zero, zero_mul, sub_zero]

/-- **Proposition 1 (`\label{prop:zero_or_not}`, `main.tex:651-665`, odd-parity branch)**:
if operators in an associative ring `R` pairwise commute or anti-commute and every `P_i`
(`1 ≤ i ≤ p`) anti-commutes with an odd number of earlier operators `P_j` (`j < i`), then
`[P_p, ..., [P_1, P_0]] = 2^p (P_p ... P_1 P_0)`. -/
theorem nestedCommutator_eq_pow_two_mul_orderedProd {R : Type*} [Ring R] {p : ℕ}
    (P : Fin (p + 1) → R) (hP : PairwiseCommOrAntiComm P) (hOdd : AllOddAntiComm P) :
    nestedCommutator P = (2 : R) ^ p * orderedProd P :=
  (nestedCommutator_dichotomy P hP).1 hOdd

/-- **Proposition 1 (`\label{prop:zero_or_not}`, `main.tex:651-665`, even-parity branch)**:
if operators in an associative ring `R` pairwise commute or anti-commute and some `P_i`
(`1 ≤ i ≤ p`) anti-commutes with an even number of earlier operators `P_j` (`j < i`), then
`[P_p, ..., [P_1, P_0]] = 0`. -/
theorem nestedCommutator_eq_zero_of_not_allOddAntiComm {R : Type*} [Ring R] {p : ℕ}
    (P : Fin (p + 1) → R) (hP : PairwiseCommOrAntiComm P)
    (hEven : ∃ i : Fin (p + 1), 0 < i.val ∧ antiCommCount P i % 2 = 0) :
    nestedCommutator P = 0 := by
  have hNotAll : ¬ AllOddAntiComm P := by
    intro hAll
    rcases hEven with ⟨i, hi, hmod⟩
    have h1 := hAll i hi
    omega
  exact (nestedCommutator_dichotomy P hP).2 hNotAll

/-! ### Hermitian and weighted multi-qubit Pauli strings -/

/-- Single-qubit Pauli matrix indexed by `(xBit, zBit) : Bool × Bool`:
`(false, false) ↦ I`, `(true, false) ↦ σˣ`, `(false, true) ↦ σᶻ`, `(true, true) ↦ σʸ`. -/
noncomputable def singlePauli (a b : Bool) : Matrix Bool Bool ℂ :=
  match a, b with
  | false, false => 1
  | true, false => Cslib.Quantum.pauliX
  | false, true => Cslib.Quantum.pauliZ
  | true, true => Cslib.Quantum.pauliY

@[simp]
theorem singlePauli_false_false : singlePauli false false = 1 := by
  rfl

@[simp]
theorem singlePauli_true_false : singlePauli true false = Cslib.Quantum.pauliX := by
  rfl

@[simp]
theorem singlePauli_false_true : singlePauli false true = Cslib.Quantum.pauliZ := by
  rfl

@[simp]
theorem singlePauli_true_true : singlePauli true true = Cslib.Quantum.pauliY := by
  rfl

/-- Number of qubit sites carrying a Pauli `Y` factor (`a q = true` and `b q = true`). -/
def pauliYCount {ι : Type*} [Fintype ι] (a b : ι → Bool) : ℕ :=
  (Finset.univ.filter fun q : ι ↦ a q && b q).card

/-- Hermitian multi-qubit Pauli string `P(a, b) = i^{|a ∧ b|} X^a Z^b` built on
`Cslib.Quantum.pauliString`. -/
noncomputable def hermitianPauliString {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (Complex.I ^ pauliYCount a b) • Cslib.Quantum.pauliString a b

private lemma signVal_bool_zero : Cslib.BitString.signVal (0 : Bool) = 1 :=
  Cslib.BitString.signVal_false

private lemma dotProduct_bool_eq_even_odd {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) = (-1 : ℂ) ^ pauliYCount a b := by
  have hMod : ∀ s : Finset ι,
      (Cslib.BitString.signVal (∑ q ∈ s, a q * b q) : ℂ) =
        (-1 : ℂ) ^ (s.filter fun q ↦ a q && b q).card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [signVal_bool_zero]
    | insert q s hqs ih =>
      rw [Finset.sum_insert hqs, Finset.filter_insert]
      change (Cslib.BitString.signVal ((a q && b q) ^^ ∑ r ∈ s, a r * b r) : ℂ) = _
      rw [Cslib.BitString.signVal_xor, Complex.ofReal_mul, ih]
      cases hq : (a q && b q)
      · simp
      · have hNotMem : q ∉ s.filter fun r ↦ a r && b r := by simp [hqs]
        simp only [↓reduceIte, Finset.card_insert_of_notMem hNotMem, pow_succ',
          Cslib.BitString.signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
  simpa [dotProduct, pauliYCount] using hMod Finset.univ

/-- `hermitianPauliString a b` is Hermitian. -/
theorem hermitianPauliString_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : (hermitianPauliString a b).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianPauliString, Matrix.conjTranspose_smul,
    Cslib.Quantum.pauliString, Matrix.conjTranspose_mul,
    (Cslib.Quantum.pauliZPow_isHermitian b).eq, (Cslib.Quantum.pauliXPow_isHermitian a).eq,
    Cslib.Quantum.pauliZPow_mul_pauliXPow, smul_smul, dotProduct_bool_eq_even_odd]
  congr 1
  simp only [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  norm_num

/-- Every Hermitian Pauli string squares to the identity matrix. -/
theorem hermitianPauliString_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : hermitianPauliString a b * hermitianPauliString a b = 1 := by
  have hMat :
      Cslib.Quantum.pauliXPow a * Cslib.Quantum.pauliZPow b *
          (Cslib.Quantum.pauliXPow a * Cslib.Quantum.pauliZPow b) =
        (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
    calc
      Cslib.Quantum.pauliXPow a * Cslib.Quantum.pauliZPow b *
          (Cslib.Quantum.pauliXPow a * Cslib.Quantum.pauliZPow b)
          = Cslib.Quantum.pauliXPow a *
              (Cslib.Quantum.pauliZPow b * Cslib.Quantum.pauliXPow a) *
              Cslib.Quantum.pauliZPow b := by simp only [mul_assoc]
      _ = Cslib.Quantum.pauliXPow a *
              ((Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) •
                (Cslib.Quantum.pauliXPow a * Cslib.Quantum.pauliZPow b)) *
              Cslib.Quantum.pauliZPow b := by rw [Cslib.Quantum.pauliZPow_mul_pauliXPow]
      _ = (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) •
              ((Cslib.Quantum.pauliXPow a * Cslib.Quantum.pauliXPow a) *
                (Cslib.Quantum.pauliZPow b * Cslib.Quantum.pauliZPow b)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
      _ = (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) • 1 := by
            rw [Cslib.Quantum.pauliXPow_mul_self, Cslib.Quantum.pauliZPow_mul_self, one_mul]
  rw [hermitianPauliString, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Cslib.Quantum.pauliString, hMat, smul_smul, dotProduct_bool_eq_even_odd]
  have hScalar :
      Complex.I ^ pauliYCount a b * Complex.I ^ pauliYCount a b * (-1 : ℂ) ^ pauliYCount a b =
        1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [hScalar, one_smul]

/-- Every Hermitian Pauli string is unitary. -/
theorem hermitianPauliString_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : hermitianPauliString a b ∈ Matrix.unitaryGroup (ι → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (hermitianPauliString_isHermitian a b).eq]
  exact hermitianPauliString_mul_self a b

/-- Entrywise tensor-product factorization of `hermitianPauliString a b` into single-qubit
Pauli matrices `singlePauli (a q) (b q)`. -/
theorem hermitianPauliString_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b y z : ι → Bool) :
    hermitianPauliString a b y z = ∏ q : ι, singlePauli (a q) (b q) (y q) (z q) := by
  rw [hermitianPauliString, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pauliString_apply]
  by_cases hz : z = y + a
  · subst hz
    simp only [↓reduceIte]
    have hFactor : ∀ q : ι,
        singlePauli (a q) (b q) (y q) ((y + a) q) =
          (if a q && b q then Complex.I else 1) *
            (Cslib.BitString.signVal (b q * (y + a) q) : ℂ) := by
      intro q
      change singlePauli (a q) (b q) (y q) (y q ^^ a q) =
        (if a q && b q then Complex.I else 1) *
          (Cslib.BitString.signVal (b q * (y q ^^ a q)) : ℂ)
      cases ha : a q <;> cases hb : b q <;> cases hy : y q <;>
        simp [singlePauli, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
          Cslib.Quantum.pauliY_apply, Matrix.one_apply, Bool.mul_eq_and]
    have hProdSign :
        ∀ s : Finset ι,
          ∏ q ∈ s, (Cslib.BitString.signVal (b q * (y + a) q) : ℂ) =
            (Cslib.BitString.signVal (∑ q ∈ s, b q * (y + a) q) : ℂ) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [signVal_bool_zero]
      | insert q s hqs ih =>
        rw [Finset.prod_insert hqs, Finset.sum_insert hqs, ih]
        change (Cslib.BitString.signVal (b q * (y + a) q) : ℂ) *
            (Cslib.BitString.signVal (∑ r ∈ s, b r * (y + a) r) : ℂ) =
          (Cslib.BitString.signVal ((b q * (y + a) q) ^^ ∑ r ∈ s, b r * (y + a) r) : ℂ)
        rw [Cslib.BitString.signVal_xor, Complex.ofReal_mul]
    rw [Finset.prod_congr rfl fun q _ ↦ hFactor q, Finset.prod_mul_distrib, hProdSign Finset.univ,
      ← dotProduct]
    congr 1
    rw [pauliYCount, ← Finset.prod_filter, Finset.prod_const]
  · simp only [hz, ↓reduceIte, mul_zero]
    have hExists : ∃ q : ι, z q ≠ (y q ^^ a q) := by
      by_contra hAll
      push Not at hAll
      exact hz (funext hAll)
    rcases hExists with ⟨q, hq⟩
    refine (Finset.prod_eq_zero (Finset.mem_univ q) ?_).symm
    cases ha : a q <;> cases hb : b q <;> cases hy : y q <;> cases hzq : z q <;>
      simp [ha, hy, hzq, singlePauli, Cslib.Quantum.pauliX_apply,
        Cslib.Quantum.pauliZ_apply, Cslib.Quantum.pauliY_apply] at hq ⊢

/-- Symplectic commutation relation between two Hermitian Pauli strings:
`P(a, b) P(a', b') = (-1)^{a·b' + b·a'} P(a', b') P(a, b)`. -/
theorem hermitianPauliString_mul_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b a' b' : ι → Bool) :
    hermitianPauliString a b * hermitianPauliString a' b' =
      (Cslib.BitString.signVal (a ⬝ᵥ b' + b ⬝ᵥ a') : ℂ) •
        (hermitianPauliString a' b' * hermitianPauliString a b) := by
  have hBase :
      Cslib.Quantum.pauliString a b * Cslib.Quantum.pauliString a' b' =
        (Cslib.BitString.signVal (a ⬝ᵥ b' + b ⬝ᵥ a') : ℂ) •
          (Cslib.Quantum.pauliString a' b' * Cslib.Quantum.pauliString a b) := by
    have hMul : ∀ u v u' v' : ι → Bool,
        Cslib.Quantum.pauliString u v * Cslib.Quantum.pauliString u' v' =
          (Cslib.BitString.signVal (u' ⬝ᵥ v) : ℂ) •
            Cslib.Quantum.pauliString (u + u') (v + v') := fun u v u' v' ↦ by
      calc
        Cslib.Quantum.pauliString u v * Cslib.Quantum.pauliString u' v'
            = Cslib.Quantum.pauliXPow u *
                (Cslib.Quantum.pauliZPow v * Cslib.Quantum.pauliXPow u') *
                Cslib.Quantum.pauliZPow v' := by
                  simp only [Cslib.Quantum.pauliString, mul_assoc]
        _ = Cslib.Quantum.pauliXPow u *
                ((Cslib.BitString.signVal (u' ⬝ᵥ v) : ℂ) •
                  (Cslib.Quantum.pauliXPow u' * Cslib.Quantum.pauliZPow v)) *
                Cslib.Quantum.pauliZPow v' := by rw [Cslib.Quantum.pauliZPow_mul_pauliXPow]
        _ = (Cslib.BitString.signVal (u' ⬝ᵥ v) : ℂ) •
                ((Cslib.Quantum.pauliXPow u * Cslib.Quantum.pauliXPow u') *
                  (Cslib.Quantum.pauliZPow v * Cslib.Quantum.pauliZPow v')) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
        _ = (Cslib.BitString.signVal (u' ⬝ᵥ v) : ℂ) •
                Cslib.Quantum.pauliString (u + u') (v + v') := by
              rw [Cslib.Quantum.pauliXPow_mul, Cslib.Quantum.pauliZPow_mul,
                Cslib.Quantum.pauliString]
    rw [hMul a b a' b', hMul a' b' a b, add_comm a' a, add_comm b' b, smul_smul]
    congr 1
    change (Cslib.BitString.signVal (a' ⬝ᵥ b) : ℂ) =
      (Cslib.BitString.signVal ((a ⬝ᵥ b') ^^ (b ⬝ᵥ a')) : ℂ) *
        (Cslib.BitString.signVal (a ⬝ᵥ b') : ℂ)
    rw [Cslib.BitString.signVal_xor, Complex.ofReal_mul, dotProduct_comm b a',
      mul_right_comm, ← Complex.ofReal_mul, Cslib.BitString.signVal_mul_self,
      Complex.ofReal_one, one_mul]
  rw [hermitianPauliString, hermitianPauliString, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, hBase, smul_smul]
  congr 1
  ring

/-- The `ℓ²` operator norm of any unitary matrix on a nonempty finite index type is `1`. -/
theorem l2_opNorm_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : ‖U‖ = 1 := by
  have hUnit : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hOne : ‖(1 : Matrix α α ℂ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    have hPi : ‖(1 : α → ℂ)‖ = 1 := by
      rw [Pi.norm_def]
      have hSup : Finset.univ.sup (fun _ : α ↦ (1 : NNReal)) = 1 :=
        Finset.sup_const Finset.univ_nonempty (1 : NNReal)
      simpa using congrArg (fun x : NNReal ↦ (x : ℝ)) hSup
    exact hPi
  have hSq : ‖U‖ * ‖U‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUnit, hOne]
  nlinarith [norm_nonneg U]

/-- Every Hermitian Pauli string has `ℓ²` operator norm `1`. -/
@[simp]
theorem l2_opNorm_hermitianPauliString {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : ‖hermitianPauliString a b‖ = 1 :=
  l2_opNorm_of_mem_unitaryGroup (hermitianPauliString_mem_unitaryGroup a b)

/-- A real-weighted multi-qubit Pauli string `c * P(xBits, zBits)` on qubit register `ι`. -/
@[ext]
structure WeightedPauliString (ι : Type*) where
  /-- Real scalar weight `c`. -/
  coeff : ℝ
  /-- `X`-component bitstring `a : ι → Bool`. -/
  xBits : ι → Bool
  /-- `Z`-component bitstring `b : ι → Bool`. -/
  zBits : ι → Bool

/-- Matrix realization `c • P(a, b)` of a weighted Pauli string on `ℂ^{ι → Bool}`. -/
noncomputable def WeightedPauliString.toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : WeightedPauliString ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (w.coeff : ℂ) • hermitianPauliString w.xBits w.zBits

/-- A weighted Pauli string with real weight is Hermitian. -/
theorem WeightedPauliString.isHermitian_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : WeightedPauliString ι) : w.toMatrix.IsHermitian := by
  rw [WeightedPauliString.toMatrix, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    (hermitianPauliString_isHermitian w.xBits w.zBits).eq]
  simp

/-- The `ℓ²` operator norm of a weighted Pauli string `c P` equals `|c|` (`main.tex:569`). -/
@[simp]
theorem WeightedPauliString.l2_opNorm_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : WeightedPauliString ι) : ‖w.toMatrix‖ = |w.coeff| := by
  rw [WeightedPauliString.toMatrix, norm_smul, l2_opNorm_hermitianPauliString, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Symplectic commutation law for two weighted Pauli strings. -/
theorem WeightedPauliString.mul_comm_symplectic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w₁ w₂ : WeightedPauliString ι) :
    w₁.toMatrix * w₂.toMatrix =
      (Cslib.BitString.signVal (w₁.xBits ⬝ᵥ w₂.zBits + w₁.zBits ⬝ᵥ w₂.xBits) : ℂ) •
        (w₂.toMatrix * w₁.toMatrix) := by
  rw [WeightedPauliString.toMatrix, WeightedPauliString.toMatrix, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul,
    hermitianPauliString_mul_comm, smul_smul]
  congr 1
  ring

/-- Any two weighted Pauli strings either commute or anti-commute (`main.tex:615`). -/
theorem WeightedPauliString.comm_or_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w₁ w₂ : WeightedPauliString ι) :
    w₁.toMatrix * w₂.toMatrix = w₂.toMatrix * w₁.toMatrix ∨
      w₁.toMatrix * w₂.toMatrix = -(w₂.toMatrix * w₁.toMatrix) := by
  have h := w₁.mul_comm_symplectic w₂
  cases hb : (w₁.xBits ⬝ᵥ w₂.zBits + w₁.zBits ⬝ᵥ w₂.xBits)
  · left
    simpa [hb] using h
  · right
    simpa [hb] using h

/-- Any finite tuple of weighted Pauli strings satisfies `PairwiseCommOrAntiComm`. -/
theorem WeightedPauliString.pairwiseCommOrAntiComm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (w : Fin (p + 1) → WeightedPauliString ι) :
    PairwiseCommOrAntiComm (fun k ↦ (w k).toMatrix) :=
  fun i j ↦ (w i).comm_or_anticomm (w j)

/-- Exact symplectic anti-commutation criterion for two weighted Pauli strings with nonzero
weights. -/
theorem WeightedPauliString.anticomm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w₁ w₂ : WeightedPauliString ι} (h₁ : w₁.coeff ≠ 0) (h₂ : w₂.coeff ≠ 0) :
    w₁.toMatrix * w₂.toMatrix = -(w₂.toMatrix * w₁.toMatrix) ↔
      w₁.xBits ⬝ᵥ w₂.zBits + w₁.zBits ⬝ᵥ w₂.xBits = true := by
  have hProdNorm : ‖w₂.toMatrix * w₁.toMatrix‖ = |w₂.coeff| * |w₁.coeff| := by
    rw [WeightedPauliString.toMatrix, WeightedPauliString.toMatrix, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, norm_smul,
      l2_opNorm_of_mem_unitaryGroup
        ((Matrix.unitaryGroup (ι → Bool) ℂ).mul_mem
          (hermitianPauliString_mem_unitaryGroup w₂.xBits w₂.zBits)
          (hermitianPauliString_mem_unitaryGroup w₁.xBits w₁.zBits)),
      mul_one, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have hProdNe : w₂.toMatrix * w₁.toMatrix ≠ 0 := by
    intro hZero
    have hNormZero : |w₂.coeff| * |w₁.coeff| = 0 := by
      rw [← hProdNorm, hZero, norm_zero]
    rcases mul_eq_zero.mp hNormZero with h | h
    · exact h₂ (abs_eq_zero.mp h)
    · exact h₁ (abs_eq_zero.mp h)
  constructor
  · intro hAnti
    cases hb : (w₁.xBits ⬝ᵥ w₂.zBits + w₁.zBits ⬝ᵥ w₂.xBits)
    · exfalso
      have hComm : w₁.toMatrix * w₂.toMatrix = w₂.toMatrix * w₁.toMatrix := by
        simpa [hb] using w₁.mul_comm_symplectic w₂
      have hTwo : (2 : ℂ) • (w₂.toMatrix * w₁.toMatrix) = 0 := by
        rw [two_smul]
        calc
          w₂.toMatrix * w₁.toMatrix + w₂.toMatrix * w₁.toMatrix
              = w₁.toMatrix * w₂.toMatrix + w₂.toMatrix * w₁.toMatrix := by rw [hComm]
          _ = -(w₂.toMatrix * w₁.toMatrix) + w₂.toMatrix * w₁.toMatrix := by rw [hAnti]
          _ = 0 := neg_add_cancel _
      have hTwoNe : (2 : ℂ) ≠ 0 := by norm_num
      exact hProdNe ((smul_eq_zero.mp hTwo).resolve_left hTwoNe)
    · rfl
  · intro hb
    simpa [hb] using w₁.mul_comm_symplectic w₂

private theorem orderedProd_hermitianPauliString_mem_unitaryGroup
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {p : ℕ} (a b : Fin (p + 1) → (ι → Bool)),
      orderedProd (fun k ↦ hermitianPauliString (a k) (b k)) ∈ Matrix.unitaryGroup (ι → Bool) ℂ
  | 0, a, b => hermitianPauliString_mem_unitaryGroup (a 0) (b 0)
  | p + 1, a, b =>
    (Matrix.unitaryGroup (ι → Bool) ℂ).mul_mem
      (hermitianPauliString_mem_unitaryGroup (a (Fin.last (p + 1))) (b (Fin.last (p + 1))))
      (orderedProd_hermitianPauliString_mem_unitaryGroup
        (fun k ↦ a k.castSucc) (fun k ↦ b k.castSucc))

private theorem orderedProd_weightedPauliString_eq_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {p : ℕ} (w : Fin (p + 1) → WeightedPauliString ι),
      orderedProd (fun k ↦ (w k).toMatrix) =
        ((∏ k : Fin (p + 1), (w k).coeff : ℝ) : ℂ) •
          orderedProd (fun k ↦ hermitianPauliString (w k).xBits (w k).zBits)
  | 0, w => by
    simp [WeightedPauliString.toMatrix]
  | p + 1, w => by
    rw [orderedProd_succ, orderedProd_succ,
      orderedProd_weightedPauliString_eq_smul (fun k : Fin (p + 1) ↦ w k.castSucc),
      WeightedPauliString.toMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Fin.prod_univ_castSucc (fun k : Fin (p + 2) ↦ (w k).coeff), Complex.ofReal_mul, mul_comm]

private lemma two_pow_mul_eq_smul {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℕ) (M : Matrix α α ℂ) :
    (2 : Matrix α α ℂ) ^ p * M = ((2 : ℂ) ^ p) • M := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, two_mul, ← two_smul ℂ,
      smul_smul, pow_succ', mul_comm]

/-- The `ℓ²` operator norm of a product of weighted Pauli strings equals the product of the
absolute values of their weights. -/
theorem l2_opNorm_orderedProd_weightedPauliString {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (w : Fin (p + 1) → WeightedPauliString ι) :
    ‖orderedProd (fun k ↦ (w k).toMatrix)‖ = ∏ k : Fin (p + 1), |(w k).coeff| := by
  rw [orderedProd_weightedPauliString_eq_smul, norm_smul,
    l2_opNorm_of_mem_unitaryGroup (orderedProd_hermitianPauliString_mem_unitaryGroup _ _),
    mul_one, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]

/-- A product of weighted Pauli strings with nonzero weights is nonzero. -/
theorem orderedProd_weightedPauliString_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (w : Fin (p + 1) → WeightedPauliString ι) (hw : ∀ k, (w k).coeff ≠ 0) :
    orderedProd (fun k ↦ (w k).toMatrix) ≠ 0 := by
  intro hZero
  have hProd : (∏ k : Fin (p + 1), |(w k).coeff|) = 0 := by
    rw [← l2_opNorm_orderedProd_weightedPauliString w, hZero, norm_zero]
  rw [Finset.prod_eq_zero_iff] at hProd
  rcases hProd with ⟨k, _, hk⟩
  exact hw k (abs_eq_zero.mp hk)

/-- **Proposition 2 (`\label{prop:zero_iff}`, `main.tex:706-714`)**:
for weighted Pauli strings with nonzero weights, the nested commutator `[P_p, ..., [P_1, P_0]]`
vanishes if and only if some `P_i` (`1 ≤ i ≤ p`) anti-commutes with an even number of earlier
operators `P_j` (`j < i`). -/
theorem nestedCommutator_weightedPauliString_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (w : Fin (p + 1) → WeightedPauliString ι) (hw : ∀ k, (w k).coeff ≠ 0) :
    nestedCommutator (fun k ↦ (w k).toMatrix) = 0 ↔
      ∃ i : Fin (p + 1), 0 < i.val ∧ antiCommCount (fun k ↦ (w k).toMatrix) i % 2 = 0 := by
  have hPair := WeightedPauliString.pairwiseCommOrAntiComm w
  constructor
  · intro hZero
    by_contra hNoEven
    push Not at hNoEven
    have hAll : AllOddAntiComm (fun k ↦ (w k).toMatrix) := by
      intro i hi
      have hne := hNoEven i hi
      omega
    have hEq := nestedCommutator_eq_pow_two_mul_orderedProd _ hPair hAll
    rw [hZero] at hEq
    have hNorm : ‖(2 : Matrix (ι → Bool) (ι → Bool) ℂ) ^ p *
        orderedProd (fun k ↦ (w k).toMatrix)‖ = 0 := by
      rw [← hEq, norm_zero]
    rw [two_pow_mul_eq_smul, norm_smul, l2_opNorm_orderedProd_weightedPauliString, norm_pow,
      Complex.norm_ofNat] at hNorm
    have hPowNe : (2 : ℝ) ^ p ≠ 0 := by positivity
    have hProdZero : ∏ k : Fin (p + 1), |(w k).coeff| = 0 :=
      (mul_eq_zero.mp hNorm).resolve_left hPowNe
    rw [Finset.prod_eq_zero_iff] at hProdZero
    rcases hProdZero with ⟨k, _, hk⟩
    exact hw k (abs_eq_zero.mp hk)
  · intro hEven
    exact nestedCommutator_eq_zero_of_not_allOddAntiComm _ hPair hEven

/-- **Symplectic characterization of Proposition 2**: for weighted Pauli strings with nonzero
weights, vanishing of the nested commutator is decidably characterized by the parity of the
symplectic inner products `x_j · z_i + z_j · x_i` over `j < i`. -/
theorem nestedCommutator_weightedPauliString_eq_zero_iff_symplectic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (w : Fin (p + 1) → WeightedPauliString ι) (hw : ∀ k, (w k).coeff ≠ 0) :
    nestedCommutator (fun k ↦ (w k).toMatrix) = 0 ↔
      ∃ i : Fin (p + 1), 0 < i.val ∧
        (Finset.univ.filter fun j : Fin (p + 1) ↦
          j < i ∧ (w j).xBits ⬝ᵥ (w i).zBits + (w j).zBits ⬝ᵥ (w i).xBits = true).card % 2 = 0 := by
  rw [nestedCommutator_weightedPauliString_eq_zero_iff w hw]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hEqCard :
      antiCommCount (fun k ↦ (w k).toMatrix) i =
        (Finset.univ.filter fun j : Fin (p + 1) ↦
          j < i ∧ (w j).xBits ⬝ᵥ (w i).zBits + (w j).zBits ⬝ᵥ (w i).xBits = true).card := by
    classical
    unfold antiCommCount
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext j
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ WeightedPauliString.anticomm_iff (hw j) (hw i)
  rw [hEqCard]

/-- **Norm dichotomy (`main.tex:727`, odd-parity branch)**: when `AllOddAntiComm` holds, the
nested commutator of weighted Pauli strings has `ℓ²` operator norm `2^p ∏ |c_k|`. -/
theorem l2_opNorm_nestedCommutator_weightedPauliString_of_allOdd
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (w : Fin (p + 1) → WeightedPauliString ι)
    (hAll : AllOddAntiComm (fun k ↦ (w k).toMatrix)) :
    ‖nestedCommutator (fun k ↦ (w k).toMatrix)‖ =
      (2 : ℝ) ^ p * ∏ k : Fin (p + 1), |(w k).coeff| := by
  have hPair := WeightedPauliString.pairwiseCommOrAntiComm w
  rw [nestedCommutator_eq_pow_two_mul_orderedProd _ hPair hAll, two_pow_mul_eq_smul,
    norm_smul, l2_opNorm_orderedProd_weightedPauliString, norm_pow, Complex.norm_ofNat]

/-- **Norm dichotomy (`main.tex:727`, even-parity branch)**: when `AllOddAntiComm` fails, the
nested commutator of weighted Pauli strings has norm `0`. -/
theorem l2_opNorm_nestedCommutator_weightedPauliString_of_not_allOdd
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (w : Fin (p + 1) → WeightedPauliString ι)
    (hEven : ∃ i : Fin (p + 1), 0 < i.val ∧ antiCommCount (fun k ↦ (w k).toMatrix) i % 2 = 0) :
    ‖nestedCommutator (fun k ↦ (w k).toMatrix)‖ = 0 := by
  have hPair := WeightedPauliString.pairwiseCommOrAntiComm w
  rw [nestedCommutator_eq_zero_of_not_allOddAntiComm _ hPair hEven, norm_zero]

/-- **Pair-check count (`main.tex:727`)**: checking pairwise (anti-)commutation for all pairs
`0 ≤ j < i ≤ p` requires exactly `p(p + 1) / 2` comparisons. -/
theorem card_strictLowerPairs (p : ℕ) :
    (Finset.univ.filter fun q : Fin (p + 1) × Fin (p + 1) ↦ q.1 < q.2).card =
      p * (p + 1) / 2 := by
  induction p with
  | zero =>
    decide
  | succ p ih =>
    let s := Finset.univ.filter fun q : Fin (p + 2) × Fin (p + 2) ↦ q.1 < q.2
    let sInit := Finset.univ.filter fun q : Fin (p + 1) × Fin (p + 1) ↦ q.1 < q.2
    let sLast : Finset (Fin (p + 2) × Fin (p + 2)) :=
      Finset.univ.image fun j : Fin (p + 1) ↦ (j.castSucc, Fin.last (p + 1))
    let f : Fin (p + 1) × Fin (p + 1) → Fin (p + 2) × Fin (p + 2) :=
      fun q ↦ (q.1.castSucc, q.2.castSucc)
    have hf : Function.Injective f := fun a b hab ↦ by
      rcases Prod.mk.inj hab with ⟨h1, h2⟩
      exact Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2)
    have hUnion : s = sInit.image f ∪ sLast := by
      ext ⟨j, i⟩
      simp only [s, sInit, sLast, f, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Prod.exists]
      refine Fin.lastCases ?_ ?_ i
      · constructor
        · intro hjlt
          right
          refine ⟨⟨j.val, hjlt⟩, Prod.ext (Fin.ext rfl) rfl⟩
        · rintro (⟨a, b, _, hEq⟩ | ⟨k, hEq⟩)
          · exact absurd (Prod.mk.inj hEq).2 (Fin.castSucc_ne_last b)
          · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
            exact Fin.castSucc_lt_last k
      · intro i'
        constructor
        · intro hji
          left
          have hjlt : j.val < p + 1 := lt_trans hji i'.isLt
          refine ⟨⟨j.val, hjlt⟩, i', hji, Prod.ext (Fin.ext rfl) rfl⟩
        · rintro (⟨a, b, hab, hEq⟩ | ⟨k, hEq⟩)
          · rcases Prod.mk.inj hEq with ⟨rfl, hb⟩
            have hbi : b = i' := Fin.castSucc_injective _ hb
            subst hbi
            exact Fin.castSucc_lt_castSucc_iff.mpr hab
          · exact absurd (Prod.mk.inj hEq).2.symm (Fin.castSucc_ne_last i')
    have hDisj : Disjoint (sInit.image f) sLast := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨⟨a, b⟩, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨k, _, hk⟩
      exact Fin.castSucc_ne_last b (Prod.mk.inj hk).2.symm
    have hLastCard : sLast.card = p + 1 := by
      have hinj : Function.Injective
          (fun j : Fin (p + 1) ↦ (j.castSucc, Fin.last (p + 1))) := fun a b hab ↦
        Fin.castSucc_injective _ (Prod.mk.inj hab).1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hStep : s.card = sInit.card + (p + 1) := by
      rw [hUnion, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective _ hf,
        hLastCard]
    change s.card = (p + 1) * (p + 2) / 2
    rw [hStep, ih]
    have hEven1 : 2 ∣ p * (p + 1) := (Nat.even_mul_succ_self p).two_dvd
    have hEven2 : 2 ∣ (p + 1) * (p + 2) := (Nat.even_mul_succ_self (p + 1)).two_dvd
    have hMul1 : 2 * (p * (p + 1) / 2) = p * (p + 1) := Nat.mul_div_cancel' hEven1
    have hMul2 : 2 * ((p + 1) * (p + 2) / 2) = (p + 1) * (p + 2) := Nat.mul_div_cancel' hEven2
    have hAlg : p * (p + 1) + 2 * (p + 1) = (p + 1) * (p + 2) := by ring
    omega

/-! ### Non-vacuity witnesses for Propositions 1 and 2 -/

/-- Non-degenerate 2-qubit Pauli witness for Propositions 1 and 2 (`p = 2`):
`P_0 = 2 (X ⊗ I)`, `P_1 = 3 (Y ⊗ I)`, `P_2 = 5 (X ⊗ I)` satisfy `AllOddAntiComm` and have
nonzero nested commutator of norm `2^2 * (2 * 3 * 5) = 120`. -/
theorem nestedCommutator_pauli_nonzero_witness :
    let w : Fin 3 → WeightedPauliString (Fin 2) :=
      ![⟨2, ![true, false], ![false, false]⟩,
        ⟨3, ![true, false], ![true, false]⟩,
        ⟨5, ![true, false], ![false, false]⟩]
    nestedCommutator (fun k ↦ (w k).toMatrix) ≠ 0 ∧
      ‖nestedCommutator (fun k ↦ (w k).toMatrix)‖ = 120 := by
  intro w
  have hw : ∀ k : Fin 3, (w k).coeff ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [w]
  have hNoEven : ¬ ∃ i : Fin 3, 0 < i.val ∧
      (Finset.univ.filter fun j : Fin 3 ↦
        j < i ∧ (w j).xBits ⬝ᵥ (w i).zBits + (w j).zBits ⬝ᵥ (w i).xBits = true).card % 2 = 0 := by
    decide
  have hNe : nestedCommutator (fun k ↦ (w k).toMatrix) ≠ 0 := by
    intro hZero
    exact hNoEven ((nestedCommutator_weightedPauliString_eq_zero_iff_symplectic w hw).mp hZero)
  have hAll : AllOddAntiComm (fun k ↦ (w k).toMatrix) := by
    intro i hi
    by_contra hNot1
    have hMod0 : antiCommCount (fun k ↦ (w k).toMatrix) i % 2 = 0 := by omega
    exact hNe ((nestedCommutator_weightedPauliString_eq_zero_iff w hw).mpr ⟨i, hi, hMod0⟩)
  refine ⟨hNe, ?_⟩
  rw [l2_opNorm_nestedCommutator_weightedPauliString_of_allOdd w hAll, Fin.prod_univ_three]
  norm_num [w]

/-- Non-degenerate 2-qubit Pauli witness for the vanishing branch of Propositions 1 and 2 (`p = 2`):
`P_0 = 2 (X ⊗ I)`, `P_1 = 3 (Y ⊗ I)`, `P_2 = 5 (Z ⊗ I)` have `P_2` anti-commuting with both
`P_0` and `P_1` (count `2`, even), so `[P_2, [P_1, P_0]] = 0`. -/
theorem nestedCommutator_pauli_zero_witness :
    let w : Fin 3 → WeightedPauliString (Fin 2) :=
      ![⟨2, ![true, false], ![false, false]⟩,
        ⟨3, ![true, false], ![true, false]⟩,
        ⟨5, ![false, false], ![true, false]⟩]
    nestedCommutator (fun k ↦ (w k).toMatrix) = 0 := by
  intro w
  have hw : ∀ k : Fin 3, (w k).coeff ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [w]
  rw [nestedCommutator_weightedPauliString_eq_zero_iff_symplectic w hw]
  decide

end Papers.arxiv_2311_03719
