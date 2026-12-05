module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v1), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedCompositionFormula
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2309_10196.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimension Formulas for Projective Reed-Muller Codes

This module formalizes Section 6 of Sudhir R. Ghorpade and Rati Ludhani, *"On the Minimum
Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller Codes"*
(`arXiv:2309.10196v1`), proved unconditionally under standard Lean axioms.

## Main declarations

- **Polynomial binomial identities**:
  `Papers.«arxiv-2309.10196».binom_eq_zero_iff`,
  `Papers.«arxiv-2309.10196».binom_symm_iff`,
  `Papers.«arxiv-2309.10196».binom_pascal`,
  `Papers.«arxiv-2309.10196».binom_pascal_int`.
- **Affine Reed-Muller dimension function $\rho_q(\nu, n)$**:
  `Papers.«arxiv-2309.10196».rmDimFormula`,
  `Papers.«arxiv-2309.10196».rmDimFormula_zero_zero`,
  `Papers.«arxiv-2309.10196».rmDimFormula_of_neg`,
  `Papers.«arxiv-2309.10196».rmDimFormula_eq_card_boundedWeakCompositionsLE`,
  `Papers.«arxiv-2309.10196».rmDimFormula_eq_finrank_reedMullerCode`,
  `Papers.«arxiv-2309.10196».rmDimFormula_natCast_eq_finrank_reedMullerCode`,
  `Papers.«arxiv-2309.10196».sum_double_eq_rmDimFormula`,
  `Papers.«arxiv-2309.10196».rmDimFormula_eq_truncated_sum`.
- **Four projective Reed-Muller dimension formulas**:
  `Papers.«arxiv-2309.10196».sorensenAlpha` ($\alpha_q(d, m)$),
  `Papers.«arxiv-2309.10196».mercierRollandBeta` ($\beta_q(d, m)$),
  `Papers.«arxiv-2309.10196».renteriaTapiaGamma` ($\gamma_q(d, m)$),
  `Papers.«arxiv-2309.10196».canJoshuaRavindraDelta` ($\delta_q(d, m)$),
  `Papers.«arxiv-2309.10196».sorensenAlpha_eq_canJoshuaRavindraDelta` ($\alpha_q = \delta_q$).
- **Bounded block counts and equivalence $\alpha_q = \beta_q$** (Lemma 6.1, Remark 6.2,
  Proposition 6.3):
  `Papers.«arxiv-2309.10196».boundedBlockCount`,
  `Papers.«arxiv-2309.10196».boundedBlockCount_eq_sum`,
  `Papers.«arxiv-2309.10196».boundedBlockCount_eq_rmDimFormula_sub`,
  `Papers.«arxiv-2309.10196».rmDimFormula_eq_min`,
  `Papers.«arxiv-2309.10196».sorensenAlpha_sub_mercierRollandBeta`,
  `Papers.«arxiv-2309.10196».sorensenAlpha_eq_mercierRollandBeta_iff_sum_eq_zero`,
  `Papers.«arxiv-2309.10196».sum_equivDimPRM_add_ite_dvd`,
  `Papers.«arxiv-2309.10196».sorensenAlpha_eq_mercierRollandBeta`.
- **Projectively reduced monomial basis, PRM dimension theorem, and $\alpha_q = \gamma_q$**
  (Theorem 6.4 and Proposition 6.5):
  `Papers.«arxiv-2309.10196».projReducedExponents`,
  `Papers.«arxiv-2309.10196».projReducedBasis`,
  `Papers.«arxiv-2309.10196».finrank_projectiveReedMullerCode_eq_sum_rmDimFormula`,
  `Papers.«arxiv-2309.10196».sum_rmDimFormula_eq_renteriaTapiaGamma`,
  `Papers.«arxiv-2309.10196».finrank_projectiveReedMullerCode_eq_renteriaTapiaGamma`,
  `Papers.«arxiv-2309.10196».sorensenAlpha_eq_renteriaTapiaGamma`,
  `Papers.«arxiv-2309.10196».finrank_projectiveReedMullerCode_eq_all_four_formulas`.
-/

public section

namespace Papers.arxiv_2309_10196

open Finset MvPolynomial
open scoped BigOperators

/-! ### 1. Polynomial binomial coefficient identities -/

/-- Exact vanishing criterion for the polynomial integer binomial coefficient:
$\binom{a}{b} = 0$ if and only if either $b < 0$ or $0 \le a < b$. -/
theorem binom_eq_zero_iff (a b : ℤ) :
    Combinatorics.intChoose a b = 0 ↔ b < 0 ∨ (0 ≤ a ∧ a < b) :=
  Combinatorics.intChoose_eq_zero_iff a b

/-- Exact reflection-symmetry criterion for the polynomial integer binomial coefficient:
$\binom{a}{b} = \binom{a}{a - b}$ if and only if either $a \ge 0$ or $a < b < 0$. -/
theorem binom_symm_iff (a b : ℤ) :
    Combinatorics.intChoose a b = Combinatorics.intChoose a (a - b) ↔
      0 ≤ a ∨ (a < b ∧ b < 0) :=
  Combinatorics.intChoose_eq_sub_iff a b

/-- Universal Pascal triangle identity $\binom{a}{b - 1} + \binom{a}{b} = \binom{a + 1}{b}$ for
all $b \in \mathbb{Z}$ and all $a$ in a commutative binomial ring. -/
theorem binom_pascal {R : Type*} [CommRing R] [BinomialRing R] (a : R) (b : ℤ) :
    Combinatorics.ringChoose a (b - 1) + Combinatorics.ringChoose a b =
      Combinatorics.ringChoose (a + 1) b :=
  Combinatorics.ringChoose_sub_one_add a b

/-- Universal Pascal triangle identity $\binom{a}{b - 1} + \binom{a}{b} = \binom{a + 1}{b}$ for
all $a, b \in \mathbb{Z}$. -/
theorem binom_pascal_int (a b : ℤ) :
    Combinatorics.intChoose a (b - 1) + Combinatorics.intChoose a b =
      Combinatorics.intChoose (a + 1) b :=
  Combinatorics.intChoose_sub_one_add a b

/-! ### 2. Affine Reed-Muller dimension function $\rho_q(\nu, n)$ -/

/-- The affine Reed-Muller dimension function
$\rho_q(\nu, n) = \sum_{j=0}^n (-1)^j \binom{n}{j} \binom{n + \nu - j q}{\nu - j q}$
with signed lower binomial index $\nu - j q$. -/
def rmDimFormula (q : ℕ) (ν : ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ j * (n.choose j : ℤ) *
      Combinatorics.intChoose ((n : ℤ) + ν - (j : ℤ) * (q : ℤ)) (ν - (j : ℤ) * (q : ℤ))

/-- Unfolding equation for `rmDimFormula`. -/
theorem rmDimFormula_def (q : ℕ) (ν : ℤ) (n : ℕ) :
    rmDimFormula q ν n =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) *
          Combinatorics.intChoose ((n : ℤ) + ν - (j : ℤ) * (q : ℤ))
            (ν - (j : ℤ) * (q : ℤ)) := by
  rfl

/-- At order $0$ in $0$ variables, $\rho_q(0, 0) = 1$. -/
@[simp]
theorem rmDimFormula_zero_zero (q : ℕ) : rmDimFormula q 0 0 = 1 := by
  simp [rmDimFormula]

/-- For every negative order $\nu < 0$, $\rho_q(\nu, n) = 0$. -/
theorem rmDimFormula_of_neg (q : ℕ) {ν : ℤ} (hν : ν < 0) (n : ℕ) :
    rmDimFormula q ν n = 0 := by
  rw [rmDimFormula]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hjq : (0 : ℤ) ≤ (j : ℤ) * (q : ℤ) :=
    mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg q)
  have hneg : ν - (j : ℤ) * (q : ℤ) < 0 := by linarith
  simp [Combinatorics.intChoose_of_neg _ hneg]

/-- For $q \ge 1$, `rmDimFormula q ν n` equals the cardinality of cumulative $q$-bounded weak
compositions of sum at most $\nu$ in $n$ variables. -/
theorem rmDimFormula_eq_card_boundedWeakCompositionsLE {q : ℕ} (hq : 1 ≤ q) (ν : ℤ) (n : ℕ) :
    rmDimFormula q ν n =
      (#(Combinatorics.boundedWeakCompositionsLE (ι := Fin n) q ν) : ℤ) := by
  simpa [rmDimFormula] using
    (Combinatorics.card_boundedWeakCompositionsLE_eq (ι := Fin n) hq ν).symm

/-- Over a finite field $F$ of cardinality $q$, `rmDimFormula q ν m` equals the dimension of the
affine Reed-Muller code $\mathrm{RM}_q(\nu, m)$ for every $\nu \in \mathbb{Z}$ and
$m \in \mathbb{N}$. -/
theorem rmDimFormula_eq_finrank_reedMullerCode (F : Type*) [Field F] [Fintype F]
    (ν : ℤ) (m : ℕ) :
    rmDimFormula (Fintype.card F) ν m =
      (Module.finrank F (TauCeti.reedMullerCode F ν m) : ℤ) := by
  rw [rmDimFormula_eq_card_boundedWeakCompositionsLE Fintype.card_pos,
    TauCeti.finrank_reedMullerCode]
  congr 2
  ext x
  simp [TauCeti.mem_reducedExponents_iff, Combinatorics.mem_boundedWeakCompositionsLE_iff]

/-- Over a finite field $F$ of cardinality $q$, `rmDimFormula q (ν : ℤ) m` equals the dimension of
$\mathrm{RM}_q(\nu, m)$ for all $\nu, m \in \mathbb{N}$. -/
theorem rmDimFormula_natCast_eq_finrank_reedMullerCode (F : Type*) [Field F] [Fintype F]
    (ν m : ℕ) :
    rmDimFormula (Fintype.card F) (ν : ℤ) m =
      (Module.finrank F (TauCeti.reedMullerCode F (ν : ℤ) m) : ℤ) :=
  rmDimFormula_eq_finrank_reedMullerCode F (ν : ℤ) m

/-- Double-sum inclusion-exclusion identity for $\rho_q(\nu, m)$: summing exact-degree slices from
$s = 0$ to $\nu$ telescopes to `rmDimFormula q (ν : ℤ) m`. -/
theorem sum_double_eq_rmDimFormula (q ν m : ℕ) :
    (∑ s ∈ Finset.range (ν + 1),
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * (m.choose i : ℤ) *
          Combinatorics.intChoose ((s : ℤ) - (i : ℤ) * (q : ℤ) + (m : ℤ) - 1)
            ((s : ℤ) - (i : ℤ) * (q : ℤ))) =
      rmDimFormula q (ν : ℤ) m := by
  rw [Finset.sum_comm, rmDimFormula]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrew :
      (∑ s ∈ Finset.range (ν + 1),
        (-1 : ℤ) ^ i * (m.choose i : ℤ) *
          Combinatorics.intChoose ((s : ℤ) - (i : ℤ) * (q : ℤ) + (m : ℤ) - 1)
            ((s : ℤ) - (i : ℤ) * (q : ℤ))) =
        ((-1 : ℤ) ^ i * (m.choose i : ℤ)) *
          ∑ s ∈ Finset.range (ν + 1),
            Combinatorics.intChoose ((s : ℤ) + (-(i : ℤ) * (q : ℤ)) + (m : ℤ) - 1)
              ((s : ℤ) + (-(i : ℤ) * (q : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    congr 1 <;> ring
  rw [hrew]
  have hc : -(i : ℤ) * (q : ℤ) ≤ 0 := by
    have hiq : (0 : ℤ) ≤ (i : ℤ) * (q : ℤ) :=
      mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg q)
    linarith
  rw [Combinatorics.sum_intChoose_add m hc ν]
  congr 1
  congr 1 <;> ring

/-- For $q \ge 1$ and $\nu, m \in \mathbb{N}$, `rmDimFormula q (ν : ℤ) m` coincides with the
truncated sum over $0 \le i \le \min(m, \lfloor \nu / q \rfloor)$ with lower binomial index $m$. -/
theorem rmDimFormula_eq_truncated_sum {q : ℕ} (hq : 1 ≤ q) (ν m : ℕ) :
    rmDimFormula q (ν : ℤ) m =
      ∑ i ∈ Finset.range (min m (ν / q) + 1),
        (-1 : ℤ) ^ i * (m.choose i : ℤ) *
          Combinatorics.intChoose ((m : ℤ) + (ν : ℤ) - (i : ℤ) * (q : ℤ)) (m : ℤ) := by
  rw [rmDimFormula]
  have hsub : Finset.range (min m (ν / q) + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hile : i ≤ ν / q := by have := Finset.mem_range.mp hi; omega
    have hle_int : ((i * q : ℕ) : ℤ) ≤ (ν : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le hq).mp hile)
    push_cast at hle_int
    have hA : 0 ≤ (m : ℤ) + (ν : ℤ) - (i : ℤ) * (q : ℤ) := by linarith
    rw [Combinatorics.intChoose_eq_sub_of_nonneg hA]
    congr 2; ring
  · intro i hi hnot
    have hgt : ν / q < i := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.not.mp hnot; omega
    have hlt_int : (ν : ℤ) < ((i * q : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul hq).mp hgt)
    push_cast at hlt_int
    have hneg : (ν : ℤ) - (i : ℤ) * (q : ℤ) < 0 := by linarith
    simp [Combinatorics.intChoose_of_neg _ hneg]

/-! ### 3. The four PRM dimension formulas and $\alpha_q = \delta_q$ -/

/-- Sørensen's explicit formula $\alpha_q(d, m)$ for the dimension of the projective Reed-Muller
code of order $d$. -/
def sorensenAlpha (q d m : ℕ) : ℤ :=
  ∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
    ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
        Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ))
          ((e : ℤ) - (j : ℤ) * (q : ℤ))

/-- Unfolding equation for `sorensenAlpha`. -/
theorem sorensenAlpha_def (q d m : ℕ) :
    sorensenAlpha q d m =
      ∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
        ∑ j ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
            Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ))
              ((e : ℤ) - (j : ℤ) * (q : ℤ)) := by
  rfl

/-- Mercier and Rolland's formula $\beta_q(d, m)$ for the dimension of the projective Reed-Muller
code of order $d$. -/
def mercierRollandBeta (q d m : ℕ) : ℤ :=
  ((m + d).choose d : ℤ) -
    ∑ j ∈ Finset.Icc 2 (m + 1),
      (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
        ∑ i ∈ Finset.range (j - 1),
          Combinatorics.intChoose
            ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1) - (j : ℤ) * (q : ℤ) + (m : ℤ))
            ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1) - (j : ℤ) * (q : ℤ))

/-- Unfolding equation for `mercierRollandBeta`. -/
theorem mercierRollandBeta_def (q d m : ℕ) :
    mercierRollandBeta q d m =
      ((m + d).choose d : ℤ) -
        ∑ j ∈ Finset.Icc 2 (m + 1),
          (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
            ∑ i ∈ Finset.range (j - 1),
              Combinatorics.intChoose
                ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1) - (j : ℤ) * (q : ℤ) + (m : ℤ))
                ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1) - (j : ℤ) * (q : ℤ)) := by
  rfl

/-- Rentería and Tapia-Recillas's formula $\gamma_q(d, m)$ for the dimension of the projective
Reed-Muller code of order $d$, written with signed lower binomial index $d - 1 - j q$. -/
def renteriaTapiaGamma (q d m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1),
    ∑ j ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ j * (i.choose j : ℤ) *
        Combinatorics.intChoose ((i : ℤ) + (d : ℤ) - 1 - (j : ℤ) * (q : ℤ))
          ((d : ℤ) - 1 - (j : ℤ) * (q : ℤ))

/-- Unfolding equation for `renteriaTapiaGamma`. -/
theorem renteriaTapiaGamma_def (q d m : ℕ) :
    renteriaTapiaGamma q d m =
      ∑ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ j * (i.choose j : ℤ) *
            Combinatorics.intChoose ((i : ℤ) + (d : ℤ) - 1 - (j : ℤ) * (q : ℤ))
              ((d : ℤ) - 1 - (j : ℤ) * (q : ℤ)) := by
  rfl

/-- For $q \ge 1$ and $d \ge 1$, `renteriaTapiaGamma q d m` equals the truncated double sum over
$0 \le j \le \min(i, \lfloor (d - 1) / q \rfloor)$ with lower binomial index $i$. -/
theorem renteriaTapiaGamma_eq_truncated {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    renteriaTapiaGamma q d m =
      ∑ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (min i ((d - 1) / q) + 1),
          (-1 : ℤ) ^ j * (i.choose j : ℤ) *
            Combinatorics.intChoose ((i : ℤ) + (d : ℤ) - 1 - (j : ℤ) * (q : ℤ)) (i : ℤ) := by
  rw [renteriaTapiaGamma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hrm := rmDimFormula_eq_truncated_sum hq (d - 1) i
  rw [rmDimFormula, hd1] at hrm
  have hrew₁ :
      (∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * (i.choose j : ℤ) *
          Combinatorics.intChoose ((i : ℤ) + (d : ℤ) - 1 - (j : ℤ) * (q : ℤ))
            ((d : ℤ) - 1 - (j : ℤ) * (q : ℤ))) =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * (i.choose j : ℤ) *
          Combinatorics.intChoose ((i : ℤ) + ((d : ℤ) - 1) - (j : ℤ) * (q : ℤ))
            (((d : ℤ) - 1) - (j : ℤ) * (q : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : (i : ℤ) + (d : ℤ) - 1 - (j : ℤ) * (q : ℤ) =
        (i : ℤ) + ((d : ℤ) - 1) - (j : ℤ) * (q : ℤ) := by ring
    rw [ha]
  rw [hrew₁, hrm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : (i : ℤ) + ((d : ℤ) - 1) - (j : ℤ) * (q : ℤ) =
      (i : ℤ) + (d : ℤ) - 1 - (j : ℤ) * (q : ℤ) := by ring
  rw [ha]

/-- Can, Joshua, and Ravindra's formula $\delta_q(d, m)$ for the dimension of the projective
Reed-Muller code of order $d$. -/
def canJoshuaRavindraDelta (q d m : ℕ) : ℤ :=
  ∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
    ∑ j ∈ Finset.range (e / q + 1),
      (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
        Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ)) (m : ℤ)

/-- Unfolding equation for `canJoshuaRavindraDelta`. -/
theorem canJoshuaRavindraDelta_def (q d m : ℕ) :
    canJoshuaRavindraDelta q d m =
      ∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
        ∑ j ∈ Finset.range (e / q + 1),
          (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
            Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ)) (m : ℤ) := by
  rfl

/-- For $q \ge 1$ and $e \le d \le m(q - 1) + 1$, $\min(m + 1, \lfloor e / q \rfloor)$ reduces to
$\lfloor e / q \rfloor$. -/
theorem min_add_one_div_eq_div {q d m e : ℕ} (hq : 1 ≤ q) (hd : d ≤ m * (q - 1) + 1)
    (he : e ≤ d) : min (m + 1) (e / q) = e / q := by
  apply min_eq_right
  have hle : e ≤ q * (m + 1) := by
    have hm : m * (q - 1) ≤ m * q := Nat.mul_le_mul_left m (Nat.sub_le q 1)
    have hcomm : m * q + q = q * (m + 1) := by ring
    omega
  exact (Nat.div_le_iff_le_mul_add_pred hq).mpr (by omega)

/-- Equivalence of Sørensen's formula and Can, Joshua, and Ravindra's formula:
$\alpha_q(d, m) = \delta_q(d, m)$ for every $q \ge 1$ and all $d, m \in \mathbb{N}$. -/
theorem sorensenAlpha_eq_canJoshuaRavindraDelta {q : ℕ} (hq : 1 ≤ q) (d m : ℕ) :
    sorensenAlpha q d m = canJoshuaRavindraDelta q d m := by
  rw [sorensenAlpha, canJoshuaRavindraDelta]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let M := min (m + 1) (e / q)
  have hsub₁ : Finset.range (M + 1) ⊆ Finset.range (m + 2) := Finset.range_mono (by omega)
  have hsub₂ : Finset.range (M + 1) ⊆ Finset.range (e / q + 1) := Finset.range_mono (by omega)
  have h₁ :
      (∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ))
            ((e : ℤ) - (j : ℤ) * (q : ℤ))) =
      ∑ j ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ)) (m : ℤ) := by
    rw [← Finset.sum_subset hsub₁]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ e / q := by have := Finset.mem_range.mp hj; omega
      have hle_int : ((j * q : ℕ) : ℤ) ≤ (e : ℤ) :=
        Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le hq).mp hjle)
      push_cast at hle_int
      have hA : 0 ≤ (e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ) := by linarith
      rw [(binom_symm_iff _ _).mpr (Or.inl hA)]
      congr 2; ring
    · intro j hj hnot
      have hgt : e / q < j := by
        have := Finset.mem_range.mp hj; have := Finset.mem_range.not.mp hnot; omega
      have hlt_int : (e : ℤ) < ((j * q : ℕ) : ℤ) :=
        Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul hq).mp hgt)
      push_cast at hlt_int
      have hneg : (e : ℤ) - (j : ℤ) * (q : ℤ) < 0 := by linarith
      simp [(binom_eq_zero_iff _ _).mpr (Or.inl hneg)]
  have h₂ :
      (∑ j ∈ Finset.range (e / q + 1),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ)) (m : ℤ)) =
      ∑ j ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          Combinatorics.intChoose ((e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ)) (m : ℤ) := by
    rw [← Finset.sum_subset hsub₂]
    intro j hj hnot
    have hgt : m + 1 < j := by
      have := Finset.mem_range.mp hj; have := Finset.mem_range.not.mp hnot; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  exact h₁.trans h₂.symm

/-! ### 4. Bounded block counts and equivalence $\alpha_q = \beta_q$ -/

/-- The number $N(a, n, b)$ of distributions of $a$ indistinguishable objects into $n$ blocks
such that each block receives at most $b$ objects. -/
noncomputable def boundedBlockCount (a n b : ℕ) : ℕ :=
  #(Combinatorics.boundedWeakCompositions (fun _ : Fin n ↦ b) a)

/-- Unfolding equation for `boundedBlockCount`. -/
theorem boundedBlockCount_def (a n b : ℕ) :
    boundedBlockCount a n b =
      #(Combinatorics.boundedWeakCompositions (fun _ : Fin n ↦ b) a) := by
  rfl

/-- Inclusion-exclusion formula for $N(a, n, b)$:
$N(a, n, b) = \sum_{j=0}^n (-1)^j \binom{n}{j} \binom{a - j(b + 1) + n - 1}{a - j(b + 1)}$. -/
theorem boundedBlockCount_eq_sum (a n b : ℕ) :
    (boundedBlockCount a n b : ℤ) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) *
          Combinatorics.intChoose ((a : ℤ) - (j : ℤ) * ((b : ℤ) + 1) + (n : ℤ) - 1)
            ((a : ℤ) - (j : ℤ) * ((b : ℤ) + 1)) := by
  simpa [boundedBlockCount] using
    Combinatorics.card_boundedWeakCompositions_const_eq (ι := Fin n) b a

/-- With block capacity $0$, $N(a, n, 0)$ equals $1$ if $a = 0$ and $0$ if $a \ne 0$. -/
theorem boundedBlockCount_zero_right (a n : ℕ) :
    boundedBlockCount a n 0 = if a = 0 then 1 else 0 := by
  rw [boundedBlockCount]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt ha))]
    exact Combinatorics.card_boundedWeakCompositions_eq_zero_of_sum_lt (by simpa using ha)

/-- For $q \ge 1$, the exact-degree count $N(\nu, n, q - 1)$ equals the first difference
$\rho_q(\nu, n) - \rho_q(\nu - 1, n)$. -/
theorem boundedBlockCount_eq_rmDimFormula_sub {q : ℕ} (hq : 1 ≤ q) (ν n : ℕ) :
    (boundedBlockCount ν n (q - 1) : ℤ) =
      rmDimFormula q (ν : ℤ) n - rmDimFormula q ((ν : ℤ) - 1) n := by
  rw [boundedBlockCount_eq_sum, rmDimFormula, rmDimFormula, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub]
  congr 1
  have hq1 : ((q - 1 : ℕ) : ℤ) + 1 = (q : ℤ) := by omega
  rw [hq1]
  have hpas := binom_pascal_int ((n : ℤ) + ((ν : ℤ) - 1) - (j : ℤ) * (q : ℤ))
    ((ν : ℤ) - (j : ℤ) * (q : ℤ))
  have h1 : (ν : ℤ) - (j : ℤ) * (q : ℤ) + (n : ℤ) - 1 =
      (n : ℤ) + ((ν : ℤ) - 1) - (j : ℤ) * (q : ℤ) := by ring
  have h2 : (n : ℤ) + ((ν : ℤ) - 1) - (j : ℤ) * (q : ℤ) + 1 =
      (n : ℤ) + (ν : ℤ) - (j : ℤ) * (q : ℤ) := by ring
  have h3 : (ν : ℤ) - (j : ℤ) * (q : ℤ) - 1 = ((ν : ℤ) - 1) - (j : ℤ) * (q : ℤ) := by ring
  rw [h1]
  rw [h2, h3] at hpas
  linarith

/-- Capacity stabilization of $\rho_q(\nu, n)$: for $q \ge 1$ and $\nu, n \in \mathbb{N}$,
$\rho_q(\nu, n) = \rho_q(\min(\nu, n(q - 1)), n)$. -/
theorem rmDimFormula_eq_min {q : ℕ} (hq : 1 ≤ q) (ν n : ℕ) :
    rmDimFormula q (ν : ℤ) n = rmDimFormula q ((min ν (n * (q - 1)) : ℕ) : ℤ) n := by
  by_cases hle : ν ≤ n * (q - 1)
  · rw [Nat.min_eq_left hle]
  · have hge : n * (q - 1) ≤ ν := Nat.le_of_not_ge hle
    rw [Nat.min_eq_right hge, rmDimFormula_eq_card_boundedWeakCompositionsLE hq,
      rmDimFormula_eq_card_boundedWeakCompositionsLE hq]
    have hc₁ := Combinatorics.card_boundedWeakCompositionsLE_of_le (ι := Fin n) hq
      (r := (ν : ℤ)) (by simpa [Fintype.card_fin] using Int.ofNat_le.mpr hge)
    have hc₂ := Combinatorics.card_boundedWeakCompositionsLE_of_le (ι := Fin n) hq
      (r := ((n * (q - 1) : ℕ) : ℤ)) (by simp [Fintype.card_fin])
    rw [hc₁, hc₂]

private lemma natModEq_iff_int_dvd_sub {n e d : ℕ} :
    e ≡ d [MOD n] ↔ (n : ℤ) ∣ ((e : ℤ) - (d : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.ModEq, sub_eq_zero]
  · have hez : (n : ℤ) * ((e / n : ℕ) : ℤ) + ((e % n : ℕ) : ℤ) = (e : ℤ) := by
      exact_mod_cast Nat.div_add_mod e n
    have hdz : (n : ℤ) * ((d / n : ℕ) : ℤ) + ((d % n : ℕ) : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.div_add_mod d n
    constructor
    · intro h
      have hmod : e % n = d % n := h
      rw [hmod] at hez
      exact ⟨((e / n : ℕ) : ℤ) - ((d / n : ℕ) : ℤ), by linarith⟩
    · rintro ⟨k, hk⟩
      change e % n = d % n
      have hel : ((e % n : ℕ) : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt e hn)
      have hdl : ((d % n : ℕ) : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt d hn)
      let q' : ℤ := k - ((e / n : ℕ) : ℤ) + ((d / n : ℕ) : ℤ)
      have hrem : ((e % n : ℕ) : ℤ) - ((d % n : ℕ) : ℤ) = (n : ℤ) * q' := by
        dsimp only [q']; linarith
      rcases lt_trichotomy q' 0 with hneg | hz | hpos
      · have hle : (n : ℤ) * q' ≤ -(n : ℤ) := by nlinarith
        omega
      · rw [hz, mul_zero] at hrem
        omega
      · have hge : (n : ℤ) ≤ (n : ℤ) * q' := by nlinarith
        omega

/-- Exact difference identity between Sørensen's formula $\alpha_q(d, m)$ and Mercier-Rolland's
formula $\beta_q(d, m)$ for $q \ge 2$ and $d \ge 1$. -/
theorem sorensenAlpha_sub_mercierRollandBeta {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    sorensenAlpha q d m - mercierRollandBeta q d m =
      ∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          ∑ e ∈ (Finset.Icc (1 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
              (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ))),
            Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
              (e - (j : ℤ) * (q : ℤ)) := by
  let f : ℕ → ℤ → ℤ := fun j e ↦
    Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ)) (e - (j : ℤ) * (q : ℤ))
  let w : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)
  let C : ℕ → Finset ℤ := fun j ↦
    (Finset.Icc (1 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
      (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ)))
  let A : Finset ℤ := C 1
  have hq1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have halpha_e :
      sorensenAlpha q d m = ∑ j ∈ Finset.range (m + 2), w j * ∑ e ∈ A, f j e := by
    rw [sorensenAlpha]
    have hbij :
        (∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
          ∑ j ∈ Finset.range (m + 2), w j * f j (e : ℤ)) =
        ∑ e ∈ A, ∑ j ∈ Finset.range (m + 2), w j * f j e := by
      refine Finset.sum_bij (fun (e : ℕ) _ ↦ (e : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heIcc, heMod⟩
        rcases Finset.mem_Icc.mp heIcc with ⟨he1, hed⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
        · simp; omega
        · rw [← hq1_cast]; exact natModEq_iff_int_dvd_sub.mp heMod
      · intro e₁ _ e₂ _ h; exact Int.ofNat.inj h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heIcc, heDvd⟩
        rcases Finset.mem_Icc.mp heIcc with ⟨he1, hed⟩
        refine ⟨e.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
          Int.toNat_of_nonneg (by omega)⟩
        apply natModEq_iff_int_dvd_sub.mpr
        rw [hq1_cast, Int.toNat_of_nonneg (by omega)]; exact heDvd
    change (∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
        ∑ j ∈ Finset.range (m + 2), w j * f j (e : ℤ)) = _
    rw [hbij, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum A (f j) (w j)).symm
  have hC0_union : A = insert (d : ℤ) (C 0) := by
    ext e
    simp only [A, C, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨he1, hed⟩, k, hk⟩
      have hed' : e ≤ (d : ℤ) := by simpa using hed
      by_cases heq : e = (d : ℤ)
      · exact Or.inl heq
      · right
        refine ⟨⟨he1, ?_⟩, ⟨k, hk⟩⟩
        have hlt : e - (d : ℤ) < 0 := by omega
        have hkneg : k ≤ -1 := by nlinarith
        nlinarith
    · rintro (rfl | ⟨⟨he1, hed0⟩, hdvd⟩)
      · exact ⟨⟨by omega, by simp⟩, 0, by ring⟩
      · refine ⟨⟨he1, ?_⟩, hdvd⟩
        simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
        simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul] at hed0
        omega
  have hd_notMem_C0 : (d : ℤ) ∉ C 0 := fun h ↦ by
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul] at hle; omega
  have hj0 : w 0 * (∑ e ∈ A, f 0 e) = ((m + d).choose d : ℤ) + w 0 * ∑ e ∈ C 0, f 0 e := by
    have hw0 : w 0 = 1 := by simp [w]
    have hf0d : f 0 (d : ℤ) = ((m + d).choose d : ℤ) := by
      dsimp only [f]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      rw [show (d : ℤ) + (m : ℤ) = ((m + d : ℕ) : ℤ) by push_cast; ring,
        Combinatorics.intChoose_natCast]
    rw [hw0, one_mul, one_mul, hC0_union, Finset.sum_insert hd_notMem_C0, hf0d]
  have hrange_split : ∀ g : ℕ → ℤ,
      ∑ j ∈ Finset.range (m + 2), g j = g 0 + g 1 + ∑ j ∈ Finset.Icc 2 (m + 1), g j := by
    intro g
    have hpart : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hpart, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  have hB_eq : ∀ j ∈ Finset.Icc 2 (m + 1),
      (∑ e ∈ A, f j e) +
        (∑ i ∈ Finset.range (j - 1), f j ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1))) =
        ∑ e ∈ C j, f j e := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    let B : Finset ℤ :=
      (Finset.Icc ((d : ℤ) + ((q : ℤ) - 1))
        ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
        (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ)))
    have hbijB :
        (∑ i ∈ Finset.range (j - 1), f j ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1))) =
          ∑ e ∈ B, f j e := by
      refine Finset.sum_bij (fun (i : ℕ) _ ↦ (d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1))
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi
        have hile : i + 1 ≤ j - 1 := Finset.mem_range.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩,
          ⟨(i : ℤ) + 1, by ring⟩⟩
        have hij : (i : ℤ) + 1 ≤ (j : ℤ) - 1 := by omega
        nlinarith
      · intro i₁ _ i₂ _ h
        have hmul : ((i₁ : ℤ) - (i₂ : ℤ)) * ((q : ℤ) - 1) = 0 := by linarith
        have hq0 : ((q : ℤ) - 1) ≠ 0 := by omega
        exact Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hq0))
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heIcc, k, hk⟩
        rcases Finset.mem_Icc.mp heIcc with ⟨he_lo, he_hi⟩
        have he_eq : e = (d : ℤ) + k * ((q : ℤ) - 1) := by linarith
        have hk1 : 1 ≤ k := by nlinarith
        have hkj : k ≤ (j : ℤ) - 1 := by nlinarith
        refine ⟨(k - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have hk_cast : (((k - 1).toNat : ℤ) + 1) = k := by omega
        rw [hk_cast, he_eq]
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun e heA heB ↦ by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp heA).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp heB).1).1
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at h1; omega
    have hunion : A ∪ B = C j := by
      ext e
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Nat.cast_one, sub_self, zero_mul, add_zero]
      constructor
      · rintro (⟨⟨he1, hed⟩, hdvd⟩ | ⟨⟨he_lo, he_hi⟩, hdvd⟩)
        · refine ⟨⟨he1, ?_⟩, hdvd⟩
          have hj1 : (1 : ℤ) ≤ (j : ℤ) - 1 := by omega
          nlinarith
        · exact ⟨⟨by omega, he_hi⟩, hdvd⟩
      · rintro ⟨⟨he1, he_hi⟩, k, hk⟩
        by_cases hed : e ≤ (d : ℤ)
        · exact Or.inl ⟨⟨he1, hed⟩, k, hk⟩
        · right; refine ⟨⟨?_, he_hi⟩, k, hk⟩
          have hpos : 0 < e - (d : ℤ) := by omega
          have hk1 : 1 ≤ k := by nlinarith
          nlinarith
    rw [hbijB, ← Finset.sum_union hdisj, hunion]
  rw [halpha_e, mercierRollandBeta_def]
  change (∑ j ∈ Finset.range (m + 2), w j * ∑ e ∈ A, f j e) -
      (((m + d).choose d : ℤ) -
        ∑ j ∈ Finset.Icc 2 (m + 1),
          w j * ∑ i ∈ Finset.range (j - 1),
            f j ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1))) =
      ∑ j ∈ Finset.range (m + 2), w j * ∑ e ∈ C j, f j e
  rw [hrange_split (fun j ↦ w j * ∑ e ∈ A, f j e),
    hrange_split (fun j ↦ w j * ∑ e ∈ C j, f j e), hj0]
  have hcomb :
      (∑ j ∈ Finset.Icc 2 (m + 1), w j * ∑ e ∈ A, f j e) +
        (∑ j ∈ Finset.Icc 2 (m + 1),
          w j * ∑ i ∈ Finset.range (j - 1),
            f j ((d : ℤ) + ((i : ℤ) + 1) * ((q : ℤ) - 1))) =
        ∑ j ∈ Finset.Icc 2 (m + 1), w j * ∑ e ∈ C j, f j e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [← mul_add, hB_eq j hj]
  linarith

/-- Necessary and sufficient vanishing criterion for $\alpha_q(d, m) = \beta_q(d, m)$ when
$q \ge 2$ and $d \ge 1$. -/
theorem sorensenAlpha_eq_mercierRollandBeta_iff_sum_eq_zero {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (m : ℕ) :
    sorensenAlpha q d m = mercierRollandBeta q d m ↔
      (∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          ∑ e ∈ (Finset.Icc (1 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
              (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ))),
            Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
              (e - (j : ℤ) * (q : ℤ))) = 0 := by
  rw [← sub_eq_zero, sorensenAlpha_sub_mercierRollandBeta hq hd m]

/-- Extending the inner congruence range from $e \ge 1$ down to $e \ge 0$ adds $1$ if
$(q - 1) \mid d$ and $0$ otherwise. -/
theorem sum_equivDimPRM_add_ite_dvd {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
        ∑ e ∈ (Finset.Icc (1 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
            (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ))),
          Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
            (e - (j : ℤ) * (q : ℤ))) +
      (if (q - 1) ∣ d then (1 : ℤ) else 0) =
    ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
        ∑ e ∈ (Finset.Icc (0 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
            (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ))),
          Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
            (e - (j : ℤ) * (q : ℤ)) := by
  let f : ℕ → ℤ → ℤ := fun j e ↦
    Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ)) (e - (j : ℤ) * (q : ℤ))
  let w : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)
  let C₁ : ℕ → Finset ℤ := fun j ↦
    (Finset.Icc (1 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
      (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ)))
  let C₀ : ℕ → Finset ℤ := fun j ↦
    (Finset.Icc (0 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
      (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ)))
  have hsub : ∀ j, C₁ j ⊆ C₀ j := fun j e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨heIcc, hdvd⟩
    rcases Finset.mem_Icc.mp heIcc with ⟨he1, he_hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, he_hi⟩, hdvd⟩
  have hj_pos : ∀ j ∈ Finset.range (m + 2), j ≠ 0 →
      w j * (∑ e ∈ C₁ j, f j e) = w j * (∑ e ∈ C₀ j, f j e) := by
    intro j _ hj0
    congr 1
    refine Finset.sum_subset (hsub j) fun e he₀ he₁ ↦ ?_
    rcases Finset.mem_filter.mp he₀ with ⟨heIcc, hdvd⟩
    have he0 : e = 0 := by
      by_contra hne0
      have he1 : 1 ≤ e := by have := (Finset.mem_Icc.mp heIcc).1; omega
      exact he₁ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨he1, (Finset.mem_Icc.mp heIcc).2⟩, hdvd⟩)
    subst he0
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hneg : (0 : ℤ) - (j : ℤ) * (q : ℤ) < 0 := by nlinarith
    exact Combinatorics.intChoose_of_neg _ hneg
  have hj_zero :
      w 0 * (∑ e ∈ C₁ 0, f 0 e) + (if (q - 1) ∣ d then (1 : ℤ) else 0) =
        w 0 * (∑ e ∈ C₀ 0, f 0 e) := by
    have hw0 : w 0 = 1 := by simp [w]
    rw [hw0, one_mul, one_mul]
    have hdvd_iff : (q - 1) ∣ d ↔ ((q : ℤ) - 1) ∣ ((0 : ℤ) - (d : ℤ)) := by
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      rw [← hq1, zero_sub, dvd_neg, Int.ofNat_dvd]
    by_cases hdvd : (q - 1) ∣ d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
      have ⟨k, hk⟩ := hdvd
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp at hk; omega
        · exact hkpos
      have hqd : q - 1 ≤ d := by rw [hk]; exact Nat.le_mul_of_pos_right (q - 1) hk1
      have h0_mem : (0 : ℤ) ∈ C₀ 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, hdvd_iff.mp hdvd⟩
        simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul]; omega
      have h0_notMem : (0 : ℤ) ∉ C₁ 0 := fun h ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
      have hC₀_eq : C₀ 0 = insert 0 (C₁ 0) := by
        ext e; simp only [Finset.mem_insert]
        constructor
        · intro he
          by_cases he0 : e = 0
          · exact Or.inl he0
          · right
            rcases Finset.mem_filter.mp he with ⟨heIcc, hed⟩
            rcases Finset.mem_Icc.mp heIcc with ⟨he_lo, he_hi⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, he_hi⟩, hed⟩
        · rintro (rfl | he)
          · exact h0_mem
          · exact hsub 0 he
      have hf00 : f 0 0 = 1 := by simp [f]
      rw [hC₀_eq, Finset.sum_insert h0_notMem, hf00, add_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, add_zero]
      refine Finset.sum_subset (hsub 0) fun e he₀ he₁ ↦ ?_
      rcases Finset.mem_filter.mp he₀ with ⟨heIcc, hed⟩
      have he0 : e = 0 := by
        by_contra hne0
        have he1 : 1 ≤ e := by have := (Finset.mem_Icc.mp heIcc).1; omega
        exact he₁ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨he1, (Finset.mem_Icc.mp heIcc).2⟩, hed⟩)
      subst he0
      exact absurd (hdvd_iff.mpr hed) hdvd
  change (∑ j ∈ Finset.range (m + 2), w j * ∑ e ∈ C₁ j, f j e) + _ =
    ∑ j ∈ Finset.range (m + 2), w j * ∑ e ∈ C₀ j, f j e
  rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
  have htail :
      (∑ k ∈ Finset.range (m + 1), w (k + 1) * ∑ e ∈ C₁ (k + 1), f (k + 1) e) =
        ∑ k ∈ Finset.range (m + 1), w (k + 1) * ∑ e ∈ C₀ (k + 1), f (k + 1) e := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact hj_pos (k + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk)))
      (Nat.succ_ne_zero k)
  linarith

/-- Equivalence of Sørensen's formula and Mercier-Rolland's formula:
$\alpha_q(d, m) = \beta_q(d, m)$ for all $q \ge 2$, $d \ge 1$, and $m \in \mathbb{N}$. -/
theorem sorensenAlpha_eq_mercierRollandBeta {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    sorensenAlpha q d m = mercierRollandBeta q d m := by
  rw [sorensenAlpha_eq_mercierRollandBeta_iff_sum_eq_zero hq hd m]
  let N := d + m + 2
  let f : ℕ → ℤ → ℤ := fun j e ↦
    Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ)) (e - (j : ℤ) * (q : ℤ))
  let w : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)
  let C₀ : ℕ → Finset ℤ := fun j ↦
    (Finset.Icc (0 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
      (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ)))
  have hC₀_eq_range : ∀ j ∈ Finset.range (m + 2),
      (∑ e ∈ C₀ j, f j e) =
        ∑ k ∈ Finset.range N,
          f j ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1)) := by
    intro j hj
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let K : Finset ℕ := (Finset.range N).filter fun k ↦
      0 ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1)
    have hbij :
        (∑ k ∈ K, f j ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1))) =
          ∑ e ∈ C₀ j, f j e := by
      refine Finset.sum_bij
        (fun (k : ℕ) _ ↦ (d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1))
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hk).2, by nlinarith⟩,
            ⟨((j : ℤ) - 1) - (k : ℤ), by ring⟩⟩
      · intro k₁ _ k₂ _ h
        have hmul : ((k₂ : ℤ) - (k₁ : ℤ)) * ((q : ℤ) - 1) = 0 := by linarith
        have hq0 : ((q : ℤ) - 1) ≠ 0 := by omega
        exact Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hq0)).symm
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heIcc, r, hr⟩
        rcases Finset.mem_Icc.mp heIcc with ⟨he_lo, he_hi⟩
        have he_eq : e = (d : ℤ) + r * ((q : ℤ) - 1) := by linarith
        have hr_le : r ≤ (j : ℤ) - 1 := by nlinarith
        let k : ℕ := ((j : ℤ) - 1 - r).toNat
        have hk_cast : (k : ℤ) = (j : ℤ) - 1 - r := Int.toNat_of_nonneg (by omega)
        have he_k : (d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1) = e := by
          rw [hk_cast, he_eq]; ring
        have hk_lt : k < N := by
          have hk_bound : (k : ℤ) * ((q : ℤ) - 1) ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) := by
            linarith
          have h1 : (k : ℤ) ≤ (d : ℤ) + (j : ℤ) - 1 := by
            by_contra hgt; push Not at hgt
            have : (d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) < (k : ℤ) * ((q : ℤ) - 1) := by
              have hkj : (k : ℤ) - ((j : ℤ) - 1) ≥ (d : ℤ) + 1 := by omega
              have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
              nlinarith
            linarith
          dsimp only [N]; omega
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, by linarith⟩, he_k⟩
    rw [← hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hkRange hkNot ↦ ?_
    have hlt : (d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1) < 0 := by
      have := Finset.mem_filter.not.mp hkNot; push Not at this; exact this hkRange
    have hjq : (0 : ℤ) ≤ (j : ℤ) * (q : ℤ) :=
      mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg q)
    have hneg : ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1)) -
        (j : ℤ) * (q : ℤ) < 0 := by linarith
    exact Combinatorics.intChoose_of_neg _ hneg
  have hc_eval :
      (∑ j ∈ Finset.range (m + 2), w j * ∑ e ∈ C₀ j, f j e) =
        if (q - 1) ∣ d then (1 : ℤ) else 0 := by
    have hrew :
        (∑ j ∈ Finset.range (m + 2), w j * ∑ e ∈ C₀ j, f j e) =
          ∑ k ∈ Finset.range N,
            ∑ j ∈ Finset.range (m + 2),
              w j * f j ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1)) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hC₀_eq_range j hj, Finset.mul_sum],
        Finset.sum_comm]
    rw [hrew]
    have hinner : ∀ k ∈ Finset.range N,
        (∑ j ∈ Finset.range (m + 2),
          w j * f j ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1))) =
          if d = (k + 1) * (q - 1) then (1 : ℤ) else 0 := by
      intro k _
      by_cases hle : (k + 1) * (q - 1) ≤ d
      · let a : ℕ := d - (k + 1) * (q - 1)
        have ha_cast : (a : ℤ) = (d : ℤ) - ((k : ℤ) + 1) * ((q : ℤ) - 1) := by
          have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          have hmul : (((k + 1) * (q - 1) : ℕ) : ℤ) = ((k : ℤ) + 1) * ((q : ℤ) - 1) := by
            rw [Nat.cast_mul, hq1]; push_cast; ring
          rw [Nat.cast_sub hle, hmul]
        have hsum_N :
            (∑ j ∈ Finset.range (m + 2),
              w j * f j ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1))) =
              (boundedBlockCount a (m + 1) 0 : ℤ) := by
          rw [boundedBlockCount_eq_sum a (m + 1) 0]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [w, f]; congr 1; rw [ha_cast]; congr 1 <;> push_cast <;> ring
        rw [hsum_N, boundedBlockCount_zero_right]
        have ha0 : a = 0 ↔ d = (k + 1) * (q - 1) := by dsimp only [a]; omega
        by_cases hd_eq : d = (k + 1) * (q - 1)
        · simp [ha0.mpr hd_eq, hd_eq]
        · simp [mt ha0.mp hd_eq, hd_eq]
      · have hgt : d < (k + 1) * (q - 1) := Nat.lt_of_not_ge hle
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hgt)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hlt_int : (d : ℤ) < (((k + 1) * (q - 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hgt
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        rw [Nat.cast_mul, hq1] at hlt_int; push_cast at hlt_int
        have hneg : ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1) - (k : ℤ) * ((q : ℤ) - 1)) -
            (j : ℤ) * (q : ℤ) < 0 := by linarith
        dsimp only [f]; rw [Combinatorics.intChoose_of_neg _ hneg, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases hdvd : (q - 1) ∣ d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
      obtain ⟨r, hr⟩ := hdvd
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · simp at hr; omega
        · exact hrp
      let k₀ : ℕ := r - 1
      have hk₀_eq : d = (k₀ + 1) * (q - 1) := by
        rw [hr, mul_comm]; congr 1; dsimp only [k₀]; omega
      have hk₀_mem : k₀ ∈ Finset.range N := by
        refine Finset.mem_range.mpr ?_
        have hle_d : k₀ + 1 ≤ d := by rw [hk₀_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [N]; omega
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀_eq]
      · intro k _ hkne
        have hne : d ≠ (k + 1) * (q - 1) := by
          intro heq
          rw [hk₀_eq] at heq
          have hk_eq : k₀ + 1 = k + 1 := mul_right_cancel₀ (by omega : q - 1 ≠ 0) heq
          exact hkne (by omega)
        simp [hne]
      · intro hnot; exact absurd hk₀_mem hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : d ≠ (k + 1) * (q - 1) := fun heq ↦ hdvd ⟨k + 1, by rw [heq, mul_comm]⟩
      simp [hne]
  have hbridge := sum_equivDimPRM_add_ite_dvd hq hd m
  linarith

/-! ### 5. Projectively reduced monomial basis, PRM dimension theorem, and $\alpha_q = \gamma_q$ -/

private lemma sum_fin_split_at {m : ℕ} (i : Fin (m + 1)) (f : Fin (m + 1) → ℕ)
    (hgt : ∀ r : Fin (m + 1), i < r → f r = 0) :
    ∑ r : Fin (m + 1), f r = (∑ k : Fin i.1, f ⟨k.1, Nat.lt_trans k.2 i.2⟩) + f i := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      Finset.univ.filter (· < i) ∪ insert i (Finset.univ.filter (i < ·)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      true_and, true_iff]
    rcases lt_trichotomy r i with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (insert i (Finset.univ.filter (i < ·))) :=
    Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ by
      rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
      · exact lt_irrefl _ (Finset.mem_filter.mp hr₁).2
      · exact lt_asymm (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
  rw [huniv, Finset.sum_union hdisj, Finset.sum_insert (by simp),
    Finset.sum_eq_zero (fun r hr ↦ hgt r (Finset.mem_filter.mp hr).2), add_zero]
  congr 1
  exact (Finset.sum_bij (fun (k : Fin i.1) _ ↦ (⟨k.1, Nat.lt_trans k.2 i.2⟩ : Fin (m + 1)))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private def extendAtFin {m : ℕ} (i : Fin (m + 1)) (y : Fin i.1 → ℕ) (v : ℕ) :
    Fin (m + 1) → ℕ :=
  fun r ↦ if hr : r.1 < i.1 then y ⟨r.1, hr⟩ else if r = i then v else 0

private lemma extendAtFin_lt {m : ℕ} (i : Fin (m + 1)) (y : Fin i.1 → ℕ) (v : ℕ)
    {r : Fin (m + 1)} (hr : r.1 < i.1) : extendAtFin i y v r = y ⟨r.1, hr⟩ := by
  simp [extendAtFin, hr]

private lemma extendAtFin_eq {m : ℕ} (i : Fin (m + 1)) (y : Fin i.1 → ℕ) (v : ℕ) :
    extendAtFin i y v i = v := by
  simp [extendAtFin]

private lemma extendAtFin_gt {m : ℕ} (i : Fin (m + 1)) (y : Fin i.1 → ℕ) (v : ℕ)
    {r : Fin (m + 1)} (hr : i < r) : extendAtFin i y v r = 0 := by
  have hnotlt : ¬ r.1 < i.1 := not_lt_of_gt hr
  simp [extendAtFin, hnotlt, ne_of_gt hr]

private lemma sum_extendAtFin {m : ℕ} (i : Fin (m + 1)) (y : Fin i.1 → ℕ) (v : ℕ) :
    ∑ r : Fin (m + 1), extendAtFin i y v r = (∑ k : Fin i.1, y k) + v := by
  rw [sum_fin_split_at i _ (fun _ hr ↦ extendAtFin_gt i y v hr), extendAtFin_eq]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ extendAtFin_lt i y v k.2

private lemma eq_of_restrict_and_sum {m : ℕ} (i : Fin (m + 1)) {x₁ x₂ : Fin (m + 1) → ℕ}
    (hgt₁ : ∀ r, i < r → x₁ r = 0) (hgt₂ : ∀ r, i < r → x₂ r = 0)
    (hsum : ∑ r, x₁ r = ∑ r, x₂ r)
    (hlt : (fun k : Fin i.1 ↦ x₁ ⟨k.1, Nat.lt_trans k.2 i.2⟩) =
      (fun k : Fin i.1 ↦ x₂ ⟨k.1, Nat.lt_trans k.2 i.2⟩)) :
    x₁ = x₂ := by
  have h₁ := sum_fin_split_at i x₁ hgt₁
  have h₂ := sum_fin_split_at i x₂ hgt₂
  have hlt_sum : ∑ k : Fin i.1, x₁ ⟨k.1, Nat.lt_trans k.2 i.2⟩ =
      ∑ k : Fin i.1, x₂ ⟨k.1, Nat.lt_trans k.2 i.2⟩ := by rw [hlt]
  have hi_eq : x₁ i = x₂ i := by omega
  funext r
  rcases lt_trichotomy r i with hr | rfl | hr
  · exact congr_fun hlt ⟨r.1, hr⟩
  · exact hi_eq
  · rw [hgt₁ r hr, hgt₂ r hr]

/-- The finite set $B$ of projectively reduced monomial exponent tuples of total degree $d$ in
$m + 1$ variables: exponent tuples $a \in \mathbb{N}_0^{m+1}$ with $\sum_{i=0}^m a_i = d$ and
$a_i < q$ whenever $i < j$ and $a_j \ne 0$. -/
noncomputable def projReducedExponents (q d m : ℕ) : Finset (Fin (m + 1) →₀ ℕ) :=
  ((Combinatorics.boundedWeakCompositions (fun _ : Fin (m + 1) ↦ d) d).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter
    fun a ↦ ∀ i j : Fin (m + 1), i < j → a j ≠ 0 → a i < q

/-- Unfolding equation for `projReducedExponents`. -/
theorem projReducedExponents_def (q d m : ℕ) :
    projReducedExponents q d m =
      ((Combinatorics.boundedWeakCompositions (fun _ : Fin (m + 1) ↦ d) d).map
        Finsupp.equivFunOnFinite.symm.toEmbedding).filter
        fun a ↦ ∀ i j : Fin (m + 1), i < j → a j ≠ 0 → a i < q := by
  rfl

/-- Membership characterization for `projReducedExponents q d m`. -/
@[simp, grind =]
theorem mem_projReducedExponents_iff {q d m : ℕ} {a : Fin (m + 1) →₀ ℕ} :
    a ∈ projReducedExponents q d m ↔
      a.degree = d ∧ ∀ i j : Fin (m + 1), i < j → a j ≠ 0 → a i < q := by
  simp only [projReducedExponents, Finset.mem_filter, Finset.mem_map,
    Combinatorics.mem_boundedWeakCompositions_iff, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨x, ⟨_, hsum⟩, rfl⟩, hred⟩
    refine ⟨?_, hred⟩
    rw [Finsupp.degree_eq_sum]; simpa using hsum
  · rintro ⟨hdeg, hred⟩
    refine ⟨⟨a, ⟨fun i ↦ ?_, ?_⟩, Finsupp.equivFunOnFinite.symm_apply_apply a⟩, hred⟩
    · rw [← hdeg, Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    · rwa [Finsupp.degree_eq_sum] at hdeg

private noncomputable def projReducedCoeffEquiv (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    projReducedSubmodule F d m ≃ₗ[F]
      ({a // a ∈ projReducedExponents (Fintype.card F) d m} → F) where
  toFun G a := G.1.coeff a.1
  map_add' G₁ G₂ := by ext a; exact (MvPolynomial.lcoeff F a.1).map_add G₁.1 G₂.1
  map_smul' c G := by ext a; exact MvPolynomial.coeff_smul a.1 c G.1
  invFun f :=
    ⟨∑ a : {a // a ∈ projReducedExponents (Fintype.card F) d m},
        MvPolynomial.monomial a.1 (f a),
      by
        refine Submodule.sum_mem _ fun a _ ↦ ?_
        rcases mem_projReducedExponents_iff.mp a.2 with ⟨hdeg, hred⟩
        refine mem_projReducedSubmodule_iff.mpr
          ⟨MvPolynomial.isHomogeneous_monomial (f a) hdeg, isProjectivelyReduced_iff.mpr ?_⟩
        intro b hb
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
        exact hred⟩
  left_inv G := by
    ext : 1
    rcases mem_projReducedSubmodule_iff.mp G.2 with ⟨hG_hom, hG_red⟩
    rw [isProjectivelyReduced_iff] at hG_red
    have hsupp : G.1.support ⊆ projReducedExponents (Fintype.card F) d m := fun a ha ↦
      mem_projReducedExponents_iff.mpr
        ⟨(Finsupp.degree_apply a).trans (hG_hom.degree_eq_sum_deg_support ha).symm, hG_red a ha⟩
    change (∑ a : {a // a ∈ projReducedExponents (Fintype.card F) d m},
        MvPolynomial.monomial a.1 (G.1.coeff a.1)) = G.1
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (projReducedExponents (Fintype.card F) d m)
        (fun a ↦ MvPolynomial.monomial a (G.1.coeff a)),
      ← Finset.sum_subset hsupp]
    · exact G.1.as_sum.symm
    · intro a _ ha; rw [MvPolynomial.notMem_support_iff.mp ha, map_zero]
  right_inv f := by
    ext b
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      have hval : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ b) hnot

/-- The monomial basis $\{X^a : a \in \mathrm{projReducedExponents}(|F|, d, m)\}$ of the
projectively reduced homogeneous polynomial subspace $C_q(d, m)$. -/
noncomputable def projReducedBasis (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    Module.Basis {a // a ∈ projReducedExponents (Fintype.card F) d m} F
      (projReducedSubmodule F d m) :=
  Module.Basis.ofRepr
    ((projReducedCoeffEquiv F d m).trans (Finsupp.linearEquivFunOnFinite F F _).symm)

/-- Each basis vector of `projReducedBasis` is the monomial $X^a$ with coefficient $1$. -/
@[simp, grind =]
theorem coe_projReducedBasis_apply (F : Type*) [Field F] [Fintype F] (d m : ℕ)
    (a : {a // a ∈ projReducedExponents (Fintype.card F) d m}) :
    ((projReducedBasis F d m a : projReducedSubmodule F d m) :
      MvPolynomial (Fin (m + 1)) F) = MvPolynomial.monomial a.1 1 := by
  classical
  change ((projReducedCoeffEquiv F d m).symm
      (Finsupp.linearEquivFunOnFinite F F _ (Finsupp.single a 1))).1 = _
  change (∑ b : {b // b ∈ projReducedExponents (Fintype.card F) d m},
      MvPolynomial.monomial b.1 ((Finsupp.single a (1 : F)) b)) = _
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

/-- The dimension of $C_q(d, m)$ equals `#(projReducedExponents (Fintype.card F) d m)`. -/
theorem finrank_projReducedSubmodule_eq_card (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    Module.finrank F (projReducedSubmodule F d m) =
      #(projReducedExponents (Fintype.card F) d m) := by
  rw [(projReducedCoeffEquiv F d m).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Partitioning `projReducedExponents q d m` by the last nonzero coordinate index $i \in
\{0, \dots, m\}$ expresses its cardinality as $\sum_{i=0}^m \rho_q(d - 1, i)$ when $q \ge 1$ and
$d \ge 1$. -/
theorem card_projReducedExponents_eq_sum_rmDimFormula {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d)
    (m : ℕ) :
    (#(projReducedExponents q d m) : ℤ) =
      ∑ i ∈ Finset.range (m + 1), rmDimFormula q ((d : ℤ) - 1) i := by
  classical
  let S : Fin (m + 1) → Finset (Fin (m + 1) →₀ ℕ) := fun i ↦
    (projReducedExponents q d m).filter fun a ↦
      a i ≠ 0 ∧ ∀ r : Fin (m + 1), i < r → a r = 0
  have hpart : projReducedExponents q d m = Finset.univ.biUnion S := by
    ext a
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    refine ⟨fun ha ↦ ?_, fun ⟨_, ha, _, _⟩ ↦ ha⟩
    have hdeg := (mem_projReducedExponents_iff.mp ha).1
    have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
    have hsupp : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha_ne
    let ℓ := a.support.max' hsupp
    refine ⟨ℓ, ha, Finsupp.mem_support_iff.mp (Finset.max'_mem a.support hsupp), fun r hr ↦ ?_⟩
    by_contra hne
    exact not_le_of_gt hr (Finset.le_max' a.support r (Finsupp.mem_support_iff.mpr hne))
  have hdisj :
      ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint S := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd ((Finset.mem_filter.mp ha₁).2.2 i₂ hlt) (Finset.mem_filter.mp ha₂).2.1
    · rfl
    · exact absurd ((Finset.mem_filter.mp ha₂).2.2 i₁ hgt) (Finset.mem_filter.mp ha₁).2.1
  have hcard_slice : ∀ i : Fin (m + 1),
      #(S i) = #(Combinatorics.boundedWeakCompositionsLE (ι := Fin i.1) q ((d : ℤ) - 1)) := by
    intro i
    refine Finset.card_bij
      (fun a _ (k : Fin i.1) ↦ a ⟨k.1, Nat.lt_trans k.2 i.2⟩) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haB, hai, hagt⟩
      rcases mem_projReducedExponents_iff.mp haB with ⟨hdeg, hred⟩
      refine Combinatorics.mem_boundedWeakCompositionsLE_iff.mpr
        ⟨fun k ↦ hred ⟨k.1, Nat.lt_trans k.2 i.2⟩ i k.2 hai, ?_⟩
      rw [Finsupp.degree_eq_sum, sum_fin_split_at i a hagt] at hdeg
      rw [← Nat.cast_sum]; omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rcases Finset.mem_filter.mp ha₁ with ⟨ha₁B, _, ha₁gt⟩
      rcases Finset.mem_filter.mp ha₂ with ⟨ha₂B, _, ha₂gt⟩
      have hdeg₁ := (mem_projReducedExponents_iff.mp ha₁B).1
      have hdeg₂ := (mem_projReducedExponents_iff.mp ha₂B).1
      rw [Finsupp.degree_eq_sum] at hdeg₁ hdeg₂
      exact DFunLike.coe_injective
        (eq_of_restrict_and_sum i ha₁gt ha₂gt (hdeg₁.trans hdeg₂.symm) heq)
    · intro x hx
      rcases Combinatorics.mem_boundedWeakCompositionsLE_iff.mp hx with ⟨hx_lt, hx_sum⟩
      rw [← Nat.cast_sum] at hx_sum
      let f := extendAtFin i x (d - ∑ k : Fin i.1, x k)
      let a : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm f
      have ha_coe : (a : Fin (m + 1) → ℕ) = f := rfl
      have ha_deg : a.degree = d := by
        rw [Finsupp.degree_eq_sum, ha_coe, sum_extendAtFin]; omega
      have ha_gt : ∀ r : Fin (m + 1), i < r → a r = 0 := fun r hr ↦ extendAtFin_gt i x _ hr
      refine ⟨a, Finset.mem_filter.mpr ⟨mem_projReducedExponents_iff.mpr ⟨ha_deg, ?_⟩, ?_, ha_gt⟩,
        funext fun k ↦ extendAtFin_lt i x _ k.2⟩
      · intro r₁ r₂ hr₁₂ har₂
        have hr₂_le : r₂ ≤ i := by
          by_contra hgt; exact har₂ (ha_gt r₂ (lt_of_not_ge hgt))
        have hr₁_lt : r₁.1 < i.1 := lt_of_lt_of_le hr₁₂ hr₂_le
        change extendAtFin i x _ r₁ < q
        rw [extendAtFin_lt i x _ hr₁_lt]
        exact hx_lt ⟨r₁.1, hr₁_lt⟩
      · change extendAtFin i x _ i ≠ 0
        rw [extendAtFin_eq]; omega
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hsum_eq :
      (∑ i : Fin (m + 1), (#(S i) : ℤ)) =
        ∑ i : Fin (m + 1), rmDimFormula q ((d : ℤ) - 1) i.1 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hcard_slice i, ← rmDimFormula_eq_card_boundedWeakCompositionsLE hq]
  rw [hsum_eq, Fin.sum_univ_eq_sum_range]

/-- Projective Reed-Muller dimension formula in terms of affine Reed-Muller dimensions:
for $d \ge 1$, $\dim \mathrm{PRM}_q(d, m) = \sum_{i=0}^m \rho_q(d - 1, i)$. -/
theorem finrank_projectiveReedMullerCode_eq_sum_rmDimFormula
    (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
      ∑ i ∈ Finset.range (m + 1), rmDimFormula (Fintype.card F) ((d : ℤ) - 1) i := by
  rw [finrank_projectiveReedMullerCode_eq_finrank_projReducedSubmodule,
    finrank_projReducedSubmodule_eq_card,
    card_projReducedExponents_eq_sum_rmDimFormula Fintype.card_pos hd]

/-- Summing $\rho_q(d - 1, i)$ over $0 \le i \le m$ equals $\gamma_q(d, m)$. -/
theorem sum_rmDimFormula_eq_renteriaTapiaGamma (q d m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), rmDimFormula q ((d : ℤ) - 1) i =
      renteriaTapiaGamma q d m := by
  rw [renteriaTapiaGamma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rmDimFormula]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : (i : ℤ) + ((d : ℤ) - 1) - (j : ℤ) * (q : ℤ) =
      (i : ℤ) + (d : ℤ) - 1 - (j : ℤ) * (q : ℤ) := by ring
  rw [ha]

/-- Direct projective-reduction proof of Rentería and Tapia-Recillas's dimension formula:
for $d \ge 1$, $\dim \mathrm{PRM}_q(d, m) = \gamma_q(d, m)$. -/
theorem finrank_projectiveReedMullerCode_eq_renteriaTapiaGamma
    (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
      renteriaTapiaGamma (Fintype.card F) d m := by
  rw [finrank_projectiveReedMullerCode_eq_sum_rmDimFormula F hd m,
    sum_rmDimFormula_eq_renteriaTapiaGamma]

/-- Expressing Sørensen's formula $\alpha_q(d, m)$ as the congruence-class sum of exact-degree
bounded block counts $N(e, m + 1, q - 1)$ for $q \ge 1$. -/
theorem sorensenAlpha_eq_sum_boundedBlockCount {q : ℕ} (hq : 1 ≤ q) (d m : ℕ) :
    sorensenAlpha q d m =
      ∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
        (boundedBlockCount e (m + 1) (q - 1) : ℤ) := by
  rw [sorensenAlpha]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [boundedBlockCount_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq1 : ((q - 1 : ℕ) : ℤ) + 1 = (q : ℤ) := by omega
  rw [hq1]
  have ha : (e : ℤ) - (j : ℤ) * (q : ℤ) + ((m + 1 : ℕ) : ℤ) - 1 =
      (e : ℤ) - (j : ℤ) * (q : ℤ) + (m : ℤ) := by push_cast; ring
  rw [ha]

/-- Partitioning $q$-reduced monomials of positive degree $e \ge 1$ in $m + 1$ variables by their
last nonzero variable expresses $N(e, m + 1, q - 1)$ as
$\sum_{i=0}^m (\rho_q(e - 1, i) - \rho_q(e - q, i))$. -/
theorem boundedBlockCount_eq_sum_rmDimFormula_sub {q e : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) (m : ℕ) :
    (boundedBlockCount e (m + 1) (q - 1) : ℤ) =
      ∑ i ∈ Finset.range (m + 1),
        (rmDimFormula q ((e : ℤ) - 1) i - rmDimFormula q ((e : ℤ) - (q : ℤ)) i) := by
  classical
  let U := Combinatorics.boundedWeakCompositions (fun _ : Fin (m + 1) ↦ q - 1) e
  let S : Fin (m + 1) → Finset (Fin (m + 1) → ℕ) := fun i ↦
    U.filter fun x ↦ x i ≠ 0 ∧ ∀ r : Fin (m + 1), i < r → x r = 0
  have hpart : U = Finset.univ.biUnion S := by
    ext x
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _, _⟩ ↦ hx⟩
    have hsum := (Combinatorics.mem_boundedWeakCompositions_iff.mp hx).2
    have hne : (Finset.univ.filter fun r : Fin (m + 1) ↦ x r ≠ 0).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ r : Fin (m + 1), x r = 0 := Finset.sum_eq_zero fun r _ ↦ by
        by_contra hxr
        exact Finset.notMem_empty r (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxr⟩)
      omega
    let ℓ := (Finset.univ.filter fun r : Fin (m + 1) ↦ x r ≠ 0).max' hne
    refine ⟨ℓ, hx, (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, fun r hr ↦ ?_⟩
    by_contra hxr
    exact not_le_of_gt hr (Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxr⟩))
  have hdisj :
      ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint S := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd ((Finset.mem_filter.mp hx₁).2.2 i₂ hlt) (Finset.mem_filter.mp hx₂).2.1
    · rfl
    · exact absurd ((Finset.mem_filter.mp hx₂).2.2 i₁ hgt) (Finset.mem_filter.mp hx₁).2.1
  have hslice : ∀ i : Fin (m + 1),
      (#(S i) : ℤ) =
        rmDimFormula q ((e : ℤ) - 1) i.1 - rmDimFormula q ((e : ℤ) - (q : ℤ)) i.1 := by
    intro i
    let L₁ := Combinatorics.boundedWeakCompositionsLE (ι := Fin i.1) q ((e : ℤ) - 1)
    let L₀ := Combinatorics.boundedWeakCompositionsLE (ι := Fin i.1) q ((e : ℤ) - (q : ℤ))
    have hsub : L₀ ⊆ L₁ := Combinatorics.boundedWeakCompositionsLE_mono_right q (by omega)
    have hbij : #(S i) = #(L₁ \ L₀) := by
      refine Finset.card_bij
        (fun x _ (k : Fin i.1) ↦ x ⟨k.1, Nat.lt_trans k.2 i.2⟩) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxU, hxi, hxgt⟩
        rcases Combinatorics.mem_boundedWeakCompositions_iff.mp hxU with ⟨hxle, hxsum⟩
        have hsplit := sum_fin_split_at i x hxgt
        have hxi_le : x i ≤ q - 1 := hxle i
        refine Finset.mem_sdiff.mpr
          ⟨Combinatorics.mem_boundedWeakCompositionsLE_iff.mpr ⟨fun k ↦ ?_, ?_⟩, ?_⟩
        · have := hxle ⟨k.1, Nat.lt_trans k.2 i.2⟩; omega
        · rw [← Nat.cast_sum]; omega
        · intro hmem₀
          have hlo := (Combinatorics.mem_boundedWeakCompositionsLE_iff.mp hmem₀).2
          rw [← Nat.cast_sum] at hlo; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_filter.mp hx₁ with ⟨hx₁U, _, hx₁gt⟩
        rcases Finset.mem_filter.mp hx₂ with ⟨hx₂U, _, hx₂gt⟩
        exact eq_of_restrict_and_sum i hx₁gt hx₂gt
          ((Combinatorics.mem_boundedWeakCompositions_iff.mp hx₁U).2.trans
            (Combinatorics.mem_boundedWeakCompositions_iff.mp hx₂U).2.symm) heq
      · intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy₁, hy₀⟩
        rcases Combinatorics.mem_boundedWeakCompositionsLE_iff.mp hy₁ with ⟨hylt, hysum₁⟩
        have hysum₀ : ¬ (∑ k : Fin i.1, (y k : ℤ)) ≤ (e : ℤ) - (q : ℤ) := fun h ↦
          hy₀ (Combinatorics.mem_boundedWeakCompositionsLE_iff.mpr ⟨hylt, h⟩)
        rw [← Nat.cast_sum] at hysum₁ hysum₀
        let a := ∑ k : Fin i.1, y k
        let x := extendAtFin i y (e - a)
        have hxsum : ∑ r : Fin (m + 1), x r = e := by
          dsimp only [x]; rw [sum_extendAtFin]; dsimp only [a]; omega
        refine ⟨x, Finset.mem_filter.mpr
          ⟨Combinatorics.mem_boundedWeakCompositions_iff.mpr ⟨fun r ↦ ?_, hxsum⟩, ?_,
            fun r hr ↦ extendAtFin_gt i y _ hr⟩,
          funext fun k ↦ extendAtFin_lt i y _ k.2⟩
        · rcases lt_trichotomy r i with hr | rfl | hr
          · dsimp only [x]; rw [extendAtFin_lt i y _ hr]
            have := hylt ⟨r.1, hr⟩; omega
          · dsimp only [x]; rw [extendAtFin_eq]; dsimp only [a]; omega
          · dsimp only [x]; rw [extendAtFin_gt i y _ hr]; exact Nat.zero_le _
        · dsimp only [x]; rw [extendAtFin_eq]; dsimp only [a]; omega
    have hq1 : 1 ≤ q := by omega
    rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Nat.cast_sub (Finset.card_le_card hsub),
      ← rmDimFormula_eq_card_boundedWeakCompositionsLE hq1,
      ← rmDimFormula_eq_card_boundedWeakCompositionsLE hq1]
  rw [boundedBlockCount]
  change (#U : ℤ) = _
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hsum_eq :
      (∑ i : Fin (m + 1), (#(S i) : ℤ)) =
        ∑ i : Fin (m + 1),
          (rmDimFormula q ((e : ℤ) - 1) i.1 - rmDimFormula q ((e : ℤ) - (q : ℤ)) i.1) :=
    Finset.sum_congr rfl fun i _ ↦ hslice i
  rw [hsum_eq]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ rmDimFormula q ((e : ℤ) - 1) i - rmDimFormula q ((e : ℤ) - (q : ℤ)) i) (m + 1)

/-- Direct combinatorial telescoping proof of the equivalence between Sørensen's formula and
Rentería and Tapia-Recillas's formula: $\alpha_q(d, m) = \gamma_q(d, m)$ for all $q \ge 2$,
$d \ge 1$, and $m \in \mathbb{N}$. -/
theorem sorensenAlpha_eq_renteriaTapiaGamma {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    sorensenAlpha q d m = renteriaTapiaGamma q d m := by
  have hq1 : 1 ≤ q := by omega
  rw [sorensenAlpha_eq_sum_boundedBlockCount hq1 d m]
  let t : ℕ := (d - 1) / (q - 1)
  let s : ℕ := (d - 1) % (q - 1)
  have hs_lt : s < q - 1 := Nat.mod_lt (d - 1) (by omega)
  have hd_eq : d = t * (q - 1) + s + 1 := by
    have hdiv := Nat.div_add_mod (d - 1) (q - 1)
    rw [mul_comm (q - 1)] at hdiv
    dsimp only [t, s]; omega
  have hreindex :
      (∑ e ∈ (Finset.Icc 1 d).filter (fun e ↦ e ≡ d [MOD (q - 1)]),
        (boundedBlockCount e (m + 1) (q - 1) : ℤ)) =
        ∑ r ∈ Finset.range (t + 1),
          (boundedBlockCount (r * (q - 1) + s + 1) (m + 1) (q - 1) : ℤ) := by
    symm
    refine Finset.sum_bij (fun (r : ℕ) _ ↦ r * (q - 1) + s + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      have hrle : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmul : r * (q - 1) ≤ t * (q - 1) := Nat.mul_le_mul_right (q - 1) hrle
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply natModEq_iff_int_dvd_sub.mpr
      refine ⟨(r : ℤ) - (t : ℤ), ?_⟩
      rw [hd_eq]; push_cast; ring
    · intro r₁ _ r₂ _ h
      exact mul_right_cancel₀ (by omega : q - 1 ≠ 0) (by omega : r₁ * (q - 1) = r₂ * (q - 1))
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heIcc, heMod⟩
      rcases Finset.mem_Icc.mp heIcc with ⟨he1, hed⟩
      have hdvd := natModEq_iff_int_dvd_sub.mp heMod
      have he_mod1 : (e - 1) ≡ (d - 1) [MOD (q - 1)] := by
        apply natModEq_iff_int_dvd_sub.mpr
        have hdiff : ((e - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ) = (e : ℤ) - (d : ℤ) := by omega
        rwa [hdiff]
      have hs_eq : (e - 1) % (q - 1) = s := he_mod1
      let r : ℕ := (e - 1) / (q - 1)
      have hrle : r ≤ t := Nat.div_le_div_right (by omega)
      have hdiv := Nat.div_add_mod (e - 1) (q - 1)
      rw [mul_comm (q - 1)] at hdiv
      refine ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrle), ?_⟩
      dsimp only [r]; omega
  rw [hreindex]
  let A : ℤ → ℕ → ℤ := fun k i ↦ rmDimFormula q (k * ((q : ℤ) - 1) + (s : ℤ)) i
  have hslice : ∀ r ∈ Finset.range (t + 1),
      (boundedBlockCount (r * (q - 1) + s + 1) (m + 1) (q - 1) : ℤ) =
        ∑ i ∈ Finset.range (m + 1), (A (r : ℤ) i - A ((r : ℤ) - 1) i) := by
    intro r _
    rw [boundedBlockCount_eq_sum_rmDimFormula_sub hq (by omega) m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have h1 : ((r * (q - 1) + s + 1 : ℕ) : ℤ) - 1 = (r : ℤ) * ((q : ℤ) - 1) + (s : ℤ) := by
      push_cast; rw [hq1_cast]; ring
    have h2 : ((r * (q - 1) + s + 1 : ℕ) : ℤ) - (q : ℤ) =
        ((r : ℤ) - 1) * ((q : ℤ) - 1) + (s : ℤ) := by
      push_cast; rw [hq1_cast]; ring
    dsimp only [A]; rw [h1, h2]
  rw [Finset.sum_congr rfl hslice, Finset.sum_comm]
  have htel : ∀ (n : ℕ) (i : ℕ),
      ∑ r ∈ Finset.range (n + 1), (A (r : ℤ) i - A ((r : ℤ) - 1) i) =
        A (n : ℤ) i - A (-1) i := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have harg : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
      rw [harg]; ring
  have hsum_A :
      (∑ i ∈ Finset.range (m + 1),
        ∑ r ∈ Finset.range (t + 1), (A (r : ℤ) i - A ((r : ℤ) - 1) i)) =
        ∑ i ∈ Finset.range (m + 1), rmDimFormula q ((d : ℤ) - 1) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [htel t i]
    have hneg : (-1 : ℤ) * ((q : ℤ) - 1) + (s : ℤ) < 0 := by omega
    have hA_neg : A (-1) i = 0 := rmDimFormula_of_neg q hneg i
    have ht_arg : (t : ℤ) * ((q : ℤ) - 1) + (s : ℤ) = (d : ℤ) - 1 := by
      have hq1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      rw [hd_eq]; push_cast; rw [hq1_cast]; ring
    dsimp only [A] at hA_neg ⊢
    rw [hA_neg, sub_zero, ht_arg]
  rw [hsum_A, sum_rmDimFormula_eq_renteriaTapiaGamma]

/-- For $d \ge 1$ over a finite field $F$ of cardinality $q$, $\dim \mathrm{PRM}_q(d, m)$ equals
Sørensen's formula $\alpha_q(d, m)$. -/
theorem finrank_projectiveReedMullerCode_eq_sorensenAlpha
    (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
      sorensenAlpha (Fintype.card F) d m := by
  have hq : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  rw [finrank_projectiveReedMullerCode_eq_renteriaTapiaGamma F hd m,
    ← sorensenAlpha_eq_renteriaTapiaGamma hq hd m]

/-- For $d \ge 1$ over a finite field $F$ of cardinality $q$, $\dim \mathrm{PRM}_q(d, m)$ equals
Mercier-Rolland's formula $\beta_q(d, m)$. -/
theorem finrank_projectiveReedMullerCode_eq_mercierRollandBeta
    (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
      mercierRollandBeta (Fintype.card F) d m := by
  have hq : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  rw [finrank_projectiveReedMullerCode_eq_sorensenAlpha F hd m,
    sorensenAlpha_eq_mercierRollandBeta hq hd m]

/-- For $d \ge 1$ over a finite field $F$ of cardinality $q$, $\dim \mathrm{PRM}_q(d, m)$ equals
Can, Joshua, and Ravindra's formula $\delta_q(d, m)$. -/
theorem finrank_projectiveReedMullerCode_eq_canJoshuaRavindraDelta
    (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
      canJoshuaRavindraDelta (Fintype.card F) d m := by
  rw [finrank_projectiveReedMullerCode_eq_sorensenAlpha F hd m,
    sorensenAlpha_eq_canJoshuaRavindraDelta Fintype.card_pos d m]

/-- Combined equivalence of all four projective Reed-Muller dimension formulas over a finite field
$F$ of cardinality $q$ for every positive order $d \ge 1$:
$\dim \mathrm{PRM}_q(d, m) = \alpha_q(d, m) = \beta_q(d, m) = \gamma_q(d, m) = \delta_q(d, m)$. -/
theorem finrank_projectiveReedMullerCode_eq_all_four_formulas
    (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
        sorensenAlpha (Fintype.card F) d m ∧
      (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
        mercierRollandBeta (Fintype.card F) d m ∧
      (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
        renteriaTapiaGamma (Fintype.card F) d m ∧
      (Module.finrank F (projectiveReedMullerCode F d m) : ℤ) =
        canJoshuaRavindraDelta (Fintype.card F) d m :=
  ⟨finrank_projectiveReedMullerCode_eq_sorensenAlpha F hd m,
    finrank_projectiveReedMullerCode_eq_mercierRollandBeta F hd m,
    finrank_projectiveReedMullerCode_eq_renteriaTapiaGamma F hd m,
    finrank_projectiveReedMullerCode_eq_canJoshuaRavindraDelta F hd m⟩

end Papers.arxiv_2309_10196
