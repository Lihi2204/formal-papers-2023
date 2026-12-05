module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nishant Kumar, Sudhan Majhi, and
Ashish K. Upadhyay, "A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets",
arXiv:2301.02144 (v1), https://arxiv.org/abs/2301.02144v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.Basic
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CodeSets
public import PaperLib.InformationTheory.Coding.GolayComplementary.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Correlation Functions, Complementary Codes, and ZCZ Sequence Sets

This module formalizes Section II-A of Nishant Kumar, Sudhan Majhi, and Ashish K. Upadhyay,
*"A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets"* (`arXiv:2301.02144v1`),
directly on canonical `PaperLib` carriers:

* `InformationTheory.GolayComplementary.aperiodicCrossCorr` and `aperiodicAutoCorr` (Equation (1)
  `\label{equ:cross}`),
* `Matrix.aperiodicCrossCorrSum` and `Matrix.aperiodicAutoCorrSum` (Definition 1),
* `InformationTheory.IsCCC` and `InformationTheory.IsMultipleCCC` (Definition 2 and Lemma 2),
* `Fin.cyclicShift`, `Matrix.periodicCrossCorr2D`, and `ZMod.periodicCrossCorr`.

On top of these shared carriers, this module provides periodic cross-correlation `periodicCrossCorr`
on `Fin L → ℂ`, block concatenation `blockConcat` and its periodic cross-correlation expansion
`periodicCrossCorr_blockConcat`, $(K, Z, L)$-ZCZ sequence sets (`IsZCZSequenceSet`, Definition 3),
multiple ZCZ sequence sets (`IsMultipleZCZSequenceSet`, Definition 4), their flattened union
(`unionMultipleZCZ`), optimality/near-optimality parameters, and an unconditional proof of the
Tang–Fan–Matsufuji bound $K(Z + 1) \le L$ and $\rho \le 1$ (Lemma 1 `\label{def4}`).

## Main declarations

* `Papers.arxiv_2301_02144.aperiodicCrossCorrSum_eq_sum`: identifies
  `Matrix.aperiodicCrossCorrSum` with the row-wise sum of `aperiodicCrossCorr` (Definition 1).
* `Papers.arxiv_2301_02144.periodicCrossCorr`,
  `Papers.arxiv_2301_02144.periodicCrossCorr_eq_sum_cyclicShift`,
  `Papers.arxiv_2301_02144.periodicCrossCorr_eq_periodicCrossCorr2D`,
  `Papers.arxiv_2301_02144.periodicCrossCorr_eq_zmod`,
  `Papers.arxiv_2301_02144.periodicCrossCorr_eq_add_star_aperiodicCrossCorr`:
  periodic cross-correlation $\phi(\mathbf{a}_1, \mathbf{a}_2)(u)$ on `Fin L → ℂ`, its equivalence
  with `Fin.cyclicShift`, `Matrix.periodicCrossCorr2D`, and `ZMod.periodicCrossCorr`, and its
  decomposition $\phi(\mathbf{a}_1, \mathbf{a}_2)(u) = \gamma(\mathbf{a}_1, \mathbf{a}_2)(u) +
  \gamma^*(\mathbf{a}_2, \mathbf{a}_1)(L - u)$ for $0 \le u \le L$.
* `Papers.arxiv_2301_02144.blockConcat`,
  `Papers.arxiv_2301_02144.periodicCrossCorr_blockConcat`: concatenation of $M$ length-$L$ blocks
  and its periodic cross-correlation identity for $0 \le \tau \le L$.
* `Papers.arxiv_2301_02144.IsCompleteComplementaryCode`,
  `Papers.arxiv_2301_02144.isCompleteComplementaryCode_iff_isCCC`: general $(P, M, L)$
  complete complementary code predicate (Definition 2) and equivalence with canonical
  `InformationTheory.IsCCC` when $P = M$.
* `Papers.arxiv_2301_02144.IsZCZSequenceSet`,
  `Papers.arxiv_2301_02144.IsMultipleZCZSequenceSet`,
  `Papers.arxiv_2301_02144.unionMultipleZCZ`,
  `Papers.arxiv_2301_02144.IsMultipleZCZSequenceSet.isZCZSequenceSet_union`:
  $(K, Z, L)$-ZCZ sequence sets, multiple ZCZ sequence sets, and their union theorem.
* `Papers.arxiv_2301_02144.zczPerformanceParam`,
  `Papers.arxiv_2301_02144.binaryZCZPerformanceParam`,
  `Papers.arxiv_2301_02144.IsOptimalZCZParams`,
  `Papers.arxiv_2301_02144.IsNearOptimalZCZParams`,
  `Papers.arxiv_2301_02144.IsBinaryOptimalZCZParams`,
  `Papers.arxiv_2301_02144.IsBinaryNearOptimalZCZParams`,
  `Papers.arxiv_2301_02144.IsZCZSequenceSet.card_mul_width_add_one_le`,
  `Papers.arxiv_2301_02144.IsZCZSequenceSet.zczPerformanceParam_le_one`:
  performance parameters and Tang–Fan–Matsufuji bound (Lemma 1 `\label{def4}`).

## Source correspondence

* Section II-A, Equation `\label{equ:cross}` (lines 119–129):
  `InformationTheory.GolayComplementary.aperiodicCrossCorr`,
  `InformationTheory.GolayComplementary.aperiodicAutoCorr`.
* Section II-A, PCCF identity (line 130): `periodicCrossCorr`,
  `periodicCrossCorr_eq_add_star_aperiodicCrossCorr`.
* Section II-A, Definition 1 (lines 134–144): `Matrix.aperiodicCrossCorrSum`,
  `aperiodicCrossCorrSum_eq_sum`.
* Section II-A, Definition 2 (lines 146–159): `IsCompleteComplementaryCode`,
  `isCompleteComplementaryCode_iff_isCCC`, `InformationTheory.IsCCC`.
* Section II-A, Definitions 3 & 4 (lines 161–176): `IsZCZSequenceSet`,
  `IsMultipleZCZSequenceSet`, `unionMultipleZCZ`,
  `IsMultipleZCZSequenceSet.isZCZSequenceSet_union`.
* Section II-A, Lemma 1 `\label{def4}` (lines 179–181): `zczPerformanceParam`,
  `binaryZCZPerformanceParam`, `IsOptimalZCZParams`, `IsNearOptimalZCZParams`,
  `IsBinaryOptimalZCZParams`, `IsBinaryNearOptimalZCZParams`,
  `IsZCZSequenceSet.card_mul_width_add_one_le`, `IsZCZSequenceSet.zczPerformanceParam_le_one`.

## Formalization Notes

None.
-/

public section

/-- Compatibility alias for `PaperLib.Fin.cyclicShift` supporting dot notation on `Fin`. -/
abbrev _root_.Fin.cyclicShift {M : ℕ} [NeZero M] (i : Fin M) (τ : ℤ) : Fin M :=
  PaperLib.Fin.cyclicShift i τ

/-- Periodic cross-correlation on `ZMod N`:
$\sum_{k \in \mathbb{Z}/N\mathbb{Z}} f(k) \overline{g(k + \tau)}$. -/
def _root_.ZMod.periodicCrossCorr {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (τ : ZMod N) : ℂ :=
  ∑ k : ZMod N, f k * star (g (k + τ))

private lemma zmod_periodicCrossCorr_apply {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (τ : ZMod N) :
    ZMod.periodicCrossCorr f g τ = ∑ k : ZMod N, f k * star (g (k + τ)) := rfl

private lemma zmod_periodicCrossCorr_neg {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (τ : ZMod N) :
    ZMod.periodicCrossCorr f g (-τ) = star (ZMod.periodicCrossCorr g f τ) := by
  rw [zmod_periodicCrossCorr_apply, zmod_periodicCrossCorr_apply, star_sum]
  rw [← Equiv.sum_comp (Equiv.addRight τ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change f (k + τ) * star (g (k + τ + -τ)) = star (g k * star (f (k + τ)))
  rw [add_neg_cancel_right, star_mul', star_star, mul_comm]

namespace Papers.arxiv_2301_02144

open scoped BigOperators
open PaperLib
open InformationTheory.GolayComplementary (aperiodicCrossCorr aperiodicAutoCorr)

/-! ### Scalar Linearity and Matrix Sum Bridges for Canonical Aperiodic Correlation -/

/-- Conjugate symmetry of `aperiodicCrossCorr`:
$\gamma^*(\mathbf{a}_1, \mathbf{a}_2)(u) = \gamma(\mathbf{a}_2, \mathbf{a}_1)(-u)$. -/
theorem star_aperiodicCrossCorr {L : ℕ} (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    star (aperiodicCrossCorr a₁ a₂ u) = aperiodicCrossCorr a₂ a₁ (-u) := by
  rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_neg]

/-- Left linearity of `aperiodicCrossCorr` with respect to left scalar multiplication. -/
theorem aperiodicCrossCorr_const_mul_left {L : ℕ} (c : ℂ) (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    aperiodicCrossCorr (fun i ↦ c * a₁ i) a₂ u = c * aperiodicCrossCorr a₁ a₂ u := by
  rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite,
    InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Conjugate-linearity in the second argument of `aperiodicCrossCorr` with respect to left scalar
multiplication. -/
theorem aperiodicCrossCorr_const_mul_right {L : ℕ} (c : ℂ) (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    aperiodicCrossCorr a₁ (fun i ↦ c * a₂ i) u = star c * aperiodicCrossCorr a₁ a₂ u := by
  rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite,
    InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [star_mul]; ring
  · ring

/-- Left linearity of `aperiodicCrossCorr` with respect to right scalar multiplication. -/
theorem aperiodicCrossCorr_mul_const_left {L : ℕ} (c : ℂ) (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    aperiodicCrossCorr (fun i ↦ a₁ i * c) a₂ u = c * aperiodicCrossCorr a₁ a₂ u := by
  have hfun : (fun i : Fin L ↦ a₁ i * c) = (fun i : Fin L ↦ c * a₁ i) :=
    funext fun i ↦ mul_comm (a₁ i) c
  rw [hfun, aperiodicCrossCorr_const_mul_left]

/-- Conjugate-linearity in the second argument of `aperiodicCrossCorr` with respect to right scalar
multiplication. -/
theorem aperiodicCrossCorr_mul_const_right {L : ℕ} (c : ℂ) (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    aperiodicCrossCorr a₁ (fun i ↦ a₂ i * c) u = star c * aperiodicCrossCorr a₁ a₂ u := by
  have hfun : (fun i : Fin L ↦ a₂ i * c) = (fun i : Fin L ↦ c * a₂ i) :=
    funext fun i ↦ mul_comm (a₂ i) c
  rw [hfun, aperiodicCrossCorr_const_mul_right]

/-- Definition 1 bridge: the canonical matrix correlation sum `Matrix.aperiodicCrossCorrSum` equals
the sum of row-wise `aperiodicCrossCorr` values. -/
theorem aperiodicCrossCorrSum_eq_sum {M L : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin L) ℂ) (u : ℤ) :
    Matrix.aperiodicCrossCorrSum C₁ C₂ u = ∑ ν : Fin M, aperiodicCrossCorr (C₁ ν) (C₂ ν) u := by
  rw [Matrix.aperiodicCrossCorrSum_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcond : ((j : ℤ) = (i : ℤ) + u) ↔ ((j.1 : ℤ) - (i.1 : ℤ) = u) := by omega
  simp only [hcond]

/-! ### Periodic Cross-Correlation on `Fin L → ℂ` -/

/-- The periodic cross-correlation function (PCCF) $\phi(\mathbf{a}_1, \mathbf{a}_2)(u)$ of two
complex sequences $\mathbf{a}_1, \mathbf{a}_2$ of length $L$ at integer shift $u \in \mathbb{Z}$. -/
def periodicCrossCorr {L : ℕ} (a₁ a₂ : Fin L → ℂ) (u : ℤ) : ℂ :=
  ∑ i : Fin L, ∑ j : Fin L,
    if ((j.val : ℤ) - (i.val : ℤ) - u) % (L : ℤ) = 0 then a₁ i * star (a₂ j) else 0

theorem periodicCrossCorr_def {L : ℕ} (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    periodicCrossCorr a₁ a₂ u =
      ∑ i : Fin L, ∑ j : Fin L,
        if ((j.val : ℤ) - (i.val : ℤ) - u) % (L : ℤ) = 0 then a₁ i * star (a₂ j) else 0 := by
  rfl

private lemma emod_eq_zero_iff_of_bounds {x L : ℤ} (hL : 0 < L)
    (hlo : -2 * L < x) (hhi : x < L) :
    x % L = 0 ↔ x = 0 ∨ x = -L := by
  constructor
  · intro hx
    have hdiv : x % L + L * (x / L) = x := Int.emod_add_mul_ediv x L
    rw [hx, zero_add] at hdiv
    have hq_upper : x / L < 1 := by
      by_contra hge; push Not at hge
      have hmul : L * 1 ≤ L * (x / L) := Int.mul_le_mul_of_nonneg_left hge hL.le
      omega
    have hq_lower : -1 ≤ x / L := by
      by_contra hle; push Not at hle
      have hmul : L * (x / L) ≤ L * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) hL.le
      omega
    have hq_cases : x / L = 0 ∨ x / L = -1 := by omega
    rcases hq_cases with hq | hq
    · left; rw [← hdiv, hq, mul_zero]
    · right; rw [← hdiv, hq, mul_neg_one]
  · rintro (rfl | rfl)
    · exact Int.zero_emod L
    · exact Int.neg_emod_self L

/-- For positive length `[NeZero L]`, `periodicCrossCorr` evaluates via canonical
`Fin.cyclicShift`. -/
theorem periodicCrossCorr_eq_sum_cyclicShift {L : ℕ} [NeZero L] (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    periodicCrossCorr a₁ a₂ u = ∑ i : Fin L, a₁ i * star (a₂ (i.cyclicShift u)) := by
  rw [periodicCrossCorr_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcond : ∀ j : Fin L,
      (((j.val : ℤ) - (i.val : ℤ) - u) % (L : ℤ) = 0) ↔ j = i.cyclicShift u := by
    intro j
    rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hfin : ∀ x : Fin L, ((x.val : ℕ) : ZMod L) = ZMod.finEquiv L x := by
      rcases L with _ | n
      · exact (NeZero.ne 0 rfl).elim
      · intro x; exact @ZMod.natCast_zmod_val (n + 1) _ x
    rw [sub_eq_zero, sub_eq_iff_eq_add', hfin j, hfin i,
      ← PaperLib.Fin.zmodFinEquiv_cyclicShift i u]
    exact (ZMod.finEquiv L).injective.eq_iff
  simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- For positive length `[NeZero L]`, `periodicCrossCorr` coincides with the $1 \times L$
specialization of canonical `Matrix.periodicCrossCorr2D`. -/
theorem periodicCrossCorr_eq_periodicCrossCorr2D {L : ℕ} [NeZero L] (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    periodicCrossCorr a₁ a₂ u =
      Matrix.periodicCrossCorr2D (Matrix.of fun (_ : Fin 1) ↦ a₁)
        (Matrix.of fun (_ : Fin 1) ↦ a₂) 0 u := by
  rw [periodicCrossCorr_eq_sum_cyclicShift, Matrix.periodicCrossCorr2D_apply, Fin.sum_univ_one]
  rfl

/-- For positive length `[NeZero L]`, `periodicCrossCorr` coincides with canonical
`ZMod.periodicCrossCorr` transported along `ZMod.finEquiv L`. -/
theorem periodicCrossCorr_eq_zmod {L : ℕ} [NeZero L] (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    periodicCrossCorr a₁ a₂ u =
      ZMod.periodicCrossCorr (fun k ↦ a₁ ((ZMod.finEquiv L).symm k))
        (fun k ↦ a₂ ((ZMod.finEquiv L).symm k)) (u : ZMod L) := by
  rw [periodicCrossCorr_eq_sum_cyclicShift, zmod_periodicCrossCorr_apply,
    ← Equiv.sum_comp (ZMod.finEquiv L).toEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change a₁ i * star (a₂ (i.cyclicShift u)) =
    a₁ ((ZMod.finEquiv L).symm (ZMod.finEquiv L i)) *
      star (a₂ ((ZMod.finEquiv L).symm (ZMod.finEquiv L i + (u : ZMod L))))
  rw [RingEquiv.symm_apply_apply, Fin.cyclicShift, PaperLib.Fin.cyclicShift_def]

@[simp, grind =]
theorem periodicCrossCorr_zero {L : ℕ} (a₁ a₂ : Fin L → ℂ) :
    periodicCrossCorr a₁ a₂ 0 = ∑ i : Fin L, a₁ i * star (a₂ i) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [periodicCrossCorr_def]
  · have : NeZero L := ⟨Nat.ne_of_gt hL⟩
    simp [periodicCrossCorr_eq_sum_cyclicShift]

/-- For $0 \le u \le L$, the periodic cross-correlation decomposes into aperiodic
cross-correlations as $\phi(\mathbf{a}_1, \mathbf{a}_2)(u) = \gamma(\mathbf{a}_1, \mathbf{a}_2)(u)
+ \gamma^*(\mathbf{a}_2, \mathbf{a}_1)(L - u)$. -/
theorem periodicCrossCorr_eq_add_star_aperiodicCrossCorr {L : ℕ} (a₁ a₂ : Fin L → ℂ) {u : ℤ}
    (hu₀ : 0 ≤ u) (huL : u ≤ (L : ℤ)) :
    periodicCrossCorr a₁ a₂ u =
      aperiodicCrossCorr a₁ a₂ u + star (aperiodicCrossCorr a₂ a₁ ((L : ℤ) - u)) := by
  rw [star_aperiodicCrossCorr, neg_sub]
  rw [periodicCrossCorr_def,
    InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite,
    InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi := i.isLt
  have hj := j.isLt
  have hL : 0 < (L : ℤ) := by omega
  have hiff : (((j.val : ℤ) - (i.val : ℤ) - u) % (L : ℤ) = 0) ↔
      ((j.val : ℤ) - (i.val : ℤ) = u ∨ (j.val : ℤ) - (i.val : ℤ) = u - (L : ℤ)) := by
    rw [emod_eq_zero_iff_of_bounds hL (by omega) (by omega)]; omega
  by_cases h1 : (j.val : ℤ) - (i.val : ℤ) = u
  · have h2 : (j.val : ℤ) - (i.val : ℤ) ≠ u - (L : ℤ) := by omega
    have h0 : ((j.val : ℤ) - (i.val : ℤ) - u) % (L : ℤ) = 0 := hiff.mpr (Or.inl h1)
    rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right h2, add_zero]
  · by_cases h2 : (j.val : ℤ) - (i.val : ℤ) = u - (L : ℤ)
    · have h0 : ((j.val : ℤ) - (i.val : ℤ) - u) % (L : ℤ) = 0 := hiff.mpr (Or.inr h2)
      rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left h2, zero_add]
    · have h0 : ((j.val : ℤ) - (i.val : ℤ) - u) % (L : ℤ) ≠ 0 :=
        fun hc ↦ (hiff.mp hc).elim h1 h2
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero]

/-- Conjugate symmetry of `periodicCrossCorr`:
$\phi^*(\mathbf{a}_1, \mathbf{a}_2)(u) = \phi(\mathbf{a}_2, \mathbf{a}_1)(-u)$. -/
theorem star_periodicCrossCorr {L : ℕ} (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    star (periodicCrossCorr a₁ a₂ u) = periodicCrossCorr a₂ a₁ (-u) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [periodicCrossCorr_def]
  · have : NeZero L := ⟨Nat.ne_of_gt hL⟩
    rw [periodicCrossCorr_eq_zmod, periodicCrossCorr_eq_zmod, Int.cast_neg,
      zmod_periodicCrossCorr_neg]

/-- Evaluating `periodicCrossCorr` at $-u$ conjugates and swaps the two sequences:
$\phi(\mathbf{a}_1, \mathbf{a}_2)(-u) = \phi^*(\mathbf{a}_2, \mathbf{a}_1)(u)$. -/
theorem periodicCrossCorr_neg {L : ℕ} (a₁ a₂ : Fin L → ℂ) (u : ℤ) :
    periodicCrossCorr a₁ a₂ (-u) = star (periodicCrossCorr a₂ a₁ u) := by
  rw [star_periodicCrossCorr]

/-! ### Block-Concatenation Periodic Cross-Correlation Formula -/

/-- Concatenation of $M$ blocks of length $L$ into a single complex sequence of length $M L$,
mapping index $n < M L$ to entry $n \bmod L$ of block $\lfloor n / L \rfloor$. -/
def blockConcat {M L : ℕ} (B : Fin M → Fin L → ℂ) : Fin (M * L) → ℂ :=
  fun n ↦ B ⟨n.val / L, Nat.div_lt_of_lt_mul (mul_comm M L ▸ n.isLt)⟩
    ⟨n.val % L, Nat.mod_lt n.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt n.isLt))⟩

theorem blockConcat_def {M L : ℕ} (B : Fin M → Fin L → ℂ) :
    blockConcat B = fun n ↦
      B ⟨n.val / L, Nat.div_lt_of_lt_mul (mul_comm M L ▸ n.isLt)⟩
        ⟨n.val % L, Nat.mod_lt n.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt n.isLt))⟩ := by
  rfl

@[simp, grind =]
theorem blockConcat_apply {M L : ℕ} (B : Fin M → Fin L → ℂ) (n : Fin (M * L)) :
    blockConcat B n =
      B ⟨n.val / L, Nat.div_lt_of_lt_mul (mul_comm M L ▸ n.isLt)⟩
        ⟨n.val % L, Nat.mod_lt n.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt n.isLt))⟩ := by
  rfl

/-- Evaluating `blockConcat B` at `finProdFinEquiv (m, r)` recovers entry `r` of block `m`. -/
@[grind =]
theorem blockConcat_finProdFinEquiv {M L : ℕ} (B : Fin M → Fin L → ℂ) (p : Fin M × Fin L) :
    blockConcat B (finProdFinEquiv p) = B p.1 p.2 := by
  rcases p with ⟨m, r⟩
  have hL : 0 < L := Nat.zero_lt_of_lt r.isLt
  simp only [blockConcat_apply, finProdFinEquiv_apply_val]
  have hdiv : (r.val + L * m.val) / L = m.val := by
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (r.val + L * m.val) % L = r.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  congr 1 <;> ext <;> [exact hdiv; exact hmod]

private lemma blockConcat_mod_cond_iff {M L : ℕ} (m₁ m₂ : Fin M) (r₁ r₂ : Fin L) {τ : ℤ}
    (hτ₀ : 0 ≤ τ) (hτL : τ ≤ (L : ℤ)) :
    ((((finProdFinEquiv (m₂, r₂)).val : ℤ) - ((finProdFinEquiv (m₁, r₁)).val : ℤ) - τ) %
        ((M * L : ℕ) : ℤ) = 0) ↔
      (m₂ = m₁ ∧ (r₂.val : ℤ) - (r₁.val : ℤ) = τ) ∨
        (m₂ = ⟨(m₁.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m₁.isLt)⟩ ∧
          (r₂.val : ℤ) - (r₁.val : ℤ) = τ - (L : ℤ)) := by
  simp only [finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, Fin.ext_iff]
  have hm₁ := m₁.isLt; have hm₂ := m₂.isLt; have hr₁ := r₁.isLt; have hr₂ := r₂.isLt
  have hM : 0 < (M : ℤ) := by omega
  have hL : 0 < (L : ℤ) := by omega
  let Δm : ℤ := (m₂.val : ℤ) - (m₁.val : ℤ)
  let Δr : ℤ := (r₂.val : ℤ) - (r₁.val : ℤ) - τ
  have hexpr : ((r₂.val : ℤ) + (L : ℤ) * (m₂.val : ℤ)) -
      ((r₁.val : ℤ) + (L : ℤ) * (m₁.val : ℤ)) - τ = Δm * (L : ℤ) + Δr := by dsimp [Δm, Δr]; ring
  rw [hexpr]
  have hmodM : ((m₁.val + 1) % M : ℕ) = if m₁.val + 1 < M then m₁.val + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : m₁.val + 1 = M := by omega
      rw [heq, Nat.mod_self]
  constructor
  · intro hmod
    have hdvdML : ((M : ℤ) * (L : ℤ)) ∣ (Δm * (L : ℤ) + Δr) := Int.dvd_iff_emod_eq_zero.mpr hmod
    have hdvdL : (L : ℤ) ∣ (Δm * (L : ℤ) + Δr) :=
      dvd_trans (dvd_mul_left (L : ℤ) (M : ℤ)) hdvdML
    have hdvdΔr : (L : ℤ) ∣ Δr := (Int.dvd_add_right ⟨Δm, by ring⟩).mp hdvdL
    have hΔr_cases : Δr = 0 ∨ Δr = -(L : ℤ) :=
      (emod_eq_zero_iff_of_bounds hL (by dsimp [Δr]; omega) (by dsimp [Δr]; omega)).mp
        (Int.dvd_iff_emod_eq_zero.mp hdvdΔr)
    rcases hΔr_cases with hΔr0 | hΔrL
    · left
      have hΔr0' : (r₂.val : ℤ) - (r₁.val : ℤ) = τ := by dsimp [Δr] at hΔr0; omega
      refine ⟨?_, hΔr0'⟩
      rw [hΔr0, add_zero] at hdvdML
      have hdvdM : (M : ℤ) ∣ Δm := (mul_dvd_mul_iff_right (by omega : (L : ℤ) ≠ 0)).mp hdvdML
      have hΔm_cases : Δm = 0 ∨ Δm = -(M : ℤ) :=
        (emod_eq_zero_iff_of_bounds hM (by dsimp [Δm]; omega) (by dsimp [Δm]; omega)).mp
          (Int.dvd_iff_emod_eq_zero.mp hdvdM)
      dsimp [Δm] at hΔm_cases; omega
    · right
      have hΔrL' : (r₂.val : ℤ) - (r₁.val : ℤ) = τ - (L : ℤ) := by dsimp [Δr] at hΔrL; omega
      refine ⟨?_, hΔrL'⟩
      have hfactor : Δm * (L : ℤ) + Δr = (Δm - 1) * (L : ℤ) := by rw [hΔrL]; ring
      rw [hfactor] at hdvdML
      have hdvdM : (M : ℤ) ∣ (Δm - 1) :=
        (mul_dvd_mul_iff_right (by omega : (L : ℤ) ≠ 0)).mp hdvdML
      have hΔm_cases : Δm - 1 = 0 ∨ Δm - 1 = -(M : ℤ) :=
        (emod_eq_zero_iff_of_bounds hM (by dsimp [Δm]; omega) (by dsimp [Δm]; omega)).mp
          (Int.dvd_iff_emod_eq_zero.mp hdvdM)
      rw [hmodM]; dsimp [Δm] at hΔm_cases
      split_ifs with hlt <;> omega
  · intro hcases
    rw [← Int.dvd_iff_emod_eq_zero]
    rcases hcases with ⟨hm, hr⟩ | ⟨hm, hr⟩
    · have hΔr0 : Δr = 0 := by dsimp [Δr]; omega
      have hΔm0 : Δm = 0 := by dsimp [Δm]; omega
      rw [hΔr0, hΔm0, zero_mul, add_zero]; exact dvd_zero _
    · have hΔrL : Δr = -(L : ℤ) := by dsimp [Δr]; omega
      rw [hmodM] at hm
      split_ifs at hm with hlt
      · have hΔm1 : Δm = 1 := by dsimp [Δm]; omega
        rw [hΔrL, hΔm1, one_mul, add_neg_cancel]; exact dvd_zero _
      · have hΔmM : Δm = 1 - (M : ℤ) := by dsimp [Δm]; omega
        have hfactor : Δm * (L : ℤ) + Δr = ((M : ℤ) * (L : ℤ)) * (-1) := by
          rw [hΔrL, hΔmM]; ring
        rw [hfactor]; exact dvd_mul_right _ _

/-- For $0 \le \tau \le L$, the periodic cross-correlation of two block-concatenated sequences
$\mathrm{blockConcat}(A)$ and $\mathrm{blockConcat}(B)$ (each consisting of $M$ blocks of length
$L$) decomposes into the sum of intra-block aperiodic cross-correlations at shift $\tau$ plus the
sum of conjugated adjacent-block aperiodic cross-correlations at shift $L - \tau$. -/
theorem periodicCrossCorr_blockConcat {M L : ℕ} (A B : Fin M → Fin L → ℂ) {τ : ℤ}
    (hτ₀ : 0 ≤ τ) (hτL : τ ≤ (L : ℤ)) :
    periodicCrossCorr (blockConcat A) (blockConcat B) τ =
      (∑ m : Fin M, aperiodicCrossCorr (A m) (B m) τ) +
        ∑ m : Fin M,
          star (aperiodicCrossCorr
            (B ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
            (A m) ((L : ℤ) - τ)) := by
  simp only [star_aperiodicCrossCorr, neg_sub]
  rw [periodicCrossCorr_def, ← Equiv.sum_comp finProdFinEquiv]
  have hinner : ∀ p₁ : Fin M × Fin L,
      (∑ j : Fin (M * L),
        if ((j.val : ℤ) - ((finProdFinEquiv p₁).val : ℤ) - τ) % ((M * L : ℕ) : ℤ) = 0 then
          blockConcat A (finProdFinEquiv p₁) * star (blockConcat B j)
        else 0) =
      ∑ p₂ : Fin M × Fin L,
        if (((finProdFinEquiv p₂).val : ℤ) - ((finProdFinEquiv p₁).val : ℤ) - τ) %
            ((M * L : ℕ) : ℤ) = 0 then
          A p₁.1 p₁.2 * star (B p₂.1 p₂.2)
        else 0 := fun p₁ ↦ by
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    simp only [blockConcat_finProdFinEquiv]
  simp only [hinner, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite,
    InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  let m₁_next : Fin M := ⟨(m₁.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m₁.isLt)⟩
  have hsplit : ∀ m₂ : Fin M, ∀ r₂ : Fin L,
      (if (((finProdFinEquiv (m₂, r₂)).val : ℤ) - ((finProdFinEquiv (m₁, r₁)).val : ℤ) - τ) %
          ((M * L : ℕ) : ℤ) = 0 then
        A m₁ r₁ * star (B m₂ r₂)
      else 0) =
      (if m₂ = m₁ then
        (if (r₂.val : ℤ) - (r₁.val : ℤ) = τ then A m₁ r₁ * star (B m₂ r₂) else 0)
      else 0) +
      (if m₂ = m₁_next then
        (if (r₂.val : ℤ) - (r₁.val : ℤ) = τ - (L : ℤ) then A m₁ r₁ * star (B m₂ r₂) else 0)
      else 0) := by
    intro m₂ r₂
    have hiff := blockConcat_mod_cond_iff m₁ m₂ r₁ r₂ hτ₀ hτL
    have hr₁ := r₁.isLt
    by_cases h1 : m₂ = m₁ ∧ (r₂.val : ℤ) - (r₁.val : ℤ) = τ
    · have h0 := hiff.mpr (Or.inl h1)
      have h2r : (r₂.val : ℤ) - (r₁.val : ℤ) ≠ τ - (L : ℤ) := by have := h1.2; omega
      rw [ite_eq_left h0, ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_right h2r, ite_self, add_zero]
    · by_cases h2 : m₂ = m₁_next ∧ (r₂.val : ℤ) - (r₁.val : ℤ) = τ - (L : ℤ)
      · have h0 := hiff.mpr (Or.inr h2)
        have h1r : (r₂.val : ℤ) - (r₁.val : ℤ) ≠ τ := by have := h2.2; omega
        rw [ite_eq_left h0, ite_eq_right h1r, ite_self, zero_add, ite_eq_left h2.1,
          ite_eq_left h2.2]
      · have h0 : (((finProdFinEquiv (m₂, r₂)).val : ℤ) -
            ((finProdFinEquiv (m₁, r₁)).val : ℤ) - τ) % ((M * L : ℕ) : ℤ) ≠ 0 :=
          fun hc ↦ (hiff.mp hc).elim h1 h2
        rw [ite_eq_right h0]
        by_cases hm1 : m₂ = m₁
        · have hr1 : (r₂.val : ℤ) - (r₁.val : ℤ) ≠ τ := fun hr ↦ h1 ⟨hm1, hr⟩
          rw [ite_eq_left hm1, ite_eq_right hr1, zero_add]
          by_cases hm2 : m₂ = m₁_next
          · have hr2 : (r₂.val : ℤ) - (r₁.val : ℤ) ≠ τ - (L : ℤ) := fun hr ↦ h2 ⟨hm2, hr⟩
            rw [ite_eq_left hm2, ite_eq_right hr2]
          · rw [ite_eq_right hm2]
        · rw [ite_eq_right hm1, zero_add]
          by_cases hm2 : m₂ = m₁_next
          · have hr2 : (r₂.val : ℤ) - (r₁.val : ℤ) ≠ τ - (L : ℤ) := fun hr ↦ h2 ⟨hm2, hr⟩
            rw [ite_eq_left hm2, ite_eq_right hr2]
          · rw [ite_eq_right hm2]
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, m₁_next]

/-! ### Definition 2: Complete Complementary Codes and Equivalence with `InformationTheory.IsCCC` -/

/-- Definition 2: a collection $\mathbf{C} = \{\mathbf{C}_0, \dots, \mathbf{C}_{P-1}\}$ of $P$
codes of size $M \times L$ satisfying the ideal aperiodic auto- and cross-correlation conditions
for $|u| < L$. When $P = M$, this coincides with canonical `InformationTheory.IsCCC`. -/
def IsCompleteComplementaryCode {P M L : ℕ} (C : Fin P → Matrix (Fin M) (Fin L) ℂ) : Prop :=
  (∀ η : Fin P, Matrix.aperiodicCrossCorrSum (C η) (C η) 0 = (L : ℂ) * (M : ℂ)) ∧
    (∀ η : Fin P, ∀ u : ℤ, 0 < |u| → |u| < (L : ℤ) →
      Matrix.aperiodicCrossCorrSum (C η) (C η) u = 0) ∧
    (∀ η₁ η₂ : Fin P, η₁ ≠ η₂ → ∀ u : ℤ, |u| < (L : ℤ) →
      Matrix.aperiodicCrossCorrSum (C η₁) (C η₂) u = 0)

theorem isCompleteComplementaryCode_def {P M L : ℕ} (C : Fin P → Matrix (Fin M) (Fin L) ℂ) :
    IsCompleteComplementaryCode C =
      ((∀ η : Fin P, Matrix.aperiodicCrossCorrSum (C η) (C η) 0 = (L : ℂ) * (M : ℂ)) ∧
        (∀ η : Fin P, ∀ u : ℤ, 0 < |u| → |u| < (L : ℤ) →
          Matrix.aperiodicCrossCorrSum (C η) (C η) u = 0) ∧
        (∀ η₁ η₂ : Fin P, η₁ ≠ η₂ → ∀ u : ℤ, |u| < (L : ℤ) →
          Matrix.aperiodicCrossCorrSum (C η₁) (C η₂) u = 0)) := by
  rfl

@[simp, grind =]
theorem isCompleteComplementaryCode_iff {P M L : ℕ} (C : Fin P → Matrix (Fin M) (Fin L) ℂ) :
    IsCompleteComplementaryCode C ↔
      (∀ η : Fin P, Matrix.aperiodicCrossCorrSum (C η) (C η) 0 = (L : ℂ) * (M : ℂ)) ∧
        (∀ η : Fin P, ∀ u : ℤ, 0 < |u| → |u| < (L : ℤ) →
          Matrix.aperiodicCrossCorrSum (C η) (C η) u = 0) ∧
        (∀ η₁ η₂ : Fin P, η₁ ≠ η₂ → ∀ u : ℤ, |u| < (L : ℤ) →
          Matrix.aperiodicCrossCorrSum (C η₁) (C η₂) u = 0) := by
  rfl

/-- For square collections ($P = M$), Definition 2 (`IsCompleteComplementaryCode`) is equivalent to
the canonical `PaperLib` predicate `InformationTheory.IsCCC`. -/
theorem isCompleteComplementaryCode_iff_isCCC {P L : ℕ} (C : Fin P → Matrix (Fin P) (Fin L) ℂ) :
    IsCompleteComplementaryCode C ↔ InformationTheory.IsCCC C := by
  rw [isCompleteComplementaryCode_iff, InformationTheory.isCCC_iff]
  constructor
  · rintro ⟨h0, hauto, hcross⟩ k₁ k₂ τ
    by_cases hτL : (L : ℤ) ≤ |τ|
    · rw [Matrix.aperiodicCrossCorrSum_eq_zero_of_le (C k₁) (C k₂) hτL]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp only [abs_zero] at hτL
        have hL0 : L = 0 := by omega
        subst hL0; simp
      · rfl
    · push Not at hτL
      by_cases hk : k₁ = k₂
      · subst hk
        by_cases hτ0 : τ = 0
        · subst hτ0
          simp only [and_self, ↓reduceIte, h0 k₁]
          ring
        · simp only [hτ0, and_false, ↓reduceIte]
          exact hauto k₁ τ (abs_pos.mpr hτ0) hτL
      · simp only [hk, false_and, ↓reduceIte]
        exact hcross k₁ k₂ hk τ hτL
  · intro hC
    refine ⟨fun η ↦ ?_, fun η u hu0 _ ↦ ?_, fun η₁ η₂ hη u _ ↦ ?_⟩
    · have h := hC η η 0
      simp only [and_self, ↓reduceIte] at h
      rw [h]; ring
    · have hu : u ≠ 0 := fun h ↦ by simp [h] at hu0
      simpa [hu] using hC η η u
    · simpa [hη] using hC η₁ η₂ u

/-- Every constituent code of a complete complementary code is a canonical Golay complementary
family (`InformationTheory.GolayComplementary.IsGolayComplementaryFamily`). -/
theorem IsCompleteComplementaryCode.isGolayComplementaryFamily {P M L : ℕ}
    {C : Fin P → Matrix (Fin M) (Fin L) ℂ} (hC : IsCompleteComplementaryCode C) (η : Fin P) :
    InformationTheory.GolayComplementary.IsGolayComplementaryFamily (fun ν ↦ C η ν) := by
  rw [InformationTheory.GolayComplementary.isGolayComplementaryFamily_iff]
  intro τ hτ
  have hsum :
      (∑ ν : Fin M, aperiodicAutoCorr (C η ν) τ) =
        Matrix.aperiodicCrossCorrSum (C η) (C η) τ := by
    rw [aperiodicCrossCorrSum_eq_sum]
    simp only [InformationTheory.GolayComplementary.aperiodicAutoCorr_apply]
  rw [hsum]
  by_cases hτL : (L : ℤ) ≤ |τ|
  · exact Matrix.aperiodicCrossCorrSum_eq_zero_of_le (C η) (C η) hτL
  · exact hC.2.1 η τ (abs_pos.mpr hτ) (not_le.mp hτL)

/-! ### Definitions 3 & 4: $(K, Z, L)$-ZCZ and Multiple ZCZ Sequence Sets -/

/-- Definition 3: a family of $K$ sequences of length $L$ is a $(K, Z, L)$-zero correlation zone
(ZCZ) sequence set with ZCZ width $Z$ if each sequence has periodic auto-correlation $L$ at shift
$0$, zero periodic auto-correlation for $1 \le |u| \le Z$, and any two distinct sequences have zero
periodic cross-correlation for $0 \le |u| \le Z$. -/
def IsZCZSequenceSet {K L : ℕ} (Z : ℕ) (S : Fin K → Fin L → ℂ) : Prop :=
  (∀ i : Fin K, periodicCrossCorr (S i) (S i) 0 = (L : ℂ)) ∧
    (∀ i : Fin K, ∀ u : ℤ, 1 ≤ |u| → |u| ≤ (Z : ℤ) → periodicCrossCorr (S i) (S i) u = 0) ∧
    (∀ i j : Fin K, i ≠ j → ∀ u : ℤ, |u| ≤ (Z : ℤ) → periodicCrossCorr (S i) (S j) u = 0)

theorem isZCZSequenceSet_def {K L : ℕ} (Z : ℕ) (S : Fin K → Fin L → ℂ) :
    IsZCZSequenceSet Z S =
      ((∀ i : Fin K, periodicCrossCorr (S i) (S i) 0 = (L : ℂ)) ∧
        (∀ i : Fin K, ∀ u : ℤ, 1 ≤ |u| → |u| ≤ (Z : ℤ) → periodicCrossCorr (S i) (S i) u = 0) ∧
        (∀ i j : Fin K, i ≠ j → ∀ u : ℤ, |u| ≤ (Z : ℤ) →
          periodicCrossCorr (S i) (S j) u = 0)) := by
  rfl

@[simp, grind =]
theorem isZCZSequenceSet_iff {K L : ℕ} (Z : ℕ) (S : Fin K → Fin L → ℂ) :
    IsZCZSequenceSet Z S ↔
      (∀ i : Fin K, periodicCrossCorr (S i) (S i) 0 = (L : ℂ)) ∧
        (∀ i : Fin K, ∀ u : ℤ, 1 ≤ |u| → |u| ≤ (Z : ℤ) → periodicCrossCorr (S i) (S i) u = 0) ∧
        (∀ i j : Fin K, i ≠ j → ∀ u : ℤ, |u| ≤ (Z : ℤ) →
          periodicCrossCorr (S i) (S j) u = 0) := by
  rfl

/-- By conjugate symmetry of `periodicCrossCorr`, it suffices to check the $(K, Z, L)$-ZCZ
conditions for non-negative shifts $0 \le u \le Z$. -/
theorem IsZCZSequenceSet.of_nonneg {K L Z : ℕ} {S : Fin K → Fin L → ℂ}
    (h0 : ∀ i : Fin K, periodicCrossCorr (S i) (S i) 0 = (L : ℂ))
    (hauto : ∀ i : Fin K, ∀ u : ℤ, 1 ≤ u → u ≤ (Z : ℤ) → periodicCrossCorr (S i) (S i) u = 0)
    (hcross : ∀ i j : Fin K, i ≠ j → ∀ u : ℤ, 0 ≤ u → u ≤ (Z : ℤ) →
      periodicCrossCorr (S i) (S j) u = 0) :
    IsZCZSequenceSet Z S := by
  refine ⟨h0, ?_, ?_⟩
  · intro i u hu1 huZ
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu1 huZ; exact hauto i u hu1 huZ
    · rw [abs_of_nonpos hu0] at hu1 huZ
      rw [← neg_neg u, periodicCrossCorr_neg, hauto i (-u) hu1 huZ, star_zero]
  · intro i j hij u huZ
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at huZ; exact hcross i j hij u hu0 huZ
    · rw [abs_of_nonpos hu0] at huZ
      rw [← neg_neg u, periodicCrossCorr_neg, hcross j i hij.symm (-u) (by omega) huZ, star_zero]

/-- Monotonicity of the ZCZ property with respect to decreasing the ZCZ width $Z_1 \le Z_2$. -/
theorem IsZCZSequenceSet.mono {K L Z₁ Z₂ : ℕ} {S : Fin K → Fin L → ℂ}
    (hS : IsZCZSequenceSet Z₂ S) (hZ : Z₁ ≤ Z₂) :
    IsZCZSequenceSet Z₁ S := by
  refine ⟨hS.1, fun i u hu1 huZ₁ ↦ hS.2.1 i u hu1 (le_trans huZ₁ (Nat.cast_le.mpr hZ)),
    fun i j hij u huZ₁ ↦ hS.2.2 i j hij u (le_trans huZ₁ (Nat.cast_le.mpr hZ))⟩

/-- Every positive-length $(K, Z, L)$-ZCZ sequence set consists of $K$ pairwise distinct
sequences. -/
theorem IsZCZSequenceSet.injective {K L Z : ℕ} {S : Fin K → Fin L → ℂ}
    (hS : IsZCZSequenceSet Z S) (hL : 0 < L) :
    Function.Injective S := by
  intro i j hij
  by_contra hne
  have h1 := hS.1 i
  have h2 := hS.2.2 i j hne 0 (by simp)
  rw [hij] at h1
  rw [hij, h1] at h2
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)) h2

/-- Definition 4: a collection $\boldsymbol{\mathscr{Z}} = \{\boldsymbol{\mathscr{Z}}^0, \dots,
\boldsymbol{\mathscr{Z}}^{N-1}\}$ of $N$ sequence sets is a multiple ZCZ sequence set with
intra-set ZCZ width $Z$ and inter-set ZCCZ width $Z_c$ if each $\boldsymbol{\mathscr{Z}}^l$ is a
$(K, Z, L)$-ZCZ sequence set and the periodic cross-correlation between any two sequences from
distinct sets vanishes for all shifts $|u| \le Z_c$. -/
def IsMultipleZCZSequenceSet {N K L : ℕ} (Z Zc : ℕ) (S : Fin N → Fin K → Fin L → ℂ) : Prop :=
  (∀ l : Fin N, IsZCZSequenceSet Z (S l)) ∧
    (∀ l l' : Fin N, l ≠ l' → ∀ i j : Fin K, ∀ u : ℤ, |u| ≤ (Zc : ℤ) →
      periodicCrossCorr (S l i) (S l' j) u = 0)

theorem isMultipleZCZSequenceSet_def {N K L : ℕ} (Z Zc : ℕ) (S : Fin N → Fin K → Fin L → ℂ) :
    IsMultipleZCZSequenceSet Z Zc S =
      ((∀ l : Fin N, IsZCZSequenceSet Z (S l)) ∧
        (∀ l l' : Fin N, l ≠ l' → ∀ i j : Fin K, ∀ u : ℤ, |u| ≤ (Zc : ℤ) →
          periodicCrossCorr (S l i) (S l' j) u = 0)) := by
  rfl

@[simp, grind =]
theorem isMultipleZCZSequenceSet_iff {N K L : ℕ} (Z Zc : ℕ) (S : Fin N → Fin K → Fin L → ℂ) :
    IsMultipleZCZSequenceSet Z Zc S ↔
      (∀ l : Fin N, IsZCZSequenceSet Z (S l)) ∧
        (∀ l l' : Fin N, l ≠ l' → ∀ i j : Fin K, ∀ u : ℤ, |u| ≤ (Zc : ℤ) →
          periodicCrossCorr (S l i) (S l' j) u = 0) := by
  rfl

/-- By conjugate symmetry of `periodicCrossCorr`, it suffices to check inter-set ZCCZ for
non-negative shifts $0 \le u \le Z_c$. -/
theorem IsMultipleZCZSequenceSet.of_nonneg {N K L Z Zc : ℕ} {S : Fin N → Fin K → Fin L → ℂ}
    (hintra : ∀ l : Fin N, IsZCZSequenceSet Z (S l))
    (hinter : ∀ l l' : Fin N, l ≠ l' → ∀ i j : Fin K, ∀ u : ℤ, 0 ≤ u → u ≤ (Zc : ℤ) →
      periodicCrossCorr (S l i) (S l' j) u = 0) :
    IsMultipleZCZSequenceSet Z Zc S := by
  refine ⟨hintra, ?_⟩
  intro l l' hll' i j u huZc
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at huZc; exact hinter l l' hll' i j u hu0 huZc
  · rw [abs_of_nonpos hu0] at huZc
    rw [← neg_neg u, periodicCrossCorr_neg,
      hinter l' l hll'.symm j i (-u) (by omega) huZc, star_zero]

/-- The flattened union of $N$ sequence sets of size $K$ and length $L$ into a single sequence
set of size $N K$ and length $L$, indexed via `finProdFinEquiv.symm`. -/
def unionMultipleZCZ {N K L : ℕ} (S : Fin N → Fin K → Fin L → ℂ) : Fin (N * K) → Fin L → ℂ :=
  fun idx ↦ S (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

theorem unionMultipleZCZ_def {N K L : ℕ} (S : Fin N → Fin K → Fin L → ℂ) :
    unionMultipleZCZ S = fun idx ↦ S (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

@[simp, grind =]
theorem unionMultipleZCZ_apply {N K L : ℕ} (S : Fin N → Fin K → Fin L → ℂ) (idx : Fin (N * K)) :
    unionMultipleZCZ S idx = S (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

/-- If $\boldsymbol{\mathscr{Z}}$ is a multiple ZCZ sequence set consisting of $N$
$(K, Z, L)$-ZCZ sequence sets with inter-set ZCCZ width $Z_c \le Z$, then its flattened union is an
$(N K, Z_c, L)$-ZCZ sequence set. -/
theorem IsMultipleZCZSequenceSet.isZCZSequenceSet_union {N K L Z Zc : ℕ}
    {S : Fin N → Fin K → Fin L → ℂ} (hS : IsMultipleZCZSequenceSet Z Zc S) (hZc : Zc ≤ Z) :
    IsZCZSequenceSet Zc (unionMultipleZCZ S) := by
  refine ⟨fun idx ↦ (hS.1 (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2,
    fun idx u hu1 huZc ↦ (hS.1 (finProdFinEquiv.symm idx).1).2.1 (finProdFinEquiv.symm idx).2 u hu1
      (le_trans huZc (Nat.cast_le.mpr hZc)), ?_⟩
  intro idx₁ idx₂ hne u huZc
  let p₁ := finProdFinEquiv.symm idx₁
  let p₂ := finProdFinEquiv.symm idx₂
  have hpne : p₁ ≠ p₂ := fun h ↦ hne (finProdFinEquiv.symm.injective h)
  by_cases hl : p₁.1 = p₂.1
  · have hi : p₁.2 ≠ p₂.2 := fun h ↦ hpne (Prod.ext hl h)
    change periodicCrossCorr (S p₁.1 p₁.2) (S p₂.1 p₂.2) u = 0
    rw [← hl]
    exact (hS.1 p₁.1).2.2 p₁.2 p₂.2 hi u (le_trans huZc (Nat.cast_le.mpr hZc))
  · exact hS.2 p₁.1 p₂.1 hl p₁.2 p₂.2 u huZc

/-! ### Lemma 1: Tang–Fan–Matsufuji Performance Bound and Optimality Parameters -/

/-- The ZCZ performance parameter $\rho = \frac{K(Z + 1)}{L}$ for a $(K, Z, L)$-ZCZ sequence
set. -/
noncomputable def zczPerformanceParam (K Z L : ℕ) : ℝ :=
  (K : ℝ) * ((Z : ℝ) + 1) / (L : ℝ)

theorem zczPerformanceParam_def (K Z L : ℕ) :
    zczPerformanceParam K Z L = (K : ℝ) * ((Z : ℝ) + 1) / (L : ℝ) := by
  rfl

/-- The binary ZCZ performance parameter $\rho = \frac{2 K Z}{L}$ for a binary $(K, Z, L)$-ZCZ
sequence set. -/
noncomputable def binaryZCZPerformanceParam (K Z L : ℕ) : ℝ :=
  2 * (K : ℝ) * (Z : ℝ) / (L : ℝ)

theorem binaryZCZPerformanceParam_def (K Z L : ℕ) :
    binaryZCZPerformanceParam K Z L = 2 * (K : ℝ) * (Z : ℝ) / (L : ℝ) := by
  rfl

/-- Parameters $(K, Z, L)$ of a ZCZ sequence set are optimal if
$\rho = \frac{K(Z + 1)}{L} = 1$. -/
def IsOptimalZCZParams (K Z L : ℕ) : Prop :=
  zczPerformanceParam K Z L = 1

theorem isOptimalZCZParams_def (K Z L : ℕ) :
    IsOptimalZCZParams K Z L = (zczPerformanceParam K Z L = 1) := by
  rfl

@[simp, grind =]
theorem isOptimalZCZParams_iff (K Z L : ℕ) :
    IsOptimalZCZParams K Z L ↔ zczPerformanceParam K Z L = 1 := by
  rfl

/-- Parameters $(K, Z, L)$ of a ZCZ sequence set are near-optimal if
$\frac{K(Z + 2)}{L} = 1$. -/
def IsNearOptimalZCZParams (K Z L : ℕ) : Prop :=
  (K : ℝ) * ((Z : ℝ) + 2) / (L : ℝ) = 1

theorem isNearOptimalZCZParams_def (K Z L : ℕ) :
    IsNearOptimalZCZParams K Z L = ((K : ℝ) * ((Z : ℝ) + 2) / (L : ℝ) = 1) := by
  rfl

@[simp, grind =]
theorem isNearOptimalZCZParams_iff (K Z L : ℕ) :
    IsNearOptimalZCZParams K Z L ↔ (K : ℝ) * ((Z : ℝ) + 2) / (L : ℝ) = 1 := by
  rfl

/-- Parameters $(K, Z, L)$ of a binary ZCZ sequence set are binary-optimal if
$\frac{2 K Z}{L} = 1$. -/
def IsBinaryOptimalZCZParams (K Z L : ℕ) : Prop :=
  binaryZCZPerformanceParam K Z L = 1

theorem isBinaryOptimalZCZParams_def (K Z L : ℕ) :
    IsBinaryOptimalZCZParams K Z L = (binaryZCZPerformanceParam K Z L = 1) := by
  rfl

@[simp, grind =]
theorem isBinaryOptimalZCZParams_iff (K Z L : ℕ) :
    IsBinaryOptimalZCZParams K Z L ↔ binaryZCZPerformanceParam K Z L = 1 := by
  rfl

/-- Parameters $(K, Z, L)$ of a binary ZCZ sequence set are binary near-optimal if
$\frac{2 K (Z + 1)}{L} = 1$. -/
def IsBinaryNearOptimalZCZParams (K Z L : ℕ) : Prop :=
  2 * (K : ℝ) * ((Z : ℝ) + 1) / (L : ℝ) = 1

theorem isBinaryNearOptimalZCZParams_def (K Z L : ℕ) :
    IsBinaryNearOptimalZCZParams K Z L = (2 * (K : ℝ) * ((Z : ℝ) + 1) / (L : ℝ) = 1) := by
  rfl

@[simp, grind =]
theorem isBinaryNearOptimalZCZParams_iff (K Z L : ℕ) :
    IsBinaryNearOptimalZCZParams K Z L ↔ 2 * (K : ℝ) * ((Z : ℝ) + 1) / (L : ℝ) = 1 := by
  rfl

private lemma sum_cyclicShift_mul_star {L : ℕ} [NeZero L] (a₁ a₂ : Fin L → ℂ) (s s' : ℤ) :
    (∑ n : Fin L, a₁ (n.cyclicShift s) * star (a₂ (n.cyclicShift s'))) =
      periodicCrossCorr a₁ a₂ (s' - s) := by
  rw [periodicCrossCorr_eq_sum_cyclicShift]
  conv_rhs => rw [← Equiv.sum_comp (PaperLib.Fin.cyclicShiftEquiv s)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [PaperLib.Fin.cyclicShiftEquiv_apply, ← PaperLib.Fin.cyclicShift_add, add_sub_cancel]

/-- Lemma 1 (`\label{def4}`, Tang–Fan–Matsufuji bound): for a $(K, Z, L)$-ZCZ sequence set with
$L > 0$, the set size $K$, ZCZ width $Z$, and sequence length $L$ satisfy $K(Z + 1) \le L$. -/
theorem IsZCZSequenceSet.card_mul_width_add_one_le {K L Z : ℕ} {S : Fin K → Fin L → ℂ}
    (hS : IsZCZSequenceSet Z S) (hL : 0 < L) :
    K * (Z + 1) ≤ L := by
  have : NeZero L := ⟨Nat.ne_of_gt hL⟩
  let v : (Fin K × Fin (Z + 1)) → (Fin L → ℂ) :=
    fun α n ↦ S α.1 (n.cyclicShift (α.2.val : ℤ))
  have horth : ∀ α β : Fin K × Fin (Z + 1),
      (∑ n : Fin L, v α n * star (v β n)) = if α = β then (L : ℂ) else 0 := by
    intro α β
    change (∑ n : Fin L, S α.1 (n.cyclicShift (α.2.val : ℤ)) *
      star (S β.1 (n.cyclicShift (β.2.val : ℤ)))) = _
    rw [sum_cyclicShift_mul_star]
    have hα := α.2.isLt; have hβ := β.2.isLt
    have habs : |((β.2.val : ℤ) - (α.2.val : ℤ))| ≤ (Z : ℤ) := by rw [abs_le]; omega
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte, sub_self, hS.1 α.1]
    · simp only [hαβ, ↓reduceIte]
      by_cases h1 : α.1 = β.1
      · have h2 : α.2 ≠ β.2 := fun h ↦ hαβ (Prod.ext h1 h)
        have h2val : α.2.val ≠ β.2.val := fun h ↦ h2 (Fin.ext h)
        have habs1 : 1 ≤ |((β.2.val : ℤ) - (α.2.val : ℤ))| := by
          rcases lt_or_gt_of_ne h2val with hlt | hgt <;>
            [rw [abs_of_nonneg (by omega)]; rw [abs_of_nonpos (by omega)]] <;> omega
        rw [← h1]; exact hS.2.1 α.1 _ habs1 habs
      · exact hS.2.2 α.1 β.1 h1 _ habs
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg β
    have h0 : (∑ n : Fin L, (∑ α : Fin K × Fin (Z + 1), g α • v α) n * star (v β n)) = 0 := by
      rw [hg]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have hcalc : (∑ n : Fin L, (∑ α : Fin K × Fin (Z + 1), g α • v α) n * star (v β n)) =
        g β * (L : ℂ) := by
      calc
        (∑ n : Fin L, (∑ α : Fin K × Fin (Z + 1), g α • v α) n * star (v β n))
          = ∑ n : Fin L, ∑ α : Fin K × Fin (Z + 1), g α * (v α n * star (v β n)) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
        _ = ∑ α : Fin K × Fin (Z + 1), g α * (∑ n : Fin L, v α n * star (v β n)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
        _ = g β * (L : ℂ) := by
            simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcalc] at h0
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
    exact (mul_eq_zero.mp h0).resolve_right hLne
  have hcard := hlin.fintype_card_le_finrank
  simpa [Fintype.card_prod, Fintype.card_fin, Module.finrank_pi] using hcard

/-- Lemma 1: for any $(K, Z, L)$-ZCZ sequence set with $L > 0$, the performance
parameter satisfies $\rho = \frac{K(Z + 1)}{L} \le 1$. -/
theorem IsZCZSequenceSet.zczPerformanceParam_le_one {K L Z : ℕ} {S : Fin K → Fin L → ℂ}
    (hS : IsZCZSequenceSet Z S) (hL : 0 < L) :
    zczPerformanceParam K Z L ≤ 1 := by
  rw [zczPerformanceParam_def, div_le_one (Nat.cast_pos.mpr hL)]
  exact_mod_cast hS.card_mul_width_add_one_le hL

end Papers.arxiv_2301_02144
