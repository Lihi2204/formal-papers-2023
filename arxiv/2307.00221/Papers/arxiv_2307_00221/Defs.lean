module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.InformationTheory.Coding.DNACode.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DNA Alphabet, Biochemical Constraints, and TC-Dominance Foundations

This module formalizes Section II-A (`\label{sec_pre}`, lines 102–134) and the Section III
TC-dominance foundations (`\label{sec-3}`, lines 158–165) from
`main.tex` using standard Lean axioms, built on the canonical DNA
coding definitions (`InformationTheory.Coding.Nucleotide`, `compl`, `dnaRevCompl`, `isGC`,
`gcContent`, `HomopolymerFreeAbove`, `SatisfiesHomopolymerConstraint`, `dnaCodeRate`) from
`PaperLib.InformationTheory.Coding.DNACode.Basic`:

1. **DNA alphabet, Watson--Crick complement, reverse-complement, and $m$-SSA**:
   `DNABase`, `dnaFin4Equiv`, `dnaZMod4Equiv`, `wcComplement`, `subword`, `reverseComplement`,
   `IsSSA`, `isSSA_iff_forall_eq`, `not_isSSA_zero`, `IsSSACode`, `gcWeight`, `binWeight`,
   `codeRate`, and `codeRate_eq_two_mul_dnaCodeRate`.
2. **GC-balanced and binary-balanced constraints (Definition 1)**:
   `IsGCGloballyBalanced`, `partitionSegment`, `IsGCPartitionBalanced`, `IsGCLocallyBalanced`,
   binary analogues, and the implications `IsGCLocallyBalanced.isGCPartitionBalanced`,
   `IsGCPartitionBalanced.isGCGloballyBalanced`, and `IsGCLocallyBalanced.isGCGloballyBalanced`.
3. **Homopolymer run-length limit (Definition 2)**:
   `IsRunLengthLimited`, `isRunLengthLimited_iff_not_exists_const_succ`,
   `isRunLengthLimited_iff_forall_hasMaxRun`, `isRunLengthLimited_iff_homopolymerFreeAbove`,
   `IsRunLengthLimitedCode`, and `isRunLengthLimitedCode_iff_satisfiesHomopolymerConstraint`.
4. **TC-$m$-dominant and $0$-$m$-dominant sequences and Lemma 1**:
   `isTCBase`, `tcWeight`, `zeroWeight`, `IsTCDominant`, `IsZeroDominant`, `tcDominantSet`,
   `zeroDominantSet`, `IsTCDominant.isSSA`, `isSSACode_tcDominantSet`, and
   `isSSA_of_isTCDominant_odd`.

## Main declarations

* `Papers.arxiv_2307_00221.DNABase`, `Papers.arxiv_2307_00221.wcComplement`,
  `Papers.arxiv_2307_00221.subword`, `Papers.arxiv_2307_00221.reverseComplement`
* `Papers.arxiv_2307_00221.IsSSA`, `Papers.arxiv_2307_00221.isSSA_iff_forall_eq`,
  `Papers.arxiv_2307_00221.not_isSSA_zero`, `Papers.arxiv_2307_00221.IsSSACode`,
  `Papers.arxiv_2307_00221.gcWeight`, `Papers.arxiv_2307_00221.binWeight`,
  `Papers.arxiv_2307_00221.codeRate`, `Papers.arxiv_2307_00221.codeRate_eq_two_mul_dnaCodeRate`
* `Papers.arxiv_2307_00221.IsGCGloballyBalanced`,
  `Papers.arxiv_2307_00221.IsGCPartitionBalanced`,
  `Papers.arxiv_2307_00221.IsGCLocallyBalanced`,
  `Papers.arxiv_2307_00221.IsGCLocallyBalanced.isGCPartitionBalanced`,
  `Papers.arxiv_2307_00221.IsGCPartitionBalanced.isGCGloballyBalanced`,
  `Papers.arxiv_2307_00221.IsGCLocallyBalanced.isGCGloballyBalanced`
* `Papers.arxiv_2307_00221.IsRunLengthLimited`,
  `Papers.arxiv_2307_00221.isRunLengthLimited_iff_forall_hasMaxRun`,
  `Papers.arxiv_2307_00221.isRunLengthLimited_iff_homopolymerFreeAbove`,
  `Papers.arxiv_2307_00221.IsRunLengthLimitedCode`,
  `Papers.arxiv_2307_00221.isRunLengthLimitedCode_iff_satisfiesHomopolymerConstraint`
* `Papers.arxiv_2307_00221.IsTCDominant`, `Papers.arxiv_2307_00221.IsZeroDominant`,
  `Papers.arxiv_2307_00221.IsTCDominant.isSSA`,
  `Papers.arxiv_2307_00221.isSSACode_tcDominantSet`,
  `Papers.arxiv_2307_00221.isSSA_of_isTCDominant_odd`

## Source correspondence

* Section I & Section II-A (`\label{sec_pre}`, lines 74–134): `DNABase`, `wcComplement`,
  `reverseComplement`, `IsSSA`, `isSSA_iff_forall_eq`, `gcWeight`, `codeRate`,
  `codeRate_eq_two_mul_dnaCodeRate`, Definition 1 (`IsGCGloballyBalanced`,
  `IsGCPartitionBalanced`, `IsGCLocallyBalanced`, and binary analogues), line 120 implications,
  and Definition 2 (`IsRunLengthLimited`, `isRunLengthLimited_iff_homopolymerFreeAbove`,
  `IsRunLengthLimitedCode`, `isRunLengthLimitedCode_iff_satisfiesHomopolymerConstraint`).
* Section III (`\label{sec-3}`, lines 158–165): `tcWeight`, `zeroWeight`, `IsTCDominant`,
  `IsZeroDominant`, `tcDominantSet`, `zeroDominantSet`, and Lemma 1 (`\label{TC-dominant}`,
  `IsTCDominant.isSSA`, `isSSACode_tcDominantSet`, `isSSA_of_isTCDominant_odd`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00221

open scoped List
open InformationTheory.Coding

/-! ### DNA Alphabet, Watson--Crick Complement, Reverse-Complement, and $m$-SSA -/

/-- The four-nucleotide DNA alphabet $\Sigma_{\mathrm{DNA}} = \{\mathrm{A}, \mathrm{T},
\mathrm{C}, \mathrm{G}\}$, identified with `InformationTheory.Coding.Nucleotide`. -/
abbrev DNABase : Type := InformationTheory.Coding.Nucleotide

/-- Explicit universe finset of `DNABase`. -/
theorem univ_dnaBase : (Finset.univ : Finset DNABase) = {.A, .C, .T, .G} := by
  ext b
  cases b <;> decide

theorem card_dnaBase : Fintype.card DNABase = 4 := Nucleotide.card_eq

/-- Explicit finite sum over all four DNA nucleotides. -/
theorem sum_dnaBase {M : Type*} [AddCommMonoid M] (f : DNABase → M) :
    (∑ b : DNABase, f b) = f .A + f .T + f .C + f .G := by
  rw [univ_dnaBase, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

/-- The quaternary encoding $\mathrm{A} \mapsto 0, \mathrm{T} \mapsto 1, \mathrm{C} \mapsto 2,
\mathrm{G} \mapsto 3$ in $\mathrm{Fin}\,4$. -/
def dnaToFin4 : DNABase → Fin 4
  | .A => 0 | .T => 1 | .C => 2 | .G => 3

@[simp, grind =] theorem dnaToFin4_A : dnaToFin4 .A = 0 := by rfl
@[simp, grind =] theorem dnaToFin4_T : dnaToFin4 .T = 1 := by rfl
@[simp, grind =] theorem dnaToFin4_C : dnaToFin4 .C = 2 := by rfl
@[simp, grind =] theorem dnaToFin4_G : dnaToFin4 .G = 3 := by rfl

/-- The inverse map $\mathrm{Fin}\,4 \to \Sigma_{\mathrm{DNA}}$ sending $0 \mapsto \mathrm{A},
1 \mapsto \mathrm{T}, 2 \mapsto \mathrm{C}, 3 \mapsto \mathrm{G}$. -/
def fin4ToDNA : Fin 4 → DNABase
  | ⟨0, _⟩ => .A | ⟨1, _⟩ => .T | ⟨2, _⟩ => .C | ⟨3, _⟩ => .G

@[simp, grind =] theorem fin4ToDNA_zero : fin4ToDNA 0 = .A := by rfl
@[simp, grind =] theorem fin4ToDNA_one : fin4ToDNA 1 = .T := by rfl
@[simp, grind =] theorem fin4ToDNA_two : fin4ToDNA 2 = .C := by rfl
@[simp, grind =] theorem fin4ToDNA_three : fin4ToDNA 3 = .G := by rfl

@[simp, grind =] theorem fin4ToDNA_dnaToFin4 (b : DNABase) : fin4ToDNA (dnaToFin4 b) = b := by
  cases b <;> rfl

@[simp, grind =] theorem dnaToFin4_fin4ToDNA (i : Fin 4) : dnaToFin4 (fin4ToDNA i) = i := by
  fin_cases i <;> rfl

/-- Canonical equivalence $\Sigma_{\mathrm{DNA}} \simeq \mathrm{Fin}\,4$ matching
$\mathrm{A} \mapsto 0, \mathrm{T} \mapsto 1, \mathrm{C} \mapsto 2, \mathrm{G} \mapsto 3$. -/
def dnaFin4Equiv : DNABase ≃ Fin 4 where
  toFun := dnaToFin4
  invFun := fin4ToDNA
  left_inv := fin4ToDNA_dnaToFin4
  right_inv := dnaToFin4_fin4ToDNA

@[simp, grind =] theorem dnaFin4Equiv_apply (b : DNABase) :
    dnaFin4Equiv b = dnaToFin4 b := by rfl

@[simp, grind =] theorem dnaFin4Equiv_symm_apply (i : Fin 4) :
    dnaFin4Equiv.symm i = fin4ToDNA i := by rfl

/-- Canonical equivalence $\Sigma_{\mathrm{DNA}} \simeq \mathbb{Z}_4$ matching
$\mathrm{A} \mapsto 0, \mathrm{T} \mapsto 1, \mathrm{C} \mapsto 2, \mathrm{G} \mapsto 3$. -/
def dnaZMod4Equiv : DNABase ≃ ZMod 4 := dnaFin4Equiv

@[simp, grind =] theorem dnaZMod4Equiv_A : dnaZMod4Equiv .A = 0 := by rfl
@[simp, grind =] theorem dnaZMod4Equiv_T : dnaZMod4Equiv .T = 1 := by rfl
@[simp, grind =] theorem dnaZMod4Equiv_C : dnaZMod4Equiv .C = 2 := by rfl
@[simp, grind =] theorem dnaZMod4Equiv_G : dnaZMod4Equiv .G = 3 := by rfl

theorem dnaZMod4Equiv_apply (b : DNABase) :
    dnaZMod4Equiv b = ((dnaToFin4 b).val : ZMod 4) := by
  cases b <;> rfl

@[simp, grind =] theorem dnaZMod4Equiv_symm_apply (i : ZMod 4) :
    dnaZMod4Equiv.symm i = fin4ToDNA ⟨i.val, i.val_lt⟩ := by
  fin_cases i <;> rfl

/-- The Watson--Crick complement on $\Sigma_{\mathrm{DNA}}$:
$\overline{\mathrm{A}} = \mathrm{T}$, $\overline{\mathrm{T}} = \mathrm{A}$,
$\overline{\mathrm{C}} = \mathrm{G}$, $\overline{\mathrm{G}} = \mathrm{C}$. -/
abbrev wcComplement : DNABase → DNABase := Nucleotide.compl

theorem wcComplement_A : wcComplement .A = .T := by rfl
theorem wcComplement_T : wcComplement .T = .A := by rfl
theorem wcComplement_C : wcComplement .C = .G := by rfl
theorem wcComplement_G : wcComplement .G = .C := by rfl

/-- The Watson--Crick complement is an involution. -/
theorem wcComplement_wcComplement (b : DNABase) :
    wcComplement (wcComplement b) = b := Nucleotide.compl_compl b

theorem wcComplement_involutive : Function.Involutive wcComplement := wcComplement_wcComplement

/-- No nucleotide is equal to its own Watson--Crick complement. -/
theorem wcComplement_ne_self (b : DNABase) : wcComplement b ≠ b := by cases b <;> decide

/-- The Watson--Crick complement as a self-equivalence of $\Sigma_{\mathrm{DNA}}$. -/
def wcComplementEquiv : DNABase ≃ DNABase := wcComplement_involutive.toPerm

@[simp, grind =] theorem wcComplementEquiv_apply (b : DNABase) :
    wcComplementEquiv b = wcComplement b := by rfl

@[simp, grind =] theorem wcComplementEquiv_symm_apply (b : DNABase) :
    wcComplementEquiv.symm b = wcComplement b := by rfl

/-- The contiguous subsequence (window) of length $k$ starting at offset $i$ in a word
$x : \mathrm{Fin}\,n \to \alpha$, given $i + k \le n$. -/
def subword {n : ℕ} {α : Type*} (x : Fin n → α) (i k : ℕ) (h : i + k ≤ n) : Fin k → α :=
  fun j ↦ x ⟨i + j.val, by omega⟩

theorem subword_def {n : ℕ} {α : Type*} (x : Fin n → α) (i k : ℕ) (h : i + k ≤ n) :
    subword x i k h = fun j ↦ x ⟨i + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem subword_apply {n : ℕ} {α : Type*} (x : Fin n → α) (i k : ℕ)
    (h : i + k ≤ n) (j : Fin k) : subword x i k h j = x ⟨i + j.val, by omega⟩ := by rfl

/-- Extracting a contiguous subword from a contiguous subword shifts the starting offset additively.
-/
@[simp, grind =] theorem subword_subword {n : ℕ} {α : Type*} (x : Fin n → α) (i k : ℕ)
    (h : i + k ≤ n) (i' k' : ℕ) (h' : i' + k' ≤ k) :
    subword (subword x i k h) i' k' h' = subword x (i + i') k' (by omega) := by
  funext j
  simp only [subword_apply]
  exact congrArg x (Fin.ext (by dsimp; omega))

/-- The reverse-complement $\mathrm{RC}(\mathbf{x}) = (\overline{x_n}, \dots, \overline{x_1})$ of a
DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$. -/
abbrev reverseComplement {n : ℕ} (x : Fin n → DNABase) : Fin n → DNABase :=
  dnaRevCompl x

theorem reverseComplement_def {n : ℕ} (x : Fin n → DNABase) :
    reverseComplement x = fun i ↦ wcComplement (x i.rev) := by rfl

theorem reverseComplement_apply {n : ℕ} (x : Fin n → DNABase) (i : Fin n) :
    reverseComplement x i = wcComplement (x i.rev) := by rfl

/-- Sequence reverse-complement is an involution on $\Sigma_{\mathrm{DNA}}^n$. -/
theorem reverseComplement_reverseComplement {n : ℕ} (x : Fin n → DNABase) :
    reverseComplement (reverseComplement x) = x := dnaRevCompl_dnaRevCompl x

theorem reverseComplement_involutive (n : ℕ) : Function.Involutive (@reverseComplement n) :=
  reverseComplement_reverseComplement

/-- Sequence reverse-complement as a self-equivalence of $\Sigma_{\mathrm{DNA}}^n$. -/
def reverseComplementEquiv (n : ℕ) : (Fin n → DNABase) ≃ (Fin n → DNABase) :=
  (reverseComplement_involutive n).toPerm

@[simp, grind =] theorem reverseComplementEquiv_apply {n : ℕ} (x : Fin n → DNABase) :
    reverseComplementEquiv n x = reverseComplement x := by rfl

@[simp, grind =] theorem reverseComplementEquiv_symm_apply {n : ℕ} (x : Fin n → DNABase) :
    (reverseComplementEquiv n).symm x = reverseComplement x := by rfl

/-- A contiguous subword of the reverse-complement is the reverse-complement of the reflected
contiguous subword. -/
theorem subword_reverseComplement {n : ℕ} (x : Fin n → DNABase) (i k : ℕ) (h : i + k ≤ n) :
    subword (reverseComplement x) i k h =
      reverseComplement (subword x (n - (i + k)) k (by omega)) := by
  funext j
  simp only [subword_apply, reverseComplement_apply, Fin.rev]
  exact congrArg (fun idx ↦ wcComplement (x idx)) (Fin.ext (by dsimp; omega))

/-- A DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$ satisfies the *$m$-secondary structure
avoidance ($m$-SSA)* property if it contains no two non-overlapping contiguous subsequences
$\mathbf{y}$ and $\mathbf{y}'$ of length $k \ge m$ with $\mathbf{y} = \mathrm{RC}(\mathbf{y}')$.
-/
def IsSSA {n : ℕ} (m : ℕ) (x : Fin n → DNABase) : Prop :=
  ∀ (k : ℕ) (_hk : m ≤ k) (i j : ℕ) (hi : i + k ≤ n) (hj : j + k ≤ n),
    (i + k ≤ j ∨ j + k ≤ i) →
    subword x i k hi ≠ reverseComplement (subword x j k hj)

theorem isSSA_def {n : ℕ} (m : ℕ) (x : Fin n → DNABase) :
    IsSSA m x ↔
      ∀ (k : ℕ) (_hk : m ≤ k) (i j : ℕ) (hi : i + k ≤ n) (hj : j + k ≤ n),
        (i + k ≤ j ∨ j + k ≤ i) →
        subword x i k hi ≠ reverseComplement (subword x j k hj) := by rfl

/-- Equivalence between the $\ge m$ formulation and the exact-length $m$ formulation of $m$-SSA:
two non-overlapping contiguous subwords of length $k \ge m$ are reverse-complements of each other
if and only if their corresponding length-$m$ subwords are non-overlapping reverse-complements. -/
theorem isSSA_iff_forall_eq {n : ℕ} (m : ℕ) (x : Fin n → DNABase) :
    IsSSA m x ↔
      ∀ (i j : ℕ) (hi : i + m ≤ n) (hj : j + m ≤ n),
        (i + m ≤ j ∨ j + m ≤ i) →
        subword x i m hi ≠ reverseComplement (subword x j m hj) := by
  rw [isSSA_def]
  refine ⟨fun h i j hi hj hdisj ↦ h m le_rfl i j hi hj hdisj,
    fun h k hk i j hi hj hdisj heq ↦ ?_⟩
  have him : i + m ≤ n := by omega
  have hjm : (j + (k - m)) + m ≤ n := by omega
  have hdisj_m : i + m ≤ j + (k - m) ∨ (j + (k - m)) + m ≤ i := by
    rcases hdisj with hij | hji <;> [left; right] <;> omega
  refine h i (j + (k - m)) him hjm hdisj_m (funext fun r ↦ ?_)
  have hr := congrFun heq ⟨r.val, by omega⟩
  simp only [subword_apply, reverseComplement_apply, Fin.rev] at hr ⊢
  exact hr.trans (congrArg (fun idx ↦ wcComplement (x idx)) (Fin.ext (by dsimp; omega)))

/-- Monotonicity of $m$-SSA in the stem length threshold $m$. -/
theorem IsSSA.mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x : Fin n → DNABase} (h : IsSSA m₁ x) :
    IsSSA m₂ x :=
  fun k hk i j hi hj hdisj ↦ h k (hm.trans hk) i j hi hj hdisj

/-- No DNA sequence satisfies `0`-SSA, because empty subwords at offset `0` are non-overlapping
and coincide with their own reverse-complement. -/
theorem not_isSSA_zero {n : ℕ} (x : Fin n → DNABase) : ¬ IsSSA 0 x := by
  intro h
  refine h 0 le_rfl 0 0 (Nat.zero_le n) (Nat.zero_le n) (Or.inl le_rfl) ?_
  funext j
  exact Fin.elim0 j

/-- A DNA code $\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^n$ is an *$m$-SSA code* if every
codeword $\mathbf{x} \in \mathcal{C}$ is $m$-SSA. -/
def IsSSACode {n : ℕ} (m : ℕ) (C : Set (Fin n → DNABase)) : Prop :=
  ∀ x ∈ C, IsSSA m x

theorem isSSACode_def {n : ℕ} (m : ℕ) (C : Set (Fin n → DNABase)) :
    IsSSACode m C ↔ ∀ x ∈ C, IsSSA m x := by rfl

/-- Boolean indicator of whether a DNA nucleotide is $\mathrm{G}$ or $\mathrm{C}$. -/
abbrev isGCBase : DNABase → Bool := Nucleotide.isGC

theorem isGCBase_A : isGCBase .A = false := by rfl
theorem isGCBase_T : isGCBase .T = false := by rfl
theorem isGCBase_C : isGCBase .C = true := by rfl
theorem isGCBase_G : isGCBase .G = true := by rfl

theorem isGCBase_wcComplement (b : DNABase) :
    isGCBase (wcComplement b) = isGCBase b := Nucleotide.isGC_compl b

/-- The GC weight $\mathrm{wt}_{\mathrm{GC}}(\mathbf{x}) = |\{i \in [n] : x_i \in \{\mathrm{G},
\mathrm{C}\}\}|$ of a DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$. -/
abbrev gcWeight {n : ℕ} (x : Fin n → DNABase) : ℕ := gcContent x

theorem gcWeight_def {n : ℕ} (x : Fin n → DNABase) :
    gcWeight x = (Finset.univ.filter (fun i : Fin n ↦ isGCBase (x i) = true)).card := by rfl

theorem gcWeight_eq_sum {n : ℕ} (x : Fin n → DNABase) :
    gcWeight x = ∑ i : Fin n, if isGCBase (x i) = true then 1 else 0 := by
  rw [gcWeight_def, Finset.card_filter]

theorem gcWeight_le (n : ℕ) (x : Fin n → DNABase) : gcWeight x ≤ n := gcContent_le x

/-- The Hamming weight $|\{i \in [n] : z_i = 1\}|$ of a binary sequence
$\mathbf{z} \in \mathbb{Z}_2^n$. -/
def binWeight {n : ℕ} (z : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ z i = 1)).card

theorem binWeight_def {n : ℕ} (z : Fin n → ZMod 2) :
    binWeight z = (Finset.univ.filter (fun i : Fin n ↦ z i = 1)).card := by rfl

theorem binWeight_eq_sum {n : ℕ} (z : Fin n → ZMod 2) :
    binWeight z = ∑ i : Fin n, if z i = 1 then 1 else 0 := by
  rw [binWeight_def, Finset.card_filter]

theorem binWeight_le (n : ℕ) (z : Fin n → ZMod 2) : binWeight z ≤ n := by
  simpa [binWeight_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ z i = 1)

/-- The code rate $\frac{\log_2 |\mathcal{C}|}{n}$ (in bits per nucleotide) of a finite DNA code
$\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^n$. -/
noncomputable def codeRate (n : ℕ) (C : Finset (Fin n → DNABase)) : ℝ :=
  Real.logb 2 (C.card : ℝ) / (n : ℝ)

theorem codeRate_def (n : ℕ) (C : Finset (Fin n → DNABase)) :
    codeRate n C = Real.logb 2 (C.card : ℝ) / (n : ℝ) := by rfl

/-- The binary code rate $\log_2 |\mathcal{C}| / n$ equals twice the quaternary DNA code rate
`dnaCodeRate`. -/
theorem codeRate_eq_two_mul_dnaCodeRate (n : ℕ) (C : Finset (Fin n → DNABase)) :
    codeRate n C = 2 * dnaCodeRate (C : Set (Fin n → DNABase)) := by
  rw [codeRate_def, dnaCodeRate_def, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [Real.logb, Real.logb, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast
  rw [← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]

/-! ### GC-Balanced and Binary-Balanced Sequences and Codes (Definition 1) -/

/-- A DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$ is *GC-$\varepsilon$-globally
balanced* if $|\mathrm{wt}_{\mathrm{GC}}(\mathbf{x}) / n - 0.5| \le \varepsilon$. -/
def IsGCGloballyBalanced {n : ℕ} (ε : ℝ) (x : Fin n → DNABase) : Prop :=
  |(gcWeight x : ℝ) / (n : ℝ) - 0.5| ≤ ε

theorem isGCGloballyBalanced_def {n : ℕ} (ε : ℝ) (x : Fin n → DNABase) :
    IsGCGloballyBalanced ε x ↔ |(gcWeight x : ℝ) / (n : ℝ) - 0.5| ≤ ε := by rfl

/-- Extract the $i$-th contiguous partition segment $\mathbf{x}^{(i)}$ of length $s$ from
$\mathbf{x} : \mathrm{Fin}\,n \to \alpha$ when $s \mid n$ and $i \in \mathrm{Fin}\,(n / s)$. -/
def partitionSegment {n s : ℕ} {α : Type*} (x : Fin n → α) (i : Fin (n / s)) (hs : s ∣ n) :
    Fin s → α :=
  have hbound : i.val * s + s ≤ n := by
    calc i.val * s + s = (i.val + 1) * s := by ring
      _ ≤ (n / s) * s := Nat.mul_le_mul_right s i.isLt
      _ = n := Nat.div_mul_cancel hs
  subword x (i.val * s) s hbound

theorem partitionSegment_def {n s : ℕ} {α : Type*} (x : Fin n → α) (i : Fin (n / s))
    (hs : s ∣ n) :
    partitionSegment x i hs =
      subword x (i.val * s) s (by
        have h1 : (i.val + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s i.isLt
        rw [Nat.div_mul_cancel hs] at h1
        linarith) := by rfl

@[simp, grind =] theorem partitionSegment_apply {n s : ℕ} {α : Type*} (x : Fin n → α)
    (i : Fin (n / s)) (hs : s ∣ n) (j : Fin s) :
    partitionSegment x i hs j =
      x ⟨i.val * s + j.val, by
        have h1 : (i.val + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s i.isLt
        rw [Nat.div_mul_cancel hs] at h1
        have hj := j.isLt
        linarith⟩ := by rfl

/-- A DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$ is *GC-$(s, \varepsilon)$-partition
balanced* if $0 < s$, $s \mid n$, and every segment $\mathbf{x}^{(i)}$ ($i \in \mathrm{Fin}\,(n /
s)$) is GC-$\varepsilon$-globally balanced. -/
def IsGCPartitionBalanced {n : ℕ} (s : ℕ) (ε : ℝ) (x : Fin n → DNABase) : Prop :=
  0 < s ∧ s ∣ n ∧
    ∀ (hs : s ∣ n) (i : Fin (n / s)), IsGCGloballyBalanced ε (partitionSegment x i hs)

theorem isGCPartitionBalanced_def {n : ℕ} (s : ℕ) (ε : ℝ) (x : Fin n → DNABase) :
    IsGCPartitionBalanced s ε x ↔
      0 < s ∧ s ∣ n ∧
        ∀ (hs : s ∣ n) (i : Fin (n / s)),
          IsGCGloballyBalanced ε (partitionSegment x i hs) := by rfl

/-- A DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$ is *GC-$(s, \varepsilon)$-locally
balanced* if $0 < s \le n$ and every contiguous subsequence of length $s$ is
GC-$\varepsilon$-globally balanced. -/
def IsGCLocallyBalanced {n : ℕ} (s : ℕ) (ε : ℝ) (x : Fin n → DNABase) : Prop :=
  0 < s ∧ s ≤ n ∧ ∀ (i : ℕ) (hi : i + s ≤ n), IsGCGloballyBalanced ε (subword x i s hi)

theorem isGCLocallyBalanced_def {n : ℕ} (s : ℕ) (ε : ℝ) (x : Fin n → DNABase) :
    IsGCLocallyBalanced s ε x ↔
      0 < s ∧ s ≤ n ∧
        ∀ (i : ℕ) (hi : i + s ≤ n), IsGCGloballyBalanced ε (subword x i s hi) := by rfl

/-- Code-level predicate for GC-$\varepsilon$-globally balanced DNA codes. -/
def IsGCGloballyBalancedCode {n : ℕ} (ε : ℝ) (C : Set (Fin n → DNABase)) : Prop :=
  ∀ x ∈ C, IsGCGloballyBalanced ε x

theorem isGCGloballyBalancedCode_def {n : ℕ} (ε : ℝ) (C : Set (Fin n → DNABase)) :
    IsGCGloballyBalancedCode ε C ↔ ∀ x ∈ C, IsGCGloballyBalanced ε x := by rfl

/-- Code-level predicate for GC-$(s, \varepsilon)$-partition balanced DNA codes. -/
def IsGCPartitionBalancedCode {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → DNABase)) : Prop :=
  ∀ x ∈ C, IsGCPartitionBalanced s ε x

theorem isGCPartitionBalancedCode_def {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → DNABase)) :
    IsGCPartitionBalancedCode s ε C ↔ ∀ x ∈ C, IsGCPartitionBalanced s ε x := by rfl

/-- Code-level predicate for GC-$(s, \varepsilon)$-locally balanced DNA codes. -/
def IsGCLocallyBalancedCode {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → DNABase)) : Prop :=
  ∀ x ∈ C, IsGCLocallyBalanced s ε x

theorem isGCLocallyBalancedCode_def {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → DNABase)) :
    IsGCLocallyBalancedCode s ε C ↔ ∀ x ∈ C, IsGCLocallyBalanced s ε x := by rfl

/-- A binary sequence $\mathbf{z} \in \mathbb{Z}_2^n$ is *$\varepsilon$-globally balanced* if
$|\mathrm{wt}(\mathbf{z}) / n - 0.5| \le \varepsilon$. -/
def IsBinGloballyBalanced {n : ℕ} (ε : ℝ) (z : Fin n → ZMod 2) : Prop :=
  |(binWeight z : ℝ) / (n : ℝ) - 0.5| ≤ ε

theorem isBinGloballyBalanced_def {n : ℕ} (ε : ℝ) (z : Fin n → ZMod 2) :
    IsBinGloballyBalanced ε z ↔ |(binWeight z : ℝ) / (n : ℝ) - 0.5| ≤ ε := by rfl

/-- A binary sequence $\mathbf{z} \in \mathbb{Z}_2^n$ is *$(s, \varepsilon)$-partition balanced*
if $0 < s$, $s \mid n$, and every segment $\mathbf{z}^{(i)}$ ($i \in \mathrm{Fin}\,(n / s)$) is
$\varepsilon$-globally balanced. -/
def IsBinPartitionBalanced {n : ℕ} (s : ℕ) (ε : ℝ) (z : Fin n → ZMod 2) : Prop :=
  0 < s ∧ s ∣ n ∧
    ∀ (hs : s ∣ n) (i : Fin (n / s)), IsBinGloballyBalanced ε (partitionSegment z i hs)

theorem isBinPartitionBalanced_def {n : ℕ} (s : ℕ) (ε : ℝ) (z : Fin n → ZMod 2) :
    IsBinPartitionBalanced s ε z ↔
      0 < s ∧ s ∣ n ∧
        ∀ (hs : s ∣ n) (i : Fin (n / s)),
          IsBinGloballyBalanced ε (partitionSegment z i hs) := by rfl

/-- A binary sequence $\mathbf{z} \in \mathbb{Z}_2^n$ is *$(s, \varepsilon)$-locally balanced* if
$0 < s \le n$ and every contiguous subsequence of length $s$ is $\varepsilon$-globally balanced. -/
def IsBinLocallyBalanced {n : ℕ} (s : ℕ) (ε : ℝ) (z : Fin n → ZMod 2) : Prop :=
  0 < s ∧ s ≤ n ∧ ∀ (i : ℕ) (hi : i + s ≤ n), IsBinGloballyBalanced ε (subword z i s hi)

theorem isBinLocallyBalanced_def {n : ℕ} (s : ℕ) (ε : ℝ) (z : Fin n → ZMod 2) :
    IsBinLocallyBalanced s ε z ↔
      0 < s ∧ s ≤ n ∧
        ∀ (i : ℕ) (hi : i + s ≤ n), IsBinGloballyBalanced ε (subword z i s hi) := by rfl

/-- Code-level predicate for $\varepsilon$-globally balanced binary codes. -/
def IsBinGloballyBalancedCode {n : ℕ} (ε : ℝ) (C : Set (Fin n → ZMod 2)) : Prop :=
  ∀ z ∈ C, IsBinGloballyBalanced ε z

theorem isBinGloballyBalancedCode_def {n : ℕ} (ε : ℝ) (C : Set (Fin n → ZMod 2)) :
    IsBinGloballyBalancedCode ε C ↔ ∀ z ∈ C, IsBinGloballyBalanced ε z := by rfl

/-- Code-level predicate for $(s, \varepsilon)$-partition balanced binary codes. -/
def IsBinPartitionBalancedCode {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → ZMod 2)) : Prop :=
  ∀ z ∈ C, IsBinPartitionBalanced s ε z

theorem isBinPartitionBalancedCode_def {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → ZMod 2)) :
    IsBinPartitionBalancedCode s ε C ↔ ∀ z ∈ C, IsBinPartitionBalanced s ε z := by rfl

/-- Code-level predicate for $(s, \varepsilon)$-locally balanced binary codes. -/
def IsBinLocallyBalancedCode {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → ZMod 2)) : Prop :=
  ∀ z ∈ C, IsBinLocallyBalanced s ε z

theorem isBinLocallyBalancedCode_def {n : ℕ} (s : ℕ) (ε : ℝ) (C : Set (Fin n → ZMod 2)) :
    IsBinLocallyBalancedCode s ε C ↔ ∀ z ∈ C, IsBinLocallyBalanced s ε z := by rfl

private lemma sum_partitionSegment_eq {n s : ℕ} {α : Type*} (x : Fin n → α) (f : α → ℕ)
    (hs : s ∣ n) :
    (∑ i : Fin (n / s), ∑ j : Fin s, f (partitionSegment x i hs j)) = ∑ k : Fin n, f (x k) := by
  rw [← Fintype.sum_prod_type']
  let e : Fin (n / s) × Fin s ≃ Fin n :=
    finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hs))
  refine Fintype.sum_equiv e (fun p ↦ f (partitionSegment x p.1 hs p.2)) (fun k ↦ f (x k))
    (fun p ↦ ?_)
  simp only [e, Equiv.trans_apply, finCongr_apply, finProdFinEquiv, Equiv.coe_fn_mk,
    partitionSegment_apply]
  exact congrArg (fun idx ↦ f (x idx)) (Fin.ext (by dsimp; ring))

/-- The GC weight of $\mathbf{x}$ is the sum of the GC weights of its $n / s$ partition segments.
-/
theorem sum_gcWeight_partitionSegment {n s : ℕ} (x : Fin n → DNABase) (hs : s ∣ n) :
    (∑ i : Fin (n / s), gcWeight (partitionSegment x i hs)) = gcWeight x := by
  simp_rw [gcWeight_eq_sum]
  exact sum_partitionSegment_eq x (fun b ↦ if isGCBase b = true then 1 else 0) hs

/-- The binary Hamming weight of $\mathbf{z}$ is the sum of the weights of its $n / s$ partition
segments. -/
theorem sum_binWeight_partitionSegment {n s : ℕ} (z : Fin n → ZMod 2) (hs : s ∣ n) :
    (∑ i : Fin (n / s), binWeight (partitionSegment z i hs)) = binWeight z := by
  simp_rw [binWeight_eq_sum]
  exact sum_partitionSegment_eq z (fun b ↦ if b = 1 then 1 else 0) hs

private lemma abs_sum_div_sub_half_le {m s n : ℕ} {ε : ℝ} (w : Fin m → ℕ)
    (hn : 0 < n) (hs_pos : 0 < s) (hms : m * s = n)
    (hseg : ∀ i : Fin m, |(w i : ℝ) / (s : ℝ) - 0.5| ≤ ε) :
    |((∑ i : Fin m, w i : ℕ) : ℝ) / (n : ℝ) - 0.5| ≤ ε := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hns : (m : ℝ) * (s : ℝ) = (n : ℝ) := by exact_mod_cast hms
  have hseg_bound : ∀ i : Fin m, |(w i : ℝ) - 0.5 * (s : ℝ)| ≤ ε * (s : ℝ) := fun i ↦ by
    have h1 : |(w i : ℝ) - 0.5 * (s : ℝ)| = |((w i : ℝ) / (s : ℝ) - 0.5) * (s : ℝ)| := by
      congr 1; rw [sub_mul, div_mul_cancel₀ _ hs_real.ne']
    rw [h1, abs_mul, abs_of_pos hs_real]
    exact mul_le_mul_of_nonneg_right (hseg i) hs_real.le
  have hrewrite : ((∑ i : Fin m, w i : ℕ) : ℝ) / (n : ℝ) - 0.5 =
      (∑ i : Fin m, ((w i : ℝ) - 0.5 * (s : ℝ))) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sum]
    rw [show (m : ℝ) * (0.5 * (s : ℝ)) = 0.5 * ((m : ℝ) * (s : ℝ)) by ring,
      hns, sub_div, mul_div_cancel_right₀ _ hn_real.ne']
  rw [hrewrite, abs_div, abs_of_pos hn_real, div_le_iff₀ hn_real]
  calc |∑ i : Fin m, ((w i : ℝ) - 0.5 * (s : ℝ))|
    _ ≤ ∑ i : Fin m, |(w i : ℝ) - 0.5 * (s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (ε * (s : ℝ)) := Finset.sum_le_sum fun i _ ↦ hseg_bound i
    _ = ε * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (m : ℝ) * (ε * (s : ℝ)) = ε * ((m : ℝ) * (s : ℝ)) := by ring
          _ = ε * (n : ℝ) := by rw [hns]

/-- When $s \mid n$, every GC-$(s, \varepsilon)$-locally balanced sequence is
GC-$(s, \varepsilon)$-partition balanced. -/
theorem IsGCLocallyBalanced.isGCPartitionBalanced {n s : ℕ} {ε : ℝ} {x : Fin n → DNABase}
    (hs : s ∣ n) (h : IsGCLocallyBalanced s ε x) : IsGCPartitionBalanced s ε x := by
  rw [isGCLocallyBalanced_def] at h
  rw [isGCPartitionBalanced_def]
  exact ⟨h.1, hs, fun _ i ↦ by rw [partitionSegment_def]; exact h.2.2 (i.val * s) _⟩

/-- Every GC-$(s, \varepsilon)$-partition balanced sequence of positive length $n$ is
GC-$\varepsilon$-globally balanced. -/
theorem IsGCPartitionBalanced.isGCGloballyBalanced {n s : ℕ} {ε : ℝ} {x : Fin n → DNABase}
    (hn : 0 < n) (h : IsGCPartitionBalanced s ε x) : IsGCGloballyBalanced ε x := by
  rw [isGCPartitionBalanced_def] at h
  obtain ⟨hs_pos, hs, hseg⟩ := h
  rw [isGCGloballyBalanced_def, ← sum_gcWeight_partitionSegment x hs]
  exact abs_sum_div_sub_half_le (fun i ↦ gcWeight (partitionSegment x i hs)) hn hs_pos
    (Nat.div_mul_cancel hs) (hseg hs)

/-- When $s \mid n$, every GC-$(s, \varepsilon)$-locally balanced sequence is
GC-$\varepsilon$-globally balanced. -/
theorem IsGCLocallyBalanced.isGCGloballyBalanced {n s : ℕ} {ε : ℝ} {x : Fin n → DNABase}
    (hs : s ∣ n) (h : IsGCLocallyBalanced s ε x) : IsGCGloballyBalanced ε x :=
  (h.isGCPartitionBalanced hs).isGCGloballyBalanced (Nat.lt_of_lt_of_le h.1 h.2.1)

/-- When $s \mid n$, every $(s, \varepsilon)$-locally balanced binary sequence is
$(s, \varepsilon)$-partition balanced. -/
theorem IsBinLocallyBalanced.isBinPartitionBalanced {n s : ℕ} {ε : ℝ} {z : Fin n → ZMod 2}
    (hs : s ∣ n) (h : IsBinLocallyBalanced s ε z) : IsBinPartitionBalanced s ε z := by
  rw [isBinLocallyBalanced_def] at h
  rw [isBinPartitionBalanced_def]
  exact ⟨h.1, hs, fun _ i ↦ by rw [partitionSegment_def]; exact h.2.2 (i.val * s) _⟩

/-- Every $(s, \varepsilon)$-partition balanced binary sequence of positive length $n$ is
$\varepsilon$-globally balanced. -/
theorem IsBinPartitionBalanced.isBinGloballyBalanced {n s : ℕ} {ε : ℝ} {z : Fin n → ZMod 2}
    (hn : 0 < n) (h : IsBinPartitionBalanced s ε z) : IsBinGloballyBalanced ε z := by
  rw [isBinPartitionBalanced_def] at h
  obtain ⟨hs_pos, hs, hseg⟩ := h
  rw [isBinGloballyBalanced_def, ← sum_binWeight_partitionSegment z hs]
  exact abs_sum_div_sub_half_le (fun i ↦ binWeight (partitionSegment z i hs)) hn hs_pos
    (Nat.div_mul_cancel hs) (hseg hs)

/-- When $s \mid n$, every $(s, \varepsilon)$-locally balanced binary sequence is
$\varepsilon$-globally balanced. -/
theorem IsBinLocallyBalanced.isBinGloballyBalanced {n s : ℕ} {ε : ℝ} {z : Fin n → ZMod 2}
    (hs : s ∣ n) (h : IsBinLocallyBalanced s ε z) : IsBinGloballyBalanced ε z :=
  (h.isBinPartitionBalanced hs).isBinGloballyBalanced (Nat.lt_of_lt_of_le h.1 h.2.1)

/-! ### Homopolymer Run-Length Limit (Definition 2) -/

/-- A sequence $\mathbf{x} : \mathrm{Fin}\,n \to \alpha$ is *$\ell$-run-length limited* if every
contiguous constant window in $\mathbf{x}$ has length at most $\ell$. -/
def IsRunLengthLimited {n : ℕ} {α : Type*} (ℓ : ℕ) (x : Fin n → α) : Prop :=
  ∀ (i k : ℕ) (hi : i + k ≤ n),
    (∀ a b : Fin k, x ⟨i + a.val, by omega⟩ = x ⟨i + b.val, by omega⟩) → k ≤ ℓ

theorem isRunLengthLimited_def {n : ℕ} {α : Type*} (ℓ : ℕ) (x : Fin n → α) :
    IsRunLengthLimited ℓ x ↔
      ∀ (i k : ℕ) (hi : i + k ≤ n),
        (∀ a b : Fin k, x ⟨i + a.val, by omega⟩ = x ⟨i + b.val, by omega⟩) → k ≤ ℓ := by rfl

/-- A sequence is $\ell$-run-length limited if and only if it contains no constant contiguous
window of length $\ell + 1$. -/
theorem isRunLengthLimited_iff_not_exists_const_succ {n : ℕ} {α : Type*} (ℓ : ℕ)
    (x : Fin n → α) :
    IsRunLengthLimited ℓ x ↔
      ∀ (i : ℕ) (hi : i + (ℓ + 1) ≤ n),
        ¬ (∀ a b : Fin (ℓ + 1), x ⟨i + a.val, by omega⟩ = x ⟨i + b.val, by omega⟩) := by
  rw [isRunLengthLimited_def]
  refine ⟨fun h i hi hconst ↦ by have := h i (ℓ + 1) hi hconst; omega,
    fun h i k hi hconst ↦ ?_⟩
  by_contra hgt
  exact h i (by omega) (fun a b ↦ hconst ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)

private lemma le_leadingRun_iff {α : Type*} [DecidableEq α] (a : α) (ω : List α) (k : ℕ) :
    k ≤ List.leadingRun a ω ↔
      ∃ hk : k ≤ ω.length, ∀ j : Fin k, ω[j.val]'(by omega) = a := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    cases ω with
    | nil => simp
    | cons b ω =>
      simp only [List.leadingRun_cons, List.length_cons]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, Nat.add_le_add_iff_right, ih]
        refine ⟨fun ⟨hk, hj⟩ ↦ ⟨by omega, fun j ↦ ?_⟩,
          fun ⟨hk, hj⟩ ↦ ⟨by omega, fun j' ↦ hj j'.succ⟩⟩
        cases j using Fin.cases with
        | zero => rfl
        | succ j' => exact hj j'
      · simp only [hba, ↓reduceIte]
        exact ⟨by omega, fun ⟨_, hj⟩ ↦ False.elim (hba (hj ⟨0, Nat.zero_lt_succ k⟩))⟩

private lemma longestRun_le_iff_forall_drop {α : Type*} [DecidableEq α] (a : α) (ω : List α)
    (ℓ : ℕ) :
    List.longestRun a ω ≤ ℓ ↔ ∀ i : ℕ, List.leadingRun a (ω.drop i) ≤ ℓ := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    simp only [List.longestRun_cons, max_le_iff, ih]
    refine ⟨fun ⟨h0, hrest⟩ i ↦ ?_, fun h ↦ ⟨h 0, fun i' ↦ by simpa using h (i' + 1)⟩⟩
    cases i with
    | zero => exact h0
    | succ i' => simpa using hrest i'

/-- Equivalence of `IsRunLengthLimited` with `List.HasMaxRun` on `List.ofFn x` for all alphabet
symbols $a \in \alpha$. -/
theorem isRunLengthLimited_iff_forall_hasMaxRun {n : ℕ} {α : Type*} [DecidableEq α] (ℓ : ℕ)
    (x : Fin n → α) :
    IsRunLengthLimited ℓ x ↔ ∀ a : α, List.HasMaxRun a ℓ (List.ofFn x) := by
  rw [isRunLengthLimited_def]
  simp only [List.hasMaxRun_def, longestRun_le_iff_forall_drop]
  constructor
  · intro h a i
    obtain ⟨hk, hj⟩ := (le_leadingRun_iff a ((List.ofFn x).drop i) _).mp le_rfl
    have hk' : List.leadingRun a ((List.ofFn x).drop i) ≤ n - i := by
      simpa [List.length_drop, List.length_ofFn] using hk
    by_cases hpos : 0 < List.leadingRun a ((List.ofFn x).drop i)
    · refine h i (List.leadingRun a ((List.ofFn x).drop i)) (by omega) (fun u v ↦ ?_)
      have hu := hj u; have hv := hj v
      rw [List.getElem_drop, List.getElem_ofFn] at hu hv
      exact hu.trans hv.symm
    · omega
  · intro h i k hi hconst
    by_cases hk0 : k = 0
    · omega
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      let a : α := x ⟨i, by omega⟩
      have hle : k ≤ List.leadingRun a ((List.ofFn x).drop i) := by
        rw [le_leadingRun_iff]
        refine ⟨by simp [List.length_drop, List.length_ofFn]; omega, fun j ↦ ?_⟩
        rw [List.getElem_drop, List.getElem_ofFn]
        simpa [a] using hconst j ⟨0, hk_pos⟩
      exact hle.trans (h a i)

/-- A DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$ is $\ell$-run-length limited if and
only if it satisfies `HomopolymerFreeAbove x ℓ`. -/
theorem isRunLengthLimited_iff_homopolymerFreeAbove {n ℓ : ℕ} (x : Fin n → DNABase) :
    IsRunLengthLimited ℓ x ↔ HomopolymerFreeAbove x ℓ := by
  rw [isRunLengthLimited_iff_not_exists_const_succ,
    homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ, hasHomopolymerRun_iff]
  constructor
  · intro h ⟨b, s, hs, hconst⟩
    exact h s.1 hs fun u v ↦ (hconst u).trans (hconst v).symm
  · intro h i hi hconst
    refine h ⟨x ⟨i, by omega⟩, ⟨i, by omega⟩, hi, fun j ↦ ?_⟩
    exact hconst j ⟨0, Nat.zero_lt_succ ℓ⟩

/-- A code $\mathcal{C} \subseteq \alpha^n$ is *$\ell$-run-length limited* if every codeword in
$\mathcal{C}$ is $\ell$-run-length limited. -/
def IsRunLengthLimitedCode {n : ℕ} {α : Type*} (ℓ : ℕ) (C : Set (Fin n → α)) : Prop :=
  ∀ x ∈ C, IsRunLengthLimited ℓ x

theorem isRunLengthLimitedCode_def {n : ℕ} {α : Type*} (ℓ : ℕ) (C : Set (Fin n → α)) :
    IsRunLengthLimitedCode ℓ C ↔ ∀ x ∈ C, IsRunLengthLimited ℓ x := by rfl

/-- A DNA code $\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^n$ is $\ell$-run-length limited if and
only if it satisfies `SatisfiesHomopolymerConstraint C ℓ`. -/
theorem isRunLengthLimitedCode_iff_satisfiesHomopolymerConstraint {n ℓ : ℕ}
    (C : Set (Fin n → DNABase)) :
    IsRunLengthLimitedCode ℓ C ↔ SatisfiesHomopolymerConstraint C ℓ := by
  rw [isRunLengthLimitedCode_def, satisfiesHomopolymerConstraint_iff]
  exact forall₂_congr fun x _ ↦ isRunLengthLimited_iff_homopolymerFreeAbove x

/-! ### Section III Foundations: TC-$m$-Dominant and $0$-$m$-Dominant Sequences -/

/-- Boolean indicator of whether a DNA nucleotide is $\mathrm{T}$ or $\mathrm{C}$. -/
def isTCBase : DNABase → Bool
  | .T | .C => true
  | .A | .G => false

@[simp, grind =] theorem isTCBase_A : isTCBase .A = false := by rfl
@[simp, grind =] theorem isTCBase_T : isTCBase .T = true := by rfl
@[simp, grind =] theorem isTCBase_C : isTCBase .C = true := by rfl
@[simp, grind =] theorem isTCBase_G : isTCBase .G = false := by rfl

/-- Watson--Crick complementation negates `isTCBase`. -/
@[simp, grind =] theorem isTCBase_wcComplement (b : DNABase) :
    isTCBase (wcComplement b) = !isTCBase b := by cases b <;> rfl

/-- The TC weight $|\{i \in [n] : x_i \in \{\mathrm{T}, \mathrm{C}\}\}|$ of a DNA sequence
$\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$. -/
def tcWeight {n : ℕ} (x : Fin n → DNABase) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ isTCBase (x i) = true)).card

theorem tcWeight_def {n : ℕ} (x : Fin n → DNABase) :
    tcWeight x = (Finset.univ.filter (fun i : Fin n ↦ isTCBase (x i) = true)).card := by rfl

theorem tcWeight_eq_sum {n : ℕ} (x : Fin n → DNABase) :
    tcWeight x = ∑ i : Fin n, if isTCBase (x i) = true then 1 else 0 := by
  rw [tcWeight_def, Finset.card_filter]

theorem tcWeight_le (n : ℕ) (x : Fin n → DNABase) : tcWeight x ≤ n := by
  simpa [tcWeight_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ isTCBase (x i) = true)

/-- The TC weights of $\mathrm{RC}(\mathbf{x})$ and $\mathbf{x}$ sum to the sequence length $n$.
-/
theorem tcWeight_reverseComplement_add_tcWeight {n : ℕ} (x : Fin n → DNABase) :
    tcWeight (reverseComplement x) + tcWeight x = n := by
  rw [tcWeight_eq_sum, tcWeight_eq_sum]
  have hrev :
      (∑ i : Fin n, if isTCBase (reverseComplement x i) = true then 1 else 0) =
      ∑ i : Fin n, if isTCBase (x i) = false then 1 else 0 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.revPerm]
  rw [hrev, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n,
      (if isTCBase (x i) = false then 1 else 0) +
        (if isTCBase (x i) = true then 1 else 0) = 1 :=
    fun i ↦ by cases isTCBase (x i) <;> rfl
  simp [h1]

/-- The zero weight $|\{i \in [n] : x_i = 0\}|$ of a binary sequence
$\mathbf{x} \in \mathbb{Z}_2^n$. -/
def zeroWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ x i = 0)).card

theorem zeroWeight_def {n : ℕ} (x : Fin n → ZMod 2) :
    zeroWeight x = (Finset.univ.filter (fun i : Fin n ↦ x i = 0)).card := by rfl

theorem zeroWeight_eq_sum {n : ℕ} (x : Fin n → ZMod 2) :
    zeroWeight x = ∑ i : Fin n, if x i = 0 then 1 else 0 := by
  rw [zeroWeight_def, Finset.card_filter]

theorem zeroWeight_le (n : ℕ) (x : Fin n → ZMod 2) : zeroWeight x ≤ n := by
  simpa [zeroWeight_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ x i = 0)

/-- A DNA sequence $\mathbf{x} \in \Sigma_{\mathrm{DNA}}^n$ is *TC-$m$-dominant* if for every
contiguous subsequence of length $m$, the number of occurrences of $\mathrm{T}$ and $\mathrm{C}$
is strictly larger than $m / 2$. -/
def IsTCDominant {n : ℕ} (m : ℕ) (x : Fin n → DNABase) : Prop :=
  ∀ (i : ℕ) (hi : i + m ≤ n), (m : ℝ) / 2 < (tcWeight (subword x i m hi) : ℝ)

theorem isTCDominant_def {n : ℕ} (m : ℕ) (x : Fin n → DNABase) :
    IsTCDominant m x ↔
      ∀ (i : ℕ) (hi : i + m ≤ n), (m : ℝ) / 2 < (tcWeight (subword x i m hi) : ℝ) := by rfl

@[simp, grind =] theorem isTCDominant_iff_mul {n : ℕ} (m : ℕ) (x : Fin n → DNABase) :
    IsTCDominant m x ↔
      ∀ (i : ℕ) (hi : i + m ≤ n), m < 2 * tcWeight (subword x i m hi) := by
  simp only [isTCDominant_def]
  refine forall₂_congr fun i hi ↦ ?_
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hcast : ((2 * tcWeight (subword x i m hi) : ℕ) : ℝ) =
      (tcWeight (subword x i m hi) : ℝ) * 2 := by push_cast; ring
  rw [← hcast, Nat.cast_lt]

/-- A binary sequence $\mathbf{x} \in \mathbb{Z}_2^n$ is *$0$-$m$-dominant* if for every contiguous
subsequence of length $m$, the number of occurrences of $0$ is strictly larger than $m / 2$. -/
def IsZeroDominant {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) : Prop :=
  ∀ (i : ℕ) (hi : i + m ≤ n), (m : ℝ) / 2 < (zeroWeight (subword x i m hi) : ℝ)

theorem isZeroDominant_def {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    IsZeroDominant m x ↔
      ∀ (i : ℕ) (hi : i + m ≤ n), (m : ℝ) / 2 < (zeroWeight (subword x i m hi) : ℝ) := by rfl

@[simp, grind =] theorem isZeroDominant_iff_mul {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    IsZeroDominant m x ↔
      ∀ (i : ℕ) (hi : i + m ≤ n), m < 2 * zeroWeight (subword x i m hi) := by
  simp only [isZeroDominant_def]
  refine forall₂_congr fun i hi ↦ ?_
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hcast : ((2 * zeroWeight (subword x i m hi) : ℕ) : ℝ) =
      (zeroWeight (subword x i m hi) : ℝ) * 2 := by push_cast; ring
  rw [← hcast, Nat.cast_lt]

/-- The finite set $S_{\mathrm{TC}}(m, n) \subseteq \Sigma_{\mathrm{DNA}}^n$ of all
TC-$m$-dominant DNA sequences of length $n$. -/
noncomputable def tcDominantSet (m n : ℕ) : Finset (Fin n → DNABase) := by
  classical exact Finset.univ.filter (IsTCDominant m)

theorem tcDominantSet_def (m n : ℕ) :
    tcDominantSet m n =
      @Finset.filter (Fin n → DNABase) (IsTCDominant m) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =] theorem mem_tcDominantSet {m n : ℕ} {x : Fin n → DNABase} :
    x ∈ tcDominantSet m n ↔ IsTCDominant m x := by
  classical simp [tcDominantSet]

/-- The finite set $S_0(m, n) \subseteq \mathbb{Z}_2^n$ of all $0$-$m$-dominant binary sequences
of length $n$. -/
noncomputable def zeroDominantSet (m n : ℕ) : Finset (Fin n → ZMod 2) := by
  classical exact Finset.univ.filter (IsZeroDominant m)

theorem zeroDominantSet_def (m n : ℕ) :
    zeroDominantSet m n =
      @Finset.filter (Fin n → ZMod 2) (IsZeroDominant m) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =] theorem mem_zeroDominantSet {m n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ zeroDominantSet m n ↔ IsZeroDominant m x := by
  classical simp [zeroDominantSet]

/-- Every TC-$m$-dominant DNA sequence is an $m$-SSA sequence: any two length-$m$ subwords that
are reverse-complements of each other have TC weights summing to $m$, whereas TC-$m$-dominance
requires both TC weights to exceed $m / 2$. -/
theorem IsTCDominant.isSSA {n m : ℕ} {x : Fin n → DNABase} (h : IsTCDominant m x) :
    IsSSA m x := by
  rw [isSSA_iff_forall_eq]
  rw [isTCDominant_iff_mul] at h
  intro i j hi hj _ heq
  have hi_wt := h i hi
  have hj_wt := h j hj
  have hsum := tcWeight_reverseComplement_add_tcWeight (subword x j m hj)
  rw [← heq] at hsum
  omega

/-- For every $m > 0$, the code $S_{\mathrm{TC}}(m, n)$ of all TC-$m$-dominant DNA sequences of
length $n$ is a nonempty $m$-SSA code. -/
theorem isSSACode_tcDominantSet {n m : ℕ} (hm : 0 < m) :
    IsSSACode m (tcDominantSet m n : Set (Fin n → DNABase)) ∧
      (tcDominantSet m n).Nonempty := by
  refine ⟨fun _ hx ↦ (mem_tcDominantSet.mp hx).isSSA, ⟨fun _ ↦ .T, ?_⟩⟩
  rw [mem_tcDominantSet, isTCDominant_iff_mul]
  intro i hi
  have htc : tcWeight (subword (fun _ : Fin n ↦ Nucleotide.T) i m hi) = m := by
    rw [tcWeight_eq_sum]
    simp
  omega

/-- **Lemma 1**: when $m$ is odd, every TC-$m$-dominant DNA sequence is
$m$-SSA and $S_{\mathrm{TC}}(m, n)$ is a nonempty $m$-SSA code. -/
theorem isSSA_of_isTCDominant_odd (n m : ℕ) (hm : Odd m) :
    (∀ x : Fin n → DNABase, IsTCDominant m x → IsSSA m x) ∧
      IsSSACode m (tcDominantSet m n : Set (Fin n → DNABase)) ∧
      (tcDominantSet m n).Nonempty :=
  ⟨fun _ h ↦ h.isSSA, isSSACode_tcDominantSet hm.pos⟩

end Papers.arxiv_2307_00221
