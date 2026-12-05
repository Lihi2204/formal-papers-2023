module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel B. Shapiro, "Divisibility Properties
   of Integer Sequences", arXiv:2302.02243, https://arxiv.org/abs/2302.02243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Divisibility Properties of Integer Sequences

This module defines the fundamental predicates, generalized factorials, generalized binomial
("nomid") coefficients, row/column sequences, the binomid pyramid, divisor-product sequences,
GCD sequences, and ComboSum sequences from Daniel B. Shapiro's preprint
*Divisibility Properties for Integer Sequences* (`arXiv:2302.02243`), bridging directly to the
canonical `StrongDivisibility` carriers in `PaperLib.NumberTheory.StrongDivisibility.Basic`.

## Main declarations

* `Papers.arxiv_2302_02243.IsNeverZero`, `Papers.arxiv_2302_02243.IsNeverZeroUpTo`,
  `Papers.arxiv_2302_02243.IsNeverZeroQ`, `Papers.arxiv_2302_02243.IsNeverZeroUpToQ`:
  non-vanishing conditions on `1 ≤ n` (infinite and finite prefix versions).
* `Papers.arxiv_2302_02243.binomidFactorial`,
  `Papers.arxiv_2302_02243.binomidFactorialQ`, `Papers.arxiv_2302_02243.binomidCoeff`,
  `Papers.arxiv_2302_02243.binomidCoeffQ`, `Papers.arxiv_2302_02243.binomidInt`:
  $f$-factorials $\langle n \rangle_f! = \prod_{j=1}^n f_j$ (bridging to
  `StrongDivisibility.corial`) and rational/integer $f$-nomid coefficients $\binom{n}{k}_f$.
* `Papers.arxiv_2302_02243.IsBinomid`, `Papers.arxiv_2302_02243.IsBinomidUpTo`,
  `Papers.arxiv_2302_02243.IsIntBinomidQ`, `Papers.arxiv_2302_02243.IsIntBinomidUpToQ`:
  binomid sequence predicates and box-divisibility equivalence `isBinomid_iff_dvd`.
* `Papers.arxiv_2302_02243.rowSeq`, `Papers.arxiv_2302_02243.colSeq`,
  `Papers.arxiv_2302_02243.binomidPyramid`, `Papers.arxiv_2302_02243.IsBinomidAtLevel`,
  `Papers.arxiv_2302_02243.IsBinomidAtEveryLevel`:
  rows and columns of $\Delta(f)$ and the binomid pyramid $\mathbb{BP}(f)$.
* `Papers.arxiv_2302_02243.IsDivisorChain`, `Papers.arxiv_2302_02243.IsDivisible`,
  `Papers.arxiv_2302_02243.divProd`, `Papers.arxiv_2302_02243.IsDivisorProd`,
  `Papers.arxiv_2302_02243.IsGCDSeq`, `Papers.arxiv_2302_02243.IsComboSum`:
  structural sequence properties and bridge to `StrongDivisibility.IsStrongDivisibilitySeq`.

## Source correspondence

* `main.tex` (`arXiv:2302.02243`):
  * Definition  (`main.tex:186-198`) and finite-sequence extension
    (`main.tex:226-230`): `binomidFactorial`, `binomidCoeff`, `binomidFactorialQ`,
    `binomidCoeffQ`, symmetry, and boundary identities.
  * Definition  /  (`main.tex:211-216`): `IsBinomid`,
    `IsBinomidUpTo`, `isBinomid_iff_dvd`, `isBinomid_iff_factorial_dvd`.
  * Definition  (`main.tex:463-467`): `binomidPyramid`, `IsBinomidAtLevel`,
    `IsBinomidAtEveryLevel`.
  * Definition  (`main.tex:559-564`): `rowSeq`, `colSeq`.
  * Definition  (`main.tex:713-716`): `divProd`, `IsDivisorProd`.
  * Definition  (`main.tex:751-758`): `IsDivisible`.
  * Definition  (`main.tex:1038-1045`): `IsGCDSeq`.
  * Definition  (`main.tex:1091-1097`): `IsComboSum`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for Section 4 results.
-/

public section

namespace Papers.arxiv_2302_02243

open Finset

/-! ### Strong divisibility sequences and generalized factorials -/

namespace StrongDivisibility

/-- Generalized factorial $\prod_{j=0}^{n-1} f(j + 1)$ of an integer sequence `f`. -/
@[expose] def corial (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∏ j ∈ Finset.range n, f (j + 1)

/-- Unfolding equality for `corial`. -/
theorem corial_def (f : ℕ → ℤ) (n : ℕ) :
    corial f n = ∏ j ∈ Finset.range n, f (j + 1) := rfl

/-- Base case `corial f 0 = 1`. -/
@[simp, grind =] theorem corial_zero (f : ℕ → ℤ) : corial f 0 = 1 := by
  simp [corial]

/-- Step recurrence `corial f (n + 1) = corial f n * f (n + 1)`. -/
@[simp, grind =] theorem corial_succ (f : ℕ → ℤ) (n : ℕ) :
    corial f (n + 1) = corial f n * f (n + 1) := by
  simp [corial, Finset.prod_range_succ]

/-- Integer-division generalized binomial coefficient associated to `f`. -/
@[expose] def cnomial (f : ℕ → ℤ) (n k : ℕ) : ℤ :=
  if k ≤ n then corial f n / (corial f k * corial f (n - k)) else 0

/-- Evaluation of `cnomial f n k` when `k ≤ n`. -/
theorem cnomial_of_le {f : ℕ → ℤ} {n k : ℕ} (hk : k ≤ n) :
    cnomial f n k = corial f n / (corial f k * corial f (n - k)) := by
  simp [cnomial, hk]

/-- Strong divisibility predicate for integer sequences on `n ≥ 1`. -/
@[expose] def IsStrongDivisibilitySeq (f : ℕ → ℤ) : Prop :=
  (∀ n, 1 ≤ n → f n ≠ 0) ∧
    ∀ m n, 1 ≤ m → 1 ≤ n → Int.gcd (f m) (f n) = (f (Nat.gcd m n)).natAbs

/-- Unfolding equivalence for `IsStrongDivisibilitySeq`. -/
theorem isStrongDivisibilitySeq_iff {f : ℕ → ℤ} :
    IsStrongDivisibilitySeq f ↔
      (∀ n, 1 ≤ n → f n ≠ 0) ∧
        ∀ m n, 1 ≤ m → 1 ≤ n → Int.gcd (f m) (f n) = (f (Nat.gcd m n)).natAbs :=
  Iff.rfl

/-- Non-vanishing of a strong divisibility sequence on positive indices. -/
theorem IsStrongDivisibilitySeq.ne_zero {f : ℕ → ℤ} (hf : IsStrongDivisibilitySeq f)
    {n : ℕ} (hn : 1 ≤ n) : f n ≠ 0 :=
  hf.1 n hn

/-- GCD preservation for a strong divisibility sequence on positive indices. -/
theorem IsStrongDivisibilitySeq.gcd_eq {f : ℕ → ℤ} (hf : IsStrongDivisibilitySeq f)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Int.gcd (f m) (f n) = (f (Nat.gcd m n)).natAbs :=
  hf.2 m n hm hn

/-- Divisibility monotonicity `m ∣ n → f m ∣ f n` for a strong divisibility sequence. -/
theorem IsStrongDivisibilitySeq.dvd_of_dvd {f : ℕ → ℤ} (hf : IsStrongDivisibilitySeq f)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ∣ n) : f m ∣ f n := by
  have hg : Int.gcd (f m) (f n) = (f m).natAbs := by
    rw [hf.gcd_eq hm hn, Nat.gcd_eq_left hmn]
  have hd : ((f m).natAbs : ℤ) ∣ f n := hg ▸ Int.gcd_dvd_right (f m) (f n)
  exact Int.natAbs_dvd.mp hd

/-- Lifting a `Nat.IsStrongDvdSequence` that is nonzero on `n ≥ 1` to `ℤ`. -/
theorem IsStrongDivisibilitySeq.of_nat_isStrongDvdSequence {g : ℕ → ℕ}
    (hg : Nat.IsStrongDvdSequence g) (hne : ∀ n, 1 ≤ n → g n ≠ 0) :
    IsStrongDivisibilitySeq (fun n ↦ (g n : ℤ)) :=
  ⟨fun n hn ↦ Int.natCast_ne_zero.mpr (hne n hn), fun m n _ _ ↦ by simpa [Int.gcd] using hg m n⟩

/-- The integer Fibonacci sequence is a strong divisibility sequence. -/
theorem isStrongDivisibilitySeq_fib : IsStrongDivisibilitySeq (fun n ↦ (Nat.fib n : ℤ)) :=
  IsStrongDivisibilitySeq.of_nat_isStrongDvdSequence Nat.isStrongDvdSequence_fib
    fun _ hn ↦ (Nat.fib_pos.mpr (by omega)).ne'

/-- Rank of apparition of `m : ℕ` in `f : ℕ → ℤ`: least `k ≥ 1` with `m ∣ f k`, or `0` if none. -/
noncomputable def apparition (f : ℕ → ℤ) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, 1 ≤ k ∧ (m : ℤ) ∣ f k then Nat.find h else 0

/-- If `apparition f m = 0`, then `m` divides no term `f d` for `d > 0`. -/
theorem IsStrongDivisibilitySeq.not_dvd_of_apparition_eq_zero {f : ℕ → ℤ}
    (_hf : IsStrongDivisibilitySeq f) {m d : ℕ} (h0 : apparition f m = 0) (hd : 0 < d) :
    ¬ ((m : ℤ) ∣ f d) := by
  classical
  intro hdvd
  have hex : ∃ k, 1 ≤ k ∧ (m : ℤ) ∣ f k := ⟨d, hd, hdvd⟩
  have hpos : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  simp only [apparition, hex, ↓reduceDIte] at h0
  omega

/-- For a strong divisibility sequence with positive rank of apparition, `m ∣ f d` iff
`apparition f m ∣ d`. -/
theorem IsStrongDivisibilitySeq.dvd_iff_apparition_dvd {f : ℕ → ℤ}
    (hf : IsStrongDivisibilitySeq f) {m d : ℕ} (hpos : 0 < apparition f m) (hd : 0 < d) :
    (m : ℤ) ∣ f d ↔ apparition f m ∣ d := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ (m : ℤ) ∣ f k := by
    by_contra h
    simp only [apparition, h, ↓reduceDIte] at hpos
    exact Nat.lt_irrefl 0 hpos
  have happ : apparition f m = Nat.find hex := by simp only [apparition, hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  rw [happ]
  constructor
  · intro hdvd
    set r := Nat.find hex
    have hgcd_pos : 1 ≤ Nat.gcd r d := Nat.gcd_pos_of_pos_left d hspec.1
    have hmdvd : (m : ℤ) ∣ (Int.gcd (f r) (f d) : ℤ) := by
      rw [Int.gcd_eq_gcd_ab]
      exact dvd_add (dvd_mul_of_dvd_left hspec.2 _) (dvd_mul_of_dvd_left hdvd _)
    rw [hf.gcd_eq hspec.1 hd] at hmdvd
    have hmdvd_f : (m : ℤ) ∣ f (Nat.gcd r d) := Int.dvd_natAbs.mp hmdvd
    have hr_le : r ≤ Nat.gcd r d := Nat.find_min' hex ⟨hgcd_pos, hmdvd_f⟩
    have hgcd_le : Nat.gcd r d ≤ r := Nat.gcd_le_left d hspec.1
    have hgcd_eq : Nat.gcd r d = r := le_antisymm hgcd_le hr_le
    rw [← hgcd_eq]
    exact Nat.gcd_dvd_right r d
  · intro hr_dvd
    exact dvd_trans hspec.2 (hf.dvd_of_dvd hspec.1 hd hr_dvd)

end StrongDivisibility

/-! ### Non-vanishing sequence conditions -/

/-- Standing condition that an integer sequence $f : \mathbb{N} \to \mathbb{Z}$ is nonzero at all
positive indices $n \ge 1$. -/
def IsNeverZero (f : ℕ → ℤ) : Prop :=
  ∀ n, 1 ≤ n → f n ≠ 0

/-- Unfolding equality for `IsNeverZero`. -/
theorem isNeverZero_def (f : ℕ → ℤ) :
    IsNeverZero f = ∀ n, 1 ≤ n → f n ≠ 0 := by
  rfl

/-- Unfolding equivalence for `IsNeverZero`. -/
@[simp, grind =]
theorem isNeverZero_iff {f : ℕ → ℤ} :
    IsNeverZero f ↔ ∀ n, 1 ≤ n → f n ≠ 0 := by
  rfl

/-- Extract non-vanishing at `n ≥ 1` from `IsNeverZero`. -/
theorem IsNeverZero.ne_zero {f : ℕ → ℤ} (hf : IsNeverZero f) {n : ℕ} (hn : 1 ≤ n) :
    f n ≠ 0 :=
  hf n hn

/-- Finite-prefix non-vanishing: $f_n \ne 0$ for all $1 \le n \le N$. -/
def IsNeverZeroUpTo (N : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ N → f n ≠ 0

/-- Unfolding equality for `IsNeverZeroUpTo`. -/
theorem isNeverZeroUpTo_def (N : ℕ) (f : ℕ → ℤ) :
    IsNeverZeroUpTo N f = ∀ n, 1 ≤ n → n ≤ N → f n ≠ 0 := by
  rfl

/-- Unfolding equivalence for `IsNeverZeroUpTo`. -/
@[simp, grind =]
theorem isNeverZeroUpTo_iff {N : ℕ} {f : ℕ → ℤ} :
    IsNeverZeroUpTo N f ↔ ∀ n, 1 ≤ n → n ≤ N → f n ≠ 0 := by
  rfl

/-- Restricting a globally never-zero integer sequence to any prefix `N`. -/
theorem IsNeverZero.upTo {f : ℕ → ℤ} (hf : IsNeverZero f) (N : ℕ) :
    IsNeverZeroUpTo N f :=
  fun n hn _ ↦ hf n hn

/-- Downward monotonicity of `IsNeverZeroUpTo` in the prefix bound. -/
theorem IsNeverZeroUpTo.mono {M N : ℕ} {f : ℕ → ℤ} (hMN : M ≤ N)
    (hf : IsNeverZeroUpTo N f) : IsNeverZeroUpTo M f :=
  fun n hn hm ↦ hf n hn (hm.trans hMN)

/-- Rational sequence non-vanishing at all positive indices $n \ge 1$. -/
def IsNeverZeroQ (f : ℕ → ℚ) : Prop :=
  ∀ n, 1 ≤ n → f n ≠ 0

/-- Unfolding equality for `IsNeverZeroQ`. -/
theorem isNeverZeroQ_def (f : ℕ → ℚ) :
    IsNeverZeroQ f = ∀ n, 1 ≤ n → f n ≠ 0 := by
  rfl

/-- Unfolding equivalence for `IsNeverZeroQ`. -/
@[simp, grind =]
theorem isNeverZeroQ_iff {f : ℕ → ℚ} :
    IsNeverZeroQ f ↔ ∀ n, 1 ≤ n → f n ≠ 0 := by
  rfl

/-- Extract non-vanishing at `n ≥ 1` from `IsNeverZeroQ`. -/
theorem IsNeverZeroQ.ne_zero {f : ℕ → ℚ} (hf : IsNeverZeroQ f) {n : ℕ} (hn : 1 ≤ n) :
    f n ≠ 0 :=
  hf n hn

/-- Finite-prefix non-vanishing for rational sequences: $f_n \ne 0$ for all $1 \le n \le N$. -/
def IsNeverZeroUpToQ (N : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ N → f n ≠ 0

/-- Unfolding equality for `IsNeverZeroUpToQ`. -/
theorem isNeverZeroUpToQ_def (N : ℕ) (f : ℕ → ℚ) :
    IsNeverZeroUpToQ N f = ∀ n, 1 ≤ n → n ≤ N → f n ≠ 0 := by
  rfl

/-- Unfolding equivalence for `IsNeverZeroUpToQ`. -/
@[simp, grind =]
theorem isNeverZeroUpToQ_iff {N : ℕ} {f : ℕ → ℚ} :
    IsNeverZeroUpToQ N f ↔ ∀ n, 1 ≤ n → n ≤ N → f n ≠ 0 := by
  rfl

/-- Restricting a globally never-zero rational sequence to any prefix `N`. -/
theorem IsNeverZeroQ.upTo {f : ℕ → ℚ} (hf : IsNeverZeroQ f) (N : ℕ) :
    IsNeverZeroUpToQ N f :=
  fun n hn _ ↦ hf n hn

/-- Downward monotonicity of `IsNeverZeroUpToQ` in the prefix bound. -/
theorem IsNeverZeroUpToQ.mono {M N : ℕ} {f : ℕ → ℚ} (hMN : M ≤ N)
    (hf : IsNeverZeroUpToQ N f) : IsNeverZeroUpToQ M f :=
  fun n hn hm ↦ hf n hn (hm.trans hMN)

/-- An integer sequence casts to a never-zero rational sequence iff it is never-zero. -/
theorem isNeverZeroQ_intCast_iff {f : ℕ → ℤ} :
    IsNeverZeroQ (fun n ↦ (f n : ℚ)) ↔ IsNeverZero f := by
  simp only [isNeverZeroQ_iff, isNeverZero_iff, ne_eq, Int.cast_eq_zero]

/-- Prefix non-vanishing transfers across casting `ℤ → ℚ`. -/
theorem isNeverZeroUpToQ_intCast_iff {N : ℕ} {f : ℕ → ℤ} :
    IsNeverZeroUpToQ N (fun n ↦ (f n : ℚ)) ↔ IsNeverZeroUpTo N f := by
  simp only [isNeverZeroUpToQ_iff, isNeverZeroUpTo_iff, ne_eq, Int.cast_eq_zero]

/-! ### Generalized factorials and nomid coefficients -/

/-- The integer $f$-factorial $\langle n \rangle_f! = f_n f_{n-1} \cdots f_1$ with
$\langle 0 \rangle_f! = 1$, defined directly via `StrongDivisibility.corial`. -/
def binomidFactorial (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  StrongDivisibility.corial f n

/-- Unfolding equality relating `binomidFactorial` to `StrongDivisibility.corial`. -/
theorem binomidFactorial_def (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial f n = StrongDivisibility.corial f n := by
  rfl

/-- Simplification bridge from `binomidFactorial` to `StrongDivisibility.corial`. -/
theorem binomidFactorial_eq_corial (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial f n = StrongDivisibility.corial f n := by
  rfl

/-- Base case $\langle 0 \rangle_f! = 1$. -/
@[simp, grind =]
theorem binomidFactorial_zero (f : ℕ → ℤ) : binomidFactorial f 0 = 1 := by
  rw [binomidFactorial_def, StrongDivisibility.corial_zero]

/-- Recurrence $\langle n + 1 \rangle_f! = \langle n \rangle_f! \cdot f_{n + 1}$. -/
@[simp, grind =]
theorem binomidFactorial_succ (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial f (n + 1) = binomidFactorial f n * f (n + 1) := by
  rw [binomidFactorial_def, binomidFactorial_def, StrongDivisibility.corial_succ]

/-- Range-product expression for `binomidFactorial`. -/
theorem binomidFactorial_eq_prod_range (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial f n = ∏ j ∈ Finset.range n, f (j + 1) := by
  rw [binomidFactorial_def, StrongDivisibility.corial_def]

/-- `Icc 1 n` product expression for `binomidFactorial`. -/
theorem binomidFactorial_eq_prod_Icc (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial f n = ∏ j ∈ Finset.Icc 1 n, f j := by
  rw [binomidFactorial_eq_prod_range]
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Every $f$-factorial up to `N` is nonzero when `f` is never-zero up to `N`. -/
theorem IsNeverZeroUpTo.binomidFactorial_ne_zero {N : ℕ} {f : ℕ → ℤ}
    (hf : IsNeverZeroUpTo N f) {n : ℕ} (hn : n ≤ N) :
    binomidFactorial f n ≠ 0 := by
  rw [binomidFactorial_eq_prod_range]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
    hf (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)

/-- Every $f$-factorial is nonzero when `f` is never-zero. -/
theorem IsNeverZero.binomidFactorial_ne_zero {f : ℕ → ℤ} (hf : IsNeverZero f) (n : ℕ) :
    binomidFactorial f n ≠ 0 :=
  (hf.upTo n).binomidFactorial_ne_zero le_rfl

/-- The rational $f$-factorial $\langle n \rangle_f! = \prod_{j=1}^n f_j$ for `f : ℕ → ℚ`. -/
def binomidFactorialQ (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, f (j + 1)

/-- Unfolding equality for `binomidFactorialQ`. -/
theorem binomidFactorialQ_def (f : ℕ → ℚ) (n : ℕ) :
    binomidFactorialQ f n = ∏ j ∈ Finset.range n, f (j + 1) := by
  rfl

/-- Base case $\langle 0 \rangle_f! = 1$ in `ℚ`. -/
@[simp, grind =]
theorem binomidFactorialQ_zero (f : ℕ → ℚ) : binomidFactorialQ f 0 = 1 := by
  rw [binomidFactorialQ_def, Finset.prod_range_zero]

/-- Recurrence $\langle n + 1 \rangle_f! = \langle n \rangle_f! \cdot f_{n + 1}$ in `ℚ`. -/
@[simp, grind =]
theorem binomidFactorialQ_succ (f : ℕ → ℚ) (n : ℕ) :
    binomidFactorialQ f (n + 1) = binomidFactorialQ f n * f (n + 1) := by
  rw [binomidFactorialQ_def, binomidFactorialQ_def, Finset.prod_range_succ]

/-- `Icc 1 n` product expression for `binomidFactorialQ`. -/
theorem binomidFactorialQ_eq_prod_Icc (f : ℕ → ℚ) (n : ℕ) :
    binomidFactorialQ f n = ∏ j ∈ Finset.Icc 1 n, f j := by
  rw [binomidFactorialQ_def]
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Compatibility between integer and rational $f$-factorials. -/
@[simp]
theorem binomidFactorialQ_intCast (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorialQ (fun i ↦ (f i : ℚ)) n = (binomidFactorial f n : ℚ) := by
  rw [binomidFactorialQ_def, binomidFactorial_eq_prod_range, Int.cast_prod]

/-- Every rational $f$-factorial up to `N` is nonzero when `f` is never-zero up to `N`. -/
theorem IsNeverZeroUpToQ.binomidFactorialQ_ne_zero {N : ℕ} {f : ℕ → ℚ}
    (hf : IsNeverZeroUpToQ N f) {n : ℕ} (hn : n ≤ N) :
    binomidFactorialQ f n ≠ 0 := by
  rw [binomidFactorialQ_def]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
    hf (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)

/-- Every rational $f$-factorial is nonzero when `f` is never-zero. -/
theorem IsNeverZeroQ.binomidFactorialQ_ne_zero {f : ℕ → ℚ} (hf : IsNeverZeroQ f) (n : ℕ) :
    binomidFactorialQ f n ≠ 0 :=
  (hf.upTo n).binomidFactorialQ_ne_zero le_rfl

/-- Splitting a shifted range product of `binomidFactorialQ`:
$\langle m + k \rangle_f! = \langle m \rangle_f! \cdot \prod_{i=1}^k f_{m + i}$. -/
theorem binomidFactorialQ_add (f : ℕ → ℚ) (m k : ℕ) :
    binomidFactorialQ f (m + k) =
      binomidFactorialQ f m * ∏ i ∈ Finset.Icc 1 k, f (m + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [← add_assoc, binomidFactorialQ_succ, ih, mul_assoc, hIcc,
      Finset.prod_insert (by simp), mul_comm (f (m + (k + 1)))]
    ring_nf

/-- Splitting a shifted range product of `binomidFactorial`. -/
theorem binomidFactorial_add (f : ℕ → ℤ) (m k : ℕ) :
    binomidFactorial f (m + k) =
      binomidFactorial f m * ∏ i ∈ Finset.Icc 1 k, f (m + i) := by
  have h := binomidFactorialQ_add (fun i ↦ (f i : ℚ)) m k
  rw [binomidFactorialQ_intCast, binomidFactorialQ_intCast] at h
  exact_mod_cast h

/-- Rational $f$-nomid coefficient $\binom{n}{k}_f = \langle n \rangle_f! /
(\langle k \rangle_f! \langle n - k \rangle_f!)$ for $k \le n$ (and $0$ for $k > n$). -/
def binomidCoeffQ (f : ℕ → ℚ) (n k : ℕ) : ℚ :=
  if k ≤ n then
    binomidFactorialQ f n / (binomidFactorialQ f k * binomidFactorialQ f (n - k))
  else 0

/-- Unfolding equality for `binomidCoeffQ`. -/
theorem binomidCoeffQ_def (f : ℕ → ℚ) (n k : ℕ) :
    binomidCoeffQ f n k =
      if k ≤ n then
        binomidFactorialQ f n / (binomidFactorialQ f k * binomidFactorialQ f (n - k))
      else 0 := by
  rfl

/-- Evaluation of `binomidCoeffQ` when `k ≤ n`. -/
theorem binomidCoeffQ_of_le {f : ℕ → ℚ} {n k : ℕ} (hk : k ≤ n) :
    binomidCoeffQ f n k =
      binomidFactorialQ f n / (binomidFactorialQ f k * binomidFactorialQ f (n - k)) := by
  simp only [binomidCoeffQ_def, hk, ↓reduceIte]

/-- Evaluation of `binomidCoeffQ` when `n < k`. -/
theorem binomidCoeffQ_of_gt {f : ℕ → ℚ} {n k : ℕ} (hk : n < k) :
    binomidCoeffQ f n k = 0 := by
  simp only [binomidCoeffQ_def, not_le.mpr hk, ↓reduceIte]

/-- Symmetry $\binom{n}{n - k}_f = \binom{n}{k}_f$ for $k \le n$. -/
theorem binomidCoeffQ_symm {f : ℕ → ℚ} {n k : ℕ} (hk : k ≤ n) :
    binomidCoeffQ f n (n - k) = binomidCoeffQ f n k := by
  rw [binomidCoeffQ_of_le (Nat.sub_le n k), binomidCoeffQ_of_le hk, Nat.sub_sub_self hk,
    mul_comm]

/-- Left boundary $\binom{n}{0}_f = 1$ when $f_1, \dots, f_n \ne 0$. -/
theorem binomidCoeffQ_zero_right {f : ℕ → ℚ} {n : ℕ} (hf : IsNeverZeroUpToQ n f) :
    binomidCoeffQ f n 0 = 1 := by
  rw [binomidCoeffQ_of_le (Nat.zero_le n), binomidFactorialQ_zero, one_mul, Nat.sub_zero,
    div_self (hf.binomidFactorialQ_ne_zero le_rfl)]

/-- Right boundary $\binom{n}{n}_f = 1$ when $f_1, \dots, f_n \ne 0$. -/
theorem binomidCoeffQ_self {f : ℕ → ℚ} {n : ℕ} (hf : IsNeverZeroUpToQ n f) :
    binomidCoeffQ f n n = 1 := by
  rw [binomidCoeffQ_of_le le_rfl, Nat.sub_self, binomidFactorialQ_zero, mul_one,
    div_self (hf.binomidFactorialQ_ne_zero le_rfl)]

/-- Column-1 identity $\binom{n}{1}_f = f_n / f_1$ for $n \ge 1$ when $f_1, \dots, f_n \ne 0$. -/
theorem binomidCoeffQ_one_right {f : ℕ → ℚ} {n : ℕ} (hn : 1 ≤ n)
    (hf : IsNeverZeroUpToQ n f) :
    binomidCoeffQ f n 1 = f n / f 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : binomidFactorialQ f 1 = f 1 := by simp
  have hm0 : binomidFactorialQ f m ≠ 0 := hf.binomidFactorialQ_ne_zero (by omega)
  have hf1 : f 1 ≠ 0 := hf 1 le_rfl (by omega)
  rw [binomidCoeffQ_of_le (by omega), Nat.add_sub_cancel, binomidFactorialQ_succ, h1]
  field_simp

/-- Falling-product form of Definition `fbin_coeff`:
$\binom{n}{k}_f = (f_n f_{n-1} \cdots f_{n-k+1}) / (f_k \cdots f_1)$ for $k \le n$. -/
theorem binomidCoeffQ_eq_prod_div {f : ℕ → ℚ} {n k : ℕ} (hk : k ≤ n)
    (hf : IsNeverZeroUpToQ n f) :
    binomidCoeffQ f n k =
      (∏ i ∈ Finset.Icc 1 k, f (n - k + i)) / binomidFactorialQ f k := by
  have hnk : (n - k) + k = n := Nat.sub_add_cancel hk
  have hfac := binomidFactorialQ_add f (n - k) k
  rw [hnk] at hfac
  have hdnk : binomidFactorialQ f (n - k) ≠ 0 := hf.binomidFactorialQ_ne_zero (Nat.sub_le n k)
  have hdk : binomidFactorialQ f k ≠ 0 := hf.binomidFactorialQ_ne_zero hk
  rw [binomidCoeffQ_of_le hk, hfac]
  field_simp

/-- Non-vanishing of `binomidCoeffQ f n k` for $k \le n$ under `IsNeverZeroUpToQ n f`. -/
theorem IsNeverZeroUpToQ.binomidCoeffQ_ne_zero {N : ℕ} {f : ℕ → ℚ}
    (hf : IsNeverZeroUpToQ N f) {n k : ℕ} (hk : k ≤ n) (hn : n ≤ N) :
    binomidCoeffQ f n k ≠ 0 := by
  rw [binomidCoeffQ_of_le hk]
  exact div_ne_zero (hf.binomidFactorialQ_ne_zero hn)
    (mul_ne_zero (hf.binomidFactorialQ_ne_zero (hk.trans hn))
      (hf.binomidFactorialQ_ne_zero ((Nat.sub_le n k).trans hn)))

/-- The rational $f$-nomid coefficient $\binom{n}{k}_f \in \mathbb{Q}$ for an integer sequence
$f : \mathbb{N} \to \mathbb{Z}$. -/
def binomidCoeff (f : ℕ → ℤ) (n k : ℕ) : ℚ :=
  binomidCoeffQ (fun i ↦ (f i : ℚ)) n k

/-- Unfolding equality for `binomidCoeff`. -/
theorem binomidCoeff_def (f : ℕ → ℤ) (n k : ℕ) :
    binomidCoeff f n k = binomidCoeffQ (fun i ↦ (f i : ℚ)) n k := by
  rfl

/-- Simplification bridge from `binomidCoeff` to `binomidCoeffQ`. -/
@[simp]
theorem binomidCoeff_eq_binomidCoeffQ (f : ℕ → ℤ) (n k : ℕ) :
    binomidCoeff f n k = binomidCoeffQ (fun i ↦ (f i : ℚ)) n k := by
  rfl

/-- Fraction formula for `binomidCoeff` when `k ≤ n`. -/
theorem binomidCoeff_of_le {f : ℕ → ℤ} {n k : ℕ} (hk : k ≤ n) :
    binomidCoeff f n k =
      (binomidFactorial f n : ℚ) /
        ((binomidFactorial f k : ℚ) * (binomidFactorial f (n - k) : ℚ)) := by
  rw [binomidCoeff_def, binomidCoeffQ_of_le hk]
  simp only [binomidFactorialQ_intCast]

/-- Out-of-range value `binomidCoeff f n k = 0` when `n < k`. -/
theorem binomidCoeff_of_gt {f : ℕ → ℤ} {n k : ℕ} (hk : n < k) :
    binomidCoeff f n k = 0 :=
  binomidCoeffQ_of_gt hk

/-- Symmetry $\binom{n}{n - k}_f = \binom{n}{k}_f$ for integer sequences ($k \le n$). -/
theorem binomidCoeff_symm {f : ℕ → ℤ} {n k : ℕ} (hk : k ≤ n) :
    binomidCoeff f n (n - k) = binomidCoeff f n k :=
  binomidCoeffQ_symm hk

/-- Left boundary $\binom{n}{0}_f = 1$ for `f : ℕ → ℤ` never-zero up to `n`. -/
theorem binomidCoeff_zero_right {f : ℕ → ℤ} {n : ℕ} (hf : IsNeverZeroUpTo n f) :
    binomidCoeff f n 0 = 1 :=
  binomidCoeffQ_zero_right (isNeverZeroUpToQ_intCast_iff.mpr hf)

/-- Right boundary $\binom{n}{n}_f = 1$ for `f : ℕ → ℤ` never-zero up to `n`. -/
theorem binomidCoeff_self {f : ℕ → ℤ} {n : ℕ} (hf : IsNeverZeroUpTo n f) :
    binomidCoeff f n n = 1 :=
  binomidCoeffQ_self (isNeverZeroUpToQ_intCast_iff.mpr hf)

/-- Column-1 identity $\binom{n}{1}_f = f_n / f_1$ for $n \ge 1$. -/
theorem binomidCoeff_one_right {f : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n) (hf : IsNeverZeroUpTo n f) :
    binomidCoeff f n 1 = (f n : ℚ) / (f 1 : ℚ) :=
  binomidCoeffQ_one_right hn (isNeverZeroUpToQ_intCast_iff.mpr hf)

/-- Falling-product formula for `binomidCoeff` when `k ≤ n`. -/
theorem binomidCoeff_eq_prod_div {f : ℕ → ℤ} {n k : ℕ} (hk : k ≤ n)
    (hf : IsNeverZeroUpTo n f) :
    binomidCoeff f n k =
      ((∏ i ∈ Finset.Icc 1 k, f (n - k + i) : ℤ) : ℚ) / (binomidFactorial f k : ℚ) := by
  rw [binomidCoeff_def, binomidCoeffQ_eq_prod_div hk (isNeverZeroUpToQ_intCast_iff.mpr hf),
    binomidFactorialQ_intCast, Int.cast_prod]

/-- Non-vanishing of `binomidCoeff f n k` for `k ≤ n` under `IsNeverZeroUpTo n f`. -/
theorem IsNeverZeroUpTo.binomidCoeff_ne_zero {N : ℕ} {f : ℕ → ℤ}
    (hf : IsNeverZeroUpTo N f) {n k : ℕ} (hk : k ≤ n) (hn : n ≤ N) :
    binomidCoeff f n k ≠ 0 :=
  (isNeverZeroUpToQ_intCast_iff.mpr hf).binomidCoeffQ_ne_zero hk hn

/-- Integer-division nomid coefficient $\binom{n}{k}_f \in \mathbb{Z}$, defined directly via
`StrongDivisibility.cnomial`. -/
def binomidInt (f : ℕ → ℤ) (n k : ℕ) : ℤ :=
  StrongDivisibility.cnomial f n k

/-- Unfolding equality relating `binomidInt` to `StrongDivisibility.cnomial`. -/
theorem binomidInt_def (f : ℕ → ℤ) (n k : ℕ) :
    binomidInt f n k = StrongDivisibility.cnomial f n k := by
  rfl

/-- Simplification bridge from `binomidInt` to `StrongDivisibility.cnomial`. -/
@[simp]
theorem binomidInt_eq_cnomial (f : ℕ → ℤ) (n k : ℕ) :
    binomidInt f n k = StrongDivisibility.cnomial f n k := by
  rfl

/-! ### Binomid predicates and box-divisibility equivalence -/

/-- A sequence $f : \mathbb{N} \to \mathbb{Z}$ is *binomid* (`bin_def`, `main.tex:213`) if it is
never-zero on $n \ge 1$ and every $f$-nomid coefficient $\binom{n}{k}_f$ ($0 \le k \le n$) is an
integer. -/
def IsBinomid (f : ℕ → ℤ) : Prop :=
  IsNeverZero f ∧ ∀ n k, k ≤ n → ∃ z : ℤ, binomidCoeff f n k = (z : ℚ)

/-- Unfolding equality for `IsBinomid`. -/
theorem isBinomid_def (f : ℕ → ℤ) :
    IsBinomid f = (IsNeverZero f ∧ ∀ n k, k ≤ n → ∃ z : ℤ, binomidCoeff f n k = (z : ℚ)) := by
  rfl

/-- Unfolding equivalence for `IsBinomid`. -/
@[simp, grind =]
theorem isBinomid_iff {f : ℕ → ℤ} :
    IsBinomid f ↔ IsNeverZero f ∧ ∀ n k, k ≤ n → ∃ z : ℤ, binomidCoeff f n k = (z : ℚ) := by
  rfl

/-- Finite-prefix binomid property (`main.tex:226-230`): $f_n \ne 0$ for $1 \le n \le N$ and
$\binom{n}{k}_f \in \mathbb{Z}$ for all $0 \le k \le n \le N$. -/
def IsBinomidUpTo (N : ℕ) (f : ℕ → ℤ) : Prop :=
  IsNeverZeroUpTo N f ∧ ∀ n k, k ≤ n → n ≤ N → ∃ z : ℤ, binomidCoeff f n k = (z : ℚ)

/-- Unfolding equality for `IsBinomidUpTo`. -/
theorem isBinomidUpTo_def (N : ℕ) (f : ℕ → ℤ) :
    IsBinomidUpTo N f =
      (IsNeverZeroUpTo N f ∧
        ∀ n k, k ≤ n → n ≤ N → ∃ z : ℤ, binomidCoeff f n k = (z : ℚ)) := by
  rfl

/-- Unfolding equivalence for `IsBinomidUpTo`. -/
@[simp, grind =]
theorem isBinomidUpTo_iff {N : ℕ} {f : ℕ → ℤ} :
    IsBinomidUpTo N f ↔
      IsNeverZeroUpTo N f ∧ ∀ n k, k ≤ n → n ≤ N → ∃ z : ℤ, binomidCoeff f n k = (z : ℚ) := by
  rfl

/-- Restricting a binomid sequence to any finite prefix `N`. -/
theorem IsBinomid.upTo {f : ℕ → ℤ} (hf : IsBinomid f) (N : ℕ) : IsBinomidUpTo N f :=
  ⟨hf.1.upTo N, fun n k hk _ ↦ hf.2 n k hk⟩

/-- Rational-valued sequence whose entries on $n \ge 1$ are nonzero integers and whose nomid
triangle $\Delta(f)$ has integer entries. -/
def IsIntBinomidQ (f : ℕ → ℚ) : Prop :=
  (∀ n, 1 ≤ n → ∃ z : ℤ, z ≠ 0 ∧ f n = (z : ℚ)) ∧
    ∀ n k, k ≤ n → ∃ z : ℤ, binomidCoeffQ f n k = (z : ℚ)

/-- Unfolding equality for `IsIntBinomidQ`. -/
theorem isIntBinomidQ_def (f : ℕ → ℚ) :
    IsIntBinomidQ f =
      ((∀ n, 1 ≤ n → ∃ z : ℤ, z ≠ 0 ∧ f n = (z : ℚ)) ∧
        ∀ n k, k ≤ n → ∃ z : ℤ, binomidCoeffQ f n k = (z : ℚ)) := by
  rfl

/-- Unfolding equivalence for `IsIntBinomidQ`. -/
@[simp, grind =]
theorem isIntBinomidQ_iff {f : ℕ → ℚ} :
    IsIntBinomidQ f ↔
      (∀ n, 1 ≤ n → ∃ z : ℤ, z ≠ 0 ∧ f n = (z : ℚ)) ∧
        ∀ n k, k ≤ n → ∃ z : ℤ, binomidCoeffQ f n k = (z : ℚ) := by
  rfl

/-- Finite-prefix version of `IsIntBinomidQ` for sequences of length `N` (such as $\Delta(f)$ rows
$R_m$ with $N = m + 1$). -/
def IsIntBinomidUpToQ (N : ℕ) (f : ℕ → ℚ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ N → ∃ z : ℤ, z ≠ 0 ∧ f n = (z : ℚ)) ∧
    ∀ n k, k ≤ n → n ≤ N → ∃ z : ℤ, binomidCoeffQ f n k = (z : ℚ)

/-- Unfolding equality for `IsIntBinomidUpToQ`. -/
theorem isIntBinomidUpToQ_def (N : ℕ) (f : ℕ → ℚ) :
    IsIntBinomidUpToQ N f =
      ((∀ n, 1 ≤ n → n ≤ N → ∃ z : ℤ, z ≠ 0 ∧ f n = (z : ℚ)) ∧
        ∀ n k, k ≤ n → n ≤ N → ∃ z : ℤ, binomidCoeffQ f n k = (z : ℚ)) := by
  rfl

/-- Unfolding equivalence for `IsIntBinomidUpToQ`. -/
@[simp, grind =]
theorem isIntBinomidUpToQ_iff {N : ℕ} {f : ℕ → ℚ} :
    IsIntBinomidUpToQ N f ↔
      (∀ n, 1 ≤ n → n ≤ N → ∃ z : ℤ, z ≠ 0 ∧ f n = (z : ℚ)) ∧
        ∀ n k, k ≤ n → n ≤ N → ∃ z : ℤ, binomidCoeffQ f n k = (z : ℚ) := by
  rfl

/-- A never-zero integer sequence $f : \mathbb{N} \to \mathbb{Z}$ satisfies `IsBinomid` iff its
rational cast satisfies `IsIntBinomidQ`. -/
theorem isIntBinomidQ_intCast_iff {f : ℕ → ℤ} :
    IsIntBinomidQ (fun i ↦ (f i : ℚ)) ↔ IsBinomid f := by
  rw [isIntBinomidQ_iff, isBinomid_iff, isNeverZero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn ↦ ?_, h2⟩
    obtain ⟨z, hz0, hz⟩ := h1 n hn
    exact_mod_cast (by rw [hz]; exact Int.cast_ne_zero.mpr hz0 : (f n : ℚ) ≠ 0)
  · rintro ⟨h1, h2⟩
    exact ⟨fun n hn ↦ ⟨f n, h1 n hn, rfl⟩, h2⟩

/-- Finite-prefix bridge between `IsIntBinomidUpToQ` and `IsBinomidUpTo`. -/
theorem isIntBinomidUpToQ_intCast_iff {N : ℕ} {f : ℕ → ℤ} :
    IsIntBinomidUpToQ N (fun i ↦ (f i : ℚ)) ↔ IsBinomidUpTo N f := by
  rw [isIntBinomidUpToQ_iff, isBinomidUpTo_iff, isNeverZeroUpTo_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn hN ↦ ?_, h2⟩
    obtain ⟨z, hz0, hz⟩ := h1 n hn hN
    exact_mod_cast (by rw [hz]; exact Int.cast_ne_zero.mpr hz0 : (f n : ℚ) ≠ 0)
  · rintro ⟨h1, h2⟩
    exact ⟨fun n hn hN ↦ ⟨f n, h1 n hn hN, rfl⟩, h2⟩

private lemma int_dvd_iff_rat_div_int {a b : ℤ} (ha : a ≠ 0) :
    a ∣ b ↔ ∃ z : ℤ, (b : ℚ) / (a : ℚ) = (z : ℚ) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    push_cast
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    field_simp
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hmul : (b : ℚ) = (a : ℚ) * (z : ℚ) := by
      rw [mul_comm]
      exact (div_eq_iff haQ).mp hz
    exact_mod_cast hmul

/-- Factorial divisibility characterization: $f$ is binomid iff $f$ is never-zero and
$\langle k \rangle_f! \langle n - k \rangle_f! \mid \langle n \rangle_f!$ for all $k \le n$. -/
theorem isBinomid_iff_factorial_dvd {f : ℕ → ℤ} :
    IsBinomid f ↔
      IsNeverZero f ∧
        ∀ n k, k ≤ n →
          binomidFactorial f k * binomidFactorial f (n - k) ∣ binomidFactorial f n := by
  rw [isBinomid_iff]
  refine and_congr_right fun hf ↦ ?_
  refine forall₂_congr fun n k ↦ imp_congr_right fun hk ↦ ?_
  have hden : binomidFactorial f k * binomidFactorial f (n - k) ≠ 0 :=
    mul_ne_zero (hf.binomidFactorial_ne_zero k) (hf.binomidFactorial_ne_zero (n - k))
  rw [binomidCoeff_of_le hk, ← Int.cast_mul, int_dvd_iff_rat_div_int hden]

/-- **Box-divisibility criterion** (`bin_def`, `main.tex:215`): $f$ is binomid iff $f$ is never-zero
and $f_1 f_2 \cdots f_k$ divides $f_{m+1} f_{m+2} \cdots f_{m+k}$ for every $m, k \ge 1$. -/
theorem isBinomid_iff_dvd {f : ℕ → ℤ} :
    IsBinomid f ↔
      IsNeverZero f ∧
        ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
          (∏ i ∈ Finset.Icc 1 k, f i) ∣ (∏ i ∈ Finset.Icc 1 k, f (m + i)) := by
  rw [isBinomid_iff_factorial_dvd]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro hdvd m k _ hk
    have h := hdvd (m + k) k (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel, binomidFactorial_add, binomidFactorial_eq_prod_Icc,
      mul_comm (binomidFactorial f m)] at h
    exact (Int.mul_dvd_mul_iff_right (hf.binomidFactorial_ne_zero m)).mp h
  · intro hdvd n k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    rcases Nat.eq_zero_or_pos (n - k) with h0 | hmpos
    · have hnk : n = k := by omega
      subst hnk
      simp
    · have hn : (n - k) + k = n := Nat.sub_add_cancel hk
      have h := hdvd (n - k) k hmpos hkpos
      rw [← binomidFactorial_eq_prod_Icc] at h
      have hmul := Int.mul_dvd_mul_left (binomidFactorial f (n - k)) h
      rw [← binomidFactorial_add, hn, mul_comm (binomidFactorial f (n - k))] at hmul
      exact hmul

/-- Finite-prefix box-divisibility criterion (`main.tex:226-230`). -/
theorem isBinomidUpTo_iff_dvd {N : ℕ} {f : ℕ → ℤ} :
    IsBinomidUpTo N f ↔
      IsNeverZeroUpTo N f ∧
        ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → m + k ≤ N →
          (∏ i ∈ Finset.Icc 1 k, f i) ∣ (∏ i ∈ Finset.Icc 1 k, f (m + i)) := by
  rw [isBinomidUpTo_iff]
  refine and_congr_right fun hf ↦ ?_
  have hfac_iff :
      (∀ n k, k ≤ n → n ≤ N → ∃ z : ℤ, binomidCoeff f n k = (z : ℚ)) ↔
        ∀ n k, k ≤ n → n ≤ N →
          binomidFactorial f k * binomidFactorial f (n - k) ∣ binomidFactorial f n := by
    refine forall₂_congr fun n k ↦ imp_congr_right fun hk ↦ imp_congr_right fun hn ↦ ?_
    have hden : binomidFactorial f k * binomidFactorial f (n - k) ≠ 0 :=
      mul_ne_zero (hf.binomidFactorial_ne_zero (hk.trans hn))
        (hf.binomidFactorial_ne_zero ((Nat.sub_le n k).trans hn))
    rw [binomidCoeff_of_le hk, ← Int.cast_mul, int_dvd_iff_rat_div_int hden]
  rw [hfac_iff]
  constructor
  · intro hdvd m k _ hk hmk
    have h := hdvd (m + k) k (Nat.le_add_left k m) hmk
    rw [Nat.add_sub_cancel, binomidFactorial_add, binomidFactorial_eq_prod_Icc,
      mul_comm (binomidFactorial f m)] at h
    exact (Int.mul_dvd_mul_iff_right (hf.binomidFactorial_ne_zero (by omega))).mp h
  · intro hdvd n k hk hn
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    rcases Nat.eq_zero_or_pos (n - k) with h0 | hmpos
    · have hnk : n = k := by omega
      subst hnk
      simp
    · have hmk : (n - k) + k = n := Nat.sub_add_cancel hk
      have h := hdvd (n - k) k hmpos hkpos (by omega)
      rw [← binomidFactorial_eq_prod_Icc] at h
      have hmul := Int.mul_dvd_mul_left (binomidFactorial f (n - k)) h
      rw [← binomidFactorial_add, hmk, mul_comm (binomidFactorial f (n - k))] at hmul
      exact hmul

/-- For a binomid integer sequence, `binomidInt f n k` casts to `binomidCoeff f n k`. -/
theorem IsBinomid.cast_binomidInt {f : ℕ → ℤ} (hf : IsBinomid f) {n k : ℕ} (hk : k ≤ n) :
    (binomidInt f n k : ℚ) = binomidCoeff f n k := by
  have hdvd : binomidFactorial f k * binomidFactorial f (n - k) ∣ binomidFactorial f n :=
    (isBinomid_iff_factorial_dvd.mp hf).2 n k hk
  have hint : binomidInt f n k * (binomidFactorial f k * binomidFactorial f (n - k)) =
      binomidFactorial f n := by
    rw [binomidInt_def, StrongDivisibility.cnomial_of_le hk]
    exact Int.ediv_mul_cancel hdvd
  have hden0 : (binomidFactorial f k : ℚ) * (binomidFactorial f (n - k) : ℚ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (hf.1.binomidFactorial_ne_zero k))
      (Int.cast_ne_zero.mpr (hf.1.binomidFactorial_ne_zero (n - k)))
  rw [binomidCoeff_of_le hk, eq_div_iff hden0]
  exact_mod_cast hint

/-- For a binomid integer sequence, `binomidInt` satisfies the rational-coefficient witness
`binomidCoeff f n k = (binomidInt f n k : ℚ)`. -/
theorem IsBinomid.binomidCoeff_eq_cast_binomidInt {f : ℕ → ℤ} (hf : IsBinomid f) {n k : ℕ}
    (hk : k ≤ n) : binomidCoeff f n k = (binomidInt f n k : ℚ) :=
  (hf.cast_binomidInt hk).symm

/-! ### Row sequences, column sequences, and the binomid pyramid -/

/-- The $m$-th row sequence of $\Delta(f)$ (`row-col-def`, `main.tex:563`):
$R_m(N) = \binom{m}{N - 1}_f$ for $1 \le N \le m + 1$. -/
def rowSeq (f : ℕ → ℤ) (m N : ℕ) : ℚ :=
  binomidCoeff f m (N - 1)

/-- Unfolding equality for `rowSeq`. -/
theorem rowSeq_def (f : ℕ → ℤ) (m N : ℕ) :
    rowSeq f m N = binomidCoeff f m (N - 1) := by
  rfl

/-- Value of `rowSeq f m` at $1 \le N \le m + 1$. -/
@[simp, grind =]
theorem rowSeq_apply (f : ℕ → ℤ) (m N : ℕ) :
    rowSeq f m N = binomidCoeff f m (N - 1) := by
  rfl

/-- The $j$-th column sequence of $\Delta(f)$ (`row-col-def`, `main.tex:563`):
$C_j(N) = \binom{N + j - 1}{j}_f$ for $N \ge 1$. -/
def colSeq (f : ℕ → ℤ) (j N : ℕ) : ℚ :=
  binomidCoeff f (N + j - 1) j

/-- Unfolding equality for `colSeq`. -/
theorem colSeq_def (f : ℕ → ℤ) (j N : ℕ) :
    colSeq f j N = binomidCoeff f (N + j - 1) j := by
  rfl

/-- Value of `colSeq f j N`. -/
@[simp, grind =]
theorem colSeq_apply (f : ℕ → ℤ) (j N : ℕ) :
    colSeq f j N = binomidCoeff f (N + j - 1) j := by
  rfl

/-- Rational $m$-th row sequence of $\Delta(f)$ for a rational sequence `f : ℕ → ℚ`. -/
def rowSeqQ (f : ℕ → ℚ) (m N : ℕ) : ℚ :=
  binomidCoeffQ f m (N - 1)

/-- Unfolding equality for `rowSeqQ`. -/
theorem rowSeqQ_def (f : ℕ → ℚ) (m N : ℕ) :
    rowSeqQ f m N = binomidCoeffQ f m (N - 1) := by
  rfl

/-- Rational $j$-th column sequence of $\Delta(f)$ for a rational sequence `f : ℕ → ℚ`. -/
def colSeqQ (f : ℕ → ℚ) (j N : ℕ) : ℚ :=
  binomidCoeffQ f (N + j - 1) j

/-- Unfolding equality for `colSeqQ`. -/
theorem colSeqQ_def (f : ℕ → ℚ) (j N : ℕ) :
    colSeqQ f j N = binomidCoeffQ f (N + j - 1) j := by
  rfl

/-- Bridge `rowSeq` to `rowSeqQ`. -/
theorem rowSeq_eq_rowSeqQ (f : ℕ → ℤ) (m N : ℕ) :
    rowSeq f m N = rowSeqQ (fun i ↦ (f i : ℚ)) m N := by
  rfl

/-- Bridge `colSeq` to `colSeqQ`. -/
theorem colSeq_eq_colSeqQ (f : ℕ → ℤ) (j N : ℕ) :
    colSeq f j N = colSeqQ (fun i ↦ (f i : ℚ)) j N := by
  rfl

/-- The *Binomid Pyramid* $\mathbb{BP}(f)$ (`pyramid`, `main.tex:463-464`), whose depth-$m$
horizontal slice $(n, k)$ is the $R_m$-nomid coefficient $\binom{n}{k}_{R_m}$ for
$0 \le k \le n \le m + 1$. -/
def binomidPyramid (f : ℕ → ℤ) (m n k : ℕ) : ℚ :=
  binomidCoeffQ (rowSeq f m) n k

/-- Unfolding equality for `binomidPyramid`. -/
theorem binomidPyramid_def (f : ℕ → ℤ) (m n k : ℕ) :
    binomidPyramid f m n k = binomidCoeffQ (rowSeq f m) n k := by
  rfl

/-- Simplification for `binomidPyramid`. -/
@[simp, grind =]
theorem binomidPyramid_apply (f : ℕ → ℤ) (m n k : ℕ) :
    binomidPyramid f m n k = binomidCoeffQ (rowSeq f m) n k := by
  rfl

/-- Sequence $f$ is *binomid at level $c$* (`pyramid`, `main.tex:466`) if column $c$ of
$\Delta(f)$ is an integer binomid sequence. -/
def IsBinomidAtLevel (f : ℕ → ℤ) (c : ℕ) : Prop :=
  IsIntBinomidQ (colSeq f c)

/-- Unfolding equality for `IsBinomidAtLevel`. -/
theorem isBinomidAtLevel_def (f : ℕ → ℤ) (c : ℕ) :
    IsBinomidAtLevel f c = IsIntBinomidQ (colSeq f c) := by
  rfl

/-- Unfolding equivalence for `IsBinomidAtLevel`. -/
@[simp, grind =]
theorem isBinomidAtLevel_iff {f : ℕ → ℤ} {c : ℕ} :
    IsBinomidAtLevel f c ↔ IsIntBinomidQ (colSeq f c) := by
  rfl

/-- Sequence $f$ is *binomid at every level* (`pyramid`, `main.tex:469`) if $f$ is never-zero
and every column $c \in \mathbb{N}$ of $\Delta(f)$ is binomid. -/
def IsBinomidAtEveryLevel (f : ℕ → ℤ) : Prop :=
  IsNeverZero f ∧ ∀ c : ℕ, IsBinomidAtLevel f c

/-- Unfolding equality for `IsBinomidAtEveryLevel`. -/
theorem isBinomidAtEveryLevel_def (f : ℕ → ℤ) :
    IsBinomidAtEveryLevel f = (IsNeverZero f ∧ ∀ c : ℕ, IsBinomidAtLevel f c) := by
  rfl

/-- Unfolding equivalence for `IsBinomidAtEveryLevel`. -/
@[simp, grind =]
theorem isBinomidAtEveryLevel_iff {f : ℕ → ℤ} :
    IsBinomidAtEveryLevel f ↔ IsNeverZero f ∧ ∀ c : ℕ, IsBinomidAtLevel f c := by
  rfl

/-! ### Structural sequence classes: divisor-chains, divisible, divisor-product, GCD, ComboSum -/

/-- A sequence $f : \mathbb{N} \to \mathbb{Z}$ is a *divisor-chain* (`div_chain`, `main.tex:271`)
if it is never-zero on $n \ge 1$ and $f_n \mid f_{n+1}$ for all $n \ge 1$. -/
def IsDivisorChain (f : ℕ → ℤ) : Prop :=
  IsNeverZero f ∧ ∀ n, 1 ≤ n → f n ∣ f (n + 1)

/-- Unfolding equality for `IsDivisorChain`. -/
theorem isDivisorChain_def (f : ℕ → ℤ) :
    IsDivisorChain f = (IsNeverZero f ∧ ∀ n, 1 ≤ n → f n ∣ f (n + 1)) := by
  rfl

/-- Unfolding equivalence for `IsDivisorChain`. -/
@[simp, grind =]
theorem isDivisorChain_iff {f : ℕ → ℤ} :
    IsDivisorChain f ↔ IsNeverZero f ∧ ∀ n, 1 ≤ n → f n ∣ f (n + 1) := by
  rfl

/-- Transitivity of divisibility along a divisor-chain: $m \le n \implies f_m \mid f_n$ for
$1 \le m$. -/
theorem IsDivisorChain.dvd_of_le {f : ℕ → ℤ} (hf : IsDivisorChain f) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) : f m ∣ f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih => exact dvd_trans ih (hf.2 (m + k) (by omega))

/-- A sequence $f : \mathbb{N} \to \mathbb{Z}$ is *divisible* (`divi`, `main.tex:751-756`) if it is
never-zero on $n \ge 1$ and $k \mid n \implies f_k \mid f_n$ for all $k, n \ge 1$. -/
def IsDivisible (f : ℕ → ℤ) : Prop :=
  IsNeverZero f ∧ ∀ k n, 1 ≤ k → 1 ≤ n → k ∣ n → f k ∣ f n

/-- Unfolding equality for `IsDivisible`. -/
theorem isDivisible_def (f : ℕ → ℤ) :
    IsDivisible f = (IsNeverZero f ∧ ∀ k n, 1 ≤ k → 1 ≤ n → k ∣ n → f k ∣ f n) := by
  rfl

/-- Unfolding equivalence for `IsDivisible`. -/
@[simp, grind =]
theorem isDivisible_iff {f : ℕ → ℤ} :
    IsDivisible f ↔ IsNeverZero f ∧ ∀ k n, 1 ≤ k → 1 ≤ n → k ∣ n → f k ∣ f n := by
  rfl

/-- The divisor-product operator $\mathscr{P}(g)(n) = \prod_{d \mid n} g(d)$ (`div_prod_def`,
`main.tex:714`). -/
def divProd (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∏ d ∈ n.divisors, g d

/-- Unfolding equality for `divProd`. -/
theorem divProd_def (g : ℕ → ℤ) (n : ℕ) :
    divProd g n = ∏ d ∈ n.divisors, g d := by
  rfl

/-- Evaluation `divProd g 1 = g 1`. -/
@[simp, grind =]
theorem divProd_one (g : ℕ → ℤ) : divProd g 1 = g 1 := by
  simp [divProd_def]

/-- Rational divisor-product operator $\mathscr{P}(g)(n) = \prod_{d \mid n} g(d)$ on `ℕ → ℚ`. -/
def divProdQ (g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∏ d ∈ n.divisors, g d

/-- Unfolding equality for `divProdQ`. -/
theorem divProdQ_def (g : ℕ → ℚ) (n : ℕ) :
    divProdQ g n = ∏ d ∈ n.divisors, g d := by
  rfl

/-- Evaluation `divProdQ g 1 = g 1`. -/
@[simp, grind =]
theorem divProdQ_one (g : ℕ → ℚ) : divProdQ g 1 = g 1 := by
  simp [divProdQ_def]

/-- Bridge between `divProd` and `divProdQ`. -/
@[simp]
theorem divProdQ_intCast (g : ℕ → ℤ) (n : ℕ) :
    divProdQ (fun d ↦ (g d : ℚ)) n = (divProd g n : ℚ) := by
  rw [divProdQ_def, divProd_def, Int.cast_prod]

/-- A sequence $f : \mathbb{N} \to \mathbb{Z}$ is a *divisor-product* (`div_prod_def`,
`main.tex:715`) if it is never-zero on $n \ge 1$ and $f(n) = \prod_{d \mid n} g(d)$ on $n \ge 1$ for
some integer sequence $g : \mathbb{N} \to \mathbb{Z}$. -/
def IsDivisorProd (f : ℕ → ℤ) : Prop :=
  IsNeverZero f ∧ ∃ g : ℕ → ℤ, ∀ n, 1 ≤ n → f n = divProd g n

/-- Unfolding equality for `IsDivisorProd`. -/
theorem isDivisorProd_def (f : ℕ → ℤ) :
    IsDivisorProd f = (IsNeverZero f ∧ ∃ g : ℕ → ℤ, ∀ n, 1 ≤ n → f n = divProd g n) := by
  rfl

/-- Unfolding equivalence for `IsDivisorProd`. -/
@[simp, grind =]
theorem isDivisorProd_iff {f : ℕ → ℤ} :
    IsDivisorProd f ↔ IsNeverZero f ∧ ∃ g : ℕ → ℤ, ∀ n, 1 ≤ n → f n = divProd g n := by
  rfl

/-- An integer sequence $f : \mathbb{N} \to \mathbb{Z}$ is a *GCD sequence* (`gcd_def`,
`main.tex:1038-1045`, up to sign as in `StrongDivisibility.IsStrongDivisibilitySeq`), defined
directly as `StrongDivisibility.IsStrongDivisibilitySeq f`. -/
def IsGCDSeq (f : ℕ → ℤ) : Prop :=
  StrongDivisibility.IsStrongDivisibilitySeq f

/-- Unfolding equality relating `IsGCDSeq` to `StrongDivisibility.IsStrongDivisibilitySeq`. -/
theorem isGCDSeq_def (f : ℕ → ℤ) :
    IsGCDSeq f = StrongDivisibility.IsStrongDivisibilitySeq f := by
  rfl

/-- Unfolding equivalence for `IsGCDSeq`. -/
@[simp, grind =]
theorem isGCDSeq_iff {f : ℕ → ℤ} :
    IsGCDSeq f ↔ StrongDivisibility.IsStrongDivisibilitySeq f := by
  rfl

/-- Explicit `Int.gcd` characterization of `IsGCDSeq`. -/
theorem isGCDSeq_iff_explicit {f : ℕ → ℤ} :
    IsGCDSeq f ↔
      IsNeverZero f ∧
        ∀ m n, 1 ≤ m → 1 ≤ n → Int.gcd (f m) (f n) = (f (Nat.gcd m n)).natAbs := by
  rw [isGCDSeq_iff, StrongDivisibility.isStrongDivisibilitySeq_iff, isNeverZero_iff]

/-- For positive-valued sequences ($f_n > 0$ on $n \ge 1$), `IsGCDSeq f` reduces literally to
`(Int.gcd (f m) (f n) : ℤ) = f (Nat.gcd m n)`. -/
theorem isGCDSeq_iff_pos {f : ℕ → ℤ} (hpos : ∀ n, 1 ≤ n → 0 < f n) :
    IsGCDSeq f ↔
      ∀ m n, 1 ≤ m → 1 ≤ n → (Int.gcd (f m) (f n) : ℤ) = f (Nat.gcd m n) := by
  rw [isGCDSeq_iff_explicit]
  have hnz : IsNeverZero f := fun n hn ↦ (hpos n hn).ne'
  refine ⟨fun ⟨_, h⟩ m n hm hn ↦ ?_, fun h ↦ ⟨hnz, fun m n hm hn ↦ ?_⟩⟩
  · have hg := h m n hm hn
    have hgcd_pos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n (by omega)
    have hfpos : 0 ≤ f (Nat.gcd m n) := (hpos _ hgcd_pos).le
    rw [← Int.natAbs_of_nonneg hfpos, ← hg]
  · have hgcd_pos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n (by omega)
    have hfpos : 0 ≤ f (Nat.gcd m n) := (hpos _ hgcd_pos).le
    exact_mod_cast (by rw [h m n hm hn, Int.natAbs_of_nonneg hfpos] :
      ((Int.gcd (f m) (f n) : ℕ) : ℤ) = ((f (Nat.gcd m n)).natAbs : ℤ))

/-- A sequence $f : \mathbb{N} \to \mathbb{Z}$ is a *ComboSum sequence* (`divGCD`,
`main.tex:1091-1097`) if it is never-zero on $n \ge 1$ and $\gcd(f_m, f_n) \mid f_{m + n}$ for
all $m, n \ge 1$. -/
def IsComboSum (f : ℕ → ℤ) : Prop :=
  IsNeverZero f ∧ ∀ m n, 1 ≤ m → 1 ≤ n → (Int.gcd (f m) (f n) : ℤ) ∣ f (m + n)

/-- Unfolding equality for `IsComboSum`. -/
theorem isComboSum_def (f : ℕ → ℤ) :
    IsComboSum f =
      (IsNeverZero f ∧ ∀ m n, 1 ≤ m → 1 ≤ n → (Int.gcd (f m) (f n) : ℤ) ∣ f (m + n)) := by
  rfl

/-- Unfolding equivalence for `IsComboSum`. -/
@[simp, grind =]
theorem isComboSum_iff {f : ℕ → ℤ} :
    IsComboSum f ↔
      IsNeverZero f ∧ ∀ m n, 1 ≤ m → 1 ≤ n → (Int.gcd (f m) (f n) : ℤ) ∣ f (m + n) := by
  rfl

end Papers.arxiv_2302_02243
