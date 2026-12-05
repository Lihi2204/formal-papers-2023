module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Recursively Defined Polynomials: Core Definitions and Functoriality

Core arithmetic-function predicates, prefix maxima $H(n)$, recursively defined polynomials
$P_n^{g,h}(X)$, their hereditary ($P_n^g(X)$), Volterra ($Q_n^g(X)$), and D'Arcais ($P_n(X)$)
specializations, low-degree closed forms, congruence on $\{1, \dots, n\}$, and base-change
functoriality from B. Heim, M. Neuhauser, and R. Tröger, *Zeros Transfer For Recursively defined
Polynomials* (`arXiv:2304.02694v1`,
`HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Arithmetic-function predicates and standard examples: `IsNormalizedArith`, `IsNonnegArith`,
  `IsPosArith`, `isNormalizedArith_const_one`, `isNormalizedArith_natCast`,
  `isNormalizedArith_pow`, `isNormalizedArith_rpow`, `isNormalizedArith_sigma`,
  `isNormalizedArith_sigma_one`.
- Prefix maximum $H(n)$: `maxPrefix`, `le_maxPrefix`, `maxPrefix_le_iff`,
  `exists_mem_Icc_eq_maxPrefix`, `maxPrefix_eq_max`, `maxPrefix_mono`,
  `maxPrefix_eq_of_monotoneOn`, `maxPrefix_natCast`, `maxPrefix_rpow`.
- Recursive polynomial families: `recPoly`, `hereditaryPoly`, `volterraPoly`, `dArcaisPoly`,
  low-degree closed forms (`n = 0, 1, 2`), congruence on `{1, ..., n}`, and base-change
  functoriality (`map_recPoly`, `map_hereditaryPoly`, `map_volterraPoly`, `map_dArcaisPoly`).

## Source correspondence
Source file: `HNT_2023_Transfer_04042023.tex`
(`arXiv:2304.02694v1`):
- Section 1, `\eqref{def:general}` (lines 228–233): `dArcaisPoly`, `dArcaisPoly_zero`,
  `dArcaisPoly_of_pos`, `C_natCast_mul_dArcaisPoly`.
- Section 1, `\label{def}` and `\eqref{recursion}` (lines 267–283): `IsNormalizedArith`,
  `IsNonnegArith`, `IsPosArith`, `recPoly`, `hereditaryPoly`, `volterraPoly`, `dArcaisPoly`,
  and arithmetic-function examples $\sigma_d$, $\psi_d(n) = n^d$, $h_s(n) = n^s$, $\mathrm{id}$.
- Section 1.3, prefix maximum $H(n)$ (line 590) and Section 2.2 step relation (lines 815–818):
  `maxPrefix`, `maxPrefix_zero`, `le_maxPrefix`, `maxPrefix_le_iff`, `maxPrefix_eq_max`,
  `maxPrefix_mono`, `maxPrefix_natCast`, `maxPrefix_rpow`.
- Section 2, degree-$2$ formula (line 688): `recPoly_two_of_isNormalizedArith`,
  `volterraPoly_two_of_isNormalizedArith`.

## Formalization Notes
None.
-/

public section

open Polynomial
open scoped Nat Polynomial

namespace Papers.arxiv_2304_02694

/-! ### Arithmetic-function predicates and standard examples -/

/-- An arithmetic function `g : ℕ → R` (indexed on positive integers `n ≥ 1`) is **normalized** if
`g 1 = 1`. -/
def IsNormalizedArith {R : Type*} [One R] (g : ℕ → R) : Prop := g 1 = 1

theorem isNormalizedArith_def {R : Type*} [One R] (g : ℕ → R) :
    IsNormalizedArith g = (g 1 = 1) := by rfl

@[simp, grind =] theorem isNormalizedArith_iff {R : Type*} [One R] {g : ℕ → R} :
    IsNormalizedArith g ↔ g 1 = 1 := by rfl

/-- Normalized arithmetic functions take a non-zero value at `1` in any ring with `1 ≠ 0`. -/
theorem IsNormalizedArith.ne_zero {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {g : ℕ → R}
    (hg : IsNormalizedArith g) : g 1 ≠ 0 := by
  rw [isNormalizedArith_iff.mp hg]; exact one_ne_zero

/-- An arithmetic function `g : ℕ → R` is **non-negative** on positive integers if `0 ≤ g n` for
every `n ≥ 1` (the value at `0` is unconstrained). -/
def IsNonnegArith {R : Type*} [Zero R] [LE R] (g : ℕ → R) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 ≤ g n

theorem isNonnegArith_def {R : Type*} [Zero R] [LE R] (g : ℕ → R) :
    IsNonnegArith g = ∀ n : ℕ, 1 ≤ n → 0 ≤ g n := by rfl

@[simp, grind =] theorem isNonnegArith_iff {R : Type*} [Zero R] [LE R] {g : ℕ → R} :
    IsNonnegArith g ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ g n := by rfl

/-- An arithmetic function `h : ℕ → R` is **positive-valued** on positive integers if `0 < h n`
for every `n ≥ 1` (the value at `0` is unconstrained). -/
def IsPosArith {R : Type*} [Zero R] [LT R] (h : ℕ → R) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < h n

theorem isPosArith_def {R : Type*} [Zero R] [LT R] (h : ℕ → R) :
    IsPosArith h = ∀ n : ℕ, 1 ≤ n → 0 < h n := by rfl

@[simp, grind =] theorem isPosArith_iff {R : Type*} [Zero R] [LT R] {h : ℕ → R} :
    IsPosArith h ↔ ∀ n : ℕ, 1 ≤ n → 0 < h n := by rfl

/-- Every positive-valued arithmetic function is non-negative. -/
theorem IsPosArith.isNonnegArith {R : Type*} [Zero R] [Preorder R] {h : ℕ → R}
    (hh : IsPosArith h) : IsNonnegArith h :=
  fun n hn ↦ (hh n hn).le

/-- A positive-valued arithmetic function never vanishes at `n ≥ 1`. -/
theorem IsPosArith.ne_zero {R : Type*} [Zero R] [Preorder R] {h : ℕ → R}
    (hh : IsPosArith h) {n : ℕ} (hn : 1 ≤ n) : h n ≠ 0 :=
  (hh n hn).ne'

/-- The constant arithmetic function `1` is normalized. -/
theorem isNormalizedArith_const_one {R : Type*} [One R] :
    IsNormalizedArith (fun _ ↦ (1 : R)) := by rfl

/-- The identity cast arithmetic function `n ↦ (n : R)` is normalized. -/
theorem isNormalizedArith_natCast {R : Type*} [AddMonoidWithOne R] :
    IsNormalizedArith (fun n : ℕ ↦ (n : R)) := by simp

/-- The power arithmetic function `ψ_d(n) = (n : R) ^ d` is normalized. -/
theorem isNormalizedArith_pow {R : Type*} [Semiring R] (d : ℕ) :
    IsNormalizedArith (fun n : ℕ ↦ (n : R) ^ d) := by simp

/-- The real power arithmetic function `h_s(n) = (n : ℝ) ^ s` is normalized for every `s : ℝ`. -/
theorem isNormalizedArith_rpow (s : ℝ) :
    IsNormalizedArith (fun n : ℕ ↦ (n : ℝ) ^ s) := by simp

/-- Every divisor-power sum `n ↦ (σ_d(n) : R)` is normalized. -/
theorem isNormalizedArith_sigma {R : Type*} [AddMonoidWithOne R] (d : ℕ) :
    IsNormalizedArith (fun n : ℕ ↦ (ArithmeticFunction.sigma d n : R)) := by simp

/-- The sum-of-divisors function `n ↦ (σ_1(n) : R)` is normalized. -/
theorem isNormalizedArith_sigma_one {R : Type*} [AddMonoidWithOne R] :
    IsNormalizedArith (fun n : ℕ ↦ (ArithmeticFunction.sigma 1 n : R)) :=
  isNormalizedArith_sigma 1

section OrderedArithExamples
variable {R : Type*} [Semiring R]

/-- The constant arithmetic function `1` is non-negative over any ordered semiring. -/
theorem isNonnegArith_const_one [PartialOrder R] [IsOrderedRing R] :
    IsNonnegArith (fun _ ↦ (1 : R)) := fun _ _ ↦ zero_le_one

/-- The identity cast arithmetic function `n ↦ (n : R)` is non-negative over any ordered
semiring. -/
theorem isNonnegArith_natCast [PartialOrder R] [IsOrderedRing R] :
    IsNonnegArith (fun n : ℕ ↦ (n : R)) := fun n _ ↦ Nat.cast_nonneg n

/-- The power arithmetic function `ψ_d(n) = (n : R) ^ d` is non-negative over any ordered
semiring. -/
theorem isNonnegArith_pow [PartialOrder R] [IsOrderedRing R] (d : ℕ) :
    IsNonnegArith (fun n : ℕ ↦ (n : R) ^ d) :=
  fun n _ ↦ pow_nonneg (Nat.cast_nonneg n) d

/-- Every divisor-power sum `n ↦ (σ_d(n) : R)` is non-negative over any ordered semiring. -/
theorem isNonnegArith_sigma [PartialOrder R] [IsOrderedRing R] (d : ℕ) :
    IsNonnegArith (fun n : ℕ ↦ (ArithmeticFunction.sigma d n : R)) := fun _ _ ↦ Nat.cast_nonneg _

/-- The sum-of-divisors function `n ↦ (σ_1(n) : R)` is non-negative over any ordered semiring. -/
theorem isNonnegArith_sigma_one [PartialOrder R] [IsOrderedRing R] :
    IsNonnegArith (fun n : ℕ ↦ (ArithmeticFunction.sigma 1 n : R)) := isNonnegArith_sigma 1

/-- The constant arithmetic function `1` is positive-valued over any strict ordered semiring. -/
theorem isPosArith_const_one [LinearOrder R] [IsStrictOrderedRing R] :
    IsPosArith (fun _ ↦ (1 : R)) := fun _ _ ↦ zero_lt_one

/-- The identity cast arithmetic function `n ↦ (n : R)` is positive-valued over any strict ordered
semiring. -/
theorem isPosArith_natCast [LinearOrder R] [IsStrictOrderedRing R] :
    IsPosArith (fun n : ℕ ↦ (n : R)) := fun _ hn ↦ Nat.cast_pos.mpr hn

/-- The power arithmetic function `ψ_d(n) = (n : R) ^ d` is positive-valued over any strict ordered
semiring. -/
theorem isPosArith_pow [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ) :
    IsPosArith (fun n : ℕ ↦ (n : R) ^ d) :=
  fun _ hn ↦ pow_pos (Nat.cast_pos.mpr hn) d

/-- Every divisor-power sum `n ↦ (σ_d(n) : R)` is positive-valued over any strict ordered
semiring. -/
theorem isPosArith_sigma [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ) :
    IsPosArith (fun n : ℕ ↦ (ArithmeticFunction.sigma d n : R)) := by
  intro n hn
  have h1 : 1 ≤ ArithmeticFunction.sigma d n := by
    rw [ArithmeticFunction.sigma_apply]
    have hmem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
    calc 1 = 1 ^ d := (one_pow d).symm
      _ ≤ ∑ k ∈ n.divisors, k ^ d := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  exact Nat.cast_pos.mpr h1

/-- The sum-of-divisors function `n ↦ (σ_1(n) : R)` is positive-valued over any strict ordered
semiring. -/
theorem isPosArith_sigma_one [LinearOrder R] [IsStrictOrderedRing R] :
    IsPosArith (fun n : ℕ ↦ (ArithmeticFunction.sigma 1 n : R)) := isPosArith_sigma 1

end OrderedArithExamples

/-- The real power arithmetic function `h_s(n) = (n : ℝ) ^ s` is positive-valued for every
`s : ℝ`. -/
theorem isPosArith_rpow (s : ℝ) : IsPosArith (fun n : ℕ ↦ (n : ℝ) ^ s) :=
  fun _ hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) s

/-- The real power arithmetic function `h_s(n) = (n : ℝ) ^ s` is non-negative for every `s : ℝ`. -/
theorem isNonnegArith_rpow (s : ℝ) : IsNonnegArith (fun n : ℕ ↦ (n : ℝ) ^ s) :=
  (isPosArith_rpow s).isNonnegArith

/-! ### Prefix maximum $H(n)$ -/

/-- The **prefix maximum** $H(n)$ of an arithmetic function $h \colon \mathbb{N} \to \mathbb{R}$,
defined by $H(0) := 0$ and $H(n) := \max_{1 \le k \le n} h(k)$ for $n \ge 1$ (agreeing with
$\max(\{0\} \cup \{h(k) : 1 \le k \le n\})$ whenever $h$ is non-negative on positive integers). -/
noncomputable def maxPrefix (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then ((Finset.Icc 1 n).image h).max' ((Finset.nonempty_Icc.mpr hn).image h) else 0

theorem maxPrefix_def (h : ℕ → ℝ) (n : ℕ) :
    maxPrefix h n =
      if hn : 1 ≤ n then
        ((Finset.Icc 1 n).image h).max' ((Finset.nonempty_Icc.mpr hn).image h)
      else 0 := by rfl

@[simp, grind =] theorem maxPrefix_zero (h : ℕ → ℝ) : maxPrefix h 0 = 0 := by simp [maxPrefix]

@[simp] theorem maxPrefix_one (h : ℕ → ℝ) : maxPrefix h 1 = h 1 := by simp [maxPrefix]

/-- Congruence of `maxPrefix h n`: depends only on `h k` for `1 ≤ k ≤ n`. -/
theorem maxPrefix_congr {h₁ h₂ : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k, 1 ≤ k → k ≤ n → h₁ k = h₂ k) :
    maxPrefix h₁ n = maxPrefix h₂ n := by
  by_cases hn : 1 ≤ n
  · simp only [maxPrefix, hn, ↓reduceDIte]
    have himg : (Finset.Icc 1 n).image h₁ = (Finset.Icc 1 n).image h₂ :=
      Finset.image_congr fun k hk ↦ by
        rw [Finset.coe_Icc, Set.mem_Icc] at hk; exact hh k hk.1 hk.2
    congr 1
  · simp [maxPrefix, hn]

/-- Upper bound `h k ≤ maxPrefix h n` for every `k` with `1 ≤ k ≤ n`. -/
theorem le_maxPrefix (h : ℕ → ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    h k ≤ maxPrefix h n := by
  have hn : 1 ≤ n := hk.trans hkn
  rw [maxPrefix_def, dite_eq_left hn]
  exact Finset.le_max' _ (h k) (Finset.mem_image_of_mem h (Finset.mem_Icc.mpr ⟨hk, hkn⟩))

/-- Universal property of `maxPrefix h n` for `n ≥ 1`: bounded above by `M` if and only if
`h k ≤ M` for all `1 ≤ k ≤ n`. -/
theorem maxPrefix_le_iff (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {M : ℝ} :
    maxPrefix h n ≤ M ↔ ∀ k, 1 ≤ k → k ≤ n → h k ≤ M := by
  rw [maxPrefix_def, dite_eq_left hn, Finset.max'_le_iff]
  constructor
  · intro hM k hk1 hkn
    exact hM (h k) (Finset.mem_image_of_mem h (Finset.mem_Icc.mpr ⟨hk1, hkn⟩))
  · intro hM y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact hM k hk1 hkn

/-- For every `n ≥ 1`, `maxPrefix h n` is attained at some index `k ∈ Finset.Icc 1 n`. -/
theorem exists_mem_Icc_eq_maxPrefix (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ∈ Finset.Icc 1 n, h k = maxPrefix h n := by
  rw [maxPrefix_def, dite_eq_left hn]
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

/-- Non-negativity of `maxPrefix h n` for every `n : ℕ` when `h` is non-negative on `n ≥ 1`. -/
theorem maxPrefix_nonneg {h : ℕ → ℝ} (hh : IsNonnegArith h) (n : ℕ) :
    0 ≤ maxPrefix h n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (hh 1 le_rfl).trans (le_maxPrefix h le_rfl hn)

/-- Step recurrence $H(n) = \max(h(n), H(n - 1))$ for $n \ge 1$ when $h$ is non-negative on
positive integers. -/
theorem maxPrefix_eq_max {h : ℕ → ℝ} (hh : IsNonnegArith h) {n : ℕ} (hn : 1 ≤ n) :
    maxPrefix h n = max (h n) (maxPrefix h (n - 1)) := by
  refine le_antisymm ?_ (max_le (le_maxPrefix h hn le_rfl) ?_)
  · rw [maxPrefix_le_iff h hn]
    intro k hk1 hkn
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact le_max_left _ _
    · exact (le_maxPrefix h hk1 (by omega)).trans (le_max_right _ _)
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [Nat.sub_self, maxPrefix_zero]; exact maxPrefix_nonneg hh 1
    · rw [maxPrefix_le_iff h (by omega)]
      exact fun k hk1 hkn1 ↦ le_maxPrefix h hk1 (by omega)

/-- Strict positivity of `maxPrefix h n` for `n ≥ 1` when `h` is positive-valued on `n ≥ 1`. -/
theorem maxPrefix_pos {h : ℕ → ℝ} (hh : IsPosArith h) {n : ℕ} (hn : 1 ≤ n) :
    0 < maxPrefix h n :=
  (hh 1 le_rfl).trans_le (le_maxPrefix h le_rfl hn)

/-- Monotonicity of `maxPrefix h` on all of `ℕ` when `h` is non-negative on `n ≥ 1`. -/
theorem maxPrefix_mono {h : ℕ → ℝ} (hh : IsNonnegArith h) : Monotone (maxPrefix h) := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [maxPrefix_zero]; exact maxPrefix_nonneg hh n
  · rw [maxPrefix_le_iff h hm]; exact fun k hk1 hkm ↦ le_maxPrefix h hk1 (hkm.trans hmn)

/-- When `h` is monotone on `{k : ℕ | 1 ≤ k}`, `maxPrefix h n = h n` for every `n ≥ 1`. -/
theorem maxPrefix_eq_of_monotoneOn {h : ℕ → ℝ}
    (hmono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → h a ≤ h b) {n : ℕ} (hn : 1 ≤ n) :
    maxPrefix h n = h n :=
  le_antisymm ((maxPrefix_le_iff h hn).mpr fun _ hk1 hkn ↦ hmono hk1 hkn) (le_maxPrefix h hn le_rfl)

/-- Prefix maximum of the identity cast `k ↦ (k : ℝ)` equals `(n : ℝ)` for every `n : ℕ`. -/
@[simp] theorem maxPrefix_natCast (n : ℕ) : maxPrefix (fun k : ℕ ↦ (k : ℝ)) n = (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact maxPrefix_eq_of_monotoneOn (fun _ _ _ hab ↦ Nat.cast_le.mpr hab) hn

/-- Prefix maximum of `h_s(k) = (k : ℝ) ^ s` (`0 ≤ s`) equals `(n : ℝ) ^ s` for `n ≥ 1`. -/
theorem maxPrefix_rpow {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    maxPrefix (fun k : ℕ ↦ (k : ℝ) ^ s) n = (n : ℝ) ^ s :=
  maxPrefix_eq_of_monotoneOn
    (fun a _ _ hab ↦ Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) hs) hn

/-- Prefix maximum of constant `1` equals `1` for `n ≥ 1`. -/
@[simp] theorem maxPrefix_const_one {n : ℕ} (hn : 1 ≤ n) :
    maxPrefix (fun _ ↦ (1 : ℝ)) n = 1 :=
  maxPrefix_eq_of_monotoneOn (fun _ _ _ _ ↦ le_rfl) hn

/-! ### Core recursively defined polynomials -/

section CoreDefs
variable {K : Type*} [Field K]

/-- The **recursively defined polynomial** $P_n^{g,h}(X) \in K[X]$ associated to arithmetic
functions $g, h \colon \mathbb{N} \to K$, defined by $P_0^{g,h}(X) = 1$ and
$$P_n^{g,h}(X) = \frac{X}{h(n)} \sum_{k=1}^n g(k)\, P_{n-k}^{g,h}(X) \qquad (n \ge 1).$$ -/
noncomputable def recPoly (g h : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | n + 1 =>
    C (1 / h (n + 1)) * X *
      ∑ k ∈ (Finset.Icc 1 (n + 1)).attach, C (g k.1) * recPoly g h (n + 1 - k.1)
  termination_by n => n
  decreasing_by
    have hk := (Finset.mem_Icc.mp k.2).1
    omega

@[simp, grind =] theorem recPoly_zero (g h : ℕ → K) : recPoly g h 0 = 1 := by rw [recPoly]

/-- Step recurrence for `recPoly` at `n + 1`. -/
theorem recPoly_succ (g h : ℕ → K) (n : ℕ) :
    recPoly g h (n + 1) =
      C (1 / h (n + 1)) * X *
        ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * recPoly g h (n + 1 - k) := by
  rw [recPoly, Finset.sum_attach (Finset.Icc 1 (n + 1))
    (fun k ↦ C (g k) * recPoly g h (n + 1 - k))]

/-- Unified characterization of `recPoly g h n` at `n = 0` and `n ≥ 1`. -/
theorem recPoly_def (g h : ℕ → K) (n : ℕ) :
    recPoly g h n =
      if n = 0 then 1
      else C (1 / h n) * X * ∑ k ∈ Finset.Icc 1 n, C (g k) * recPoly g h (n - k) := by
  cases n with
  | zero => simp
  | succ m => simp [recPoly_succ]

/-- Positive-index recurrence for `recPoly` (`1 ≤ n`). -/
theorem recPoly_of_pos (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    recPoly g h n =
      C (1 / h n) * X * ∑ k ∈ Finset.Icc 1 n, C (g k) * recPoly g h (n - k) := by
  rw [recPoly_def, ite_eq_right (by omega)]

/-- Cleared-denominator polynomial recurrence for `recPoly` when `1 ≤ n` and `h n ≠ 0`. -/
theorem C_mul_recPoly_eq_X_mul_sum (g : ℕ → K) {h : ℕ → K} {n : ℕ} (hn : 1 ≤ n)
    (hh : h n ≠ 0) :
    C (h n) * recPoly g h n =
      X * ∑ k ∈ Finset.Icc 1 n, C (g k) * recPoly g h (n - k) := by
  rw [recPoly_of_pos g h hn, ← mul_assoc, ← mul_assoc, ← C_mul, mul_one_div_cancel hh, C_1,
    one_mul]

/-- Closed form of `recPoly g h 1`. -/
theorem recPoly_one (g h : ℕ → K) : recPoly g h 1 = C (g 1 / h 1) * X := by
  rw [recPoly_succ, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, recPoly_zero, mul_one,
    mul_right_comm, ← C_mul, one_div_mul_eq_div]

/-- Closed form of `recPoly g h 1` when `g` is normalized (`g 1 = 1`). -/
theorem recPoly_one_of_isNormalizedArith {g : ℕ → K} (hg : IsNormalizedArith g) (h : ℕ → K) :
    recPoly g h 1 = C (1 / h 1) * X := by rw [recPoly_one, isNormalizedArith_iff.mp hg]

/-- Closed form of `recPoly g h 2`. -/
theorem recPoly_two (g h : ℕ → K) :
    recPoly g h 2 = C (1 / h 2) * X * (C (g 1 ^ 2 / h 1) * X + C (g 2)) := by
  rw [recPoly_succ, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  change C (1 / h 2) * X * (C (g 1) * recPoly g h 1 + C (g 2) * recPoly g h 0) = _
  rw [recPoly_one, recPoly_zero, mul_one, ← mul_assoc (C (g 1)), ← C_mul, sq, mul_div_assoc]

/-- Closed form of `recPoly g h 2` when both `g` and `h` are normalized:
$P_2^{g,h}(X) = \frac{1}{h(2)} X (X + g(2))$. -/
theorem recPoly_two_of_isNormalizedArith {g h : ℕ → K} (hg : IsNormalizedArith g)
    (hh : IsNormalizedArith h) :
    recPoly g h 2 = C (1 / h 2) * X * (X + C (g 2)) := by
  rw [recPoly_two, isNormalizedArith_iff.mp hg, isNormalizedArith_iff.mp hh, one_pow, div_one,
    C_1, one_mul]

/-- Congruence of `recPoly g h n`: depends only on `g k` and `h k` for `1 ≤ k ≤ n` (`g 0` and `h 0`
are never read). -/
theorem recPoly_congr {g₁ g₂ h₁ h₂ : ℕ → K} {n : ℕ}
    (hg : ∀ k, 1 ≤ k → k ≤ n → g₁ k = g₂ k)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h₁ k = h₂ k) :
    recPoly g₁ h₁ n = recPoly g₂ h₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [recPoly_succ, recPoly_succ, hh (m + 1) (Nat.succ_pos m) le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      rw [hg k hk1 hkm, ih (m + 1 - k) (by omega)
        (fun j hj1 hjm ↦ hg j hj1 (by omega))
        (fun j hj1 hjm ↦ hh j hj1 (by omega))]

/-- The **hereditary polynomial** $P_n^g(X) := P_n^{g, \mathrm{id}}(X) \in K[X]$, satisfying
$P_0^g(X) = 1$ and $P_n^g(X) = \frac{X}{n} \sum_{k=1}^n g(k)\, P_{n-k}^g(X)$ for $n \ge 1$. -/
noncomputable def hereditaryPoly (g : ℕ → K) (n : ℕ) : K[X] :=
  recPoly g (fun k : ℕ ↦ (k : K)) n

theorem hereditaryPoly_def (g : ℕ → K) (n : ℕ) :
    hereditaryPoly g n = recPoly g (fun k : ℕ ↦ (k : K)) n := by rfl

@[simp, grind =] theorem hereditaryPoly_zero (g : ℕ → K) : hereditaryPoly g 0 = 1 :=
  recPoly_zero _ _

/-- Closed form of `hereditaryPoly g 1`. -/
theorem hereditaryPoly_one (g : ℕ → K) : hereditaryPoly g 1 = C (g 1) * X := by
  rw [hereditaryPoly_def, recPoly_one, Nat.cast_one, div_one]

/-- Closed form of `hereditaryPoly g 1` when `g` is normalized (`g 1 = 1`). -/
theorem hereditaryPoly_one_of_isNormalizedArith {g : ℕ → K} (hg : IsNormalizedArith g) :
    hereditaryPoly g 1 = X := by rw [hereditaryPoly_one, isNormalizedArith_iff.mp hg, C_1, one_mul]

/-- Closed form of `hereditaryPoly g 2`. -/
theorem hereditaryPoly_two (g : ℕ → K) :
    hereditaryPoly g 2 = C (1 / 2) * X * (C (g 1 ^ 2) * X + C (g 2)) := by
  rw [hereditaryPoly_def, recPoly_two, Nat.cast_one, Nat.cast_ofNat, div_one]

/-- Closed form of `hereditaryPoly g 2` when `g` is normalized. -/
theorem hereditaryPoly_two_of_isNormalizedArith {g : ℕ → K} (hg : IsNormalizedArith g) :
    hereditaryPoly g 2 = C (1 / 2) * X * (X + C (g 2)) := by
  rw [hereditaryPoly_def]
  simpa using recPoly_two_of_isNormalizedArith hg (isNormalizedArith_natCast (R := K))

/-- Step recurrence for `hereditaryPoly` at `n + 1`. -/
theorem hereditaryPoly_succ (g : ℕ → K) (n : ℕ) :
    hereditaryPoly g (n + 1) =
      C (1 / ((n + 1 : ℕ) : K)) * X *
        ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * hereditaryPoly g (n + 1 - k) := by
  rw [hereditaryPoly_def]
  simpa only [hereditaryPoly_def] using recPoly_succ g (fun k : ℕ ↦ (k : K)) n

/-- Positive-index recurrence for `hereditaryPoly` (`1 ≤ n`). -/
theorem hereditaryPoly_of_pos (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    hereditaryPoly g n =
      C (1 / (n : K)) * X * ∑ k ∈ Finset.Icc 1 n, C (g k) * hereditaryPoly g (n - k) := by
  rw [hereditaryPoly_def]
  simpa only [hereditaryPoly_def] using recPoly_of_pos g (fun k : ℕ ↦ (k : K)) hn

/-- Cleared-denominator recurrence $n\, P_n^g(X) = X \sum_{k=1}^n g(k)\, P_{n-k}^g(X)$ over any
characteristic-zero field (`1 ≤ n`). -/
theorem C_natCast_mul_hereditaryPoly [CharZero K] (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    C (n : K) * hereditaryPoly g n =
      X * ∑ k ∈ Finset.Icc 1 n, C (g k) * hereditaryPoly g (n - k) := by
  simp only [hereditaryPoly_def]
  exact C_mul_recPoly_eq_X_mul_sum g hn (Nat.cast_ne_zero.mpr (by omega))

/-- Congruence of `hereditaryPoly g n` on `1 ≤ k ≤ n`. -/
theorem hereditaryPoly_congr {g₁ g₂ : ℕ → K} {n : ℕ}
    (hg : ∀ k, 1 ≤ k → k ≤ n → g₁ k = g₂ k) :
    hereditaryPoly g₁ n = hereditaryPoly g₂ n := by
  simp only [hereditaryPoly_def]
  exact recPoly_congr hg fun _ _ _ ↦ rfl

/-- The **Volterra polynomial** $Q_n^g(X) := P_n^{g, 1}(X) \in K[X]$, satisfying $Q_0^g(X) = 1$
and the convolution recurrence $Q_n^g(X) = X \sum_{k=1}^n g(k)\, Q_{n-k}^g(X)$ for $n \ge 1$. -/
noncomputable def volterraPoly (g : ℕ → K) (n : ℕ) : K[X] :=
  recPoly g (fun _ ↦ 1) n

theorem volterraPoly_def (g : ℕ → K) (n : ℕ) :
    volterraPoly g n = recPoly g (fun _ ↦ 1) n := by rfl

@[simp, grind =] theorem volterraPoly_zero (g : ℕ → K) : volterraPoly g 0 = 1 :=
  recPoly_zero _ _

/-- Closed form of `volterraPoly g 1`. -/
theorem volterraPoly_one (g : ℕ → K) : volterraPoly g 1 = C (g 1) * X := by
  rw [volterraPoly_def, recPoly_one, div_one]

/-- Closed form of `volterraPoly g 1` when `g` is normalized. -/
theorem volterraPoly_one_of_isNormalizedArith {g : ℕ → K} (hg : IsNormalizedArith g) :
    volterraPoly g 1 = X := by rw [volterraPoly_one, isNormalizedArith_iff.mp hg, C_1, one_mul]

/-- Closed form of `volterraPoly g 2`. -/
theorem volterraPoly_two (g : ℕ → K) :
    volterraPoly g 2 = X * (C (g 1 ^ 2) * X + C (g 2)) := by
  rw [volterraPoly_def, recPoly_two, div_one, div_one, C_1, one_mul]

/-- Closed form of `volterraPoly g 2` when `g` is normalized: $Q_2^g(X) = X(X + g(2))$. -/
theorem volterraPoly_two_of_isNormalizedArith {g : ℕ → K} (hg : IsNormalizedArith g) :
    volterraPoly g 2 = X * (X + C (g 2)) := by
  rw [volterraPoly_two, isNormalizedArith_iff.mp hg, one_pow, C_1, one_mul]

/-- Step convolution recurrence for `volterraPoly` at `n + 1`. -/
@[simp] theorem volterraPoly_succ (g : ℕ → K) (n : ℕ) :
    volterraPoly g (n + 1) =
      X * ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * volterraPoly g (n + 1 - k) := by
  simp only [volterraPoly_def]
  rw [recPoly_succ, div_one, C_1, one_mul]

/-- Positive-index convolution recurrence for `volterraPoly` (`1 ≤ n`). -/
theorem volterraPoly_of_pos (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    volterraPoly g n = X * ∑ k ∈ Finset.Icc 1 n, C (g k) * volterraPoly g (n - k) := by
  simp only [volterraPoly_def]
  rw [recPoly_of_pos g (fun _ ↦ (1 : K)) hn, div_one, C_1, one_mul]

/-- Congruence of `volterraPoly g n` on `1 ≤ k ≤ n`. -/
theorem volterraPoly_congr {g₁ g₂ : ℕ → K} {n : ℕ}
    (hg : ∀ k, 1 ≤ k → k ≤ n → g₁ k = g₂ k) :
    volterraPoly g₁ n = volterraPoly g₂ n := by
  simp only [volterraPoly_def]
  exact recPoly_congr hg fun _ _ _ ↦ rfl

end CoreDefs

/-- The **D'Arcais polynomial** (or **Nekrasov–Okounkov polynomial**)
$P_n(X) := P_n^{\sigma_1, \mathrm{id}}(X) \in K[X]$, satisfying $P_0(X) = 1$ and
$P_n(X) = \frac{X}{n} \sum_{k=1}^n \sigma_1(k)\, P_{n-k}(X)$ for $n \ge 1$. -/
noncomputable def dArcaisPoly (K : Type*) [Field K] (n : ℕ) : K[X] :=
  hereditaryPoly (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) n

theorem dArcaisPoly_def (K : Type*) [Field K] (n : ℕ) :
    dArcaisPoly K n = hereditaryPoly (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) n := by rfl

@[simp, grind =] theorem dArcaisPoly_zero (K : Type*) [Field K] : dArcaisPoly K 0 = 1 :=
  hereditaryPoly_zero _

/-- At `n = 1`, `dArcaisPoly K 1 = X`. -/
theorem dArcaisPoly_one (K : Type*) [Field K] : dArcaisPoly K 1 = X :=
  hereditaryPoly_one_of_isNormalizedArith isNormalizedArith_sigma_one

/-- At `n = 2`, `dArcaisPoly K 2 = (1 / 2) * X * (X + 3)` since `σ_1(2) = 3`. -/
theorem dArcaisPoly_two (K : Type*) [Field K] :
    dArcaisPoly K 2 = C (1 / 2) * X * (X + C 3) := by
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [dArcaisPoly_def, hereditaryPoly_two_of_isNormalizedArith isNormalizedArith_sigma_one, hs2,
    Nat.cast_ofNat]

/-- Step recurrence for `dArcaisPoly` at `n + 1`. -/
theorem dArcaisPoly_succ (K : Type*) [Field K] (n : ℕ) :
    dArcaisPoly K (n + 1) =
      C (1 / ((n + 1 : ℕ) : K)) * X *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          C (ArithmeticFunction.sigma 1 k : K) * dArcaisPoly K (n + 1 - k) := by
  simp only [dArcaisPoly_def]
  exact hereditaryPoly_succ _ n

/-- Positive-index recurrence for `dArcaisPoly` (`1 ≤ n`). -/
theorem dArcaisPoly_of_pos (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    dArcaisPoly K n =
      C (1 / (n : K)) * X *
        ∑ k ∈ Finset.Icc 1 n, C (ArithmeticFunction.sigma 1 k : K) * dArcaisPoly K (n - k) := by
  simp only [dArcaisPoly_def]
  exact hereditaryPoly_of_pos _ hn

/-- Cleared-denominator recurrence $n\, P_n(X) = X \sum_{k=1}^n \sigma_1(k)\, P_{n-k}(X)$ over any
characteristic-zero field (`1 ≤ n`). -/
theorem C_natCast_mul_dArcaisPoly (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    C (n : K) * dArcaisPoly K n =
      X * ∑ k ∈ Finset.Icc 1 n, C (ArithmeticFunction.sigma 1 k : K) * dArcaisPoly K (n - k) := by
  simp only [dArcaisPoly_def]
  exact C_natCast_mul_hereditaryPoly _ hn

/-! ### Base-change functoriality -/

section Functoriality
variable {K L : Type*} [Field K] [Field L]

/-- Base change of `recPoly` along any field homomorphism `f : K →+* L`. -/
theorem map_recPoly (f : K →+* L) (g h : ℕ → K) (n : ℕ) :
    (recPoly g h n).map f = recPoly (f ∘ g) (f ∘ h) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [recPoly_succ, recPoly_succ, Polynomial.map_mul, Polynomial.map_mul, map_C, map_X,
        map_div₀, map_one, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      rw [Polynomial.map_mul, map_C, ih (m + 1 - k) (by omega)]; rfl

@[simp] theorem map_hereditaryPoly (f : K →+* L) (g : ℕ → K) (n : ℕ) :
    (hereditaryPoly g n).map f = hereditaryPoly (f ∘ g) n := by
  rw [hereditaryPoly_def, map_recPoly, hereditaryPoly_def]
  exact recPoly_congr (fun _ _ _ ↦ rfl) (fun k _ _ ↦ map_natCast f k)

@[simp] theorem map_volterraPoly (f : K →+* L) (g : ℕ → K) (n : ℕ) :
    (volterraPoly g n).map f = volterraPoly (f ∘ g) n := by
  rw [volterraPoly_def, map_recPoly, volterraPoly_def]
  exact recPoly_congr (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ map_one f)

@[simp] theorem map_dArcaisPoly (f : K →+* L) (n : ℕ) :
    (dArcaisPoly K n).map f = dArcaisPoly L n := by
  rw [dArcaisPoly_def, map_hereditaryPoly, dArcaisPoly_def]
  exact hereditaryPoly_congr fun k _ _ ↦ map_natCast f (ArithmeticFunction.sigma 1 k)

/-- Applying `f : K →+* L` to `(recPoly g h n).eval x` evaluates the mapped polynomial at `f x`. -/
theorem map_eval_recPoly (f : K →+* L) (g h : ℕ → K) (n : ℕ) (x : K) :
    f ((recPoly g h n).eval x) = (recPoly (f ∘ g) (f ∘ h) n).eval (f x) := by
  rw [← eval_map_apply, map_recPoly]

/-- Applying `f : K →+* L` to `(dArcaisPoly K n).eval x` evaluates `dArcaisPoly L n` at `f x`. -/
theorem map_eval_dArcaisPoly (f : K →+* L) (n : ℕ) (x : K) :
    f ((dArcaisPoly K n).eval x) = (dArcaisPoly L n).eval (f x) := by
  rw [← eval_map_apply, map_dArcaisPoly]

end Functoriality

end Papers.arxiv_2304_02694
