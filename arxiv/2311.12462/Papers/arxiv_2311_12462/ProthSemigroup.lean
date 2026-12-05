module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Srivastava, Dhara Thakkar, "The
   Frobenius Problem for the Proth Numbers", arXiv:2311.12462, https://arxiv.org/abs/2311.12462v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Proth Numbers, the Proth Numerical Semigroup, and Its Minimal Generating Set

This module formalizes the foundational definitions, Section 2 results (numerical-semigroup
property, finite generating set, minimal generators, and embedding dimension), and the generator
exchange relations from Section 3 of Srivastava and Thakkar's paper *"The Frobenius Problem for the
Proth Numbers"* (`arXiv:2311.12462`), under standard Lean axioms.

While the paper frames its standing setting around Proth numbers with `2 < n`, odd `k`, and
`k < 2 ^ n` satisfying `2 ^ r < k < 2 ^ (r + 1)`, the proofs here hold under the exact sharp
hypotheses needed for each statement (for example `0 < n` and `2 ^ r < k < 2 ^ (r + 1)` for the
minimal generating set and embedding dimension `n + r + 1`).

## Main declarations

- `Papers.arxiv_2311_12462.prothNumber`, `Papers.arxiv_2311_12462.IsProthNumber`,
  `Papers.arxiv_2311_12462.prothGen`, `Papers.arxiv_2311_12462.prothSemigroup`:
  Proth numbers `k * 2 ^ n + 1`, the Proth-number predicate, generators `s_i = k * 2 ^ (n + i) + 1`,
  and the Proth numerical semigroup `P_k(n)`.
- `Papers.arxiv_2311_12462.isNumericalSemigroup_prothSemigroup`,
  `Papers.arxiv_2311_12462.prothSemigroup_ne_top`,
  `Papers.arxiv_2311_12462.numericalMultiplicity_prothSemigroup`: numerical semigroup property,
  properness, and multiplicity `s_0 = k * 2 ^ n + 1`.
- `Papers.arxiv_2311_12462.double_sub_one_mem_closure_iff`,
  `Papers.arxiv_2311_12462.prothSemigroup_eq_closure_Iic`,
  `Papers.arxiv_2311_12462.prothGen_add_notMem_closure_Iio`,
  `Papers.arxiv_2311_12462.minimalGenerators_prothSemigroup`,
  `Papers.arxiv_2311_12462.embeddingDimension_prothSemigroup`: finite generation by
  `{s_0, ..., s_{n+r}}`, irredundancy of `s_{n+r}`, unique minimal generating set, and embedding
  dimension `n + r + 1`.
- `Papers.arxiv_2311_12462.prothGen_add_two_mul_eq`,
  `Papers.arxiv_2311_12462.prothGen_add_two_mul_top_eq`: generator exchange relations.

## Source correspondence

Specification file: `TheFrobeniusProblemForTheProthNumbers.tex`.

- Section 1 (definitions of Proth numbers and `P_k(n)`): `prothNumber`, `IsProthNumber`,
  `prothGen`, `prothSemigroup`.
- Section 2 (`\section{The Embedding Dimension}`):
  - `\label{gcd-lemma}` and unlabelled numerical-semigroup theorem:
    `isNumericalSemigroup_prothSemigroup`, `prothSemigroup_ne_top`,
    `numericalMultiplicity_prothSemigroup`.
  - `\label{gen}`: `double_sub_one_mem_closure_iff`, `two_mul_sub_one_mem_prothSemigroup`,
    `isClosedUnderAffineMap_prothSemigroup`.
  - `\label{generator}`: `two_mul_prothGen_add_sub_one_eq`, `prothSemigroup_eq_closure_Iic`,
    `mem_prothSemigroup_iff_exists_sum`, `exists_sub_prothGen_mem_of_pos`,
    `eq_mul_add_sum_of_mem_prothSemigroup`.
  - `\label{last element of GS does not belongs to}`: `prothGen_add_notMem_closure_Iio`.
  - Unlabelled embedding-dimension and minimal-generator theorem:
    `prothGen_notMem_closure_Iio_of_le`, `prothGen_mem_minimalGenerators`,
    `minimalGenerators_prothSemigroup`, `isMinimalGeneratingSet_prothSemigroup`,
    `embeddingDimension_prothSemigroup`.
- Section 3:
  - `\label{relation-Si-Sj}`: `prothGen_add_two_mul_eq`, `prothGen_add_two_mul_top_eq`.

## Formalization Notes

None for Section 2 or the generator exchange relations of Section 3.
-/

public section

namespace Papers.arxiv_2311_12462

section DefinitionsAndBasics

/-- The Proth-form integer `k * 2 ^ n + 1`. -/
@[expose] def prothNumber (k n : ℕ) : ℕ := k * 2 ^ n + 1

/-- Definitional unfolding of `prothNumber`. -/
theorem prothNumber_def (k n : ℕ) : prothNumber k n = k * 2 ^ n + 1 := rfl

/-- Every `prothNumber k n` is strictly positive. -/
theorem prothNumber_pos (k n : ℕ) : 0 < prothNumber k n := by
  rw [prothNumber_def]
  exact Nat.succ_pos _

/-- For `0 < k`, `prothNumber k n` is strictly greater than `1`. -/
theorem prothNumber_gt_one {k n : ℕ} (hk : 0 < k) : 1 < prothNumber k n := by
  rw [prothNumber_def]
  have hmul : 0 < k * 2 ^ n := Nat.mul_pos hk (Nat.two_pow_pos n)
  omega

/-- A natural number `m` is a *Proth number* if `m = k * 2 ^ n + 1` for positive `k` and `n`
with `k` odd and `k < 2 ^ n`. -/
@[expose] def IsProthNumber (m : ℕ) : Prop :=
  ∃ k n : ℕ, 0 < k ∧ 0 < n ∧ Odd k ∧ k < 2 ^ n ∧ m = prothNumber k n

/-- Characterization of `IsProthNumber`. -/
theorem isProthNumber_iff {m : ℕ} :
    IsProthNumber m ↔ ∃ k n : ℕ, 0 < k ∧ 0 < n ∧ Odd k ∧ k < 2 ^ n ∧ m = prothNumber k n :=
  Iff.rfl

/-- Every `prothNumber k n` with `0 < k`, `0 < n`, `Odd k`, and `k < 2 ^ n` is a Proth number. -/
theorem isProthNumber_prothNumber {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hk_odd : Odd k)
    (hk_lt : k < 2 ^ n) : IsProthNumber (prothNumber k n) :=
  ⟨k, n, hk, hn, hk_odd, hk_lt, rfl⟩

/-- The `i`-th generator `s_i = k * 2 ^ (n + i) + 1` of the Proth numerical semigroup `P_k(n)`. -/
@[expose] def prothGen (k n i : ℕ) : ℕ := k * 2 ^ (n + i) + 1

/-- Definitional unfolding of `prothGen`. -/
theorem prothGen_def (k n i : ℕ) : prothGen k n i = k * 2 ^ (n + i) + 1 := rfl

/-- Relation between `prothGen` and `prothNumber`: `prothGen k n i = prothNumber k (n + i)`. -/
theorem prothGen_eq_prothNumber (k n i : ℕ) : prothGen k n i = prothNumber k (n + i) := rfl

/-- The initial generator `prothGen k n 0` equals `k * 2 ^ n + 1`. -/
theorem prothGen_zero (k n : ℕ) : prothGen k n 0 = k * 2 ^ n + 1 := by
  rw [prothGen_def, add_zero]

/-- The initial generator `prothGen k n 0` equals `prothNumber k n`. -/
theorem prothGen_zero_eq_prothNumber (k n : ℕ) : prothGen k n 0 = prothNumber k n := by
  rw [prothGen_zero, prothNumber_def]

/-- Factorization `prothGen k n i = k * 2 ^ n * 2 ^ i + 1`. -/
theorem prothGen_eq_mul_pow_add_one (k n i : ℕ) :
    prothGen k n i = k * 2 ^ n * 2 ^ i + 1 := by
  rw [prothGen_def, pow_add, mul_assoc]

/-- Doubling identity `2 * prothGen k n i = prothGen k n (i + 1) + 1`. -/
theorem two_mul_prothGen (k n i : ℕ) :
    2 * prothGen k n i = prothGen k n (i + 1) + 1 := by
  rw [prothGen_def, prothGen_def, ← add_assoc, pow_succ']
  ring

/-- Successor recurrence `prothGen k n (i + 1) = 2 * prothGen k n i - 1`. -/
theorem prothGen_succ (k n i : ℕ) :
    prothGen k n (i + 1) = 2 * prothGen k n i - 1 := by
  have h := two_mul_prothGen k n i
  omega

/-- For `0 < i`, `prothGen k n i + 1 = 2 * prothGen k n (i - 1)`. -/
theorem prothGen_add_one_eq_two_mul {k n i : ℕ} (hi : 0 < i) :
    prothGen k n i + 1 = 2 * prothGen k n (i - 1) := by
  have h := two_mul_prothGen k n (i - 1)
  rw [Nat.sub_add_cancel hi] at h
  exact h.symm

/-- Every generator `prothGen k n i` is strictly positive. -/
theorem prothGen_pos (k n i : ℕ) : 0 < prothGen k n i := by
  rw [prothGen_def]
  exact Nat.succ_pos _

/-- For `0 < k`, every generator `prothGen k n i` is strictly greater than `1`. -/
theorem one_lt_prothGen {k n : ℕ} (hk : 0 < k) (i : ℕ) : 1 < prothGen k n i := by
  rw [prothGen_eq_prothNumber]
  exact prothNumber_gt_one hk

/-- For `0 < k`, the sequence `i ↦ prothGen k n i` is strictly increasing. -/
theorem prothGen_strictMono {k n : ℕ} (hk : 0 < k) : StrictMono (prothGen k n) := by
  intro i j hij
  rw [prothGen_def, prothGen_def]
  have hpow : 2 ^ (n + i) < 2 ^ (n + j) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.add_lt_add_left hij n)
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hpow hk) 1

/-- For `0 < k`, the map `i ↦ prothGen k n i` is injective. -/
theorem prothGen_injective {k n : ℕ} (hk : 0 < k) : Function.Injective (prothGen k n) :=
  (prothGen_strictMono hk).injective

/-- For `0 < k`, `prothGen k n 0 ≤ prothGen k n i` for every `i : ℕ`. -/
theorem prothGen_zero_le {k n : ℕ} (hk : 0 < k) (i : ℕ) : prothGen k n 0 ≤ prothGen k n i :=
  (prothGen_strictMono hk).monotone (Nat.zero_le i)

/-- The Proth numerical semigroup `P_k(n)` generated by `{k * 2 ^ (n + i) + 1 | i : ℕ}`. -/
@[expose] def prothSemigroup (k n : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range (prothGen k n))

/-- Definitional unfolding of `prothSemigroup`. -/
theorem prothSemigroup_def (k n : ℕ) :
    prothSemigroup k n = AddSubmonoid.closure (Set.range (prothGen k n)) := rfl

/-- Every generator `prothGen k n i` belongs to `prothSemigroup k n`. -/
theorem prothGen_mem_prothSemigroup (k n i : ℕ) : prothGen k n i ∈ prothSemigroup k n :=
  AddSubmonoid.subset_closure ⟨i, rfl⟩

end DefinitionsAndBasics

section NumericalSemigroupAndMultiplicity

/-- For any `k, n : ℕ`, `prothSemigroup k n` is a numerical semigroup (its complement in `ℕ` is
finite). -/
theorem isNumericalSemigroup_prothSemigroup (k n : ℕ) :
    (prothSemigroup k n).IsNumericalSemigroup := by
  rw [AddSubmonoid.isNumericalSemigroup_iff_setGcd]
  have h0 : prothGen k n 0 ∈ prothSemigroup k n := prothGen_mem_prothSemigroup k n 0
  have h1 : prothGen k n 1 ∈ prothSemigroup k n := prothGen_mem_prothSemigroup k n 1
  have hd0 : Nat.setGcd (prothSemigroup k n : Set ℕ) ∣ prothGen k n 0 :=
    Nat.setGcd_dvd_of_mem h0
  have hd1 : Nat.setGcd (prothSemigroup k n : Set ℕ) ∣ prothGen k n 1 :=
    Nat.setGcd_dvd_of_mem h1
  have h2 : 2 * prothGen k n 0 = prothGen k n 1 + 1 := two_mul_prothGen k n 0
  have hd2 : Nat.setGcd (prothSemigroup k n : Set ℕ) ∣ prothGen k n 1 + 1 :=
    h2 ▸ dvd_mul_of_dvd_right hd0 2
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hd1).mpr hd2)

/-- When `0 < k`, every nonzero element of `prothSemigroup k n` is at least `prothGen k n 0`. -/
theorem prothGen_zero_le_of_mem {k n s : ℕ} (hk : 0 < k) (hs : s ∈ prothSemigroup k n)
    (hs0 : s ≠ 0) : prothGen k n 0 ≤ s := by
  rw [prothSemigroup_def] at hs
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact prothGen_zero_le hk i
  | zero => exact (hs0 rfl).elim
  | add x y _ _ ihx ihy =>
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using ihy (by simpa using hs0)
    · exact le_trans (ihx hx0) (Nat.le_add_right x y)

/-- When `0 < k`, `prothSemigroup k n` is a proper numerical semigroup (`1 ∉ prothSemigroup k n`).
-/
theorem prothSemigroup_ne_top {k n : ℕ} (hk : 0 < k) : prothSemigroup k n ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ prothSemigroup k n := htop ▸ trivial
  have hle := prothGen_zero_le_of_mem hk h1 one_ne_zero
  have hgt := one_lt_prothGen (n := n) hk 0
  omega

/-- When `0 < k`, the multiplicity of `prothSemigroup k n` is `prothGen k n 0 = k * 2 ^ n + 1`. -/
theorem numericalMultiplicity_prothSemigroup {k n : ℕ} (hk : 0 < k) :
    (prothSemigroup k n).numericalMultiplicity = prothGen k n 0 := by
  apply le_antisymm
  · exact AddSubmonoid.numericalMultiplicity_le (prothGen_mem_prothSemigroup k n 0)
      (prothGen_pos k n 0)
  · exact prothGen_zero_le_of_mem hk
      (AddSubmonoid.numericalMultiplicity_mem (isNumericalSemigroup_prothSemigroup k n))
      (AddSubmonoid.numericalMultiplicity_pos (isNumericalSemigroup_prothSemigroup k n)).ne'

end NumericalSemigroupAndMultiplicity

section FiniteGeneratingSet

/-- For any set `M` of positive natural numbers, `AddSubmonoid.closure M` is closed under
`s ↦ 2 * s - 1` on nonzero elements if and only if `2 * m - 1 ∈ AddSubmonoid.closure M` for
every generator `m ∈ M`. -/
theorem double_sub_one_mem_closure_iff {M : Set ℕ} (hM : ∀ m ∈ M, 0 < m) :
    (∀ m ∈ M, 2 * m - 1 ∈ AddSubmonoid.closure M) ↔
      ∀ s ∈ AddSubmonoid.closure M, s ≠ 0 → 2 * s - 1 ∈ AddSubmonoid.closure M := by
  constructor
  · intro hgen s hs hs0
    induction hs using AddSubmonoid.closure_induction with
    | mem m hm => exact hgen m hm
    | zero => exact (hs0 rfl).elim
    | add a b ha hb iha ihb =>
      rcases eq_or_ne a 0 with rfl | ha0
      · simpa using ihb (by simpa using hs0)
      · rcases eq_or_ne b 0 with rfl | hb0
        · simpa using iha ha0
        · have heq : 2 * (a + b) - 1 = (2 * a - 1) + b + b := by omega
          rw [heq]
          exact add_mem (add_mem (iha ha0) hb) hb
  · intro hclos m hm
    exact hclos m (AddSubmonoid.subset_closure hm) (hM m hm).ne'

/-- For every nonzero `s ∈ prothSemigroup k n`, `2 * s - 1 ∈ prothSemigroup k n`. -/
theorem two_mul_sub_one_mem_prothSemigroup {k n s : ℕ} (hs : s ∈ prothSemigroup k n)
    (hs0 : s ≠ 0) : 2 * s - 1 ∈ prothSemigroup k n := by
  rw [prothSemigroup_def] at hs ⊢
  refine (double_sub_one_mem_closure_iff (fun m hm ↦ ?_)).mp (fun m hm ↦ ?_) s hs hs0
  · obtain ⟨i, rfl⟩ := hm
    exact prothGen_pos k n i
  · obtain ⟨i, rfl⟩ := hm
    rw [← prothGen_succ]
    exact AddSubmonoid.subset_closure ⟨i + 1, rfl⟩

/-- Every Proth semigroup `prothSemigroup k n` is closed under the affine map `x ↦ 2 * x - 1`. -/
theorem isClosedUnderAffineMap_prothSemigroup (k n : ℕ) :
    (prothSemigroup k n).IsClosedUnderAffineMap 2 (-1) := by
  refine ⟨by decide, fun s hs hs0 ↦ ?_⟩
  refine ⟨2 * s - 1, two_mul_sub_one_mem_prothSemigroup hs hs0, ?_⟩
  omega

/-- Algebraic decomposition of `2 * prothGen k n (n + r) - 1` as a nonnegative integer linear
combination of `prothGen k n 0` and `prothGen k n 1` when `0 < n` and `2 ^ r < k < 2 ^ (r + 1)`.
-/
theorem two_mul_prothGen_add_sub_one_eq {k n r : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) :
    2 * prothGen k n (n + r) - 1 =
      ((k - 2 ^ r) * 2 ^ (n + 1) + 3) * prothGen k n 0 +
        ((2 ^ (r + 1) - k) * 2 ^ n - 2) * prothGen k n 1 := by
  have h2r : 2 ^ r ≤ k := hk_lo.le
  have hk2r : k ≤ 2 ^ (r + 1) := hk_hi.le
  have hksub : 1 ≤ 2 ^ (r + 1) - k := by omega
  have h2n : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hprod : 2 ≤ (2 ^ (r + 1) - k) * 2 ^ n := by
    calc
      2 = 1 * 2 := by ring
      _ ≤ (2 ^ (r + 1) - k) * 2 ^ n := Nat.mul_le_mul hksub h2n
  rw [prothGen_def, prothGen_zero, prothGen_def]
  have hlhs : 2 * (k * 2 ^ (n + (n + r)) + 1) - 1 = 2 * (k * (2 ^ n * (2 ^ n * 2 ^ r))) + 1 := by
    rw [pow_add, pow_add]
    omega
  rw [hlhs]
  zify [h2r, hk2r, hprod]
  simp only [pow_succ]
  ring

/-- The Proth numerical semigroup `prothSemigroup k n` is finitely generated by the initial block
`{prothGen k n i | i ≤ n + r}` whenever `0 < n` and `2 ^ r < k < 2 ^ (r + 1)`. -/
theorem prothSemigroup_eq_closure_Iic {k n r : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) :
    prothSemigroup k n = AddSubmonoid.closure (prothGen k n '' Set.Iic (n + r)) := by
  let P := AddSubmonoid.closure (prothGen k n '' Set.Iic (n + r))
  apply le_antisymm
  · rw [prothSemigroup_def, AddSubmonoid.closure_le]
    have hpos_mem : ∀ m ∈ prothGen k n '' Set.Iic (n + r), 0 < m := by
      rintro m ⟨i, _, rfl⟩
      exact prothGen_pos k n i
    have hstep : ∀ m ∈ prothGen k n '' Set.Iic (n + r), 2 * m - 1 ∈ P := by
      rintro m ⟨i, hi, rfl⟩
      rw [Set.mem_Iic] at hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [← prothGen_succ]
        exact AddSubmonoid.subset_closure ⟨i + 1, by simp [Set.mem_Iic]; omega, rfl⟩
      · rw [two_mul_prothGen_add_sub_one_eq hn hk_lo hk_hi]
        have hs0 : prothGen k n 0 ∈ P :=
          AddSubmonoid.subset_closure ⟨0, Set.mem_Iic.mpr (Nat.zero_le _), rfl⟩
        have hs1 : prothGen k n 1 ∈ P :=
          AddSubmonoid.subset_closure ⟨1, Set.mem_Iic.mpr (by omega), rfl⟩
        have hmul0 : ((k - 2 ^ r) * 2 ^ (n + 1) + 3) * prothGen k n 0 ∈ P := by
          simpa [smul_eq_mul] using P.nsmul_mem hs0 ((k - 2 ^ r) * 2 ^ (n + 1) + 3)
        have hmul1 : ((2 ^ (r + 1) - k) * 2 ^ n - 2) * prothGen k n 1 ∈ P := by
          simpa [smul_eq_mul] using P.nsmul_mem hs1 ((2 ^ (r + 1) - k) * 2 ^ n - 2)
        exact P.add_mem hmul0 hmul1
    have hclos := (double_sub_one_mem_closure_iff hpos_mem).mp hstep
    rintro x ⟨i, rfl⟩
    induction i with
    | zero => exact AddSubmonoid.subset_closure ⟨0, Set.mem_Iic.mpr (Nat.zero_le _), rfl⟩
    | succ j ih =>
      rw [prothGen_succ]
      exact hclos (prothGen k n j) ih (prothGen_pos k n j).ne'
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨i, _, rfl⟩
    exact prothGen_mem_prothSemigroup k n i

/-- Characterization of membership in `prothSemigroup k n` as a nonnegative integer combination of
`prothGen k n 0, ..., prothGen k n (n + r)` when `0 < n` and `2 ^ r < k < 2 ^ (r + 1)`. -/
theorem mem_prothSemigroup_iff_exists_sum {k n r s : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) :
    s ∈ prothSemigroup k n ↔ ∃ a : Fin (n + r + 1) → ℕ, s = ∑ i, a i * prothGen k n i.1 := by
  classical
  constructor
  · intro hs
    rw [prothSemigroup_eq_closure_Iic hn hk_lo hk_hi] at hs
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Set.mem_Iic] at hi
      let i₀ : Fin (n + r + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨Pi.single i₀ 1, ?_⟩
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hnot
        exact (hnot (Finset.mem_univ i₀)).elim
    | zero => exact ⟨fun _ ↦ 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨ax, rfl⟩ := ihx
      obtain ⟨ay, rfl⟩ := ihy
      refine ⟨fun i ↦ ax i + ay i, ?_⟩
      simp only [add_mul, Finset.sum_add_distrib]
  · rintro ⟨a, rfl⟩
    refine (prothSemigroup k n).sum_mem fun i _ ↦ ?_
    simpa [smul_eq_mul] using
      (prothSemigroup k n).nsmul_mem (prothGen_mem_prothSemigroup k n i.1) (a i)

/-- Every positive element of `prothSemigroup k n` can be decremented by some generator
`prothGen k n i` with `i ≤ n + r` when `0 < n` and `2 ^ r < k < 2 ^ (r + 1)`. -/
theorem exists_sub_prothGen_mem_of_pos {k n r s : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) (hs : s ∈ prothSemigroup k n) (hs0 : 0 < s) :
    ∃ i ≤ n + r, prothGen k n i ≤ s ∧ s - prothGen k n i ∈ prothSemigroup k n := by
  classical
  obtain ⟨a, ha⟩ := (mem_prothSemigroup_iff_exists_sum hn hk_lo hk_hi).mp hs
  have hex : ∃ i : Fin (n + r + 1), a i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hs_zero : s = 0 := by
      rw [ha]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : prothGen k n i₀.1 ≤ s := by
    have hi1 : 1 ≤ a i₀ := Nat.pos_of_ne_zero hi₀
    have hterm : prothGen k n i₀.1 ≤ a i₀ * prothGen k n i₀.1 :=
      Nat.le_mul_of_pos_left _ hi1
    have hsum : a i₀ * prothGen k n i₀.1 ≤ ∑ i, a i * prothGen k n i.1 :=
      Finset.single_le_sum (f := fun i ↦ a i * prothGen k n i.1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀)
    omega
  refine ⟨i₀.1, Nat.le_of_lt_succ i₀.2, hle, ?_⟩
  rw [(mem_prothSemigroup_iff_exists_sum hn hk_lo hk_hi)]
  refine ⟨Function.update a i₀ (a i₀ - 1), ?_⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ a i * prothGen k n i.1)
    (Finset.mem_univ i₀)
  have hsplit' := Finset.add_sum_erase Finset.univ
    (fun i ↦ Function.update a i₀ (a i₀ - 1) i * prothGen k n i.1) (Finset.mem_univ i₀)
  have hrest :
      ∑ i ∈ Finset.univ.erase i₀, Function.update a i₀ (a i₀ - 1) i * prothGen k n i.1 =
        ∑ i ∈ Finset.univ.erase i₀, a i * prothGen k n i.1 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hupd : Function.update a i₀ (a i₀ - 1) i₀ * prothGen k n i₀.1 + prothGen k n i₀.1 =
      a i₀ * prothGen k n i₀.1 := by
    rw [Function.update_self, ← add_one_mul]
    congr 1
    omega
  omega

/-- Expansion of any `s ∈ prothSemigroup k n` in the form
`k * 2 ^ n * (∑ i, a i * 2 ^ i) + ∑ i, a i` when `0 < n` and `2 ^ r < k < 2 ^ (r + 1)`. -/
theorem eq_mul_add_sum_of_mem_prothSemigroup {k n r s : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) (hs : s ∈ prothSemigroup k n) :
    ∃ a : Fin (n + r + 1) → ℕ,
      s = k * 2 ^ n * (∑ i, a i * 2 ^ i.1) + ∑ i, a i := by
  obtain ⟨a, rfl⟩ := (mem_prothSemigroup_iff_exists_sum hn hk_lo hk_hi).mp hs
  refine ⟨a, ?_⟩
  simp_rw [prothGen_eq_mul_pow_add_one, mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end FiniteGeneratingSet

section MinimalGeneratorsAndEmbeddingDimension

private lemma closure_Iio_coeff_decomp {k n r x : ℕ}
    (hx : x ∈ AddSubmonoid.closure (prothGen k n '' Set.Iio (n + r))) :
    ∃ A B : ℕ,
      x = k * 2 ^ n * B + A ∧
        (x ≠ 0 → 1 ≤ A) ∧
          A * prothGen k n 0 ≤ x ∧
            (A = 1 → ∃ i < n + r, x = prothGen k n i) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [Set.mem_Iio] at hi
    refine ⟨1, 2 ^ i, prothGen_eq_mul_pow_add_one k n i, fun _ ↦ le_rfl, ?_,
      fun _ ↦ ⟨i, hi, rfl⟩⟩
    rw [one_mul, prothGen_zero, prothGen_eq_mul_pow_add_one]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)) 1
  | zero => exact ⟨0, 0, by simp, fun h ↦ (h rfl).elim, by simp, fun h ↦ by simp at h⟩
  | add y z hy hz ihy ihz =>
    obtain ⟨Ay, By, hy_eq, hy_pos, hy_le, hy_one⟩ := ihy
    obtain ⟨Az, Bz, hz_eq, hz_pos, hz_le, hz_one⟩ := ihz
    refine ⟨Ay + Az, By + Bz, ?_, ?_, ?_, ?_⟩
    · rw [hy_eq, hz_eq]
      ring
    · intro hyz
      rcases eq_or_ne y 0 with rfl | hy0
      · have hz0 : z ≠ 0 := by simpa using hyz
        have := hz_pos hz0
        omega
      · have := hy_pos hy0
        omega
    · rw [add_mul]
      omega
    · intro hsum
      have hcases : (Ay = 1 ∧ Az = 0) ∨ (Ay = 0 ∧ Az = 1) := by omega
      rcases hcases with ⟨rfl, hAz⟩ | ⟨hAy, rfl⟩
      · have hz0 : z = 0 := by
          by_contra hz_ne
          have := hz_pos hz_ne
          omega
        subst hz0
        simpa using hy_one rfl
      · have hy0 : y = 0 := by
          by_contra hy_ne
          have := hy_pos hy_ne
          omega
        subst hy0
        simpa using hz_one rfl

/-- The generator `prothGen k n (n + r)` does not belong to the submonoid generated by the
strictly smaller generators `{prothGen k n i | i < n + r}` whenever `2 ^ r < k`. -/
theorem prothGen_add_notMem_closure_Iio {k n r : ℕ} (hk_lo : 2 ^ r < k) :
    prothGen k n (n + r) ∉ AddSubmonoid.closure (prothGen k n '' Set.Iio (n + r)) := by
  intro hx
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk_lo
  obtain ⟨A, B, hx_eq, hA_pos, hA_le, hA_one⟩ := closure_Iio_coeff_decomp hx
  have hA1 : 1 ≤ A := hA_pos (prothGen_pos k n (n + r)).ne'
  rcases eq_or_lt_of_le hA1 with rfl | hA_gt
  · obtain ⟨i, hi, heq⟩ := hA_one rfl
    exact (prothGen_strictMono hk hi).ne' heq
  · have hx_pow : prothGen k n (n + r) = k * 2 ^ n * 2 ^ (n + r) + 1 :=
      prothGen_eq_mul_pow_add_one k n (n + r)
    have hdvd_eq : k * 2 ^ n * B + (A - 1) = k * 2 ^ n * 2 ^ (n + r) := by omega
    have hdvd_B : k * 2 ^ n ∣ k * 2 ^ n * B := dvd_mul_right _ _
    have hdvd_R : k * 2 ^ n ∣ k * 2 ^ n * 2 ^ (n + r) := dvd_mul_right _ _
    have hdvd_A : k * 2 ^ n ∣ A - 1 :=
      (Nat.dvd_add_iff_right hdvd_B).mpr (hdvd_eq ▸ hdvd_R)
    have hle_A : k * 2 ^ n ≤ A - 1 := Nat.le_of_dvd (by omega) hdvd_A
    have hs0_le_A : prothGen k n 0 ≤ A := by
      rw [prothGen_zero]
      omega
    have hsq_le : prothGen k n 0 * prothGen k n 0 ≤ prothGen k n (n + r) :=
      le_trans (Nat.mul_le_mul_right _ hs0_le_A) hA_le
    have hlt_pow : 2 ^ (n + r) < k * 2 ^ n + 2 := by
      rw [pow_add]
      have hmul : 2 ^ n * 2 ^ r < 2 ^ n * k :=
        Nat.mul_lt_mul_of_pos_left hk_lo (Nat.two_pow_pos n)
      linarith
    have hlt_sq : prothGen k n (n + r) < prothGen k n 0 * prothGen k n 0 := by
      rw [prothGen_eq_mul_pow_add_one, prothGen_zero]
      have hmul : k * 2 ^ n * 2 ^ (n + r) < k * 2 ^ n * (k * 2 ^ n + 2) :=
        Nat.mul_lt_mul_of_pos_left hlt_pow (Nat.mul_pos hk (Nat.two_pow_pos n))
      linarith
    omega

private lemma mem_closure_Iio_of_lt {k n l x : ℕ} (hk : 0 < k)
    (hx : x ∈ prothSemigroup k n) (hxlt : x < prothGen k n l) :
    x ∈ AddSubmonoid.closure (prothGen k n '' Set.Iio l) := by
  rw [prothSemigroup_def] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hil : i < l := (prothGen_strictMono hk).lt_iff_lt.mp hxlt
    exact AddSubmonoid.subset_closure ⟨i, hil, rfl⟩
  | zero => exact zero_mem _
  | add a b _ _ iha ihb =>
    exact add_mem (iha (by omega)) (ihb (by omega))

/-- None of the generators `prothGen k n l` (`l ≤ n + r`) belongs to the submonoid generated by
the strictly smaller generators `{prothGen k n i | i < l}` when `2 ^ r < k`. -/
theorem prothGen_notMem_closure_Iio_of_le {k n r l : ℕ} (hk_lo : 2 ^ r < k) (hl : l ≤ n + r) :
    prothGen k n l ∉ AddSubmonoid.closure (prothGen k n '' Set.Iio l) := by
  intro hmem
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · have hemp : prothGen k n '' Set.Iio 0 = ∅ := by simp
    rw [hemp, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot] at hmem
    exact (prothGen_pos k n 0).ne' hmem
  · let T := AddSubmonoid.closure (prothGen k n '' Set.Iio l)
    have hpos_mem : ∀ m ∈ prothGen k n '' Set.Iio l, 0 < m := by
      rintro m ⟨i, _, rfl⟩
      exact prothGen_pos k n i
    have hstep : ∀ m ∈ prothGen k n '' Set.Iio l, 2 * m - 1 ∈ T := by
      rintro m ⟨i, hi, rfl⟩
      rw [Set.mem_Iio] at hi
      rw [← prothGen_succ]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
      · exact AddSubmonoid.subset_closure ⟨i + 1, Set.mem_Iio.mpr hlt, rfl⟩
      · rw [show i + 1 = l from heq]
        exact hmem
    have hclos := (double_sub_one_mem_closure_iff hpos_mem).mp hstep
    have htail : ∀ t : ℕ, prothGen k n (l + t) ∈ T := by
      intro t
      induction t with
      | zero => simpa using hmem
      | succ t ih =>
        rw [← add_assoc, prothGen_succ]
        exact hclos _ ih (prothGen_pos k n (l + t)).ne'
    have hnr : prothGen k n (n + r) ∈ T := by
      simpa [Nat.add_sub_of_le hl] using htail (n + r - l)
    have hmono : T ≤ AddSubmonoid.closure (prothGen k n '' Set.Iio (n + r)) :=
      AddSubmonoid.closure_mono (Set.image_mono (Set.Iio_subset_Iio hl))
    exact prothGen_add_notMem_closure_Iio hk_lo (hmono hnr)

/-- Every generator `prothGen k n l` with `l ≤ n + r` is a minimal generator of `prothSemigroup k n`
whenever `2 ^ r < k`. -/
theorem prothGen_mem_minimalGenerators {k n r l : ℕ} (hk_lo : 2 ^ r < k) (hl : l ≤ n + r) :
    prothGen k n l ∈ (prothSemigroup k n).minimalGenerators := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk_lo
  rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
  refine ⟨prothGen_mem_prothSemigroup k n l, prothGen_pos k n l, fun a ha b hb hap hbpos hsum ↦ ?_⟩
  have ha_sub : a ∈ AddSubmonoid.closure (prothGen k n '' Set.Iio l) :=
    mem_closure_Iio_of_lt hk ha (by omega)
  have hb_sub : b ∈ AddSubmonoid.closure (prothGen k n '' Set.Iio l) :=
    mem_closure_Iio_of_lt hk hb (by omega)
  exact prothGen_notMem_closure_Iio_of_le hk_lo hl
    (hsum ▸ add_mem ha_sub hb_sub)

/-- The minimal generating set of `prothSemigroup k n` is `{prothGen k n i | i ≤ n + r}` whenever
`0 < n` and `2 ^ r < k < 2 ^ (r + 1)`. -/
theorem minimalGenerators_prothSemigroup {k n r : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) :
    (prothSemigroup k n).minimalGenerators = prothGen k n '' Set.Iic (n + r) := by
  apply le_antisymm
  · exact AddSubmonoid.minimalGenerators_subset_of_closure_eq
      (prothSemigroup_eq_closure_Iic hn hk_lo hk_hi).symm
  · rintro _ ⟨l, hl, rfl⟩
    exact prothGen_mem_minimalGenerators hk_lo (Set.mem_Iic.mp hl)

/-- The set `{prothGen k n i | i ≤ n + r}` is the unique minimal generating set of
`prothSemigroup k n` (no proper subset generates `prothSemigroup k n`) whenever `0 < n` and
`2 ^ r < k < 2 ^ (r + 1)`. -/
theorem isMinimalGeneratingSet_prothSemigroup {k n r : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) :
    AddSubmonoid.closure (prothGen k n '' Set.Iic (n + r)) = prothSemigroup k n ∧
      ∀ B, B ⊂ prothGen k n '' Set.Iic (n + r) → AddSubmonoid.closure B ≠ prothSemigroup k n := by
  have hmin := minimalGenerators_prothSemigroup hn hk_lo hk_hi
  refine ⟨?_, fun B hB hclos ↦ hB.not_subset ?_⟩
  · rw [← hmin, AddSubmonoid.closure_minimalGenerators]
  · rw [← hmin]
    exact AddSubmonoid.minimalGenerators_subset_of_closure_eq hclos

/-- The embedding dimension `e(P_k(n))` equals `n + r + 1` whenever `0 < n` and
`2 ^ r < k < 2 ^ (r + 1)`. -/
theorem embeddingDimension_prothSemigroup {k n r : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) :
    (prothSemigroup k n).embeddingDimension = n + r + 1 := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk_lo
  rw [AddSubmonoid.embeddingDimension_def, minimalGenerators_prothSemigroup hn hk_lo hk_hi,
    Set.ncard_image_of_injective _ (prothGen_injective hk)]
  have hcoe : (Finset.range (n + r + 1) : Set ℕ) = Set.Iic (n + r) := by
    ext m
    simp [Set.mem_Iic]
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]

end MinimalGeneratorsAndEmbeddingDimension

section GeneratorExchangeRelations

/-- First generator exchange relation: for any `i > 0` and any `j : ℕ`,
`s_i + 2 * s_j = 2 * s_{i - 1} + s_{j + 1}`. -/
theorem prothGen_add_two_mul_eq {k n i j : ℕ} (hi : 0 < i) :
    prothGen k n i + 2 * prothGen k n j =
      2 * prothGen k n (i - 1) + prothGen k n (j + 1) := by
  have hi_eq := prothGen_add_one_eq_two_mul (k := k) (n := n) hi
  have hj_eq := two_mul_prothGen k n j
  omega

/-- Second generator exchange relation at the top generator `s_{n + r}`: for `0 < n`,
`2 ^ r < k < 2 ^ (r + 1)`, and `0 < i`,
`s_i + 2 * s_{n + r} = 2 * s_{i - 1} + α * s_0 + β * s_1`, where
`α = (k - 2 ^ r) * 2 ^ (n + 1) + 3` and `β = (2 ^ (r + 1) - k) * 2 ^ n - 2`. -/
theorem prothGen_add_two_mul_top_eq {k n r i : ℕ} (hn : 0 < n) (hk_lo : 2 ^ r < k)
    (hk_hi : k < 2 ^ (r + 1)) (hi : 0 < i) :
    prothGen k n i + 2 * prothGen k n (n + r) =
      2 * prothGen k n (i - 1) +
        ((k - 2 ^ r) * 2 ^ (n + 1) + 3) * prothGen k n 0 +
          ((2 ^ (r + 1) - k) * 2 ^ n - 2) * prothGen k n 1 := by
  have hi_eq := prothGen_add_one_eq_two_mul (k := k) (n := n) hi
  have htop := two_mul_prothGen_add_sub_one_eq hn hk_lo hk_hi
  have hpos : 1 ≤ 2 * prothGen k n (n + r) := by
    have := prothGen_pos k n (n + r)
    omega
  omega

end GeneratorExchangeRelations

section ConcreteWitnesses

/-- Benchmark witness `P_5(3)` (`k = 5, n = 3, r = 2`): `41` is a Proth number, `prothSemigroup 5 3`
is a proper numerical semigroup with multiplicity `41`, embedding dimension `6`, and minimal
generating set `{41, 81, 161, 321, 641, 1281}`. -/
theorem witness_prothSemigroup_five_three :
    IsProthNumber (prothNumber 5 3) ∧
      (prothSemigroup 5 3).IsNumericalSemigroup ∧
        prothSemigroup 5 3 ≠ ⊤ ∧
          (prothSemigroup 5 3).numericalMultiplicity = 41 ∧
            (prothSemigroup 5 3).embeddingDimension = 6 ∧
              (prothSemigroup 5 3).minimalGenerators =
                {41, 81, 161, 321, 641, 1281} := by
  have hn : (0 : ℕ) < 3 := by decide
  have hlo : (2 : ℕ) ^ 2 < 5 := by decide
  have hhi : (5 : ℕ) < 2 ^ (2 + 1) := by decide
  have hk : (0 : ℕ) < 5 := by decide
  refine ⟨isProthNumber_prothNumber hk hn ⟨2, by ring⟩ (by decide),
    isNumericalSemigroup_prothSemigroup 5 3, prothSemigroup_ne_top hk, ?_, ?_, ?_⟩
  · rw [numericalMultiplicity_prothSemigroup hk, prothGen_zero]
    decide
  · simpa using embeddingDimension_prothSemigroup hn hlo hhi
  · rw [minimalGenerators_prothSemigroup hn hlo hhi]
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [prothGen_def]
      interval_cases i <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨1, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨2, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨3, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨4, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨5, by decide, by rw [prothGen_def]; decide⟩

/-- Minimal `r = 1` benchmark witness `P_3(3)` (`k = 3, n = 3, r = 1`): `25` is a Proth number,
`prothSemigroup 3 3` is a proper numerical semigroup with multiplicity `25`, embedding dimension
`5`, and minimal generating set `{25, 49, 97, 193, 385}`. -/
theorem witness_prothSemigroup_three_three :
    IsProthNumber (prothNumber 3 3) ∧
      (prothSemigroup 3 3).IsNumericalSemigroup ∧
        prothSemigroup 3 3 ≠ ⊤ ∧
          (prothSemigroup 3 3).numericalMultiplicity = 25 ∧
            (prothSemigroup 3 3).embeddingDimension = 5 ∧
              (prothSemigroup 3 3).minimalGenerators =
                {25, 49, 97, 193, 385} := by
  have hn : (0 : ℕ) < 3 := by decide
  have hlo : (2 : ℕ) ^ 1 < 3 := by decide
  have hhi : (3 : ℕ) < 2 ^ (1 + 1) := by decide
  have hk : (0 : ℕ) < 3 := by decide
  refine ⟨isProthNumber_prothNumber hk hn ⟨1, by ring⟩ (by decide),
    isNumericalSemigroup_prothSemigroup 3 3, prothSemigroup_ne_top hk, ?_, ?_, ?_⟩
  · rw [numericalMultiplicity_prothSemigroup hk, prothGen_zero]
    decide
  · simpa using embeddingDimension_prothSemigroup hn hlo hhi
  · rw [minimalGenerators_prothSemigroup hn hlo hhi]
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [prothGen_def]
      interval_cases i <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨1, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨2, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨3, by decide, by rw [prothGen_def]; decide⟩
      · exact ⟨4, by decide, by rw [prothGen_def]; decide⟩

end ConcreteWitnesses

end Papers.arxiv_2311_12462
