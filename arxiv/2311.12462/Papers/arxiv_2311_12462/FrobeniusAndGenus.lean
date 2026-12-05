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

public import PaperLib.NumberTheory.NumericalSemigroup.AperyInvariants
public import Papers.arxiv_2311_12462.AperyCharacterization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Frobenius Number and Genus Lower Bound of `P_{2^r + 1}(n)`

This module formalizes Section 4 (and the Frobenius theorem stated in Section 1) of Srivastava and
Thakkar's paper *"The Frobenius Problem for the Proth Numbers"* (`arXiv:2311.12462`), under standard
Lean axioms.

Using the canonical residue-class minimum `(prothSemigroup k n).aperyMin (prothGen k n 0) i`
(representing `w(i)`, the least element of `P_k(n)` congruent to `i` modulo `s_0`), it proves the
monotonicity inequality `w(i + 1) ≤ w(i) + 1`, evaluates `w(2) = s_1 + s_n + s_{n+r}` and
`w(1) = 2*s_1 + s_n + s_{n+r}`, establishes `w(1) = max Ap(P_{2^r+1}(n), s_0)`, deduces the closed
Frobenius formula `F(P_{2^r+1}(n)) = 2*s_1 + s_n + s_{n+r} - s_0`, and proves the genus lower bound
`g(P_{2^r+1}(n)) ≥ (2^r + 1) * (2^{n+1} + 2^{2n-1} + 2^{2n+r-1} - 2^{n-1}) + 2` for all `2 ≤ n`
and `1 ≤ r`.

## Main declarations

- `Papers.arxiv_2311_12462.add_one_mem_prothSemigroup_of_not_modEq`,
  `Papers.arxiv_2311_12462.aperyMin_prothSemigroup_succ_le`: increment closure for elements not
  divisible by `s_0` and `w(i + 1) ≤ w(i) + 1`.
- `Papers.arxiv_2311_12462.aperyMin_prothSemigroup_two`,
  `Papers.arxiv_2311_12462.aperyMin_prothSemigroup_one`: exact evaluations of `w(2)` and `w(1)`
  via `AddSubmonoid.aperyMin`.
- `Papers.arxiv_2311_12462.aperyMin_prothSemigroup_one_eq_sSup_aperySet`,
  `Papers.arxiv_2311_12462.aperyMin_prothSemigroup_one_eq_max'_aperySet`: `w(1)` is the maximum
  element of `Ap(P_{2^r+1}(n), s_0)`.
- `Papers.arxiv_2311_12462.numericalFrobenius_prothSemigroup`,
  `Papers.arxiv_2311_12462.numericalFrobenius_prothSemigroup_nat`: Frobenius number formula
  `F(P_{2^r+1}(n)) = 2*s_1 + s_n + s_{n+r} - s_0`.
- `Papers.arxiv_2311_12462.numericalGenus_prothSemigroup_lower_bound`: genus lower bound.

## Source correspondence

Specification file: `TheFrobeniusProblemForTheProthNumbers.tex`.

- Section 1 (unlabelled main Frobenius theorem): `numericalFrobenius_prothSemigroup`.
- Section 3: `AddSubmonoid.aperyMin`,
  `AddSubmonoid.aperyMin_mem_aperySet`, `AddSubmonoid.toFinset_aperySet_eq_image_aperyMin`,
  `AddSubmonoid.aperySetEquivFin_symm_eq_aperyMin`.
- Section 4 (`\section{The Frobenius Problem}`):
  - `\label{relation}`: `add_one_mem_prothSemigroup_of_not_modEq`,
    `aperyMin_prothSemigroup_succ_le`, `aperyMin_prothSemigroup_le_add_sub`.
  - `\label{First-element}`: `aperyMin_prothSemigroup_two`, `aperyMin_prothSemigroup_one`,
    `aperyMin_prothSemigroup_one_sub_two`.
  - `\label{Max-Apery-set}`: `aperyMin_prothSemigroup_one_eq_sSup_aperySet`,
    `aperyMin_prothSemigroup_one_eq_max'_aperySet`.
  - `\label{Formula-Fobenius}` and `\label{Frobenius}`: `numericalFrobenius_prothSemigroup`,
    `numericalFrobenius_prothSemigroup_nat`.
  - `\label{Remark-Genus}` and unlabelled genus corollary:
    `numericalGenus_prothSemigroup_lower_bound`.

## Formalization Notes

None for Section 4 (beyond the `r = 1` Apéry-set correction in Section 3 on which
`\label{First-element}` depends).
-/

public section

namespace Papers.arxiv_2311_12462

section MonotonicityAndFirstElements

private lemma aperyMin_prothSemigroup_eq_of_mem_aperySet {k n i w : ℕ}
    (hw : w ∈ (prothSemigroup k n).aperySet (prothGen k n 0))
    (hmod : w ≡ i [MOD prothGen k n 0]) :
    (prothSemigroup k n).aperyMin (prothGen k n 0) i = w := by
  have hS := isNumericalSemigroup_prothSemigroup k n
  have hd := prothGen_mem_prothSemigroup k n 0
  have hd_pos := prothGen_pos k n 0
  rw [AddSubmonoid.aperyMin_eq_iff hS hd_pos]
  have hleast := (AddSubmonoid.mem_aperySet_iff_isLeast hd hd_pos).mp hw
  exact ⟨⟨hw.1, hmod⟩, fun t ⟨htS, htmod⟩ ↦ hleast.2 ⟨htS, htmod.trans hmod.symm⟩⟩

/-- If `s ∈ P_k(n)` satisfies `s ≢ 0 [MOD s_0]`, then `s + 1 ∈ P_k(n)`. -/
theorem add_one_mem_prothSemigroup_of_not_modEq {k n s : ℕ} (hs : s ∈ prothSemigroup k n)
    (hmod : ¬ s ≡ 0 [MOD prothGen k n 0]) :
    s + 1 ∈ prothSemigroup k n := by
  rw [prothSemigroup_def] at hs
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    cases j with
    | zero => exact (hmod (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)).elim
    | succ j' =>
      rw [prothGen_add_one_eq_two_mul (Nat.succ_pos j')]
      simpa [smul_eq_mul] using
        (prothSemigroup k n).nsmul_mem (prothGen_mem_prothSemigroup k n j') 2
  | zero => exact (hmod rfl).elim
  | add x y hx hy ihx ihy =>
    by_cases hxm : x ≡ 0 [MOD prothGen k n 0]
    · have hym : ¬ y ≡ 0 [MOD prothGen k n 0] := fun hym' ↦ by
        exact hmod (by simpa using hxm.add hym')
      rw [add_assoc]
      exact (prothSemigroup k n).add_mem hx (ihy hym)
    · rw [add_right_comm]
      exact (prothSemigroup k n).add_mem (ihx hxm) hy

/-- For `0 < k` and `1 ≤ i ≤ s_0 - 1`, `w(i + 1) ≤ w(i) + 1`. -/
theorem aperyMin_prothSemigroup_succ_le {k n i : ℕ} (hk : 0 < k) (hi1 : 1 ≤ i)
    (hi2 : i ≤ prothGen k n 0 - 1) :
    (prothSemigroup k n).aperyMin (prothGen k n 0) (i + 1) ≤
      (prothSemigroup k n).aperyMin (prothGen k n 0) i + 1 := by
  have hS := isNumericalSemigroup_prothSemigroup k n
  have hs0_pos := prothGen_pos k n 0
  have hs0_gt : 1 < prothGen k n 0 := one_lt_prothGen hk 0
  have hi_lt : i < prothGen k n 0 := by omega
  have hi_not_mod : ¬ i ≡ 0 [MOD prothGen k n 0] := by
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hi_lt]
    omega
  have hw_mod : (prothSemigroup k n).aperyMin (prothGen k n 0) i ≡ i [MOD prothGen k n 0] :=
    AddSubmonoid.aperyMin_modEq hS hs0_pos i
  have hw_not_mod :
      ¬ (prothSemigroup k n).aperyMin (prothGen k n 0) i ≡ 0 [MOD prothGen k n 0] :=
    fun h ↦ hi_not_mod (hw_mod.symm.trans h)
  have hw_succ_mem :
      (prothSemigroup k n).aperyMin (prothGen k n 0) i + 1 ∈ prothSemigroup k n :=
    add_one_mem_prothSemigroup_of_not_modEq (AddSubmonoid.aperyMin_mem hS hs0_pos i) hw_not_mod
  exact AddSubmonoid.aperyMin_le hw_succ_mem (hw_mod.add_right 1)

/-- For `0 < k` and `2 ≤ j ≤ s_0 - 1`, `w(j) ≤ w(2) + (j - 2)`. -/
theorem aperyMin_prothSemigroup_le_add_sub {k n j : ℕ} (hk : 0 < k) (hj2 : 2 ≤ j)
    (hj_le : j ≤ prothGen k n 0 - 1) :
    (prothSemigroup k n).aperyMin (prothGen k n 0) j ≤
      (prothSemigroup k n).aperyMin (prothGen k n 0) 2 + (j - 2) := by
  induction j, hj2 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm1 : 1 ≤ m := by omega
    have hm_le : m ≤ prothGen k n 0 - 1 := by omega
    have hstep := aperyMin_prothSemigroup_succ_le (n := n) hk hm1 hm_le
    have hih := ih hm_le
    omega

/-- Algebraic congruence identity `(s_1 + s_n + s_{n+r}) - 2 = s_0 ^ 2` for `k = 2^r + 1`. -/
theorem prothGen_one_add_mid_add_top_sub_two_eq (n r : ℕ) :
    prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) - 2 =
      (prothGen (2 ^ r + 1) n 0) ^ 2 := by
  have h2 : 2 ≤ prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
      prothGen (2 ^ r + 1) n (n + r) := by
    have := prothGen_pos (2 ^ r + 1) n 1
    have := prothGen_pos (2 ^ r + 1) n n
    omega
  zify [h2]
  simp only [prothGen_def, add_zero]
  push_cast
  simp_rw [pow_add, pow_one]
  ring

/-- Algebraic congruence identity `(2 * s_1 + s_n + s_{n+r}) - 1 = s_0 ^ 2 + 2 * s_0` for
`k = 2^r + 1`. -/
theorem two_mul_prothGen_one_add_mid_add_top_sub_one_eq (n r : ℕ) :
    2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) - 1 =
      (prothGen (2 ^ r + 1) n 0) ^ 2 + 2 * prothGen (2 ^ r + 1) n 0 := by
  have h := prothGen_one_add_mid_add_top_sub_two_eq n r
  have hs : 2 * prothGen (2 ^ r + 1) n 0 = prothGen (2 ^ r + 1) n 1 + 1 :=
    two_mul_prothGen (2 ^ r + 1) n 0
  have h1 := prothGen_pos (2 ^ r + 1) n 1
  have h2 := prothGen_pos (2 ^ r + 1) n n
  have h3 := prothGen_pos (2 ^ r + 1) n (n + r)
  rw [← h]
  omega

/-- For `2 ≤ n` and `1 ≤ r`, `w(2) = s_1 + s_n + s_{n+r}` in `P_{2^r+1}(n)`. -/
theorem aperyMin_prothSemigroup_two {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperyMin (prothGen (2 ^ r + 1) n 0) 2 =
      prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) := by
  let w := prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r)
  have hw_excl : w ∈ exclAperySet n r := by
    rw [mem_exclAperySet_iff]
    exact Or.inl rfl
  have hw_ap := exclAperySet_subset_aperySet hn hr hw_excl
  have hsq := prothGen_one_add_mid_add_top_sub_two_eq n r
  have h2le : 2 ≤ w := by
    have := prothGen_pos (2 ^ r + 1) n 1
    have := prothGen_pos (2 ^ r + 1) n n
    omega
  have hmod : w ≡ 2 [MOD prothGen (2 ^ r + 1) n 0] := by
    have hw_eq : w = (prothGen (2 ^ r + 1) n 0) ^ 2 + 2 := by
      dsimp only [w]
      omega
    rw [hw_eq, sq]
    simp [Nat.ModEq, Nat.add_mod]
  exact aperyMin_prothSemigroup_eq_of_mem_aperySet hw_ap hmod

/-- For `2 ≤ n` and `1 ≤ r`, `w(1) = 2 * s_1 + s_n + s_{n+r}` in `P_{2^r+1}(n)`. -/
theorem aperyMin_prothSemigroup_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperyMin (prothGen (2 ^ r + 1) n 0) 1 =
      2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
        prothGen (2 ^ r + 1) n (n + r) := by
  let w := 2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
    prothGen (2 ^ r + 1) n (n + r)
  have hw_excl : w ∈ exclAperySet n r := by
    rw [mem_exclAperySet_iff]
    exact Or.inr (Or.inl rfl)
  have hw_ap := exclAperySet_subset_aperySet hn hr hw_excl
  have hsq := two_mul_prothGen_one_add_mid_add_top_sub_one_eq n r
  have h1le : 1 ≤ w := by
    have := prothGen_pos (2 ^ r + 1) n 1
    omega
  have hmod : w ≡ 1 [MOD prothGen (2 ^ r + 1) n 0] := by
    have hw_eq : w = (prothGen (2 ^ r + 1) n 0) ^ 2 + 2 * prothGen (2 ^ r + 1) n 0 + 1 := by
      dsimp only [w]
      omega
    rw [hw_eq, sq, add_assoc]
    simp [Nat.ModEq, Nat.add_mod]
  exact aperyMin_prothSemigroup_eq_of_mem_aperySet hw_ap hmod

/-- Difference `w(1) - w(2) = s_1` for `2 ≤ n` and `1 ≤ r`. -/
theorem aperyMin_prothSemigroup_one_sub_two {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperyMin (prothGen (2 ^ r + 1) n 0) 1 -
        (prothSemigroup (2 ^ r + 1) n).aperyMin (prothGen (2 ^ r + 1) n 0) 2 =
      prothGen (2 ^ r + 1) n 1 := by
  rw [aperyMin_prothSemigroup_one hn hr, aperyMin_prothSemigroup_two hn hr]
  omega

end MonotonicityAndFirstElements

section FrobeniusAndGenus

private lemma s0_ge_four {n r : ℕ} (hn : 2 ≤ n) :
    4 ≤ prothGen (2 ^ r + 1) n 0 := by
  rw [prothGen_zero]
  have h2n : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hmul : 4 ≤ (2 ^ r + 1) * 2 ^ n := by
    calc
      4 = 1 * 4 := by ring
      _ ≤ (2 ^ r + 1) * 2 ^ n := Nat.mul_le_mul (Nat.succ_pos _) h2n
  omega

/-- For `2 ≤ n` and `1 ≤ r`, `w(1)` is the supremum of `Ap(P_{2^r+1}(n), s_0)`. -/
theorem aperyMin_prothSemigroup_one_eq_sSup_aperySet {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperyMin (prothGen (2 ^ r + 1) n 0) 1 =
      sSup ((prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)) := by
  let k := 2 ^ r + 1
  let s0 := prothGen k n 0
  let s1 := prothGen k n 1
  let S := prothSemigroup k n
  have hS := isNumericalSemigroup_prothSemigroup k n
  have hk : 0 < k := Nat.succ_pos _
  have hs0_mem := prothGen_mem_prothSemigroup k n 0
  have hs0_pos := prothGen_pos k n 0
  have hs0_ge4 : 4 ≤ s0 := s0_ge_four hn
  have hs0_lt_s1 : s0 < s1 := prothGen_strictMono hk zero_lt_one
  have hs1_pos : 0 < s1 := prothGen_pos k n 1
  have hw1_ap : S.aperyMin s0 1 ∈ S.aperySet s0 :=
    AddSubmonoid.aperyMin_mem_aperySet hS hs0_mem hs0_pos 1
  have hdiff : S.aperyMin s0 1 - S.aperyMin s0 2 = s1 :=
    aperyMin_prothSemigroup_one_sub_two hn hr
  change S.aperyMin s0 1 = sSup (S.aperySet s0)
  apply le_antisymm
  · exact le_csSup (hS.finite_aperySet s0).bddAbove hw1_ap
  · refine csSup_le ⟨0, AddSubmonoid.zero_mem_aperySet S hs0_pos⟩ fun w hw ↦ ?_
    have hw_eq : S.aperyMin s0 (w % s0) = w :=
      aperyMin_prothSemigroup_eq_of_mem_aperySet hw (Nat.mod_modEq w s0).symm
    rw [← hw_eq]
    have hj_lt : w % s0 < s0 := Nat.mod_lt w hs0_pos
    rcases lt_trichotomy (w % s0) 1 with hj0 | hj1 | hj_gt1
    · have h0 : w % s0 = 0 := by omega
      rw [h0, AddSubmonoid.aperyMin_zero_right]
      exact Nat.zero_le _
    · rw [hj1]
    · rcases eq_or_lt_of_le (show 2 ≤ w % s0 by omega) with hj2 | hj_gt2
      · rw [← hj2]
        omega
      · have hle : S.aperyMin s0 (w % s0) ≤ S.aperyMin s0 2 + (w % s0 - 2) :=
          aperyMin_prothSemigroup_le_add_sub (k := k) (n := n) hk (by omega) (by omega)
        omega

/-- Finset-maximum form: for `2 ≤ n` and `1 ≤ r`, `w(1)` is the maximum element of
`Ap(P_{2^r+1}(n), s_0)`. -/
theorem aperyMin_prothSemigroup_one_eq_max'_aperySet {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperyMin (prothGen (2 ^ r + 1) n 0) 1 =
      ((isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n).finite_aperySet
        (prothGen (2 ^ r + 1) n 0)).toFinset.max'
        ⟨0, by simp [AddSubmonoid.zero_mem_aperySet _ (prothGen_pos _ n 0)]⟩ := by
  have hS := isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n
  have hs0 := prothGen_pos (2 ^ r + 1) n 0
  have hfin : (hS.finite_aperySet (prothGen (2 ^ r + 1) n 0)).toFinset.Nonempty :=
    ⟨0, by simp [AddSubmonoid.zero_mem_aperySet _ hs0]⟩
  rw [aperyMin_prothSemigroup_one_eq_sSup_aperySet hn hr]
  apply le_antisymm
  · exact csSup_le ⟨0, AddSubmonoid.zero_mem_aperySet _ hs0⟩ fun x hx ↦
      Finset.le_max' _ _ ((hS.finite_aperySet _).mem_toFinset.mpr hx)
  · exact le_csSup (hS.finite_aperySet _).bddAbove
      ((hS.finite_aperySet _).mem_toFinset.mp (Finset.max'_mem _ hfin))

/-- **Frobenius number of `P_{2^r+1}(n)`**: for `2 ≤ n` and `1 ≤ r`,
`F(P_{2^r+1}(n)) = 2 * s_1 + s_n + s_{n+r} - s_0`. -/
theorem numericalFrobenius_prothSemigroup {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).numericalFrobenius =
      ((2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
        prothGen (2 ^ r + 1) n (n + r) : ℕ) : ℤ) - prothGen (2 ^ r + 1) n 0 := by
  rw [AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub
      (isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n)
      (prothGen_mem_prothSemigroup (2 ^ r + 1) n 0) (prothGen_pos (2 ^ r + 1) n 0),
    ← aperyMin_prothSemigroup_one_eq_sSup_aperySet hn hr, aperyMin_prothSemigroup_one hn hr]

/-- Natural-number Frobenius number of `P_{2^r+1}(n)` for `2 ≤ n` and `1 ≤ r`. -/
theorem numericalFrobenius_prothSemigroup_nat {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).numericalFrobenius.toNat =
      2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
        prothGen (2 ^ r + 1) n (n + r) - prothGen (2 ^ r + 1) n 0 := by
  have hF := numericalFrobenius_prothSemigroup hn hr
  have hs0 : prothGen (2 ^ r + 1) n 0 ≤ prothGen (2 ^ r + 1) n 1 :=
    prothGen_zero_le (Nat.succ_pos _) 1
  omega

/-- Lower bound on the genus of `P_{2^r+1}(n)`: for `2 ≤ n` and `1 ≤ r`, letting `k = 2^r + 1`,
`g(P_{2^r+1}(n)) ≥ k * (2^{n+1} + 2^{2n-1} + 2^{2n+r-1} - 2^{n-1}) + 2`. -/
theorem numericalGenus_prothSemigroup_lower_bound {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (2 ^ r + 1) *
        (2 ^ (n + 1) + 2 ^ (2 * n - 1) + 2 ^ (2 * n + r - 1) - 2 ^ (n - 1)) + 2 ≤
      (prothSemigroup (2 ^ r + 1) n).numericalGenus := by
  have hgreuel :=
    AddSubmonoid.numericalConductor_le_two_mul_numericalGenus
      (isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n)
  have hF := numericalFrobenius_prothSemigroup hn hr
  have hadd := AddSubmonoid.numericalFrobenius_add_one (prothSemigroup (2 ^ r + 1) n)
  have hs0 : prothGen (2 ^ r + 1) n 0 ≤ prothGen (2 ^ r + 1) n 1 :=
    prothGen_zero_le (Nat.succ_pos _) 1
  have hc_eq : (prothSemigroup (2 ^ r + 1) n).numericalConductor =
      2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
        prothGen (2 ^ r + 1) n (n + r) - prothGen (2 ^ r + 1) n 0 + 1 := by
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub_le : 2 ^ ((m + 1) - 1) ≤
      2 ^ ((m + 1) + 1) + 2 ^ (2 * (m + 1) - 1) + 2 ^ (2 * (m + 1) + r - 1) := by
    calc
      2 ^ ((m + 1) - 1) = 2 ^ m := by rw [Nat.add_sub_cancel]
      _ ≤ 2 ^ (2 * (m + 1) - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      _ ≤ 2 ^ ((m + 1) + 1) + 2 ^ (2 * (m + 1) - 1) + 2 ^ (2 * (m + 1) + r - 1) :=
        le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hs_le : prothGen (2 ^ r + 1) (m + 1) 0 ≤
      2 * prothGen (2 ^ r + 1) (m + 1) 1 + prothGen (2 ^ r + 1) (m + 1) (m + 1) +
        prothGen (2 ^ r + 1) (m + 1) ((m + 1) + r) := by
    omega
  have hmul2 : 2 * ((2 ^ r + 1) *
        (2 ^ ((m + 1) + 1) + 2 ^ (2 * (m + 1) - 1) + 2 ^ (2 * (m + 1) + r - 1) -
          2 ^ ((m + 1) - 1)) + 2) =
      (prothSemigroup (2 ^ r + 1) (m + 1)).numericalConductor := by
    rw [hc_eq]
    zify [hsub_le, hs_le]
    rw [show (m + 1) - 1 = m by omega, show 2 * (m + 1) - 1 = m + m + 1 by omega,
      show 2 * (m + 1) + r - 1 = m + m + r + 1 by omega]
    simp only [prothGen_def, add_zero]
    push_cast
    simp_rw [pow_add, pow_one]
    ring
  omega

end FrobeniusAndGenus

end Papers.arxiv_2311_12462
