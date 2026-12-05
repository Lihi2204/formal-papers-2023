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

public import Papers.arxiv_2311_12462.AperySet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Explicit Characterization of the Apéry Set of `P_{2^r + 1}(n)`

This module completes the formalization of Section 3 of Srivastava and Thakkar's paper
*"The Frobenius Problem for the Proth Numbers"* (`arXiv:2311.12462`), under standard Lean axioms.
Building on `Papers.arxiv_2311_12462.AperySet`, it proves the non-Apéry decomposition identities,
disjointness of the forbidden set `aperyForbidden n r` from `Ap(P_{2^r+1}(n), s_0)`, the exact
layer cardinalities `2 ^ (n + l)` and total forbidden cardinality `2 ^ (n + r) - 2 ^ n - 2`, and the
explicit Apéry-set characterization for all `2 ≤ n` and `1 ≤ r` (alongside the literal `2 ≤ r`
versions and explicit `n = 3, r = 1` counterexamples for the `r = 1` boundary case).

## Main declarations

- `Papers.arxiv_2311_12462.prothGen_add_top_sub_zero_eq`,
  `Papers.arxiv_2311_12462.prothGen_add_mid_add_top_sub_zero_eq`,
  `Papers.arxiv_2311_12462.prothGen_one_add_mid_add_top_sub_zero_eq`: non-Apéry decomposition
  identities and their semigroup-membership corollaries.
- `Papers.arxiv_2311_12462.aperyForbidden_disjoint_aperySet`,
  `Papers.arxiv_2311_12462.aperyForbiddenPaper_disjoint_aperySet`: disjointness of the
  repaired forbidden set (all `1 ≤ r`) and the literal paper set (`2 ≤ r`) from
  `Ap(P_{2^r+1}(n), s_0)`.
- `Papers.arxiv_2311_12462.aperyLayerE_ncard`,
  `Papers.arxiv_2311_12462.aperyForbidden_ncard`,
  `Papers.arxiv_2311_12462.aperyForbiddenPaper_ncard`: exact cardinalities of `E_l` and `F`.
- `Papers.arxiv_2311_12462.aperySet_prothSemigroup_eq`,
  `Papers.arxiv_2311_12462.aperySet_prothSemigroup_eq_paper`,
  `Papers.arxiv_2311_12462.exclAperySet_subset_aperySet`: exact characterization of
  `Ap(P_{2^r+1}(n), s_0)` and membership of the three excluded elements.
- `Papers.arxiv_2311_12462.counterexample_lemma_F_n3_r1`,
  `Papers.arxiv_2311_12462.counterexample_card_F_n3_r1`,
  `Papers.arxiv_2311_12462.counterexample_aperySet_n3_r1`: disproofs of the unadjusted
  `r = 1` statements at `n = 3, r = 1`.

## Source correspondence

Specification file: `TheFrobeniusProblemForTheProthNumbers.tex`.

- Section 3:
  - `\label{Not Apery}`: `prothGen_add_top_sub_zero_eq`, `prothGen_add_top_sub_zero_mem`,
    `prothGen_add_mid_add_top_sub_zero_eq`, `prothGen_add_mid_add_top_sub_zero_mem`,
    `prothGen_one_add_mid_add_top_sub_zero_eq`, `prothGen_one_add_mid_add_top_sub_zero_mem`.
  - `\label{F}`: `aperyForbidden_disjoint_aperySet`, `aperyForbiddenPaper_disjoint_aperySet`.
  - `\label{card-F}`: `aperyLayerE_ncard`, `aperyForbidden_ncard`,
    `aperyForbiddenPaper_ncard`.
  - `\label{Apery set}`: `aperySet_prothSemigroup_eq`, `aperySet_prothSemigroup_eq_paper`.

## Formalization Notes

At `r = 1`, the literal index range `0 ≤ l ≤ r - 2` in `F_2` is empty, while `F_1 = E_0` still
contains the three excluded elements `s_n + s_{n+1}`, `s_1 + s_n + s_{n+1}`, and
`2 * s_1 + s_n + s_{n+1}`, which actually belong to `Ap(P_3(n), s_0)`. Consequently, at `r = 1`
the literal union `F = F_1 ∪ F_2` is not disjoint from `Ap(P_3(n), s_0)`, has cardinality
`2 ^ n + 1 ≠ 2 ^ (n + 1) - 2 ^ n - 2`, and fails the literal formula of `\label{Apery set}`.
Subtracting `{s_1 + s_n + s_{n+r}, 2 * s_1 + s_n + s_{n+r}, s_n + s_{n+r}}` from the full union
`F_1 ∪ F_2` (implemented in `aperyForbidden`) repairs all three results for every `1 ≤ r`.
In addition, the proof of `\label{F}` omits the subcase `a_n = 2` in `E_0`, which is covered here
by `\label{Not Apery}(b)` at `i = n`.
-/

public section

namespace Papers.arxiv_2311_12462

section NotAperyIdentities

/-- Non-Apéry identity (a): for `2 ≤ n` and `1 ≤ l ≤ r`,
`s_{n+l} + s_{n+r} - s_0 = (2^{n+r} - 2^{n+l} + 2^{n+1} + 4) * s_0 + (2^{n+l} - 2^n - 3) * s_1`
in `P_{2^r+1}(n)`. -/
theorem prothGen_add_top_sub_zero_eq {n r l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) (hlr : l ≤ r) :
    prothGen (2 ^ r + 1) n (n + l) + prothGen (2 ^ r + 1) n (n + r) -
        prothGen (2 ^ r + 1) n 0 =
      (2 ^ (n + r) - 2 ^ (n + l) + 2 ^ (n + 1) + 4) * prothGen (2 ^ r + 1) n 0 +
        (2 ^ (n + l) - 2 ^ n - 3) * prothGen (2 ^ r + 1) n 1 := by
  have hk : 0 < 2 ^ r + 1 := Nat.succ_pos _
  have hs0 : prothGen (2 ^ r + 1) n 0 ≤
      prothGen (2 ^ r + 1) n (n + l) + prothGen (2 ^ r + 1) n (n + r) :=
    le_trans (prothGen_zero_le hk (n + l)) (Nat.le_add_right _ _)
  have hpow_lr : 2 ^ (n + l) ≤ 2 ^ (n + r) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_left hlr n)
  have h2n : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hpow_nl : 2 ^ n + 3 ≤ 2 ^ (n + l) := by
    have h1 : 2 ^ (n + 1) ≤ 2 ^ (n + l) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_left hl n)
    rw [pow_succ] at h1
    omega
  have h1 : 2 ^ n ≤ 2 ^ (n + l) := by omega
  have h2 : 3 ≤ 2 ^ (n + l) - 2 ^ n := by omega
  zify [hs0, hpow_lr, h1, h2]
  simp only [prothGen_def, add_zero]
  push_cast
  simp_rw [pow_add, pow_one]
  ring

/-- Semigroup membership corollary of `prothGen_add_top_sub_zero_eq`: for `2 ≤ n` and
`1 ≤ l ≤ r`, `s_{n+l} + s_{n+r} - s_0 ∈ P_{2^r+1}(n)`. -/
theorem prothGen_add_top_sub_zero_mem {n r l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) (hlr : l ≤ r) :
    prothGen (2 ^ r + 1) n (n + l) + prothGen (2 ^ r + 1) n (n + r) -
      prothGen (2 ^ r + 1) n 0 ∈ prothSemigroup (2 ^ r + 1) n := by
  rw [prothGen_add_top_sub_zero_eq hn hl hlr]
  refine (prothSemigroup (2 ^ r + 1) n).add_mem ?_ ?_
  · simpa [smul_eq_mul] using
      (prothSemigroup (2 ^ r + 1) n).nsmul_mem (prothGen_mem_prothSemigroup _ n 0) _
  · simpa [smul_eq_mul] using
      (prothSemigroup (2 ^ r + 1) n).nsmul_mem (prothGen_mem_prothSemigroup _ n 1) _

/-- Non-Apéry identity (b): for `2 ≤ i ≤ n`,
`s_i + s_n + s_{n+r} - s_0 = ((2^r+1) * 2^n + 2 - (2^i - 4)) * s_0 + (2^i - 4) * s_1`
in `P_{2^r+1}(n)`. -/
theorem prothGen_add_mid_add_top_sub_zero_eq {n r i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    prothGen (2 ^ r + 1) n i + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) -
        prothGen (2 ^ r + 1) n 0 =
      ((2 ^ r + 1) * 2 ^ n + 2 - (2 ^ i - 4)) * prothGen (2 ^ r + 1) n 0 +
        (2 ^ i - 4) * prothGen (2 ^ r + 1) n 1 := by
  have hk : 0 < 2 ^ r + 1 := Nat.succ_pos _
  have hs0 : prothGen (2 ^ r + 1) n 0 ≤
      prothGen (2 ^ r + 1) n i + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) :=
    le_trans (prothGen_zero_le hk i) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h2i : 4 ≤ 2 ^ i := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have h2in : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hin
  have h2n_le : 2 ^ n ≤ (2 ^ r + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hsub_le : 2 ^ i - 4 ≤ (2 ^ r + 1) * 2 ^ n + 2 := by omega
  zify [hs0, h2i, hsub_le]
  simp only [prothGen_def, add_zero]
  push_cast
  simp_rw [pow_add, pow_one]
  ring

/-- Semigroup membership corollary of `prothGen_add_mid_add_top_sub_zero_eq`: for `2 ≤ i ≤ n`,
`s_i + s_n + s_{n+r} - s_0 ∈ P_{2^r+1}(n)`. -/
theorem prothGen_add_mid_add_top_sub_zero_mem {n r i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    prothGen (2 ^ r + 1) n i + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) -
      prothGen (2 ^ r + 1) n 0 ∈ prothSemigroup (2 ^ r + 1) n := by
  rw [prothGen_add_mid_add_top_sub_zero_eq hi hin]
  refine (prothSemigroup (2 ^ r + 1) n).add_mem ?_ ?_
  · simpa [smul_eq_mul] using
      (prothSemigroup (2 ^ r + 1) n).nsmul_mem (prothGen_mem_prothSemigroup _ n 0) _
  · simpa [smul_eq_mul] using
      (prothSemigroup (2 ^ r + 1) n).nsmul_mem (prothGen_mem_prothSemigroup _ n 1) _

/-- Non-Apéry identity (c): for `2 ≤ i ≤ n`,
`s_1 + s_i + s_n + s_{n+r} - s_0 = ((2^r+1) * 2^n + 2 - (2^i - 4)) * s_0 + (2^i - 3) * s_1`
in `P_{2^r+1}(n)`. -/
theorem prothGen_one_add_mid_add_top_sub_zero_eq {n r i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n i + prothGen (2 ^ r + 1) n n +
        prothGen (2 ^ r + 1) n (n + r) - prothGen (2 ^ r + 1) n 0 =
      ((2 ^ r + 1) * 2 ^ n + 2 - (2 ^ i - 4)) * prothGen (2 ^ r + 1) n 0 +
        (2 ^ i - 3) * prothGen (2 ^ r + 1) n 1 := by
  have hk : 0 < 2 ^ r + 1 := Nat.succ_pos _
  have hs0 : prothGen (2 ^ r + 1) n 0 ≤
      prothGen (2 ^ r + 1) n i + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) :=
    le_trans (prothGen_zero_le hk i) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h2i : 4 ≤ 2 ^ i := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hmid := prothGen_add_mid_add_top_sub_zero_eq (r := r) hi hin
  have hcoef : (2 ^ i - 3) * prothGen (2 ^ r + 1) n 1 =
      (2 ^ i - 4) * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n 1 := by
    rw [show 2 ^ i - 3 = (2 ^ i - 4) + 1 by omega, add_mul, one_mul]
  omega

/-- Semigroup membership corollary of `prothGen_one_add_mid_add_top_sub_zero_eq`: for
`2 ≤ i ≤ n`, `s_1 + s_i + s_n + s_{n+r} - s_0 ∈ P_{2^r+1}(n)`. -/
theorem prothGen_one_add_mid_add_top_sub_zero_mem {n r i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n i + prothGen (2 ^ r + 1) n n +
      prothGen (2 ^ r + 1) n (n + r) - prothGen (2 ^ r + 1) n 0 ∈
        prothSemigroup (2 ^ r + 1) n := by
  rw [prothGen_one_add_mid_add_top_sub_zero_eq hi hin]
  refine (prothSemigroup (2 ^ r + 1) n).add_mem ?_ ?_
  · simpa [smul_eq_mul] using
      (prothSemigroup (2 ^ r + 1) n).nsmul_mem (prothGen_mem_prothSemigroup _ n 0) _
  · simpa [smul_eq_mul] using
      (prothSemigroup (2 ^ r + 1) n).nsmul_mem (prothGen_mem_prothSemigroup _ n 1) _

end NotAperyIdentities

section ForbiddenDisjointness

private lemma aperyTupleSum_mem_prothSemigroup (k n m : ℕ) (a : Fin m → ℕ) :
    aperyTupleSum k n m a ∈ prothSemigroup k n :=
  (prothSemigroup k n).sum_mem fun i _ ↦ by
    simpa [smul_eq_mul] using
      (prothSemigroup k n).nsmul_mem (prothGen_mem_prothSemigroup k n (i.1 + 1)) (a i)

private lemma aperyTupleSum_split {k n m : ℕ} (a b : Fin m → ℕ) (hb : ∀ i, b i ≤ a i) :
    aperyTupleSum k n m a =
      aperyTupleSum k n m (fun i ↦ a i - b i) + aperyTupleSum k n m b := by
  simp only [aperyTupleSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_mul, Nat.sub_add_cancel (hb i)]

private lemma notMem_aperySet_of_add_sub_zero_mem {n r s x rem : ℕ}
    (hrem : rem ∈ prothSemigroup (2 ^ r + 1) n)
    (hx0 : prothGen (2 ^ r + 1) n 0 ≤ x)
    (hxsub : x - prothGen (2 ^ r + 1) n 0 ∈ prothSemigroup (2 ^ r + 1) n)
    (heq : s = rem + x) :
    s ∉ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) := by
  intro hap
  have hs0 : prothGen (2 ^ r + 1) n 0 ≤ s := by omega
  have hsub : s - prothGen (2 ^ r + 1) n 0 = rem + (x - prothGen (2 ^ r + 1) n 0) := by omega
  exact (AddSubmonoid.mem_aperySet_iff_sub.mp hap).2 hs0
    (hsub ▸ (prothSemigroup (2 ^ r + 1) n).add_mem hrem hxsub)

private lemma notMem_aperySet_of_aperyLayerE_pos {n r l s : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (hlr : l < r) (hs : s ∈ aperyLayerE n r l) :
    s ∉ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) := by
  obtain ⟨a, _, htop, _, hmid, rfl⟩ := hs
  let iM : Fin (n + r) := ⟨n + l - 1, by omega⟩
  let iT : Fin (n + r) := ⟨n + r - 1, by omega⟩
  have hMT : iM ≠ iT := by simp [Fin.ext_iff, iM, iT]; omega
  let b : Fin (n + r) → ℕ := fun i ↦ if i = iM ∨ i = iT then 1 else 0
  have hle : ∀ i, b i ≤ a i := by
    intro i
    dsimp only [b]
    split_ifs with h
    · rcases h with rfl | rfl
      · change 1 ≤ a ⟨n + l - 1, _⟩
        rcases hmid (by omega) with h1 | h2 <;> omega
      · change 1 ≤ a ⟨n + r - 1, _⟩
        rw [htop (by omega)]
    · exact Nat.zero_le _
  have hsum_b : aperyTupleSum (2 ^ r + 1) n (n + r) b =
      prothGen (2 ^ r + 1) n (n + l) + prothGen (2 ^ r + 1) n (n + r) := by
    have hpt : ∀ i : Fin (n + r),
        b i * prothGen (2 ^ r + 1) n (i.1 + 1) =
          (if i = iM then prothGen (2 ^ r + 1) n (n + l) else 0) +
            (if i = iT then prothGen (2 ^ r + 1) n (n + r) else 0) := by
      intro i
      by_cases hiM : i = iM
      · subst hiM
        simp [b, hMT, iM, Nat.sub_add_cancel (by omega : 1 ≤ n + l)]
      · by_cases hiT : i = iT
        · subst hiT
          simp [b, hiM, iT, Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
        · simp [b, hiM, hiT]
    rw [aperyTupleSum_def]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsplit := aperyTupleSum_split (k := 2 ^ r + 1) (n := n) a b hle
  rw [hsum_b] at hsplit
  exact notMem_aperySet_of_add_sub_zero_mem (aperyTupleSum_mem_prothSemigroup _ _ _ _)
    (le_trans (prothGen_zero_le (Nat.succ_pos _) (n + l)) (Nat.le_add_right _ _))
    (prothGen_add_top_sub_zero_mem hn hl hlr.le) hsplit

private lemma notMem_aperySet_of_aperyLayerE_zero_sdiff {n r s : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hs : s ∈ aperyLayerE n r 0) (hne : s ∉ exclAperySet n r) :
    s ∉ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) := by
  obtain ⟨a, ha_mem, htop, hzero, hmid, rfl⟩ := hs
  simp only [add_zero] at hzero hmid
  let iN : Fin (n + r) := ⟨n - 1, by omega⟩
  let iT : Fin (n + r) := ⟨n + r - 1, by omega⟩
  have hNT : iN ≠ iT := by simp [Fin.ext_iff, iN, iT]; omega
  rcases hmid (by omega) with haN1 | haN2
  · by_cases hex : ∃ i : Fin (n + r), 1 ≤ i.1 ∧ i.1 < n - 1 ∧ a i ≠ 0
    · obtain ⟨i₀, hi0_ge, hi0_lt, hi0_ne⟩ := hex
      have hi0N : i₀ ≠ iN := by simp [Fin.ext_iff, iN]; omega
      have hi0T : i₀ ≠ iT := by simp [Fin.ext_iff, iT]; omega
      let b : Fin (n + r) → ℕ := fun i ↦ if i = i₀ ∨ i = iN ∨ i = iT then 1 else 0
      have hle : ∀ i, b i ≤ a i := by
        intro i
        dsimp only [b]
        split_ifs with h
        · rcases h with rfl | rfl | rfl
          · exact Nat.pos_of_ne_zero hi0_ne
          · change 1 ≤ a ⟨n - 1, _⟩; rw [haN1]
          · change 1 ≤ a ⟨n + r - 1, _⟩; rw [htop (by omega)]
        · exact Nat.zero_le _
      have hsum_b : aperyTupleSum (2 ^ r + 1) n (n + r) b =
          prothGen (2 ^ r + 1) n (i₀.1 + 1) + prothGen (2 ^ r + 1) n n +
            prothGen (2 ^ r + 1) n (n + r) := by
        have hpt : ∀ i : Fin (n + r),
            b i * prothGen (2 ^ r + 1) n (i.1 + 1) =
              (if i = i₀ then prothGen (2 ^ r + 1) n (i₀.1 + 1) else 0) +
                (if i = iN then prothGen (2 ^ r + 1) n n else 0) +
                (if i = iT then prothGen (2 ^ r + 1) n (n + r) else 0) := by
          intro i
          by_cases hi1 : i = i₀
          · subst hi1; simp [b, hi0N, hi0T]
          · by_cases hi2 : i = iN
            · subst hi2; simp [b, hi1, hNT, iN, Nat.sub_add_cancel (by omega : 1 ≤ n)]
            · by_cases hi3 : i = iT
              · subst hi3; simp [b, hi1, hi2, iT, Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
              · simp [b, hi1, hi2, hi3]
        rw [aperyTupleSum_def]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsplit := aperyTupleSum_split (k := 2 ^ r + 1) (n := n) a b hle
      rw [hsum_b] at hsplit
      exact notMem_aperySet_of_add_sub_zero_mem (aperyTupleSum_mem_prothSemigroup _ _ _ _)
        (le_trans (prothGen_zero_le (Nat.succ_pos _) (i₀.1 + 1))
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (prothGen_add_mid_add_top_sub_zero_mem (by omega) (by omega)) hsplit
    · push Not at hex
      let i0 : Fin (n + r) := ⟨0, by omega⟩
      have h0N : i0 ≠ iN := by simp [Fin.ext_iff, i0, iN]; omega
      have h0T : i0 ≠ iT := by simp [Fin.ext_iff, i0, iT]; omega
      have heq_sum : aperyTupleSum (2 ^ r + 1) n (n + r) a =
          a i0 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
            prothGen (2 ^ r + 1) n (n + r) := by
        have hpt : ∀ i : Fin (n + r),
            a i * prothGen (2 ^ r + 1) n (i.1 + 1) =
              (if i = i0 then a i0 * prothGen (2 ^ r + 1) n 1 else 0) +
                (if i = iN then prothGen (2 ^ r + 1) n n else 0) +
                (if i = iT then prothGen (2 ^ r + 1) n (n + r) else 0) := by
          intro i
          by_cases hi0 : i = i0
          · subst hi0; simp [h0N, h0T, i0]
          · have hi0' : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            by_cases hiN : i = iN
            · subst hiN
              simp only [hi0, ↓reduceIte, hNT, iN, Nat.sub_add_cancel (by omega : 1 ≤ n), haN1,
                one_mul, zero_add, add_zero]
            · have hiN' : i.1 ≠ n - 1 := fun h ↦ hiN (Fin.ext h)
              by_cases hiT : i = iT
              · subst hiT
                simp only [hi0, hiN, ↓reduceIte, iT, Nat.sub_add_cancel (by omega : 1 ≤ n + r),
                  htop (by omega), one_mul, zero_add]
              · have hiT' : i.1 ≠ n + r - 1 := fun h ↦ hiT (Fin.ext h)
                have hzero_i : a i = 0 := by
                  rcases Nat.lt_trichotomy i.1 (n - 1) with hlt | heq | hgt
                  · exact hex i hi0' hlt
                  · exact (hiN' heq).elim
                  · exact hzero i (by omega) (by omega)
                simp [hi0, hiN, hiT, hzero_i]
        rw [aperyTupleSum_def]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have ha0_le : a i0 ≤ 2 := ha_mem.1 i0
      rw [heq_sum] at hne
      interval_cases h0 : a i0
      · exact (hne (by simp [mem_exclAperySet_iff])).elim
      · exact (hne (by simp [mem_exclAperySet_iff])).elim
      · exact (hne (by simp [mem_exclAperySet_iff])).elim
  · have hzero_lt : ∀ i : Fin (n + r), i < iN → a i = 0 :=
      fun i hi ↦ ha_mem.2 i iN hi haN2
    have heq_sum : aperyTupleSum (2 ^ r + 1) n (n + r) a =
        prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n n +
          prothGen (2 ^ r + 1) n (n + r) := by
      have hpt : ∀ i : Fin (n + r),
          a i * prothGen (2 ^ r + 1) n (i.1 + 1) =
            (if i = iN then 2 * prothGen (2 ^ r + 1) n n else 0) +
              (if i = iT then prothGen (2 ^ r + 1) n (n + r) else 0) := by
        intro i
        by_cases hiN : i = iN
        · subst hiN; simp [hNT, iN, Nat.sub_add_cancel (by omega : 1 ≤ n), haN2]
        · have hiN' : i.1 ≠ n - 1 := fun h ↦ hiN (Fin.ext h)
          by_cases hiT : i = iT
          · subst hiT; simp [hiN, iT, Nat.sub_add_cancel (by omega : 1 ≤ n + r), htop (by omega)]
          · have hiT' : i.1 ≠ n + r - 1 := fun h ↦ hiT (Fin.ext h)
            have hzero_i : a i = 0 := by
              rcases Nat.lt_trichotomy i.1 (n - 1) with hlt | heq | hgt
              · exact hzero_lt i (Fin.lt_def.mpr hlt)
              · exact (hiN' heq).elim
              · exact hzero i (by omega) (by omega)
            simp [hiN, hiT, hzero_i]
      rw [aperyTupleSum_def]
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    exact notMem_aperySet_of_add_sub_zero_mem (zero_mem _)
      (le_trans (prothGen_zero_le (Nat.succ_pos _) n) (le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _)))
      (prothGen_add_mid_add_top_sub_zero_mem hn le_rfl) (by rw [heq_sum, zero_add])

/-- The repaired forbidden set `aperyForbidden n r` is disjoint from `Ap(P_{2^r+1}(n), s_0)` for
all `2 ≤ n` and `1 ≤ r`. -/
theorem aperyForbidden_disjoint_aperySet {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    Disjoint (aperyForbidden n r)
      ((prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)) := by
  rw [Set.disjoint_left]
  intro s hs hap
  rw [aperyForbidden_def, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion] at hs
  rcases hs with ⟨rfl | ⟨l, hl⟩, hne⟩
  · have hmem := prothGen_add_top_sub_zero_mem (n := n) (r := r) (l := r) hn hr le_rfl
    have heq : 2 * prothGen (2 ^ r + 1) n (n + r) =
        0 + (prothGen (2 ^ r + 1) n (n + r) + prothGen (2 ^ r + 1) n (n + r)) := by ring
    exact notMem_aperySet_of_add_sub_zero_mem (zero_mem _)
      (le_trans (prothGen_zero_le (Nat.succ_pos _) (n + r)) (Nat.le_add_right _ _))
      hmem heq hap
  · simp only [Set.mem_iUnion, exists_prop] at hl
    obtain ⟨hlr, hsl⟩ := hl
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · exact notMem_aperySet_of_aperyLayerE_zero_sdiff hn hr hsl hne hap
    · exact notMem_aperySet_of_aperyLayerE_pos hn hl_pos hlr hsl hap

/-- Whenever `2 ≤ n` and `2 ≤ r`, the paper's literal forbidden set `aperyForbiddenPaper n r` is
disjoint from `Ap(P_{2^r+1}(n), s_0)`. -/
theorem aperyForbiddenPaper_disjoint_aperySet {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    Disjoint (aperyForbiddenPaper n r)
      ((prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)) := by
  rw [aperyForbiddenPaper_eq_aperyForbidden hn hr]
  exact aperyForbidden_disjoint_aperySet hn (by omega)

end ForbiddenDisjointness

section ForbiddenCardinality

private def layerTuples (n r l : ℕ) : Set (Fin (n + r) → ℕ) :=
  {a ∈ aperyTupleSet (n + r) |
    (∀ h : n + r - 1 < n + r, a ⟨n + r - 1, h⟩ = 1) ∧
    (∀ i : Fin (n + r), n + l ≤ i.1 → i.1 < n + r - 1 → a i = 0) ∧
    (∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 1 ∨ a ⟨n + l - 1, h⟩ = 2)}

private lemma aperyLayerE_eq_image_layerTuples (n r l : ℕ) :
    aperyLayerE n r l = aperyTupleSum (2 ^ r + 1) n (n + r) '' layerTuples n r l := by
  ext s
  simp only [mem_aperyLayerE_iff, Set.mem_image, layerTuples, Set.mem_sep_iff]
  constructor
  · rintro ⟨a, ha, h1, h2, h3, rfl⟩
    exact ⟨a, ⟨ha, h1, h2, h3⟩, rfl⟩
  · rintro ⟨a, ⟨ha, h1, h2, h3⟩, rfl⟩
    exact ⟨a, ha, h1, h2, h3, rfl⟩

private def layerLift (n r l : ℕ) (t : Fin (n + l - 1) → ℕ) : Fin (n + r) → ℕ :=
  fun i ↦
    if h : i.1 < n + l - 1 then t ⟨i.1, h⟩
    else if i.1 = n + l - 1 then 1
    else if i.1 = n + r - 1 then 1
    else 0

private lemma bijOn_layerLift {n r l : ℕ} (hn : 1 ≤ n) (hl : l < r) :
    Set.BijOn (layerLift n r l) (aperyTupleSet (n + l - 1))
      {a ∈ layerTuples n r l | ∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 1} := by
  have h1 : 1 ≤ n + l := by omega
  have hlt_top : n + l - 1 < n + r - 1 := by omega
  refine ⟨fun t ht ↦ ?_, fun t₁ _ t₂ _ heq ↦ ?_, fun a ha ↦ ?_⟩
  · refine ⟨⟨⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩, fun h ↦ ?_, fun i hi1 hi2 ↦ ?_,
        fun h ↦ Or.inl ?_⟩, fun h ↦ ?_⟩
    · dsimp only [layerLift]
      split_ifs with hi
      · exact ht.1 ⟨i.1, hi⟩
      all_goals omega
    · dsimp only [layerLift] at hj ⊢
      split_ifs at hj with hj1 hj2 hj3
      · have hij1 : i.1 < n + l - 1 := lt_trans (Fin.lt_def.mp hij) hj1
        simp only [hij1, ↓reduceDIte]
        exact ht.2 ⟨i.1, hij1⟩ ⟨j.1, hj1⟩ (Fin.lt_def.mpr hij) hj
      · omega
      · omega
    · dsimp only [layerLift]
      split_ifs <;> omega
    · dsimp only [layerLift]
      split_ifs with hA hB hC <;> omega
    · dsimp only [layerLift]
      split_ifs <;> omega
    · dsimp only [layerLift]
      split_ifs <;> omega
  · ext i
    have hlt : i.1 < n + r := by omega
    have hpt := congrFun heq ⟨i.1, hlt⟩
    dsimp only [layerLift] at hpt
    simp only [i.2, ↓reduceDIte] at hpt
    exact hpt
  · refine ⟨fun i ↦ a ⟨i.1, by omega⟩, ⟨fun i ↦ ha.1.1.1 _, fun i j hij hj ↦ ?_⟩, ?_⟩
    · exact ha.1.1.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Fin.lt_def.mpr hij) hj
    · ext i
      dsimp only [layerLift]
      split_ifs with hi1 hi2 hi3
      · rfl
      · have heq : i = ⟨n + l - 1, by omega⟩ := Fin.ext hi2
        rw [heq, ha.2 (by omega)]
      · have heq : i = ⟨n + r - 1, by omega⟩ := Fin.ext hi3
        rw [heq, ha.1.2.1 (by omega)]
      · exact (ha.1.2.2.1 i (by omega) (by omega)).symm

private def layerTwoTuple (n r l : ℕ) : Fin (n + r) → ℕ :=
  fun i ↦
    if i.1 = n + l - 1 then 2
    else if i.1 = n + r - 1 then 1
    else 0

private lemma layerTwoTuple_eq_singleton {n r l : ℕ} (hn : 1 ≤ n) (hl : l < r) :
    {a ∈ layerTuples n r l | ∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 2} =
      {layerTwoTuple n r l} := by
  have h1 : 1 ≤ n + l := by omega
  have hlt_top : n + l - 1 < n + r - 1 := by omega
  ext a
  simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨ha_mem, ha_top, ha_zero, _⟩, ha_two⟩
    ext i
    dsimp only [layerTwoTuple]
    split_ifs with hi1 hi2
    · exact (Fin.ext hi1 : i = ⟨n + l - 1, by omega⟩) ▸ ha_two (by omega)
    · exact (Fin.ext hi2 : i = ⟨n + r - 1, by omega⟩) ▸ ha_top (by omega)
    · rcases lt_or_gt_of_ne hi1 with hlt | hgt
      · exact ha_mem.2 i ⟨n + l - 1, by omega⟩ (Fin.lt_def.mpr hlt) (ha_two (by omega))
      · exact ha_zero i (by omega) (by omega)
  · rintro rfl
    refine ⟨⟨⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩, fun h ↦ ?_, fun i hi1 hi2 ↦ ?_,
        fun h ↦ Or.inr ?_⟩, fun h ↦ ?_⟩
    · dsimp only [layerTwoTuple]; split_ifs <;> omega
    · dsimp only [layerTwoTuple] at hj ⊢
      split_ifs at hj with hj1 hj2
      · split_ifs <;> omega
      · omega
    · dsimp only [layerTwoTuple]; split_ifs <;> omega
    · dsimp only [layerTwoTuple]; split_ifs <;> omega
    · dsimp only [layerTwoTuple]; split_ifs <;> omega
    · dsimp only [layerTwoTuple]; split_ifs <;> omega

/-- Each layer `aperyLayerE n r l` (`1 ≤ n`, `l < r`) has cardinality `2 ^ (n + l)`. -/
theorem aperyLayerE_ncard {n r l : ℕ} (hn : 1 ≤ n) (hl : l < r) :
    (aperyLayerE n r l).ncard = 2 ^ (n + l) := by
  have hinj : Set.InjOn (aperyTupleSum (2 ^ r + 1) n (n + r)) (layerTuples n r l) :=
    (injOn_aperyTupleSum_proth n r).mono fun _ h ↦ h.1
  rw [aperyLayerE_eq_image_layerTuples, hinj.ncard_image]
  let T1 : Set (Fin (n + r) → ℕ) :=
    {a ∈ layerTuples n r l | ∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 1}
  let T2 : Set (Fin (n + r) → ℕ) :=
    {a ∈ layerTuples n r l | ∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 2}
  have hunion : T1 ∪ T2 = layerTuples n r l := by
    ext a
    simp only [T1, T2, Set.mem_union, Set.mem_sep_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      rcases ha.2.2.2 (by omega) with h1 | h2
      · exact Or.inl ⟨ha, fun _ ↦ h1⟩
      · exact Or.inr ⟨ha, fun _ ↦ h2⟩
  have hdisj : Disjoint T1 T2 := by
    rw [Set.disjoint_left]
    intro a ha1 ha2
    have h1 := ha1.2 (by omega)
    have h2 := ha2.2 (by omega)
    omega
  have hfin_lt : (layerTuples n r l).Finite :=
    (finite_aperyTupleSet (n + r)).subset fun _ h ↦ h.1
  have hfin1 : T1.Finite := hfin_lt.subset fun _ h ↦ h.1
  have hfin2 : T2.Finite := hfin_lt.subset fun _ h ↦ h.1
  have hcard1 : T1.ncard = 2 ^ (n + l) - 1 := by
    rw [← (bijOn_layerLift hn hl).ncard_eq, aperyTupleSet_ncard,
      Nat.sub_add_cancel (by omega : 1 ≤ n + l)]
  have hcard2 : T2.ncard = 1 := by
    rw [show T2 = {layerTwoTuple n r l} from layerTwoTuple_eq_singleton hn hl, Set.ncard_singleton]
  have hpow_pos : 1 ≤ 2 ^ (n + l) := Nat.one_le_two_pow
  rw [← hunion, Set.ncard_union_eq hdisj hfin1 hfin2, hcard1, hcard2]
  omega

private lemma finite_aperyLayerE (n r l : ℕ) : (aperyLayerE n r l).Finite := by
  rw [aperyLayerE_eq_image_layerTuples]
  have hfin : (layerTuples n r l).Finite :=
    (finite_aperyTupleSet (n + r)).subset fun _ h ↦ h.1
  exact hfin.image _

private lemma disjoint_aperyLayerE {n r l₁ l₂ : ℕ} (hn : 1 ≤ n) (hl : l₁ < l₂) (hl2 : l₂ < r) :
    Disjoint (aperyLayerE n r l₁) (aperyLayerE n r l₂) := by
  rw [Set.disjoint_left]
  intro s hs1 hs2
  obtain ⟨a, ha, _, ha_zero, _, rfl⟩ := hs1
  obtain ⟨b, hb, _, _, hb_mid, heq⟩ := hs2
  have htupl := injOn_aperyTupleSum_proth n r ha hb heq
  let idx : Fin (n + r) := ⟨n + l₂ - 1, by omega⟩
  have ha0 : a idx = 0 := ha_zero idx (by simp [idx]; omega) (by simp [idx]; omega)
  have hbi : b idx = 1 ∨ b idx = 2 := hb_mid (by omega)
  have hpt := congrFun htupl idx
  change a idx = b idx at hpt
  omega

private lemma notMem_iUnion_two_mul_top {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    2 * prothGen (2 ^ r + 1) n (n + r) ∉ ⋃ l ∈ Set.Iio r, aperyLayerE n r l := by
  simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop]
  rintro ⟨l, hlr, a, ha, ha_top, _, _, heq⟩
  let topT : Fin (n + r) → ℕ := Pi.single ⟨n + r - 1, by omega⟩ 2
  have htop_mem : topT ∈ aperyTupleSet (n + r) := by
    refine ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩
    · dsimp only [topT]
      by_cases heqi : i = ⟨n + r - 1, by omega⟩
      · simp [heqi]
      · simp [Pi.single_eq_of_ne heqi]
    · dsimp only [topT] at hj ⊢
      by_cases hjeq : j = ⟨n + r - 1, by omega⟩
      · have hine : i ≠ ⟨n + r - 1, by omega⟩ := hjeq ▸ hij.ne
        simp [Pi.single_eq_of_ne hine]
      · simp [Pi.single_eq_of_ne hjeq] at hj
  have htop_sum : aperyTupleSum (2 ^ r + 1) n (n + r) topT =
      2 * prothGen (2 ^ r + 1) n (n + r) := by
    let idx : Fin (n + r) := ⟨n + r - 1, by omega⟩
    rw [aperyTupleSum_def, Finset.sum_eq_single idx]
    · simp only [topT, idx, Pi.single_eq_same]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
    · intro j _ hj
      simp [topT, idx, Pi.single_eq_of_ne hj]
    · intro hnot
      exact (hnot (Finset.mem_univ idx)).elim
  have htupl := injOn_aperyTupleSum_proth n r htop_mem ha (htop_sum.trans heq)
  have hpt := congrFun htupl ⟨n + r - 1, by omega⟩
  have h1 := ha_top (by omega)
  dsimp only [topT] at hpt
  rw [Pi.single_eq_same] at hpt
  omega

private lemma biUnion_aperyLayerE_succ (n r m : ℕ) :
    (⋃ l ∈ Set.Iio (m + 1), aperyLayerE n r l) =
      (⋃ l ∈ Set.Iio m, aperyLayerE n r l) ∪ aperyLayerE n r m := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨l, hl, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
    · exact Or.inl ⟨l, hlt, hx⟩
    · exact Or.inr hx
  · rintro (⟨l, hl, hx⟩ | hx)
    · exact ⟨l, Nat.lt_succ_of_lt hl, hx⟩
    · exact ⟨m, Nat.lt_succ_self m, hx⟩

private lemma finite_biUnion_aperyLayerE (n r m : ℕ) :
    (⋃ l ∈ Set.Iio m, aperyLayerE n r l).Finite := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [biUnion_aperyLayerE_succ]
    exact ih.union (finite_aperyLayerE n r m)

private lemma ncard_biUnion_aperyLayerE_le {n r m : ℕ} (hn : 1 ≤ n) (hm : m ≤ r) :
    (⋃ l ∈ Set.Iio m, aperyLayerE n r l).ncard = 2 ^ (n + m) - 2 ^ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdisj :
        Disjoint (⋃ l ∈ Set.Iio m, aperyLayerE n r l) (aperyLayerE n r m) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hx1
      obtain ⟨l, hl, hxl⟩ := hx1
      exact (Set.disjoint_left.mp (disjoint_aperyLayerE hn hl (by omega : m < r))) hxl hx2
    rw [biUnion_aperyLayerE_succ,
      Set.ncard_union_eq hdisj (finite_biUnion_aperyLayerE n r m) (finite_aperyLayerE n r m),
      ih (Nat.le_of_succ_le hm), aperyLayerE_ncard hn (by omega : m < r)]
    have hpow_le : 2 ^ n ≤ 2 ^ (n + m) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right n m)
    rw [show n + (m + 1) = (n + m) + 1 by ring, pow_succ]
    omega

/-- The repaired forbidden set `aperyForbidden n r` has cardinality `2 ^ (n + r) - 2 ^ n - 2`
whenever `2 ≤ n` and `1 ≤ r`. -/
theorem aperyForbidden_ncard {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (aperyForbidden n r).ncard = 2 ^ (n + r) - 2 ^ n - 2 := by
  have hn1 : 1 ≤ n := by omega
  let U : Set ℕ := {2 * prothGen (2 ^ r + 1) n (n + r)} ∪ ⋃ l ∈ Set.Iio r, aperyLayerE n r l
  have hfin_uni : (⋃ l ∈ Set.Iio r, aperyLayerE n r l).Finite :=
    finite_biUnion_aperyLayerE n r r
  have hfinU : U.Finite := (Set.finite_singleton _).union hfin_uni
  have hU_card : U.ncard = 1 + (2 ^ (n + r) - 2 ^ n) := by
    dsimp only [U]
    rw [Set.singleton_union, Set.ncard_insert_of_notMem (notMem_iUnion_two_mul_top hn1 hr) hfin_uni,
      ncard_biUnion_aperyLayerE_le hn1 le_rfl]
    ring
  have hsub : exclAperySet n r ⊆ U := by
    intro x hx
    exact Set.mem_union_right _
      (Set.mem_biUnion (Set.mem_Iio.mpr hr) (exclAperySet_subset_aperyLayerE_zero hn hr hx))
  rw [aperyForbidden_def]
  change (U \ exclAperySet n r).ncard = 2 ^ (n + r) - 2 ^ n - 2
  rw [Set.ncard_sdiff' hsub hfinU, hU_card, exclAperySet_ncard]
  have h2n : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h2r : 2 ^ (n + 1) ≤ 2 ^ (n + r) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_left hr n)
  rw [pow_succ] at h2r
  omega

/-- Whenever `2 ≤ n` and `2 ≤ r`, the paper's literal forbidden set `aperyForbiddenPaper n r`
has cardinality `2 ^ (n + r) - 2 ^ n - 2`. -/
theorem aperyForbiddenPaper_ncard {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    (aperyForbiddenPaper n r).ncard = 2 ^ (n + r) - 2 ^ n - 2 := by
  rw [aperyForbiddenPaper_eq_aperyForbidden hn hr]
  exact aperyForbidden_ncard hn (by omega)

end ForbiddenCardinality

section AperySetTheorem

/-- Exact explicit characterization of the Apéry set `Ap(P_{2^r+1}(n), s_0)` for all `2 ≤ n`
and `1 ≤ r` (using the repaired forbidden set `aperyForbidden n r`). -/
theorem aperySet_prothSemigroup_eq {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) =
      (aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)) \
        aperyForbidden n r := by
  have hS := isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n
  have hs0_mem := prothGen_mem_prothSemigroup (2 ^ r + 1) n 0
  have hsub :
      (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) ⊆
        (aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)) \
          aperyForbidden n r := by
    refine Set.subset_sdiff.mpr ⟨aperySet_prothSemigroup_subset_image (by omega) hr, ?_⟩
    exact (aperyForbidden_disjoint_aperySet hn hr).symm
  have hfin_img : (aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)).Finite :=
    (finite_aperyTupleSet (n + r)).image _
  have hfin_rhs :
      ((aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)) \
        aperyForbidden n r).Finite :=
    hfin_img.sdiff
  have hcard_rhs :
      ((aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)) \
        aperyForbidden n r).ncard = prothGen (2 ^ r + 1) n 0 := by
    rw [Set.ncard_sdiff' (aperyForbidden_subset_image (by omega) hr) hfin_img,
      ncard_image_aperyTupleSum, aperyForbidden_ncard hn hr, prothGen_zero]
    have h1 : 1 ≤ 2 ^ (n + r + 1) := Nat.one_le_two_pow
    have h2n : 4 ≤ 2 ^ n := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have h2r : 2 ^ (n + 1) ≤ 2 ^ (n + r) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_left hr n)
    have hpow1 : 2 ^ (n + r + 1) = 2 * 2 ^ (n + r) := pow_succ' 2 (n + r)
    have hpow2 : (2 ^ r + 1) * 2 ^ n = 2 ^ (n + r) + 2 ^ n := by
      rw [add_mul, one_mul, mul_comm, ← pow_add]
    rw [pow_succ] at h2r
    rw [hpow1, hpow2]
    omega
  have hcard_lhs :
      ((prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)).ncard =
        prothGen (2 ^ r + 1) n 0 := by
    rw [← Nat.card_coe_set_eq, hS.natCard_aperySet hs0_mem]
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_lhs, hcard_rhs]) hfin_rhs

/-- Whenever `2 ≤ n` and `2 ≤ r`, the Apéry set `Ap(P_{2^r+1}(n), s_0)` satisfies the paper's
literal formula with `aperyForbiddenPaper n r`. -/
theorem aperySet_prothSemigroup_eq_paper {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) =
      (aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)) \
        aperyForbiddenPaper n r := by
  rw [aperyForbiddenPaper_eq_aperyForbidden hn hr]
  exact aperySet_prothSemigroup_eq hn (by omega)

/-- Membership characterization for `Ap(P_{2^r+1}(n), s_0)` whenever `2 ≤ n` and `1 ≤ r`. -/
theorem mem_aperySet_prothSemigroup_iff {n r s : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    s ∈ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) ↔
      (∃ a ∈ aperyTupleSet (n + r), s = aperyTupleSum (2 ^ r + 1) n (n + r) a) ∧
        s ∉ aperyForbidden n r := by
  rw [aperySet_prothSemigroup_eq hn hr, Set.mem_sdiff, Set.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
    exact ⟨⟨a, ha, rfl⟩, hnot⟩
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
    exact ⟨⟨a, ha, rfl⟩, hnot⟩

/-- All three excluded elements `{s_1 + s_n + s_{n+r}, 2 * s_1 + s_n + s_{n+r}, s_n + s_{n+r}}`
belong to `Ap(P_{2^r+1}(n), s_0)` for all `2 ≤ n` and `1 ≤ r`. -/
theorem exclAperySet_subset_aperySet {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    exclAperySet n r ⊆ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) := by
  intro x hx
  rw [aperySet_prothSemigroup_eq hn hr, Set.mem_sdiff]
  refine ⟨exclAperySet_subset_image hn hr hx, fun hforb ↦ ?_⟩
  rw [aperyForbidden_def, Set.mem_sdiff] at hforb
  exact hforb.2 hx

end AperySetTheorem

section ErrataCounterexamples

/-- At `n = 3, r = 1` (a valid Proth semigroup `P_3(3)` with `2 < 3`, `Odd 3`, `3 < 2 ^ 3`),
`s_3 + s_4 = 578` lies in both the paper's literal set `aperyForbiddenPaper 3 1` and
`Ap(P_3(3), 25)`, refuting disjointness at `r = 1`. -/
theorem counterexample_lemma_F_n3_r1 :
    IsProthNumber (prothNumber 3 3) ∧
      prothGen 3 3 3 + prothGen 3 3 4 ∈ aperyForbiddenPaper 3 1 ∧
      prothGen 3 3 3 + prothGen 3 3 4 ∈
        (prothSemigroup 3 3).aperySet (prothGen 3 3 0) ∧
      ¬ Disjoint (aperyForbiddenPaper 3 1)
        ((prothSemigroup 3 3).aperySet (prothGen 3 3 0)) := by
  have hproth : IsProthNumber (prothNumber 3 3) :=
    isProthNumber_prothNumber (by decide) (by decide) ⟨1, by ring⟩ (by decide)
  have hx_excl : prothGen 3 3 3 + prothGen 3 3 4 ∈ exclAperySet 3 1 := by
    rw [mem_exclAperySet_iff]
    right; right
    norm_num [prothGen_def]
  have hx_forb : prothGen 3 3 3 + prothGen 3 3 4 ∈ aperyForbiddenPaper 3 1 := by
    rw [aperyForbiddenPaper_def, aperyForbiddenF1_def]
    exact Or.inl (exclAperySet_subset_aperyLayerE_zero (by decide) le_rfl hx_excl)
  have hx_ap :
      prothGen 3 3 3 + prothGen 3 3 4 ∈
        (prothSemigroup 3 3).aperySet (prothGen 3 3 0) :=
    exclAperySet_subset_aperySet (by decide) le_rfl hx_excl
  refine ⟨hproth, hx_forb, hx_ap, fun hdisj ↦ ?_⟩
  exact Set.disjoint_left.mp hdisj hx_forb hx_ap

/-- At `n = 3, r = 1`, the paper's literal forbidden set `aperyForbiddenPaper 3 1` has
cardinality `9 ≠ 6 = 2 ^ (3 + 1) - 2 ^ 3 - 2`, refuting the literal cardinality formula at
`r = 1`. -/
theorem counterexample_card_F_n3_r1 :
    IsProthNumber (prothNumber 3 3) ∧
      (aperyForbiddenPaper 3 1).ncard = 9 ∧
      (aperyForbiddenPaper 3 1).ncard ≠ 2 ^ (3 + 1) - 2 ^ 3 - 2 := by
  have hproth : IsProthNumber (prothNumber 3 3) :=
    isProthNumber_prothNumber (by decide) (by decide) ⟨1, by ring⟩ (by decide)
  have hf2 : aperyForbiddenF2 3 1 = {2 * prothGen 3 3 4} := by
    rw [aperyForbiddenF2_def]
    have hemp : (⋃ l ∈ Set.Iio (1 - 1), aperyLayerE 3 1 l) = ∅ := by simp
    rw [hemp, Set.union_empty]
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, fun hexcl ↦ ?_⟩⟩
    subst hx
    rw [mem_exclAperySet_iff] at hexcl
    norm_num [prothGen_def] at hexcl
  have hpaper : aperyForbiddenPaper 3 1 =
      insert (2 * prothGen 3 3 4) (aperyLayerE 3 1 0) := by
    rw [aperyForbiddenPaper_def, aperyForbiddenF1_def, hf2, Set.union_comm, Set.singleton_union]
  have hnot : 2 * prothGen 3 3 4 ∉ aperyLayerE 3 1 0 := by
    intro hmem
    have hmemU : 2 * prothGen 3 3 4 ∈ ⋃ l ∈ Set.Iio 1, aperyLayerE 3 1 l :=
      Set.mem_biUnion (Set.mem_Iio.mpr one_pos) hmem
    exact notMem_iUnion_two_mul_top (by decide) le_rfl hmemU
  have hcard : (aperyForbiddenPaper 3 1).ncard = 9 := by
    rw [hpaper, Set.ncard_insert_of_notMem hnot (finite_aperyLayerE 3 1 0),
      aperyLayerE_ncard (by decide) one_pos]
    norm_num
  exact ⟨hproth, hcard, by omega⟩

/-- At `n = 3, r = 1`, `Ap(P_3(3), 25)` differs from the literal set difference with
`aperyForbiddenPaper 3 1`. -/
theorem counterexample_aperySet_n3_r1 :
    IsProthNumber (prothNumber 3 3) ∧
      (prothSemigroup 3 3).aperySet (prothGen 3 3 0) ≠
        (aperyTupleSum 3 3 (3 + 1) '' aperyTupleSet (3 + 1)) \
          aperyForbiddenPaper 3 1 := by
  obtain ⟨hproth, hx_forb, hx_ap, _⟩ := counterexample_lemma_F_n3_r1
  refine ⟨hproth, fun heq ↦ ?_⟩
  have hmem := heq ▸ hx_ap
  exact hmem.2 hx_forb

end ErrataCounterexamples

end Papers.arxiv_2311_12462
