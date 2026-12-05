/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Béhani, "Linear dynamics of an
   operator associated to the Collatz map", arXiv:2303.03203, https://arxiv.org/abs/2303.03203v1,
   DOI: https://doi.org/10.1090/proc/16627. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Real

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-!
# The Collatz Map, Exact Preimages, Orbit Sequences, and Affine Preimage Polynomials

Arithmetic foundations for the modified Collatz map $T$ on $\mathbb{N}$: basic evaluations,
exact finite preimages `collatzPreimageOne` and `collatzPreimage`, disjointness of Neklyudov
exponent families, explicit 1-indexed orbit-sequence triples `seqTripleOne` and `seqTripleTwo`,
and the affine polynomial recursion `collatzPreimagePolys` computing the Bergman operator-norm
suprema $\sup_{k \ge 3} \sum_{T^n(j) = k} (j + 1) / (k + 1)$.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2303_03203`:

- **Collatz maps**: `collatzZero`, `collatz`, `collatzZero_def`, `collatz_def`,
  `collatzZero_eventually_one_iff_collatz`, `collatz_iterate_mul_two_pow`, `collatz_pow_two_succ`,
  `collatz_mem_powTwo_of_mem`, `collatz_iterate_mem_powTwo_of_mem`, `collatz_lt_three_iff`,
  `three_le_collatz_iff`, `collatz_iterate_lt_three_of_lt_three`,
  `three_le_of_three_le_collatz_iterate`.
- **Exact finite preimages & Neklyudov exponents**: `collatzPreimageOne`, `collatzPreimage`,
  `mem_collatzPreimageOne_iff`, `mem_collatzPreimage_iff`, `three_le_of_mem_collatzPreimage`,
  `mul_two_pow_mem_collatzPreimage`, `collatzPreimage_nonempty`, `disjoint_collatzPreimage`,
  `collatzPreimageOne_three_mul`, `collatzPreimageOne_three_mul_add_one`,
  `collatzPreimageOne_three_mul_add_two`, `neklyudov_exponents_disjoint`,
  `strictMono_mul_two_pow`.
- **Orbit sequence triples**: `exists_odd_mul_two_pow`, `seqTripleOne` (`seqTripleOne_init`,
  `seqTripleOne_m_pos`, `seqTripleOne_iterate`, `seqTripleOne_j_gt_iff`,
  `seqTripleOne_step_not_powTwo`, `seqTripleOne_step_powTwo`, `seqTripleOne_dichotomy`,
  `seqTripleOne_strictMono_of_orbit_disjoint`, `seqTripleOne_exists_powTwo_of_orbit_hits`), and
  `seqTripleTwo` with the corresponding API.
- **Affine preimage polynomials**: `collatzPreimagePolys`, `collatzModOffset`,
  `collatzPreimagePolys_spec`, `collatzPreimagePolys_sum_eq`, `collatzPreimagePolys_term_le`,
  `collatzPreimagePolys_tendsto_sum`, `sSup_collatzPreimage_bergman_eq_max_polys`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.03203`):
- Section 1 (`lines 120–145`): definitions of $T_0$ (`collatzZero`) and $T$ (`collatz`), and
  orbit-termination equivalence `collatzZero_eventually_one_iff_collatz`.
- Proposition  (`lines 319–440`): exact preimages `collatzPreimageOne` and
  `collatzPreimage` and 1-step congruence decomposition.
- Proposition  (`lines 585–690`): Neklyudov exponent disjointness.
- Lemmas  (`lines 723–920`) and  (`lines 1179–1235`):
  `seqTripleOne` and `seqTripleTwo`.
- Section 4 Bergman iterate-norm proposition (`lines 2168–2274`): `collatzPreimagePolys`,
  `collatzModOffset`, and `sSup_collatzPreimage_bergman_eq_max_polys`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03203

open Filter Topology

/-! ### Section 1: The Collatz maps $T_0$ and $T$ -/

/-- The classical Collatz map $T_0(n) = n / 2$ for even $n$ and $T_0(n) = 3n + 1$ for odd $n$. -/
abbrev collatzZero : ℕ → ℕ := Nat.collatzClassicStep

/-- Definitional expansion of `collatzZero`. -/
theorem collatzZero_def (n : ℕ) :
    collatzZero n = if Even n then n / 2 else 3 * n + 1 :=
  Nat.collatzClassicStep_def n

theorem collatzZero_two_mul (m : ℕ) : collatzZero (2 * m) = m :=
  Nat.collatzClassicStep_two_mul m

theorem collatzZero_two_mul_add_one (m : ℕ) : collatzZero (2 * m + 1) = 6 * m + 4 :=
  Nat.collatzClassicStep_two_mul_add_one m

/-- The modified Collatz map $T(n) = n / 2$ for even $n$ and $(3n + 1) / 2$ for odd $n$. -/
abbrev collatz : ℕ → ℕ := PaperLib.Nat.collatzStep

/-- Definitional expansion of `collatz`. -/
theorem collatz_def (n : ℕ) :
    collatz n = if Even n then n / 2 else (3 * n + 1) / 2 :=
  PaperLib.Nat.collatzStep_def n

theorem collatz_two_mul (m : ℕ) : collatz (2 * m) = m :=
  PaperLib.Nat.collatzStep_two_mul m

@[simp]
theorem collatz_mul_two (m : ℕ) : collatz (m * 2) = m := by
  rw [Nat.mul_comm, collatz_two_mul]

theorem collatz_two_mul_add_one (m : ℕ) : collatz (2 * m + 1) = 3 * m + 2 :=
  PaperLib.Nat.collatzStep_two_mul_add_one m

theorem collatz_zero : collatz 0 = 0 := PaperLib.Nat.collatzStep_zero
theorem collatz_one : collatz 1 = 2 := PaperLib.Nat.collatzStep_one
theorem collatz_two : collatz 2 = 1 := PaperLib.Nat.collatzStep_two
@[simp] theorem collatz_three : collatz 3 = 5 := by simpa using collatz_two_mul_add_one 1
@[simp] theorem collatz_four : collatz 4 = 2 := by simpa using collatz_two_mul 2
@[simp] theorem collatz_five : collatz 5 = 8 := by simpa using collatz_two_mul_add_one 2

/-- Equivalence of eventual termination at `1` between `collatzZero` ($T_0$) and `collatz` ($T$)
for all `n ≥ 1` (`main.tex`, line 140). -/
theorem collatzZero_eventually_one_iff_collatz {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, collatzZero^[k] n = 1) ↔ (∃ k : ℕ, collatz^[k] n = 1) :=
  Nat.exists_iterate_collatzClassicStep_eq_one_iff hn

/-- Iterating `collatz` $n$ times on $k \cdot 2^n$ recovers $k$. -/
theorem collatz_iterate_mul_two_pow (k n : ℕ) : collatz^[n] (k * 2 ^ n) = k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, pow_succ, ← mul_assoc, collatz_mul_two, ih]

/-- Applying `collatz` to $2^{n + 1}$ yields $2^n$. -/
@[simp]
theorem collatz_pow_two_succ (n : ℕ) : collatz (2 ^ (n + 1)) = 2 ^ n :=
  Nat.collatzStep_two_pow_succ n

/-- The set of powers of $2$ is forward-invariant under `collatz`. -/
theorem collatz_mem_powTwo_of_mem {k : ℕ} (hk : ∃ i : ℕ, k = 2 ^ i) :
    ∃ i : ℕ, collatz k = 2 ^ i := by
  rcases hk with ⟨i, rfl⟩
  cases i with
  | zero => exact ⟨1, collatz_one⟩
  | succ i => exact ⟨i, collatz_pow_two_succ i⟩

/-- Iterates of `collatz` preserve the set of powers of $2$. -/
theorem collatz_iterate_mem_powTwo_of_mem {k : ℕ} (hk : ∃ i : ℕ, k = 2 ^ i) (n : ℕ) :
    ∃ i : ℕ, collatz^[n] k = 2 ^ i := by
  induction n with
  | zero => simpa using hk
  | succ n ih => rw [Function.iterate_succ_apply']; exact collatz_mem_powTwo_of_mem ih

/-- Characterization of integers mapped below $3$ by `collatz`. -/
theorem collatz_lt_three_iff {j : ℕ} : collatz j < 3 ↔ j ≤ 2 ∨ j = 4 := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [collatz_two_mul]; omega
  · rw [collatz_two_mul_add_one]; omega

/-- For $j \ge 3$, `collatz j ≥ 3` holds precisely when $j = 3$ or $j \ge 5$. -/
theorem three_le_collatz_iff {j : ℕ} (hj : 3 ≤ j) : 3 ≤ collatz j ↔ j = 3 ∨ 5 ≤ j := by
  have := collatz_lt_three_iff (j := j); omega

/-- The set $\{0, 1, 2\}$ is forward-invariant under all iterates of `collatz`. -/
theorem collatz_iterate_lt_three_of_lt_three {j : ℕ} (hj : j < 3) (n : ℕ) :
    collatz^[n] j < 3 := by
  induction n with
  | zero => simpa using hj
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact collatz_lt_three_iff.mpr (Or.inl (by omega))

/-- Any integer whose $n$-th `collatz` iterate is at least $3$ must itself be at least $3$. -/
theorem three_le_of_three_le_collatz_iterate {n j : ℕ} (h : 3 ≤ collatz^[n] j) : 3 ≤ j := by
  by_contra hlt
  have := collatz_iterate_lt_three_of_lt_three (by omega : j < 3) n
  omega

/-! ### Section 2: Exact finite preimages and Neklyudov exponents -/

/-- Exact one-step preimage finset of $k$ under `collatz` (valid for $k \ge 3$). -/
@[expose]
def collatzPreimageOne (k : ℕ) : Finset ℕ :=
  if k % 3 = 2 then {2 * k, (2 * k - 1) / 3} else {2 * k}

/-- Definitional expansion of `collatzPreimageOne`. -/
theorem collatzPreimageOne_def (k : ℕ) :
    collatzPreimageOne k = if k % 3 = 2 then {2 * k, (2 * k - 1) / 3} else {2 * k} := rfl

/-- Exact $n$-step preimage finset of $k$ under `collatz` (valid for $k \ge 3$). -/
@[expose]
def collatzPreimage : ℕ → ℕ → Finset ℕ
  | 0, k => {k}
  | n + 1, k => (collatzPreimage n k).biUnion collatzPreimageOne

@[simp] theorem collatzPreimage_zero (k : ℕ) : collatzPreimage 0 k = {k} := rfl

@[simp]
theorem collatzPreimage_succ (n k : ℕ) :
    collatzPreimage (n + 1) k = (collatzPreimage n k).biUnion collatzPreimageOne := rfl

/-- For $k \ge 3$, `collatzPreimageOne k` is the exact fiber of `collatz` over $k$. -/
theorem mem_collatzPreimageOne_iff {k j : ℕ} (hk : 3 ≤ k) :
    j ∈ collatzPreimageOne k ↔ collatz j = k := by
  rw [collatzPreimageOne_def]
  constructor
  · intro hj
    split_ifs at hj with hmod
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact collatz_two_mul k
      · have hodd : (2 * k - 1) / 3 = 2 * ((k - 2) / 3) + 1 := by omega
        rw [hodd, collatz_two_mul_add_one]; omega
    · simp only [Finset.mem_singleton] at hj; subst hj; exact collatz_two_mul k
  · intro hj
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rw [collatz_two_mul] at hj; subst hj; split_ifs <;> simp
    · rw [collatz_two_mul_add_one] at hj
      rw [ite_eq_left (by omega : k % 3 = 2)]
      simp only [Finset.mem_insert, Finset.mem_singleton]; right; omega

/-- For $k \ge 3$, `collatzPreimage n k` is the exact fiber of `collatz^[n]` over $k$. -/
theorem mem_collatzPreimage_iff {n k j : ℕ} (hk : 3 ≤ k) :
    j ∈ collatzPreimage n k ↔ collatz^[n] j = k := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [collatzPreimage_succ, Finset.mem_biUnion, Function.iterate_succ_apply]
    constructor
    · rintro ⟨u, hu, hju⟩
      have hu' : collatz^[n] u = k := (ih (j := u)).mp hu
      have hu3 : 3 ≤ u := three_le_of_three_le_collatz_iterate (hu' ▸ hk)
      rw [(mem_collatzPreimageOne_iff hu3).mp hju, hu']
    · intro h
      refine ⟨collatz j, (ih (j := collatz j)).mpr h, ?_⟩
      exact (mem_collatzPreimageOne_iff (three_le_of_three_le_collatz_iterate (h ▸ hk))).mpr rfl

/-- Every element of `collatzPreimage n k` (for $k \ge 3$) is at least $3$. -/
theorem three_le_of_mem_collatzPreimage {n k j : ℕ} (hk : 3 ≤ k)
    (hj : j ∈ collatzPreimage n k) : 3 ≤ j :=
  three_le_of_three_le_collatz_iterate (((mem_collatzPreimage_iff hk).mp hj) ▸ hk)

/-- The element $k \cdot 2^n$ always lies in `collatzPreimage n k` for $k \ge 3$. -/
theorem mul_two_pow_mem_collatzPreimage {n k : ℕ} (hk : 3 ≤ k) :
    k * 2 ^ n ∈ collatzPreimage n k :=
  (mem_collatzPreimage_iff hk).mpr (collatz_iterate_mul_two_pow k n)

/-- For $k \ge 3$, the $n$-step preimage `collatzPreimage n k` is nonempty. -/
theorem collatzPreimage_nonempty {n k : ℕ} (hk : 3 ≤ k) : (collatzPreimage n k).Nonempty :=
  ⟨k * 2 ^ n, mul_two_pow_mem_collatzPreimage hk⟩

/-- Distinct targets $k_1 \ne k_2$ with $k_1, k_2 \ge 3$ have disjoint $n$-step preimages. -/
theorem disjoint_collatzPreimage {n k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (hk₂ : 3 ≤ k₂) (hne : k₁ ≠ k₂) :
    Disjoint (collatzPreimage n k₁) (collatzPreimage n k₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  exact hne (((mem_collatzPreimage_iff hk₁).mp hj₁).symm.trans
    ((mem_collatzPreimage_iff hk₂).mp hj₂))

/-- Explicit one-step preimage of $3m$. -/
theorem collatzPreimageOne_three_mul {m : ℕ} : collatzPreimageOne (3 * m) = {6 * m} := by
  rw [collatzPreimageOne_def, ite_eq_right (by omega), show 2 * (3 * m) = 6 * m by omega]

/-- Explicit one-step preimage of $3m + 1$. -/
theorem collatzPreimageOne_three_mul_add_one {m : ℕ} :
    collatzPreimageOne (3 * m + 1) = {6 * m + 2} := by
  rw [collatzPreimageOne_def, ite_eq_right (by omega), show 2 * (3 * m + 1) = 6 * m + 2 by omega]

/-- Explicit one-step preimage of $3m + 2$. -/
theorem collatzPreimageOne_three_mul_add_two {m : ℕ} :
    collatzPreimageOne (3 * m + 2) = {6 * m + 4, 2 * m + 1} := by
  rw [collatzPreimageOne_def, ite_eq_left (by omega), show 2 * (3 * m + 2) = 6 * m + 4 by omega,
    show (6 * m + 4 - 1) / 3 = 2 * m + 1 by omega]

/-- Sum over the one-step preimage of $3m + 2$ equals $f(6m + 4) + f(2m + 1)$ since
$6m + 4 \ne 2m + 1$. -/
theorem sum_collatzPreimageOne_three_mul_add_two {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ collatzPreimageOne (3 * m + 2), f j = f (6 * m + 4) + f (2 * m + 1) := by
  rw [collatzPreimageOne_three_mul_add_two, Finset.sum_pair (by omega)]

/-- The Neklyudov exponent families $(6m + 4) 2^{n_1}$ and $(2m + 1) 2^{n_2}$ are disjoint for
all $m \ge 1$ and $n_1, n_2 \in \mathbb{N}$. -/
theorem neklyudov_exponents_disjoint {m : ℕ} (hm : 1 ≤ m) (n₁ n₂ : ℕ) :
    (6 * m + 4) * 2 ^ n₁ ≠ (2 * m + 1) * 2 ^ n₂ := by
  intro heq
  have h1 : (3 * m + 2) * 2 ^ (n₁ + 1) = (2 * m + 1) * 2 ^ n₂ := by
    calc (3 * m + 2) * 2 ^ (n₁ + 1) = (6 * m + 4) * 2 ^ n₁ := by ring
      _ = (2 * m + 1) * 2 ^ n₂ := heq
  by_cases hle : n₁ + 1 ≤ n₂
  · rw [show 2 ^ n₂ = 2 ^ (n₂ - (n₁ + 1)) * 2 ^ (n₁ + 1) by
        rw [← pow_add, Nat.sub_add_cancel hle], ← mul_assoc] at h1
    have hcancel : 3 * m + 2 = (2 * m + 1) * 2 ^ (n₂ - (n₁ + 1)) :=
      Nat.eq_of_mul_eq_mul_right (by positivity) h1
    cases hdiff : n₂ - (n₁ + 1) with
    | zero => rw [hdiff, pow_zero, mul_one] at hcancel; omega
    | succ d =>
      rw [hdiff] at hcancel
      have hpow2 : 2 ≤ 2 ^ (d + 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ d + 1)
      have hge : (2 * m + 1) * 2 ≤ (2 * m + 1) * 2 ^ (d + 1) := Nat.mul_le_mul_left _ hpow2
      omega
  · have hlt : n₂ < n₁ + 1 := by omega
    rw [show 2 ^ (n₁ + 1) = 2 ^ (n₁ + 1 - n₂) * 2 ^ n₂ by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)], ← mul_assoc] at h1
    have hcancel : (3 * m + 2) * 2 ^ (n₁ + 1 - n₂) = 2 * m + 1 :=
      Nat.eq_of_mul_eq_mul_right (by positivity) h1
    have heven : Even ((3 * m + 2) * 2 ^ (n₁ + 1 - n₂)) := by
      refine Even.mul_left ?_ _
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ n₁ + 1 - n₂), pow_succ, mul_comm]
      exact even_two_mul _
    rw [hcancel] at heven
    exact (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩) heven

/-- For $k \ge 1$, the map $n \mapsto k \cdot 2^n$ is strictly increasing. -/
theorem strictMono_mul_two_pow {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun n : ℕ ↦ k * 2 ^ n) :=
  fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) hab) (by omega)

/-! ### Section 3: Arithmetic core of the orbit-sequence lemmas -/

/-- Every integer $k \ge 3$ that is not of the form $2^{i + 2}$ factors as
$k = (2m + 1) 2^p$ with $m \ge 1$. -/
theorem exists_odd_mul_two_pow {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    ∃ m p : ℕ, 1 ≤ m ∧ k = (2 * m + 1) * 2 ^ p := by
  set p := k.factorization 2
  set q := k / 2 ^ p
  have hkq : q * 2 ^ p = k := Nat.div_mul_cancel (Nat.ordProj_dvd k 2)
  have hodd : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  rcases Nat.odd_iff.mpr (by omega : q % 2 = 1) with ⟨m, hqm⟩
  refine ⟨m, p, ?_, by rw [← hqm, hkq]⟩
  by_contra hm0
  have hq1 : q = 1 := by omega
  rw [hq1, one_mul] at hkq
  match p, hkq with
  | 0, hkq => norm_num at hkq; omega
  | 1, hkq => norm_num at hkq; omega
  | i + 2, hkq => exact hk2 i hkq.symm

private theorem strictMonoOn_ge_one_of_step {f : ℕ → ℕ}
    (hf : ∀ n, 1 ≤ n → f n < f (n + 1)) : StrictMonoOn f {n | 1 ≤ n} := by
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hf a ha
  | succ d ih => exact lt_trans (ih (by simp) (by omega)) (hf (a + d + 1) (by omega))

private theorem le_of_strictMonoOn_ge_one {f : ℕ → ℕ}
    (hf : StrictMonoOn f {n | 1 ≤ n}) (h1 : 1 ≤ f 1) {n : ℕ} (hn : 1 ≤ n) : n ≤ f n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction r with
  | zero => exact h1
  | succ r ih =>
    have hlt : f (r + 1) < f ((r + 1) + 1) := hf (by simp) (by simp) (by omega)
    omega

/-- Parameterized 1-indexed orbit-sequence triple $(m_n, p_n, j_n)_{n \ge 1}$ with exponent shift
`δ`: `δ = 1` gives `seqTripleOne` and `δ = 0` gives `seqTripleTwo`. -/
noncomputable def seqTripleAux (δ k : ℕ) (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) : ℕ → ℕ × ℕ × ℕ
  | 0 =>
    let h := exists_odd_mul_two_pow hk3 hk2
    let p := Classical.choose (Classical.choose_spec h)
    (Classical.choose h, p, p + 1)
  | 1 =>
    let h := exists_odd_mul_two_pow hk3 hk2
    let p := Classical.choose (Classical.choose_spec h)
    (Classical.choose h, p, p + 1)
  | n + 2 => by
    classical
    let t := seqTripleAux δ k hk3 hk2 (n + 1)
    exact
      if h : 1 ≤ t.1 ∧ ∀ i : ℕ, 3 * t.1 + 2 ≠ 2 ^ (i + 2) then
        let hd := exists_odd_mul_two_pow (by omega : 3 ≤ 3 * t.1 + 2) h.2
        let q' := Classical.choose (Classical.choose_spec hd)
        (Classical.choose hd, q' + t.2.1 + δ, q' + 1 + t.2.2)
      else t

private theorem seqTripleAux_init (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    1 ≤ (seqTripleAux δ k hk3 hk2 1).1 ∧
      k = (2 * (seqTripleAux δ k hk3 hk2 1).1 + 1) * 2 ^ (seqTripleAux δ k hk3 hk2 1).2.1 ∧
      (seqTripleAux δ k hk3 hk2 1).2.2 = (seqTripleAux δ k hk3 hk2 1).2.1 + 1 := by
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_odd_mul_two_pow hk3 hk2))
  exact ⟨hspec.1, hspec.2, rfl⟩

private theorem seqTripleAux_m_pos (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (seqTripleAux δ k hk3 hk2 n).1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction r with
  | zero => exact (seqTripleAux_init δ hk3 hk2).1
  | succ r ih =>
    rw [show r + 1 + 1 = r + 2 from rfl, seqTripleAux]; dsimp only
    split_ifs with h
    · exact (Classical.choose_spec
        (Classical.choose_spec (exists_odd_mul_two_pow (by omega) h.2))).1
    · exact ih

private theorem seqTripleAux_iterate (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) {n : ℕ} (hn : 1 ≤ n) :
    3 * (seqTripleAux δ k hk3 hk2 n).1 + 2 = collatz^[(seqTripleAux δ k hk3 hk2 n).2.2] k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction r with
  | zero =>
    obtain ⟨_, hk_eq, hj_eq⟩ := seqTripleAux_init δ hk3 hk2
    change 3 * (seqTripleAux δ k hk3 hk2 1).1 + 2 = collatz^[(seqTripleAux δ k hk3 hk2 1).2.2] k
    have hcalc : collatz^[(seqTripleAux δ k hk3 hk2 1).2.2] k =
        collatz (collatz^[(seqTripleAux δ k hk3 hk2 1).2.1]
          ((2 * (seqTripleAux δ k hk3 hk2 1).1 + 1) * 2 ^ (seqTripleAux δ k hk3 hk2 1).2.1)) := by
      rw [hj_eq, Function.iterate_succ_apply']
      exact congrArg (fun x ↦ collatz (collatz^[(seqTripleAux δ k hk3 hk2 1).2.1] x)) hk_eq
    rw [hcalc, collatz_iterate_mul_two_pow, collatz_two_mul_add_one]
  | succ r ih =>
    rw [show r + 1 + 1 = r + 2 from rfl, seqTripleAux]; dsimp only
    split_ifs with h
    · have hspec := Classical.choose_spec (Classical.choose_spec (exists_odd_mul_two_pow
        (by omega : 3 ≤ 3 * (seqTripleAux δ k hk3 hk2 (r + 1)).1 + 2) h.2))
      set m' := Classical.choose (exists_odd_mul_two_pow
        (by omega : 3 ≤ 3 * (seqTripleAux δ k hk3 hk2 (r + 1)).1 + 2) h.2)
      set q' := Classical.choose (Classical.choose_spec (exists_odd_mul_two_pow
        (by omega : 3 ≤ 3 * (seqTripleAux δ k hk3 hk2 (r + 1)).1 + 2) h.2))
      change 3 * m' + 2 = collatz^[q' + 1 + (seqTripleAux δ k hk3 hk2 (r + 1)).2.2] k
      rw [Function.iterate_add_apply, ← ih, Function.iterate_succ_apply']
      rw [congrArg (fun x ↦ collatz (collatz^[q'] x)) hspec.2,
        collatz_iterate_mul_two_pow, collatz_two_mul_add_one]
    · exact ih

private theorem seqTripleAux_j_gt_iff (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) {n : ℕ} (hn : 1 ≤ n) :
    (seqTripleAux δ k hk3 hk2 (n + 1)).2.2 > (seqTripleAux δ k hk3 hk2 n).2.2 ↔
      ∀ i : ℕ, 3 * (seqTripleAux δ k hk3 hk2 n).1 + 2 ≠ 2 ^ (i + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := seqTripleAux_m_pos δ hk3 hk2 (n := r + 1) (by omega)
  rw [show r + 1 + 1 = r + 2 from rfl, seqTripleAux]; dsimp only
  split_ifs with h
  · exact ⟨fun _ ↦ h.2, fun _ ↦ by dsimp only; omega⟩
  · exact ⟨fun hlt ↦ by omega, fun hne ↦ absurd ⟨hm, hne⟩ h⟩

private theorem seqTripleAux_step_powTwo (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) {n : ℕ} (hn : 1 ≤ n)
    (hpow : ∃ i : ℕ, 3 * (seqTripleAux δ k hk3 hk2 n).1 + 2 = 2 ^ (i + 2)) :
    (seqTripleAux δ k hk3 hk2 (n + 1)).1 = (seqTripleAux δ k hk3 hk2 n).1 ∧
      (seqTripleAux δ k hk3 hk2 (n + 1)).2.1 = (seqTripleAux δ k hk3 hk2 n).2.1 ∧
      (seqTripleAux δ k hk3 hk2 (n + 1)).2.2 = (seqTripleAux δ k hk3 hk2 n).2.2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases hpow with ⟨i, hi⟩
  rw [show r + 1 + 1 = r + 2 from rfl, seqTripleAux]; dsimp only
  rw [dite_eq_right (fun h ↦ h.2 i hi)]
  exact ⟨rfl, rfl, rfl⟩

private theorem seqTripleAux_step_not_powTwo (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) {n : ℕ} (hn : 1 ≤ n)
    (hne : ∀ i : ℕ, 3 * (seqTripleAux δ k hk3 hk2 n).1 + 2 ≠ 2 ^ (i + 2)) :
    (3 * (seqTripleAux δ k hk3 hk2 n).1 + 2) * 2 ^ ((seqTripleAux δ k hk3 hk2 n).2.1 + δ) =
        (2 * (seqTripleAux δ k hk3 hk2 (n + 1)).1 + 1) *
          2 ^ (seqTripleAux δ k hk3 hk2 (n + 1)).2.1 ∧
      (3 * (seqTripleAux δ k hk3 hk2 n).1 + 2) * 2 ^ ((seqTripleAux δ k hk3 hk2 n).2.1 + δ) <
        (3 * (seqTripleAux δ k hk3 hk2 (n + 1)).1 + 2) *
          2 ^ ((seqTripleAux δ k hk3 hk2 (n + 1)).2.1 + δ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := seqTripleAux_m_pos δ hk3 hk2 (n := r + 1) (by omega)
  rw [show r + 1 + 1 = r + 2 from rfl, seqTripleAux]; dsimp only
  rw [dite_eq_left ⟨hm, hne⟩]; dsimp only
  have hspec := Classical.choose_spec
    (Classical.choose_spec (exists_odd_mul_two_pow (by omega) hne))
  set t := seqTripleAux δ k hk3 hk2 (r + 1)
  set m' := Classical.choose (exists_odd_mul_two_pow (by omega : 3 ≤ 3 * t.1 + 2) hne)
  set q' := Classical.choose
    (Classical.choose_spec (exists_odd_mul_two_pow (by omega : 3 ≤ 3 * t.1 + 2) hne))
  have heq : (3 * t.1 + 2) * 2 ^ (t.2.1 + δ) = (2 * m' + 1) * 2 ^ (q' + t.2.1 + δ) := by
    rw [hspec.2, mul_assoc, ← pow_add, add_assoc]
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : (2 * m' + 1) * 2 ^ (q' + t.2.1 + δ) < (3 * m' + 2) * 2 ^ (q' + t.2.1 + δ) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have h2 : (3 * m' + 2) * 2 ^ (q' + t.2.1 + δ) ≤ (3 * m' + 2) * 2 ^ (q' + t.2.1 + δ + δ) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact lt_of_lt_of_le h1 h2

private theorem seqTripleAux_dichotomy (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    (StrictMonoOn (fun n ↦ (seqTripleAux δ k hk3 hk2 n).2.2) {n | 1 ≤ n} ∧
      StrictMonoOn (fun n ↦ (3 * (seqTripleAux δ k hk3 hk2 n).1 + 2) *
        2 ^ ((seqTripleAux δ k hk3 hk2 n).2.1 + δ)) {n | 1 ≤ n}) ∨
    (∃ N ≥ 1, ∀ n ≥ N,
      (seqTripleAux δ k hk3 hk2 n).2.2 = (seqTripleAux δ k hk3 hk2 N).2.2 ∧
      (3 * (seqTripleAux δ k hk3 hk2 n).1 + 2) * 2 ^ ((seqTripleAux δ k hk3 hk2 n).2.1 + δ) =
        (3 * (seqTripleAux δ k hk3 hk2 N).1 + 2) * 2 ^ ((seqTripleAux δ k hk3 hk2 N).2.1 + δ)) := by
  by_cases hpow : ∃ N ≥ 1, ∃ i : ℕ, 3 * (seqTripleAux δ k hk3 hk2 N).1 + 2 = 2 ^ (i + 2)
  · right; rcases hpow with ⟨N, hN, hi⟩; refine ⟨N, hN, ?_⟩
    have hconst : ∀ d : ℕ, seqTripleAux δ k hk3 hk2 (N + d) = seqTripleAux δ k hk3 hk2 N := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rcases seqTripleAux_step_powTwo δ hk3 hk2 (n := N + d) (by omega)
          (by rw [ih]; exact hi) with ⟨h1, h2, h3⟩
        exact Prod.ext (h1.trans (congrArg Prod.fst ih))
          (Prod.ext (h2.trans (congrArg (fun t ↦ t.2.1) ih))
            (h3.trans (congrArg (fun t ↦ t.2.2) ih)))
    intro n hn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [hconst d]; exact ⟨rfl, rfl⟩
  · left; push Not at hpow
    exact ⟨strictMonoOn_ge_one_of_step fun n hn ↦ (seqTripleAux_j_gt_iff δ hk3 hk2 hn).mpr
        (hpow n hn),
      strictMonoOn_ge_one_of_step fun n hn ↦
        (seqTripleAux_step_not_powTwo δ hk3 hk2 hn (hpow n hn)).2⟩

private theorem seqTripleAux_strictMono_of_orbit_disjoint (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) (hdisj : ∀ n i : ℕ, collatz^[n] k ≠ 2 ^ i) :
    StrictMonoOn (fun n ↦ (seqTripleAux δ k hk3 hk2 n).2.2) {n | 1 ≤ n} ∧
      StrictMonoOn (fun n ↦ (3 * (seqTripleAux δ k hk3 hk2 n).1 + 2) *
        2 ^ ((seqTripleAux δ k hk3 hk2 n).2.1 + δ)) {n | 1 ≤ n} := by
  have hne : ∀ n ≥ 1, ∀ i : ℕ, 3 * (seqTripleAux δ k hk3 hk2 n).1 + 2 ≠ 2 ^ (i + 2) := by
    intro n hn i heq; rw [seqTripleAux_iterate δ hk3 hk2 hn] at heq; exact hdisj _ (i + 2) heq
  exact ⟨strictMonoOn_ge_one_of_step fun n hn ↦ (seqTripleAux_j_gt_iff δ hk3 hk2 hn).mpr (hne n hn),
    strictMonoOn_ge_one_of_step fun n hn ↦
      (seqTripleAux_step_not_powTwo δ hk3 hk2 hn (hne n hn)).2⟩

private theorem seqTripleAux_exists_powTwo_of_orbit_hits (δ : ℕ) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) (hhit : ∃ n i : ℕ, collatz^[n] k = 2 ^ i) :
    ∃ N ≥ 1, ∃ i : ℕ, 3 * (seqTripleAux δ k hk3 hk2 N).1 + 2 = 2 ^ (i + 2) := by
  by_contra hnone; push Not at hnone
  have hstrict : StrictMonoOn (fun n ↦ (seqTripleAux δ k hk3 hk2 n).2.2) {n | 1 ≤ n} :=
    strictMonoOn_ge_one_of_step fun n hn ↦ (seqTripleAux_j_gt_iff δ hk3 hk2 hn).mpr (hnone n hn)
  have hj1 : 1 ≤ (seqTripleAux δ k hk3 hk2 1).2.2 := by
    rw [(seqTripleAux_init δ hk3 hk2).2.2]; omega
  rcases hhit with ⟨n₀, i₀, hn₀⟩
  set N := max n₀ 1
  have hN1 : 1 ≤ N := le_max_right n₀ 1
  have hn₀j : n₀ ≤ (seqTripleAux δ k hk3 hk2 N).2.2 :=
    le_trans (le_max_left n₀ 1) (le_of_strictMonoOn_ge_one hstrict hj1 hN1)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn₀j
  obtain ⟨i, hi⟩ : ∃ i : ℕ, collatz^[(seqTripleAux δ k hk3 hk2 N).2.2] k = 2 ^ i := by
    rw [hd, add_comm, Function.iterate_add_apply]
    exact collatz_iterate_mem_powTwo_of_mem ⟨i₀, hn₀⟩ d
  rw [← seqTripleAux_iterate δ hk3 hk2 hN1] at hi
  have hmN := seqTripleAux_m_pos δ hk3 hk2 hN1
  match i, hi with
  | 0, hi => norm_num at hi
  | 1, hi => norm_num at hi; omega
  | i'' + 2, hi => exact hnone N hN1 i'' hi

/-- Explicit 1-indexed sequence triple $(m_n, p_n, j_n)_{n \ge 1}$ for `k ≥ 3` not of the form
$2^{i + 2}$, tracking $(6 m_n + 4) 2^{p_n}$ along the Collatz orbit of $k$. -/
noncomputable def seqTripleOne (k : ℕ) (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    ℕ → ℕ × ℕ × ℕ :=
  seqTripleAux 1 k hk3 hk2

/-- Base-case identity for `seqTripleOne` at index $1$. -/
theorem seqTripleOne_init {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    k = (2 * (seqTripleOne k hk3 hk2 1).1 + 1) * 2 ^ (seqTripleOne k hk3 hk2 1).2.1 ∧
      (seqTripleOne k hk3 hk2 1).2.2 = (seqTripleOne k hk3 hk2 1).2.1 + 1 :=
  ⟨(seqTripleAux_init 1 hk3 hk2).2.1, (seqTripleAux_init 1 hk3 hk2).2.2⟩

/-- Positivity of $m_n \ge 1$ in `seqTripleOne` for all $n \ge 1$. -/
theorem seqTripleOne_m_pos {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (seqTripleOne k hk3 hk2 n).1 :=
  seqTripleAux_m_pos 1 hk3 hk2 hn

/-- Orbit relation $3 m_n + 2 = T^{j_n}(k)$ for `seqTripleOne` and all $n \ge 1$. -/
theorem seqTripleOne_iterate {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) :
    3 * (seqTripleOne k hk3 hk2 n).1 + 2 = collatz^[(seqTripleOne k hk3 hk2 n).2.2] k :=
  seqTripleAux_iterate 1 hk3 hk2 hn

/-- Characterization of when $j_n$ strictly increases in `seqTripleOne`. -/
theorem seqTripleOne_j_gt_iff {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) :
    (seqTripleOne k hk3 hk2 (n + 1)).2.2 > (seqTripleOne k hk3 hk2 n).2.2 ↔
      ∀ i : ℕ, 3 * (seqTripleOne k hk3 hk2 n).1 + 2 ≠ 2 ^ (i + 2) :=
  seqTripleAux_j_gt_iff 1 hk3 hk2 hn

/-- Transition identities for `seqTripleOne` when $3 m_n + 2$ is not of the form $2^{i + 2}$. -/
theorem seqTripleOne_step_not_powTwo {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) (hne : ∀ i : ℕ, 3 * (seqTripleOne k hk3 hk2 n).1 + 2 ≠ 2 ^ (i + 2)) :
    (6 * (seqTripleOne k hk3 hk2 n).1 + 4) * 2 ^ (seqTripleOne k hk3 hk2 n).2.1 =
        (2 * (seqTripleOne k hk3 hk2 (n + 1)).1 + 1) *
          2 ^ (seqTripleOne k hk3 hk2 (n + 1)).2.1 ∧
      (6 * (seqTripleOne k hk3 hk2 n).1 + 4) * 2 ^ (seqTripleOne k hk3 hk2 n).2.1 <
        (6 * (seqTripleOne k hk3 hk2 (n + 1)).1 + 4) *
          2 ^ (seqTripleOne k hk3 hk2 (n + 1)).2.1 := by
  have h : ∀ t : ℕ × ℕ × ℕ, (6 * t.1 + 4) * 2 ^ t.2.1 = (3 * t.1 + 2) * 2 ^ (t.2.1 + 1) :=
    fun t ↦ by ring
  simpa only [seqTripleOne, h] using seqTripleAux_step_not_powTwo 1 hk3 hk2 hn hne

/-- Stationarity step for `seqTripleOne` when $3 m_n + 2 = 2^{i + 2}$. -/
theorem seqTripleOne_step_powTwo {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) (hpow : ∃ i : ℕ, 3 * (seqTripleOne k hk3 hk2 n).1 + 2 = 2 ^ (i + 2)) :
    (seqTripleOne k hk3 hk2 (n + 1)).1 = (seqTripleOne k hk3 hk2 n).1 ∧
      (seqTripleOne k hk3 hk2 (n + 1)).2.1 = (seqTripleOne k hk3 hk2 n).2.1 ∧
      (seqTripleOne k hk3 hk2 (n + 1)).2.2 = (seqTripleOne k hk3 hk2 n).2.2 :=
  seqTripleAux_step_powTwo 1 hk3 hk2 hn hpow

/-- Dichotomy for `seqTripleOne`: $(j_n)_{n \ge 1}$ and $((6 m_n + 4) 2^{p_n})_{n \ge 1}$ are
either both strictly increasing or both eventually constant. -/
theorem seqTripleOne_dichotomy {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    (StrictMonoOn (fun n ↦ (seqTripleOne k hk3 hk2 n).2.2) {n | 1 ≤ n} ∧
      StrictMonoOn (fun n ↦ (6 * (seqTripleOne k hk3 hk2 n).1 + 4) *
        2 ^ (seqTripleOne k hk3 hk2 n).2.1) {n | 1 ≤ n}) ∨
    (∃ N ≥ 1, ∀ n ≥ N,
      (seqTripleOne k hk3 hk2 n).2.2 = (seqTripleOne k hk3 hk2 N).2.2 ∧
      (6 * (seqTripleOne k hk3 hk2 n).1 + 4) * 2 ^ (seqTripleOne k hk3 hk2 n).2.1 =
        (6 * (seqTripleOne k hk3 hk2 N).1 + 4) * 2 ^ (seqTripleOne k hk3 hk2 N).2.1) := by
  have h : ∀ t : ℕ × ℕ × ℕ, (6 * t.1 + 4) * 2 ^ t.2.1 = (3 * t.1 + 2) * 2 ^ (t.2.1 + 1) :=
    fun t ↦ by ring
  simpa only [seqTripleOne, h] using seqTripleAux_dichotomy 1 hk3 hk2

/-- If the Collatz orbit of $k$ never hits a power of $2$, then both $(j_n)_{n \ge 1}$ and
$((6 m_n + 4) 2^{p_n})_{n \ge 1}$ in `seqTripleOne` are strictly increasing. -/
theorem seqTripleOne_strictMono_of_orbit_disjoint {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) (hdisj : ∀ n i : ℕ, collatz^[n] k ≠ 2 ^ i) :
    StrictMonoOn (fun n ↦ (seqTripleOne k hk3 hk2 n).2.2) {n | 1 ≤ n} ∧
      StrictMonoOn (fun n ↦ (6 * (seqTripleOne k hk3 hk2 n).1 + 4) *
        2 ^ (seqTripleOne k hk3 hk2 n).2.1) {n | 1 ≤ n} := by
  have h : ∀ t : ℕ × ℕ × ℕ, (6 * t.1 + 4) * 2 ^ t.2.1 = (3 * t.1 + 2) * 2 ^ (t.2.1 + 1) :=
    fun t ↦ by ring
  simpa only [seqTripleOne, h] using seqTripleAux_strictMono_of_orbit_disjoint 1 hk3 hk2 hdisj

/-- If the Collatz orbit of $k$ hits a power of $2$, then `seqTripleOne` reaches an index $N \ge 1$
with $3 m_N + 2 = 2^{i + 2}$. -/
theorem seqTripleOne_exists_powTwo_of_orbit_hits {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) (hhit : ∃ n i : ℕ, collatz^[n] k = 2 ^ i) :
    ∃ N ≥ 1, ∃ i : ℕ, 3 * (seqTripleOne k hk3 hk2 N).1 + 2 = 2 ^ (i + 2) :=
  seqTripleAux_exists_powTwo_of_orbit_hits 1 hk3 hk2 hhit

/-- Explicit 1-indexed sequence triple $(m_n, p_n, j_n)_{n \ge 1}$ for `k ≥ 3` not of the form
$2^{i + 2}$, tracking $(3 m_n + 2) 2^{p_n}$ along the Collatz orbit of $k$. -/
noncomputable def seqTripleTwo (k : ℕ) (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    ℕ → ℕ × ℕ × ℕ :=
  seqTripleAux 0 k hk3 hk2

/-- Base-case identity for `seqTripleTwo` at index $1$. -/
theorem seqTripleTwo_init {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    k = (2 * (seqTripleTwo k hk3 hk2 1).1 + 1) * 2 ^ (seqTripleTwo k hk3 hk2 1).2.1 ∧
      (seqTripleTwo k hk3 hk2 1).2.2 = (seqTripleTwo k hk3 hk2 1).2.1 + 1 :=
  ⟨(seqTripleAux_init 0 hk3 hk2).2.1, (seqTripleAux_init 0 hk3 hk2).2.2⟩

/-- Positivity of $m_n \ge 1$ in `seqTripleTwo` for all $n \ge 1$. -/
theorem seqTripleTwo_m_pos {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (seqTripleTwo k hk3 hk2 n).1 :=
  seqTripleAux_m_pos 0 hk3 hk2 hn

/-- Orbit relation $3 m_n + 2 = T^{j_n}(k)$ for `seqTripleTwo` and all $n \ge 1$. -/
theorem seqTripleTwo_iterate {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) :
    3 * (seqTripleTwo k hk3 hk2 n).1 + 2 = collatz^[(seqTripleTwo k hk3 hk2 n).2.2] k :=
  seqTripleAux_iterate 0 hk3 hk2 hn

/-- Characterization of when $j_n$ strictly increases in `seqTripleTwo`. -/
theorem seqTripleTwo_j_gt_iff {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) :
    (seqTripleTwo k hk3 hk2 (n + 1)).2.2 > (seqTripleTwo k hk3 hk2 n).2.2 ↔
      ∀ i : ℕ, 3 * (seqTripleTwo k hk3 hk2 n).1 + 2 ≠ 2 ^ (i + 2) :=
  seqTripleAux_j_gt_iff 0 hk3 hk2 hn

/-- Transition identities for `seqTripleTwo` when $3 m_n + 2$ is not of the form $2^{i + 2}$. -/
theorem seqTripleTwo_step_not_powTwo {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) (hne : ∀ i : ℕ, 3 * (seqTripleTwo k hk3 hk2 n).1 + 2 ≠ 2 ^ (i + 2)) :
    (3 * (seqTripleTwo k hk3 hk2 n).1 + 2) * 2 ^ (seqTripleTwo k hk3 hk2 n).2.1 =
        (2 * (seqTripleTwo k hk3 hk2 (n + 1)).1 + 1) *
          2 ^ (seqTripleTwo k hk3 hk2 (n + 1)).2.1 ∧
      (3 * (seqTripleTwo k hk3 hk2 n).1 + 2) * 2 ^ (seqTripleTwo k hk3 hk2 n).2.1 <
        (3 * (seqTripleTwo k hk3 hk2 (n + 1)).1 + 2) *
          2 ^ (seqTripleTwo k hk3 hk2 (n + 1)).2.1 := by
  simpa [seqTripleTwo] using seqTripleAux_step_not_powTwo 0 hk3 hk2 hn hne

/-- Stationarity step for `seqTripleTwo` when $3 m_n + 2 = 2^{i + 2}$. -/
theorem seqTripleTwo_step_powTwo {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2))
    {n : ℕ} (hn : 1 ≤ n) (hpow : ∃ i : ℕ, 3 * (seqTripleTwo k hk3 hk2 n).1 + 2 = 2 ^ (i + 2)) :
    (seqTripleTwo k hk3 hk2 (n + 1)).1 = (seqTripleTwo k hk3 hk2 n).1 ∧
      (seqTripleTwo k hk3 hk2 (n + 1)).2.1 = (seqTripleTwo k hk3 hk2 n).2.1 ∧
      (seqTripleTwo k hk3 hk2 (n + 1)).2.2 = (seqTripleTwo k hk3 hk2 n).2.2 :=
  seqTripleAux_step_powTwo 0 hk3 hk2 hn hpow

/-- Dichotomy for `seqTripleTwo`: $(j_n)_{n \ge 1}$ and $((3 m_n + 2) 2^{p_n})_{n \ge 1}$ are
either both strictly increasing or both eventually constant. -/
theorem seqTripleTwo_dichotomy {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    (StrictMonoOn (fun n ↦ (seqTripleTwo k hk3 hk2 n).2.2) {n | 1 ≤ n} ∧
      StrictMonoOn (fun n ↦ (3 * (seqTripleTwo k hk3 hk2 n).1 + 2) *
        2 ^ (seqTripleTwo k hk3 hk2 n).2.1) {n | 1 ≤ n}) ∨
    (∃ N ≥ 1, ∀ n ≥ N,
      (seqTripleTwo k hk3 hk2 n).2.2 = (seqTripleTwo k hk3 hk2 N).2.2 ∧
      (3 * (seqTripleTwo k hk3 hk2 n).1 + 2) * 2 ^ (seqTripleTwo k hk3 hk2 n).2.1 =
        (3 * (seqTripleTwo k hk3 hk2 N).1 + 2) * 2 ^ (seqTripleTwo k hk3 hk2 N).2.1) := by
  simpa [seqTripleTwo] using seqTripleAux_dichotomy 0 hk3 hk2

/-- If the Collatz orbit of $k$ never hits a power of $2$, then both $(j_n)_{n \ge 1}$ and
$((3 m_n + 2) 2^{p_n})_{n \ge 1}$ in `seqTripleTwo` are strictly increasing. -/
theorem seqTripleTwo_strictMono_of_orbit_disjoint {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) (hdisj : ∀ n i : ℕ, collatz^[n] k ≠ 2 ^ i) :
    StrictMonoOn (fun n ↦ (seqTripleTwo k hk3 hk2 n).2.2) {n | 1 ≤ n} ∧
      StrictMonoOn (fun n ↦ (3 * (seqTripleTwo k hk3 hk2 n).1 + 2) *
        2 ^ (seqTripleTwo k hk3 hk2 n).2.1) {n | 1 ≤ n} := by
  simpa [seqTripleTwo] using seqTripleAux_strictMono_of_orbit_disjoint 0 hk3 hk2 hdisj

/-- If the Collatz orbit of $k$ hits a power of $2$, then `seqTripleTwo` reaches an index $N \ge 1$
with $3 m_N + 2 = 2^{i + 2}$. -/
theorem seqTripleTwo_exists_powTwo_of_orbit_hits {k : ℕ} (hk3 : 3 ≤ k)
    (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) (hhit : ∃ n i : ℕ, collatz^[n] k = 2 ^ i) :
    ∃ N ≥ 1, ∃ i : ℕ, 3 * (seqTripleTwo k hk3 hk2 N).1 + 2 = 2 ^ (i + 2) :=
  seqTripleAux_exists_powTwo_of_orbit_hits 0 hk3 hk2 hhit

/-! ### Section 4: Affine preimage polynomials and Bergman norm suprema -/

/-- The family $P^{(n)}_{k, r} \subset \mathbb{Q}[X]$ of affine preimage polynomials defined
recursively by $P^{(n)}_{0, r} = \{3^n X + r\}$ and
$P^{(n)}_{k + 1, r} = \{2P\} \cup \{(2P - 1)/3 \mid P(0) \equiv 2 \pmod 3\}$. -/
@[expose]
noncomputable def collatzPreimagePolys (n : ℕ) : ℕ → ℕ → Finset (Polynomial ℚ)
  | 0, r => {Polynomial.C (3 ^ n : ℚ) * Polynomial.X + Polynomial.C (r : ℚ)}
  | k + 1, r => by
    classical
    exact (collatzPreimagePolys n k r).image (fun P ↦ 2 • P) ∪
      ((collatzPreimagePolys n k r).filter
        (fun P ↦ ∃ t : ℤ, P.eval 0 = (3 * t + 2 : ℚ))).image
        (fun P ↦ Polynomial.C (1 / 3 : ℚ) * (2 • P - 1))

@[simp]
theorem collatzPreimagePolys_zero (n r : ℕ) :
    collatzPreimagePolys n 0 r =
      {Polynomial.C (3 ^ n : ℚ) * Polynomial.X + Polynomial.C (r : ℚ)} := rfl

/-- Offset $\delta_r = 1$ if $r \le 2$ and $0$ otherwise, ensuring $3^n m + r \ge 3$ for
$n \ge 1$ and $m \ge \delta_r$. -/
@[expose]
def collatzModOffset (r : ℕ) : ℕ :=
  if r ≤ 2 then 1 else 0

/-- Definitional expansion of `collatzModOffset`. -/
theorem collatzModOffset_def (r : ℕ) :
    collatzModOffset r = if r ≤ 2 then 1 else 0 := rfl

private theorem three_le_pow_mul_add {n r m : ℕ} (hn : 1 ≤ n) (hm : collatzModOffset r ≤ m) :
    3 ≤ 3 ^ n * m + r := by
  rw [collatzModOffset_def] at hm
  have h3n : 3 ≤ 3 ^ n := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 3) hn
  split_ifs at hm <;> nlinarith

private theorem affine_poly_two_smul (a b : ℕ) :
    (2 : ℕ) • (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)) =
      Polynomial.C ((2 * a : ℕ) : ℚ) * Polynomial.X + Polynomial.C ((2 * b : ℕ) : ℚ) := by
  rw [two_smul]; push_cast; simp only [map_mul, map_ofNat]; ring

private theorem affine_poly_odd_step {a b : ℕ} (ha3 : 3 ∣ a) (hb3 : b % 3 = 2) :
    Polynomial.C (1 / 3 : ℚ) *
        ((2 : ℕ) • (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)) - 1) =
      Polynomial.C ((2 * (a / 3) : ℕ) : ℚ) * Polynomial.X +
        Polynomial.C (((2 * b - 1) / 3 : ℕ) : ℚ) := by
  have haq : (a : ℚ) = 3 * ((a / 3 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' ha3).symm
  have hbq : 2 * (b : ℚ) - 1 = 3 * (((2 * b - 1) / 3 : ℕ) : ℚ) := by
    have hbq' : ((2 * b - 1 : ℕ) : ℚ) = 3 * (((2 * b - 1) / 3 : ℕ) : ℚ) := by
      exact_mod_cast (show 3 * ((2 * b - 1) / 3) = 2 * b - 1 by omega).symm
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * b)] at hbq'; simpa using hbq'
  rw [two_smul, show (1 : Polynomial ℚ) = Polynomial.C (1 : ℚ) from (map_one Polynomial.C).symm]
  have hlin : Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ) +
      (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)) - Polynomial.C 1 =
      Polynomial.C (2 * (a : ℚ)) * Polynomial.X + Polynomial.C (2 * (b : ℚ) - 1) := by
    simp only [map_sub, map_mul, map_ofNat]; ring
  rw [hlin, mul_add, ← mul_assoc, ← map_mul, ← map_mul, haq, hbq,
    show (1 / 3 : ℚ) * (2 * (3 * ((a / 3 : ℕ) : ℚ))) = ((2 * (a / 3) : ℕ) : ℚ) by
      push_cast; ring,
    show (1 / 3 : ℚ) * (3 * (((2 * b - 1) / 3 : ℕ) : ℚ)) = (((2 * b - 1) / 3 : ℕ) : ℚ) by ring]

/-- Structural invariants of every polynomial $P \in P^{(n)}_{k, r}$ for $k \le n$ and $r < 3^n$:
$P = a X + b$ with $a, b \in \mathbb{N}$, $a > 0$, $3^{n - k} \mid a$, and
$3^n (b + 1) \le a (r + 1)$. -/
theorem collatzPreimagePolys_spec {n k r : ℕ} (hk : k ≤ n) (hr : r < 3 ^ n)
    {P : Polynomial ℚ} (hP : P ∈ collatzPreimagePolys n k r) :
    ∃ a b : ℕ, P = Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ) ∧
      0 < a ∧ 3 ^ (n - k) ∣ a ∧ 3 ^ n * (b + 1) ≤ a * (r + 1) := by
  induction k generalizing P with
  | zero =>
    simp only [collatzPreimagePolys, Finset.mem_singleton] at hP
    exact ⟨3 ^ n, r, by simpa [Nat.cast_pow] using hP, by positivity, by simp, le_refl _⟩
  | succ k ih =>
    simp only [collatzPreimagePolys, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hP
    rcases hP with ⟨Q, hQ, rfl⟩ | ⟨Q, ⟨hQ, t, ht⟩, rfl⟩
    · rcases ih (by omega) hQ with ⟨a, b, rfl, ha, hdvd, hineq⟩
      exact ⟨2 * a, 2 * b, affine_poly_two_smul a b, by omega,
        dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (dvd_mul_of_dvd_right hdvd 2), by nlinarith⟩
    · rcases ih (by omega) hQ with ⟨a, b, rfl, ha, hdvd, hineq⟩
      have hbt : (b : ℤ) = 3 * t + 2 := by
        exact_mod_cast (show (b : ℚ) = 3 * t + 2 by simpa using ht)
      have hb3 : b % 3 = 2 := by omega
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ] at hdvd
      rcases hdvd with ⟨c, hc⟩
      have ha3 : 3 ∣ a := ⟨3 ^ (n - (k + 1)) * c, by rw [hc]; ring⟩
      have h3a : 3 * (a / 3) = a := Nat.mul_div_cancel' ha3
      refine ⟨2 * (a / 3), (2 * b - 1) / 3, affine_poly_odd_step ha3 hb3, by omega,
        ⟨2 * c, ?_⟩, ?_⟩
      · have ha_div : a / 3 = 3 ^ (n - (k + 1)) * c :=
          Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) (by linarith)
        rw [ha_div]; ring
      · have h1 : 3 * ((2 * b - 1) / 3 + 1) = 2 * b + 2 := by omega
        have hmul : 3 * (3 ^ n * ((2 * b - 1) / 3 + 1)) ≤ 3 * (2 * (a / 3) * (r + 1)) := by
          calc 3 * (3 ^ n * ((2 * b - 1) / 3 + 1))
              = 3 ^ n * (3 * ((2 * b - 1) / 3 + 1)) := by ring
            _ = 2 * (3 ^ n * (b + 1)) := by rw [h1]; ring
            _ ≤ 2 * (a * (r + 1)) := Nat.mul_le_mul_left 2 hineq
            _ = 2 * (3 * (a / 3) * (r + 1)) := by rw [h3a]
            _ = 3 * (2 * (a / 3) * (r + 1)) := by ring
        omega

private noncomputable def evalNat (P : Polynomial ℚ) (m : ℕ) : ℕ :=
  (P.coeff 1).num.toNat * m + (P.coeff 0).num.toNat

private theorem evalNat_affine (a b m : ℕ) :
    evalNat (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)) m = a * m + b := by
  simp [evalNat]

private theorem collatzPreimagePolys_bij {n k r m : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (hr : r < 3 ^ n)
    (hm : collatzModOffset r ≤ m) :
    (∀ P ∈ collatzPreimagePolys n k r, evalNat P m ∈ collatzPreimage k (3 ^ n * m + r)) ∧
    (∀ P₁ ∈ collatzPreimagePolys n k r, ∀ P₂ ∈ collatzPreimagePolys n k r,
      evalNat P₁ m = evalNat P₂ m → P₁ = P₂) ∧
    (∀ j ∈ collatzPreimage k (3 ^ n * m + r),
      ∃ P ∈ collatzPreimagePolys n k r, evalNat P m = j) := by
  have htarget3 : 3 ≤ 3 ^ n * m + r := three_le_pow_mul_add hn hm
  induction k with
  | zero =>
    have hbase : Polynomial.C (3 ^ n : ℚ) * Polynomial.X + Polynomial.C (r : ℚ) =
        Polynomial.C ((3 ^ n : ℕ) : ℚ) * Polynomial.X + Polynomial.C (r : ℚ) := by
      simp [Nat.cast_pow]
    refine ⟨?_, ?_, ?_⟩
    · intro P hP; simp only [collatzPreimagePolys, Finset.mem_singleton] at hP
      rw [hP, hbase, evalNat_affine, collatzPreimage_zero, Finset.mem_singleton]
    · intro P₁ hP₁ P₂ hP₂ _
      simp only [collatzPreimagePolys, Finset.mem_singleton] at hP₁ hP₂
      exact hP₁.trans hP₂.symm
    · intro j hj; simp only [collatzPreimage_zero, Finset.mem_singleton] at hj
      refine ⟨Polynomial.C (3 ^ n : ℚ) * Polynomial.X + Polynomial.C (r : ℚ),
        by simp [collatzPreimagePolys], ?_⟩
      rw [hbase, evalNat_affine, hj]
  | succ k ih =>
    rcases ih (by omega) with ⟨hmem, hinj, hsurj⟩
    have hcoeff : ∀ Q ∈ collatzPreimagePolys n k r,
        ∃ a b : ℕ, Q = Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ) ∧ 3 ∣ a := by
      intro Q hQ
      rcases collatzPreimagePolys_spec (by omega) hr hQ with ⟨a, b, rfl, _, hdvd, _⟩
      exact ⟨a, b, rfl, dvd_trans (dvd_pow_self 3 (by omega : n - k ≠ 0)) hdvd⟩
    have htwo : ∀ Q ∈ collatzPreimagePolys n k r, evalNat (2 • Q) m = 2 * evalNat Q m := by
      intro Q hQ; rcases hcoeff Q hQ with ⟨a, b, rfl, _⟩
      rw [affine_poly_two_smul, evalNat_affine, evalNat_affine]; ring
    have hodd : ∀ Q ∈ collatzPreimagePolys n k r, ∀ t : ℤ, Q.eval 0 = (3 * t + 2 : ℚ) →
        evalNat (Polynomial.C (1 / 3 : ℚ) * (2 • Q - 1)) m = (2 * evalNat Q m - 1) / 3 ∧
          (evalNat Q m) % 3 = 2 := by
      intro Q hQ t ht; rcases hcoeff Q hQ with ⟨a, b, rfl, h3a⟩
      have hbt : (b : ℤ) = 3 * t + 2 := by
        exact_mod_cast (show (b : ℚ) = 3 * t + 2 by simpa using ht)
      have hb3 : b % 3 = 2 := by omega
      rw [affine_poly_odd_step h3a hb3, evalNat_affine, evalNat_affine]
      rcases h3a with ⟨c, rfl⟩
      rw [show 3 * c / 3 = c by omega, show 3 * c * m = 3 * (c * m) by ring,
        show 2 * c * m = 2 * (c * m) by ring]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      simp only [collatzPreimagePolys, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hP
      rw [collatzPreimage_succ, Finset.mem_biUnion]
      rcases hP with ⟨Q, hQ, rfl⟩ | ⟨Q, ⟨hQ, t, ht⟩, rfl⟩
      · refine ⟨evalNat Q m, hmem Q hQ, ?_⟩
        rw [mem_collatzPreimageOne_iff (three_le_of_mem_collatzPreimage htarget3 (hmem Q hQ)),
          htwo Q hQ, collatz_two_mul]
      · refine ⟨evalNat Q m, hmem Q hQ, ?_⟩
        obtain ⟨heval, hmod⟩ := hodd Q hQ t ht
        rw [heval, collatzPreimageOne_def, ite_eq_left hmod]; simp
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [collatzPreimagePolys, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter] at hP₁ hP₂
      rcases hP₁ with ⟨Q₁, hQ₁, rfl⟩ | ⟨Q₁, ⟨hQ₁, t₁, ht₁⟩, rfl⟩ <;>
        rcases hP₂ with ⟨Q₂, hQ₂, rfl⟩ | ⟨Q₂, ⟨hQ₂, t₂, ht₂⟩, rfl⟩
      · rw [htwo Q₁ hQ₁, htwo Q₂ hQ₂] at heq; rw [hinj Q₁ hQ₁ Q₂ hQ₂ (by omega)]
      · obtain ⟨h2, hmod₂⟩ := hodd Q₂ hQ₂ t₂ ht₂; rw [htwo Q₁ hQ₁, h2] at heq; omega
      · obtain ⟨h1, hmod₁⟩ := hodd Q₁ hQ₁ t₁ ht₁; rw [h1, htwo Q₂ hQ₂] at heq; omega
      · obtain ⟨h1, hmod₁⟩ := hodd Q₁ hQ₁ t₁ ht₁
        obtain ⟨h2, hmod₂⟩ := hodd Q₂ hQ₂ t₂ ht₂
        rw [h1, h2] at heq; rw [hinj Q₁ hQ₁ Q₂ hQ₂ (by omega)]
    · intro j hj
      rw [collatzPreimage_succ, Finset.mem_biUnion] at hj
      rcases hj with ⟨u, hu, hju⟩
      rcases hsurj u hu with ⟨Q, hQ, hQu⟩
      rw [collatzPreimageOne_def] at hju
      split_ifs at hju with hmod
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hju
        rcases hju with rfl | rfl
        · refine ⟨2 • Q, ?_, by rw [htwo Q hQ, hQu]⟩
          simp only [collatzPreimagePolys, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨Q, hQ, rfl⟩
        · rcases hcoeff Q hQ with ⟨a, b, rfl, h3a⟩
          rw [evalNat_affine] at hQu
          have hb3 : b % 3 = 2 := by
            rcases h3a with ⟨c, rfl⟩
            rw [show 3 * c * m = 3 * (c * m) by ring] at hQu; omega
          have hteq : (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)).eval 0 =
              (3 * ((b / 3 : ℕ) : ℤ) + 2 : ℚ) := by
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, mul_zero, zero_add]
            exact_mod_cast (show b = 3 * (b / 3) + 2 by omega)
          refine ⟨Polynomial.C (1 / 3 : ℚ) *
              (2 • (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)) - 1), ?_, ?_⟩
          · simp only [collatzPreimagePolys, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
            exact Or.inr ⟨_, ⟨hQ, ((b / 3 : ℕ) : ℤ), hteq⟩, rfl⟩
          · rw [(hodd _ hQ ((b / 3 : ℕ) : ℤ) hteq).1, evalNat_affine, hQu]
      · simp only [Finset.mem_singleton] at hju; subst hju
        refine ⟨2 • Q, ?_, by rw [htwo Q hQ, hQu]⟩
        simp only [collatzPreimagePolys, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨Q, hQ, rfl⟩

/-- Exact finite-sum identity relating `collatzPreimage n (3 ^ n * m + r)` to
`collatzPreimagePolys n n r` for all $n \ge 1$, $r < 3^n$, and $m \ge \delta_r$. -/
theorem collatzPreimagePolys_sum_eq {n r m : ℕ} (hn : 1 ≤ n) (hr : r < 3 ^ n)
    (hm : collatzModOffset r ≤ m) :
    ∑ j ∈ collatzPreimage n (3 ^ n * m + r), ((j : ℝ) + 1) / ((3 ^ n * m + r : ℝ) + 1) =
      ∑ P ∈ collatzPreimagePolys n n r,
        ((P.coeff 1 : ℝ) * (m : ℝ) + (P.coeff 0 : ℝ) + 1) /
          ((3 ^ n : ℝ) * (m : ℝ) + (r : ℝ) + 1) := by
  rcases collatzPreimagePolys_bij hn (le_refl n) hr hm with ⟨hmem, hinj, hsurj⟩
  symm
  refine Finset.sum_nbij (fun P ↦ evalNat P m) hmem (fun _ h₁ _ h₂ h ↦ hinj _ h₁ _ h₂ h)
    (fun j hj ↦ by rcases hsurj j hj with ⟨P, hP, rfl⟩; exact ⟨P, hP, rfl⟩) fun P hP ↦ ?_
  rcases collatzPreimagePolys_spec (le_refl n) hr hP with ⟨a, b, rfl, _, _, _⟩
  rw [evalNat_affine]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_X_zero, mul_zero,
    Polynomial.coeff_C_zero, zero_add]
  push_cast; ring

/-- Each affine-polynomial ratio in `collatzPreimagePolys n n r` is bounded above by $a / 3^n$. -/
theorem collatzPreimagePolys_term_le {n r : ℕ} (hr : r < 3 ^ n)
    {P : Polynomial ℚ} (hP : P ∈ collatzPreimagePolys n n r) (m : ℕ) :
    ((P.coeff 1 : ℝ) * (m : ℝ) + (P.coeff 0 : ℝ) + 1) /
        ((3 ^ n : ℝ) * (m : ℝ) + (r : ℝ) + 1) ≤
      (P.coeff 1 : ℝ) / (3 ^ n : ℝ) := by
  rcases collatzPreimagePolys_spec (le_refl n) hr hP with ⟨a, b, rfl, _, _, hineq⟩
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_X_zero, mul_zero,
    Polynomial.coeff_C_zero, zero_add]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hineqR : (3 ^ n : ℝ) * ((b : ℝ) + 1) ≤ (a : ℝ) * ((r : ℝ) + 1) := by exact_mod_cast hineq
  nlinarith

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun m ↦ ∑ i ∈ insert a s, f i m) = fun m ↦ f a m + ∑ i ∈ s, f i m := by
      ext m; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As $m \to \infty$, the sum of affine-polynomial ratios converges to
$\sum_{P \in P^{(n)}_{n, r}} P.\mathrm{coeff}\ 1 / 3^n$. -/
theorem collatzPreimagePolys_tendsto_sum {n r : ℕ} (hr : r < 3 ^ n) :
    Tendsto
      (fun m : ℕ ↦ ∑ P ∈ collatzPreimagePolys n n r,
        ((P.coeff 1 : ℝ) * (m : ℝ) + (P.coeff 0 : ℝ) + 1) /
          ((3 ^ n : ℝ) * (m : ℝ) + (r : ℝ) + 1))
      atTop
      (𝓝 (∑ P ∈ collatzPreimagePolys n n r, (P.coeff 1 : ℝ) / (3 ^ n : ℝ))) := by
  refine tendsto_finset_sum_real _ _ _ fun P hP ↦ ?_
  rcases collatzPreimagePolys_spec (le_refl n) hr hP with ⟨a, b, rfl, _, _, _⟩
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_X_zero, mul_zero,
    Polynomial.coeff_C_zero, zero_add]
  push_cast
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto (fun m : ℕ ↦ (a : ℝ) + ((b : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)))
      atTop (𝓝 (a : ℝ)) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Tendsto (fun m : ℕ ↦ (3 ^ n : ℝ) + ((r : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)))
      atTop (𝓝 (3 ^ n : ℝ)) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hdiv : Tendsto
      (fun m : ℕ ↦ ((a : ℝ) + ((b : ℝ) + 1) * ((1 : ℝ) / (m : ℝ))) /
        ((3 ^ n : ℝ) + ((r : ℝ) + 1) * ((1 : ℝ) / (m : ℝ))))
      atTop (𝓝 ((a : ℝ) / (3 ^ n : ℝ))) :=
    hnum.div hden (by positivity)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- The Bergman operator-norm supremum $\sup_{k \ge 3} \sum_{T^n(j) = k} (j + 1) / (k + 1)$
equals the finite maximum over residues $0 \le r < 3^n$ of the leading-coefficient sums
$\sum_{P \in P^{(n)}_{n, r}} P.\mathrm{coeff}\ 1 / 3^n$. -/
theorem sSup_collatzPreimage_bergman_eq_max_polys {n : ℕ} (hn : 1 ≤ n) :
    ⨆ k : {k : ℕ // 3 ≤ k},
        (∑ j ∈ collatzPreimage n k.1, ((j : ℝ) + 1) / ((k.1 : ℝ) + 1)) =
      (Finset.range (3 ^ n)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
        (fun r ↦ ∑ P ∈ collatzPreimagePolys n n r, (P.coeff 1 : ℝ) / (3 ^ n : ℝ)) := by
  set M := (Finset.range (3 ^ n)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
    (fun r ↦ ∑ P ∈ collatzPreimagePolys n n r, (P.coeff 1 : ℝ) / (3 ^ n : ℝ))
  have hle : ∀ k : {k : ℕ // 3 ≤ k},
      (∑ j ∈ collatzPreimage n k.1, ((j : ℝ) + 1) / ((k.1 : ℝ) + 1)) ≤ M := by
    intro ⟨k, hk3⟩
    set r := k % 3 ^ n
    set m := k / 3 ^ n
    have hr : r < 3 ^ n := Nat.mod_lt k (by positivity)
    have hk_eq : 3 ^ n * m + r = k := Nat.div_add_mod k (3 ^ n)
    have hm : collatzModOffset r ≤ m := by
      rw [collatzModOffset_def]
      split_ifs with hr2
      · by_contra hm0
        rw [Nat.eq_zero_of_not_pos (by omega : ¬ 0 < m), mul_zero, zero_add] at hk_eq; omega
      · exact Nat.zero_le m
    have hsum : ∑ j ∈ collatzPreimage n k, ((j : ℝ) + 1) / ((k : ℝ) + 1) =
        ∑ P ∈ collatzPreimagePolys n n r,
          ((P.coeff 1 : ℝ) * (m : ℝ) + (P.coeff 0 : ℝ) + 1) /
            ((3 ^ n : ℝ) * (m : ℝ) + (r : ℝ) + 1) := by
      rw [← hk_eq]
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using collatzPreimagePolys_sum_eq hn hr hm
    rw [hsum]
    exact le_trans (Finset.sum_le_sum fun P hP ↦ collatzPreimagePolys_term_le hr hP m)
      (Finset.le_sup' (f := fun r ↦ ∑ P ∈ collatzPreimagePolys n n r,
        (P.coeff 1 : ℝ) / (3 ^ n : ℝ)) (Finset.mem_range.mpr hr))
  have hbdd : BddAbove (Set.range fun k : {k : ℕ // 3 ≤ k} ↦
      ∑ j ∈ collatzPreimage n k.1, ((j : ℝ) + 1) / ((k.1 : ℝ) + 1)) :=
    ⟨M, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  have : Nonempty {k : ℕ // 3 ≤ k} := ⟨⟨3, le_refl 3⟩⟩
  refine le_antisymm (ciSup_le hle) (Finset.sup'_le _ _ fun r hr_mem ↦ ?_)
  have hr : r < 3 ^ n := Finset.mem_range.mp hr_mem
  refine le_of_tendsto (collatzPreimagePolys_tendsto_sum hr) ?_
  filter_upwards [Filter.eventually_ge_atTop (collatzModOffset r)] with m hm
  rw [← collatzPreimagePolys_sum_eq hn hr hm]
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
    le_ciSup hbdd ⟨3 ^ n * m + r, three_le_pow_mul_add hn hm⟩

end Papers.arxiv_2303_03203
