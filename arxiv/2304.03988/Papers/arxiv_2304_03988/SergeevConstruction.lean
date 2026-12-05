module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_03988.BkSequence
public import Papers.arxiv_2304_03988.DiscreteLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Nth

/-!
# Sergeev's Explicit Finite $B_k$-Sequence Construction

This module formalizes the core construction $H[n, k]$ from the `Construction` section of Igor S.
Sergeev, *An explicit finite $B_k$-sequence* (`arXiv:2304.03988`, 2023-04-08 preprint).

For positive integers `n` and `k`, let $p_1 < p_2 < \dots < p_n$ be the first `n` odd primes
(`Nat.nth Nat.Prime i` for `1 ≤ i ≤ n`) and set $r = 1 + \lceil k \log_2 p_n \rceil$
(`sergeevBitLen n k`). Every odd prime $p_i$ satisfies $p_i \equiv \pm 5^{h_i} \pmod{2^r}$ for a
unique exponent $0 \le h_i < 2^{r-2}$ (`sergeevTerm n k i`). The resulting `n`-element set
$H[n, k] = \{h_1, \dots, h_n\}$ (`sergeevZModFinset`, `sergeevFinset`, `intSergeevFinset`) is an
additive $B_k[1]$-sequence in $\mathbb{Z}_{2^{r-2}}$, $\mathbb{N}$, and $\mathbb{Z}$ with
$2^{r-2} < p_n^k < 2^{r-1}$.

## Main declarations

* Bit-length and modulus: `sergeevBitLen`, `sergeevBitLen_def`, `sergeevModulus`,
  `sergeevModulus_def`, `sergeevModulus_pos`, `sergeevModulus_ne_zero`,
  `instNeZeroSergeevModulus`, `sergeevBitLen_eq_ceil_logb`, `three_le_sergeevBitLen`,
  `two_pow_sub_two_lt_nth_prime_pow`, `nth_prime_pow_lt_two_pow_sub_one`.
* Sequence terms and $B_k$-sets: `coprime_nth_prime_two_pow_sergeevBitLen`, `sergeevTerm`,
  `sergeevTerm_def`, `sergeevTerm_zero`, `sergeevTerm_of_one_le`, `sergeevTerm_lt`,
  `sergeevTerm_spec`, `sergeevTerm_eq_twoPowDLog5Steps`, `sergeevZModFinset`, `sergeevFinset`,
  `intSergeevFinset`, cardinality formulas, and `isAddSidonOfOrder_sergeevZModFinset`,
  `isAddSidonOfOrder_sergeevFinset`, `isAddSidonOfOrder_intSergeevFinset`.
* Concrete witnesses at `(n, k) = (2, 2)` and `(3, 2)`.
-/

public section

namespace Papers.arxiv_2304_03988

section BitLengthAndModulus

private lemma prime_nth_prime (i : ℕ) : Nat.Prime (Nat.nth Nat.Prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma two_lt_nth_prime {i : ℕ} (hi : 1 ≤ i) : 2 < Nat.nth Nat.Prime i := by
  rw [← Nat.nth_prime_zero_eq_two]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hi

private lemma nth_prime_odd {i : ℕ} (hi : 1 ≤ i) : Odd (Nat.nth Nat.Prime i) :=
  (prime_nth_prime i).odd_of_ne_two (two_lt_nth_prime hi).ne'

private lemma coprime_nth_prime_two_pow {i r : ℕ} (hi : 1 ≤ i) :
    Nat.Coprime (Nat.nth Nat.Prime i) (2 ^ r) := by
  obtain ⟨m, hm⟩ := nth_prime_odd hi
  have hnot : ¬ 2 ∣ Nat.nth Nat.Prime i := by omega
  exact ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot).symm.pow_right r

/-- The bit-length parameter $r = 1 + \lceil k \log_2 p_n \rceil$ in Sergeev's construction,
defined integrally as `1 + Nat.clog 2 (Nat.nth Nat.Prime n ^ k)`. -/
@[expose]
noncomputable def sergeevBitLen (n k : ℕ) : ℕ :=
  1 + Nat.clog 2 (Nat.nth Nat.Prime n ^ k)

/-- Definitional equality unfolding `sergeevBitLen`. -/
theorem sergeevBitLen_def (n k : ℕ) :
    sergeevBitLen n k = 1 + Nat.clog 2 (Nat.nth Nat.Prime n ^ k) := rfl

/-- The modulus $2^{r-2}$ of Sergeev's modular $B_k$-sequence `H[n, k]`. -/
@[expose]
noncomputable def sergeevModulus (n k : ℕ) : ℕ :=
  2 ^ (sergeevBitLen n k - 2)

/-- Definitional equality unfolding `sergeevModulus`. -/
theorem sergeevModulus_def (n k : ℕ) :
    sergeevModulus n k = 2 ^ (sergeevBitLen n k - 2) := rfl

/-- `sergeevModulus n k` is strictly positive for all `n, k`. -/
theorem sergeevModulus_pos (n k : ℕ) : 0 < sergeevModulus n k := Nat.two_pow_pos _

/-- `sergeevModulus n k` is nonzero for all `n, k`. -/
theorem sergeevModulus_ne_zero (n k : ℕ) : sergeevModulus n k ≠ 0 :=
  (sergeevModulus_pos n k).ne'

/-- `NeZero` instance for `sergeevModulus n k`. -/
instance instNeZeroSergeevModulus (n k : ℕ) : NeZero (sergeevModulus n k) :=
  ⟨sergeevModulus_ne_zero n k⟩

/-- Real-logarithm formula `sergeevBitLen n k = 1 + ⌈k * log_2 p_n⌉₊`. -/
theorem sergeevBitLen_eq_ceil_logb (n k : ℕ) :
    sergeevBitLen n k = 1 + ⌈(k : ℝ) * Real.logb 2 (Nat.nth Nat.Prime n : ℝ)⌉₊ := by
  rw [sergeevBitLen_def, ← Real.natCeil_logb_natCast 2 (Nat.nth Nat.Prime n ^ k),
    Nat.cast_pow, Real.logb_pow]
  norm_num

/-- For `1 ≤ n` and `1 ≤ k`, the bit-length satisfies `3 ≤ sergeevBitLen n k`. -/
theorem three_le_sergeevBitLen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    3 ≤ sergeevBitLen n k := by
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := two_lt_nth_prime hn
  have h1 : 3 ≤ Nat.nth Nat.Prime n ^ 1 := by simpa using hp3
  have hpow : 3 ≤ Nat.nth Nat.Prime n ^ k := h1.trans (Nat.pow_le_pow_right (by omega) hk)
  have hclog : 1 < Nat.clog 2 (Nat.nth Nat.Prime n ^ k) :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega : 2 ^ 1 < Nat.nth Nat.Prime n ^ k)
  rw [sergeevBitLen_def]; omega

/-- For `1 ≤ n` and `1 ≤ k`, `sergeevModulus n k < (Nat.nth Nat.Prime n) ^ k`
($2^{r-2} < p_n^k$). -/
theorem two_pow_sub_two_lt_nth_prime_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    sergeevModulus n k < Nat.nth Nat.Prime n ^ k := by
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := two_lt_nth_prime hn
  have h1p : 3 ≤ Nat.nth Nat.Prime n ^ 1 := by simpa using hp3
  have hpow3 : 3 ≤ Nat.nth Nat.Prime n ^ k := h1p.trans (Nat.pow_le_pow_right (by omega) hk)
  have h1 : 1 < Nat.nth Nat.Prime n ^ k := by omega
  have hsub : sergeevBitLen n k - 2 = (Nat.clog 2 (Nat.nth Nat.Prime n ^ k)).pred := by
    rw [sergeevBitLen_def, Nat.pred_eq_sub_one]; omega
  rw [sergeevModulus_def, hsub]
  exact Nat.pow_pred_clog_lt_self 2 h1

/-- For `1 ≤ n` and `1 ≤ k`, `(Nat.nth Nat.Prime n) ^ k < 2 ^ (sergeevBitLen n k - 1)`
($p_n^k < 2^{r-1}$). -/
theorem nth_prime_pow_lt_two_pow_sub_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.nth Nat.Prime n ^ k < 2 ^ (sergeevBitLen n k - 1) := by
  have hsub : sergeevBitLen n k - 1 = Nat.clog 2 (Nat.nth Nat.Prime n ^ k) := by
    rw [sergeevBitLen_def]; omega
  rw [hsub]
  have hle : Nat.nth Nat.Prime n ^ k ≤ 2 ^ Nat.clog 2 (Nat.nth Nat.Prime n ^ k) :=
    Nat.le_pow_clog (by decide) _
  have hodd : Odd (Nat.nth Nat.Prime n ^ k) := (nth_prime_odd hn).pow
  have hc_pos : Nat.clog 2 (Nat.nth Nat.Prime n ^ k) ≠ 0 := by
    have hr := three_le_sergeevBitLen hn hk
    rw [sergeevBitLen_def] at hr; omega
  refine lt_of_le_of_ne hle fun h ↦ (Nat.not_even_iff_odd.mpr hodd) ?_
  rw [h]
  exact even_two.pow_of_ne_zero hc_pos

end BitLengthAndModulus

section SergeevSequence

/-- For `1 ≤ i`, the `i`-th odd prime `Nat.nth Nat.Prime i` is coprime to
`2 ^ sergeevBitLen n k`. -/
theorem coprime_nth_prime_two_pow_sergeevBitLen {n k i : ℕ} (hi : 1 ≤ i) :
    Nat.Coprime (Nat.nth Nat.Prime i) (2 ^ sergeevBitLen n k) :=
  coprime_nth_prime_two_pow hi

/-- The `i`-th term `h_i` of Sergeev's construction `H[n, k]` (`0` at `i = 0`, and for `1 ≤ i`
the canonical base-`5` discrete logarithm of `p_i` up to `±1` in `ZMod (2 ^ sergeevBitLen n k)`). -/
@[expose]
noncomputable def sergeevTerm (n k i : ℕ) : ℕ :=
  if hi : 1 ≤ i then
    twoPowUnitLog5 (sergeevBitLen n k)
      (ZMod.unitOfCoprime (Nat.nth Nat.Prime i) (coprime_nth_prime_two_pow_sergeevBitLen hi))
  else 0

/-- Definitional equality unfolding `sergeevTerm`. -/
theorem sergeevTerm_def (n k i : ℕ) :
    sergeevTerm n k i =
      if hi : 1 ≤ i then
        twoPowUnitLog5 (sergeevBitLen n k)
          (ZMod.unitOfCoprime (Nat.nth Nat.Prime i) (coprime_nth_prime_two_pow_sergeevBitLen hi))
      else 0 := rfl

/-- At `i = 0`, `sergeevTerm n k 0 = 0`. -/
@[simp]
theorem sergeevTerm_zero (n k : ℕ) : sergeevTerm n k 0 = 0 := rfl

/-- Formula for `sergeevTerm n k i` when `1 ≤ i` with an arbitrary coprimality proof. -/
theorem sergeevTerm_of_one_le {n k i : ℕ} (hi : 1 ≤ i)
    (hcop : Nat.Coprime (Nat.nth Nat.Prime i) (2 ^ sergeevBitLen n k)) :
    sergeevTerm n k i =
      twoPowUnitLog5 (sergeevBitLen n k) (ZMod.unitOfCoprime (Nat.nth Nat.Prime i) hcop) := by
  simp [sergeevTerm_def, hi]

/-- Every term `sergeevTerm n k i` satisfies `sergeevTerm n k i < sergeevModulus n k`. -/
theorem sergeevTerm_lt (n k i : ℕ) : sergeevTerm n k i < sergeevModulus n k := by
  rw [sergeevTerm_def]
  split_ifs with hi
  · exact twoPowUnitLog5_lt _
  · exact sergeevModulus_pos n k

/-- Defining modular congruence for `1 ≤ i`: in `ZMod (2 ^ sergeevBitLen n k)`,
`p_i = 5 ^ h_i` or `p_i = -(5 ^ h_i)`. -/
theorem sergeevTerm_spec {n k i : ℕ} (hi : 1 ≤ i) :
    (Nat.nth Nat.Prime i : ZMod (2 ^ sergeevBitLen n k)) =
        (5 : ZMod (2 ^ sergeevBitLen n k)) ^ sergeevTerm n k i ∨
      (Nat.nth Nat.Prime i : ZMod (2 ^ sergeevBitLen n k)) =
        -((5 : ZMod (2 ^ sergeevBitLen n k)) ^ sergeevTerm n k i) := by
  let u : (ZMod (2 ^ sergeevBitLen n k))ˣ :=
    ZMod.unitOfCoprime (Nat.nth Nat.Prime i) (coprime_nth_prime_two_pow_sergeevBitLen hi)
  have hu := congrArg Units.val (eq_neg_one_pow_mul_unitFive_twoPowUnitLog5 u)
  have hterm : sergeevTerm n k i = twoPowUnitLog5 (sergeevBitLen n k) u :=
    sergeevTerm_of_one_le hi _
  rw [← hterm] at hu
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1)
      (twoPowUnitSign (sergeevBitLen n k) u) with hs0 | hs1
  · left
    rw [hs0, ZMod.val_zero, pow_zero, one_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitFive] at hu
    simpa [u, ZMod.coe_unitOfCoprime] using hu
  · right
    rw [hs1, ZMod.val_one'' (by decide), pow_one, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitFive] at hu
    simpa [u, ZMod.coe_unitOfCoprime] using hu

/-- Algorithmic bridge: for `1 ≤ i`, `twoPowDLog5Steps (sergeevBitLen n k)` returns
`some (sergeevTerm n k i)` on either `p_i` or `-p_i` modulo `2 ^ sergeevBitLen n k`. -/
theorem sergeevTerm_eq_twoPowDLog5Steps {n k i : ℕ} (hi : 1 ≤ i) :
    twoPowDLog5Steps (sergeevBitLen n k)
        (Nat.nth Nat.Prime i : ZMod (2 ^ sergeevBitLen n k)) =
      some (sergeevTerm n k i) ∨
    twoPowDLog5Steps (sergeevBitLen n k)
        (-(Nat.nth Nat.Prime i : ZMod (2 ^ sergeevBitLen n k))) =
      some (sergeevTerm n k i) := by
  let u : (ZMod (2 ^ sergeevBitLen n k))ˣ :=
    ZMod.unitOfCoprime (Nat.nth Nat.Prime i) (coprime_nth_prime_two_pow_sergeevBitLen hi)
  have h := twoPowDLog5Steps_or_neg_eq_some_twoPowUnitLog5 u
  have hterm : sergeevTerm n k i = twoPowUnitLog5 (sergeevBitLen n k) u :=
    sergeevTerm_of_one_le hi _
  simpa [u, hterm, ZMod.coe_unitOfCoprime] using h

/-- Sergeev's modular $B_k$-sequence `H[n, k]` viewed in `ZMod (sergeevModulus n k)`. -/
@[expose]
noncomputable def sergeevZModFinset (n k : ℕ) : Finset (ZMod (sergeevModulus n k)) :=
  (Finset.Icc 1 n).image (fun i ↦ (sergeevTerm n k i : ZMod (sergeevModulus n k)))

/-- Definitional equality unfolding `sergeevZModFinset`. -/
theorem sergeevZModFinset_def (n k : ℕ) :
    sergeevZModFinset n k =
      (Finset.Icc 1 n).image (fun i ↦ (sergeevTerm n k i : ZMod (sergeevModulus n k))) := rfl

/-- At `n = 0`, `sergeevZModFinset 0 k` is empty. -/
@[simp, grind =]
theorem sergeevZModFinset_zero (k : ℕ) : sergeevZModFinset 0 k = ∅ := by simp [sergeevZModFinset]

/-- Membership characterization for `sergeevZModFinset`. -/
@[simp, grind =]
theorem mem_sergeevZModFinset_iff {n k : ℕ} {x : ZMod (sergeevModulus n k)} :
    x ∈ sergeevZModFinset n k ↔
      ∃ i ∈ Finset.Icc 1 n, (sergeevTerm n k i : ZMod (sergeevModulus n k)) = x := by
  simp [sergeevZModFinset]

/-- Sergeev's integer $B_k$-sequence `H[n, k]` as a `Finset ℕ`. -/
@[expose]
noncomputable def sergeevFinset (n k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).image (sergeevTerm n k)

/-- Definitional equality unfolding `sergeevFinset`. -/
theorem sergeevFinset_def (n k : ℕ) :
    sergeevFinset n k = (Finset.Icc 1 n).image (sergeevTerm n k) := rfl

/-- At `n = 0`, `sergeevFinset 0 k` is empty. -/
@[simp, grind =]
theorem sergeevFinset_zero (k : ℕ) : sergeevFinset 0 k = ∅ := by simp [sergeevFinset]

/-- Membership characterization for `sergeevFinset`. -/
@[simp, grind =]
theorem mem_sergeevFinset_iff {n k x : ℕ} :
    x ∈ sergeevFinset n k ↔ ∃ i ∈ Finset.Icc 1 n, sergeevTerm n k i = x := by
  simp [sergeevFinset]

/-- Modular reduction of `sergeevFinset n k` equals `sergeevZModFinset n k`. -/
theorem sergeevZModFinset_eq_image_natCast (n k : ℕ) :
    sergeevZModFinset n k =
      (sergeevFinset n k).image (Nat.cast : ℕ → ZMod (sergeevModulus n k)) := by
  rw [sergeevZModFinset_def, sergeevFinset_def, Finset.image_image]
  rfl

private lemma eq_of_natCast_eq_or_neg_of_lt_two_pow_sub_one
    {r A B : ℕ} (hr : 1 ≤ r) (hA0 : 0 < A) (hB0 : 0 < B)
    (hA : A < 2 ^ (r - 1)) (hB : B < 2 ^ (r - 1))
    (h : (A : ZMod (2 ^ r)) = B ∨ (A : ZMod (2 ^ r)) = -B) :
    A = B := by
  have h2pow : 2 ^ (r - 1) + 2 ^ (r - 1) = 2 ^ r := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hr]
  have hAr : A < 2 ^ r := lt_of_lt_of_le hA (by omega)
  have hBr : B < 2 ^ r := lt_of_lt_of_le hB (by omega)
  rcases h with heq | hneg
  · have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hAr, ZMod.val_natCast_of_lt hBr] at hval
  · exfalso
    have hzero : ((A + B : ℕ) : ZMod (2 ^ r)) = 0 := by
      push_cast; rw [hneg, neg_add_cancel]
    have hdvd : 2 ^ r ∣ A + B := (ZMod.natCast_eq_zero_iff (A + B) (2 ^ r)).mp hzero
    have hle : 2 ^ r ≤ A + B := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma sergeevTerm_injOn (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 n : Set ℕ).InjOn (sergeevTerm n k) := by
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  have hn : 1 ≤ n := hi.1.trans hi.2
  have hr : 3 ≤ sergeevBitLen n k := three_le_sergeevBitLen hn hk
  let ui : (ZMod (2 ^ sergeevBitLen n k))ˣ :=
    ZMod.unitOfCoprime (Nat.nth Nat.Prime i) (coprime_nth_prime_two_pow_sergeevBitLen hi.1)
  let uj : (ZMod (2 ^ sergeevBitLen n k))ˣ :=
    ZMod.unitOfCoprime (Nat.nth Nat.Prime j) (coprime_nth_prime_two_pow_sergeevBitLen hj.1)
  have hlog : twoPowUnitLog5 (sergeevBitLen n k) ui = twoPowUnitLog5 (sergeevBitLen n k) uj := by
    rwa [← sergeevTerm_of_one_le hi.1, ← sergeevTerm_of_one_le hj.1]
  have hu : ui = uj ∨ ui = -uj := (twoPowUnitLog5_eq_iff ui uj).mp hlog
  have hmod : (Nat.nth Nat.Prime i : ZMod (2 ^ sergeevBitLen n k)) = Nat.nth Nat.Prime j ∨
      (Nat.nth Nat.Prime i : ZMod (2 ^ sergeevBitLen n k)) = -Nat.nth Nat.Prime j := by
    rcases hu with h1 | h2
    · left; simpa [ui, uj, ZMod.coe_unitOfCoprime] using congrArg Units.val h1
    · right; simpa [ui, uj, ZMod.coe_unitOfCoprime] using congrArg Units.val h2
  have hpi_le : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime n :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime hi.2
  have hpj_le : Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime n :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime hj.2
  have hpn_le : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime n ^ k := Nat.le_self_pow (by omega) _
  have hpn_lt : Nat.nth Nat.Prime n ^ k < 2 ^ (sergeevBitLen n k - 1) :=
    nth_prime_pow_lt_two_pow_sub_one hn hk
  have hp_eq : Nat.nth Nat.Prime i = Nat.nth Nat.Prime j :=
    eq_of_natCast_eq_or_neg_of_lt_two_pow_sub_one (by omega)
      (prime_nth_prime i).pos (prime_nth_prime j).pos
      (lt_of_le_of_lt (hpi_le.trans hpn_le) hpn_lt)
      (lt_of_le_of_lt (hpj_le.trans hpn_le) hpn_lt) hmod
  exact Nat.nth_injective Nat.infinite_setOfPred_prime hp_eq

/-- For `1 ≤ k`, `sergeevFinset n k` has cardinality `n`. -/
theorem card_sergeevFinset (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : (sergeevFinset n k).card = n := by
  rw [sergeevFinset_def, Finset.card_image_of_injOn (sergeevTerm_injOn n hk), Nat.card_Icc]
  omega

/-- At `n = 0`, `(sergeevFinset 0 k).card = 0`. -/
theorem card_sergeevFinset_zero (k : ℕ) : (sergeevFinset 0 k).card = 0 := by simp

/-- For `1 ≤ k`, `sergeevZModFinset n k` has cardinality `n`. -/
theorem card_sergeevZModFinset (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (sergeevZModFinset n k).card = n := by
  rw [sergeevZModFinset_eq_image_natCast, Finset.card_image_of_injOn, card_sergeevFinset n hk]
  intro a ha b hb hab
  have ha_lt : a < sergeevModulus n k := by
    obtain ⟨i, _, rfl⟩ := mem_sergeevFinset_iff.mp (Finset.mem_coe.mp ha)
    exact sergeevTerm_lt n k i
  have hb_lt : b < sergeevModulus n k := by
    obtain ⟨j, _, rfl⟩ := mem_sergeevFinset_iff.mp (Finset.mem_coe.mp hb)
    exact sergeevTerm_lt n k j
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

/-- At `n = 0`, `(sergeevZModFinset 0 k).card = 0`. -/
theorem card_sergeevZModFinset_zero (k : ℕ) : (sergeevZModFinset 0 k).card = 0 := by simp

private lemma eq_or_neg_unit_of_sergeevTerm {n k i : ℕ} (hi : 1 ≤ i) :
    let u : (ZMod (2 ^ sergeevBitLen n k))ˣ :=
      ZMod.unitOfCoprime (Nat.nth Nat.Prime i) (coprime_nth_prime_two_pow_sergeevBitLen hi)
    (ZMod.unitFive (n := sergeevBitLen n k)) ^ sergeevTerm n k i = u ∨
      (ZMod.unitFive (n := sergeevBitLen n k)) ^ sergeevTerm n k i = -u := by
  intro u
  have hu := eq_neg_one_pow_mul_unitFive_twoPowUnitLog5 u
  have hterm : sergeevTerm n k i = twoPowUnitLog5 (sergeevBitLen n k) u :=
    sergeevTerm_of_one_le hi _
  rw [← hterm] at hu
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1)
      (twoPowUnitSign (sergeevBitLen n k) u) with hs0 | hs1
  · left; rw [hs0, ZMod.val_zero, pow_zero, one_mul] at hu; exact hu.symm
  · right; rw [hs1, ZMod.val_one'' (by decide), pow_one, neg_one_mul] at hu
    exact neg_eq_iff_eq_neg.mpr hu |>.symm

private lemma prod_unitFive_pow_sergeevTerm {n k : ℕ} (f : Fin k → ℕ) (hf : ∀ t, 1 ≤ f t) :
    let r := sergeevBitLen n k
    (ZMod.unitFive (n := r)) ^ (∑ t, sergeevTerm n k (f t)) =
        (∏ t, ZMod.unitOfCoprime (Nat.nth Nat.Prime (f t))
          (coprime_nth_prime_two_pow_sergeevBitLen (hf t))) ∨
      (ZMod.unitFive (n := r)) ^ (∑ t, sergeevTerm n k (f t)) =
        -(∏ t, ZMod.unitOfCoprime (Nat.nth Nat.Prime (f t))
          (coprime_nth_prime_two_pow_sergeevBitLen (hf t))) := by
  intro r
  rw [← Finset.prod_pow_eq_pow_sum]
  have hsign : ∀ t : Fin k, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (ZMod.unitFive (n := r)) ^ sergeevTerm n k (f t) =
        (if s = 1 then 1 else -1) *
          ZMod.unitOfCoprime (Nat.nth Nat.Prime (f t))
            (coprime_nth_prime_two_pow_sergeevBitLen (hf t)) := by
    intro t
    rcases eq_or_neg_unit_of_sergeevTerm (n := n) (k := k) (hf t) with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  choose s hs_pm hs_eq using hsign
  have hprod : (∏ t : Fin k, (ZMod.unitFive (n := r)) ^ sergeevTerm n k (f t)) =
      (∏ t : Fin k, (if s t = 1 then (1 : (ZMod (2 ^ r))ˣ) else -1)) *
        (∏ t : Fin k, ZMod.unitOfCoprime (Nat.nth Nat.Prime (f t))
          (coprime_nth_prime_two_pow_sergeevBitLen (hf t))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ hs_eq t
  have hε : ∀ S : Finset (Fin k),
      (∏ t ∈ S, (if s t = 1 then (1 : (ZMod (2 ^ r))ˣ) else -1)) = 1 ∨
      (∏ t ∈ S, (if s t = 1 then (1 : (ZMod (2 ^ r))ˣ) else -1)) = -1 := by
    intro S; classical
    induction S using Finset.induction with
    | empty => left; simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      rcases hs_pm a with ha1 | ha1 <;> rcases ih with hS | hS
      · left; simp [ha1, hS]
      · right; simp [ha1, hS]
      · right; simp [ha1, hS]
      · left; simp [ha1, hS]
  rcases hε Finset.univ with h1 | h1
  · left; rw [hprod, h1, one_mul]
  · right; rw [hprod, h1, neg_one_mul]

/-- Sergeev's modular set `sergeevZModFinset n k` is an additive $B_k[1]$-sequence in
`ZMod (sergeevModulus n k)` for all `n` and `k`. -/
theorem isAddSidonOfOrder_sergeevZModFinset (n k : ℕ) :
    Set.IsAddSidonOfOrder
      (sergeevZModFinset n k : Set (ZMod (sergeevModulus n k))) k 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Set.isAddSidonOfOrder_zero le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [sergeevZModFinset_zero, Finset.coe_empty]
    exact Set.isAddSidonOfOrder_empty hk
  refine isAddSidonOfOrder_one_iff_multiset_eq.mpr fun a b ha hb hsum ↦ ?_
  choose ia hia_mem hia_eq using fun t : Fin k ↦
    mem_sergeevZModFinset_iff.mp (Finset.mem_coe.mp (ha t))
  choose ib hib_mem hib_eq using fun t : Fin k ↦
    mem_sergeevZModFinset_iff.mp (Finset.mem_coe.mp (hb t))
  have hia_one : ∀ t, 1 ≤ ia t := fun t ↦ (Finset.mem_Icc.mp (hia_mem t)).1
  have hib_one : ∀ t, 1 ≤ ib t := fun t ↦ (Finset.mem_Icc.mp (hib_mem t)).1
  have hsum_nat :
      ((∑ t : Fin k, sergeevTerm n k (ia t) : ℕ) : ZMod (2 ^ (sergeevBitLen n k - 2))) =
        ((∑ t : Fin k, sergeevTerm n k (ib t) : ℕ) : ZMod (2 ^ (sergeevBitLen n k - 2))) := by
    rw [← sergeevModulus_def]; push_cast; simpa [hia_eq, hib_eq] using hsum
  have hpow5 := unitFive_pow_eq_iff.mpr hsum_nat
  let A : ℕ := ∏ t : Fin k, Nat.nth Nat.Prime (ia t)
  let B : ℕ := ∏ t : Fin k, Nat.nth Nat.Prime (ib t)
  let uprodA : (ZMod (2 ^ sergeevBitLen n k))ˣ :=
    ∏ t : Fin k, ZMod.unitOfCoprime (Nat.nth Nat.Prime (ia t))
      (coprime_nth_prime_two_pow_sergeevBitLen (hia_one t))
  let uprodB : (ZMod (2 ^ sergeevBitLen n k))ˣ :=
    ∏ t : Fin k, ZMod.unitOfCoprime (Nat.nth Nat.Prime (ib t))
      (coprime_nth_prime_two_pow_sergeevBitLen (hib_one t))
  have hprod_unit : uprodA = uprodB ∨ uprodA = -uprodB := by
    rcases prod_unitFive_pow_sergeevTerm (n := n) (k := k) ia hia_one with ha5 | ha5 <;>
      rcases prod_unitFive_pow_sergeevTerm (n := n) (k := k) ib hib_one with hb5 | hb5
    · exact Or.inl (ha5.symm.trans (hpow5.trans hb5))
    · right; dsimp only [uprodA, uprodB]; rw [← ha5, hpow5, hb5]
    · right; dsimp only [uprodA, uprodB]; rw [← hb5, ← hpow5, ha5, neg_neg]
    · exact Or.inl (neg_inj.mp (ha5.symm.trans (hpow5.trans hb5)))
  have hval_prod : ∀ f : Fin k → ℕ, ∀ hf : ∀ t, 1 ≤ f t,
      ((∏ t : Fin k, ZMod.unitOfCoprime (Nat.nth Nat.Prime (f t))
          (coprime_nth_prime_two_pow_sergeevBitLen (hf t)) :
          (ZMod (2 ^ sergeevBitLen n k))ˣ) : ZMod (2 ^ sergeevBitLen n k)) =
        (∏ t : Fin k, Nat.nth Nat.Prime (f t) : ℕ) := fun f hf ↦ by
    rw [← Units.coeHom_apply, map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [Units.coeHom_apply, ZMod.coe_unitOfCoprime]
  have hmod : (A : ZMod (2 ^ sergeevBitLen n k)) = B ∨
      (A : ZMod (2 ^ sergeevBitLen n k)) = -B := by
    rcases hprod_unit with h1 | h2
    · left; have hv := congrArg Units.val h1; dsimp only [uprodA, uprodB] at hv
      rwa [hval_prod ia hia_one, hval_prod ib hib_one] at hv
    · right; have hv := congrArg Units.val h2; dsimp only [uprodA, uprodB] at hv
      rwa [Units.val_neg, hval_prod ia hia_one, hval_prod ib hib_one] at hv
  have hA_le : A ≤ Nat.nth Nat.Prime n ^ k :=
    (Finset.prod_le_prod fun t _ ↦ Nat.nth_monotone Nat.infinite_setOfPred_prime
      (Finset.mem_Icc.mp (hia_mem t)).2).trans_eq (by simp)
  have hB_le : B ≤ Nat.nth Nat.Prime n ^ k :=
    (Finset.prod_le_prod fun t _ ↦ Nat.nth_monotone Nat.infinite_setOfPred_prime
      (Finset.mem_Icc.mp (hib_mem t)).2).trans_eq (by simp)
  have hr : 3 ≤ sergeevBitLen n k := three_le_sergeevBitLen hn hk
  have hpn_lt : Nat.nth Nat.Prime n ^ k < 2 ^ (sergeevBitLen n k - 1) :=
    nth_prime_pow_lt_two_pow_sub_one hn hk
  have hAB : A = B := eq_of_natCast_eq_or_neg_of_lt_two_pow_sub_one (by omega)
    (Finset.prod_pos fun t _ ↦ (prime_nth_prime (ia t)).pos)
    (Finset.prod_pos fun t _ ↦ (prime_nth_prime (ib t)).pos)
    (lt_of_le_of_lt hA_le hpn_lt) (lt_of_le_of_lt hB_le hpn_lt) hmod
  let la : List ℕ := List.ofFn (fun t : Fin k ↦ Nat.nth Nat.Prime (ia t))
  let lb : List ℕ := List.ofFn (fun t : Fin k ↦ Nat.nth Nat.Prime (ib t))
  have hla_perm : List.Perm la (Nat.primeFactorsList A) :=
    Nat.primeFactorsList_unique (by simp [la, A, List.prod_ofFn]) fun p hp ↦ by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hp; exact prime_nth_prime (ia t)
  have hlb_perm : List.Perm lb (Nat.primeFactorsList B) :=
    Nat.primeFactorsList_unique (by simp [lb, B, List.prod_ofFn]) fun p hp ↦ by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hp; exact prime_nth_prime (ib t)
  have hmult_p : (Multiset.ofList (List.ofFn ia)).map (Nat.nth Nat.Prime) =
      (Multiset.ofList (List.ofFn ib)).map (Nat.nth Nat.Prime) := by
    have hcoe : (la : Multiset ℕ) = (lb : Multiset ℕ) :=
      Quotient.sound ((hAB ▸ hla_perm).trans hlb_perm.symm)
    simpa [la, lb, Multiset.map_coe, List.map_ofFn, Function.comp_def] using hcoe
  have hmult_i : Multiset.ofList (List.ofFn ia) = Multiset.ofList (List.ofFn ib) :=
    Multiset.map_injective (Nat.nth_injective Nat.infinite_setOfPred_prime) hmult_p
  have hmap := congrArg
    (Multiset.map (fun i ↦ (sergeevTerm n k i : ZMod (sergeevModulus n k)))) hmult_i
  have hfunA : (fun t ↦ (sergeevTerm n k (ia t) : ZMod (sergeevModulus n k))) = a := funext hia_eq
  have hfunB : (fun t ↦ (sergeevTerm n k (ib t) : ZMod (sergeevModulus n k))) = b := funext hib_eq
  simpa [Multiset.map_coe, List.map_ofFn, Function.comp_def, hfunA, hfunB] using hmap

/-- Sergeev's integer set `sergeevFinset n k` is an additive $B_k[1]$-sequence in `ℕ`
for all `n` and `k`. -/
theorem isAddSidonOfOrder_sergeevFinset (n k : ℕ) :
    Set.IsAddSidonOfOrder (sergeevFinset n k : Set ℕ) k 1 := by
  have hlt : ∀ a ∈ sergeevFinset n k, a < sergeevModulus n k := fun a ha ↦ by
    obtain ⟨i, _, rfl⟩ := mem_sergeevFinset_iff.mp ha
    exact sergeevTerm_lt n k i
  have hmod : Set.IsAddSidonOfOrder
      (((sergeevFinset n k).image (Nat.cast : ℕ → ZMod (sergeevModulus n k)) :
        Finset (ZMod (sergeevModulus n k))) : Set (ZMod (sergeevModulus n k))) k 1 := by
    rw [← sergeevZModFinset_eq_image_natCast]
    exact isAddSidonOfOrder_sergeevZModFinset n k
  exact (isAddSidonOfOrder_of_zmod_natCast_lt hlt hmod).1

end SergeevSequence

section IntSergeevSequence

/-- Sergeev's integer $B_k$-sequence `H[n, k]` viewed as a `Finset ℤ`. -/
@[expose]
noncomputable def intSergeevFinset (n k : ℕ) : Finset ℤ :=
  (sergeevFinset n k).image (Nat.cast : ℕ → ℤ)

/-- Definitional equality unfolding `intSergeevFinset`. -/
theorem intSergeevFinset_def (n k : ℕ) :
    intSergeevFinset n k = (sergeevFinset n k).image (Nat.cast : ℕ → ℤ) := rfl

/-- At `n = 0`, `intSergeevFinset 0 k` is empty. -/
@[simp, grind =]
theorem intSergeevFinset_zero (k : ℕ) : intSergeevFinset 0 k = ∅ := by simp [intSergeevFinset]

/-- Membership characterization for `intSergeevFinset`. -/
@[simp, grind =]
theorem mem_intSergeevFinset_iff {n k : ℕ} {x : ℤ} :
    x ∈ intSergeevFinset n k ↔ ∃ i ∈ Finset.Icc 1 n, (sergeevTerm n k i : ℤ) = x := by
  simp only [intSergeevFinset, Finset.mem_image, mem_sergeevFinset_iff]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨sergeevTerm n k i, ⟨i, hi, rfl⟩, rfl⟩

/-- Coercing `intSergeevFinset n k` to `Set ℤ` equals the `Nat.cast` image of
`sergeevFinset n k`. -/
theorem coe_intSergeevFinset (n k : ℕ) :
    (intSergeevFinset n k : Set ℤ) = (Nat.cast : ℕ → ℤ) '' (sergeevFinset n k : Set ℕ) := by
  rw [intSergeevFinset, Finset.coe_image]

/-- For `1 ≤ k`, `intSergeevFinset n k` has cardinality `n`. -/
theorem card_intSergeevFinset (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (intSergeevFinset n k).card = n := by
  rw [intSergeevFinset, Finset.card_image_of_injective _ Nat.cast_injective,
    card_sergeevFinset n hk]

/-- At `n = 0`, `(intSergeevFinset 0 k).card = 0`. -/
theorem card_intSergeevFinset_zero (k : ℕ) : (intSergeevFinset 0 k).card = 0 := by simp

/-- Sergeev's integer set `intSergeevFinset n k` is an additive $B_k[1]$-sequence in `ℤ`
for all `n` and `k`. -/
theorem isAddSidonOfOrder_intSergeevFinset (n k : ℕ) :
    Set.IsAddSidonOfOrder (intSergeevFinset n k : Set ℤ) k 1 := by
  have himg : (intSergeevFinset n k : Set ℤ) =
      (Nat.castAddMonoidHom ℤ : ℕ →+ ℤ) '' (sergeevFinset n k : Set ℕ) :=
    coe_intSergeevFinset n k
  rw [himg]
  exact isAddSidonOfOrder_image_of_addMonoidHom_injective Nat.cast_injective
    (isAddSidonOfOrder_sergeevFinset n k)

end IntSergeevSequence

section ConcreteWitnesses

private lemma sergeevTerm_eq_of_bitLen {n k i r h : ℕ} (hi : 1 ≤ i)
    (hr : sergeevBitLen n k = r) (hh : h < 2 ^ (r - 2))
    (hcong : (Nat.nth Nat.Prime i : ZMod (2 ^ r)) = (5 : ZMod (2 ^ r)) ^ h ∨
      (Nat.nth Nat.Prime i : ZMod (2 ^ r)) = -((5 : ZMod (2 ^ r)) ^ h)) :
    sergeevTerm n k i = h := by
  subst hr
  rw [sergeevTerm_of_one_le hi (coprime_nth_prime_two_pow_sergeevBitLen hi)]
  rcases hcong with hp | hn
  · have hu : ZMod.unitOfCoprime (Nat.nth Nat.Prime i)
        (coprime_nth_prime_two_pow_sergeevBitLen hi) =
        (ZMod.unitFive (n := sergeevBitLen n k)) ^ h := by
      ext; simpa [ZMod.coe_unitOfCoprime, Units.val_pow_eq_pow_val, ZMod.coe_unitFive] using hp
    rw [hu, twoPowUnitLog5_unitFive_pow hh]
  · have hu : ZMod.unitOfCoprime (Nat.nth Nat.Prime i)
        (coprime_nth_prime_two_pow_sergeevBitLen hi) =
        -(ZMod.unitFive (n := sergeevBitLen n k)) ^ h := by
      ext; simpa [ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_pow_eq_pow_val,
        ZMod.coe_unitFive] using hn
    rw [hu, twoPowUnitLog5_neg_unitFive_pow hh]

/-- At `n = 2, k = 2`, the Sergeev bit-length is `6`. -/
theorem sergeevBitLen_two_two : sergeevBitLen 2 2 = 6 := by
  rw [sergeevBitLen_def, Nat.nth_prime_two_eq_five]; decide

/-- At `n = 2, k = 2`, the Sergeev modulus is `16`. -/
theorem sergeevModulus_two_two : sergeevModulus 2 2 = 16 := by
  rw [sergeevModulus_def, sergeevBitLen_two_two]; norm_num

/-- At `n = 2, k = 2`, `sergeevTerm 2 2 1 = 3` (matching `3 ≡ -5^3 (mod 64)`). -/
theorem sergeevTerm_two_two_one : sergeevTerm 2 2 1 = 3 :=
  sergeevTerm_eq_of_bitLen (by decide) sergeevBitLen_two_two (by decide)
    (Or.inr (by rw [Nat.nth_prime_one_eq_three]; decide))

/-- At `n = 2, k = 2`, `sergeevTerm 2 2 2 = 1` (matching `5 ≡ 5^1 (mod 64)`). -/
theorem sergeevTerm_two_two_two : sergeevTerm 2 2 2 = 1 :=
  sergeevTerm_eq_of_bitLen (by decide) sergeevBitLen_two_two (by decide)
    (Or.inl (by rw [Nat.nth_prime_two_eq_five]; decide))

/-- Concrete evaluation at `n = 2, k = 2`: `sergeevFinset 2 2 = {1, 3}`. -/
theorem sergeevFinset_two_two : sergeevFinset 2 2 = {1, 3} := by
  rw [sergeevFinset_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.image_insert,
    Finset.image_singleton, sergeevTerm_two_two_one, sergeevTerm_two_two_two]
  ext x; simp [or_comm]

/-- Concrete witness at `n = 2, k = 2`: cardinality `2`, all entries `< sergeevModulus 2 2 = 16`,
and $B_2[1]$-property in both `ZMod (sergeevModulus 2 2)` and `ℕ`. -/
theorem sergeev_two_two_witness :
    (sergeevFinset 2 2).card = 2 ∧
      (∀ h ∈ sergeevFinset 2 2, h < sergeevModulus 2 2) ∧
      Set.IsAddSidonOfOrder
        (sergeevZModFinset 2 2 : Set (ZMod (sergeevModulus 2 2))) 2 1 ∧
      Set.IsAddSidonOfOrder (sergeevFinset 2 2 : Set ℕ) 2 1 :=
  ⟨card_sergeevFinset 2 (by decide), fun _ hh ↦ by
      obtain ⟨i, _, rfl⟩ := mem_sergeevFinset_iff.mp hh
      exact sergeevTerm_lt 2 2 i,
    isAddSidonOfOrder_sergeevZModFinset 2 2, isAddSidonOfOrder_sergeevFinset 2 2⟩

/-- At `n = 3, k = 2`, the Sergeev bit-length is `7`. -/
theorem sergeevBitLen_three_two : sergeevBitLen 3 2 = 7 := by
  rw [sergeevBitLen_def, Nat.nth_prime_three_eq_seven]; decide

/-- At `n = 3, k = 2`, the Sergeev modulus is `32`. -/
theorem sergeevModulus_three_two : sergeevModulus 3 2 = 32 := by
  rw [sergeevModulus_def, sergeevBitLen_three_two]; norm_num

/-- At `n = 3, k = 2`, `sergeevTerm 3 2 1 = 3` (matching `3 ≡ -5^3 (mod 128)`). -/
theorem sergeevTerm_three_two_one : sergeevTerm 3 2 1 = 3 :=
  sergeevTerm_eq_of_bitLen (by decide) sergeevBitLen_three_two (by decide)
    (Or.inr (by rw [Nat.nth_prime_one_eq_three]; decide))

/-- At `n = 3, k = 2`, `sergeevTerm 3 2 2 = 1` (matching `5 ≡ 5^1 (mod 128)`). -/
theorem sergeevTerm_three_two_two : sergeevTerm 3 2 2 = 1 :=
  sergeevTerm_eq_of_bitLen (by decide) sergeevBitLen_three_two (by decide)
    (Or.inl (by rw [Nat.nth_prime_two_eq_five]; decide))

/-- At `n = 3, k = 2`, `sergeevTerm 3 2 3 = 10` (matching `7 ≡ -5^10 (mod 128)`). -/
theorem sergeevTerm_three_two_three : sergeevTerm 3 2 3 = 10 :=
  sergeevTerm_eq_of_bitLen (by decide) sergeevBitLen_three_two (by decide)
    (Or.inr (by rw [Nat.nth_prime_three_eq_seven]; decide))

/-- Concrete evaluation at `n = 3, k = 2`: `sergeevFinset 3 2 = {1, 3, 10}`. -/
theorem sergeevFinset_three_two : sergeevFinset 3 2 = {1, 3, 10} := by
  rw [sergeevFinset_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton, sergeevTerm_three_two_one,
    sergeevTerm_three_two_two, sergeevTerm_three_two_three]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Concrete witness at `n = 3, k = 2`: cardinality `3`, all entries `< sergeevModulus 3 2 = 32`,
and $B_2[1]$-property in both `ZMod (sergeevModulus 3 2)` and `ℕ`. -/
theorem sergeev_three_two_witness :
    (sergeevFinset 3 2).card = 3 ∧
      (∀ h ∈ sergeevFinset 3 2, h < sergeevModulus 3 2) ∧
      Set.IsAddSidonOfOrder
        (sergeevZModFinset 3 2 : Set (ZMod (sergeevModulus 3 2))) 2 1 ∧
      Set.IsAddSidonOfOrder (sergeevFinset 3 2 : Set ℕ) 2 1 :=
  ⟨card_sergeevFinset 3 (by decide), fun _ hh ↦ by
      obtain ⟨i, _, rfl⟩ := mem_sergeevFinset_iff.mp hh
      exact sergeevTerm_lt 3 2 i,
    isAddSidonOfOrder_sergeevZModFinset 3 2, isAddSidonOfOrder_sergeevFinset 3 2⟩

/-- Concrete integer $B_2$-sequence witness at `n = 2, k = 2`: `intSergeevFinset 2 2 = {1, 3}`. -/
theorem intSergeevFinset_two_two : intSergeevFinset 2 2 = {1, 3} := by
  rw [intSergeevFinset_def, sergeevFinset_two_two]; decide

/-- Concrete integer witness at `n = 2, k = 2`: cardinality `2`, `natAbs < sergeevModulus 2 2`,
and $B_2[1]$-property in `ℤ`. -/
theorem intSergeev_two_two_witness :
    (intSergeevFinset 2 2).card = 2 ∧
      (∀ x ∈ intSergeevFinset 2 2, x.natAbs < sergeevModulus 2 2) ∧
      Set.IsAddSidonOfOrder (intSergeevFinset 2 2 : Set ℤ) 2 1 :=
  ⟨card_intSergeevFinset 2 (by decide), fun _ hx ↦ by
      obtain ⟨i, _, rfl⟩ := mem_intSergeevFinset_iff.mp hx; simpa using sergeevTerm_lt 2 2 i,
    isAddSidonOfOrder_intSergeevFinset 2 2⟩

/-- Concrete integer $B_2$-sequence witness at `n = 3, k = 2`:
`intSergeevFinset 3 2 = {1, 3, 10}`. -/
theorem intSergeevFinset_three_two : intSergeevFinset 3 2 = {1, 3, 10} := by
  rw [intSergeevFinset_def, sergeevFinset_three_two]; decide

/-- Concrete integer witness at `n = 3, k = 2`: cardinality `3`, `natAbs < sergeevModulus 3 2`,
and $B_2[1]$-property in `ℤ`. -/
theorem intSergeev_three_two_witness :
    (intSergeevFinset 3 2).card = 3 ∧
      (∀ x ∈ intSergeevFinset 3 2, x.natAbs < sergeevModulus 3 2) ∧
      Set.IsAddSidonOfOrder (intSergeevFinset 3 2 : Set ℤ) 2 1 :=
  ⟨card_intSergeevFinset 3 (by decide), fun _ hx ↦ by
      obtain ⟨i, _, rfl⟩ := mem_intSergeevFinset_iff.mp hx; simpa using sergeevTerm_lt 3 2 i,
    isAddSidonOfOrder_intSergeevFinset 3 2⟩

end ConcreteWitnesses

end Papers.arxiv_2304_03988
