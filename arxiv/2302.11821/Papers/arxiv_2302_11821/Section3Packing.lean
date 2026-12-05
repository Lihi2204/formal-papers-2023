module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Han, Sanjeev Saxena, "Storage in
   Computational Geometry", arXiv:2302.11821, https://arxiv.org/abs/2302.11821. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Base-`2 ^ k` Rational Packing and Tree-Hierarchy Depth (`arXiv:2302.11821`)

This module formalizes the sound combinatorial and arithmetic components of Section 3
(`main.tex:395-408`) of Yijie Han and Sanjeev Saxena, *Storage in Computational Geometry*
(`arXiv:2302.11821`):

1. **Packing 6 rational numbers into 2 natural numbers** (`main.tex:396-400`): using `k`-bit two's
   complement encoding of the 12 numerator/denominator integers into the exact base-`2 ^ k` word
   `a₁ * 2^(11k) + b₁ * 2^(10k) + ... + a₆ * 2^k + b₆`, together with an explicit counterexample
   showing that the source's weak inequality `2^k ≥ 2 * aᵢ` collides at `a = ±2^(k-1)` and the
   sharp strict-inequality repair `2 * |aᵢ| < 2^k`.
2. **Combinatorial `18 → 17` hierarchy depth bound** (`main.tex:401-403`): iterating the block
   reduction `m ↦ 17 * (m / 18) + m % 18` reduces `n` items below `18` within at most
   `⌈log_{18/17} n⌉` levels.

## Main results

* `twos_complement_boundary_counterexample`: `2 ^ 2 ≥ 2 * 2`, yet `2` and `-2` collide under
  2-bit two's complement (`main.tex:398`).
* `unpackSixRationals_packSixRationals` and `packSixRationals_injective`: exact round-trip
  decoding and injectivity of the base-`2 ^ k` packing of 6 rational numbers into `ℕ × ℕ`.
* `packLevelStep_iterate_lt_eighteen`: after `⌈log_{18/17} n⌉` reduction levels, fewer than `18`
  items remain (`main.tex:402`).
-/

public section

namespace Papers.arxiv_2302_11821

/-! ### Two's-complement limb encoding and base-`2 ^ k` packing of 6 rationals -/

/-- Unsigned `k`-bit two's-complement bit pattern of an integer `x` (`main.tex:397-398`). -/
def twosComplementEncode (k : ℕ) (x : ℤ) : ℕ :=
  if 0 ≤ x then x.toNat else 2 ^ k - (-x).toNat

/-- Decode a `k`-bit unsigned two's-complement integer back to `ℤ`. -/
def twosComplementDecode (k : ℕ) (u : ℕ) : ℤ :=
  if u < 2 ^ (k - 1) then (u : ℤ) else (u : ℤ) - (2 ^ k : ℤ)

/-- Boundary counterexample to the weak inequality `2^k ≥ max {2 aᵢ, 2 bᵢ}` in `main.tex:398`:
for `k = 2`, both `a = 2` and `a = -2` satisfy `2 * |a| ≤ 2^k`, yet they produce the same
2-bit two's-complement unsigned word `2`. -/
theorem twos_complement_boundary_counterexample :
    2 * (2 : ℤ).natAbs ≤ 2 ^ 2 ∧
      2 * (-2 : ℤ).natAbs ≤ 2 ^ 2 ∧
      twosComplementEncode 2 2 = twosComplementEncode 2 (-2) := by
  decide

theorem twosComplementEncode_lt {k : ℕ} {x : ℤ}
    (hx : 2 * x.natAbs < 2 ^ k) :
    twosComplementEncode k x < 2 ^ k := by
  unfold twosComplementEncode
  split_ifs with h0
  · have h1 : x.toNat = x.natAbs := by omega
    omega
  · have hpos : 0 < (-x).toNat := by omega
    have hlt : (-x).toNat < 2 ^ k := by
      have : (-x).toNat = x.natAbs := by omega
      omega
    omega

theorem twosComplementDecode_encode {k : ℕ} {x : ℤ} (hk : 1 ≤ k)
    (hx : 2 * x.natAbs < 2 ^ k) :
    twosComplementDecode k (twosComplementEncode k x) = x := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hhalf : x.natAbs < 2 ^ (k - 1) := by omega
  unfold twosComplementEncode twosComplementDecode
  split_ifs with h0 hlt hlt'
  · omega
  · have : x.toNat = x.natAbs := by omega
    omega
  · have : (-x).toNat = x.natAbs := by omega
    have hpos : 0 < (-x).toNat := by omega
    omega
  · have hnat : (-x).toNat = x.natAbs := by omega
    have hle : (-x).toNat ≤ 2 ^ k := by omega
    have hcast : ((2 ^ k - (-x).toNat : ℕ) : ℤ) = (2 ^ k : ℤ) - ((-x).toNat : ℤ) := by
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    rw [hcast]
    omega

/-- The 12 signed integer components `(a₁, b₁, ..., a₆, b₆)` of 6 rational numbers (`main.tex:397`),
ordered with `b₆` at limb `0` and `a₁` at limb `11`. -/
def sixRatLimbInt (rs : Fin 6 → ℚ) (j : Fin 12) : ℤ :=
  let idx : Fin 6 := ⟨5 - j.1 / 2, by omega⟩
  if j.1 % 2 = 0 then (rs idx).den else (rs idx).num

/-- Sharp bit-width `k ≥ 1` such that every numerator and denominator of `rs : Fin 6 → ℚ`
satisfies `2 * |c| < 2 ^ k` (strict repair of `main.tex:398`). -/
def packWidthSixRationals (rs : Fin 6 → ℚ) : ℕ :=
  let maxMag : ℕ := Finset.univ.sup (fun j : Fin 12 ↦ (sixRatLimbInt rs j).natAbs)
  Nat.log 2 (2 * maxMag) + 1

theorem packWidthSixRationals_pos (rs : Fin 6 → ℚ) :
    1 ≤ packWidthSixRationals rs := by
  dsimp [packWidthSixRationals]
  omega

theorem two_mul_natAbs_lt_pow_packWidth (rs : Fin 6 → ℚ) (j : Fin 12) :
    2 * (sixRatLimbInt rs j).natAbs < 2 ^ packWidthSixRationals rs := by
  dsimp [packWidthSixRationals]
  set maxMag : ℕ := Finset.univ.sup (fun i : Fin 12 ↦ (sixRatLimbInt rs i).natAbs)
  have hle : (sixRatLimbInt rs j).natAbs ≤ maxMag :=
    Finset.le_sup (f := fun i : Fin 12 ↦ (sixRatLimbInt rs i).natAbs) (Finset.mem_univ j)
  have hlog : 2 * maxMag < 2 ^ (Nat.log 2 (2 * maxMag) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (2 * maxMag)
  omega

/-- Pack 6 rational numbers into 2 natural numbers `(k, N)` using the exact base-`2 ^ k` formula
`N = a₁ * 2^(11k) + b₁ * 2^(10k) + ... + a₆ * 2^k + b₆` of `main.tex:398-399`. -/
def packSixRationals (rs : Fin 6 → ℚ) : ℕ × ℕ :=
  let k := packWidthSixRationals rs
  let packed := ∑ j : Fin 12,
    twosComplementEncode k (sixRatLimbInt rs j) * (2 ^ k) ^ j.1
  (k, packed)

/-- Extract the `j`-th base-`2 ^ k` limb from a packed natural number. -/
def extractLimb (k : ℕ) (packed : ℕ) (j : ℕ) : ℕ :=
  (packed / (2 ^ k) ^ j) % 2 ^ k

/-- Unpack `(k, N)` back into 6 rational numbers (`main.tex:397-399`). -/
def unpackSixRationals (code : ℕ × ℕ) : Fin 6 → ℚ :=
  fun i ↦
    let k := code.1
    let packed := code.2
    let a := twosComplementDecode k (extractLimb k packed (11 - 2 * i.1))
    let b := twosComplementDecode k (extractLimb k packed (10 - 2 * i.1))
    (a : ℚ) / (b : ℚ)

private theorem base_radix_extract {B : ℕ} (hB : 0 < B) :
    ∀ {m : ℕ} (d : Fin m → ℕ), (∀ j, d j < B) →
      ∀ j : Fin m, ((∑ i : Fin m, d i * B ^ i.1) / B ^ j.1) % B = d j := by
  intro m
  induction m with
  | zero =>
    intro _ _ j
    exact Fin.elim0 j
  | succ m ih =>
    intro d hd j
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hfactor :
        ∑ i : Fin m, d i.succ * B ^ (i.1 + 1) =
          (∑ i : Fin m, d i.succ * B ^ i.1) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, mul_assoc]
    rw [hfactor]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hd 0)
    | succ j' =>
      simp only [Fin.val_succ]
      rw [show B ^ (j'.1 + 1) = B * B ^ j'.1 by rw [pow_succ, mul_comm]]
      rw [← Nat.div_div_eq_div_mul]
      have hdiv :
          (d 0 + (∑ i : Fin m, d i.succ * B ^ i.1) * B) / B =
            ∑ i : Fin m, d i.succ * B ^ i.1 := by
        rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (hd 0), zero_add]
      rw [hdiv]
      exact ih (fun i ↦ d i.succ) (fun i ↦ hd i.succ) j'

/-- Exact round-trip decoding for the base-`2 ^ k` packing of 6 rational numbers
(`main.tex:396-399`). -/
theorem unpackSixRationals_packSixRationals (rs : Fin 6 → ℚ) :
    unpackSixRationals (packSixRationals rs) = rs := by
  funext i
  dsimp [unpackSixRationals, packSixRationals, extractLimb]
  set k := packWidthSixRationals rs
  have hk : 1 ≤ k := packWidthSixRationals_pos rs
  have hB : 0 < 2 ^ k := by positivity
  have hd : ∀ j : Fin 12, twosComplementEncode k (sixRatLimbInt rs j) < 2 ^ k :=
    fun j ↦ twosComplementEncode_lt (two_mul_natAbs_lt_pow_packWidth rs j)
  have h11 : 11 - 2 * i.1 < 12 := by omega
  have h10 : 10 - 2 * i.1 < 12 := by omega
  have hext11 := base_radix_extract hB
    (fun j : Fin 12 ↦ twosComplementEncode k (sixRatLimbInt rs j)) hd ⟨11 - 2 * i.1, h11⟩
  have hext10 := base_radix_extract hB
    (fun j : Fin 12 ↦ twosComplementEncode k (sixRatLimbInt rs j)) hd ⟨10 - 2 * i.1, h10⟩
  dsimp only at hext11 hext10
  rw [hext11, hext10]
  rw [twosComplementDecode_encode hk (two_mul_natAbs_lt_pow_packWidth rs ⟨11 - 2 * i.1, h11⟩)]
  rw [twosComplementDecode_encode hk (two_mul_natAbs_lt_pow_packWidth rs ⟨10 - 2 * i.1, h10⟩)]
  have hodd : (11 - 2 * i.1) % 2 ≠ 0 := by omega
  have heven : (10 - 2 * i.1) % 2 = 0 := by omega
  have hidx11 : (⟨5 - (11 - 2 * i.1) / 2, by omega⟩ : Fin 6) = i := by
    ext; dsimp; omega
  have hidx10 : (⟨5 - (10 - 2 * i.1) / 2, by omega⟩ : Fin 6) = i := by
    ext; dsimp; omega
  simp only [sixRatLimbInt, hodd, heven, ↓reduceIte, hidx11, hidx10]
  exact Rat.num_div_den (rs i)

/-- The base-`2 ^ k` packing of 6 rational numbers into 2 natural numbers is injective. -/
theorem packSixRationals_injective : Function.Injective packSixRationals :=
  Function.LeftInverse.injective unpackSixRationals_packSixRationals

/-! ### Combinatorial `18 → 17` tree-hierarchy depth bound (`main.tex:401-403`) -/

/-- One level of the `18 → 17` packing tree (`main.tex:402-403`): each group of `18` items is
replaced by `17` items, leaving the remainder `m % 18` untouched. -/
def packLevelStep (m : ℕ) : ℕ :=
  17 * (m / 18) + m % 18

theorem packLevelStep_eq_self_of_lt {m : ℕ} (hm : m < 18) :
    packLevelStep m = m := by
  dsimp [packLevelStep]
  rw [Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm]
  omega

theorem packLevelStep_lt_of_ge {m : ℕ} (hm : 18 ≤ m) :
    packLevelStep m < m := by
  dsimp [packLevelStep]
  have hdiv : 1 ≤ m / 18 := by omega
  omega

theorem packLevelStep_sub_seventeen_le {m : ℕ} (hm : 18 ≤ m) :
    ((packLevelStep m : ℝ) - 17) ≤ (17 / 18 : ℝ) * ((m : ℝ) - 17) := by
  have hstep : 18 * (packLevelStep m - 17) ≤ 17 * (m - 17) := by
    dsimp [packLevelStep]
    have hq : 1 ≤ m / 18 := by omega
    have hr : m % 18 ≤ 17 := by omega
    have hdm : m = 18 * (m / 18) + m % 18 := (Nat.div_add_mod m 18).symm
    omega
  have h17p : 17 ≤ packLevelStep m := by
    dsimp [packLevelStep]
    have hq : 1 ≤ m / 18 := by omega
    omega
  have h17m : 17 ≤ m := by omega
  have hreal : (18 : ℝ) * ((packLevelStep m : ℝ) - 17) ≤ (17 : ℝ) * ((m : ℝ) - 17) := by
    have hcast : ((18 * (packLevelStep m - 17) : ℕ) : ℝ) ≤ ((17 * (m - 17) : ℕ) : ℝ) := by
      exact_mod_cast hstep
    simpa [Nat.cast_sub h17p, Nat.cast_sub h17m] using hcast
  linarith

private theorem packLevelStep_iterate_ge_seventeen_bound :
    ∀ (t n : ℕ), 18 ≤ packLevelStep^[t] n →
      ((packLevelStep^[t] n : ℝ) - 17) ≤ (17 / 18 : ℝ) ^ t * ((n : ℝ) - 17) := by
  intro t
  induction t with
  | zero =>
    intro n _
    simp
  | succ t ih =>
    intro n hge
    rw [Function.iterate_succ_apply'] at hge ⊢
    have hprev : 18 ≤ packLevelStep^[t] n := by
      by_contra hlt
      push Not at hlt
      rw [packLevelStep_eq_self_of_lt hlt] at hge
      omega
    have h1 := packLevelStep_sub_seventeen_le hprev
    have h2 := ih n hprev
    calc
      ((packLevelStep (packLevelStep^[t] n) : ℝ) - 17)
          ≤ (17 / 18 : ℝ) * ((packLevelStep^[t] n : ℝ) - 17) := h1
      _ ≤ (17 / 18 : ℝ) * ((17 / 18 : ℝ) ^ t * ((n : ℝ) - 17)) := by
            gcongr
      _ = (17 / 18 : ℝ) ^ (t + 1) * ((n : ℝ) - 17) := by
            rw [pow_succ']
            ring

/-- Exact combinatorial tree-hierarchy depth bound (`main.tex:402`): iterating the `18 → 17`
level reduction `⌈log_{18/17} n⌉` times reduces any `n ≥ 1` below `18`. -/
theorem packLevelStep_iterate_lt_eighteen {n : ℕ} (hn : 1 ≤ n) :
    packLevelStep^[Nat.ceil (Real.logb (18 / 17 : ℝ) (n : ℝ))] n < 18 := by
  set t := Nat.ceil (Real.logb (18 / 17 : ℝ) (n : ℝ))
  by_contra hge
  push Not at hge
  have hbound := packLevelStep_iterate_ge_seventeen_bound t n hge
  have h1 : (1 : ℝ) ≤ (packLevelStep^[t] n : ℝ) - 17 := by
    have : (18 : ℝ) ≤ (packLevelStep^[t] n : ℝ) := by exact_mod_cast hge
    linarith
  have hbase_gt : (1 : ℝ) < 18 / 17 := by norm_num
  have hbase_pos : (0 : ℝ) < 18 / 17 := by norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle_t : Real.logb (18 / 17 : ℝ) (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have hrpow : (n : ℝ) ≤ (18 / 17 : ℝ) ^ t := by
    calc
      (n : ℝ) = (18 / 17 : ℝ) ^ (Real.logb (18 / 17 : ℝ) (n : ℝ)) :=
        (Real.rpow_logb hbase_pos hbase_gt.ne' hn_pos).symm
      _ ≤ (18 / 17 : ℝ) ^ (t : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hbase_gt) hle_t
      _ = (18 / 17 : ℝ) ^ t := Real.rpow_natCast _ _
  have hmul : (18 / 17 : ℝ) ^ t * ((17 / 18 : ℝ) ^ t * ((n : ℝ) - 17)) = (n : ℝ) - 17 := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hpow_pos : (0 : ℝ) < (18 / 17 : ℝ) ^ t := by positivity
  have hcomb : (18 / 17 : ℝ) ^ t ≤ (n : ℝ) - 17 := by
    have hmul_le := mul_le_mul_of_nonneg_left (le_trans h1 hbound) (le_of_lt hpow_pos)
    simpa [hmul] using hmul_le
  linarith

end Papers.arxiv_2302_11821
