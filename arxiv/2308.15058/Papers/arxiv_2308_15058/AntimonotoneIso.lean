module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058, https://arxiv.org/abs/2308.15058. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2308_15058.LinkingScheme
public import Papers.arxiv_2308_15058.SkipList

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isomorphisms Between Skip List and Antimonotone Linking Schemes

This module establishes the structural isomorphisms between the internal digraphs of the skip list
linking schemes `SLLS_b` and the antimonotone linking schemes of Buldas–Laud (`main.tex:480-491,
517-519, 624, 681`), together with the explicit inverse coordinate formulas along the longest path.

## Main definitions

* `blockSize`, `anchoredJump`, `prefixJump`, `recursiveAntimonotoneJump`,
  `recursiveAntimonotoneGraph`: the recursive `b`-fold antimonotone graph product (`G_simple` for
  `b = 2`, `G_opt` for `b = 3`, `main.tex:517, 624`).
* `gLs2`, `f2Repaired`, `gls2AntimonotoneGraph`: the repaired simple antimonotone binary linking
  scheme `G_{ls2}^+` (`main.tex:483-490`).
* `consecutiveNonJumpSteps`: count of consecutive non-jump predecessor edges at the start of the
  longest path (`main.tex:519`).

## Main results

* `sllsJumpPNat_eq_recursive` and `sllsInternal_relIso_recursive`: exact `RelIso` between
  `sllsInternalDigraph b hb` and the limit of the recursive `b`-fold antimonotone product for all
  `b ≥ 2` (`main.tex:517, 624, 681`).
* `gLs2_rankVal`, `sllsJumpPNat_two_eq_f2Repaired`, `slls2Internal_relIso_gls2`: exact `RelIso`
  between `sllsInternalDigraph 2 _` and `gls2AntimonotoneGraph.digraph` (`main.tex:517`).
* `inv_rankIso_pos`, `inv_rankIso_level`, `inv_slls2_pos`, `inv_slls2_level`: explicit inverse
  coordinate formulas along the longest path (`main.tex:519`).
-/

public section

namespace Papers.arxiv_2308_15058

/-! ### Block sizes and periodicity of `prefixInternalCount` -/

/-- Number of internal vertices in `SLLS_b` up to vertebra `(b ^ k, k)`:
`blockSize b 0 = 1`, `blockSize b (k + 1) = b * blockSize b k + 1`
(equals `(b ^ (k + 1) - 1) / (b - 1)`). -/
def blockSize (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => b * blockSize b k + 1

/-- Base case `blockSize b 0 = 1`. -/
@[simp] theorem blockSize_zero (b : ℕ) : blockSize b 0 = 1 := by
  unfold blockSize; rfl

/-- Recurrence `blockSize b (k + 1) = b * blockSize b k + 1`. -/
@[simp] theorem blockSize_succ (b k : ℕ) : blockSize b (k + 1) = b * blockSize b k + 1 := by
  rw [blockSize]

/-- `blockSize b k` is strictly positive. -/
theorem blockSize_pos (b k : ℕ) : 0 < blockSize b k := by
  cases k <;> simp

/-- Closed-form identity `(b - 1) * blockSize b k + 1 = b ^ (k + 1)` for `b ≥ 2`. -/
theorem mul_blockSize_add_one {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (b - 1) * blockSize b k + 1 = b ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [blockSize_zero, mul_one, zero_add, pow_one]
    omega
  | succ k ih =>
    rw [blockSize_succ, mul_add, mul_one, ← mul_assoc, mul_comm (b - 1) b, mul_assoc]
    have hmul : b * ((b - 1) * blockSize b k + 1) = b * b ^ (k + 1) := congrArg (b * ·) ih
    rw [mul_add, mul_one, ← pow_succ'] at hmul
    omega

/-- For base `2`, `blockSize 2 k = 2 ^ (k + 1) - 1`. -/
theorem blockSize_two (k : ℕ) : blockSize 2 k = 2 ^ (k + 1) - 1 := by
  have h := mul_blockSize_add_one (b := 2) (by omega) k
  omega

/-- `blockSize b` is strictly increasing for `b ≥ 2`. -/
theorem blockSize_strictMono {b : ℕ} (hb : 2 ≤ b) : StrictMono (blockSize b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [blockSize_succ]
  have hpos := blockSize_pos b k
  nlinarith

/-- For `b ≥ 2`, `k + 1 ≤ blockSize b k`. -/
theorem succ_le_blockSize {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k + 1 ≤ blockSize b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [blockSize_succ]
    nlinarith

/-- Adding a multiple `L` of `b ^ k` preserves `maxpow b x` for `0 < x < b ^ k`. -/
theorem maxpow_add_of_dvd_of_lt {b : ℕ} (hb : 2 ≤ b) {L k x : ℕ}
    (hL : b ^ k ∣ L) (hxpos : 0 < x) (hxlt : x < b ^ k) :
    maxpow b (L + x) = maxpow b x := by
  have hndvd : ¬ b ^ k ∣ x := fun hd ↦ by
    have := Nat.le_of_dvd hxpos hd
    omega
  have hmx_lt : maxpow b x < k := by
    by_contra hnot
    exact hndvd (dvd_trans (pow_dvd_pow b (not_lt.mp hnot)) (pow_maxpow_dvd hb hxpos))
  apply maxpow_eq_of_dvd_of_not_dvd hb (by omega)
  · exact Nat.dvd_add (dvd_trans (pow_dvd_pow b (le_of_lt hmx_lt)) hL) (pow_maxpow_dvd hb hxpos)
  · intro hdvd
    have hdL : b ^ (maxpow b x + 1) ∣ L := dvd_trans (pow_dvd_pow b (Nat.succ_le_of_lt hmx_lt)) hL
    exact not_pow_succ_maxpow_dvd hb hxpos ((Nat.dvd_add_right hdL).mp hdvd)

/-- Periodicity of `prefixInternalCount` under shifts by a multiple of `b ^ k`. -/
theorem prefixInternalCount_add_of_dvd {b : ℕ} (hb : 2 ≤ b) {L k r : ℕ}
    (hL : b ^ k ∣ L) (hr : r < b ^ k) :
    prefixInternalCount b (L + r) = prefixInternalCount b L + prefixInternalCount b r := by
  induction r with
  | zero => simp [prefixInternalCount_zero]
  | succ r ih =>
    rw [← Nat.add_assoc, prefixInternalCount_succ, prefixInternalCount_succ,
      ih (Nat.lt_of_succ_lt hr),
      show L + r + 1 = L + (r + 1) by omega,
      maxpow_add_of_dvd_of_lt hb hL (Nat.succ_pos r) hr]
    simp only [Nat.succ_eq_add_one]
    omega

/-- For `1 ≤ q < b`, `maxpow b (q * b ^ k) = k`. -/
private theorem maxpow_mul_pow_of_lt {b : ℕ} (hb : 2 ≤ b) {q : ℕ} (hq1 : 1 ≤ q) (hqb : q < b)
    (k : ℕ) : maxpow b (q * b ^ k) = k := by
  have hpos : 0 < q * b ^ k := Nat.mul_pos hq1 (Nat.pow_pos (by omega))
  apply maxpow_eq_of_dvd_of_not_dvd hb hpos (dvd_mul_left _ _)
  intro hdvd
  rw [pow_succ'] at hdvd
  have hq_dvd : b ∣ q := by
    rcases hdvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
    have hmul : q * b ^ k = (b * c) * b ^ k := by
      calc q * b ^ k = b * b ^ k * c := hc
        _ = (b * c) * b ^ k := by ring
    exact Nat.eq_of_mul_eq_mul_right hpow hmul
  have := Nat.le_of_dvd hq1 hq_dvd
  omega

/-- Exact count of internal vertices strictly before `(b ^ k, k)` plus `k + 1` equals
`blockSize b k`. -/
theorem prefixInternalCount_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    prefixInternalCount b (b ^ k - 1) + k + 1 = blockSize b k := by
  induction k with
  | zero => simp [prefixInternalCount_zero]
  | succ k ih =>
    have hstep : ∀ q : ℕ, 1 ≤ q → q ≤ b →
        prefixInternalCount b (q * b ^ k - 1) + k + 1 = q * blockSize b k := by
      intro q hq1 hqb
      induction q with
      | zero => omega
      | succ q ihq =>
        by_cases hq0 : q = 0
        · subst hq0; simpa using ih
        · have hq1' : 1 ≤ q := by omega
          have hqb' : q < b := by omega
          have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
          have hqpow : 1 ≤ q * b ^ k := Nat.mul_pos hq1' hpow
          have hsplit : (q + 1) * b ^ k - 1 = q * b ^ k + (b ^ k - 1) := by
            rw [add_mul, one_mul]; omega
          rw [hsplit, prefixInternalCount_add_of_dvd hb (dvd_mul_left _ _) (by omega)]
          have hsucc : prefixInternalCount b (q * b ^ k) =
              prefixInternalCount b (q * b ^ k - 1) + (1 + maxpow b (q * b ^ k)) := by
            have h := prefixInternalCount_succ b (q * b ^ k - 1)
            rwa [Nat.sub_add_cancel hqpow] at h
          rw [hsucc, maxpow_mul_pow_of_lt hb hq1' hqb' k]
          have hprev := ihq hq1' (le_of_lt hqb')
          rw [add_mul, one_mul]
          omega
    have hb_eq := hstep b (by omega) (le_refl b)
    rw [← pow_succ'] at hb_eq
    rw [blockSize_succ]
    omega

/-- The rank of vertebra `(b ^ k, k)` is exactly `blockSize b k`. -/
theorem vertebra_rankVal (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    (SkipVertex.vertebra b hb k).rankVal = blockSize b k := by
  rw [SkipVertex.rankVal_eq, SkipVertex.vertebra_pos, SkipVertex.vertebra_level]
  exact prefixInternalCount_pow_sub_one hb k

/-- For any `1 ≤ q < b`, `prefixInternalCount b (q * b ^ k) = q * blockSize b k`. -/
theorem prefixInternalCount_mul_pow_of_lt {b : ℕ} (hb : 2 ≤ b) {q : ℕ} (hq1 : 1 ≤ q)
    (hqb : q < b) (k : ℕ) : prefixInternalCount b (q * b ^ k) = q * blockSize b k := by
  induction q with
  | zero => omega
  | succ q ih =>
    have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
    by_cases hq0 : q = 0
    · subst hq0
      simp only [Nat.zero_add, one_mul]
      have hsucc := prefixInternalCount_succ b (b ^ k - 1)
      rw [Nat.sub_add_cancel hpow, maxpow_pow hb k] at hsucc
      have := prefixInternalCount_pow_sub_one hb k
      omega
    · have hq1' : 1 ≤ q := by omega
      have hqpow : 1 ≤ (q + 1) * b ^ k := Nat.mul_pos (by omega) hpow
      have hsucc := prefixInternalCount_succ b ((q + 1) * b ^ k - 1)
      rw [Nat.sub_add_cancel hqpow, maxpow_mul_pow_of_lt hb (by omega) hqb k] at hsucc
      have hsplit : (q + 1) * b ^ k - 1 = q * b ^ k + (b ^ k - 1) := by
        rw [add_mul, one_mul]; omega
      rw [hsplit, prefixInternalCount_add_of_dvd hb (dvd_mul_left _ _) (by omega)] at hsucc
      have hprev := ih hq1' (by omega)
      have hblk := prefixInternalCount_pow_sub_one hb k
      have hadd2 : (q + 1) * blockSize b k = q * blockSize b k + blockSize b k := by ring
      omega

/-- Exact rank step of any non-spine jump edge: `u.rankVal = w.rankVal + blockSize b u.level`. -/
theorem rankVal_eq_jump_add_blockSize {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (hgt : b ^ u.level < u.pos) (hj : u.jumpTarget? hb = some w) :
    u.rankVal = w.rankVal + blockSize b u.level := by
  obtain ⟨hwpos, hwlev⟩ := (SkipVertex.jumpTarget?_of_pow_lt_iff hb hgt).mp hj
  have hpow : 0 < b ^ u.level := Nat.pow_pos (by omega)
  have hw_dvd : b ^ u.level ∣ w.pos := by
    rw [hwpos]
    exact Nat.dvd_sub u.pow_dvd (dvd_refl _)
  have hwrank : w.rankVal = prefixInternalCount b w.pos := by
    rw [SkipVertex.rankVal_eq, hwlev, ← hwpos]
    have hsucc := prefixInternalCount_succ b (w.pos - 1)
    rw [Nat.sub_add_cancel w.pos_pos] at hsucc
    omega
  have husplit : u.pos - 1 = w.pos + (b ^ u.level - 1) := by omega
  rw [SkipVertex.rankVal_eq, husplit, prefixInternalCount_add_of_dvd hb hw_dvd (by omega), ← hwrank]
  have hblk := prefixInternalCount_pow_sub_one hb u.level
  omega

/-- Shifting a vertex `v` (`v.pos ≤ b ^ k`) by a multiple `L` of `b ^ k` shifts its `rankVal` by
`prefixInternalCount b L`. -/
theorem rankVal_shift_pow {b : ℕ} (hb : 2 ≤ b) {L k : ℕ} (hL : b ^ k ∣ L)
    (v : SkipVertex b) (hvpos : v.pos ≤ b ^ k) (hlev : v.level ≤ k) :
    (⟨L + v.pos, v.level, by have := v.pos_pos; omega,
      Nat.dvd_add (dvd_trans (pow_dvd_pow b hlev) hL) v.pow_dvd⟩ : SkipVertex b).rankVal =
      prefixInternalCount b L + v.rankVal := by
  rw [SkipVertex.rankVal_eq, SkipVertex.rankVal_eq]
  have hsub : L + v.pos - 1 = L + (v.pos - 1) := by have := v.pos_pos; omega
  have hlt : v.pos - 1 < b ^ k := by have := v.pos_pos; omega
  change prefixInternalCount b (L + v.pos - 1) + v.level + 1 =
    prefixInternalCount b L + (prefixInternalCount b (v.pos - 1) + v.level + 1)
  rw [hsub, prefixInternalCount_add_of_dvd hb hL hlt]
  omega

/-! ### Recursive `b`-fold antimonotone graph product (`main.tex:517, 624, 681`) -/

/-- Jump target function of the `k`-th recursive `b`-fold anchored antimonotone block `H_b^k` on
`{1, ..., blockSize b k}`, with virtual left anchor `0` (`main.tex:517, 624`). -/
def anchoredJump (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m =>
    if m = blockSize b (k + 1) then 0
    else
      let a := blockSize b k
      ((m - 1) / a) * a + anchoredJump b k ((m - 1) % a + 1)

/-- Jump target function of the `k`-th recursive `b`-fold prefix antimonotone graph `P_b^k` on
`{1, ..., blockSize b k}` (`G_simple^k` at `b = 2`, `G_opt^k` at `b = 3`, `main.tex:517, 624`). -/
def prefixJump (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, m =>
    let a := blockSize b k
    if m ≤ a then prefixJump b k m
    else if m = blockSize b (k + 1) then a
    else ((m - 1) / a) * a + anchoredJump b k ((m - 1) % a + 1)

/-- Stability of `prefixJump b k m` as `k` grows past `m`. -/
theorem prefixJump_eq_of_le {b : ℕ} (hb : 2 ≤ b) {k k' m : ℕ}
    (hm : m ≤ blockSize b k) (hkk' : k ≤ k') :
    prefixJump b k' m = prefixJump b k m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hle : m ≤ blockSize b (k + d) :=
      le_trans hm ((blockSize_strictMono hb).monotone (Nat.le_add_right k d))
    have hstep : prefixJump b (k + d + 1) m = prefixJump b (k + d) m := by
      simp only [prefixJump, hle, ↓reduceIte]
    rw [hstep]
    exact ih

/-- Helper: if `v.pos ≤ b ^ k`, then `v.level ≤ k`. -/
private theorem level_le_of_pos_le_pow {b k : ℕ} (hb : 2 ≤ b) {v : SkipVertex b}
    (hvpos : v.pos ≤ b ^ k) : v.level ≤ k := by
  by_contra hnot
  have hgt : b ^ k < b ^ v.level := Nat.pow_lt_pow_right (by omega) (not_le.mp hnot)
  have := v.pow_level_le_pos
  omega

/-- Anchored block shift invariant: for any `L > 0` divisible by `b ^ k` and any `v` with
`v.pos ≤ b ^ k`, the jump target of the shifted vertex `v + L` has rank
`prefixInternalCount b L + anchoredJump b k v.rankVal`. -/
private theorem anchoredJump_eq_shift_jump {b : ℕ} (hb : 2 ≤ b) :
    ∀ k L : ℕ, 0 < L → ∀ hL : b ^ k ∣ L,
      ∀ (v : SkipVertex b) (hvpos : v.pos ≤ b ^ k),
        ∃ w : SkipVertex b,
          (⟨L + v.pos, v.level, by have := v.pos_pos; omega,
            Nat.dvd_add (dvd_trans (pow_dvd_pow b (level_le_of_pos_le_pow hb hvpos)) hL)
              v.pow_dvd⟩ : SkipVertex b).jumpTarget? hb = some w ∧
          w.rankVal = prefixInternalCount b L + anchoredJump b k v.rankVal := by
  intro k
  induction k with
  | zero =>
    intro L hLpos hL v hvpos
    have hvp : v.pos = 1 := le_antisymm (by simpa using hvpos) v.pos_pos
    have hvl : v.level = 0 := Nat.le_zero.mp (level_le_of_pos_le_pow hb hvpos)
    let vL : SkipVertex b :=
      ⟨L + v.pos, v.level, by omega,
        Nat.dvd_add (dvd_trans (pow_dvd_pow b (level_le_of_pos_le_pow hb hvpos)) hL) v.pow_dvd⟩
    have hgt : b ^ vL.level < vL.pos := by
      change b ^ v.level < L + v.pos; rw [hvl, pow_zero]; omega
    let L' : ℕ+ := ⟨L, hLpos⟩
    let w := SkipVertex.top b hb L'
    have hwpos : w.pos = L := SkipVertex.top_pos b hb L'
    have hwlev : w.level = maxpow b L := SkipVertex.top_level b hb L'
    refine ⟨w, ?_, ?_⟩
    · rw [SkipVertex.jumpTarget?_of_pow_lt_iff hb hgt]
      refine ⟨?_, ?_⟩
      · rw [hwpos]; simp only [vL, hvl, pow_zero, hvp]; omega
      · rw [hwlev]; simp only [vL, hvl, pow_zero, hvp, Nat.add_sub_cancel]
    · rw [SkipVertex.rankVal_eq, hwpos, hwlev]
      simp only [anchoredJump, add_zero]
      have hsucc := prefixInternalCount_succ b (L - 1)
      rw [Nat.sub_add_cancel hLpos] at hsucc
      omega
  | succ k ih =>
    intro L hLpos hL v hvpos
    have hpowk : 0 < b ^ k := Nat.pow_pos (by omega)
    have hlev_le : v.level ≤ k + 1 := level_le_of_pos_le_pow hb hvpos
    let vL : SkipVertex b :=
      ⟨L + v.pos, v.level, by have := v.pos_pos; omega,
        Nat.dvd_add (dvd_trans (pow_dvd_pow b hlev_le) hL) v.pow_dvd⟩
    by_cases hvtop : v = SkipVertex.vertebra b hb (k + 1)
    · subst hvtop
      have hgt : b ^ vL.level < vL.pos := by
        simp only [vL, SkipVertex.vertebra_pos, SkipVertex.vertebra_level]; omega
      let L' : ℕ+ := ⟨L, hLpos⟩
      let w := SkipVertex.top b hb L'
      have hwpos : w.pos = L := SkipVertex.top_pos b hb L'
      have hwlev : w.level = maxpow b L := SkipVertex.top_level b hb L'
      refine ⟨w, ?_, ?_⟩
      · rw [SkipVertex.jumpTarget?_of_pow_lt_iff hb hgt]
        refine ⟨?_, ?_⟩
        · rw [hwpos]; simp only [vL, SkipVertex.vertebra_pos, SkipVertex.vertebra_level]; omega
        · rw [hwlev]; simp only [vL, SkipVertex.vertebra_pos, SkipVertex.vertebra_level,
            Nat.add_sub_cancel]
      · rw [vertebra_rankVal b hb (k + 1)]
        have ha : anchoredJump b (k + 1) (blockSize b (k + 1)) = 0 := by simp [anchoredJump]
        rw [ha, add_zero, SkipVertex.rankVal_eq, hwpos, hwlev]
        have hsucc := prefixInternalCount_succ b (L - 1)
        rw [Nat.sub_add_cancel hLpos] at hsucc
        omega
    · have hvlev_le : v.level ≤ k := by
        rcases eq_or_lt_of_le hlev_le with heq | hlt
        · exfalso
          have hge : b ^ (k + 1) ≤ v.pos := heq ▸ v.pow_level_le_pos
          exact hvtop (SkipVertex.ext
            (by simp only [SkipVertex.vertebra_pos]; exact le_antisymm hvpos hge)
            (by simp [heq]))
        · omega
      let q := (v.pos - 1) / b ^ k
      let r := (v.pos - 1) % b ^ k + 1
      have hvpos_eq : v.pos = q * b ^ k + r := by
        have hdm := Nat.div_add_mod (v.pos - 1) (b ^ k)
        have hv1 := v.pos_pos
        rw [mul_comm] at hdm
        change v.pos = ((v.pos - 1) / b ^ k) * b ^ k + ((v.pos - 1) % b ^ k + 1)
        omega
      have hr_le : r ≤ b ^ k := by
        have := Nat.mod_lt (v.pos - 1) hpowk
        change (v.pos - 1) % b ^ k + 1 ≤ b ^ k
        omega
      have hr_pos : 0 < r := Nat.succ_pos _
      have hq_lt : q < b := by
        apply Nat.div_lt_of_lt_mul
        have h1 : b ^ (k + 1) = b ^ k * b := pow_succ b k
        have hv1 := v.pos_pos
        omega
      have hr_dvd : b ^ v.level ∣ r := by
        have hq_dvd : b ^ v.level ∣ q * b ^ k :=
          dvd_trans (pow_dvd_pow b hvlev_le) (dvd_mul_left _ _)
        have hv_dvd : b ^ v.level ∣ q * b ^ k + r := hvpos_eq ▸ v.pow_dvd
        exact (Nat.dvd_add_right hq_dvd).mp hv_dvd
      let u : SkipVertex b := ⟨r, v.level, hr_pos, hr_dvd⟩
      have hL_dvd_k : b ^ k ∣ L := dvd_trans (pow_dvd_pow b (Nat.le_succ k)) hL
      have hL'_dvd : b ^ k ∣ L + q * b ^ k := Nat.dvd_add hL_dvd_k (dvd_mul_left _ _)
      have hL'_pos : 0 < L + q * b ^ k := by omega
      obtain ⟨w, hwj, hwrank⟩ := ih (L + q * b ^ k) hL'_pos hL'_dvd u hr_le
      have hvL_eq : vL = ⟨(L + q * b ^ k) + u.pos, u.level, by have := u.pos_pos; omega,
          Nat.dvd_add (dvd_trans (pow_dvd_pow b (level_le_of_pos_le_pow hb hr_le)) hL'_dvd)
            u.pow_dvd⟩ := by
        apply SkipVertex.ext
        · change L + v.pos = L + q * b ^ k + r; omega
        · rfl
      have hrank_v : v.rankVal = q * blockSize b k + u.rankVal := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq1
        · have huv : v = u := SkipVertex.ext (by simp [hvpos_eq, hq0, u]) rfl
          simp [hq0, huv]
        · have hsh := rankVal_shift_pow hb (L := q * b ^ k) (dvd_mul_left _ _) u hr_le hvlev_le
          have hvu : (⟨q * b ^ k + u.pos, u.level, by have := u.pos_pos; omega,
              Nat.dvd_add (dvd_trans (pow_dvd_pow b hvlev_le) (dvd_mul_left _ _)) u.pow_dvd⟩ :
              SkipVertex b) = v := SkipVertex.ext hvpos_eq.symm rfl
          rw [hvu, prefixInternalCount_mul_pow_of_lt hb hq1 hq_lt k] at hsh
          exact hsh
      have hu_rank_le : u.rankVal ≤ blockSize b k := by
        rw [← vertebra_rankVal b hb k]
        exact (SkipVertex.rankVal_strictMono hb).monotone (by
          rw [SkipVertex.le_iff]
          rcases eq_or_lt_of_le hr_le with hreq | hrlt
          · exact Or.inr ⟨by simpa [u] using hreq, by simpa [u] using hvlev_le⟩
          · exact Or.inl (by simpa [u] using hrlt))
      have hv_rank_lt : v.rankVal < blockSize b (k + 1) := by
        rw [hrank_v, blockSize_succ]
        have hmul : (q + 1) * blockSize b k ≤ b * blockSize b k := Nat.mul_le_mul_right _ hq_lt
        rw [add_mul, one_mul] at hmul
        omega
      have hdiv_r : (v.rankVal - 1) / blockSize b k = q ∧
          (v.rankVal - 1) % blockSize b k + 1 = u.rankVal := by
        have hupos := u.rankVal_pos
        have hsub : v.rankVal - 1 = (u.rankVal - 1) + blockSize b k * q := by
          rw [hrank_v, mul_comm q (blockSize b k)]; omega
        have hlt_a : u.rankVal - 1 < blockSize b k := by omega
        rw [hsub, Nat.add_mul_div_left _ _ (blockSize_pos b k), Nat.div_eq_of_lt hlt_a,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_a]
        omega
      have hpref_L' : prefixInternalCount b (L + q * b ^ k) =
          prefixInternalCount b L + q * blockSize b k := by
        rcases Nat.eq_zero_or_pos q with hq0 | hqpos
        · simp [hq0]
        · have hqlt_pow : q * b ^ k < b ^ (k + 1) := by
            rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hq_lt hpowk
          rw [prefixInternalCount_add_of_dvd hb hL hqlt_pow,
            prefixInternalCount_mul_pow_of_lt hb hqpos hq_lt k]
      have ha_step : anchoredJump b (k + 1) v.rankVal =
          q * blockSize b k + anchoredJump b k u.rankVal := by
        have hne : v.rankVal ≠ blockSize b (k + 1) := ne_of_lt hv_rank_lt
        change (if v.rankVal = blockSize b (k + 1) then 0 else
            let a := blockSize b k
            ((v.rankVal - 1) / a) * a + anchoredJump b k ((v.rankVal - 1) % a + 1)) = _
        simp only [hne, ↓reduceIte, hdiv_r.1, hdiv_r.2]
      refine ⟨w, ?_, ?_⟩
      · change vL.jumpTarget? hb = some w
        rwa [hvL_eq]
      · rw [hwrank, hpref_L', ha_step]
        omega

/-- Prefix graph invariant: for every `k` and every `v : SkipVertex b` with `v.pos ≤ b ^ k`,
`(sllsJumpPNat b hb (SkipVertex.rankIso b hb v)).val = prefixJump b k v.rankVal`. -/
theorem sllsJumpPNat_eq_prefixJump {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, ∀ v : SkipVertex b, v.pos ≤ b ^ k →
      (sllsJumpPNat b hb (SkipVertex.rankIso b hb v)).val = prefixJump b k v.rankVal := by
  intro k
  induction k with
  | zero =>
    intro v hvpos
    have hvp : v.pos = 1 := le_antisymm (by simpa using hvpos) v.pos_pos
    have hvl : v.level = 0 := Nat.le_zero.mp (level_le_of_pos_le_pow hb hvpos)
    have hveq : v = SkipVertex.base b 1 := SkipVertex.ext (by simpa using hvp) (by simpa using hvl)
    subst hveq
    rw [SkipVertex.rankIso_base_one, sllsJumpPNat_one b hb]
    rfl
  | succ k ih =>
    intro v hvpos
    by_cases hle : v.pos ≤ b ^ k
    · have hrank_le : v.rankVal ≤ blockSize b k := by
        rw [← vertebra_rankVal b hb k]
        exact (SkipVertex.rankVal_strictMono hb).monotone (by
          rw [SkipVertex.le_iff]
          rcases eq_or_lt_of_le hle with heq | hlt
          · refine Or.inr ⟨by simpa using heq, ?_⟩
            have := v.level_le_maxpow hb
            rw [heq, maxpow_pow hb k] at this
            simpa using this
          · exact Or.inl (by simpa using hlt))
      have hpj : prefixJump b (k + 1) v.rankVal = prefixJump b k v.rankVal := by
        simp only [prefixJump, hrank_le, ↓reduceIte]
      rw [hpj]
      exact ih v hle
    · have hvpos_gt : b ^ k < v.pos := not_le.mp hle
      have hrank_gt : blockSize b k < v.rankVal := by
        rw [← vertebra_rankVal b hb k]
        exact SkipVertex.rankVal_strictMono hb
          (SkipVertex.lt_iff.mpr (Or.inl (by simpa using hvpos_gt)))
      by_cases hvtop : v = SkipVertex.vertebra b hb (k + 1)
      · subst hvtop
        have hj := SkipVertex.jumpTarget?_vertebra hb k
        have hval := sllsAntimonotoneGraph_jump_rankIso b hb hj
        rw [sllsAntimonotoneGraph_jump] at hval
        have hjval : (sllsJumpPNat b hb
            (SkipVertex.rankIso b hb (SkipVertex.vertebra b hb (k + 1)))).val =
            (SkipVertex.vertebra b hb k).rankVal := by
          have := congrArg (fun x : ℕ+ ↦ x.val) hval
          rwa [SkipVertex.rankIso_val] at this
        rw [hjval, vertebra_rankVal b hb k, vertebra_rankVal b hb (k + 1)]
        have hnot_le : ¬ blockSize b (k + 1) ≤ blockSize b k :=
          not_le.mpr (blockSize_strictMono hb (Nat.lt_succ_self k))
        simp only [prefixJump, hnot_le, ↓reduceIte]
      · have hlev_le : v.level ≤ k := by
          have hle1 : v.level ≤ k + 1 := level_le_of_pos_le_pow hb hvpos
          rcases eq_or_lt_of_le hle1 with heq | hlt
          · exfalso
            have hge : b ^ (k + 1) ≤ v.pos := heq ▸ v.pow_level_le_pos
            exact hvtop (SkipVertex.ext
            (by simp only [SkipVertex.vertebra_pos]; exact le_antisymm hvpos hge)
            (by simp [heq]))
          · omega
        have hpowk : 0 < b ^ k := Nat.pow_pos (by omega)
        let q := (v.pos - 1) / b ^ k
        let r := (v.pos - 1) % b ^ k + 1
        have hvpos_eq : v.pos = q * b ^ k + r := by
          have hdm := Nat.div_add_mod (v.pos - 1) (b ^ k)
          have hv1 := v.pos_pos; rw [mul_comm] at hdm
          change v.pos = ((v.pos - 1) / b ^ k) * b ^ k + ((v.pos - 1) % b ^ k + 1)
          omega
        have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hpowk).mpr (by rw [one_mul]; omega)
        have hq_lt : q < b := by
          apply Nat.div_lt_of_lt_mul
          have h1 : b ^ (k + 1) = b ^ k * b := pow_succ b k
          have hv1 := v.pos_pos; omega
        have hr_le : r ≤ b ^ k := by
          have := Nat.mod_lt (v.pos - 1) hpowk
          change (v.pos - 1) % b ^ k + 1 ≤ b ^ k; omega
        have hr_pos : 0 < r := Nat.succ_pos _
        have hr_dvd : b ^ v.level ∣ r := by
          have hq_dvd : b ^ v.level ∣ q * b ^ k :=
            dvd_trans (pow_dvd_pow b hlev_le) (dvd_mul_left _ _)
          exact (Nat.dvd_add_right hq_dvd).mp (hvpos_eq ▸ v.pow_dvd)
        let u : SkipVertex b := ⟨r, v.level, hr_pos, hr_dvd⟩
        have hL_pos : 0 < q * b ^ k := Nat.mul_pos hq1 hpowk
        obtain ⟨w, hwj, hwrank⟩ := anchoredJump_eq_shift_jump hb k (q * b ^ k) hL_pos
          (dvd_mul_left _ _) u hr_le
        have hv_eq : v = ⟨q * b ^ k + u.pos, u.level, by have := u.pos_pos; omega,
            Nat.dvd_add (dvd_trans (pow_dvd_pow b (level_le_of_pos_le_pow hb hr_le))
              (dvd_mul_left _ _)) u.pow_dvd⟩ :=
          SkipVertex.ext hvpos_eq rfl
        have hvj : v.jumpTarget? hb = some w := hv_eq.symm ▸ hwj
        have hval := sllsAntimonotoneGraph_jump_rankIso b hb hvj
        rw [sllsAntimonotoneGraph_jump] at hval
        have hjval : (sllsJumpPNat b hb (SkipVertex.rankIso b hb v)).val = w.rankVal := by
          have := congrArg (fun x : ℕ+ ↦ x.val) hval
          rwa [SkipVertex.rankIso_val] at this
        have hrank_v : v.rankVal = q * blockSize b k + u.rankVal := by
          have hsh := rankVal_shift_pow hb (L := q * b ^ k) (dvd_mul_left _ _) u hr_le hlev_le
          have hvu : (⟨q * b ^ k + u.pos, u.level, by have := u.pos_pos; omega,
              Nat.dvd_add (dvd_trans (pow_dvd_pow b hlev_le) (dvd_mul_left _ _)) u.pow_dvd⟩ :
              SkipVertex b) = v := SkipVertex.ext hvpos_eq.symm rfl
          rw [hvu, prefixInternalCount_mul_pow_of_lt hb hq1 hq_lt k] at hsh
          exact hsh
        have hu_rank_le : u.rankVal ≤ blockSize b k := by
          rw [← vertebra_rankVal b hb k]
          exact (SkipVertex.rankVal_strictMono hb).monotone (by
            rw [SkipVertex.le_iff]
            rcases eq_or_lt_of_le hr_le with hreq | hrlt
            · exact Or.inr ⟨by simpa [u] using hreq, by simpa [u] using hlev_le⟩
            · exact Or.inl (by simpa [u] using hrlt))
        have hv_rank_lt : v.rankVal < blockSize b (k + 1) := by
          rw [hrank_v, blockSize_succ]
          have hmul : (q + 1) * blockSize b k ≤ b * blockSize b k := Nat.mul_le_mul_right _ hq_lt
          rw [add_mul, one_mul] at hmul; omega
        have hdiv_r : (v.rankVal - 1) / blockSize b k = q ∧
            (v.rankVal - 1) % blockSize b k + 1 = u.rankVal := by
          have hupos := u.rankVal_pos
          have hsub : v.rankVal - 1 = (u.rankVal - 1) + blockSize b k * q := by
            rw [hrank_v, mul_comm q (blockSize b k)]; omega
          have hlt_a : u.rankVal - 1 < blockSize b k := by omega
          rw [hsub, Nat.add_mul_div_left _ _ (blockSize_pos b k), Nat.div_eq_of_lt hlt_a,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_a]
          omega
        have hpj_step : prefixJump b (k + 1) v.rankVal =
            q * blockSize b k + anchoredJump b k u.rankVal := by
          have hnotle : ¬ v.rankVal ≤ blockSize b k := not_le.mpr hrank_gt
          have hne : v.rankVal ≠ blockSize b (k + 1) := ne_of_lt hv_rank_lt
          change (let a := blockSize b k
            if v.rankVal ≤ a then prefixJump b k v.rankVal
            else if v.rankVal = blockSize b (k + 1) then a
            else ((v.rankVal - 1) / a) * a + anchoredJump b k ((v.rankVal - 1) % a + 1)) = _
          simp only [hnotle, hne, ↓reduceIte, hdiv_r.1, hdiv_r.2]
        rw [hjval, hwrank, prefixInternalCount_mul_pow_of_lt hb hq1 hq_lt k, hpj_step]

/-- Limit jump function on `ℕ+` of the recursive `b`-fold antimonotone graph product
`P_b^0 ⊂ P_b^1 ⊂ P_b^2 ⊂ …` (`G_simple` at `b = 2`, `G_opt` at `b = 3`, `main.tex:517, 624`). -/
def recursiveAntimonotoneJump (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) : ℕ+ :=
  ⟨prefixJump b m.val m.val, by
    have hle : m.val ≤ blockSize b m.val :=
      le_trans (Nat.le_succ m.val) (succ_le_blockSize hb m.val)
    have hpos : ∀ k x : ℕ, 1 ≤ x → x ≤ blockSize b k → 0 < prefixJump b k x := by
      intro k
      induction k with
      | zero => intros; simp [prefixJump]
      | succ k ih =>
        intro x hx1 _
        change 0 < (let a := blockSize b k
          if x ≤ a then prefixJump b k x
          else if x = blockSize b (k + 1) then a
          else ((x - 1) / a) * a + anchoredJump b k ((x - 1) % a + 1))
        dsimp only
        split_ifs with h1 h2
        · exact ih x hx1 h1
        · exact blockSize_pos b k
        · have hq : 1 ≤ (x - 1) / blockSize b k :=
            (Nat.le_div_iff_mul_le (blockSize_pos b k)).mpr (by rw [one_mul]; omega)
          have hmul : 0 < ((x - 1) / blockSize b k) * blockSize b k :=
            Nat.mul_pos hq (blockSize_pos b k)
          omega
    exact hpos m.val m.val m.pos hle⟩

/-- For every base `b ≥ 2` and every `m : ℕ+`, the jump function of `SLLS_b` under `rankIso`
equals the limit of the recursive `b`-fold antimonotone product (`main.tex:517, 624, 681`). -/
theorem sllsJumpPNat_eq_recursive (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) :
    sllsJumpPNat b hb m = recursiveAntimonotoneJump b hb m := by
  apply PNat.eq
  obtain ⟨v, rfl⟩ := (SkipVertex.rankIso b hb).surjective m
  have hvpos_le_rank : v.pos ≤ v.rankVal := by
    have hmono : ∀ n : ℕ, n ≤ prefixInternalCount b n := by
      intro n
      induction n with
      | zero => simp [prefixInternalCount_zero]
      | succ n ih => rw [prefixInternalCount_succ]; omega
    rw [SkipVertex.rankVal_eq]
    have := hmono (v.pos - 1)
    have := v.pos_pos
    omega
  have hvpos_le_pow : v.pos ≤ b ^ v.rankVal :=
    le_trans hvpos_le_rank (le_of_lt (Nat.lt_pow_self (by omega)))
  have h1 := sllsJumpPNat_eq_prefixJump hb v.rankVal v hvpos_le_pow
  simpa [recursiveAntimonotoneJump, SkipVertex.rankIso_val] using h1

/-- The limit of the recursive `b`-fold antimonotone graph product as an `AntimonotoneGraph`
(`G_simple` for `b = 2`, `G_opt` for `b = 3`, `main.tex:517, 624`). -/
def recursiveAntimonotoneGraph (b : ℕ) (hb : 2 ≤ b) : AntimonotoneGraph where
  jump := recursiveAntimonotoneJump b hb
  jump_lt m hm := by
    rw [← sllsJumpPNat_eq_recursive b hb m, ← sllsAntimonotoneGraph_jump b hb m]
    exact (sllsAntimonotoneGraph b hb).jump_lt m hm
  nonCrossing m₁ m₂ h1 h2 := by
    rw [← sllsJumpPNat_eq_recursive b hb m₁, ← sllsAntimonotoneGraph_jump b hb m₁] at h1 ⊢
    rw [← sllsJumpPNat_eq_recursive b hb m₂, ← sllsAntimonotoneGraph_jump b hb m₂]
    exact (sllsAntimonotoneGraph b hb).nonCrossing m₁ m₂ h1 h2

/-- Jump function of `recursiveAntimonotoneGraph`. -/
@[simp] theorem recursiveAntimonotoneGraph_jump (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) :
    (recursiveAntimonotoneGraph b hb).jump m = recursiveAntimonotoneJump b hb m := by
  unfold recursiveAntimonotoneGraph; rfl

/-- Exact digraph isomorphism `RelIso` between `sllsInternalDigraph b hb` and the limit of the
recursive `b`-fold antimonotone product (`G_simple` at `b = 2`, `G_opt` at `b = 3`,
`main.tex:517, 624, 681`). -/
noncomputable def sllsInternal_relIso_recursive (b : ℕ) (hb : 2 ≤ b) :
    (sllsInternalDigraph b hb).Adj ≃r (recursiveAntimonotoneGraph b hb).digraph.Adj where
  toEquiv := (SkipVertex.rankIso b hb).toEquiv
  map_rel_iff' {u w} := by
    have h1 := (sllsInternal_relIso_antimonotone b hb).map_rel_iff (a := u) (b := w)
    rw [sllsInternal_relIso_antimonotone_apply, sllsInternal_relIso_antimonotone_apply] at h1
    have h2 : (recursiveAntimonotoneGraph b hb).digraph.Adj
        (SkipVertex.rankIso b hb u) (SkipVertex.rankIso b hb w) ↔
      (sllsAntimonotoneGraph b hb).digraph.Adj
        (SkipVertex.rankIso b hb u) (SkipVertex.rankIso b hb w) := by
      simp only [AntimonotoneGraph.digraph_adj_iff, recursiveAntimonotoneGraph_jump,
        sllsAntimonotoneGraph_jump, sllsJumpPNat_eq_recursive b hb]
    exact h2.trans h1

/-! ### Simple antimonotone binary scheme `G_{ls2}` (`main.tex:480-491, 517-519`) -/

/-- Auxiliary function `g(n)` of `main.tex:487-490`: `g(2^k - 1) = k`, and
`g(n) = g(n - (2^(k-1) - 1))` for `2^(k-1) - 1 < n < 2^k - 1` (with `g(0) = 0`). -/
def gLs2 (n : ℕ) : ℕ :=
  if _ : n = 0 then 0
  else
    let k := Nat.clog 2 (n + 1)
    if n = 2 ^ k - 1 then k
    else gLs2 (n - (2 ^ (k - 1) - 1))
termination_by n
decreasing_by
  have h1 : 1 < n + 1 := by omega
  have hk_pos : 0 < Nat.clog 2 (n + 1) := Nat.clog_pos (by omega) h1
  have hk_ge2 : 2 ≤ Nat.clog 2 (n + 1) := by
    by_contra hnot
    have hk1 : Nat.clog 2 (n + 1) = 1 := by omega
    have hhi := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
    have hne : ¬ n = 2 ^ Nat.clog 2 (n + 1) - 1 := ‹_›
    rw [hk1] at hhi hne
    omega
  have hpow : 2 ≤ 2 ^ (Nat.clog 2 (n + 1) - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (Nat.clog 2 (n + 1) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- `gLs2 (2 ^ k - 1) = k` for every `k ≥ 1` (`main.tex:488`). -/
theorem gLs2_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : gLs2 (2 ^ k - 1) = k := by
  have hpow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hne : 2 ^ k - 1 ≠ 0 := by omega
  have hclog : Nat.clog 2 (2 ^ k - 1 + 1) = k := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k), Nat.clog_pow 2 k (by omega)]
  rw [gLs2]
  simp only [hne, ↓reduceDIte, hclog, ↓reduceIte]

/-- Recurrence `gLs2 n = gLs2 (n - (2 ^ (k - 1) - 1))` when `2 ^ (k - 1) - 1 < n < 2 ^ k - 1`
(`main.tex:489`). -/
theorem gLs2_between {k n : ℕ} (hk : 2 ≤ k) (hlo : 2 ^ (k - 1) - 1 < n) (hhi : n < 2 ^ k - 1) :
    gLs2 n = gLs2 (n - (2 ^ (k - 1) - 1)) := by
  have hpow : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hne : n ≠ 0 := by omega
  have hclog : Nat.clog 2 (n + 1) = k := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by omega)
    · by_contra hnot
      have hle : Nat.clog 2 (n + 1) ≤ k - 1 := by omega
      have := le_trans (Nat.le_pow_clog (by omega : 1 < 2) (n + 1))
        (Nat.pow_le_pow_right (by omega) hle)
      omega
  rw [gLs2]
  simp only [hne, ↓reduceDIte, hclog, ne_of_lt hhi, ↓reduceIte]

/-- Key structural identity: for every internal vertex `v` of `SLLS_2`,
`gLs2 v.rankVal = v.level + 1`. -/
theorem gLs2_rankVal (v : SkipVertex 2) : gLs2 v.rankVal = v.level + 1 := by
  induction hp : v.pos using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases hv : v = SkipVertex.vertebra 2 (by omega) v.level
    · rw [hv, vertebra_rankVal 2 (by omega) v.level, blockSize_two,
        gLs2_pow_sub_one (Nat.succ_pos _)]
      simp
    · have hpos_gt1 : 1 < v.pos := by
        by_contra hnot
        have h1 : v.pos = 1 := le_antisymm (not_lt.mp hnot) v.pos_pos
        have hl0 : v.level = 0 := by
          have := v.pow_level_le_pos
          by_contra hne
          have : 2 ^ 1 ≤ 2 ^ v.level := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact hv (SkipVertex.ext (by simp [h1, hl0]) (by simp))
      let k := Nat.clog 2 v.pos
      have hk1 : 1 ≤ k := Nat.clog_pos (by omega) hpos_gt1
      have hlo : 2 ^ (k - 1) < v.pos := by
        simpa [k, Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 hpos_gt1
      have hhi : v.pos ≤ 2 ^ k := Nat.le_pow_clog (by omega : 1 < 2) v.pos
      have hlev_le : v.level ≤ k - 1 := by
        have hle_k : v.level ≤ k := level_le_of_pos_le_pow (by omega) hhi
        rcases eq_or_lt_of_le hle_k with heq | hlt
        · exfalso
          have hge : 2 ^ k ≤ v.pos := heq ▸ v.pow_level_le_pos
          exact hv (SkipVertex.ext (by simp [le_antisymm hhi hge, heq]) (by simp))
        · omega
      have hu_dvd : 2 ^ v.level ∣ v.pos - 2 ^ (k - 1) :=
        Nat.dvd_sub v.pow_dvd (pow_dvd_pow 2 hlev_le)
      let u : SkipVertex 2 := ⟨v.pos - 2 ^ (k - 1), v.level, by omega, hu_dvd⟩
      have hu_le : u.pos ≤ 2 ^ (k - 1) := by
        change v.pos - 2 ^ (k - 1) ≤ 2 ^ (k - 1)
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        omega
      have hsh := rankVal_shift_pow (b := 2) (by omega) (L := 2 ^ (k - 1)) (k := k - 1)
        (dvd_refl _) u hu_le hlev_le
      have hv_eq : (⟨2 ^ (k - 1) + u.pos, u.level, by have := u.pos_pos; omega,
          Nat.dvd_add (pow_dvd_pow 2 hlev_le) u.pow_dvd⟩ : SkipVertex 2) = v :=
        SkipVertex.ext (by change 2 ^ (k - 1) + (v.pos - 2 ^ (k - 1)) = v.pos; omega) rfl
      rw [hv_eq] at hsh
      have hpref : prefixInternalCount 2 (2 ^ (k - 1)) = 2 ^ k - 1 := by
        have h := prefixInternalCount_mul_pow_of_lt (b := 2) (by omega) (q := 1) (by omega)
          (by omega) (k - 1)
        rw [one_mul, one_mul, blockSize_two, Nat.sub_add_cancel hk1] at h
        exact h
      rw [hpref] at hsh
      have hu_rank_le : u.rankVal ≤ 2 ^ k - 1 := by
        have h1 : u.rankVal ≤ (SkipVertex.vertebra 2 (by omega) (k - 1)).rankVal :=
          (SkipVertex.rankVal_strictMono (b := 2) (by omega)).monotone (by
            rw [SkipVertex.le_iff]
            rcases eq_or_lt_of_le hu_le with heq | hlt
            · exact Or.inr ⟨by simpa using heq, by simpa using hlev_le⟩
            · exact Or.inl (by simpa using hlt))
        rw [vertebra_rankVal 2 (by omega) (k - 1), blockSize_two, Nat.sub_add_cancel hk1] at h1
        exact h1
      have hlo_rank : 2 ^ k - 1 < v.rankVal := by have := u.rankVal_pos; omega
      have hhi_rank : v.rankVal < 2 ^ (k + 1) - 1 := by
        rw [pow_succ']
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
        omega
      rw [gLs2_between (k := k + 1) (by omega) (by simpa using hlo_rank) hhi_rank,
        show v.rankVal - (2 ^ (k + 1 - 1) - 1) = u.rankVal by simp only [Nat.add_sub_cancel]; omega]
      have hult : u.pos < m := by
        change v.pos - 2 ^ (k - 1) < m
        have : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
        omega
      exact ih u.pos hult u rfl

/-- Repaired jump function `f_2^+(m) = f_2(m) + 1` of the simple antimonotone binary linking
scheme (`main.tex:483-486`, shifted by `+1` to resolve the off-by-one bug). -/
def f2Repaired (m : ℕ+) : ℕ+ :=
  if h1 : m = 1 then 1
  else
    let k := Nat.clog 2 (m.val + 1)
    if hpow : m.val = 2 ^ k - 1 then
      ⟨m.val - 2 ^ (k - 1), by
        have hm2 : 2 ≤ m.val := by
          have := m.pos
          have hne : m.val ≠ 1 := fun h ↦ h1 (PNat.eq h)
          omega
        have hk2 : 2 ≤ k := by
          by_contra hnot
          have hk1 : k ≤ 1 := by omega
          have hle : m.val + 1 ≤ 2 ^ 1 :=
            le_trans (Nat.le_pow_clog (by omega : 1 < 2) (m.val + 1))
              (Nat.pow_le_pow_right (by omega) hk1)
          omega
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hpos : 2 ≤ 2 ^ (k - 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega⟩
    else
      ⟨m.val - (2 ^ (gLs2 m.val) - 1), by
        obtain ⟨v, hv⟩ := (SkipVertex.rankIso 2 (by omega)).surjective m
        have hmv : m.val = v.rankVal := by rw [← hv, SkipVertex.rankIso_val]
        have hgt : 2 ^ v.level < v.pos := by
          by_contra hnot
          have hveq : v = SkipVertex.vertebra 2 (by omega) v.level :=
            SkipVertex.ext (by
              simp only [SkipVertex.vertebra_pos]
              exact le_antisymm (not_lt.mp hnot) v.pow_level_le_pos) (by simp)
          have hmr : m.val = 2 ^ (v.level + 1) - 1 := by
            rw [hmv]
            conv_lhs => rw [hveq]
            rw [vertebra_rankVal 2 (by omega) v.level, blockSize_two]
          have hclog : k = v.level + 1 := by
            change Nat.clog 2 (m.val + 1) = v.level + 1
            rw [hmr, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)),
              Nat.clog_pow 2 _ (by omega)]
          exact hpow (by rw [hmr, hclog])
        cases hj : v.jumpTarget? (by omega) with
        | none =>
          have hveq := (SkipVertex.jumpTarget?_eq_none_iff (by omega) v).mp hj
          exact absurd (by rw [← hv, hveq, SkipVertex.rankIso_base_one]) h1
        | some w =>
          have hstep := rankVal_eq_jump_add_blockSize (b := 2) (by omega) hgt hj
          rw [hmv, gLs2_rankVal v, ← blockSize_two v.level, hstep]
          have := w.rankVal_pos
          omega⟩

/-- Exact equality between the `SLLS_2` induced jump function and `f2Repaired` (`main.tex:517`). -/
theorem sllsJumpPNat_two_eq_f2Repaired (m : ℕ+) :
    sllsJumpPNat 2 (by omega) m = f2Repaired m := by
  apply PNat.eq
  obtain ⟨v, rfl⟩ := (SkipVertex.rankIso 2 (by omega)).surjective m
  by_cases hv1 : v = SkipVertex.base 2 1
  · subst hv1
    rw [SkipVertex.rankIso_base_one, sllsJumpPNat_one 2 (by omega)]
    unfold f2Repaired
    simp
  · have hmne1 : SkipVertex.rankIso 2 (by omega) v ≠ 1 := by
      intro h
      exact hv1 ((SkipVertex.rankIso 2 (by omega)).injective
        (h.trans (SkipVertex.rankIso_base_one 2 (by omega)).symm))
    by_cases hgt : 2 ^ v.level < v.pos
    · have hnotpow : v.rankVal ≠ 2 ^ Nat.clog 2 (v.rankVal + 1) - 1 := by
        intro heq
        let k := Nat.clog 2 (v.rankVal + 1)
        have hk1 : 1 ≤ k := Nat.clog_pos (by omega) (by have := v.rankVal_pos; omega)
        have hveq : v = SkipVertex.vertebra 2 (by omega) (k - 1) := by
          apply (SkipVertex.rankVal_strictMono (b := 2) (by omega)).injective
          rw [vertebra_rankVal 2 (by omega) (k - 1), blockSize_two, Nat.sub_add_cancel hk1]
          exact heq
        rw [hveq, SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hgt
        exact lt_irrefl _ hgt
      cases hj : v.jumpTarget? (by omega) with
      | none => exact absurd ((SkipVertex.jumpTarget?_eq_none_iff (by omega) v).mp hj) hv1
      | some w =>
        have hval := sllsAntimonotoneGraph_jump_rankIso 2 (by omega) hj
        rw [sllsAntimonotoneGraph_jump] at hval
        have hjval : (sllsJumpPNat 2 (by omega) (SkipVertex.rankIso 2 (by omega) v)).val =
            w.rankVal := by
          have := congrArg (fun x : ℕ+ ↦ x.val) hval
          rwa [SkipVertex.rankIso_val] at this
        have hstep := rankVal_eq_jump_add_blockSize (b := 2) (by omega) hgt hj
        rw [hjval]
        unfold f2Repaired
        simp only [hmne1, ↓reduceDIte, SkipVertex.rankIso_val, hnotpow, gLs2_rankVal v,
          ← blockSize_two v.level, PNat.mk_coe]
        omega
    · have hveq : v = SkipVertex.vertebra 2 (by omega) v.level :=
        SkipVertex.ext (by
          simp only [SkipVertex.vertebra_pos]
          exact le_antisymm (not_lt.mp hgt) v.pow_level_le_pos) (by simp)
      have hlev_pos : 0 < v.level := by
        by_contra hnot
        have hl0 : v.level = 0 := by omega
        exact hv1 (SkipVertex.ext (by rw [hveq]; simp [hl0]) (by simp [hl0]))
      have hj : v.jumpTarget? (by omega) =
          some (SkipVertex.vertebra 2 (by omega) (v.level - 1)) :=
        SkipVertex.jumpTarget?_of_pow_eq (by omega) (by rw [hveq]; simp) hlev_pos
      have hval := sllsAntimonotoneGraph_jump_rankIso 2 (by omega) hj
      rw [sllsAntimonotoneGraph_jump] at hval
      have hjval : (sllsJumpPNat 2 (by omega) (SkipVertex.rankIso 2 (by omega) v)).val =
          2 ^ v.level - 1 := by
        have := congrArg (fun x : ℕ+ ↦ x.val) hval
        rw [SkipVertex.rankIso_val, vertebra_rankVal 2 (by omega) (v.level - 1), blockSize_two,
          Nat.sub_add_cancel hlev_pos] at this
        exact this
      have hvrank : v.rankVal = 2 ^ (v.level + 1) - 1 := by
        conv_lhs => rw [hveq]
        rw [vertebra_rankVal 2 (by omega) v.level, blockSize_two]
      have hclog : Nat.clog 2 (v.rankVal + 1) = v.level + 1 := by
        rw [hvrank, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), Nat.clog_pow 2 _ (by omega)]
      rw [hjval]
      have hpow_m : (SkipVertex.rankIso 2 (by omega) v).val =
          2 ^ Nat.clog 2 ((SkipVertex.rankIso 2 (by omega) v).val + 1) - 1 := by
        rw [SkipVertex.rankIso_val, hclog, hvrank]
      have hf2_eq : (f2Repaired (SkipVertex.rankIso 2 (by omega) v)).val =
          (SkipVertex.rankIso 2 (by omega) v).val -
            2 ^ (Nat.clog 2 ((SkipVertex.rankIso 2 (by omega) v).val + 1) - 1) := by
        have hpow_true := eq_true hpow_m
        unfold f2Repaired
        simp only [hmne1, hpow_true, ↓reduceDIte]
        rfl
      rw [hf2_eq, SkipVertex.rankIso_val, hclog, hvrank, Nat.add_sub_cancel, pow_succ']
      have : 1 ≤ 2 ^ v.level := Nat.one_le_pow _ _ (by omega)
      omega

/-- The repaired simple antimonotone binary linking scheme `G_{ls2}^+` (`main.tex:480-491, 517`). -/
def gls2AntimonotoneGraph : AntimonotoneGraph where
  jump := f2Repaired
  jump_lt m hm := by
    rw [← sllsJumpPNat_two_eq_f2Repaired m, ← sllsAntimonotoneGraph_jump 2 (by omega) m]
    exact (sllsAntimonotoneGraph 2 (by omega)).jump_lt m hm
  nonCrossing m₁ m₂ h1 h2 := by
    rw [← sllsJumpPNat_two_eq_f2Repaired m₁, ← sllsAntimonotoneGraph_jump 2 (by omega) m₁] at h1 ⊢
    rw [← sllsJumpPNat_two_eq_f2Repaired m₂, ← sllsAntimonotoneGraph_jump 2 (by omega) m₂]
    exact (sllsAntimonotoneGraph 2 (by omega)).nonCrossing m₁ m₂ h1 h2

/-- Jump function of `gls2AntimonotoneGraph`. -/
@[simp] theorem gls2AntimonotoneGraph_jump (m : ℕ+) :
    gls2AntimonotoneGraph.jump m = f2Repaired m := by
  unfold gls2AntimonotoneGraph; rfl

/-- Exact digraph isomorphism `RelIso` between `G_{slls2} \ ℕ` (`sllsInternalDigraph 2`) and
`G_{ls2}^+ \ ℕ` (`gls2AntimonotoneGraph.digraph`), sending `(n, k)` to the number of vertices on
the longest path from `(n, k)` to `(1, 0)` (`main.tex:517-519`). -/
noncomputable def slls2Internal_relIso_gls2 :
    (sllsInternalDigraph 2 (by omega)).Adj ≃r gls2AntimonotoneGraph.digraph.Adj where
  toEquiv := (SkipVertex.rankIso 2 (by omega)).toEquiv
  map_rel_iff' {u w} := by
    have h1 := (sllsInternal_relIso_antimonotone 2 (by omega)).map_rel_iff (a := u) (b := w)
    rw [sllsInternal_relIso_antimonotone_apply, sllsInternal_relIso_antimonotone_apply] at h1
    have h2 : gls2AntimonotoneGraph.digraph.Adj
        (SkipVertex.rankIso 2 (by omega) u) (SkipVertex.rankIso 2 (by omega) w) ↔
      (sllsAntimonotoneGraph 2 (by omega)).digraph.Adj
        (SkipVertex.rankIso 2 (by omega) u) (SkipVertex.rankIso 2 (by omega) w) := by
      simp only [AntimonotoneGraph.digraph_adj_iff, gls2AntimonotoneGraph_jump,
        sllsAntimonotoneGraph_jump, sllsJumpPNat_two_eq_f2Repaired]
    exact h2.trans h1

/-! ### Explicit inverse map along the longest path (`main.tex:519`) -/

/-- A vertex `v ≠ (1, 0)` has jump equal to its rank predecessor iff `v.level = 0`. -/
theorem sllsJumpPNat_eq_pred_iff {b : ℕ} (hb : 2 ≤ b) {v : SkipVertex b}
    (hv : v ≠ SkipVertex.base b 1) :
    sllsJumpPNat b hb (SkipVertex.rankIso b hb v) = SkipVertex.rankIso b hb v - 1 ↔
      v.level = 0 := by
  have hr_gt : 1 < SkipVertex.rankIso b hb v := by
    have hne : SkipVertex.rankIso b hb v ≠ 1 := fun h ↦
      hv ((SkipVertex.rankIso b hb).injective
        (h.trans (SkipVertex.rankIso_base_one b hb).symm))
    exact lt_of_le_of_ne one_le (Ne.symm hne)
  cases hj : v.jumpTarget? hb with
  | none => exact absurd ((SkipVertex.jumpTarget?_eq_none_iff hb v).mp hj) hv
  | some w =>
    have hval := sllsAntimonotoneGraph_jump_rankIso b hb hj
    rw [sllsAntimonotoneGraph_jump] at hval
    rw [hval]
    constructor
    · intro heq
      have hdiff : w.rankVal + 1 = v.rankVal := by
        have h1 := congrArg (fun x : ℕ+ ↦ x.val) heq
        rw [SkipVertex.rankIso_val, PNat.sub_coe] at h1
        simp only [hr_gt, ↓reduceIte, PNat.one_coe, SkipVertex.rankIso_val] at h1
        have hgt : 1 < v.rankVal := by
          have : 1 < (SkipVertex.rankIso b hb v).val := hr_gt
          rwa [SkipVertex.rankIso_val] at this
        omega
      by_contra hne
      cases hp : v.predInternal? with
      | none => exact absurd (SkipVertex.predInternal?_eq_none_iff.mp hp) hne
      | some p =>
        have hpval := SkipVertex.rankVal_predInternal hp
        have hpw : p = w := (SkipVertex.rankVal_strictMono hb).injective (by omega)
        have hppos : p.pos = v.pos := ((SkipVertex.predInternal?_eq_some_iff).mp hp).2.1
        have hwlt : w.pos < v.pos := SkipVertex.jumpTarget?_pos_lt hb hj
        rw [← hpw, hppos] at hwlt
        exact lt_irrefl _ hwlt
    · intro hlev0
      have hvpos : 1 < v.pos := by
        by_contra hnot
        exact hv (SkipVertex.ext (by
          simp only [SkipVertex.base_pos, PNat.val_ofNat]
          exact le_antisymm (not_lt.mp hnot) v.pos_pos) (by simp [hlev0]))
      have hdiff := SkipVertex.rankVal_jump_level_zero hb hlev0 hvpos hj
      apply PNat.eq
      rw [SkipVertex.rankIso_val, PNat.sub_coe]
      simp only [hr_gt, ↓reduceIte, PNat.one_coe, SkipVertex.rankIso_val]
      omega

/-- Number of consecutive steps `(x, x - 1)` at the start of the longest path `m → m - 1 → … → 1`
that are strictly non-jump predecessor edges (`f x ≠ x - 1`, `main.tex:519`). -/
def consecutiveNonJumpSteps (f : ℕ+ → ℕ+) (m : ℕ+) : ℕ :=
  if h : 1 < m then
    if f m = m - 1 then 0 else 1 + consecutiveNonJumpSteps f (m - 1)
  else 0
termination_by m.val
decreasing_by
  rw [PNat.sub_coe]
  simp only [h, ↓reduceIte, PNat.one_coe]
  have : 1 < m.val := h
  omega

/-- Inverse map first coordinate (`main.tex:519`, with the `+1` base-vertex offset):
for every `m : ℕ+`, the first coordinate `n` of `(rankIso b hb).symm m` equals
`1 + #{x ∈ {2, ..., m} | jump x = x - 1}` (indexed by `i ∈ range (m - 1)` with `x = i + 2`). -/
theorem inv_rankIso_pos (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) :
    ((SkipVertex.rankIso b hb).symm m).pos =
      1 + ((Finset.range (m.val - 1)).filter (fun i ↦
        (sllsJumpPNat b hb (Nat.succPNat (i + 1))).val = i + 1)).card := by
  induction hm : m.val using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    obtain ⟨v, rfl⟩ := (SkipVertex.rankIso b hb).surjective m
    rw [(SkipVertex.rankIso b hb).symm_apply_apply]
    by_cases hv1 : v = SkipVertex.base b 1
    · subst hv1
      rw [← hm, SkipVertex.rankIso_base_one]
      simp
    · have hr_gt : 1 < SkipVertex.rankIso b hb v := by
        have hne : SkipVertex.rankIso b hb v ≠ 1 := fun h ↦
          hv1 ((SkipVertex.rankIso b hb).injective
            (h.trans (SkipVertex.rankIso_base_one b hb).symm))
        exact lt_of_le_of_ne one_le (Ne.symm hne)
      have hrv_gt : 1 < v.rankVal := by
        have : 1 < (SkipVertex.rankIso b hb v).val := hr_gt
        rwa [SkipVertex.rankIso_val] at this
      let m' : ℕ+ := SkipVertex.rankIso b hb v - 1
      have hm'_val : m'.val = v.rankVal - 1 := by
        change (SkipVertex.rankIso b hb v - 1 : ℕ+).val = v.rankVal - 1
        rw [PNat.sub_coe]
        simp only [hr_gt, ↓reduceIte, PNat.one_coe, SkipVertex.rankIso_val]
      have hm'_lt : m'.val < k := by
        have : (SkipVertex.rankIso b hb v).val = k := hm
        rw [SkipVertex.rankIso_val] at this
        omega
      have hrec := ih m'.val hm'_lt m' rfl
      have hRange : Finset.range (k - 1) =
          insert (v.rankVal - 2) (Finset.range (m'.val - 1)) := by
        rw [← hm, SkipVertex.rankIso_val, hm'_val]
        ext x
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      have hnotmem : v.rankVal - 2 ∉ Finset.range (m'.val - 1) := by
        rw [hm'_val, Finset.mem_range]; omega
      rw [hRange, Finset.filter_insert]
      have heq_pnat : Nat.succPNat (v.rankVal - 2 + 1) = SkipVertex.rankIso b hb v := by
        apply PNat.eq; rw [Nat.succPNat_coe, SkipVertex.rankIso_val]; omega
      have hcond_iff : (sllsJumpPNat b hb (Nat.succPNat (v.rankVal - 2 + 1))).val =
          v.rankVal - 2 + 1 ↔ v.level = 0 := by
        rw [heq_pnat, ← sllsJumpPNat_eq_pred_iff hb hv1]
        constructor
        · intro h
          apply PNat.eq
          rw [h]
          change v.rankVal - 2 + 1 = m'.val
          rw [hm'_val]; omega
        · intro h; rw [h]; change m'.val = v.rankVal - 2 + 1; omega
      simp only [hcond_iff]
      split_ifs with hlev0
      · rw [Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1)]
        have hvpos : 1 < v.pos := by
          by_contra hnot
          exact hv1 (SkipVertex.ext (by
            simp only [SkipVertex.base_pos, PNat.val_ofNat]
            exact le_antisymm (not_lt.mp hnot) v.pos_pos) (by simp [hlev0]))
        cases hj : v.jumpTarget? hb with
        | none => exact absurd ((SkipVertex.jumpTarget?_eq_none_iff hb v).mp hj) hv1
        | some w =>
          have hdiff := SkipVertex.rankVal_jump_level_zero hb hlev0 hvpos hj
          have hwm' : (SkipVertex.rankIso b hb).symm m' = w := by
            apply (SkipVertex.rankIso b hb).injective
            rw [(SkipVertex.rankIso b hb).apply_symm_apply]
            apply PNat.eq
            rw [hm'_val, SkipVertex.rankIso_val]
            omega
          have hwpos : w.pos = v.pos - 1 := by
            have hlt : b ^ v.level < v.pos := by rw [hlev0, pow_zero]; exact hvpos
            have := ((SkipVertex.jumpTarget?_of_pow_lt_iff hb hlt).mp hj).1
            rw [hlev0, pow_zero] at this; exact this
          rw [hwm', hwpos] at hrec
          omega
      · cases hp : v.predInternal? with
        | none => exact absurd (SkipVertex.predInternal?_eq_none_iff.mp hp) hlev0
        | some p =>
          have hdiff := SkipVertex.rankVal_predInternal hp
          have hpm' : (SkipVertex.rankIso b hb).symm m' = p := by
            apply (SkipVertex.rankIso b hb).injective
            rw [(SkipVertex.rankIso b hb).apply_symm_apply]
            apply PNat.eq
            rw [hm'_val, SkipVertex.rankIso_val]
            omega
          have hppos : p.pos = v.pos := ((SkipVertex.predInternal?_eq_some_iff).mp hp).2.1
          rw [hpm', hppos] at hrec
          exact hrec

/-- Inverse map second coordinate (`main.tex:519`): for every `m : ℕ+`, the second coordinate `k`
of `(rankIso b hb).symm m` equals the number of consecutive non-jump predecessor edges at the start
of the longest path from `m` to `1`. -/
theorem inv_rankIso_level (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) :
    ((SkipVertex.rankIso b hb).symm m).level =
      consecutiveNonJumpSteps (sllsJumpPNat b hb) m := by
  induction hm : m.val using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    obtain ⟨v, rfl⟩ := (SkipVertex.rankIso b hb).surjective m
    rw [(SkipVertex.rankIso b hb).symm_apply_apply]
    by_cases hv1 : v = SkipVertex.base b 1
    · subst hv1
      rw [SkipVertex.rankIso_base_one, consecutiveNonJumpSteps]
      simp
    · have hr_gt : 1 < SkipVertex.rankIso b hb v := by
        have hne : SkipVertex.rankIso b hb v ≠ 1 := fun h ↦
          hv1 ((SkipVertex.rankIso b hb).injective
            (h.trans (SkipVertex.rankIso_base_one b hb).symm))
        exact lt_of_le_of_ne one_le (Ne.symm hne)
      rw [consecutiveNonJumpSteps]
      simp only [hr_gt, ↓reduceDIte, sllsJumpPNat_eq_pred_iff hb hv1]
      split_ifs with hlev0
      · exact hlev0
      · cases hp : v.predInternal? with
        | none => exact absurd (SkipVertex.predInternal?_eq_none_iff.mp hp) hlev0
        | some p =>
          have hdiff := SkipVertex.rankVal_predInternal hp
          let m' : ℕ+ := SkipVertex.rankIso b hb v - 1
          have hm'_val : m'.val = v.rankVal - 1 := by
            change (SkipVertex.rankIso b hb v - 1 : ℕ+).val = v.rankVal - 1
            rw [PNat.sub_coe]
            simp only [hr_gt, ↓reduceIte, PNat.one_coe, SkipVertex.rankIso_val]
          have hpm' : (SkipVertex.rankIso b hb).symm m' = p := by
            apply (SkipVertex.rankIso b hb).injective
            rw [(SkipVertex.rankIso b hb).apply_symm_apply]
            apply PNat.eq
            rw [hm'_val, SkipVertex.rankIso_val]
            omega
          have hm'_lt : m'.val < k := by
            have : v.rankVal = k := by rwa [← SkipVertex.rankIso_val (by omega)]
            have hgt : 1 < v.rankVal := by
              have : 1 < (SkipVertex.rankIso b hb v).val := hr_gt
              rwa [SkipVertex.rankIso_val] at this
            omega
          have hrec := ih m'.val hm'_lt m' rfl
          rw [hpm'] at hrec
          have hplev : p.level = v.level - 1 := ((SkipVertex.predInternal?_eq_some_iff).mp hp).2.2
          rw [← hrec, hplev]
          omega

/-- Specialization of `inv_rankIso_pos` to `f2Repaired` (`G_{ls2}^+`, `main.tex:519`). -/
theorem inv_slls2_pos (m : ℕ+) :
    ((SkipVertex.rankIso 2 (by omega)).symm m).pos =
      1 + ((Finset.range (m.val - 1)).filter (fun i ↦
        (f2Repaired (Nat.succPNat (i + 1))).val = i + 1)).card := by
  have hfun : sllsJumpPNat 2 (by omega) = f2Repaired := funext sllsJumpPNat_two_eq_f2Repaired
  rw [← hfun]
  exact inv_rankIso_pos 2 (by omega) m

/-- Specialization of `inv_rankIso_level` to `f2Repaired` (`G_{ls2}^+`, `main.tex:519`). -/
theorem inv_slls2_level (m : ℕ+) :
    ((SkipVertex.rankIso 2 (by omega)).symm m).level =
      consecutiveNonJumpSteps f2Repaired m := by
  have hfun : sllsJumpPNat 2 (by omega) = f2Repaired := funext sllsJumpPNat_two_eq_f2Repaired
  rw [← hfun]
  exact inv_rankIso_level 2 (by omega) m

end Papers.arxiv_2308_15058
