module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.IntervalRMQ
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range Maximum Query Packing, Asymptotic `2n + o(n)` Space, and Interval Reporting (Lemma 10)

This module completes Lemma 10 (`lem:neighbor`, `main.tex:395-401`) on top of `IntervalRMQ.lean`:

1. **Bit-packed `RMQData` with `2^(2b)` MSB table (`rmqPackedBits`, `rmqBits`)**:
   Packs all six Fischer–Heun arrays plus an `O(n^(1/4) log log n)`-bit MSB lookup table into a
   single contiguous bitvector of length `2n + o(n)` (`lem_rmq_extra_isLittleO`).
2. **Word-RAM bit-packed layout (`RMQAt`, `packRMQMem`, `packRMQMem_spec`)**:
   Places the 16-word parameter/offset header and `rmqPackedBits` into `[addr, addr + rmqWords)`
   with `nat_log2_div_two_pow` for `O(1)` MSB chunking.
3. **Recursive interval intersection reporting (`intervalReport`, `intervalReport_spec`)**:
   Given prefix size `c` and threshold `s`, reports every `k < c` with `R[k] ≥ s` exactly once
   (`Nodup`) using at most `2 * |Q| + 1` RMQ & base-endpoint evaluations.

## Main definitions

* `Papers.arxiv_2311_02427.rmqMsbTable`, `rmqPackedBits`, `rmqWords`, `RMQAt`, `packRMQMem`.
* `Papers.arxiv_2311_02427.intervalReportRec`, `intervalReport`: RMQ-based interval reporting.

## Main results

* `Papers.arxiv_2311_02427.lem_rmq_extra_isLittleO`: `rmqPackedBits.length - 2n = o(n)`.
* `Papers.arxiv_2311_02427.packRMQMem_spec`, `rmqAt_of_eq_on`, `packRMQMem_eq_of_outside`:
  disjoint Word-RAM memory layout soundness.
* `Papers.arxiv_2311_02427.intervalReport_spec`: exact duplicate-free reporting in
  `≤ 2 * |Q| + 1` RMQ calls.
-/

public section

namespace Papers.arxiv_2311_02427

open Asymptotics Filter Cslib.WordRAM

/-! ### Bit-Packed Fischer–Heun + MSB Table and `2n + o(n)` Asymptotic Space -/

/-- Total bit length of the packed Fischer–Heun `RMQData` structure. -/
def rmqBits (D : RMQData) : ℕ :=
  D.numBlocks * (2 * D.b) +
  (2 ^ (2 * D.b) * D.b * D.b) * D.wOff +
  D.numBlocks * D.wMini +
  D.numBlocks * D.wMini +
  (D.numBlocks * D.kMini) * D.wMini +
  (D.numSupers * D.kSuper) * D.wSuper

/-- Exact bit-budget bound for `buildRMQData A`: `2 * n + o(n)` bits for every `n ≥ 1`. -/
theorem rmqBits_le (A : List ℕ) (hn : 1 ≤ A.length) :
    let n := A.length
    let L := max 1 (Nat.log 2 n)
    rmqBits (buildRMQData A) ≤
      2 * n + 2 * L +
      4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 2) +
      (15 * n / L + 1) * (2 * Nat.log 2 L + 4) * (3 * Nat.log 2 L + 4) +
      (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) := by
  dsimp only [rmqBits]
  obtain ⟨hb_d, hnb_d, _, hns_d, hkm_d, hks_d, hwm_d, hws_d, hwo_d, _, _, _, _, _, _⟩ :=
    buildRMQData_dims_eq A
  rw [hb_d, hnb_d, hns_d, hkm_d, hks_d, hwm_d, hws_d, hwo_d]
  set n := A.length
  set L := max 1 (Nat.log 2 n)
  set b := max 1 (Nat.log 2 n / 8)
  set numBlocks := (n + b - 1) / b
  set s := max 1 ((Nat.log 2 n) ^ 2)
  set numSupers := (numBlocks + s - 1) / s
  set kMini := Nat.log 2 s + 1
  set kSuper := Nat.log 2 numSupers + 1
  set wMini := bitWidth (s * b)
  set wSuper := bitWidth n
  set wOff := bitWidth b
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hs_pos : 0 < s := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hL_pos : 1 ≤ L := le_max_left _ _
  have hb_le_L : b ≤ L := max_le hL_pos (le_trans (Nat.div_le_self _ _) (le_max_right _ _))
  have hs_le_L2 : s ≤ L ^ 2 :=
    max_le (Nat.one_le_pow 2 L hL_pos) (Nat.pow_le_pow_left (le_max_right _ _) 2)
  have hL_le_15b : L ≤ 15 * b := by
    by_cases h8 : Nat.log 2 n < 8
    · have : L ≤ 7 := by dsimp only [L]; omega
      omega
    · have hLeq : L = Nat.log 2 n := by dsimp only [L]; omega
      have hbeq : b = L / 8 := by dsimp only [b]; omega
      have hdiv := Nat.div_add_mod L 8
      have hmod : L % 8 < 8 := Nat.mod_lt L (by omega)
      omega
  have hL3_le_343bs : L ^ 3 ≤ 343 * (b * s) := by
    by_cases h8 : Nat.log 2 n < 8
    · have hL7 : L ≤ 7 := by dsimp only [L]; omega
      have h1 : L ^ 3 ≤ 7 ^ 3 := Nat.pow_le_pow_left hL7 3
      have h2 : 1 ≤ b * s := Nat.mul_pos hb_pos hs_pos
      calc L ^ 3 ≤ 7 ^ 3 := h1
        _ = 343 * 1 := by rfl
        _ ≤ 343 * (b * s) := Nat.mul_le_mul_left 343 h2
    · have hLeq : L = Nat.log 2 n := by dsimp only [L]; omega
      have hseq : s = L ^ 2 := by
        dsimp only [s]; rw [← hLeq]; exact max_eq_right (Nat.one_le_pow 2 L hL_pos)
      calc L ^ 3 = L * L ^ 2 := by ring
        _ = L * s := by rw [hseq]
        _ ≤ (15 * b) * s := Nat.mul_le_mul_right s hL_le_15b
        _ = 15 * (b * s) := by ring
        _ ≤ 343 * (b * s) := Nat.mul_le_mul_right _ (by omega)
  have hnb_le : numBlocks ≤ n / b + 1 := by
    calc numBlocks ≤ (n + b) / b := Nat.div_le_div_right (by omega)
      _ = n / b + 1 := Nat.add_div_right n hb_pos
  have hnb_le_n : numBlocks ≤ n :=
    (Nat.div_le_iff_le_mul_add_pred hb_pos).mpr
      (by have := Nat.le_mul_of_pos_left n hb_pos; omega)
  have hns_le_nb : numSupers ≤ numBlocks :=
    (Nat.div_le_iff_le_mul_add_pred hs_pos).mpr
      (by have := Nat.le_mul_of_pos_left numBlocks hs_pos; omega)
  have h1 : numBlocks * (2 * b) ≤ 2 * n + 2 * L := by
    have hnb_b : numBlocks * b ≤ n + b := by
      calc numBlocks * b ≤ (n / b + 1) * b := Nat.mul_le_mul_right b hnb_le
        _ = (n / b) * b + b := by ring
        _ ≤ n + b := Nat.add_le_add_right (Nat.div_mul_le_self n b) b
    calc numBlocks * (2 * b) = 2 * (numBlocks * b) := by ring
      _ ≤ 2 * (n + b) := Nat.mul_le_mul_left 2 hnb_b
      _ ≤ 2 * n + 2 * L := by omega
  have h2b_le : 2 * b ≤ L / 4 + 2 := by
    by_cases h8 : Nat.log 2 n < 8
    · have : b = 1 := by dsimp only [b]; omega
      omega
    · have : b = Nat.log 2 n / 8 := by dsimp only [b]; omega
      have : Nat.log 2 n = L := by dsimp only [L]; omega
      omega
  have hwOff_le : wOff ≤ Nat.log 2 L + 2 := by
    dsimp only [wOff]; rw [bitWidth_eq]
    have := Nat.log_mono_right (b := 2) hb_le_L; omega
  have h2 : (2 ^ (2 * b) * b * b) * wOff ≤ 4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 2) := by
    have hp : 2 ^ (2 * b) ≤ 4 * 2 ^ (L / 4) := by
      calc 2 ^ (2 * b) ≤ 2 ^ (L / 4 + 2) := Nat.pow_le_pow_right (by omega) h2b_le
        _ = 4 * 2 ^ (L / 4) := by rw [pow_add]; ring
    have hbb : b * b ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hb_le_L hb_le_L
    have hprod : 2 ^ (2 * b) * b * b ≤ 4 * 2 ^ (L / 4) * L ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul hp hbb
    exact Nat.mul_le_mul hprod hwOff_le
  have hdiv_b : n / b ≤ 15 * n / L := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc n / b * L ≤ n / b * (15 * b) := Nat.mul_le_mul_left _ hL_le_15b
      _ = 15 * (n / b * b) := by ring
      _ ≤ 15 * n := Nat.mul_le_mul_left 15 (Nat.div_mul_le_self n b)
  have hkMini_le : 2 + kMini ≤ 2 * Nat.log 2 L + 4 := by
    dsimp only [kMini]
    have hlt : s < 2 ^ (2 * Nat.log 2 L + 2) := by
      have hLlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
      calc s ≤ L ^ 2 := hs_le_L2
        _ < (2 ^ (Nat.log 2 L + 1)) ^ 2 := Nat.pow_lt_pow_left hLlt (by omega)
        _ = 2 ^ (2 * Nat.log 2 L + 2) := by rw [← pow_mul]; congr 1; ring
    have hlog : Nat.log 2 s < 2 * Nat.log 2 L + 2 :=
      (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
    omega
  have hwMini_le : wMini ≤ 3 * Nat.log 2 L + 4 := by
    dsimp only [wMini]; rw [bitWidth_eq]
    have hlt : s * b < 2 ^ (3 * Nat.log 2 L + 3) := by
      have hLlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
      calc s * b ≤ L ^ 2 * L := Nat.mul_le_mul hs_le_L2 hb_le_L
        _ = L ^ 3 := by ring
        _ < (2 ^ (Nat.log 2 L + 1)) ^ 3 := Nat.pow_lt_pow_left hLlt (by omega)
        _ = 2 ^ (3 * Nat.log 2 L + 3) := by rw [← pow_mul]; congr 1; ring
    have hlog : Nat.log 2 (s * b) < 3 * Nat.log 2 L + 3 :=
      (Nat.log_lt_iff_lt_pow (by omega) (Nat.mul_pos hs_pos hb_pos).ne').mpr hlt
    omega
  have h3 : numBlocks * wMini + numBlocks * wMini + numBlocks * kMini * wMini ≤
      (15 * n / L + 1) * (2 * Nat.log 2 L + 4) * (3 * Nat.log 2 L + 4) := by
    have hfac : numBlocks * wMini + numBlocks * wMini + numBlocks * kMini * wMini =
        numBlocks * (2 + kMini) * wMini := by ring
    rw [hfac]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hkMini_le) hwMini_le
  have hns_le : numSupers ≤ 343 * n / L ^ 3 + 2 := by
    have h1' : numSupers ≤ (n / b) / s + 2 := by
      have hnb2 : numBlocks + s - 1 ≤ n / b + 2 * s := by
        have hle1 : numBlocks + s - 1 ≤ (n / b + 1) + s - 1 :=
          Nat.sub_le_sub_right (Nat.add_le_add_right hnb_le s) 1
        have heq1 : (n / b + 1) + s - 1 = n / b + s := by
          rw [Nat.add_right_comm, Nat.add_sub_cancel]
        exact hle1.trans (heq1.symm ▸ Nat.add_le_add_left (by omega : s ≤ 2 * s) (n / b))
      calc numSupers ≤ (n / b + 2 * s) / s := Nat.div_le_div_right hnb2
        _ = (n / b) / s + 2 := Nat.add_mul_div_right (n / b) 2 hs_pos
    have hdiv_bs : (n / b) / s ≤ 343 * n / L ^ 3 := by
      rw [Nat.div_div_eq_div_mul]
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc n / (b * s) * L ^ 3 ≤ n / (b * s) * (343 * (b * s)) :=
            Nat.mul_le_mul_left _ hL3_le_343bs
        _ = 343 * (n / (b * s) * (b * s)) := by ring
        _ ≤ 343 * n := Nat.mul_le_mul_left 343 (Nat.div_mul_le_self n (b * s))
    omega
  have hkSuper_le : kSuper ≤ L + 1 := by
    dsimp only [kSuper]
    have h1' : Nat.log 2 numSupers ≤ Nat.log 2 n := Nat.log_mono_right (hns_le_nb.trans hnb_le_n)
    have h2' : Nat.log 2 n ≤ L := le_max_right _ _
    omega
  have hwSuper_le : wSuper ≤ L + 2 := by
    dsimp only [wSuper]; rw [bitWidth_eq]
    have h2' : Nat.log 2 n ≤ L := le_max_right _ _
    omega
  have h4 : numSupers * kSuper * wSuper ≤ (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hns_le hkSuper_le) hwSuper_le
  omega

/-- Entry bit width of the `2 ^ (2 * D.b)`-entry MSB lookup table. -/
def rmqMsbWidth (D : RMQData) : ℕ := bitWidth (2 * D.b)

/-- `2 ^ (2 * D.b)`-entry MSB lookup table mapping `v < 2 ^ (2 * D.b)` to `Nat.log 2 v`. -/
def rmqMsbTable (D : RMQData) : List ℕ :=
  (List.range (2 ^ (2 * D.b))).map (Nat.log 2)

/-- Contiguous bit-packed representation of all Fischer–Heun tables plus `rmqMsbTable`. -/
def rmqPackedBits (D : RMQData) : List Bool :=
  encodeArray (2 * D.b) D.blockTraces ++
  encodeArray D.wOff D.fourRussians ++
  encodeArray D.wMini D.miniSuf ++
  encodeArray D.wMini D.miniPref ++
  encodeArray D.wMini D.miniST ++
  encodeArray D.wSuper D.superST ++
  encodeArray (rmqMsbWidth D) (rmqMsbTable D)

/-- Bit length of `rmqPackedBits (buildRMQData A)` equals `rmqBits + 2^(2b) * bitWidth (2b)`. -/
theorem length_rmqPackedBits (A : List ℕ) :
    (rmqPackedBits (buildRMQData A)).length =
      rmqBits (buildRMQData A) +
      2 ^ (2 * (buildRMQData A).b) * rmqMsbWidth (buildRMQData A) := by
  obtain ⟨hb, hnb, _, hns, hkm, hks, _, _, _, hbt, hfr, hms, hmp, hmst, hsst⟩ :=
    buildRMQData_dims_eq A
  dsimp only [rmqPackedBits, rmqBits, rmqMsbTable]
  simp only [List.length_append, length_encodeArray, List.length_map, List.length_range,
    hbt, hfr, hms, hmp, hmst, hsst, hb, hnb, hns, hkm, hks]

/-- Elementary exponential-beats-cube bound: `t ^ 3 ≤ 2 ^ t` for all `t ≥ 10`. -/
private lemma cube_le_two_pow {t : ℕ} (ht : 10 ≤ t) : t ^ 3 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 10 * k ≤ k * k := by nlinarith
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Explicit `2n + o(n)` bit-length bound for `rmqPackedBits (buildRMQData A)`. -/
theorem rmqPackedBits_le (A : List ℕ) (hn : 1 ≤ A.length) :
    let n := A.length
    let L := max 1 (Nat.log 2 n)
    (rmqPackedBits (buildRMQData A)).length ≤
      2 * n + 2 * L +
      8 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 3) +
      (15 * n / L + 1) * (2 * Nat.log 2 L + 4) * (3 * Nat.log 2 L + 4) +
      (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) := by
  dsimp only
  rw [length_rmqPackedBits]
  have hbase := rmqBits_le A hn
  set n := A.length
  set L := max 1 (Nat.log 2 n)
  set b := max 1 (Nat.log 2 n / 8)
  have hb_eq : (buildRMQData A).b = b := (buildRMQData_dims_eq A).1
  rw [hb_eq]
  have hL_pos : 1 ≤ L := le_max_left _ _
  have hb_le_L : b ≤ L := max_le hL_pos (le_trans (Nat.div_le_self _ _) (le_max_right _ _))
  have h2b_le : 2 * b ≤ L / 4 + 2 := by
    by_cases h8 : Nat.log 2 n < 8
    · have : b = 1 := by dsimp only [b]; omega
      omega
    · have : b = Nat.log 2 n / 8 := by dsimp only [b]; omega
      have : Nat.log 2 n = L := by dsimp only [L]; omega
      omega
  have hp : 2 ^ (2 * b) ≤ 4 * 2 ^ (L / 4) := by
    calc 2 ^ (2 * b) ≤ 2 ^ (L / 4 + 2) := Nat.pow_le_pow_right (by omega) h2b_le
      _ = 4 * 2 ^ (L / 4) := by rw [pow_add]; ring
  have hw_msb : rmqMsbWidth (buildRMQData A) ≤ Nat.log 2 L + 3 := by
    dsimp only [rmqMsbWidth]; rw [hb_eq, bitWidth_eq]
    have hlt : 2 * b < 2 ^ (Nat.log 2 L + 2) := by
      have hLlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
      calc 2 * b ≤ 2 * L := Nat.mul_le_mul_left 2 hb_le_L
        _ < 2 * 2 ^ (Nat.log 2 L + 1) := Nat.mul_lt_mul_of_pos_left hLlt (by omega)
        _ = 2 ^ (Nat.log 2 L + 2) := by rw [pow_succ]; ring
    have hlog : Nat.log 2 (2 * b) < Nat.log 2 L + 2 :=
      (Nat.log_lt_iff_lt_pow (by omega) (by dsimp only [b]; omega)).mpr hlt
    omega
  have hmsb_le : 2 ^ (2 * b) * rmqMsbWidth (buildRMQData A) ≤
      4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 3) := by
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    calc 2 ^ (2 * b) * rmqMsbWidth (buildRMQData A)
        ≤ (4 * 2 ^ (L / 4)) * (Nat.log 2 L + 3) := Nat.mul_le_mul hp hw_msb
      _ ≤ (4 * 2 ^ (L / 4) * L ^ 2) * (Nat.log 2 L + 3) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hL2)
  have hfr_le : 4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 2) ≤
      4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsum_fr : 4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 3) +
      4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 3) =
      8 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 3) := by ring
  have hbase' : rmqBits (buildRMQData A) ≤
      2 * n + 2 * L + 4 * 2 ^ (L / 4) * L ^ 2 * (Nat.log 2 L + 2) +
      (15 * n / L + 1) * (2 * Nat.log 2 L + 4) * (3 * Nat.log 2 L + 4) +
      (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) := hbase
  omega

/-- **Asymptotic `2n + o(n)` bit space for Lemma 10 (`lem_rmq_extra_isLittleO`)**:
for every sequence of arrays `A n` of length `n`, the extra space above `2n` bits is `o(n)`. -/
theorem lem_rmq_extra_isLittleO (A : ℕ → List ℕ) (hlen : ∀ n, (A n).length = n) :
    (fun n : ℕ ↦ ((rmqPackedBits (buildRMQData (A n))).length : ℝ) - 2 * (n : ℝ))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (10000 / ε)
  set T := max 20 K
  have hT20 : 20 ≤ T := le_max_left _ _
  have hKT : K ≤ T := le_max_right _ _
  -- Require `n ≥ 2 ^ (2 ^ T)` so `L = Nat.log 2 n ≥ 2 ^ T` and `Nat.log 2 L ≥ T ≥ 20`.
  filter_upwards [eventually_ge_atTop (2 ^ (2 ^ T))] with n hn
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hL_ge : 2 ^ T ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have hL_eq : max 1 (Nat.log 2 n) = Nat.log 2 n :=
    max_eq_right (le_trans Nat.one_le_two_pow hL_ge)
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  have ht_ge : T ≤ t := by
    have h1 := Nat.log_mono_right (b := 2) hL_ge
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have ht10 : 10 ≤ t := by omega
  have ht20 : 20 ≤ t := by omega
  have hL_ge_100 : 100 ≤ L := by
    have : 2 ^ 20 ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) hT20
    omega
  have h2L_le_n : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2t_le_L : 2 ^ t ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hpack := rmqPackedBits_le (A n) (by rw [hlen n]; exact hn1)
  dsimp only at hpack
  rw [hlen n, hL_eq] at hpack
  have hpack' : (rmqPackedBits (buildRMQData (A n))).length ≤
      2 * n + 2 * L + 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) +
      (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) +
      (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) := hpack
  -- Lower bound `2n ≤ length` from `blockTraces` alone (`numBlocks * (2b) ≥ 2n` — actually even
  -- simpler, show `0 ≤ (length : ℝ) - 2n` or bound `|length - 2n|`!).
  have hlen_ge : 2 * n ≤ (rmqPackedBits (buildRMQData (A n))).length := by
    rw [length_rmqPackedBits]
    dsimp only [rmqBits]
    have hdims := buildRMQData_dims_eq (A n)
    rw [hdims.1, hdims.2.1, hlen n]
    set b := max 1 (Nat.log 2 n / 8)
    have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hnb_b : n ≤ ((n + b - 1) / b) * b := by
      have hdiv := Nat.div_add_mod (n + b - 1) b
      have hmod : (n + b - 1) % b < b := Nat.mod_lt _ hb_pos
      rw [Nat.mul_comm] at hdiv
      omega
    have : 2 * n ≤ ((n + b - 1) / b) * (2 * b) := by linarith
    omega
  -- Now bound each of the 4 overhead terms by `n / T` (times a small constant).
  -- Term 1: `2 * L ≤ 2 * n / T` (since `L * T ≤ L ^ 2 ≤ 2 ^ L ≤ n`).
  have hL3_le_2L : L ^ 3 ≤ 2 ^ L := cube_le_two_pow (by omega)
  have hT_le_2T : T ≤ 2 ^ T := Nat.le_of_lt Nat.lt_two_pow_self
  have ht_le_L : T ≤ L := le_trans hT_le_2T hL_ge
  have hterm1 : 2 * L * T ≤ 2 * n := by
    have hLT : L * T ≤ L ^ 3 := by
      calc L * T ≤ L * L := Nat.mul_le_mul_left L ht_le_L
        _ ≤ L * (L * L) := Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right L (by omega))
        _ = L ^ 3 := by ring
    calc 2 * L * T = 2 * (L * T) := by ring
      _ ≤ 2 * L ^ 3 := Nat.mul_le_mul_left 2 hLT
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 hL3_le_2L
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 h2L_le_n
  -- Term 2: `8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) * T ≤ 128 * n`.
  have hterm2 : 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) * T ≤ 128 * n := by
    have hL2_pos : 10 ≤ L / 2 := by omega
    have hcube := cube_le_two_pow hL2_pos
    have hL3_bound : L ^ 3 ≤ 16 * 2 ^ (L / 2) := by
      have h1 : L ≤ 2 * (L / 2) + 1 := by omega
      have h2 : L ^ 3 ≤ (2 * (L / 2) + 1) ^ 3 := Nat.pow_le_pow_left h1 3
      have h3 : (2 * (L / 2) + 1) ^ 3 ≤ 16 * (L / 2) ^ 3 := by
        set m := L / 2
        have hsq : (2 * m + 1) ^ 2 ≤ 5 * m ^ 2 := by nlinarith
        have h3' : (2 * m + 1) ^ 3 ≤ (5 * m ^ 2) * (3 * m) := by
          rw [pow_succ]; exact Nat.mul_le_mul hsq (by omega)
        calc (2 * m + 1) ^ 3 ≤ (5 * m ^ 2) * (3 * m) := h3'
          _ = 15 * m ^ 3 := by ring
          _ ≤ 16 * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
      exact h2.trans (h3.trans (Nat.mul_le_mul_left 16 hcube))
    have htL : t + 3 ≤ L := by
      have h1 : 4 * t ≤ t ^ 3 := by
        have hsq : 4 ≤ t * t := by nlinarith
        calc 4 * t ≤ (t * t) * t := Nat.mul_le_mul_right t hsq
          _ = t ^ 3 := by ring
      have h2 : t ^ 3 ≤ 2 ^ t := cube_le_two_pow ht10
      omega
    have hT_pow : T ≤ 2 ^ (L / 4) := by
      have hT_le_L4 : T ≤ L / 4 := by
        have h1 : 4 * T ≤ T ^ 3 := by
          have hsq : 4 ≤ T * T := by nlinarith
          calc 4 * T ≤ (T * T) * T := Nat.mul_le_mul_right T hsq
            _ = T ^ 3 := by ring
        have h2 : T ^ 3 ≤ 2 ^ T := cube_le_two_pow (by omega : 10 ≤ T)
        omega
      exact hT_le_L4.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    have hpow_sum : 2 ^ (L / 4) * 2 ^ (L / 2) * 2 ^ (L / 4) ≤ 2 ^ L := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) * T
        ≤ 8 * 2 ^ (L / 4) * L ^ 2 * L * 2 ^ (L / 4) := by
          apply Nat.mul_le_mul _ hT_pow
          exact Nat.mul_le_mul_left _ htL
      _ = 8 * (2 ^ (L / 4) * 2 ^ (L / 4)) * L ^ 3 := by ring
      _ ≤ 8 * (2 ^ (L / 4) * 2 ^ (L / 4)) * (16 * 2 ^ (L / 2)) :=
          Nat.mul_le_mul_left _ hL3_bound
      _ = 128 * (2 ^ (L / 4) * 2 ^ (L / 2) * 2 ^ (L / 4)) := by ring
      _ ≤ 128 * 2 ^ L := Nat.mul_le_mul_left 128 hpow_sum
      _ ≤ 128 * n := Nat.mul_le_mul_left 128 h2L_le_n
  -- Term 3: `(15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) * T ≤ 320 * n`.
  have hterm3 : (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) * T ≤ 320 * n := by
    have hcube_t : t ^ 3 ≤ 2 ^ t := cube_le_two_pow ht10
    have hprod_t : (2 * t + 4) * (3 * t + 4) * T ≤ 16 * L := by
      have h1 : (2 * t + 4) * (3 * t + 4) ≤ 16 * t ^ 2 := by nlinarith
      have h2 : (2 * t + 4) * (3 * t + 4) * T ≤ (16 * t ^ 2) * t :=
        Nat.mul_le_mul h1 ht_ge
      have h3 : 16 * t ^ 2 * t = 16 * t ^ 3 := by ring
      calc (2 * t + 4) * (3 * t + 4) * T ≤ 16 * t ^ 3 := by omega
        _ ≤ 16 * 2 ^ t := Nat.mul_le_mul_left 16 hcube_t
        _ ≤ 16 * L := Nat.mul_le_mul_left 16 h2t_le_L
    have hL_le_n : L ≤ n := (Nat.le_of_lt Nat.lt_two_pow_self).trans h2L_le_n
    calc (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) * T
        = (15 * n / L + 1) * ((2 * t + 4) * (3 * t + 4) * T) := by ring
      _ ≤ (15 * n / L + 1) * (16 * L) := Nat.mul_le_mul_left _ hprod_t
      _ = 16 * ((15 * n / L) * L) + 16 * L := by ring
      _ ≤ 16 * (15 * n) + 16 * n := Nat.add_le_add
          (Nat.mul_le_mul_left 16 (Nat.div_mul_le_self (15 * n) L))
          (Nat.mul_le_mul_left 16 hL_le_n)
      _ ≤ 320 * n := by omega
  -- Term 4: `(343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) * T ≤ 700 * n`.
  have hterm4 : (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) * T ≤ 1400 * n := by
    have hL12 : (L + 1) * (L + 2) ≤ 2 * L ^ 2 := by nlinarith
    have hT_le_L : T ≤ L := hT_le_2T.trans hL_ge
    have hprod_L : (L + 1) * (L + 2) * T ≤ 2 * L ^ 3 := by
      calc (L + 1) * (L + 2) * T ≤ (2 * L ^ 2) * L := Nat.mul_le_mul hL12 hT_le_L
        _ = 2 * L ^ 3 := by ring
    calc (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) * T
        = (343 * n / L ^ 3 + 2) * ((L + 1) * (L + 2) * T) := by ring
      _ ≤ (343 * n / L ^ 3 + 2) * (2 * L ^ 3) := Nat.mul_le_mul_left _ hprod_L
      _ = 2 * ((343 * n / L ^ 3) * L ^ 3) + 4 * L ^ 3 := by ring
      _ ≤ 2 * (343 * n) + 4 * n := Nat.add_le_add
          (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (343 * n) (L ^ 3)))
          (Nat.mul_le_mul_left 4 (hL3_le_2L.trans h2L_le_n))
      _ ≤ 1400 * n := by omega
  -- Combine all 4 terms: `((length - 2n) * T) ≤ 2000 * n`.
  have htot_nat : ((rmqPackedBits (buildRMQData (A n))).length - 2 * n) * T ≤ 2000 * n := by
    have hsub : (rmqPackedBits (buildRMQData (A n))).length - 2 * n ≤
        2 * L + 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) +
        (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) +
        (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) := by omega
    calc ((rmqPackedBits (buildRMQData (A n))).length - 2 * n) * T
        ≤ (2 * L + 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) +
            (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) +
            (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2)) * T := Nat.mul_le_mul_right T hsub
      _ = 2 * L * T + 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) * T +
            (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) * T +
            (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) * T := by ring
      _ ≤ 2 * n + 128 * n + 320 * n + 1400 * n := by omega
      _ ≤ 2000 * n := by omega
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  have hnonneg : (0 : ℝ) ≤ ((rmqPackedBits (buildRMQData (A n))).length : ℝ) - 2 * (n : ℝ) := by
    have : (2 * n : ℝ) ≤ ((rmqPackedBits (buildRMQData (A n))).length : ℝ) := by
      exact_mod_cast hlen_ge
    linarith
  rw [abs_of_nonneg hnonneg]
  have htot_real : (((rmqPackedBits (buildRMQData (A n))).length : ℝ) - 2 * (n : ℝ)) * (T : ℝ) ≤
      2000 * (n : ℝ) := by
    have hcast : (((rmqPackedBits (buildRMQData (A n))).length - 2 * n : ℕ) : ℝ) * (T : ℝ) ≤
        2000 * (n : ℝ) := by exact_mod_cast htot_nat
    rw [Nat.cast_sub hlen_ge, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have h10000 : (10000 : ℝ) / ε < (T : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hKT)
  have h2000 : (2000 : ℝ) ≤ ε * (T : ℝ) := by
    have := (div_lt_iff₀ hε).mp h10000
    linarith
  have hfin : (((rmqPackedBits (buildRMQData (A n))).length : ℝ) - 2 * (n : ℝ)) * (T : ℝ) ≤
      (ε * (n : ℝ)) * (T : ℝ) := by
    calc (((rmqPackedBits (buildRMQData (A n))).length : ℝ) - 2 * (n : ℝ)) * (T : ℝ)
        ≤ 2000 * (n : ℝ) := htot_real
      _ ≤ (ε * (T : ℝ)) * (n : ℝ) := by
          exact mul_le_mul_of_nonneg_right h2000 (by positivity)
      _ = (ε * (n : ℝ)) * (T : ℝ) := by ring
  exact le_of_mul_le_mul_right hfin hT_pos

/-! ### RMQ-Based Interval Intersection Reporting (Lemma 10) -/

/-- Recursive RMQ-based interval intersection reporting on `[lo, hi]`, returning
`(reportedIndices, numRmqCalls)`. Each node performs 1 RMQ call and recurses only when
`R[m] ≥ s`, visiting at most `2 * |Q| + 1` nodes in total. -/
def intervalReportRec (R : List ℕ) (s lo hi : ℕ) : List ℕ × ℕ :=
  if h : lo ≤ hi then
    let m := leftmostArgmax R lo hi
    if s ≤ R.getD m 0 then
      have hm1 : lo ≤ m := (leftmostArgmax_spec R h).1
      have hm2 : m ≤ hi := (leftmostArgmax_spec R h).2.1
      let pL := if hL : lo < m then intervalReportRec R s lo (m - 1) else ([], 0)
      let pR := if hR : m < hi then intervalReportRec R s (m + 1) hi else ([], 0)
      (m :: (pL.1 ++ pR.1), 1 + pL.2 + pR.2)
    else
      ([], 1)
  else
    ([], 0)
termination_by hi + 1 - lo

/-- Specification of `intervalReportRec`: exact duplicate-free reporting of
`{k ∈ [lo, hi] | s ≤ R[k]}` in at most `2 * |Q| + 1` RMQ calls. -/
theorem intervalReportRec_spec (R : List ℕ) (s lo hi : ℕ) :
    let res := intervalReportRec R s lo hi
    res.1.Nodup ∧
    (∀ k, k ∈ res.1 ↔ lo ≤ k ∧ k ≤ hi ∧ s ≤ R.getD k 0) ∧
    res.2 ≤ 2 * ((Finset.Icc lo hi).filter fun k ↦ s ≤ R.getD k 0).card + 1 := by
  induction hwidth : hi + 1 - lo using Nat.strong_induction_on generalizing lo hi with
  | ind w ih =>
    unfold intervalReportRec
    by_cases h : lo ≤ hi
    · simp only [h, ↓reduceDIte]
      set m := leftmostArgmax R lo hi
      obtain ⟨hm1, hm2, hmax, _⟩ := leftmostArgmax_spec R h
      by_cases hs : s ≤ R.getD m 0
      · simp only [hs, ↓reduceIte]
        set pL := if hL : lo < m then intervalReportRec R s lo (m - 1) else ([], 0)
        set pR := if hR : m < hi then intervalReportRec R s (m + 1) hi else ([], 0)
        have hpL : pL.1.Nodup ∧
            (∀ k, k ∈ pL.1 ↔ lo ≤ k ∧ k < m ∧ s ≤ R.getD k 0) ∧
            pL.2 ≤ 2 * ((Finset.Ico lo m).filter fun k ↦ s ≤ R.getD k 0).card + 1 := by
          dsimp only [pL]
          by_cases hL : lo < m
          · simp only [hL, ↓reduceDIte]
            have hrec := ih ((m - 1) + 1 - lo) (by omega) lo (m - 1) rfl
            refine ⟨hrec.1, fun k ↦ ?_, ?_⟩
            · rw [hrec.2.1]; constructor <;> intro hk <;> omega
            · have heq : Finset.Icc lo (m - 1) = Finset.Ico lo m := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
              rw [← heq]; exact hrec.2.2
          · simp only [hL, ↓reduceDIte]
            refine ⟨List.nodup_nil, fun k ↦ by simp; omega, by omega⟩
        have hpR : pR.1.Nodup ∧
            (∀ k, k ∈ pR.1 ↔ m < k ∧ k ≤ hi ∧ s ≤ R.getD k 0) ∧
            pR.2 ≤ 2 * ((Finset.Ioc m hi).filter fun k ↦ s ≤ R.getD k 0).card + 1 := by
          dsimp only [pR]
          by_cases hR : m < hi
          · simp only [hR, ↓reduceDIte]
            have hrec := ih (hi + 1 - (m + 1)) (by omega) (m + 1) hi rfl
            refine ⟨hrec.1, fun k ↦ ?_, ?_⟩
            · rw [hrec.2.1]; constructor <;> intro hk <;> omega
            · have heq : Finset.Icc (m + 1) hi = Finset.Ioc m hi := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
              rw [← heq]; exact hrec.2.2
          · simp only [hR, ↓reduceDIte]
            refine ⟨List.nodup_nil, fun k ↦ by simp; omega, by omega⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_cons, List.nodup_append]
          refine ⟨?_, hpL.1, hpR.1, fun a ha b hb hab ↦ ?_⟩
          · intro hmem
            rw [List.mem_append] at hmem
            rcases hmem with hmem | hmem
            · have := (hpL.2.1 m).mp hmem; omega
            · have := (hpR.2.1 m).mp hmem; omega
          · subst hab
            have h1 := (hpL.2.1 a).mp ha
            have h2 := (hpR.2.1 a).mp hb
            omega
        · intro k
          simp only [List.mem_cons, List.mem_append, hpL.2.1, hpR.2.1]
          constructor
          · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
            · exact ⟨hm1, hm2, hs⟩
            · exact ⟨h1, by omega, h3⟩
            · exact ⟨by omega, h2, h3⟩
          · rintro ⟨hk1, hk2, hks⟩
            rcases lt_trichotomy k m with hlt | rfl | hgt
            · exact Or.inr (Or.inl ⟨hk1, hlt, hks⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hgt, hk2, hks⟩)
        · -- Disjoint decomposition of `Q` into `{m} ∪ Q_L ∪ Q_R`.
          set Q := (Finset.Icc lo hi).filter fun k ↦ s ≤ R.getD k 0
          set QL := (Finset.Ico lo m).filter fun k ↦ s ≤ R.getD k 0
          set QR := (Finset.Ioc m hi).filter fun k ↦ s ≤ R.getD k 0
          have hcard : Q.card = 1 + QL.card + QR.card := by
            have hU : Q = insert m (QL ∪ QR) := by
              ext k
              simp only [Q, QL, QR, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
                Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc]
              constructor
              · rintro ⟨⟨hk1, hk2⟩, hks⟩
                rcases lt_trichotomy k m with hlt | rfl | hgt
                · exact Or.inr (Or.inl ⟨⟨hk1, hlt⟩, hks⟩)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨⟨hgt, hk2⟩, hks⟩)
              · rintro (rfl | ⟨⟨hk1, hk2⟩, hks⟩ | ⟨⟨hk1, hk2⟩, hks⟩)
                · exact ⟨⟨hm1, hm2⟩, hs⟩
                · exact ⟨⟨hk1, by omega⟩, hks⟩
                · exact ⟨⟨by omega, hk2⟩, hks⟩
            have hnotmem : m ∉ QL ∪ QR := by
              simp only [QL, QR, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
                Finset.mem_Ioc]
              omega
            have hdisj : Disjoint QL QR := by
              rw [Finset.disjoint_left]
              intro k hkL hkR
              simp only [QL, QR, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hkL hkR
              omega
            rw [hU, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj]
            omega
          have hL_bound : pL.2 ≤ 2 * QL.card + 1 := hpL.2.2
          have hR_bound : pR.2 ≤ 2 * QR.card + 1 := hpR.2.2
          -- `1 + pL.2 + pR.2 ≤ 2 * (1 + QL.card + QR.card) + 1`.
          omega
      · simp only [hs, ↓reduceIte]
        refine ⟨List.nodup_nil, ?_, by omega⟩
        intro k
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hk1 hk2 hks
        have : R.getD k 0 ≤ R.getD m 0 := hmax k hk1 hk2
        omega
    · simp only [h, ↓reduceDIte]
      refine ⟨List.nodup_nil, fun k ↦ by simp; omega, by omega⟩

/-- Top-level Lemma 10 interval intersection reporting over prefix `[0, c)`: reports all `k < c`
with `R[k] ≥ s` with no duplicates, using at most `2 * |Q| + 1` RMQ & base evaluations. -/
def intervalReport (R : List ℕ) (c s : ℕ) : List ℕ × ℕ :=
  if c = 0 then ([], 0) else intervalReportRec R s 0 (c - 1)

/-- Exactness and `≤ 2 * |Q| + 1` call bound for `intervalReport` (Lemma 10). -/
theorem intervalReport_spec (R : List ℕ) (c s : ℕ) :
    let res := intervalReport R c s
    res.1.Nodup ∧
    (∀ k, k ∈ res.1 ↔ k < c ∧ s ≤ R.getD k 0) ∧
    res.2 ≤ 2 * ((Finset.range c).filter fun k ↦ s ≤ R.getD k 0).card + 1 := by
  dsimp only [intervalReport]
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [hc, ↓reduceIte]
    have h := intervalReportRec_spec R s 0 (c - 1)
    refine ⟨h.1, fun k ↦ ?_, ?_⟩
    · rw [h.2.1]; constructor <;> intro hk <;> omega
    · have heq : Finset.Icc 0 (c - 1) = Finset.range c := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [← heq]; exact h.2.2

/-- **Word-RAM `O(1)` MSB chunking identity**: shifting right by `2 * b` bits reduces `Nat.log 2`
by `2 * b` while keeping the value `≥ 1`, terminating in at most `7` iterations for `x ≤ n`. -/
theorem nat_log2_div_two_pow {x k : ℕ} (hx : 2 ^ k ≤ x) :
    Nat.log 2 x = k + Nat.log 2 (x / 2 ^ k) := by
  have hk_le : k ≤ Nat.log 2 x := (Nat.le_log_iff_pow_le (by omega) (by
    have := Nat.one_le_two_pow (n := k); omega)).mpr hx
  have hdiv : Nat.log 2 (x / 2 ^ k) = Nat.log 2 x - k := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hx2 : 2 ^ k ≤ x / 2 := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr; linarith
      have hx_ne : x ≠ 0 := by have := Nat.one_le_two_pow (n := k + 1); omega
      have hx2_le : 2 ≤ x := by
        have : 2 ≤ 2 ^ (k + 1) := by
          have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
        omega
      have h1 : x / (2 * 2 ^ k) = (x / 2) / 2 ^ k := (Nat.div_div_eq_div_mul x 2 (2 ^ k)).symm
      rw [hpow, h1, ih hx2 (by rw [Nat.log_div_base]; omega), Nat.log_div_base]
      omega
  omega

/-- Number of `w`-bit words occupied by a packed `RMQData` (16-word header + packed bits). -/
@[expose] def rmqWords (w : ℕ) (A : List ℕ) : ℕ :=
  16 + wordCount w (rmqPackedBits (buildRMQData A)).length

/-- Formula for `rmqWords`. -/
theorem rmqWords_eq (w : ℕ) (A : List ℕ) :
    rmqWords w A = 16 + wordCount w (rmqPackedBits (buildRMQData A)).length := rfl

/-- Bit offset of the Four-Russians table inside `rmqPackedBits D`. -/
def rmqOffFR (D : RMQData) : ℕ := D.numBlocks * (2 * D.b)
/-- Bit offset of `miniSuf` inside `rmqPackedBits D`. -/
def rmqOffSuf (D : RMQData) : ℕ := rmqOffFR D + 2 ^ (2 * D.b) * D.b * D.b * D.wOff
/-- Bit offset of `miniPref` inside `rmqPackedBits D`. -/
def rmqOffPref (D : RMQData) : ℕ := rmqOffSuf D + D.numBlocks * D.wMini
/-- Bit offset of `miniST` inside `rmqPackedBits D`. -/
def rmqOffMiniST (D : RMQData) : ℕ := rmqOffPref D + D.numBlocks * D.wMini
/-- Bit offset of `superST` inside `rmqPackedBits D`. -/
def rmqOffSuperST (D : RMQData) : ℕ := rmqOffMiniST D + D.numBlocks * D.kMini * D.wMini
/-- Bit offset of the MSB lookup table inside `rmqPackedBits D`. -/
def rmqOffMsb (D : RMQData) : ℕ := rmqOffSuperST D + D.numSupers * D.kSuper * D.wSuper

/-- Memory layout predicate stating that `buildRMQData A` is bit-packed at word address `addr`. -/
def RMQAt (addr w : ℕ) (A : List ℕ) (mem : ℕ → ℕ) : Prop :=
  let D := buildRMQData A
  mem (addr + 0) = D.b ∧
  mem (addr + 1) = D.s ∧
  mem (addr + 2) = D.kMini ∧
  mem (addr + 3) = D.kSuper ∧
  mem (addr + 4) = 2 * D.b ∧
  mem (addr + 5) = D.wOff ∧
  mem (addr + 6) = D.wMini ∧
  mem (addr + 7) = D.wSuper ∧
  mem (addr + 8) = rmqOffFR D ∧
  mem (addr + 9) = rmqOffSuf D ∧
  mem (addr + 10) = rmqOffPref D ∧
  mem (addr + 11) = rmqOffMiniST D ∧
  mem (addr + 12) = rmqOffSuperST D ∧
  mem (addr + 13) = rmqOffMsb D ∧
  mem (addr + 14) = rmqMsbWidth D ∧
  mem (addr + 15) = 2 ^ (2 * D.b) ∧
  BitsAt (addr + 16) w (rmqPackedBits D) mem

/-- Explicit memory packer placing `buildRMQData A` into `[addr, addr + rmqWords w A)` without
modifying any word outside that interval. -/
def packRMQMem (addr w : ℕ) (A : List ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let D := buildRMQData A
  let memBits := packBitsMem (addr + 16) w (rmqPackedBits D) mem
  fun a ↦
    if a = addr + 0 then D.b
    else if a = addr + 1 then D.s
    else if a = addr + 2 then D.kMini
    else if a = addr + 3 then D.kSuper
    else if a = addr + 4 then 2 * D.b
    else if a = addr + 5 then D.wOff
    else if a = addr + 6 then D.wMini
    else if a = addr + 7 then D.wSuper
    else if a = addr + 8 then rmqOffFR D
    else if a = addr + 9 then rmqOffSuf D
    else if a = addr + 10 then rmqOffPref D
    else if a = addr + 11 then rmqOffMiniST D
    else if a = addr + 12 then rmqOffSuperST D
    else if a = addr + 13 then rmqOffMsb D
    else if a = addr + 14 then rmqMsbWidth D
    else if a = addr + 15 then 2 ^ (2 * D.b)
    else memBits a

/-- `packRMQMem` establishes `RMQAt`. -/
theorem packRMQMem_spec {addr w : ℕ} (A : List ℕ) (mem : ℕ → ℕ) :
    RMQAt addr w A (packRMQMem addr w A mem) := by
  dsimp only [RMQAt, packRMQMem]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
  rw [bitsAt_iff]
  intro j hj
  have hneq : ∀ k < 16, addr + 16 + j ≠ addr + k := by intro k hk; omega
  simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
    hneq 4 (by omega), hneq 5 (by omega), hneq 6 (by omega), hneq 7 (by omega),
    hneq 8 (by omega), hneq 9 (by omega), hneq 10 (by omega), hneq 11 (by omega),
    hneq 12 (by omega), hneq 13 (by omega), hneq 14 (by omega), hneq 15 (by omega),
    ↓reduceIte]
  exact (bitsAt_iff.mp (bitsAt_packBitsMem (addr + 16) w (rmqPackedBits (buildRMQData A)) mem)) j hj

/-- `RMQAt` depends only on words in `[addr, addr + rmqWords w A)`. -/
theorem rmqAt_of_eq_on {addr w : ℕ} {A : List ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : RMQAt addr w A mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + rmqWords w A → mem₂ a = mem₁ a) :
    RMQAt addr w A mem₂ := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, mB⟩ := h
  have hrw : rmqWords w A = 16 + wordCount w (rmqPackedBits (buildRMQData A)).length := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · rw [heq _ (by omega) (by omega)]; exact m4
  · rw [heq _ (by omega) (by omega)]; exact m5
  · rw [heq _ (by omega) (by omega)]; exact m6
  · rw [heq _ (by omega) (by omega)]; exact m7
  · rw [heq _ (by omega) (by omega)]; exact m8
  · rw [heq _ (by omega) (by omega)]; exact m9
  · rw [heq _ (by omega) (by omega)]; exact m10
  · rw [heq _ (by omega) (by omega)]; exact m11
  · rw [heq _ (by omega) (by omega)]; exact m12
  · rw [heq _ (by omega) (by omega)]; exact m13
  · rw [heq _ (by omega) (by omega)]; exact m14
  · rw [heq _ (by omega) (by omega)]; exact m15
  · rw [bitsAt_iff] at mB ⊢; intro q hq; rw [heq _ (by omega) (by omega)]; exact mB q hq

/-- `packRMQMem` leaves every word outside `[addr, addr + rmqWords w A)` untouched. -/
theorem packRMQMem_eq_of_outside {addr w a : ℕ} (A : List ℕ) (mem : ℕ → ℕ)
    (hout : a < addr ∨ addr + rmqWords w A ≤ a) :
    packRMQMem addr w A mem a = mem a := by
  dsimp only [packRMQMem, rmqWords] at hout ⊢
  have hneq : ∀ k < 16, a ≠ addr + k := by intro k hk; omega
  simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
    hneq 4 (by omega), hneq 5 (by omega), hneq 6 (by omega), hneq 7 (by omega),
    hneq 8 (by omega), hneq 9 (by omega), hneq 10 (by omega), hneq 11 (by omega),
    hneq 12 (by omega), hneq 13 (by omega), hneq 14 (by omega), hneq 15 (by omega),
    ↓reduceIte]
  exact packBitsMem_eq_of_outside _ mem (by omega)

end Papers.arxiv_2311_02427
