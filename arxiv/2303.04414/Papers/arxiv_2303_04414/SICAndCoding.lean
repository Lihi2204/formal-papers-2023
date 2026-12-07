/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malong Ke, Zhen Gao, Mingyu Zhou, Dezhi
   Zheng, Derrick Wing Kwan Ng, H. Vincent Poor, "Next-Generation URLLC with Massive Devices: A
   Unified Semi-Blind Detection Framework for Sourced and Unsourced Random Access",
   arXiv:2303.04414 (v2), https://arxiv.org/abs/2303.04414. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_04414.SystemModel

/-!
# CRC Coding, SIC Residual Decomposition, Ambiguity Elimination, and Performance Metrics

Formalization of the cyclic redundancy check (CRC) encoding and syndrome checking, successive
interference cancellation (SIC) residual signal decomposition, scalar-pilot phase elimination and
sourced permutation recovery, and payload-efficiency / AER / PUPE evaluation metrics from
Sections V and VIII of arXiv:2303.04414v2 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_04414.crcPolyRemainder`, `Papers.arxiv_2303_04414.crcEncodePoly`,
  `Papers.arxiv_2303_04414.natDegree_crcPolyRemainder_lt`,
  `Papers.arxiv_2303_04414.crcEncodePoly_dvd`,
  `Papers.arxiv_2303_04414.polyToCodeword_crcEncode_mem_cyclicCode`,
  `Papers.arxiv_2303_04414.crcCheckPasses`,
  `Papers.arxiv_2303_04414.crcCheckPasses_iff_mem_cyclicCode`,
  `Papers.arxiv_2303_04414.crcCheckPasses_add_error_iff`.
* `Papers.arxiv_2303_04414.dec2binBits`, `Papers.arxiv_2303_04414.bi2decBits`,
  `Papers.arxiv_2303_04414.bi2decBits_dec2binBits`,
  `Papers.arxiv_2303_04414.sourcedPacketBits`, `Papers.arxiv_2303_04414.unsourcedPacketBits`,
  `Papers.arxiv_2303_04414.sourced_id_crc_recovery`,
  `Papers.arxiv_2303_04414.unsourced_packet_crc_passes`,
  `Papers.arxiv_2303_04414.RAMode`, `Papers.arxiv_2303_04414.modeIndicatorBit`,
  `Papers.arxiv_2303_04414.prependModeIndicator_roundtrip`.
* `Papers.arxiv_2303_04414.sic_residual_exact`,
  `Papers.arxiv_2303_04414.activeSubCols_mul_activeSubRows_union`,
  `Papers.arxiv_2303_04414.sic_residual_activeSub`,
  `Papers.arxiv_2303_04414.disproof_eq_estErr`.
* `Papers.arxiv_2303_04414.pilotPhaseDiag`,
  `Papers.arxiv_2303_04414.phaseCorrection_cancels_phase`,
  `Papers.arxiv_2303_04414.sourced_permutation_recovery`,
  `Papers.arxiv_2303_04414.pskSymbol_injective`,
  `Papers.arxiv_2303_04414.pskDemodulate`,
  `Papers.arxiv_2303_04414.pskDemodulate_pskSymbol`.
* `Papers.arxiv_2303_04414.refSymbolLength`, `Papers.arxiv_2303_04414.payloadEfficiencySBD`,
  `Papers.arxiv_2303_04414.payloadEfficiencySBD_le_logb`,
  `Papers.arxiv_2303_04414.payloadEfficiencySBD_le_one`,
  `Papers.arxiv_2303_04414.aerMetric`, `Papers.arxiv_2303_04414.aerMetric_nonneg_le_one`,
  `Papers.arxiv_2303_04414.paperPupeMetric`, `Papers.arxiv_2303_04414.truePupeMetric`,
  `Papers.arxiv_2303_04414.paperPupe_eq_one_sub_truePupe`,
  `Papers.arxiv_2303_04414.disproof_eq_metricURA`.

## Source correspondence

- `Sec_txDesign` (`Step 1`–`Step 2`), `Eq_crcCodeSourced`, `Eq_crcCodeUnsourced`,
  `Algorithm 2` line 17, `Eq_crc`, `Eq_crc2`, `Eq_sigRes`, `Eq_estErr`, `Step_phaseCorrect`,
  `Step_estUpdate1`–`Step_estUpdate2`, `Section VI-B`, `Eq_lenRef`, `Eq_AER`, `Eq_PE_`,
  `Eq_PE2`, and `Eq_metricURA` in `manuscript.tex` (arXiv:2303.04414v2).

## Formalization Notes

- In `Eq_estErr`, the paper writes only `(H_0 - Hhat_0) * (X_0 - Xhat_0)` for the residual
  estimation error `N̂`, omitting the linear cross-terms `(H_0 - Hhat_0) * Xhat_0` and
  `Hhat_0 * (X_0 - Xhat_0)` (`sic_residual_exact` and `disproof_eq_estErr`).
- In `Eq_metricURA`, the paper writes `(K_a - |M \ M̂|) / K_a`, which equals `1 - PUPE`
  rather than the stated missed-message fraction `|M \ M̂| / K_a` (`paperPupe_eq_one_sub_truePupe`
  and `disproof_eq_metricURA`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2303_04414

/-! ### CRC Polynomial Encoding and Syndrome Checking -/

section CRCCoding

/-- Local primality instance for `2` supplying `Field (ZMod 2)`. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma poly_add_self_zmod2 (q : Polynomial (ZMod 2)) : q + q = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc q + q = Polynomial.C (2 : ZMod 2) * q := by
        rw [← two_mul, map_ofNat]
    _ = 0 := by rw [h2, map_zero, zero_mul]

/-- Binary CRC parity remainder `f([m; 0_{B_c × 1}] ÷ p)` computed as
`(m * X ^ p.natDegree) % p` over `ZMod 2` (`Eq_crcCodeSourced`, `Eq_crcCodeUnsourced`). -/
def crcPolyRemainder (m p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  (m * Polynomial.X ^ p.natDegree) % p

/-- Defining equation for `crcPolyRemainder`. -/
theorem crcPolyRemainder_def (m p : Polynomial (ZMod 2)) :
    crcPolyRemainder m p = (m * Polynomial.X ^ p.natDegree) % p := (rfl)

/-- Systematic CRC-encoded message polynomial `m * X ^ p.natDegree + crcPolyRemainder m p` over
`ZMod 2`, representing `[m; b^c]` (`Eq_crcCodeSourced`, `Eq_crcCodeUnsourced`). -/
def crcEncodePoly (m p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  m * Polynomial.X ^ p.natDegree + crcPolyRemainder m p

/-- Defining equation for `crcEncodePoly`. -/
theorem crcEncodePoly_def (m p : Polynomial (ZMod 2)) :
    crcEncodePoly m p = m * Polynomial.X ^ p.natDegree + crcPolyRemainder m p := (rfl)

/-- For any nonzero-degree generator polynomial `p`, `crcPolyRemainder m p` has degree strictly
less than `p.natDegree` (fits in `B_c = p.natDegree` CRC bits). -/
theorem natDegree_crcPolyRemainder_lt (m : Polynomial (ZMod 2)) {p : Polynomial (ZMod 2)}
    (hp : 0 < p.natDegree) : (crcPolyRemainder m p).natDegree < p.natDegree := by
  rw [crcPolyRemainder_def]
  exact Polynomial.natDegree_mod_lt (m * Polynomial.X ^ p.natDegree) hp.ne'

/-- Every systematic CRC codeword polynomial `crcEncodePoly m p` over `ZMod 2` is divisible by the
generator polynomial `p`. -/
theorem crcEncodePoly_dvd (m p : Polynomial (ZMod 2)) : p ∣ crcEncodePoly m p := by
  rw [crcEncodePoly_def, crcPolyRemainder_def]
  set a : Polynomial (ZMod 2) := m * Polynomial.X ^ p.natDegree
  refine ⟨a / p, ?_⟩
  have hdiv : p * (a / p) + a % p = a := EuclideanDomain.div_add_mod a p
  calc a + a % p = (p * (a / p) + a % p) + a % p := by rw [hdiv]
    _ = p * (a / p) + (a % p + a % p) := by rw [add_assoc]
    _ = p * (a / p) := by rw [poly_add_self_zmod2, add_zero]

/-- Truncating `crcEncodePoly m p` to `Bm + p.natDegree` bits yields a codeword in the cyclic
code `TauCeti.cyclicCodeOfGenPoly (Bm + p.natDegree) p` whenever `m.natDegree < Bm` and
`0 < p.natDegree`. -/
theorem polyToCodeword_crcEncode_mem_cyclicCode {Bm : ℕ} {m p : Polynomial (ZMod 2)}
    (hm : m.natDegree < Bm) (hp : 0 < p.natDegree) :
    TauCeti.polyToCodeword (Bm + p.natDegree) (crcEncodePoly m p) ∈
      TauCeti.cyclicCodeOfGenPoly (Bm + p.natDegree) p := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ?_ (crcEncodePoly_dvd m p)
  rw [crcEncodePoly_def, crcPolyRemainder_def]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · by_cases hm0 : m = 0
    · simp [hm0]
    · have hXpow0 : (Polynomial.X ^ p.natDegree : Polynomial (ZMod 2)) ≠ 0 :=
        pow_ne_zero _ Polynomial.X_ne_zero
      have hmul0 : m * Polynomial.X ^ p.natDegree ≠ 0 := mul_ne_zero hm0 hXpow0
      rw [← Polynomial.natDegree_lt_iff_degree_lt hmul0, Polynomial.natDegree_mul hm0 hXpow0,
        Polynomial.natDegree_X_pow]
      omega
  · refine lt_of_lt_of_le (Polynomial.degree_mod_lt _ hp0) ?_
    rw [Polynomial.degree_eq_natDegree hp0]
    exact Nat.cast_le.mpr (Nat.le_add_left p.natDegree Bm)

/-- Receiver CRC validity predicate (`Eq_crc`, `Eq_crc2`): the remainder of `codewordToPoly v`
modulo `p` vanishes. -/
def crcCheckPasses {n : ℕ} (v : Fin n → ZMod 2) (p : Polynomial (ZMod 2)) : Prop :=
  TauCeti.codewordToPoly v % p = 0

/-- Characterization of `crcCheckPasses` by vanishing polynomial remainder. -/
@[simp]
theorem crcCheckPasses_iff {n : ℕ} (v : Fin n → ZMod 2) (p : Polynomial (ZMod 2)) :
    crcCheckPasses v p ↔ TauCeti.codewordToPoly v % p = 0 := Iff.rfl

/-- A word `v` passes the CRC check modulo `p` if and only if it belongs to the cyclic code
`TauCeti.cyclicCodeOfGenPoly n p`. -/
theorem crcCheckPasses_iff_mem_cyclicCode {n : ℕ} (v : Fin n → ZMod 2)
    (p : Polynomial (ZMod 2)) :
    crcCheckPasses v p ↔ v ∈ TauCeti.cyclicCodeOfGenPoly n p := by
  rw [crcCheckPasses_iff, TauCeti.mem_cyclicCodeOfGenPoly, EuclideanDomain.mod_eq_zero]

/-- Adding an error word `e` to a valid codeword `c` passes the CRC check if and only if
`p ∣ codewordToPoly e` (undetected error pattern). -/
theorem crcCheckPasses_add_error_iff {n : ℕ} (c e : Fin n → ZMod 2)
    {p : Polynomial (ZMod 2)} (hc : p ∣ TauCeti.codewordToPoly c) :
    crcCheckPasses (c + e) p ↔ p ∣ TauCeti.codewordToPoly e := by
  rw [crcCheckPasses_iff_mem_cyclicCode (c + e) p, TauCeti.mem_cyclicCodeOfGenPoly,
    map_add, dvd_add_right hc]

/-- Any codeword produced by `crcEncodePoly m p` with `m.natDegree < Bm` and `0 < p.natDegree`
passes the receiver CRC check. -/
theorem crcCheckPasses_polyToCodeword_crcEncode {Bm : ℕ} {m p : Polynomial (ZMod 2)}
    (hm : m.natDegree < Bm) (hp : 0 < p.natDegree) :
    crcCheckPasses (TauCeti.polyToCodeword (Bm + p.natDegree) (crcEncodePoly m p)) p :=
  (crcCheckPasses_iff_mem_cyclicCode _ p).mpr (polyToCodeword_crcEncode_mem_cyclicCode hm hp)

end CRCCoding

/-! ### Binary Device-ID Coding, Packet Formats, and SRA-URA Mode Dispatch -/

section PacketStructureAndModeDispatch

/-- Binary device-ID encoding `b_k^i = dec2bin(k)` of length `B_i` bits (`Sec_txDesign` Step 1,
`manuscript.tex:441`). -/
def dec2binBits (Bi k : ℕ) : Fin Bi → ZMod 2 :=
  fun i ↦ (((k / 2 ^ (i : ℕ)) % 2 : ℕ) : ZMod 2)

/-- Entrywise evaluation of `dec2binBits`. -/
@[simp]
theorem dec2binBits_apply (Bi k : ℕ) (i : Fin Bi) :
    dec2binBits Bi k i = (((k / 2 ^ (i : ℕ)) % 2 : ℕ) : ZMod 2) := (rfl)

/-- Binary-to-decimal decoding `bi2dec(b)` (`Algorithm 2` line 17, `manuscript.tex:859`)
reconstructing a natural number from a `B_i`-bit vector. -/
def bi2decBits {Bi : ℕ} (b : Fin Bi → ZMod 2) : ℕ :=
  ∑ i : Fin Bi, (b i).val * 2 ^ (i : ℕ)

private lemma sum_binary_bits_eq_mod (Bi k : ℕ) :
    ∑ i : Fin Bi, ((k / 2 ^ (i : ℕ)) % 2) * 2 ^ (i : ℕ) = k % 2 ^ Bi := by
  induction Bi generalizing k with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hdiv : ∀ i : Fin n, k / (2 * 2 ^ (i : ℕ)) = (k / 2) / 2 ^ (i : ℕ) :=
      fun i ↦ (Nat.div_div_eq_div_mul k 2 (2 ^ (i : ℕ))).symm
    have hmul : ∀ i : Fin n, ((k / 2) / 2 ^ (i : ℕ)) % 2 * (2 * 2 ^ (i : ℕ)) =
        2 * (((k / 2) / 2 ^ (i : ℕ)) % 2 * 2 ^ (i : ℕ)) := fun i ↦ by ring
    simp_rw [hdiv, hmul, ← Finset.mul_sum, ih (k / 2)]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod k 2 (2 ^ n), Nat.mod_add_div]

/-- Exact round-trip recovery `bi2dec(dec2bin(k)) = k` for every `k < 2 ^ B_i`. -/
theorem bi2decBits_dec2binBits {Bi k : ℕ} (hk : k < 2 ^ Bi) :
    bi2decBits (dec2binBits Bi k) = k := by
  have hval : ∀ i : Fin Bi, (dec2binBits Bi k i).val = (k / 2 ^ (i : ℕ)) % 2 := fun i ↦ by
    rw [dec2binBits_apply, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  simp only [bi2decBits, hval, sum_binary_bits_eq_mod, Nat.mod_eq_of_lt hk]

/-- 2-block unsourced RA packet `[b^d; b^c]` of length `B_d + p.natDegree`
(`Sec_txDesign`, `Eq_crcCodeUnsourced`, `Fig3.pdf`). -/
def unsourcedPacketBits {Bd : ℕ} (bd : Fin Bd → ZMod 2) (p : Polynomial (ZMod 2)) :
    Fin (Bd + p.natDegree) → ZMod 2 :=
  TauCeti.polyToCodeword (Bd + p.natDegree) (crcEncodePoly (TauCeti.codewordToPoly bd) p)

/-- Every unsourced RA packet `[b^d; b^c]` passes the receiver CRC check (`Eq_crc2`,
`manuscript.tex:929`). -/
theorem unsourced_packet_crc_passes {Bd : ℕ} (bd : Fin Bd → ZMod 2)
    {p : Polynomial (ZMod 2)} (hp : 0 < p.natDegree) :
    crcCheckPasses (unsourcedPacketBits bd p) p := by
  by_cases hBd : Bd = 0
  · subst hBd
    have hzero : TauCeti.codewordToPoly bd = 0 := by
      ext d; exact TauCeti.coeff_codewordToPoly_of_ge bd (Nat.zero_le d)
    rw [crcCheckPasses_iff, unsourcedPacketBits, hzero, crcEncodePoly_def, crcPolyRemainder_def]
    simp
  · have : NeZero Bd := ⟨hBd⟩
    exact crcCheckPasses_polyToCodeword_crcEncode (TauCeti.natDegree_codewordToPoly_lt bd) hp

/-- 3-block sourced RA packet `[b^i; b^c; b^d]` of length `B_i + p.natDegree + B_d`
(`Sec_txDesign` Step 2, `Eq_crcCodeSourced`, `Fig3.pdf`), concatenating the systematic
`(B_i + B_c)`-bit ID+CRC codeword with the `B_d`-bit payload `bd`. -/
def sourcedPacketBits (Bi Bd k : ℕ) (bd : Fin Bd → ZMod 2)
    (p : Polynomial (ZMod 2)) : Fin (Bi + p.natDegree + Bd) → ZMod 2 :=
  fun idx ↦
    if h : (idx : ℕ) < Bi + p.natDegree then
      unsourcedPacketBits (dec2binBits Bi k) p ⟨idx, h⟩
    else
      bd ⟨(idx : ℕ) - (Bi + p.natDegree), by omega⟩

/-- Extract the leading `(B_i + B_c)`-bit ID+CRC slice `[b^i; b^c]` from a sourced RA packet
(`Eq_crc`, `manuscript.tex:886`). -/
def extractIdCrcSlice {Bi Bc Bd : ℕ} (pkt : Fin (Bi + Bc + Bd) → ZMod 2) :
    Fin (Bi + Bc) → ZMod 2 :=
  fun j ↦ pkt ⟨j, by omega⟩

/-- Extract the `B_i` systematic device-ID bits from an ID+CRC slice of length `B_i + B_c`. -/
def extractIdBits {Bi Bc : ℕ} (slice : Fin (Bi + Bc) → ZMod 2) : Fin Bi → ZMod 2 :=
  fun i ↦ slice ⟨Bc + i, by omega⟩

/-- Extracting the `B_i + B_c` ID+CRC slice from `sourcedPacketBits` passes `crcCheckPasses`
(`Eq_crc`) and recovers the device index `k` (`sourced_id_crc_recovery`). -/
theorem sourced_id_crc_recovery {Bi Bd k : ℕ} (hk : k < 2 ^ Bi)
    (bd : Fin Bd → ZMod 2) {p : Polynomial (ZMod 2)} (hp : 0 < p.natDegree) :
    let slice := extractIdCrcSlice (sourcedPacketBits Bi Bd k bd p)
    crcCheckPasses slice p ∧ bi2decBits (extractIdBits slice) = k := by
  intro slice
  have hslice : slice = unsourcedPacketBits (dec2binBits Bi k) p := by
    ext j; simp [slice, extractIdCrcSlice, sourcedPacketBits, j.isLt]
  refine ⟨hslice ▸ unsourced_packet_crc_passes (dec2binBits Bi k) hp, ?_⟩
  have hid : extractIdBits slice = dec2binBits Bi k := by
    ext i
    rw [extractIdBits, hslice, unsourcedPacketBits, TauCeti.polyToCodeword_apply,
      crcEncodePoly_def]
    dsimp only
    have hrem : (crcPolyRemainder (TauCeti.codewordToPoly (dec2binBits Bi k)) p).coeff
        (p.natDegree + (i : ℕ)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (natDegree_crcPolyRemainder_lt _ hp) (Nat.le_add_right _ _))
    rw [Polynomial.coeff_add, hrem, add_zero, add_comm p.natDegree (i : ℕ),
      Polynomial.coeff_mul_X_pow, TauCeti.coeff_codewordToPoly]
  rw [hid, bi2decBits_dec2binBits hk]

/-- Random access operating mode for non-orthogonal SRA-URA coexistence (`Section VI-B`). -/
inductive RAMode | sourced | unsourced
  deriving DecidableEq, Repr

/-- One-bit mode indicator at the packet head (`Section VI-B`, `manuscript.tex:1026`):
`1` for sourced RA and `0` for unsourced RA. -/
def modeIndicatorBit : RAMode → ZMod 2
  | .sourced => 1
  | .unsourced => 0

/-- Decode the RA operating mode from the one-bit head indicator (`Section VI-B`). -/
def modeOfIndicatorBit (b : ZMod 2) : RAMode :=
  if b = 1 then .sourced else .unsourced

/-- Exact round-trip decoding of `RAMode` from `modeIndicatorBit`. -/
@[simp]
theorem modeOfIndicatorBit_modeIndicatorBit (mode : RAMode) :
    modeOfIndicatorBit (modeIndicatorBit mode) = mode := by
  cases mode <;> decide

/-- Prepend the one-bit mode indicator at index `0` of a `B`-bit packet (`Section VI-B`,
`manuscript.tex:1025`). -/
def prependModeIndicator {B : ℕ} (mode : RAMode) (pkt : Fin B → ZMod 2) :
    Fin (1 + B) → ZMod 2 :=
  fun idx ↦ if h : (idx : ℕ) = 0 then modeIndicatorBit mode else pkt ⟨(idx : ℕ) - 1, by omega⟩

/-- Extract the decoded `RAMode` from the head bit of a coexistence packet. -/
def extractModeIndicator {B : ℕ} (framePkt : Fin (1 + B) → ZMod 2) : RAMode :=
  modeOfIndicatorBit (framePkt ⟨0, by omega⟩)

/-- Extract the `B`-bit inner packet following the one-bit mode indicator. -/
def extractModePayload {B : ℕ} (framePkt : Fin (1 + B) → ZMod 2) : Fin B → ZMod 2 :=
  fun j ↦ framePkt ⟨1 + (j : ℕ), by omega⟩

/-- Exact round-trip recovery of both the RA mode and inner packet from `prependModeIndicator`
(`Section VI-B`, `manuscript.tex:1025-1030`). -/
theorem prependModeIndicator_roundtrip {B : ℕ} (mode : RAMode) (pkt : Fin B → ZMod 2) :
    extractModeIndicator (prependModeIndicator mode pkt) = mode ∧
      extractModePayload (prependModeIndicator mode pkt) = pkt :=
  ⟨by simp [extractModeIndicator, prependModeIndicator],
   by ext j; simp [extractModePayload, prependModeIndicator]⟩

end PacketStructureAndModeDispatch

/-! ### SIC Residual Decomposition and Case-1 Erratum on `Eq_estErr` -/

section SICResidual

/-- Exact SIC residual decomposition (`Eq_sigRes` and repaired `Eq_estErr`):
`Y - Ĥ₀ X̂₀ = H_rem X_rem + ((H₀ - Ĥ₀)(X₀ - X̂₀) + (H₀ - Ĥ₀) X̂₀ + Ĥ₀(X₀ - X̂₀)) + N`. -/
theorem sic_residual_exact {N K0 Kr L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℂ)
    (H_0 Hhat_0 : Matrix (Fin N) (Fin K0) ℂ)
    (X_0 Xhat_0 : Matrix (Fin K0) (Fin L) ℂ)
    (H_rem : Matrix (Fin N) (Fin Kr) ℂ)
    (X_rem : Matrix (Fin Kr) (Fin L) ℂ)
    (N_noise : Matrix (Fin N) (Fin L) ℂ)
    (hY : Y = H_0 * X_0 + H_rem * X_rem + N_noise) :
    Y - Hhat_0 * Xhat_0 =
      H_rem * X_rem +
        ((H_0 - Hhat_0) * (X_0 - Xhat_0) +
          (H_0 - Hhat_0) * Xhat_0 +
          Hhat_0 * (X_0 - Xhat_0)) +
        N_noise := by
  rw [hY]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

private lemma sum_activeSub_eq_sum_finset {N K Ka L : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (X : Matrix (Fin K) (Fin L) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) (n : Fin N) (l : Fin L) :
    (activeSubCols H e * activeSubRows X e) n l = ∑ k ∈ A, H n k * X k l := by
  simp only [Matrix.mul_apply, activeSubCols_apply, activeSubRows_apply]
  refine (Fintype.sum_equiv e (fun j ↦ H n (e j).1 * X (e j).1 l)
    (fun a ↦ H n a.1 * X a.1 l) (fun _ ↦ rfl)).trans ?_
  exact Finset.sum_coe_sort A (fun k ↦ H n k * X k l)

/-- Splitting an active submatrix product `activeSubCols H e * activeSubRows X e` across a
disjoint partition `A = A_prev ∪ A_rem` into previously detected and residual active devices. -/
theorem activeSubCols_mul_activeSubRows_union {N K Ka K0 Kr L : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (X : Matrix (Fin K) (Fin L) ℂ)
    {A A_prev A_rem : Finset (Fin K)} (hA : A = A_prev ∪ A_rem) (hdisj : Disjoint A_prev A_rem)
    (e : Fin Ka ≃ A) (e_prev : Fin K0 ≃ A_prev) (e_rem : Fin Kr ≃ A_rem) :
    activeSubCols H e * activeSubRows X e =
      activeSubCols H e_prev * activeSubRows X e_prev +
        activeSubCols H e_rem * activeSubRows X e_rem := by
  ext n l
  rw [Matrix.add_apply, sum_activeSub_eq_sum_finset, sum_activeSub_eq_sum_finset,
    sum_activeSub_eq_sum_finset, hA, Finset.sum_union hdisj]

/-- Exact SIC residual identity written directly in terms of `activeSubCols` and `activeSubRows`
for `A = A_prev ∪ A_rem` (`Disjoint A_prev A_rem`). -/
theorem sic_residual_activeSub {N K Ka K0 Kr L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℂ)
    (H Hhat_prev : Matrix (Fin N) (Fin K) ℂ)
    (X Xhat_prev : Matrix (Fin K) (Fin L) ℂ)
    (N_noise : Matrix (Fin N) (Fin L) ℂ)
    {A A_prev A_rem : Finset (Fin K)} (hA : A = A_prev ∪ A_rem) (hdisj : Disjoint A_prev A_rem)
    (e : Fin Ka ≃ A) (e_prev : Fin K0 ≃ A_prev) (e_rem : Fin Kr ≃ A_rem)
    (hY : Y = H * X + N_noise)
    (hsupp : ∀ k ∉ A, ∀ n, H n k = 0)
    (hsupp_prev : ∀ k ∉ A_prev, ∀ n, Hhat_prev n k = 0) :
    Y - Hhat_prev * Xhat_prev =
      activeSubCols H e_rem * activeSubRows X e_rem +
        ((activeSubCols H e_prev - activeSubCols Hhat_prev e_prev) *
            (activeSubRows X e_prev - activeSubRows Xhat_prev e_prev) +
          (activeSubCols H e_prev - activeSubCols Hhat_prev e_prev) *
            activeSubRows Xhat_prev e_prev +
          activeSubCols Hhat_prev e_prev *
            (activeSubRows X e_prev - activeSubRows Xhat_prev e_prev)) +
        N_noise := by
  have hYsub : Y = activeSubCols H e_prev * activeSubRows X e_prev +
      activeSubCols H e_rem * activeSubRows X e_rem + N_noise := by
    rw [hY, mul_eq_activeSubCols_mul_activeSubRows H X e hsupp,
      activeSubCols_mul_activeSubRows_union H X hA hdisj e e_prev e_rem]
  rw [mul_eq_activeSubCols_mul_activeSubRows Hhat_prev Xhat_prev e_prev hsupp_prev]
  exact sic_residual_exact Y _ _ _ _ _ _ N_noise hYsub

/-- Case-1 counterexample refuting `Eq_estErr` under all standing assumptions (`N = 3 > K_a = 2`,
`L = 3 > K_a = 2`, `1 ≤ K_0`, `1 ≤ K_r`, nonzero factors, BPSK signals with scalar pilot `1`,
and linearly independent active channel columns and signal rows): when `X_0 = Xhat_0`, the
paper's `N̂_paper = (H_0 - Hhat_0) * (X_0 - Xhat_0)` vanishes, whereas the omitted first-order
cross-term `(H_0 - Hhat_0) * Xhat_0 ≠ 0` leaves
`Y - Hhat_0 * Xhat_0 ≠ H_rem * X_rem + N̂_paper + N_noise`. -/
theorem disproof_eq_estErr :
    ∃ (H_0 Hhat_0 H_rem : Matrix (Fin 3) (Fin 1) ℂ)
      (X_0 Xhat_0 X_rem : Matrix (Fin 1) (Fin 3) ℂ)
      (N_noise : Matrix (Fin 3) (Fin 3) ℂ),
      Hhat_0 ≠ 0 ∧ H_rem ≠ 0 ∧ Xhat_0 ≠ 0 ∧ X_rem ≠ 0 ∧
      (∀ l, X_0 0 l = 1 ∨ X_0 0 l = -1) ∧
      (∀ l, X_rem 0 l = 1 ∨ X_rem 0 l = -1) ∧
      X_0 0 0 = 1 ∧ X_rem 0 0 = 1 ∧
      LinearIndependent ℂ (Matrix.of fun i (j : Fin 2) ↦
        if j = 0 then H_0 i 0 else H_rem i 0).col ∧
      LinearIndependent ℂ (Matrix.of fun (j : Fin 2) l ↦
        if j = 0 then X_0 0 l else X_rem 0 l).row ∧
      let Y := H_0 * X_0 + H_rem * X_rem + N_noise
      let Nhat_paper := (H_0 - Hhat_0) * (X_0 - Xhat_0)
      Nhat_paper = 0 ∧ Y - Hhat_0 * Xhat_0 ≠ H_rem * X_rem + Nhat_paper + N_noise := by
  let H_0 : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![2], ![0], ![0]]
  let Hhat_0 : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![1], ![0], ![0]]
  let H_rem : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![0], ![1], ![0]]
  let X_0 : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of ![![1, 1, 1]]
  let X_rem : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of ![![1, -1, 1]]
  refine ⟨H_0, Hhat_0, H_rem, X_0, X_0, X_rem, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 1) ℂ ↦ M 0 0) h
    simp [Hhat_0] at h00
  · intro h; have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 1) ℂ ↦ M 1 0) h
    simp [H_rem] at h10
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 3) ℂ ↦ M 0 0) h
    simp [X_0] at h00
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 3) ℂ ↦ M 0 0) h
    simp [X_rem] at h00
  · intro l; fin_cases l <;> simp [X_0]
  · intro l; fin_cases l <;> simp [X_rem]
  · simp [X_0]
  · simp [X_rem]
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, H_0, H_rem, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, Pi.zero_apply] at h0 h1
    fin_cases j
    · exact mul_eq_zero.mp h0 |>.resolve_right (by norm_num)
    · simpa using h1
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.row_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, X_0, X_rem, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, Pi.zero_apply] at h0 h1
    fin_cases j
    · have h2 : (2 : ℂ) * c 0 = 0 := by linear_combination h0 + h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have h2 : (2 : ℂ) * c 1 = 0 := by linear_combination h0 - h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · refine ⟨by simp, ?_⟩
    intro hEq
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hEq
    simp only [H_0, Hhat_0, H_rem, X_0, X_rem, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply,
      sub_self, zero_mul, add_zero] at h00
    norm_num at h00

end SICResidual

/-! ### Scalar-Pilot Phase Elimination and Sourced Permutation Recovery -/

section PhaseAndPermutation

/-- Diagonal phase-correction vector `x_p / [X_est]_{:, 0}` computed from the first column scalar
pilot (`Step_phaseCorrect` in Algorithm 2). -/
def pilotPhaseDiag {Ka L : ℕ} (xp : ℂ) (X_est : Matrix (Fin Ka) (Fin L) ℂ) (hL : 0 < L) :
    Fin Ka → ℂ :=
  fun k ↦ xp / X_est k ⟨0, hL⟩

/-- Defining equation for `pilotPhaseDiag`. -/
theorem pilotPhaseDiag_def {Ka L : ℕ} (xp : ℂ) (X_est : Matrix (Fin Ka) (Fin L) ℂ)
    (hL : 0 < L) :
    pilotPhaseDiag xp X_est hL = fun k ↦ xp / X_est k ⟨0, hL⟩ := (rfl)

/-- Entrywise evaluation of `pilotPhaseDiag`. -/
@[simp]
theorem pilotPhaseDiag_apply {Ka L : ℕ} (xp : ℂ) (X_est : Matrix (Fin Ka) (Fin L) ℂ)
    (hL : 0 < L) (k : Fin Ka) :
    pilotPhaseDiag xp X_est hL k = xp / X_est k ⟨0, hL⟩ := (rfl)

private lemma permMatrix_mul_apply {K L : ℕ} (σ : Equiv.Perm (Fin K))
    (A : Matrix (Fin K) (Fin L) ℂ) (i : Fin K) (j : Fin L) :
    (σ.permMatrix ℂ * A) i j = A (σ i) j := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (σ i) ?_ (by simp)).trans ?_
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma mul_inv_permMatrix_apply {N K : ℕ} (σ : Equiv.Perm (Fin K))
    (A : Matrix (Fin N) (Fin K) ℂ) (i : Fin N) (j : Fin K) :
    (A * (σ⁻¹).permMatrix ℂ) i j = A i (σ j) := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (σ j) ?_ (by simp)).trans ?_
  · intro k _ hk
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.coe_inv, Option.mem_def,
      Option.some.injEq, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    intro h
    exact absurd ((Equiv.symm_apply_eq σ).mp h) hk
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_mul_diagonal_mul_inv {Ka : ℕ} (σ : Equiv.Perm (Fin Ka))
    (f : Fin Ka → ℂ) :
    σ.permMatrix ℂ * Matrix.diagonal f * (σ⁻¹).permMatrix ℂ =
      Matrix.diagonal (fun k ↦ f (σ k)) := by
  ext i j
  rw [mul_inv_permMatrix_apply, permMatrix_mul_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, σ.injective.ne hij]

/-- Exact phase-ambiguity cancellation (`Step_phaseCorrect`): given `X_est = Π Σ X_act` and
`H_est = H_act Σ⁻¹ Π⁻¹` where column `0` carries constant nonzero scalar pilot `xp`, the
diagonal matrix `Σ̂ = diag(pilotPhaseDiag xp X_est hL)` equals `Π Σ⁻¹ Π⁻¹` and eliminates `Σ`
from both `X_est` and `H_est`, leaving only the row/column permutation `Π = σ.permMatrix ℂ`. -/
theorem phaseCorrection_cancels_phase {N Ka L : ℕ} (hL : 0 < L)
    (H_act : Matrix (Fin N) (Fin Ka) ℂ) (X_act : Matrix (Fin Ka) (Fin L) ℂ)
    (d : Fin Ka → ℂ) (hd : ∀ k, d k ≠ 0) (σ : Equiv.Perm (Fin Ka))
    (xp : ℂ) (hxp : xp ≠ 0) (hpilot : ∀ k, X_act k ⟨0, hL⟩ = xp)
    (X_est : Matrix (Fin Ka) (Fin L) ℂ)
    (hX : X_est = σ.permMatrix ℂ * Matrix.diagonal d * X_act)
    (H_est : Matrix (Fin N) (Fin Ka) ℂ)
    (hH : H_est = H_act * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ) :
    Matrix.diagonal (pilotPhaseDiag xp X_est hL) =
        σ.permMatrix ℂ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ ∧
      Matrix.diagonal (pilotPhaseDiag xp X_est hL) * X_est = σ.permMatrix ℂ * X_act ∧
      H_est * Matrix.diagonal (fun k ↦ (pilotPhaseDiag xp X_est hL k)⁻¹) =
        H_act * (σ⁻¹).permMatrix ℂ := by
  have hp_val : ∀ k, pilotPhaseDiag xp X_est hL k = (d (σ k))⁻¹ := by
    intro k
    rw [pilotPhaseDiag_apply, hX, Matrix.mul_assoc, permMatrix_mul_apply, Matrix.diagonal_mul,
      hpilot (σ k), mul_comm (d (σ k)) xp, ← div_div, div_self hxp, one_div]
  have hSigmahat :
      Matrix.diagonal (pilotPhaseDiag xp X_est hL) =
        σ.permMatrix ℂ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ := by
    rw [permMatrix_mul_diagonal_mul_inv]
    congr 1
    exact funext hp_val
  have hSigmahat_inv :
      Matrix.diagonal (fun k ↦ (pilotPhaseDiag xp X_est hL k)⁻¹) =
        σ.permMatrix ℂ * Matrix.diagonal d * (σ⁻¹).permMatrix ℂ := by
    rw [permMatrix_mul_diagonal_mul_inv]
    congr 1
    funext k
    rw [hp_val k, inv_inv]
  have hperm : (σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hdiag : Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact inv_mul_cancel₀ (hd i)
    · rfl
  refine ⟨hSigmahat, ?_, ?_⟩
  · rw [hSigmahat, hX]
    calc (σ.permMatrix ℂ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ) *
          (σ.permMatrix ℂ * Matrix.diagonal d * X_act)
      _ = σ.permMatrix ℂ * Matrix.diagonal (fun k ↦ (d k)⁻¹) *
            ((σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ) * Matrix.diagonal d * X_act := by
          simp only [Matrix.mul_assoc]
      _ = σ.permMatrix ℂ *
            (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d) * X_act := by
          rw [hperm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = σ.permMatrix ℂ * X_act := by rw [hdiag, Matrix.mul_one]
  · rw [hSigmahat_inv, hH]
    calc (H_act * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ) *
          (σ.permMatrix ℂ * Matrix.diagonal d * (σ⁻¹).permMatrix ℂ)
      _ = H_act * Matrix.diagonal (fun k ↦ (d k)⁻¹) *
            ((σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ) * Matrix.diagonal d * (σ⁻¹).permMatrix ℂ := by
          simp only [Matrix.mul_assoc]
      _ = H_act * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d) *
            (σ⁻¹).permMatrix ℂ := by
          rw [hperm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = H_act * (σ⁻¹).permMatrix ℂ := by rw [hdiag, Matrix.mul_one]

/-- Exact sourced permutation recovery (`Step_estUpdate1`–`Step_estUpdate2`): multiplying
`σ.permMatrix ℂ * X_act` on the left by `(σ⁻¹).permMatrix ℂ` and `H_act * (σ⁻¹).permMatrix ℂ` on
the right by `σ.permMatrix ℂ` recovers `X_act` and `H_act`. -/
theorem sourced_permutation_recovery {N Ka L : ℕ}
    (H_act : Matrix (Fin N) (Fin Ka) ℂ) (X_act : Matrix (Fin Ka) (Fin L) ℂ)
    (σ : Equiv.Perm (Fin Ka)) :
    (σ⁻¹).permMatrix ℂ * (σ.permMatrix ℂ * X_act) = X_act ∧
      (H_act * (σ⁻¹).permMatrix ℂ) * σ.permMatrix ℂ = H_act := by
  have hperm : (σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, hperm, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hperm, Matrix.mul_one]

/-- Distinct constellation indices `m₁ ≠ m₂ : Fin M` produce distinct `M`-PSK symbols (`0 < M`). -/
theorem pskSymbol_injective {M : ℕ} (hM : 0 < M) : Function.Injective (pskSymbol M) := by
  intro m₁ m₂ heq
  rw [pskSymbol_def, pskSymbol_def, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have him : 2 * Real.pi * (m₁ : ℝ) / (M : ℝ) =
      2 * Real.pi * (m₂ : ℝ) / (M : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.add_im] using h
  have hscale : (m₁ : ℝ) = (m₂ : ℝ) + (k : ℝ) * (M : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hdiv : (m₁ : ℝ) / (M : ℝ) = (m₂ : ℝ) / (M : ℝ) + (k : ℝ) := by
      apply mul_left_cancel₀ h2pi
      calc (2 * Real.pi) * ((m₁ : ℝ) / (M : ℝ)) =
            2 * Real.pi * (m₁ : ℝ) / (M : ℝ) := by ring
        _ = 2 * Real.pi * (m₂ : ℝ) / (M : ℝ) + (k : ℝ) * (2 * Real.pi) := him
        _ = (2 * Real.pi) * ((m₂ : ℝ) / (M : ℝ) + (k : ℝ)) := by ring
    calc (m₁ : ℝ) = ((m₁ : ℝ) / (M : ℝ)) * (M : ℝ) := (div_mul_cancel₀ _ hMpos.ne').symm
      _ = ((m₂ : ℝ) / (M : ℝ) + (k : ℝ)) * (M : ℝ) := by rw [hdiv]
      _ = (m₂ : ℝ) + (k : ℝ) * (M : ℝ) := by rw [add_mul, div_mul_cancel₀ _ hMpos.ne']
  have hm₁_lt : (m₁ : ℝ) < (M : ℝ) := Nat.cast_lt.mpr m₁.isLt
  have hm₂_lt : (m₂ : ℝ) < (M : ℝ) := Nat.cast_lt.mpr m₂.isLt
  have hm₁_nonneg : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg _
  have hm₂_nonneg : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg _
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith
  have hk_zero : k = 0 := by
    have hk_gt_int : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt_int : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk_zero
  simp only [Int.cast_zero, zero_mul, add_zero, Nat.cast_inj] at hscale
  exact Fin.ext hscale

private theorem exists_nearest_pskSymbol (M : ℕ) (hM : 0 < M) (z : ℂ) :
    ∃ m : Fin M, ∀ j : Fin M, ‖z - pskSymbol M m‖ ≤ ‖z - pskSymbol M j‖ := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin M ↦ ‖z - pskSymbol M j‖) hne
  exact ⟨m, fun j ↦ hm j (Finset.mem_univ j)⟩

/-- Minimum-Euclidean-distance `M`-PSK demodulator (`Step_deMod`, `manuscript.tex:850`) mapping a
received/phase-corrected complex symbol `z` to a nearest constellation index `m : Fin M`. -/
def pskDemodulate (M : ℕ) (hM : 0 < M) (z : ℂ) : Fin M :=
  Classical.choose (exists_nearest_pskSymbol M hM z)

/-- Exact noiseless `M`-PSK demodulation round-trip (`Step_deMod`): for any `0 < M` and
constellation index `m : Fin M`, `pskDemodulate M hM (pskSymbol M m) = m`. -/
@[simp]
theorem pskDemodulate_pskSymbol {M : ℕ} (hM : 0 < M) (m : Fin M) :
    pskDemodulate M hM (pskSymbol M m) = m := by
  have hmin := Classical.choose_spec (exists_nearest_pskSymbol M hM (pskSymbol M m)) m
  change ‖pskSymbol M m - pskSymbol M (pskDemodulate M hM (pskSymbol M m))‖ ≤
      ‖pskSymbol M m - pskSymbol M m‖ at hmin
  rw [sub_self, norm_zero] at hmin
  have hzero : pskSymbol M m - pskSymbol M (pskDemodulate M hM (pskSymbol M m)) = 0 :=
    norm_le_zero_iff.mp hmin
  exact (pskSymbol_injective hM (sub_eq_zero.mp hzero)).symm

end PhaseAndPermutation

/-! ### Reference Overhead Length, Payload Efficiency, AER, and PUPE Metrics -/

section PerformanceMetrics

/-- Reference information overhead symbol length `L_r = ⌈(B_i + B_c) / log₂ M⌉ + 1`
(`Eq_lenRef`). -/
def refSymbolLength (Bi Bc M : ℕ) : ℕ :=
  frameSymbolLength (Bi + Bc) M

/-- Defining equation for `refSymbolLength`. -/
theorem refSymbolLength_def (Bi Bc M : ℕ) :
    refSymbolLength Bi Bc M = frameSymbolLength (Bi + Bc) M := (rfl)

/-- Closed-form expression `L_r = ⌈(B_i + B_c) / log₂ M⌉ + 1` matching `Eq_lenRef`. -/
theorem refSymbolLength_eq_ceil (Bi Bc M : ℕ) :
    refSymbolLength Bi Bc M = Nat.ceil (((Bi + Bc : ℕ) : ℝ) / Real.logb 2 M) + 1 := by
  rw [refSymbolLength_def, frameSymbolLength_def]

/-- Payload efficiency of the semi-blind detection scheme (`Eq_PE_`, `Eq_PE2`):
`PE_sbd = B_d / (⌈(B_i + B_c + B_d) / log₂ M⌉ + 1)`. -/
def payloadEfficiencySBD (Bd Bi Bc M : ℕ) : ℝ :=
  (Bd : ℝ) / (frameSymbolLength (Bi + Bc + Bd) M : ℝ)

/-- Defining equation for `payloadEfficiencySBD`. -/
theorem payloadEfficiencySBD_def (Bd Bi Bc M : ℕ) :
    payloadEfficiencySBD Bd Bi Bc M = (Bd : ℝ) / (frameSymbolLength (Bi + Bc + Bd) M : ℝ) := (rfl)

/-- Nonnegativity of `payloadEfficiencySBD`. -/
theorem payloadEfficiencySBD_nonneg (Bd Bi Bc M : ℕ) :
    0 ≤ payloadEfficiencySBD Bd Bi Bc M := by
  rw [payloadEfficiencySBD_def]
  positivity

/-- For any modulation order `M ≥ 2`, `payloadEfficiencySBD Bd Bi Bc M ≤ log₂ M` (bits per complex
channel use). -/
theorem payloadEfficiencySBD_le_logb {Bd Bi Bc M : ℕ} (hM : 2 ≤ M) :
    payloadEfficiencySBD Bd Bi Bc M ≤ Real.logb 2 M := by
  rw [payloadEfficiencySBD_def, frameSymbolLength_def]
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) := by
    have hMgt : (1 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hM
    exact Real.logb_pos (by norm_num) hMgt
  have hden_pos : (0 : ℝ) < (Nat.ceil (((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M) + 1 : ℕ) := by
    positivity
  rw [div_le_iff₀ hden_pos]
  have hceil : ((Bd : ℝ) / Real.logb 2 M) ≤
      ((Nat.ceil (((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M) + 1 : ℕ) : ℝ) := by
    have hnum : (Bd : ℝ) ≤ ((Bi + Bc + Bd : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left Bd (Bi + Bc)
    have hle1 : (Bd : ℝ) / Real.logb 2 M ≤ ((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M :=
      div_le_div_of_nonneg_right hnum hlog_pos.le
    have hle2 : ((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M ≤
        Nat.ceil (((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M) := Nat.le_ceil _
    have hle3 : (Nat.ceil (((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M) : ℝ) ≤
        ((Nat.ceil (((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact hle1.trans (hle2.trans hle3)
  calc (Bd : ℝ) = Real.logb 2 M * ((Bd : ℝ) / Real.logb 2 M) := by
        rw [mul_div_cancel₀ _ hlog_pos.ne']
    _ ≤ Real.logb 2 M *
          ((Nat.ceil (((Bi + Bc + Bd : ℕ) : ℝ) / Real.logb 2 M) + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hceil hlog_pos.le

/-- For BPSK (`M = 2`, Table I), `payloadEfficiencySBD Bd Bi Bc 2 ≤ 1`. -/
theorem payloadEfficiencySBD_le_one (Bd Bi Bc : ℕ) :
    payloadEfficiencySBD Bd Bi Bc 2 ≤ 1 := by
  have h := payloadEfficiencySBD_le_logb (Bd := Bd) (Bi := Bi) (Bc := Bc) (le_refl 2)
  have hlog2 : Real.logb 2 (2 : ℕ) = 1 := by simp [Real.logb_self_eq_one]
  exact h.trans_eq hlog2

/-- Activity error rate (`Eq_AER`): `(|A \ Â| + |Â \ A|) / K`. -/
def aerMetric (K : ℕ) (A Ahat : Finset (Fin K)) : ℝ :=
  (((A \ Ahat).card + (Ahat \ A).card : ℕ) : ℝ) / (K : ℝ)

/-- Defining equation for `aerMetric`. -/
theorem aerMetric_def (K : ℕ) (A Ahat : Finset (Fin K)) :
    aerMetric K A Ahat = (((A \ Ahat).card + (Ahat \ A).card : ℕ) : ℝ) / (K : ℝ) := (rfl)

/-- Every activity error rate satisfies `0 ≤ aerMetric K A Ahat ≤ 1`. -/
theorem aerMetric_nonneg_le_one (K : ℕ) (A Ahat : Finset (Fin K)) :
    0 ≤ aerMetric K A Ahat ∧ aerMetric K A Ahat ≤ 1 := by
  rw [aerMetric_def]
  refine ⟨by positivity, ?_⟩
  have hdisj : Disjoint (A \ Ahat) (Ahat \ A) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hcard : (A \ Ahat).card + (Ahat \ A).card ≤ K := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hcard) (Nat.cast_nonneg K)

/-- For `K > 0`, `aerMetric K A Ahat = 0` if and only if `A = Ahat`. -/
theorem aerMetric_eq_zero_iff {K : ℕ} (hK : 0 < K) (A Ahat : Finset (Fin K)) :
    aerMetric K A Ahat = 0 ↔ A = Ahat := by
  rw [aerMetric_def, div_eq_zero_iff]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [hKne, or_false, Nat.cast_eq_zero, Nat.add_eq_zero_iff, Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
    fun h ↦ by subst h; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩

/-- Literal PUPE formula written in `Eq_metricURA`: `(K_a - |M \ M̂|) / K_a`. -/
def paperPupeMetric {α : Type*} [DecidableEq α] (Ka : ℕ) (M Mhat : Finset α) : ℝ :=
  ((Ka : ℝ) - ((M \ Mhat).card : ℝ)) / (Ka : ℝ)

/-- Defining equation for `paperPupeMetric`. -/
theorem paperPupeMetric_def {α : Type*} [DecidableEq α] (Ka : ℕ) (M Mhat : Finset α) :
    paperPupeMetric Ka M Mhat = ((Ka : ℝ) - ((M \ Mhat).card : ℝ)) / (Ka : ℝ) := (rfl)

/-- True per-user probability of error (PUPE) matching the prose definition in Section VIII-B:
the fraction `|M \ M̂| / K_a` of transmitted messages absent from the detected message list. -/
def truePupeMetric {α : Type*} [DecidableEq α] (Ka : ℕ) (M Mhat : Finset α) : ℝ :=
  ((M \ Mhat).card : ℝ) / (Ka : ℝ)

/-- Defining equation for `truePupeMetric`. -/
theorem truePupeMetric_def {α : Type*} [DecidableEq α] (Ka : ℕ) (M Mhat : Finset α) :
    truePupeMetric Ka M Mhat = ((M \ Mhat).card : ℝ) / (Ka : ℝ) := (rfl)

/-- When `M.card ≤ Ka`, `0 ≤ truePupeMetric Ka M Mhat ≤ 1`. -/
theorem truePupeMetric_nonneg_le_one {α : Type*} [DecidableEq α] (Ka : ℕ)
    (M Mhat : Finset α) (hM : M.card ≤ Ka) :
    0 ≤ truePupeMetric Ka M Mhat ∧ truePupeMetric Ka M Mhat ≤ 1 := by
  rw [truePupeMetric_def]
  refine ⟨by positivity, ?_⟩
  have hle : (M \ Mhat).card ≤ Ka := (Finset.card_le_card Finset.sdiff_subset).trans hM
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg Ka)

/-- For `0 < Ka`, the formula in `Eq_metricURA` equals `1 - truePupeMetric Ka M Mhat`. -/
theorem paperPupe_eq_one_sub_truePupe {α : Type*} [DecidableEq α] {Ka : ℕ} (hKa : 0 < Ka)
    (M Mhat : Finset α) :
    paperPupeMetric Ka M Mhat = 1 - truePupeMetric Ka M Mhat := by
  rw [paperPupeMetric_def, truePupeMetric_def]
  have hKne : (Ka : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKa.ne'
  rw [sub_div, div_self hKne]

/-- Case-1 counterexample refuting `Eq_metricURA`: for `Ka = 2` active devices with error-free
detection `M = {0, 1}` and `Mhat = {0, 1}`, the true missed-message fraction `truePupeMetric` is
`0`, whereas `paperPupeMetric` evaluates to `1`. -/
theorem disproof_eq_metricURA :
    let M : Finset ℕ := {0, 1}
    let Mhat : Finset ℕ := {0, 1}
    M.card = 2 ∧
      truePupeMetric 2 M Mhat = 0 ∧
      paperPupeMetric 2 M Mhat = 1 ∧
      paperPupeMetric 2 M Mhat ≠ truePupeMetric 2 M Mhat := by
  intro M Mhat
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [truePupeMetric_def]
    simp [M, Mhat]
  · rw [paperPupeMetric_def]
    simp [M, Mhat]
  · rw [truePupeMetric_def, paperPupeMetric_def]
    simp [M, Mhat]

end PerformanceMetrics

end Papers.arxiv_2303_04414
