module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Junquera-Sánchez, Carlos
   Hernando-Ramiro, Óscar Gamallo-Palomares, José-Antonio Gómez-Sánchez, "Assessment of
   cryptographic approaches for a quantum-resistant Galileo OSNMA", arXiv:2312.11080,
   https://arxiv.org/abs/2312.11080, DOI: https://doi.org/10.33012/navi.648. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Galileo OSNMA Message Framing and ICD Bit-Budget Formulas

This module formalizes the Galileo I/NAV and OSNMA message framing structure, cryptographic agility
code-point counts, and Appendix A ICD length formulas from Sections 2.1, 2.3, 4.1, 5, 6, and
Appendix A (Table 6) of `arXiv:2312.11080` ("Assessment of cryptographic approaches for a
quantum-resistant Galileo OSNMA").

## Main definitions

* `Papers.arxiv_2312_11080.DsmFraming`: parameterized HKROOT / DSM block framing model capturing
  header widths, block-index bit width (`BID`), block payload width, maximum addressable blocks,
  ceiling block count, total DSM bit length, and capacity feasibility.
* `Papers.arxiv_2312_11080.osnmaFraming`: the concrete Galileo OSNMA framing specification
  (8-bit NMA header, 4-bit DSM ID, 4-bit BID, 104-bit DSM block payload; 120 bits total per
  HKROOT message, at most 16 blocks, 1664 bits maximum DSM capacity).
* `Papers.arxiv_2312_11080.dsmPkrLength`, `dsmKrootLength`, `mackTagCount`: the Appendix A
  Table 6 ICD formulas for $l_{DP}$, $l_{DK}$, and $n_t$.
* `Papers.arxiv_2312_11080.npktAssigned`, `ksReserved`, `tsReserved`: reserved code-point sets
  supporting cryptographic agility (§2.3, §5, §6).

## Main results

* `Papers.arxiv_2312_11080.DsmFraming.blocksNeeded_eq_ceil`: exact equivalence between integer
  ceiling division and rational `Nat.ceil` for DSM block counts.
* `Papers.arxiv_2312_11080.DsmFraming.fits_iff_blocksNeeded_le`,
  `DsmFraming.fits_iff_dsmLength_le`: exact necessary and sufficient capacity characterizations.
* `Papers.arxiv_2312_11080.dsmPkrLength_bounds`, `dsmKrootLength_bounds`, `mackTagCount_bounds`:
  sharp Appendix A Table 6 range theorems ($1352 \le l_{DP} \le 1664$, $728 \le l_{DK} \le 1456$,
  $4 \le n_t \le 10$) with concrete endpoint witnesses.
* `Papers.arxiv_2312_11080.dsmPkr_fits_iff`, `dsmKroot_fits_iff`: exact maximum public-key and
  digital-signature capacities in current OSNMA (624 bits for DSM-PKR with 1040-bit metadata and
  Merkle path; 1304 bits for DSM-KROOT at $l_K = 256$).
* `Papers.arxiv_2312_11080.card_npktReserved`: 13 free NPKT code points enable cryptographic
  agility without changing the field width (§5, §6).
-/

public section

namespace Papers.arxiv_2312_11080

/-! ### I/NAV and Subframe Bit/Timing Constants (§2.1, Tables 1–2) -/

/-- Number of OSNMA bits allocated in each odd E1-B I/NAV page (`main.tex:L279`). -/
@[expose] def osnmaBitsPerPage : ℕ := 40

/-- Number of I/NAV pages per subframe (`main.tex:L280`). -/
@[expose] def pagesPerSubframe : ℕ := 15

/-- Transmission period of one I/NAV page in seconds (`main.tex:L279`). -/
@[expose] def secondsPerPage : ℕ := 2

/-- Number of subframes per full I/NAV frame (`main.tex:L281`). -/
@[expose] def subframesPerFrame : ℕ := 24

/-- Bit length of one HKROOT message per subframe (`main.tex:L349`, Table 1). -/
@[expose] def hkrootBits : ℕ := 120

/-- Bit length of one MACK message per subframe (`main.tex:L386`, Table 2). -/
@[expose] def mackBits : ℕ := 480

/-- Total OSNMA bits per subframe equal `15 * 40 = 600` (`main.tex:L279–280`, §2.3). -/
theorem osnmaBits_per_subframe :
    pagesPerSubframe * osnmaBitsPerPage = 600 := by
  decide

/-- HKROOT (120 bits) and MACK (480 bits) partition the 600-bit OSNMA subframe
(`main.tex:L349, L386`, Tables 1–2). -/
theorem hkroot_add_mack_eq_subframe :
    hkrootBits + mackBits = pagesPerSubframe * osnmaBitsPerPage := by
  decide

/-- Subframe transmission duration is 30 seconds (`main.tex:L280`). -/
theorem seconds_per_subframe :
    pagesPerSubframe * secondsPerPage = 30 := by
  decide

/-- Full I/NAV frame transmission duration is 720 seconds (`main.tex:L281`). -/
theorem seconds_per_frame :
    subframesPerFrame * (pagesPerSubframe * secondsPerPage) = 720 := by
  decide

/-! ### Parameterized HKROOT / DSM Framing Model (§2.3, §6.3) -/

/-- Parameterized HKROOT / DSM block framing configuration (`main.tex:L339–354, L612–626`).
Each HKROOT message consists of a fixed NMA header, a DSM ID field, a `bidBits`-bit DSM Block ID
(`BID`), and a positive-width DSM block payload. -/
@[ext]
structure DsmFraming where
  /-- Bit length of the NMA header (8 bits in current OSNMA). -/
  nmaHeaderBits : ℕ
  /-- Bit length of the DSM ID field (4 bits in current OSNMA). -/
  dsmIdBits : ℕ
  /-- Bit length of the DSM Block ID field `BID` (4 bits in current OSNMA). -/
  bidBits : ℕ
  /-- Bit length of one DSM block payload (104 bits in current OSNMA). -/
  blockPayloadBits : ℕ
  /-- Every DSM block carries a strictly positive number of payload bits. -/
  blockPayloadBits_pos : 0 < blockPayloadBits

namespace DsmFraming

/-- Total bit width of one HKROOT message. -/
def hkrootWidth (f : DsmFraming) : ℕ :=
  f.nmaHeaderBits + f.dsmIdBits + f.bidBits + f.blockPayloadBits

/-- Maximum number of distinct DSM blocks addressable by `f.bidBits` bits (`2 ^ bidBits`). -/
def maxBlocks (f : DsmFraming) : ℕ :=
  2 ^ f.bidBits

/-- Maximum total DSM payload capacity across all addressable blocks (`2 ^ bidBits * payload`). -/
def maxCapacity (f : DsmFraming) : ℕ :=
  f.maxBlocks * f.blockPayloadBits

/-- Minimum number of DSM blocks required to carry `payload` bits (`⌈payload / blockWidth⌉`). -/
def blocksNeeded (f : DsmFraming) (payload : ℕ) : ℕ :=
  (payload + f.blockPayloadBits - 1) / f.blockPayloadBits

/-- Total DSM bit length (including padding to a whole number of blocks) for `payload` bits. -/
def dsmLength (f : DsmFraming) (payload : ℕ) : ℕ :=
  f.blockPayloadBits * f.blocksNeeded payload

/-- Padding bit length added to round `payload` up to a multiple of `f.blockPayloadBits`. -/
def paddingBits (f : DsmFraming) (payload : ℕ) : ℕ :=
  f.dsmLength payload - payload

/-- Predicate asserting that an item of `itemBits` bits plus `overhead` bits of metadata/auxiliary
material fits inside `f.maxCapacity` bits. -/
def fits (f : DsmFraming) (overhead itemBits : ℕ) : Prop :=
  overhead + itemBits ≤ f.maxCapacity

instance (f : DsmFraming) (overhead itemBits : ℕ) : Decidable (f.fits overhead itemBits) :=
  inferInstanceAs (Decidable (overhead + itemBits ≤ f.maxCapacity))

/-- Exact maximum item bit length that fits alongside `overhead` bits (saturating at 0 when
`f.maxCapacity < overhead`). -/
def maxItemBits (f : DsmFraming) (overhead : ℕ) : ℕ :=
  f.maxCapacity - overhead

/-- `f.maxBlocks` is always strictly positive. -/
theorem maxBlocks_pos (f : DsmFraming) : 0 < f.maxBlocks := by
  unfold maxBlocks
  positivity

/-- `f.maxCapacity` is always strictly positive. -/
theorem maxCapacity_pos (f : DsmFraming) : 0 < f.maxCapacity :=
  Nat.mul_pos f.maxBlocks_pos f.blockPayloadBits_pos

/-- Zero payload requires zero DSM blocks. -/
@[simp] theorem blocksNeeded_zero (f : DsmFraming) : f.blocksNeeded 0 = 0 := by
  unfold blocksNeeded
  have h := f.blockPayloadBits_pos
  exact Nat.div_eq_of_lt (by omega)

/-- `blocksNeeded` is monotone in payload length. -/
@[gcongr]
theorem blocksNeeded_mono (f : DsmFraming) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    f.blocksNeeded p₁ ≤ f.blocksNeeded p₂ := by
  unfold blocksNeeded
  exact Nat.div_le_div_right (by omega)

/-- `dsmLength` is monotone in payload length. -/
@[gcongr]
theorem dsmLength_mono (f : DsmFraming) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    f.dsmLength p₁ ≤ f.dsmLength p₂ :=
  Nat.mul_le_mul_left _ (f.blocksNeeded_mono h)

/-- Ceiling-division characterization: `blocksNeeded f payload ≤ k ↔ payload ≤ k * blockWidth`. -/
theorem blocksNeeded_le_iff (f : DsmFraming) (payload k : ℕ) :
    f.blocksNeeded payload ≤ k ↔ payload ≤ k * f.blockPayloadBits := by
  unfold blocksNeeded
  have hw := f.blockPayloadBits_pos
  rw [Nat.div_le_iff_le_mul_add_pred hw, Nat.mul_comm f.blockPayloadBits k]
  omega

/-- Exact equivalence between `blocksNeeded` and rational `Nat.ceil (payload / blockWidth)`. -/
theorem blocksNeeded_eq_ceil (f : DsmFraming) (payload : ℕ) :
    f.blocksNeeded payload = ⌈((payload : ℚ) / (f.blockPayloadBits : ℚ))⌉₊ := by
  symm
  have hw_pos : (0 : ℚ) < (f.blockPayloadBits : ℚ) := by
    exact_mod_cast f.blockPayloadBits_pos
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hw_pos]
    have hle : payload ≤ f.blocksNeeded payload * f.blockPayloadBits :=
      (f.blocksNeeded_le_iff payload (f.blocksNeeded payload)).mp le_rfl
    exact_mod_cast hle
  · rw [f.blocksNeeded_le_iff]
    have hceil : (payload : ℚ) / (f.blockPayloadBits : ℚ) ≤
        (⌈((payload : ℚ) / (f.blockPayloadBits : ℚ))⌉₊ : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hw_pos] at hceil
    exact_mod_cast hceil

/-- `dsmLength` always covers `payload` with padding strictly less than one block. -/
theorem payload_le_dsmLength (f : DsmFraming) (payload : ℕ) :
    payload ≤ f.dsmLength payload := by
  unfold dsmLength
  rw [Nat.mul_comm]
  exact (f.blocksNeeded_le_iff payload (f.blocksNeeded payload)).mp le_rfl

/-- Padding is always strictly less than one DSM block payload. -/
theorem paddingBits_lt (f : DsmFraming) (payload : ℕ) :
    f.paddingBits payload < f.blockPayloadBits := by
  unfold paddingBits dsmLength
  have hw := f.blockPayloadBits_pos
  by_cases hp : payload = 0
  · subst hp
    simp [hw]
  · have hpos : 0 < f.blocksNeeded payload := by
      unfold blocksNeeded
      exact Nat.div_pos (by omega) hw
    have hlt : f.blocksNeeded payload - 1 < f.blocksNeeded payload := by omega
    have hnot : ¬ payload ≤ (f.blocksNeeded payload - 1) * f.blockPayloadBits := by
      rw [← f.blocksNeeded_le_iff]
      omega
    have hmul : f.blockPayloadBits * f.blocksNeeded payload =
        (f.blocksNeeded payload - 1) * f.blockPayloadBits + f.blockPayloadBits := by
      calc
        f.blockPayloadBits * f.blocksNeeded payload
            = f.blocksNeeded payload * f.blockPayloadBits := Nat.mul_comm _ _
        _ = (f.blocksNeeded payload - 1 + 1) * f.blockPayloadBits := by
            rw [Nat.sub_add_cancel hpos]
        _ = (f.blocksNeeded payload - 1) * f.blockPayloadBits + f.blockPayloadBits := by
            rw [Nat.add_mul, one_mul]
    omega

/-- Total DSM length splits cleanly into payload plus padding. -/
theorem payload_add_paddingBits (f : DsmFraming) (payload : ℕ) :
    payload + f.paddingBits payload = f.dsmLength payload :=
  Nat.add_sub_of_le (f.payload_le_dsmLength payload)

/-- Feasibility is equivalent to requiring at most `f.maxBlocks` DSM blocks. -/
theorem fits_iff_blocksNeeded_le (f : DsmFraming) (overhead itemBits : ℕ) :
    f.fits overhead itemBits ↔ f.blocksNeeded (overhead + itemBits) ≤ f.maxBlocks := by
  unfold fits maxCapacity
  exact (f.blocksNeeded_le_iff (overhead + itemBits) f.maxBlocks).symm

/-- Feasibility is equivalent to total padded DSM length fitting within `f.maxCapacity`. -/
theorem fits_iff_dsmLength_le (f : DsmFraming) (overhead itemBits : ℕ) :
    f.fits overhead itemBits ↔ f.dsmLength (overhead + itemBits) ≤ f.maxCapacity := by
  rw [f.fits_iff_blocksNeeded_le]
  unfold dsmLength maxCapacity
  rw [Nat.mul_comm f.maxBlocks f.blockPayloadBits]
  exact (Nat.mul_le_mul_left_iff f.blockPayloadBits_pos).symm

/-- When `overhead ≤ f.maxCapacity`, feasibility holds iff `itemBits ≤ f.maxItemBits overhead`. -/
theorem fits_iff_le_maxItemBits (f : DsmFraming) {overhead : ℕ}
    (h : overhead ≤ f.maxCapacity) (itemBits : ℕ) :
    f.fits overhead itemBits ↔ itemBits ≤ f.maxItemBits overhead := by
  unfold fits maxItemBits
  omega

/-- If `itemBits` exceeds `f.maxItemBits overhead`, the item cannot fit in `f`. -/
theorem not_fits_of_gt_maxItemBits (f : DsmFraming) {overhead itemBits : ℕ}
    (h : f.maxItemBits overhead < itemBits) : ¬ f.fits overhead itemBits := by
  unfold fits maxItemBits at *
  omega

/-- Total transmission duration in seconds for a DSM payload transmitted at one block per
subframe (`30` seconds/subframe, `main.tex:L280, L335–354`). -/
def transmissionSeconds (f : DsmFraming) (payload : ℕ) : ℕ :=
  (pagesPerSubframe * secondsPerPage) * f.blocksNeeded payload

/-- HKROOT width is the sum of its four field widths. -/
theorem hkrootWidth_eq (f : DsmFraming) :
    f.hkrootWidth = f.nmaHeaderBits + f.dsmIdBits + f.bidBits + f.blockPayloadBits := by rfl

/-- Maximum addressable DSM blocks equal `2 ^ f.bidBits`. -/
theorem maxBlocks_eq (f : DsmFraming) : f.maxBlocks = 2 ^ f.bidBits := by rfl

/-- Maximum total DSM capacity equals `2 ^ f.bidBits * f.blockPayloadBits`. -/
theorem maxCapacity_eq (f : DsmFraming) :
    f.maxCapacity = 2 ^ f.bidBits * f.blockPayloadBits := by rfl

/-- Exact feasibility characterization in terms of `f.maxCapacity`. -/
theorem fits_iff (f : DsmFraming) (overhead itemBits : ℕ) :
    f.fits overhead itemBits ↔ overhead + itemBits ≤ f.maxCapacity := by rfl

/-- `f.blocksNeeded payload` equals `(payload + f.blockPayloadBits - 1) / f.blockPayloadBits`. -/
theorem blocksNeeded_eq (f : DsmFraming) (payload : ℕ) :
    f.blocksNeeded payload = (payload + f.blockPayloadBits - 1) / f.blockPayloadBits := by rfl

/-- `f.dsmLength payload` equals `f.blockPayloadBits * f.blocksNeeded payload`. -/
theorem dsmLength_eq (f : DsmFraming) (payload : ℕ) :
    f.dsmLength payload = f.blockPayloadBits * f.blocksNeeded payload := by rfl

/-- Transmission duration in seconds equals `30 * f.blocksNeeded payload`. -/
theorem transmissionSeconds_eq (f : DsmFraming) (payload : ℕ) :
    f.transmissionSeconds payload = 30 * f.blocksNeeded payload := by rfl

end DsmFraming

/-! ### Current Galileo OSNMA Framing (`main.tex:L341–354, L612`) -/

/-- Current Galileo OSNMA HKROOT / DSM framing specification (Table 1, `main.tex:L349`):
8-bit NMA header, 4-bit DSM ID, 4-bit BID, and 104-bit DSM block payload. -/
def osnmaFraming : DsmFraming where
  nmaHeaderBits := 8
  dsmIdBits := 4
  bidBits := 4
  blockPayloadBits := 104
  blockPayloadBits_pos := by decide

/-- The OSNMA NMA header is 8 bits wide (`main.tex:L349`). -/
@[simp] theorem osnmaFraming_nmaHeaderBits : osnmaFraming.nmaHeaderBits = 8 := by decide

/-- The OSNMA DSM ID field is 4 bits wide (`main.tex:L349`). -/
@[simp] theorem osnmaFraming_dsmIdBits : osnmaFraming.dsmIdBits = 4 := by decide

/-- The OSNMA DSM Block ID (`BID`) field is 4 bits wide (`main.tex:L349`). -/
@[simp] theorem osnmaFraming_bidBits : osnmaFraming.bidBits = 4 := by decide

/-- Each OSNMA HKROOT message is 120 bits wide (`main.tex:L349`). -/
@[simp] theorem osnmaFraming_hkrootWidth : osnmaFraming.hkrootWidth = 120 := by decide

/-- A 4-bit BID addresses at most 16 DSM blocks (`main.tex:L339, L612`). -/
@[simp] theorem osnmaFraming_maxBlocks : osnmaFraming.maxBlocks = 16 := by decide

/-- The 16 DSM blocks of 104 bits provide 1664 bits of maximum DSM capacity (`main.tex:L612`). -/
@[simp] theorem osnmaFraming_maxCapacity : osnmaFraming.maxCapacity = 1664 := by decide

/-- The OSNMA DSM block payload width is 104 bits (`main.tex:L349`). -/
@[simp] theorem osnmaFraming_blockPayloadBits : osnmaFraming.blockPayloadBits = 104 := by decide

/-! ### Appendix A (Table 6) OSNMA ICD Length and Tag-Count Formulas -/

/-- DSM-PKR message length $l_{DP}$ in bits (`main.tex:L667`, Appendix A Table 6):
$104 \cdot \lceil (1040 + l_{NPK}) / 104 \rceil$, where 1040 bits consist of 16-bit DSM-PKR
metadata plus the 1024-bit Merkle tree authentication path. -/
def dsmPkrLength (lNPK : ℕ) : ℕ :=
  osnmaFraming.dsmLength (1040 + lNPK)

/-- `dsmPkrLength` matches the literal Appendix A Table 6 ceiling formula (`main.tex:L667`). -/
theorem dsmPkrLength_eq_ceil (lNPK : ℕ) :
    dsmPkrLength lNPK = 104 * ⌈(((1040 + lNPK : ℕ) : ℚ) / 104)⌉₊ := by
  unfold dsmPkrLength DsmFraming.dsmLength
  rw [osnmaFraming.blocksNeeded_eq_ceil]
  rfl

/-- Appendix A Table 6 range theorem for DSM-PKR (`main.tex:L667–668`):
for $264 \le l_{NPK} \le 536$, $1352 \le l_{DP} \le 1664$. -/
theorem dsmPkrLength_bounds {lNPK : ℕ} (hlo : 264 ≤ lNPK) (hhi : lNPK ≤ 536) :
    1352 ≤ dsmPkrLength lNPK ∧ dsmPkrLength lNPK ≤ 1664 := by
  constructor
  · calc
      1352 = dsmPkrLength 264 := by decide
      _ ≤ dsmPkrLength lNPK := osnmaFraming.dsmLength_mono (by omega)
  · calc
      dsmPkrLength lNPK ≤ dsmPkrLength 536 := osnmaFraming.dsmLength_mono (by omega)
      _ = 1664 := by decide

/-- Sharpness of the Appendix A Table 6 DSM-PKR endpoints (`lNPK = 264` and `lNPK = 536`). -/
theorem dsmPkrLength_endpoints :
    dsmPkrLength 264 = 1352 ∧ dsmPkrLength 536 = 1664 := by
  decide

/-- Exact DSM-PKR public-key capacity in current OSNMA (with 16-bit metadata + 1024-bit Merkle
path): a public key fits iff $l_{NPK} \le 624$ bits. -/
theorem dsmPkr_fits_iff (lNPK : ℕ) :
    osnmaFraming.fits 1040 lNPK ↔ lNPK ≤ 624 := by
  rw [osnmaFraming.fits_iff_le_maxItemBits (by decide)]
  rfl

/-- Exact DSM-PKR capacity if the 1024-bit Merkle authentication path is omitted (16-bit metadata
only): a public key fits iff $l_{NPK} \le 1648$ bits (`main.tex:L618`). -/
theorem dsmPkr_fits_without_merkle_iff (lNPK : ℕ) :
    osnmaFraming.fits 16 lNPK ↔ lNPK ≤ 1648 := by
  rw [osnmaFraming.fits_iff_le_maxItemBits (by decide)]
  rfl

/-- DSM-KROOT message length $l_{DK}$ in bits (`main.tex:L670`, Appendix A Table 6):
$104 \cdot \lceil 1 + (l_K + l_{DS}) / 104 \rceil$, where the leading block carries 104 bits of
DSM-KROOT metadata. -/
def dsmKrootLength (lK lDS : ℕ) : ℕ :=
  osnmaFraming.dsmLength (104 + lK + lDS)

/-- `dsmKrootLength` matches the literal Appendix A Table 6 ceiling formula (`main.tex:L670`). -/
theorem dsmKrootLength_eq_ceil (lK lDS : ℕ) :
    dsmKrootLength lK lDS = 104 * ⌈(1 : ℚ) + (((lK + lDS : ℕ) : ℚ) / 104)⌉₊ := by
  unfold dsmKrootLength DsmFraming.dsmLength
  rw [osnmaFraming.blocksNeeded_eq_ceil]
  have hrat : (((104 + lK + lDS : ℕ) : ℚ) / 104) = (1 : ℚ) + (((lK + lDS : ℕ) : ℚ) / 104) := by
    push_cast
    ring
  rw [osnmaFraming_blockPayloadBits]
  simp only [Nat.cast_ofNat, hrat]

/-- Appendix A Table 6 range theorem for DSM-KROOT (`main.tex:L670–673`):
for $96 \le l_K \le 256$ and $512 \le l_{DS} \le 1056$, $728 \le l_{DK} \le 1456$. -/
theorem dsmKrootLength_bounds {lK lDS : ℕ}
    (hKlo : 96 ≤ lK) (hKhi : lK ≤ 256) (hDSlo : 512 ≤ lDS) (hDShi : lDS ≤ 1056) :
    728 ≤ dsmKrootLength lK lDS ∧ dsmKrootLength lK lDS ≤ 1456 := by
  constructor
  · calc
      728 = dsmKrootLength 96 512 := by decide
      _ ≤ dsmKrootLength lK lDS := osnmaFraming.dsmLength_mono (by omega)
  · calc
      dsmKrootLength lK lDS ≤ dsmKrootLength 256 1056 := osnmaFraming.dsmLength_mono (by omega)
      _ = 1456 := by decide

/-- Sharpness of the Appendix A Table 6 DSM-KROOT endpoints (`(96, 512)` and `(256, 1056)`). -/
theorem dsmKrootLength_endpoints :
    dsmKrootLength 96 512 = 728 ∧ dsmKrootLength 256 1056 = 1456 := by
  decide

/-- Exact DSM-KROOT capacity in current OSNMA (16 blocks = 1664 bits, 104-bit metadata):
a key-signature pair `(lK, lDS)` fits iff `lK + lDS ≤ 1560`. -/
theorem dsmKroot_fits_iff (lK lDS : ℕ) :
    osnmaFraming.fits (104 + lK) lDS ↔ lK + lDS ≤ 1560 := by
  unfold DsmFraming.fits
  rw [osnmaFraming_maxCapacity]
  omega

/-- At the largest standard TESLA key length $l_K = 256$ bits (`main.tex:L622, L671`), the maximum
digital signature length fitting in 16 DSM blocks is exactly 1304 bits. -/
theorem dsmKroot_fits_256_iff (lDS : ℕ) :
    osnmaFraming.fits (104 + 256) lDS ↔ lDS ≤ 1304 := by
  rw [dsmKroot_fits_iff]
  omega

/-- Number of authentication tags $n_t$ per 480-bit MACK message (`main.tex:L675`, Table 6):
$\lfloor (480 - l_K) / (l_T + 16) \rfloor$, using integer floor division (see README
Formalization Notes regarding the `\lfloor ... \rceil` typesetting in Table 6). -/
def mackTagCount (lK lT : ℕ) : ℕ :=
  (mackBits - lK) / (lT + 16)

/-- `mackTagCount` equals rational floor $\lfloor (480 - l_K) / (l_T + 16) \rfloor$ whenever
$l_K \le 480$. -/
theorem mackTagCount_eq_floor {lK : ℕ} (hK : lK ≤ mackBits) (lT : ℕ) :
    mackTagCount lK lT = ⌊(((mackBits : ℚ) - (lK : ℚ)) / ((lT : ℚ) + 16))⌋₊ := by
  unfold mackTagCount
  have hsub : ((mackBits - lK : ℕ) : ℚ) = (mackBits : ℚ) - (lK : ℚ) := Nat.cast_sub hK
  have hdenNat : ((lT + 16 : ℕ) : ℚ) = (lT : ℚ) + 16 := by push_cast; rfl
  rw [← hsub, ← hdenNat]
  apply le_antisymm
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
    have hmul : (mackBits - lK) / (lT + 16) * (lT + 16) ≤ mackBits - lK :=
      Nat.div_mul_le_self _ _
    exact_mod_cast hmul
  · by_contra hlt
    push Not at hlt
    have hge : (mackBits - lK) / (lT + 16) + 1 ≤
        ⌊((mackBits - lK : ℕ) : ℚ) / ((lT + 16 : ℕ) : ℚ)⌋₊ := hlt
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)] at hge
    have hnat : ((mackBits - lK) / (lT + 16) + 1) * (lT + 16) ≤ mackBits - lK := by
      exact_mod_cast hge
    have hstrict : mackBits - lK < ((mackBits - lK) / (lT + 16) + 1) * (lT + 16) := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm]
      have hdm := Nat.div_add_mod (mackBits - lK) (lT + 16)
      have hmod := Nat.mod_lt (mackBits - lK) (show 0 < lT + 16 by omega)
      omega
    omega

/-- Appendix A Table 6 range theorem for MACK tag counts (`main.tex:L671–675`):
for $96 \le l_K \le 256$ and $20 \le l_T \le 40$, $4 \le n_t \le 10$. -/
theorem mackTagCount_bounds {lK lT : ℕ}
    (hKlo : 96 ≤ lK) (hKhi : lK ≤ 256) (hTlo : 20 ≤ lT) (hThi : lT ≤ 40) :
    4 ≤ mackTagCount lK lT ∧ mackTagCount lK lT ≤ 10 := by
  unfold mackTagCount mackBits
  have hden_pos : 0 < lT + 16 := by omega
  constructor
  · rw [Nat.le_div_iff_mul_le hden_pos]
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hden_pos]
    omega

/-- Sharpness of the Appendix A Table 6 MACK tag-count endpoints. -/
theorem mackTagCount_endpoints :
    mackTagCount 256 40 = 4 ∧ mackTagCount 96 20 = 10 := by
  decide

/-! ### Cryptographic Agility Reserved Code Points (§2.3, §5, §6) -/

/-- Currently assigned 4-bit `NPKT` values (`1, 3, 4`) in DSM-PKR (`main.tex:L359, L552`). -/
def npktAssigned : Finset (Fin 16) := {1, 3, 4}

/-- Reserved (free) 4-bit `NPKT` values available for cryptographic agility (`main.tex:L359,
L552, L574`). -/
def npktReserved : Finset (Fin 16) := Finset.univ \ npktAssigned

/-- Currently reserved 4-bit `KS` (key size) values (`9..15`) in DSM-KROOT (`main.tex:L368`). -/
def ksReserved : Finset (Fin 16) := Finset.univ.filter fun x => 9 ≤ x.val

/-- Currently reserved 4-bit `TS` (tag size) values (`0..4` and `10..15`) in DSM-KROOT
(`main.tex:L369`). -/
def tsReserved : Finset (Fin 16) := Finset.univ.filter fun x => x.val ≤ 4 ∨ 10 ≤ x.val

/-- Exactly 13 of the 16 `NPKT` code points are reserved and available for cryptographic agility
without modifying the field width (`main.tex:L359, L552, L574`). -/
theorem card_npktReserved : npktReserved.card = 13 := by
  decide

/-- Exactly 7 of the 16 `KS` code points (`9..15`) are reserved (`main.tex:L368`). -/
theorem card_ksReserved : ksReserved.card = 7 := by
  decide

/-- Exactly 11 of the 16 `TS` code points (`0..4, 10..15`) are reserved (`main.tex:L369`). -/
theorem card_tsReserved : tsReserved.card = 11 := by
  decide

end Papers.arxiv_2312_11080
