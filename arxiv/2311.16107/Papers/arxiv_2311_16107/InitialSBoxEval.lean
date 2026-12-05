module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Awais Ahmed Qarni, "An
   Innovative Design of Substitution Box Using Trigonometric Transformation", arXiv:2311.16107,
   https://arxiv.org/abs/2311.16107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16107.SwarEngines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Evaluation of `Initial S-Box` (`arXiv:2311.16107`)

This module performs pure-kernel (`decide +kernel`, standard Lean axioms only) evaluation of the
concrete `16 × 16` `Initial S-Box` tabulated in `paper.md`
(lines 175–195), confirming valid claims and proving concrete disproofs where claims disagree with
the tabulated S-box:

1. **Bijectivity & SPN soundness (Section a)**: `initialSBoxByte_bijective`,
   `initialSBox_bijective`, `initialSBoxPerm`, `initialSBox_spn_bijective`.
2. **Fixed points & opposite fixed points (Section c disproof)**: `initialSBoxByte_fixed_77`,
   `initialSBoxByte_fixed_203`, `initialSBox_not_fixedPointFree`, `initialSBox_fixedPoints_eq`,
   `initialSBox_card_fixedPoints` (`2`), `initialSBox_oppositeFixedPoints_eq` (`{195}`).
3. **Coordinate nonlinearities (Section b / Table 3 disproof)**:
   `initialSBox_coordNonlinearity` (`[106, 106, 106, 106, 106, 106, 104, 108]`),
   `initialSBox_avgCoordNonlinearity` (`106`), `initialSBox_coordNonlinearity_ne_paperNlValues`.
4. **Strict Avalanche Criterion (Section d exact confirmation)**:
   `initialSBox_sacCount_eq_matrix`, `initialSBox_sacEntry_matches_paper` (all 64 entries match
   to exact 4-decimal half-up rounding under the nibble-swapped row permutation `(r + 4) % 8`),
   `initialSBox_avgSac` (`2075 / 4096`).
5. **Bit Independence Criterion — BIC-SAC (Section e & Fig. 7 exact confirmation)**:
   `initialSBox_bicSacCount_eq_matrix`, `initialSBox_bicSacEntry_matches_paper` (all 64 entries
   match to exact 4-decimal rounding), `initialSBox_avgBicSac` (`3631 / 7168`),
   `initialSBox_avgBicSac_matches_paper` (`0.5066`).
6. **DDT witness & Algebraic degree / ANF counts (Section g & Introduction)**:
   `initialSBox_ddt_250_71` (`= 12`), `initialSBox_differentialUniformity_ge_12`,
   `initialSBox_coord_algebraicDegree` (all 8 coordinates achieve optimal degree `7`),
   `initialSBox_coord_anfNonzeroCount` (`[128, 126, 119, 126, 133, 123, 114, 119]`).
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Cslib.Crypto.SPN Finset

/-! ### 1. Direct `BTree` and Bit-Packed Representations of `Initial S-Box` -/

/-- Direct depth-8 identity tree `0, 1, ..., 255`. -/
@[expose] def idTree8 : BTree ℕ 8 := BTree.rangeAux 8 0

/-- Lookup in `idTree8` equals `(equivFin 8 x : ℕ)`. -/
theorem idTree8_get (x : BitString 8) : idTree8.get x = (BitString.equivFin 8 x : ℕ) := by
  simpa [idTree8] using BTree.rangeAux_get 8 0 x

/-- Direct literal `BTree ℕ 8` representation of `Initial S-Box` (`paper.md`, lines 175–195). -/
@[expose] def initialSBoxTree : BTree ℕ 8 := BTree.ofRows16
  (BTree.ofRow16  90 125 131 229  72 224 159  94 251  75 198 134 194  22   0  96)
  (BTree.ofRow16 123 223 184 139  79  65 190 176 221 187 147 234 255 105  78 186)
  (BTree.ofRow16 191 231   6  41  48 197 178 100 136 200 166  17  66  93  59 216)
  (BTree.ofRow16  87 172 133  10  51 157 246  21 103 126  67 189 161 168 237 236)
  (BTree.ofRow16  61  88 104  54  99  95 179 114  81 233 116  39 217  77 146  69)
  (BTree.ofRow16  16 204 111 218 177 155 115 253 112 199 106 152  30  80 244  20)
  (BTree.ofRow16 148  37 240  57 135 108  45  83 193  49 130 248  18  91 205 174)
  (BTree.ofRow16 232 144 128  11 109 127  31 206 230  19  44  26  84 141 165  97)
  (BTree.ofRow16   9 219 211  55 110  38  74  28 208  33  56 150  62 122 167  42)
  (BTree.ofRow16 215 242 137 118  92  50 202 196 183 163 169  14 188 214 192 124)
  (BTree.ofRow16 254 250 252  52  15 132 207  63  23 173 113 195 235 247   7 241)
  (BTree.ofRow16  58  64   4 119 162   8 154 101  89 243  27  40  46 149  71  24)
  (BTree.ofRow16 145 143 175  60 117   3 164  32 129 182   1 203  70 170  85 120)
  (BTree.ofRow16 220 171  53  76 209 156   5 140  43  13 151 153  29  98 226 245)
  (BTree.ofRow16 185 121 239   2 225 102  73 201 181 212 142  86 213 238  35  47)
  (BTree.ofRow16 107  34 158  68  25 210  12  36 227 160 138 249 228  82 222 180)

/-- Direct literal `BTree ℕ 8` representation of the inverse of `Initial S-Box`. -/
@[expose] def initialSBoxInvTree : BTree ℕ 8 := BTree.ofRows16
  (BTree.ofRow16  14 202 227 197 178 214  34 174 181 128  51 115 246 217 155 164)
  (BTree.ofRow16  80  43 108 121  95  55  13 168 191 244 123 186 135 220  92 118)
  (BTree.ofRow16 199 137 241 238 247  97 133  75 187  35 143 216 122 102 188 239)
  (BTree.ofRow16  36 105 149  52 163 210  67 131 138  99 176  46 195  64 140 167)
  (BTree.ofRow16 177  21  44  58 243  79 204 190   4 230 134   9 211  77  30  20)
  (BTree.ofRow16  93  72 253 103 124 206 235  48  65 184   0 109 148  45   7  69)
  (BTree.ofRow16  15 127 221  68  39 183 229  56  66  29  90 240 101 116 132  82)
  (BTree.ofRow16  88 170  71  86  74 196 147 179 207 225 141  16 159   1  57 117)
  (BTree.ofRow16 114 200 106   2 165  50  11 100  40 146 250  19 215 125 234 193)
  (BTree.ofRow16 113 192  78  26  96 189 139 218  91 219 182  85 213  53 242   6)
  (BTree.ofRow16 249  60 180 153 198 126  42 142  61 154 205 209  49 169 111 194)
  (BTree.ofRow16  23  84  38  70 255 232 201 152  18 224  31  25 156  59  22  32)
  (BTree.ofRow16 158 104  12 171 151  37  10  89  41 231 150 203  81 110 119 166)
  (BTree.ofRow16 136 212 245 130 233 236 157 144  47  76  83 129 208  24 254  17)
  (BTree.ofRow16   5 228 222 248 252   3 120  33 112  73  27 172  63  62 237 226)
  (BTree.ofRow16  98 175 145 185  94 223  54 173 107 251 161   8 162  87 160  28)

/-- `initialSBoxTree.toList` equals `initialSBoxTable` verbatim. -/
theorem initialSBoxTree_toList : initialSBoxTree.toList = initialSBoxTable := by decide +kernel

/-- `initialSBoxInvTree.toList` equals `initialSBoxInvTable` verbatim. -/
theorem initialSBoxInvTree_toList : initialSBoxInvTree.toList = initialSBoxInvTable := by
  decide +kernel

/-- Every leaf of `initialSBoxTree` is strictly less than `256`. -/
theorem initialSBoxTree_lt (x : BitString 8) : initialSBoxTree.get x < 256 := by
  have hall : initialSBoxTree.all (fun v ↦ decide (v < 256)) = true := by decide +kernel
  exact of_decide_eq_true ((BTree.all_eq_true_iff _ _).mp hall x)

/-- Every leaf of `initialSBoxInvTree` is strictly less than `256`. -/
theorem initialSBoxInvTree_lt (x : BitString 8) : initialSBoxInvTree.get x < 256 := by
  have hall : initialSBoxInvTree.all (fun v ↦ decide (v < 256)) = true := by decide +kernel
  exact of_decide_eq_true ((BTree.all_eq_true_iff _ _).mp hall x)

/-- `initialSBoxTree.get x` equals `(initialSBoxByte (equivFin 8 x) : ℕ)`. -/
theorem initialSBoxTree_get (x : BitString 8) :
    initialSBoxTree.get x = (initialSBoxByte (BitString.equivFin 8 x) : ℕ) := by
  have hlt := initialSBoxTree_lt x
  have hget : initialSBoxTable.getD (BitString.equivFin 8 x : ℕ) 0 = initialSBoxTree.get x := by
    rw [← initialSBoxTree_toList, BTree.toList_getD]
  change initialSBoxTree.get x = initialSBoxTable.getD (BitString.equivFin 8 x : ℕ) 0 % 256
  rw [hget, Nat.mod_eq_of_lt hlt]

/-- `initialSBoxTree.get x` equals `(equivFin 8 (initialSBox x) : ℕ)`. -/
theorem initialSBoxTree_get_eq_equivFin (x : BitString 8) :
    initialSBoxTree.get x = (BitString.equivFin 8 (initialSBox x) : ℕ) := by
  rw [initialSBoxTree_get, initialSBox_apply, Equiv.apply_symm_apply]

/-- `initialSBoxInvTree.get y` equals `(initialSBoxInvByte (equivFin 8 y) : ℕ)`. -/
theorem initialSBoxInvTree_get (y : BitString 8) :
    initialSBoxInvTree.get y = (initialSBoxInvByte (BitString.equivFin 8 y) : ℕ) := by
  have hlt := initialSBoxInvTree_lt y
  have hget : initialSBoxInvTable.getD (BitString.equivFin 8 y : ℕ) 0 =
      initialSBoxInvTree.get y := by
    rw [← initialSBoxInvTree_toList, BTree.toList_getD]
  change initialSBoxInvTree.get y = initialSBoxInvTable.getD (BitString.equivFin 8 y : ℕ) 0 % 256
  rw [hget, Nat.mod_eq_of_lt hlt]

/-- `sboxCoord initialSBox j x` equals `natBit (initialSBoxTree.get x) j`. -/
theorem initialSBox_coord_eq_natBit (j : Fin 8) (x : BitString 8) :
    sboxCoord initialSBox j x = natBit (initialSBoxTree.get x) j.val := by
  rw [initialSBoxTree_get_eq_equivFin, sboxCoord_apply, natBit_eq_testBit, testBit_equivFin8]

/-- 256-bit packed truth tables of the eight output coordinate functions of `Initial S-Box`. -/
@[expose] def initialSBoxBitVec : Fin 8 → ℕ
  | 0 => 0x0911d1d79f564d376788ffd00705420fe27863da02f4bb715db5682b373b034e
  | 1 => 0x6527ec2c65023a26565979d32b6bf87e0be8b490166c48f807595447de5b3fc5
  | 2 => 0xd0ccbf2496ed525e708c63fdb99958b875f0c073d286ac29cbe724a751522cca
  | 3 => 0x4c55a4c71baba80e9d6112d79c54b4d32cf9e8681cae3227ea2ae309fb5f03d3
  | 4 => 0xe8341b039c35c219a749a58fb13b3d8e1a623a8df9f955eb0af1e85197c721c3
  | 5 => 0x9b83e137e106a2dc1a99b68f972af638c5318a6e45d40eddfb5244dbbac5812a
  | 6 => 0x79293af6e019d810438abc47e0db215691b169a467ceb7b6c741b2a2793397bb
  | 7 => 0xdf243795ccb32b472250ba6777c749066187cd154aba5240f86687639fce1d6c

/-- Each `initialSBoxBitVec j` equals the tree-packed bits of coordinate `j`. -/
theorem initialSBoxBitVec_eq_packBits (j : Fin 8) :
    initialSBoxBitVec j = (initialSBoxTree.map fun v ↦ natBit v j.val).packBits := by
  fin_cases j <;> decide +kernel

/-- Each `initialSBoxBitVec j` is strictly less than `2 ^ 256`. -/
theorem initialSBoxBitVec_lt (j : Fin 8) : initialSBoxBitVec j < 2 ^ 256 := by
  rw [initialSBoxBitVec_eq_packBits]
  exact BTree.packBits_lt _

/-- Bit `equivFin 8 x` of `initialSBoxBitVec j` equals `sboxCoord initialSBox j x`. -/
theorem initialSBoxBitVec_testBit (j : Fin 8) (x : BitString 8) :
    (initialSBoxBitVec j).testBit (BitString.equivFin 8 x : ℕ) = sboxCoord initialSBox j x := by
  rw [initialSBoxBitVec_eq_packBits, BTree.packBits_testBit, BTree.map_get,
    initialSBox_coord_eq_natBit]

/-! ### 2. Bijectivity and SPN Instantiation (Section a) -/

/-- `initialSBoxInvByte` is a left inverse of `initialSBoxByte`. -/
theorem initialSBoxInvByte_left_inv (x : Fin 256) :
    initialSBoxInvByte (initialSBoxByte x) = x := by
  have hall : (BTree.zipWith (fun v k ↦ lane 8 initialSBoxInvTree.packBytes8 v == k)
      initialSBoxTree idTree8).all id = true := by decide +kernel
  let bx := (BitString.equivFin 8).symm x
  have hbx := (BTree.all_eq_true_iff _ _).mp hall bx
  simp only [BTree.zipWith_get, id_eq, beq_iff_eq, idTree8_get] at hbx
  have hv : initialSBoxTree.get bx = (initialSBoxByte x : ℕ) := by
    simpa [bx] using initialSBoxTree_get bx
  rw [hv] at hbx
  have hinv : lane 8 initialSBoxInvTree.packBytes8 (initialSBoxByte x : ℕ) =
      (initialSBoxInvByte (initialSBoxByte x) : ℕ) := by
    let by_ := (BitString.equivFin 8).symm (initialSBoxByte x)
    have h1 := BTree.lane_packBytes8 initialSBoxInvTree by_
    have h2 := initialSBoxInvTree_get by_
    have hlt := initialSBoxInvTree_lt by_
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, land_full_mask 8 _ hlt] at h1
    simpa [by_] using h1.trans h2
  ext
  rw [← hinv, hbx]
  simp [bx]

/-- `initialSBoxInvByte` is a right inverse of `initialSBoxByte`. -/
theorem initialSBoxInvByte_right_inv (y : Fin 256) :
    initialSBoxByte (initialSBoxInvByte y) = y := by
  have hall : (BTree.zipWith (fun v k ↦ lane 8 initialSBoxTree.packBytes8 v == k)
      initialSBoxInvTree idTree8).all id = true := by decide +kernel
  let by_ := (BitString.equivFin 8).symm y
  have hby := (BTree.all_eq_true_iff _ _).mp hall by_
  simp only [BTree.zipWith_get, id_eq, beq_iff_eq, idTree8_get] at hby
  have hv : initialSBoxInvTree.get by_ = (initialSBoxInvByte y : ℕ) := by
    simpa [by_] using initialSBoxInvTree_get by_
  rw [hv] at hby
  have hf : lane 8 initialSBoxTree.packBytes8 (initialSBoxInvByte y : ℕ) =
      (initialSBoxByte (initialSBoxInvByte y) : ℕ) := by
    let bx := (BitString.equivFin 8).symm (initialSBoxInvByte y)
    have h1 := BTree.lane_packBytes8 initialSBoxTree bx
    have h2 := initialSBoxTree_get bx
    have hlt := initialSBoxTree_lt bx
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, land_full_mask 8 _ hlt] at h1
    simpa [bx] using h1.trans h2
  ext
  rw [← hf, hby]
  simp [by_]

/-- The paper's `Initial S-Box` lookup function is bijective on `Fin 256`. -/
theorem initialSBoxByte_bijective : Function.Bijective initialSBoxByte :=
  Function.bijective_iff_has_inverse.mpr
    ⟨initialSBoxInvByte, initialSBoxInvByte_left_inv, initialSBoxInvByte_right_inv⟩

/-- `Initial S-Box` packaged as a computable permutation `Equiv.Perm (BitString 8)`. -/
def initialSBoxPerm : Equiv.Perm (BitString 8) where
  toFun := initialSBox
  invFun := sboxOfFin initialSBoxInvByte
  left_inv x := by
    rw [sboxOfFin_apply, initialSBox_apply, Equiv.apply_symm_apply, initialSBoxInvByte_left_inv,
      Equiv.symm_apply_apply]
  right_inv y := by
    rw [initialSBox_apply, sboxOfFin_apply, Equiv.apply_symm_apply, initialSBoxInvByte_right_inv,
      Equiv.symm_apply_apply]

/-- The paper's `Initial S-Box` is bijective on `BitString 8` (Section a). -/
theorem initialSBox_bijective : Function.Bijective initialSBox :=
  initialSBoxPerm.bijective

/-- Multi-round SPN instantiated with `Initial S-Box` across `boxes` parallel byte lanes is a
bijection on `SPNState boxes (BitString 8)` (via `Cslib.Crypto.SPN.bijective_spnNetworkEquiv`). -/
theorem initialSBox_spn_bijective {boxes : ℕ}
    (mixLayer : Equiv.Perm (SPNState boxes (BitString 8)))
    (roundKeys : List (SPNState boxes (BitString 8)))
    (finalKey : SPNState boxes (BitString 8)) :
    Function.Bijective
      (spnNetworkEquiv (fun _ : Fin boxes ↦ initialSBoxPerm) mixLayer roundKeys finalKey) :=
  bijective_spnNetworkEquiv _ mixLayer roundKeys finalKey

/-! ### 3. Fixed Points and Opposite Fixed Points (Section c Disproof) -/

/-- Witness 1: `77` is a fixed point of `Initial S-Box` (`paper.md`, line 181, row 4 col 13). -/
theorem initialSBoxByte_fixed_77 : initialSBoxByte ⟨77, by decide⟩ = ⟨77, by decide⟩ := by
  decide +kernel

/-- Witness 2: `203` is a fixed point of `Initial S-Box` (`paper.md`, line 189, row 12 col 11). -/
theorem initialSBoxByte_fixed_203 : initialSBoxByte ⟨203, by decide⟩ = ⟨203, by decide⟩ := by
  decide +kernel

/-- **Refutation of Section c's fixed-point-free claim for `Initial S-Box`**: `Initial S-Box`
has at least one fixed point (`77` and `203`). -/
theorem initialSBox_not_fixedPointFree : ∃ x : BitString 8, initialSBox x = x := by
  refine ⟨(BitString.equivFin 8).symm ⟨77, by decide⟩, ?_⟩
  rw [initialSBox_apply, Equiv.apply_symm_apply, initialSBoxByte_fixed_77]

/-- Exact fixed-point set of `Initial S-Box`: `{77, 203}` (cardinality `2`). -/
theorem initialSBox_fixedPoints_eq :
    fixedPoints initialSBox =
      {(BitString.equivFin 8).symm ⟨77, by decide⟩,
       (BitString.equivFin 8).symm ⟨203, by decide⟩} := by
  have hall : (BTree.zipWith (fun v k ↦ (v == k) == (k == 77 || k == 203))
      initialSBoxTree idTree8).all id = true := by decide +kernel
  ext x
  have hx := (BTree.all_eq_true_iff _ _).mp hall x
  simp only [BTree.zipWith_get, id_eq, beq_iff_eq, idTree8_get,
    initialSBoxTree_get_eq_equivFin] at hx
  rw [mem_fixedPoints, mem_insert, mem_singleton]
  have hiff : (BitString.equivFin 8 (initialSBox x) : ℕ) = (BitString.equivFin 8 x : ℕ) ↔
      (BitString.equivFin 8 x : ℕ) = 77 ∨ (BitString.equivFin 8 x : ℕ) = 203 := by
    have h1 := congrArg (· = true) hx
    simpa [beq_iff_eq, Bool.or_eq_true] using h1
  constructor
  · intro heq
    have hval : (BitString.equivFin 8 (initialSBox x) : ℕ) = (BitString.equivFin 8 x : ℕ) :=
      congrArg (fun z ↦ (BitString.equivFin 8 z : ℕ)) heq
    rcases hiff.mp hval with h77 | h203
    · left; apply (BitString.equivFin 8).injective; ext; simpa using h77
    · right; apply (BitString.equivFin 8).injective; ext; simpa using h203
  · rintro (rfl | rfl)
    · rw [initialSBox_apply, Equiv.apply_symm_apply, initialSBoxByte_fixed_77]
    · rw [initialSBox_apply, Equiv.apply_symm_apply, initialSBoxByte_fixed_203]

/-- `Initial S-Box` has exactly `2` fixed points. -/
theorem initialSBox_card_fixedPoints : (fixedPoints initialSBox).card = 2 := by
  rw [initialSBox_fixedPoints_eq, Finset.card_pair]
  intro h
  have := congrArg (fun z ↦ (BitString.equivFin 8 z : ℕ)) h
  simp at this

/-- Exact opposite fixed-point set of `Initial S-Box`: `{195}` (`195 ↦ 60 = 255 ⊕ 195`). -/
theorem initialSBox_oppositeFixedPoints_eq :
    oppositeFixedPoints initialSBox = {(BitString.equivFin 8).symm ⟨195, by decide⟩} := by
  have hall : (BTree.zipWith (fun v k ↦ (v ^^^ k == 255) == (k == 195))
      initialSBoxTree idTree8).all id = true := by decide +kernel
  ext x
  have hx := (BTree.all_eq_true_iff _ _).mp hall x
  simp only [BTree.zipWith_get, id_eq, idTree8_get, initialSBoxTree_get_eq_equivFin] at hx
  have hiff : (BitString.equivFin 8 (initialSBox x) : ℕ) ^^^ (BitString.equivFin 8 x : ℕ) = 255 ↔
      (BitString.equivFin 8 x : ℕ) = 195 := by
    have h1 := congrArg (· = true) hx
    simpa [beq_iff_eq] using h1
  have hnot_val : (BitString.equivFin 8 (fun _ : Fin 8 ↦ true) : ℕ) = 255 := by
    rw [BitString.val_equivFin_eq_sum]; decide
  have hopp : initialSBox x = (fun i ↦ !x i) ↔
      (BitString.equivFin 8 (initialSBox x) : ℕ) ^^^ (BitString.equivFin 8 x : ℕ) = 255 := by
    rw [← equivFin8_add_eq_xor, ← hnot_val]
    constructor
    · intro h
      have hsum : initialSBox x + x = fun _ ↦ true := by
        funext i; rw [Pi.add_apply, h, Bool.add_eq_xor]; dsimp only; cases x i <;> rfl
      rw [hsum]
    · intro h
      have h' : initialSBox x + x = fun _ ↦ true :=
        (BitString.equivFin 8).injective (Fin.ext h)
      funext i
      have hi := congrFun h' i
      rw [Pi.add_apply, Bool.add_eq_xor] at hi
      cases h1 : initialSBox x i <;> cases h2 : x i <;> simp_all
  rw [mem_oppositeFixedPoints, mem_singleton, hopp, hiff]
  constructor
  · intro h; apply (BitString.equivFin 8).injective; ext; simpa using h
  · rintro rfl; simp

/-! ### 4. Coordinate Nonlinearities and Disproof of Table 3 (Section b) -/

private theorem maxWalshAbs_eq_of_swar (f : BooleanFunction 8) (v M a : ℕ) (hM : M < 256)
    (ha : a < 256) (hvlt : v < 2 ^ 256)
    (hv : ∀ x : BitString 8, v.testBit (BitString.equivFin 8 x : ℕ) = f x)
    (hub : checkWalshBound M (swarFwht (spread10 v)) = true)
    (hlb : ((lane 10 (swarFwht (spread10 v)) a : ℤ) - 256).natAbs = M) :
    maxWalshAbs f = M := by
  obtain ⟨hle, hhi, heq⟩ := lane_swarFwht_spread10 f v hvlt hv
  apply le_antisymm
  · rw [maxWalshAbs_le_iff]
    intro u
    rw [← heq u]
    exact natAbs_le_of_checkWalshBound M _ hM hle hhi hub _ (BitString.equivFin 8 u).isLt
  · let au := (BitString.equivFin 8).symm ⟨a, ha⟩
    have hau : (BitString.equivFin 8 au : ℕ) = a := by simp [au]
    have hwa := heq au
    rw [hau] at hwa
    rw [← hlb, hwa]
    exact natAbs_walshSum_le_maxWalshAbs f au

private theorem initialSBox_coord_maxWalshAbs (j : Fin 8) :
    maxWalshAbs (sboxCoord initialSBox j) = ([44, 44, 44, 44, 44, 44, 48, 40]).getD j.val 0 := by
  fin_cases j
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 0) 44 36 (by decide) (by decide)
      (initialSBoxBitVec_lt 0) (initialSBoxBitVec_testBit 0) (by decide +kernel) (by decide +kernel)
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 1) 44 183 (by decide) (by decide)
      (initialSBoxBitVec_lt 1) (initialSBoxBitVec_testBit 1) (by decide +kernel) (by decide +kernel)
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 2) 44 138 (by decide) (by decide)
      (initialSBoxBitVec_lt 2) (initialSBoxBitVec_testBit 2) (by decide +kernel) (by decide +kernel)
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 3) 44 161 (by decide) (by decide)
      (initialSBoxBitVec_lt 3) (initialSBoxBitVec_testBit 3) (by decide +kernel) (by decide +kernel)
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 4) 44 77 (by decide) (by decide)
      (initialSBoxBitVec_lt 4) (initialSBoxBitVec_testBit 4) (by decide +kernel) (by decide +kernel)
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 5) 44 89 (by decide) (by decide)
      (initialSBoxBitVec_lt 5) (initialSBoxBitVec_testBit 5) (by decide +kernel) (by decide +kernel)
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 6) 48 23 (by decide) (by decide)
      (initialSBoxBitVec_lt 6) (initialSBoxBitVec_testBit 6) (by decide +kernel) (by decide +kernel)
  · exact maxWalshAbs_eq_of_swar _ (initialSBoxBitVec 7) 40 48 (by decide) (by decide)
      (initialSBoxBitVec_lt 7) (initialSBoxBitVec_testBit 7) (by decide +kernel) (by decide +kernel)

/-- Exact coordinate nonlinearities of `Initial S-Box` for all 8 output bits:
`[106, 106, 106, 106, 106, 106, 104, 108]`. -/
theorem initialSBox_coordNonlinearity (j : Fin 8) :
    coordNonlinearity initialSBox j =
      ([106, 106, 106, 106, 106, 106, 104, 108]).getD j.val 0 := by
  rw [coordNonlinearity_eq, boolNonlinearity_eq_sub, initialSBox_coord_maxWalshAbs]
  fin_cases j <;> rfl

/-- Exact arithmetic mean of the eight coordinate nonlinearities of `Initial S-Box` is `106`
(neither `106.5` as in Table 3 nor `109.5` as stated in the Conclusion). -/
theorem initialSBox_avgCoordNonlinearity : avgCoordNonlinearity initialSBox = 106 := by
  rw [avgCoordNonlinearity_eq, Fin.sum_univ_eight]
  simp only [initialSBox_coordNonlinearity]
  norm_num

/-- **Refutation of Table 3 (`paper.md`, line 99) for `Initial S-Box`**: output bit `6` has
nonlinearity `104`, not `106` (and output bit `5` has `106`, not `108`). -/
theorem initialSBox_coordNonlinearity_ne_paperNlValues :
    ∃ j : Fin 8, coordNonlinearity initialSBox j ≠ paperNlValues j := by
  refine ⟨6, ?_⟩
  rw [initialSBox_coordNonlinearity]
  decide

/-! ### 5. Strict Avalanche Criterion (Section d Exact Confirmation) -/

/-- Exact tabulated SAC integer counts (out of 256) for all 64 `(i, j)` entries of
`Initial S-Box`. -/
@[expose] def initialSBoxSacMatrix : List (List ℕ) :=
  [ [116, 140, 128, 128, 128, 140, 140, 132],
    [116, 132, 132, 128, 132, 128, 148, 140],
    [120, 144, 140, 128, 144, 116, 132, 112],
    [124, 112, 116, 116, 136, 152, 116, 140],
    [112, 132, 136, 116, 116, 136, 136, 128],
    [132, 108, 128, 120, 120, 124, 132, 136],
    [140, 140, 120, 136, 140, 140, 116, 136],
    [132, 136, 152, 124, 136, 132, 136, 116] ]

/-- Bit-packed SAC count computation for `Initial S-Box` (`popcount256 (v ^^^ flip256 i v)`). -/
@[expose] def initialSBoxSacFast (i j : Fin 8) : ℕ :=
  let v := initialSBoxBitVec j
  popcount256 (v ^^^ flip256 i v)

private theorem initialSBox_sacCount_eq_fast (i j : Fin 8) :
    sacCount initialSBox i j = initialSBoxSacFast i j := by
  rw [sacCount_eq, initialSBoxSacFast,
    popcount256_eq_card _ (Nat.xor_lt_two_pow (initialSBoxBitVec_lt j) (flip256_lt i _))]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  rw [Nat.testBit_xor, testBit_flip256 i _ _ (BitString.equivFin 8 x).isLt,
    ← equivFin8_update_not x i, initialSBoxBitVec_testBit, initialSBoxBitVec_testBit]
  cases sboxCoord initialSBox j x <;> cases sboxCoord initialSBox j (Function.update x i (!x i)) <;>
    decide

/-- Exact SAC count `sacCount initialSBox i j` for every `(i, j)`. -/
theorem initialSBox_sacCount_eq_matrix (i j : Fin 8) :
    sacCount initialSBox i j = (initialSBoxSacMatrix.getD i.val []).getD j.val 0 := by
  have hall : (List.ofFn fun i : Fin 8 ↦ List.ofFn fun j : Fin 8 ↦ initialSBoxSacFast i j) =
      initialSBoxSacMatrix := by decide +kernel
  rw [initialSBox_sacCount_eq_fast, ← hall]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, ↓reduceDIte,
    Option.getD_some]

/-- **Exact confirmation of Section d's 8×8 SAC table (`paper.md`, lines 108–118)**: every one
of the 64 reported entries matches `sacEntry initialSBox ⟨(r + 4) % 8⟩ c` to within `5 × 10⁻⁵`
(exact 4-decimal half-up rounding, under the nibble-swapped row permutation `(r + 4) % 8`). -/
theorem initialSBox_sacEntry_matches_paper (r c : Fin 8) :
    |sacEntry initialSBox ⟨(r.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ c - paperSacTable r c| ≤
      (5 : ℝ) / 100000 := by
  have hint : ∀ (r c : Fin 8),
      Int.natAbs (((initialSBoxSacMatrix.getD ((r.val + 4) % 8) []).getD c.val 0 : ℤ) * 10000 -
        ((paperSacTableScaled.getD r.val []).getD c.val 0 : ℤ) * 256) ≤ 128 := by
    decide +kernel
  have h1 := hint r c
  rw [sacEntry_eq_sacCount_div, initialSBox_sacCount_eq_matrix, paperSacTable_eq]
  have hR : ((Int.natAbs
      (((initialSBoxSacMatrix.getD ((r.val + 4) % 8) []).getD c.val 0 : ℤ) * 10000 -
        ((paperSacTableScaled.getD r.val []).getD c.val 0 : ℤ) * 256) : ℕ) : ℝ) ≤ 128 := by
    exact_mod_cast h1
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hR
  push_cast at hR
  have hdiff :
      (((initialSBoxSacMatrix.getD ((r.val + 4) % 8) []).getD c.val 0 : ℕ) : ℝ) / (2 : ℝ) ^ 8 -
      (((paperSacTableScaled.getD r.val []).getD c.val 0 : ℕ) : ℝ) / 10000 =
      ((((initialSBoxSacMatrix.getD ((r.val + 4) % 8) []).getD c.val 0 : ℕ) : ℝ) * 10000 -
        (((paperSacTableScaled.getD r.val []).getD c.val 0 : ℕ) : ℝ) * 256) / 2560000 := by
    ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2560000)]
  linarith

/-- Exact average SAC value of `Initial S-Box`: `2075 / 4096` (`= 8300 / 16384 ≈ 0.5065918`). -/
theorem initialSBox_avgSac : avgSac initialSBox = (2075 : ℝ) / 4096 := by
  have hsum : ∑ i : Fin 8, ∑ j : Fin 8, (initialSBoxSacMatrix.getD i.val []).getD j.val 0 =
      8300 := by
    decide +kernel
  rw [avgSac_eq]
  have hrew : ∀ i j : Fin 8,
      sacEntry initialSBox i j =
        ((initialSBoxSacMatrix.getD i.val []).getD j.val 0 : ℝ) / 256 := fun i j ↦ by
    rw [sacEntry_eq_sacCount_div, initialSBox_sacCount_eq_matrix]; norm_num
  simp_rw [hrew, ← sum_div]
  have hsumR :
      (∑ i : Fin 8, ∑ j : Fin 8, ((initialSBoxSacMatrix.getD i.val []).getD j.val 0 : ℝ)) =
        8300 := by
    exact_mod_cast hsum
  rw [hsumR]
  norm_num

/-! ### 6. Bit Independence Criterion — BIC-SAC (Section e & Fig. 7 Exact Confirmation) -/

/-- Exact 8×8 integer BIC-SAC count matrix (out of `8 × 256 = 2048`) for `Initial S-Box`. -/
@[expose] def initialSBoxBicSacMatrix : List (List ℕ) :=
  [ [   0, 1080, 1056, 1020, 1032, 1060, 1072, 1024],
    [1080,    0, 1024, 1052,  968, 1020, 1068, 1028],
    [1056, 1024,    0,  992, 1028,  992, 1040, 1008],
    [1020, 1052,  992,    0, 1060, 1024, 1076, 1000],
    [1032,  968, 1028, 1060,    0, 1056, 1024, 1076],
    [1060, 1020,  992, 1024, 1056,    0, 1056, 1048],
    [1072, 1068, 1040, 1076, 1024, 1056,    0, 1064],
    [1024, 1028, 1008, 1000, 1076, 1048, 1064,    0] ]

/-- Bit-packed total BIC-SAC count for output bit pair `(j, k)` of `Initial S-Box`. -/
@[expose] def initialSBoxBicSacFast (j k : Fin 8) : ℕ :=
  if j = k then 0 else
  let v := initialSBoxBitVec j ^^^ initialSBoxBitVec k
  popcount256 (v ^^^ flip256 0 v) + popcount256 (v ^^^ flip256 1 v) +
  popcount256 (v ^^^ flip256 2 v) + popcount256 (v ^^^ flip256 3 v) +
  popcount256 (v ^^^ flip256 4 v) + popcount256 (v ^^^ flip256 5 v) +
  popcount256 (v ^^^ flip256 6 v) + popcount256 (v ^^^ flip256 7 v)

/-- Exact BIC-SAC count `bicSacCount initialSBox j k` for every `(j, k)`. -/
theorem initialSBox_bicSacCount_eq_matrix (j k : Fin 8) :
    bicSacCount initialSBox j k = (initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 := by
  have hall : (List.ofFn fun j : Fin 8 ↦ List.ofFn fun k : Fin 8 ↦ initialSBoxBicSacFast j k) =
      initialSBoxBicSacMatrix := by decide +kernel
  have hmat : initialSBoxBicSacFast j k = (initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 := by
    rw [← hall]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, k.isLt, ↓reduceDIte,
      Option.getD_some]
  rw [← hmat]
  by_cases hjk : j = k
  · subst hjk
    simp [bicSacCount_self, initialSBoxBicSacFast]
  · rw [bicSacCount_of_ne _ hjk]
    simp only [initialSBoxBicSacFast, hjk, ↓reduceIte]
    set v := initialSBoxBitVec j ^^^ initialSBoxBitVec k
    have hvlt : v < 2 ^ 256 := Nat.xor_lt_two_pow (initialSBoxBitVec_lt j) (initialSBoxBitVec_lt k)
    have hstep : ∀ i : Fin 8,
        #{x : BitString 8 |
          (sboxCoord initialSBox j (Function.update x i (!x i)) ^^
            sboxCoord initialSBox k (Function.update x i (!x i))) ≠
            (sboxCoord initialSBox j x ^^ sboxCoord initialSBox k x)} =
          popcount256 (v ^^^ flip256 i v) := fun i ↦ by
      rw [popcount256_eq_card _ (Nat.xor_lt_two_pow hvlt (flip256_lt i v))]
      refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
      rw [Nat.testBit_xor, testBit_flip256 i v _ (BitString.equivFin 8 x).isLt,
        ← equivFin8_update_not x i]
      simp only [v, Nat.testBit_xor, initialSBoxBitVec_testBit]
      cases sboxCoord initialSBox j x <;> cases sboxCoord initialSBox k x <;>
        cases sboxCoord initialSBox j (Function.update x i (!x i)) <;>
        cases sboxCoord initialSBox k (Function.update x i (!x i)) <;> decide
    simp_rw [hstep]
    rw [Fin.sum_univ_eight]

/-- **Exact confirmation of all 64 entries of Fig. 7 (`paper.md`, lines 129–143)**: every
`(j, k)` entry of `bicSacEntry initialSBox` matches the paper's reported BIC-SAC table to
within `5 × 10⁻⁵` (exact 4-decimal rounding). -/
theorem initialSBox_bicSacEntry_matches_paper (j k : Fin 8) :
    |bicSacEntry initialSBox j k - paperBicSacTable j k| ≤ (5 : ℝ) / 100000 := by
  have hint : ∀ (j k : Fin 8),
      Int.natAbs (((initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 : ℤ) * 10000 -
        ((paperBicSacTableScaled.getD j.val []).getD k.val 0 : ℤ) * 2048) ≤ 1024 := by
    decide +kernel
  by_cases hjk : j = k
  · subst hjk
    rw [bicSacEntry_self, paperBicSacTable_eq]
    have hdiag : (paperBicSacTableScaled.getD j.val []).getD j.val 0 = 0 := by
      fin_cases j <;> rfl
    rw [hdiag]
    norm_num
  · have h1 := hint j k
    rw [bicSacEntry_eq_count_div _ hjk, initialSBox_bicSacCount_eq_matrix, paperBicSacTable_eq]
    have hR : ((Int.natAbs
        (((initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 : ℤ) * 10000 -
          ((paperBicSacTableScaled.getD j.val []).getD k.val 0 : ℤ) * 2048) : ℕ) : ℝ) ≤ 1024 := by
      exact_mod_cast h1
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hR
    push_cast at hR
    have hdiff :
        (((initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 : ℕ) : ℝ) /
          (((8 : ℕ) : ℝ) * (2 : ℝ) ^ 8) -
        (((paperBicSacTableScaled.getD j.val []).getD k.val 0 : ℕ) : ℝ) / 10000 =
        ((((initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 : ℕ) : ℝ) * 10000 -
          (((paperBicSacTableScaled.getD j.val []).getD k.val 0 : ℕ) : ℝ) * 2048) / 20480000 := by
      push_cast; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20480000)]
    linarith

/-- Exact off-diagonal average BIC-SAC value of `Initial S-Box`:
`3631 / 7168` (`= 58096 / 114688 ≈ 0.5065569`). -/
theorem initialSBox_avgBicSac : avgBicSac initialSBox = (3631 : ℝ) / 7168 := by
  have hsum : ∑ j : Fin 8, ∑ k : Fin 8,
      (initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 = 58096 := by
    decide +kernel
  rw [avgBicSac_eq]
  have hrew : ∀ j k : Fin 8,
      bicSacEntry initialSBox j k =
        ((initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 : ℝ) / 2048 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have h0 : (initialSBoxBicSacMatrix.getD j.val []).getD j.val 0 = 0 := by
        fin_cases j <;> rfl
      rw [bicSacEntry_self, h0]; norm_num
    · rw [bicSacEntry_eq_count_div _ hjk, initialSBox_bicSacCount_eq_matrix]; norm_num
  simp_rw [hrew, ← sum_div]
  have hsumR :
      (∑ j : Fin 8, ∑ k : Fin 8,
        ((initialSBoxBicSacMatrix.getD j.val []).getD k.val 0 : ℝ)) = 58096 := by
    exact_mod_cast hsum
  rw [hsumR]
  norm_num

/-- **Exact confirmation of Fig. 7's caption (`Average BIC-SAC Value = 0.5066`)**. -/
theorem initialSBox_avgBicSac_matches_paper :
    |avgBicSac initialSBox - (5066 : ℝ) / 10000| < (5 : ℝ) / 100000 := by
  rw [initialSBox_avgBicSac]
  norm_num

/-! ### 7. DDT Witness Refuting Maximum 10 and Algebraic Degree / ANF Counts -/

/-- Exact DDT entry of `Initial S-Box` at `(dx = 250, dy = 71)` is `12`, refuting the maximum
entry `10` (`DAP = 10 / 256`) of the DDT table in Section g when applied to `Initial S-Box`. -/
theorem initialSBox_ddt_250_71 :
    ddtEntry initialSBox
      ((BitString.equivFin 8).symm ⟨250, by decide⟩)
      ((BitString.equivFin 8).symm ⟨71, by decide⟩) = 12 := by
  have hcnt : ((BTree.zipWith (· ^^^ ·) initialSBoxTree
      (initialSBoxTree.xorShiftNat 250)).map (fun d ↦ decide (d = 71))).countTrue = 12 := by
    decide +kernel
  rw [← hcnt, ddtEntry_eq, BTree.countTrue_eq_card]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  simp only [BTree.map_get, BTree.zipWith_get,
    BTree.xorShiftNat_eq_xorShift 250 (by decide : 250 < 2 ^ 8), BTree.xorShift_get,
    initialSBoxTree_get_eq_equivFin, ← equivFin8_add_eq_xor, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg (fun z ↦ (BitString.equivFin 8 z : ℕ)) h
    simpa using this
  · intro h
    apply (BitString.equivFin 8).injective
    ext
    simpa using h

/-- Lower bound `12 ≤ differentialUniformity initialSBox` (strictly exceeding `10`). -/
theorem initialSBox_differentialUniformity_ge_12 :
    12 ≤ differentialUniformity (by decide : 1 ≤ 8) initialSBox := by
  have hdx : (BitString.equivFin 8).symm ⟨250, by decide⟩ ≠ 0 := by
    intro h
    have h1 := congrArg (fun z ↦ (BitString.equivFin 8 z : ℕ)) h
    have h0 : (BitString.equivFin 8 (0 : BitString 8) : ℕ) = 0 := BitString.val_equivFin_false 8
    simp only [Equiv.apply_symm_apply, h0] at h1
    omega
  rw [← initialSBox_ddt_250_71]
  exact ddtEntry_le_differentialUniformity (by decide) initialSBox hdx _

private theorem initialSBox_coord_algDeg_ge_7 (j : Fin 8) (w : ℕ) (hw : w < 256)
    (hcard : #(maskSupport ((BitString.equivFin 8).symm ⟨w, hw⟩)) = 7)
    (htb : (fmt256 (initialSBoxBitVec j)).testBit w = true) :
    7 ≤ algebraicDegree (sboxCoord initialSBox j) := by
  rw [← hcard]
  refine card_le_algebraicDegree_of_fmt256 (sboxCoord initialSBox j) (initialSBoxBitVec j)
    (initialSBoxBitVec_testBit j) ((BitString.equivFin 8).symm ⟨w, hw⟩) ?_
  simpa using htb

private theorem card_maskSupport_251 :
    #(maskSupport ((BitString.equivFin 8).symm ⟨251, by decide⟩)) = 7 := by
  have h : maskSupport ((BitString.equivFin 8).symm ⟨251, by decide⟩) = Finset.univ.erase 2 := by
    ext k
    rw [mem_maskSupport, Finset.mem_erase,
      ← testBit_equivFin8 ((BitString.equivFin 8).symm ⟨251, by decide⟩) k]
    simp only [Equiv.apply_symm_apply, Finset.mem_univ, and_true]
    fin_cases k <;> decide
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private theorem card_maskSupport_191 :
    #(maskSupport ((BitString.equivFin 8).symm ⟨191, by decide⟩)) = 7 := by
  have h : maskSupport ((BitString.equivFin 8).symm ⟨191, by decide⟩) = Finset.univ.erase 6 := by
    ext k
    rw [mem_maskSupport, Finset.mem_erase,
      ← testBit_equivFin8 ((BitString.equivFin 8).symm ⟨191, by decide⟩) k]
    simp only [Equiv.apply_symm_apply, Finset.mem_univ, and_true]
    fin_cases k <;> decide
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private theorem card_maskSupport_127 :
    #(maskSupport ((BitString.equivFin 8).symm ⟨127, by decide⟩)) = 7 := by
  have h : maskSupport ((BitString.equivFin 8).symm ⟨127, by decide⟩) = Finset.univ.erase 7 := by
    ext k
    rw [mem_maskSupport, Finset.mem_erase,
      ← testBit_equivFin8 ((BitString.equivFin 8).symm ⟨127, by decide⟩) k]
    simp only [Equiv.apply_symm_apply, Finset.mem_univ, and_true]
    fin_cases k <;> decide
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- Every coordinate Boolean function of `Initial S-Box` achieves the optimal algebraic degree
`7` (matching the upper bound `n - 1 = 7` of `coord_algebraicDegree_le_sub_one_of_bijective`). -/
theorem initialSBox_coord_algebraicDegree (j : Fin 8) :
    algebraicDegree (sboxCoord initialSBox j) = 7 := by
  apply le_antisymm
  · exact coord_algebraicDegree_le_sub_one_of_bijective (by decide : 2 ≤ 8) initialSBox_bijective j
  · fin_cases j
    · exact initialSBox_coord_algDeg_ge_7 0 251 (by decide) card_maskSupport_251 (by decide +kernel)
    · exact initialSBox_coord_algDeg_ge_7 1 191 (by decide) card_maskSupport_191 (by decide +kernel)
    · exact initialSBox_coord_algDeg_ge_7 2 127 (by decide) card_maskSupport_127 (by decide +kernel)
    · exact initialSBox_coord_algDeg_ge_7 3 191 (by decide) card_maskSupport_191 (by decide +kernel)
    · exact initialSBox_coord_algDeg_ge_7 4 191 (by decide) card_maskSupport_191 (by decide +kernel)
    · exact initialSBox_coord_algDeg_ge_7 5 127 (by decide) card_maskSupport_127 (by decide +kernel)
    · exact initialSBox_coord_algDeg_ge_7 6 127 (by decide) card_maskSupport_127 (by decide +kernel)
    · exact initialSBox_coord_algDeg_ge_7 7 127 (by decide) card_maskSupport_127 (by decide +kernel)

/-- Exact count of nonzero ANF monomial coefficients for each coordinate function of
`Initial S-Box`: `[128, 126, 119, 126, 133, 123, 114, 119]`. -/
theorem initialSBox_coord_anfNonzeroCount (j : Fin 8) :
    anfNonzeroCount (sboxCoord initialSBox j) =
      ([128, 126, 119, 126, 133, 123, 114, 119]).getD j.val 0 := by
  rw [← popcount256_fmt256_eq_anfNonzeroCount (sboxCoord initialSBox j) (initialSBoxBitVec j)
    (initialSBoxBitVec_lt j) (initialSBoxBitVec_testBit j)]
  fin_cases j <;> decide +kernel

end Papers.arxiv_2311_16107
