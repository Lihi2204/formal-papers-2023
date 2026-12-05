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

public import Papers.arxiv_2311_16107.InitialSBoxEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exhaustive Cryptographic Bounds for `Initial S-Box` and FIPS-197 AES (`arXiv:2311.16107`)

This module uses the pure-kernel bit-packed SWAR verifiers in `SwarEngines.lean` (`decide +kernel`,
standard Lean axioms only) to establish exhaustive bounds across all `255` nonzero masks and all
`255` nonzero input differences:

1. **`Initial S-Box` exhaustive Walsh spectrum, vectorial nonlinearity, LAP, and BIC-NL
   (Sections b, e, f, g)**:
   - `initialSBox_walsh_251_196`: witness `walshSum (sboxComponent initialSBox 196) 251 = -72`.
   - `initialSBox_maxNontrivialWalsh`: `maxNontrivialWalsh _ _ initialSBox = 72`.
   - `initialSBox_vectorialNonlinearity`: `vectorialNonlinearity _ initialSBox = 92`.
   - `initialSBox_linearApproxProb`: `linearApproxProb _ _ initialSBox = 9 / 64` (`0.140625`).
   - `initialSBox_linearApproxProb_matches_paper`: confirms the paper's `LP = 0.1406` to 4 decimals.
   - `initialSBox_bicNl_ge_92`: every off-diagonal BIC-NL pair has nonlinearity `≥ 92`.
2. **`Initial S-Box` exhaustive DDT / differential uniformity & DAP (Section g refutation)**:
   - `initialSBox_differentialUniformity`: exact `differentialUniformity _ initialSBox = 12`.
   - `initialSBox_differentialApproxProb`: `differentialApproxProb _ initialSBox = 3 / 64`.
   - `initialSBox_differentialUniformity_refutes_paper`: refutes the Section g DDT maximum `10`.
3. **FIPS-197 AES S-box counterexample refuting the Conclusion's `109.5` optimality claim
   (`paper.md`, line 203)**:
   - `aesSBox_bijective`, `aesSBoxPerm`: bijectivity on `BitString 8`.
   - `aesSBox_coordNonlinearity`: every coordinate function has nonlinearity `112`.
   - `aesSBox_avgCoordNonlinearity`: arithmetic mean coordinate nonlinearity is `112`.
   - `aesSBox_maxNontrivialWalsh`: `maxNontrivialWalsh _ _ aesSBox = 32`.
   - `aesSBox_vectorialNonlinearity`: `vectorialNonlinearity _ aesSBox = 112`.
   - `aesSBox_linearApproxProb`: `linearApproxProb _ _ aesSBox = 1 / 16`.
   - `aesSBox_refutes_109_5_optimality`: both average coordinate nonlinearity (`112`) and
     vectorial nonlinearity (`112`) strictly exceed the Conclusion's claimed maximum `109.5`.
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Finset

/-! ### 1. Exhaustive Walsh Spectrum, Vectorial NL, LAP, and BIC-NL for `Initial S-Box` -/

private theorem equivFin8_symm_ne_zero (k : ℕ) (hk0 : 0 < k) (hk : k < 256) :
    (BitString.equivFin 8).symm ⟨k, hk⟩ ≠ 0 := by
  intro h
  have h1 := congrArg (fun z ↦ (BitString.equivFin 8 z : ℕ)) h
  have h0 : (BitString.equivFin 8 (0 : BitString 8) : ℕ) = 0 := BitString.val_equivFin_false 8
  simp only [Equiv.apply_symm_apply, h0] at h1
  omega

/-- Exact Walsh witness for `Initial S-Box`: at input mask `a = 251` and output mask `b = 196`,
`walshSum (sboxComponent initialSBox b) a = -72`. -/
theorem initialSBox_walsh_251_196 :
    walshSum
      (sboxComponent initialSBox ((BitString.equivFin 8).symm ⟨196, by decide⟩))
      ((BitString.equivFin 8).symm ⟨251, by decide⟩) = -72 := by
  let b := (BitString.equivFin 8).symm ⟨196, by decide⟩
  let a := (BitString.equivFin 8).symm ⟨251, by decide⟩
  have hb_val : (BitString.equivFin 8 b : ℕ) = 196 := by simp [b]
  have ha_val : (BitString.equivFin 8 a : ℕ) = 251 := by simp [a]
  obtain ⟨_, _, heq⟩ := lane_swarFwht_spread10 (sboxComponent initialSBox b)
    (maskVec initialSBoxBitVec 196) (maskVec_lt initialSBoxBitVec initialSBoxBitVec_lt 196)
    (fun x ↦ by
      rw [← hb_val]
      exact maskVec_testBit_eq_sboxComponent initialSBox initialSBoxBitVec
        initialSBoxBitVec_testBit b x)
  have hwa := heq a
  rw [ha_val] at hwa
  have hlane : lane 10 (swarFwht (spread10 (maskVec initialSBoxBitVec 196))) 251 = 184 := by
    decide +kernel
  rw [← hwa, hlane]
  norm_num

/-- Exhaustive upper bound: every nonzero output component of `Initial S-Box` has
`maxWalshAbs ≤ 72`. -/
theorem initialSBox_component_maxWalshAbs_le (b : BitString 8) (hb : b ≠ 0) :
    maxWalshAbs (sboxComponent initialSBox b) ≤ 72 := by
  have hchk : checkAll255Walsh initialSBoxBitVec 72 = true := by decide +kernel
  exact maxWalshAbs_le_of_checkAll255Walsh initialSBox initialSBoxBitVec 72 (by decide)
    initialSBoxBitVec_lt initialSBoxBitVec_testBit hchk b hb

/-- Exact maximum nontrivial Walsh magnitude of `Initial S-Box` is `72`. -/
theorem initialSBox_maxNontrivialWalsh :
    maxNontrivialWalsh (by decide : 1 ≤ 8) (by decide : 1 ≤ 8) initialSBox = 72 := by
  apply le_antisymm
  · rw [maxNontrivialWalsh_le_iff]
    intro a _ b hb
    exact (natAbs_walshSum_le_maxWalshAbs _ a).trans (initialSBox_component_maxWalshAbs_le b hb)
  · have ha : (BitString.equivFin 8).symm ⟨251, by decide⟩ ≠ 0 :=
      equivFin8_symm_ne_zero 251 (by decide) (by decide)
    have hb : (BitString.equivFin 8).symm ⟨196, by decide⟩ ≠ 0 :=
      equivFin8_symm_ne_zero 196 (by decide) (by decide)
    have hle := natAbs_walshSum_le_maxNontrivialWalsh (by decide : 1 ≤ 8) (by decide : 1 ≤ 8)
      initialSBox ha hb
    rw [initialSBox_walsh_251_196] at hle
    exact hle

/-- Exact vectorial nonlinearity of `Initial S-Box` is `92` (`= 128 - 72 / 2`). -/
theorem initialSBox_vectorialNonlinearity :
    vectorialNonlinearity (by decide : 1 ≤ 8) initialSBox = 92 := by
  apply le_antisymm
  · have hb : (BitString.equivFin 8).symm ⟨196, by decide⟩ ≠ 0 :=
      equivFin8_symm_ne_zero 196 (by decide) (by decide)
    have hle := vectorialNonlinearity_le (by decide : 1 ≤ 8) initialSBox hb
    rw [boolNonlinearity_eq_sub] at hle
    have h72 : 72 ≤ maxWalshAbs
        (sboxComponent initialSBox ((BitString.equivFin 8).symm ⟨196, by decide⟩)) := by
      have hw := natAbs_walshSum_le_maxWalshAbs
        (sboxComponent initialSBox ((BitString.equivFin 8).symm ⟨196, by decide⟩))
        ((BitString.equivFin 8).symm ⟨251, by decide⟩)
      rw [initialSBox_walsh_251_196] at hw
      exact hw
    omega
  · rw [le_vectorialNonlinearity_iff]
    intro b hb
    rw [boolNonlinearity_eq_sub]
    have hle := initialSBox_component_maxWalshAbs_le b hb
    omega

/-- Exact Linear Approximation Probability of `Initial S-Box` is `9 / 64` (`= 0.140625`). -/
theorem initialSBox_linearApproxProb :
    linearApproxProb (by decide : 1 ≤ 8) (by decide : 1 ≤ 8) initialSBox = (9 : ℝ) / 64 := by
  rw [linearApproxProb_eq, initialSBox_maxNontrivialWalsh]
  norm_num

/-- **Exact confirmation of Sections f & g (`LP = 0.1406`, `paper.md`, lines 127 & 168)**:
`linearApproxProb initialSBox = 9 / 64 = 0.140625` agrees with `0.1406` to four decimal places. -/
theorem initialSBox_linearApproxProb_matches_paper :
    |linearApproxProb (by decide : 1 ≤ 8) (by decide : 1 ≤ 8) initialSBox -
      (1406 : ℝ) / 10000| < (5 : ℝ) / 100000 := by
  rw [initialSBox_linearApproxProb]
  norm_num

/-- Every off-diagonal pair of output coordinates of `Initial S-Box` has BIC nonlinearity
at least `92`. -/
theorem initialSBox_bicNl_ge_92 {j k : Fin 8} (hjk : j ≠ k) :
    92 ≤ bicNlEntry initialSBox j k := by
  rw [bicNlEntry_of_ne _ hjk]
  let b : BitString 8 := fun r ↦ decide (r = j) ^^ decide (r = k)
  have hb : b ≠ 0 := by
    intro h0
    have hj := congrFun h0 j
    simp [b, hjk] at hj
  have hcomp : (fun x ↦ sboxCoord initialSBox j x ^^ sboxCoord initialSBox k x) =
      sboxComponent initialSBox b := by
    funext x
    rw [sboxComponent_apply, sboxCoord_apply, sboxCoord_apply]
    change (initialSBox x j ^^ initialSBox x k) = ∑ r : Fin 8, b r * initialSBox x r
    have hmul : ∀ r : Fin 8, b r * initialSBox x r = (b r && initialSBox x r) := fun r ↦
      Bool.mul_eq_and _ _
    simp_rw [hmul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase j).erase k, (b r && initialSBox x r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hbr : b r = false := by simp [b, hrj, hrk]
      rw [hbr, Bool.false_and, Bool.zero_eq_false]
    rw [hrest, add_zero, Bool.add_eq_xor]
    have hbj : b j = true := by simp [b, hjk]
    have hbk : b k = true := by simp [b, hjk.symm]
    rw [hbj, hbk, Bool.true_and, Bool.true_and]
  rw [hcomp, ← initialSBox_vectorialNonlinearity]
  exact vectorialNonlinearity_le (by decide : 1 ≤ 8) initialSBox hb

/-! ### 2. Exhaustive Differential Uniformity & DAP for `Initial S-Box` (Section g Refutation) -/

/-- Pack 16 128-bit row words into one 2048-bit `Nat`. -/
@[expose] def pack16Rows (rs : List ℕ) : ℕ :=
  rs.foldr (fun r acc ↦ (acc <<< 128) ||| r) 0

/-- 2048-bit packed representation of `Initial S-Box` (`256` byte lanes). -/
@[expose] def initialSBoxPacked : ℕ := pack16Rows
  [ 0x600016c286c64bfb5e9fe048e5837d5a,
    0xba4e69ffea93bbddb0be414f8bb8df7b,
    0xd83b5d4211a6c88864b2c5302906e7bf,
    0xeceda8a1bd437e6715f69d330a85ac57,
    0x45924dd92774e95172b35f633668583d,
    0x14f4501e986ac770fd739bb1da6fcc10,
    0xaecd5b12f88231c1532d6c8739f02594,
    0x61a58d541a2c13e6ce1f7f6d0b8090e8,
    0x2aa77a3e963821d01c4a266e37d3db09,
    0x7cc0d6bc0ea9a3b7c4ca325c7689f2d7,
    0xf107f7ebc371ad173fcf840f34fcfafe,
    0x1847952e281bf359659a08a27704403a,
    0x7855aa46cb01b68120a403753caf8f91,
    0xf5e2621d99970d2b8c059cd14c35abdc,
    0x2f23eed5568ed4b5c94966e102ef79b9,
    0xb4de52e4f98aa0e3240cd219449e226b ]

/-- `initialSBoxPacked` equals `initialSBoxTree.packBytes8`. -/
theorem initialSBoxPacked_eq_packBytes8 :
    initialSBoxPacked = initialSBoxTree.packBytes8 := by
  decide +kernel

/-- Exact differential uniformity of `Initial S-Box` is `12`. -/
theorem initialSBox_differentialUniformity :
    differentialUniformity (by decide : 1 ≤ 8) initialSBox = 12 := by
  apply le_antisymm
  · have hchk : checkAll255Ddt initialSBoxPacked 12 = true := by decide +kernel
    refine differentialUniformity_le_of_checkAll255Ddt initialSBox initialSBoxPacked 12
      (by decide) (fun x ↦ ?_) hchk
    rw [initialSBoxPacked_eq_packBytes8, BTree.lane_packBytes8,
      show (255 : ℕ) = 2 ^ 8 - 1 from rfl, land_full_mask 8 _ (initialSBoxTree_lt x),
      initialSBoxTree_get_eq_equivFin]
  · exact initialSBox_differentialUniformity_ge_12

/-- Exact Differential Approximation Probability of `Initial S-Box` is `3 / 64`
(`= 12 / 256 = 0.046875`). -/
theorem initialSBox_differentialApproxProb :
    differentialApproxProb (by decide : 1 ≤ 8) initialSBox = (3 : ℝ) / 64 := by
  rw [differentialApproxProb_eq, initialSBox_differentialUniformity]
  norm_num

/-- **Refutation of Section g's DDT maximum `10` (`paper.md`, lines 149–166) for `Initial S-Box`**:
the exact differential uniformity of `Initial S-Box` is `12 > 10`. -/
theorem initialSBox_differentialUniformity_refutes_paper :
    10 < differentialUniformity (by decide : 1 ≤ 8) initialSBox := by
  rw [initialSBox_differentialUniformity]
  decide

/-! ### 3. FIPS-197 AES S-Box and Refutation of the Conclusion's `109.5` Optimality Claim -/

/-- Direct literal `BTree ℕ 8` representation of the FIPS-197 AES S-box. -/
@[expose] def aesSBoxTree : BTree ℕ 8 := BTree.ofRows16
  (BTree.ofRow16  99 124 119 123 242 107 111 197  48   1 103  43 254 215 171 118)
  (BTree.ofRow16 202 130 201 125 250  89  71 240 173 212 162 175 156 164 114 192)
  (BTree.ofRow16 183 253 147  38  54  63 247 204  52 165 229 241 113 216  49  21)
  (BTree.ofRow16   4 199  35 195  24 150   5 154   7  18 128 226 235  39 178 117)
  (BTree.ofRow16   9 131  44  26  27 110  90 160  82  59 214 179  41 227  47 132)
  (BTree.ofRow16  83 209   0 237  32 252 177  91 106 203 190  57  74  76  88 207)
  (BTree.ofRow16 208 239 170 251  67  77  51 133  69 249   2 127  80  60 159 168)
  (BTree.ofRow16  81 163  64 143 146 157  56 245 188 182 218  33  16 255 243 210)
  (BTree.ofRow16 205  12  19 236  95 151  68  23 196 167 126  61 100  93  25 115)
  (BTree.ofRow16  96 129  79 220  34  42 144 136  70 238 184  20 222  94  11 219)
  (BTree.ofRow16 224  50  58  10  73   6  36  92 194 211 172  98 145 149 228 121)
  (BTree.ofRow16 231 200  55 109 141 213  78 169 108  86 244 234 101 122 174   8)
  (BTree.ofRow16 186 120  37  46  28 166 180 198 232 221 116  31  75 189 139 138)
  (BTree.ofRow16 112  62 181 102  72   3 246  14  97  53  87 185 134 193  29 158)
  (BTree.ofRow16 225 248 152  17 105 217 142 148 155  30 135 233 206  85  40 223)
  (BTree.ofRow16 140 161 137  13 191 230  66 104  65 153  45  15 176  84 187  22)

/-- Direct literal `BTree ℕ 8` representation of the FIPS-197 inverse AES S-box. -/
@[expose] def aesSBoxInvTree : BTree ℕ 8 := BTree.ofRows16
  (BTree.ofRow16  82   9 106 213  48  54 165  56 191  64 163 158 129 243 215 251)
  (BTree.ofRow16 124 227  57 130 155  47 255 135  52 142  67  68 196 222 233 203)
  (BTree.ofRow16  84 123 148  50 166 194  35  61 238  76 149  11  66 250 195  78)
  (BTree.ofRow16   8  46 161 102  40 217  36 178 118  91 162  73 109 139 209  37)
  (BTree.ofRow16 114 248 246 100 134 104 152  22 212 164  92 204  93 101 182 146)
  (BTree.ofRow16 108 112  72  80 253 237 185 218  94  21  70  87 167 141 157 132)
  (BTree.ofRow16 144 216 171   0 140 188 211  10 247 228  88   5 184 179  69   6)
  (BTree.ofRow16 208  44  30 143 202  63  15   2 193 175 189   3   1  19 138 107)
  (BTree.ofRow16  58 145  17  65  79 103 220 234 151 242 207 206 240 180 230 115)
  (BTree.ofRow16 150 172 116  34 231 173  53 133 226 249  55 232  28 117 223 110)
  (BTree.ofRow16  71 241  26 113  29  41 197 137 111 183  98  14 170  24 190  27)
  (BTree.ofRow16 252  86  62  75 198 210 121  32 154 219 192 254 120 205  90 244)
  (BTree.ofRow16  31 221 168  51 136   7 199  49 177  18  16  89  39 128 236  95)
  (BTree.ofRow16  96  81 127 169  25 181  74  13  45 229 122 159 147 201 156 239)
  (BTree.ofRow16 160 224  59  77 174  42 245 176 200 235 187  60 131  83 153  97)
  (BTree.ofRow16  23  43   4 126 186 119 214  38 225 105  20  99  85  33  12 125)

/-- `aesSBoxTree.toList` equals `aesSBoxTable` verbatim. -/
theorem aesSBoxTree_toList : aesSBoxTree.toList = aesSBoxTable := by decide +kernel

/-- `aesSBoxInvTree.toList` equals `aesSBoxInvTable` verbatim. -/
theorem aesSBoxInvTree_toList : aesSBoxInvTree.toList = aesSBoxInvTable := by decide +kernel

/-- Every leaf of `aesSBoxTree` is strictly less than `256`. -/
theorem aesSBoxTree_lt (x : BitString 8) : aesSBoxTree.get x < 256 := by
  have hall : aesSBoxTree.all (fun v ↦ decide (v < 256)) = true := by decide +kernel
  exact of_decide_eq_true ((BTree.all_eq_true_iff _ _).mp hall x)

/-- Every leaf of `aesSBoxInvTree` is strictly less than `256`. -/
theorem aesSBoxInvTree_lt (x : BitString 8) : aesSBoxInvTree.get x < 256 := by
  have hall : aesSBoxInvTree.all (fun v ↦ decide (v < 256)) = true := by decide +kernel
  exact of_decide_eq_true ((BTree.all_eq_true_iff _ _).mp hall x)

/-- `aesSBoxTree.get x` equals `(aesSBoxByte (equivFin 8 x) : ℕ)`. -/
theorem aesSBoxTree_get (x : BitString 8) :
    aesSBoxTree.get x = (aesSBoxByte (BitString.equivFin 8 x) : ℕ) := by
  have hlt := aesSBoxTree_lt x
  have hget : aesSBoxTable.getD (BitString.equivFin 8 x : ℕ) 0 = aesSBoxTree.get x := by
    rw [← aesSBoxTree_toList, BTree.toList_getD]
  change aesSBoxTree.get x = aesSBoxTable.getD (BitString.equivFin 8 x : ℕ) 0 % 256
  rw [hget, Nat.mod_eq_of_lt hlt]

/-- `aesSBoxTree.get x` equals `(equivFin 8 (aesSBox x) : ℕ)`. -/
theorem aesSBoxTree_get_eq_equivFin (x : BitString 8) :
    aesSBoxTree.get x = (BitString.equivFin 8 (aesSBox x) : ℕ) := by
  rw [aesSBoxTree_get, aesSBox_apply, Equiv.apply_symm_apply]

/-- `aesSBoxInvTree.get y` equals `(aesSBoxInvByte (equivFin 8 y) : ℕ)`. -/
theorem aesSBoxInvTree_get (y : BitString 8) :
    aesSBoxInvTree.get y = (aesSBoxInvByte (BitString.equivFin 8 y) : ℕ) := by
  have hlt := aesSBoxInvTree_lt y
  have hget : aesSBoxInvTable.getD (BitString.equivFin 8 y : ℕ) 0 = aesSBoxInvTree.get y := by
    rw [← aesSBoxInvTree_toList, BTree.toList_getD]
  change aesSBoxInvTree.get y = aesSBoxInvTable.getD (BitString.equivFin 8 y : ℕ) 0 % 256
  rw [hget, Nat.mod_eq_of_lt hlt]

/-- `aesSBoxInvByte` is a left inverse of `aesSBoxByte`. -/
theorem aesSBoxInvByte_left_inv (x : Fin 256) : aesSBoxInvByte (aesSBoxByte x) = x := by
  have hall : (BTree.zipWith (fun v k ↦ lane 8 aesSBoxInvTree.packBytes8 v == k)
      aesSBoxTree idTree8).all id = true := by decide +kernel
  let bx := (BitString.equivFin 8).symm x
  have hbx := (BTree.all_eq_true_iff _ _).mp hall bx
  simp only [BTree.zipWith_get, id_eq, beq_iff_eq, idTree8_get] at hbx
  have hv : aesSBoxTree.get bx = (aesSBoxByte x : ℕ) := by simpa [bx] using aesSBoxTree_get bx
  rw [hv] at hbx
  have hinv : lane 8 aesSBoxInvTree.packBytes8 (aesSBoxByte x : ℕ) =
      (aesSBoxInvByte (aesSBoxByte x) : ℕ) := by
    let by_ := (BitString.equivFin 8).symm (aesSBoxByte x)
    have h1 := BTree.lane_packBytes8 aesSBoxInvTree by_
    have h2 := aesSBoxInvTree_get by_
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, land_full_mask 8 _ (aesSBoxInvTree_lt by_)] at h1
    simpa [by_] using h1.trans h2
  ext
  rw [← hinv, hbx]
  simp [bx]

/-- `aesSBoxInvByte` is a right inverse of `aesSBoxByte`. -/
theorem aesSBoxInvByte_right_inv (y : Fin 256) : aesSBoxByte (aesSBoxInvByte y) = y := by
  have hall : (BTree.zipWith (fun v k ↦ lane 8 aesSBoxTree.packBytes8 v == k)
      aesSBoxInvTree idTree8).all id = true := by decide +kernel
  let by_ := (BitString.equivFin 8).symm y
  have hby := (BTree.all_eq_true_iff _ _).mp hall by_
  simp only [BTree.zipWith_get, id_eq, beq_iff_eq, idTree8_get] at hby
  have hv : aesSBoxInvTree.get by_ = (aesSBoxInvByte y : ℕ) := by
    simpa [by_] using aesSBoxInvTree_get by_
  rw [hv] at hby
  have hf : lane 8 aesSBoxTree.packBytes8 (aesSBoxInvByte y : ℕ) =
      (aesSBoxByte (aesSBoxInvByte y) : ℕ) := by
    let bx := (BitString.equivFin 8).symm (aesSBoxInvByte y)
    have h1 := BTree.lane_packBytes8 aesSBoxTree bx
    have h2 := aesSBoxTree_get bx
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, land_full_mask 8 _ (aesSBoxTree_lt bx)] at h1
    simpa [bx] using h1.trans h2
  ext
  rw [← hf, hby]
  simp [by_]

/-- The FIPS-197 AES S-box byte lookup is bijective on `Fin 256`. -/
theorem aesSBoxByte_bijective : Function.Bijective aesSBoxByte :=
  Function.bijective_iff_has_inverse.mpr
    ⟨aesSBoxInvByte, aesSBoxInvByte_left_inv, aesSBoxInvByte_right_inv⟩

/-- FIPS-197 AES S-box packaged as a computable permutation `Equiv.Perm (BitString 8)`. -/
def aesSBoxPerm : Equiv.Perm (BitString 8) where
  toFun := aesSBox
  invFun := sboxOfFin aesSBoxInvByte
  left_inv x := by
    rw [sboxOfFin_apply, aesSBox_apply, Equiv.apply_symm_apply, aesSBoxInvByte_left_inv,
      Equiv.symm_apply_apply]
  right_inv y := by
    rw [aesSBox_apply, sboxOfFin_apply, Equiv.apply_symm_apply, aesSBoxInvByte_right_inv,
      Equiv.symm_apply_apply]

/-- The FIPS-197 AES S-box is bijective on `BitString 8`. -/
theorem aesSBox_bijective : Function.Bijective aesSBox :=
  aesSBoxPerm.bijective

/-- 256-bit packed truth tables of the eight output coordinate functions of the FIPS-197 AES
S-box. -/
@[expose] def aesSBoxBitVec : Fin 8 → ℕ
  | 0 => 0x4f1ead396f247a0410bdb210c006eab568ab4bfa8acb7a13b14ede67096c6eed
  | 1 => 0xc870974094ead8a96a450b2ef33486b4e61a4c5e97816f7a7bae007d4c53fc7d
  | 2 => 0xac39b6c0d6ce2efc577d64e03b0c3ffb23a869a2a428c424a16387fb3b48b4c6
  | 3 => 0x4e9ddb76c892fb1be9da849cf6ac6c1b2568ea2effa8527d109020a2193d586a
  | 4 => 0xf210a3aece472e532624b286bc48ecb4f7f17a494ce30f58c2b0f97752b8b11e
  | 5 => 0x54b248130b4f256f7d8dcc4706319e086bc2aa4e0d787aa4f8045f7b6d98dd7f
  | 6 => 0x21e0b833255917823f6bcb91b30db559e4851b3bf3ab2560980a3cc2c2fdb4ff
  | 7 => 0x52379de7b844e3e14cb3770196ca0329e7bac28f866aac825caa2ec7bf977090

/-- Each `aesSBoxBitVec j` equals the tree-packed bits of coordinate `j`. -/
theorem aesSBoxBitVec_eq_packBits (j : Fin 8) :
    aesSBoxBitVec j = (aesSBoxTree.map fun v ↦ natBit v j.val).packBits := by
  fin_cases j <;> decide +kernel

/-- Each `aesSBoxBitVec j` is strictly less than `2 ^ 256`. -/
theorem aesSBoxBitVec_lt (j : Fin 8) : aesSBoxBitVec j < 2 ^ 256 := by
  rw [aesSBoxBitVec_eq_packBits]; exact BTree.packBits_lt _

/-- Bit `equivFin 8 x` of `aesSBoxBitVec j` equals `sboxCoord aesSBox j x`. -/
theorem aesSBoxBitVec_testBit (j : Fin 8) (x : BitString 8) :
    (aesSBoxBitVec j).testBit (BitString.equivFin 8 x : ℕ) = sboxCoord aesSBox j x := by
  rw [aesSBoxBitVec_eq_packBits, BTree.packBits_testBit, BTree.map_get,
    aesSBoxTree_get_eq_equivFin, sboxCoord_apply, natBit_eq_testBit, testBit_equivFin8]

/-- Exhaustive upper bound: every nonzero output component of the FIPS-197 AES S-box has
`maxWalshAbs ≤ 32`. -/
theorem aesSBox_component_maxWalshAbs_le (b : BitString 8) (hb : b ≠ 0) :
    maxWalshAbs (sboxComponent aesSBox b) ≤ 32 := by
  have hchk : checkAll255Walsh aesSBoxBitVec 32 = true := by decide +kernel
  exact maxWalshAbs_le_of_checkAll255Walsh aesSBox aesSBoxBitVec 32 (by decide)
    aesSBoxBitVec_lt aesSBoxBitVec_testBit hchk b hb

private theorem aesSBox_coord_maxWalshAbs_ge (j : Fin 8) (a : ℕ) (ha : a < 256)
    (hlane : ((lane 10 (swarFwht (spread10 (aesSBoxBitVec j))) a : ℤ) - 256).natAbs = 32) :
    32 ≤ maxWalshAbs (sboxCoord aesSBox j) := by
  obtain ⟨_, _, heq⟩ := lane_swarFwht_spread10 (sboxCoord aesSBox j) (aesSBoxBitVec j)
    (aesSBoxBitVec_lt j) (aesSBoxBitVec_testBit j)
  let au := (BitString.equivFin 8).symm ⟨a, ha⟩
  have hau : (BitString.equivFin 8 au : ℕ) = a := by simp [au]
  have hwa := heq au
  rw [hau] at hwa
  rw [← hlane, hwa]
  exact natAbs_walshSum_le_maxWalshAbs _ au

private theorem aesSBox_coord_maxWalshAbs (j : Fin 8) :
    maxWalshAbs (sboxCoord aesSBox j) = 32 := by
  apply le_antisymm
  · have hne : (Pi.single j true : BitString 8) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 j
      rw [Pi.single_eq_same] at h1
      exact Bool.false_ne_true h1.symm
    rw [← sboxComponent_single aesSBox j]
    exact aesSBox_component_maxWalshAbs_le _ hne
  · fin_cases j
    · exact aesSBox_coord_maxWalshAbs_ge 0 45 (by decide) (by decide +kernel)
    · exact aesSBox_coord_maxWalshAbs_ge 1 77 (by decide) (by decide +kernel)
    · exact aesSBox_coord_maxWalshAbs_ge 2 106 (by decide) (by decide +kernel)
    · exact aesSBox_coord_maxWalshAbs_ge 3 53 (by decide) (by decide +kernel)
    · exact aesSBox_coord_maxWalshAbs_ge 4 34 (by decide) (by decide +kernel)
    · exact aesSBox_coord_maxWalshAbs_ge 5 4 (by decide) (by decide +kernel)
    · exact aesSBox_coord_maxWalshAbs_ge 6 2 (by decide) (by decide +kernel)
    · exact aesSBox_coord_maxWalshAbs_ge 7 57 (by decide) (by decide +kernel)

/-- Every coordinate Boolean function of the FIPS-197 AES S-box has nonlinearity `112`. -/
theorem aesSBox_coordNonlinearity (j : Fin 8) : coordNonlinearity aesSBox j = 112 := by
  rw [coordNonlinearity_eq, boolNonlinearity_eq_sub, aesSBox_coord_maxWalshAbs]
  rfl

/-- The arithmetic mean of the eight coordinate nonlinearities of the FIPS-197 AES S-box is
`112`. -/
theorem aesSBox_avgCoordNonlinearity : avgCoordNonlinearity aesSBox = 112 := by
  rw [avgCoordNonlinearity_eq, Fin.sum_univ_eight]
  simp only [aesSBox_coordNonlinearity]
  norm_num

/-- Exact Walsh witness for the FIPS-197 AES S-box: at `a = 45`, `b = 1`, `walshSum = -32`. -/
theorem aesSBox_walsh_45_1 :
    walshSum
      (sboxComponent aesSBox ((BitString.equivFin 8).symm ⟨1, by decide⟩))
      ((BitString.equivFin 8).symm ⟨45, by decide⟩) = -32 := by
  let b := (BitString.equivFin 8).symm ⟨1, by decide⟩
  let a := (BitString.equivFin 8).symm ⟨45, by decide⟩
  have hb_val : (BitString.equivFin 8 b : ℕ) = 1 := by simp [b]
  have ha_val : (BitString.equivFin 8 a : ℕ) = 45 := by simp [a]
  obtain ⟨_, _, heq⟩ := lane_swarFwht_spread10 (sboxComponent aesSBox b)
    (maskVec aesSBoxBitVec 1) (maskVec_lt aesSBoxBitVec aesSBoxBitVec_lt 1)
    (fun x ↦ by
      rw [← hb_val]
      exact maskVec_testBit_eq_sboxComponent aesSBox aesSBoxBitVec aesSBoxBitVec_testBit b x)
  have hwa := heq a
  rw [ha_val] at hwa
  have hlane : lane 10 (swarFwht (spread10 (maskVec aesSBoxBitVec 1))) 45 = 224 := by
    decide +kernel
  rw [← hwa, hlane]
  norm_num

/-- Exact maximum nontrivial Walsh magnitude of the FIPS-197 AES S-box is `32`. -/
theorem aesSBox_maxNontrivialWalsh :
    maxNontrivialWalsh (by decide : 1 ≤ 8) (by decide : 1 ≤ 8) aesSBox = 32 := by
  apply le_antisymm
  · rw [maxNontrivialWalsh_le_iff]
    intro a _ b hb
    exact (natAbs_walshSum_le_maxWalshAbs _ a).trans (aesSBox_component_maxWalshAbs_le b hb)
  · have ha : (BitString.equivFin 8).symm ⟨45, by decide⟩ ≠ 0 :=
      equivFin8_symm_ne_zero 45 (by decide) (by decide)
    have hb : (BitString.equivFin 8).symm ⟨1, by decide⟩ ≠ 0 :=
      equivFin8_symm_ne_zero 1 (by decide) (by decide)
    have hle := natAbs_walshSum_le_maxNontrivialWalsh (by decide : 1 ≤ 8) (by decide : 1 ≤ 8)
      aesSBox ha hb
    rw [aesSBox_walsh_45_1] at hle
    exact hle

/-- Exact vectorial nonlinearity of the FIPS-197 AES S-box is `112`. -/
theorem aesSBox_vectorialNonlinearity :
    vectorialNonlinearity (by decide : 1 ≤ 8) aesSBox = 112 := by
  apply le_antisymm
  · have hb : (BitString.equivFin 8).symm ⟨1, by decide⟩ ≠ 0 :=
      equivFin8_symm_ne_zero 1 (by decide) (by decide)
    have hle := vectorialNonlinearity_le (by decide : 1 ≤ 8) aesSBox hb
    rw [boolNonlinearity_eq_sub] at hle
    have h32 : 32 ≤ maxWalshAbs
        (sboxComponent aesSBox ((BitString.equivFin 8).symm ⟨1, by decide⟩)) := by
      have hw := natAbs_walshSum_le_maxWalshAbs
        (sboxComponent aesSBox ((BitString.equivFin 8).symm ⟨1, by decide⟩))
        ((BitString.equivFin 8).symm ⟨45, by decide⟩)
      rw [aesSBox_walsh_45_1] at hw
      exact hw
    omega
  · rw [le_vectorialNonlinearity_iff]
    intro b hb
    rw [boolNonlinearity_eq_sub]
    have hle := aesSBox_component_maxWalshAbs_le b hb
    omega

/-- Exact Linear Approximation Probability of the FIPS-197 AES S-box is `1 / 16` (`= 0.0625`). -/
theorem aesSBox_linearApproxProb :
    linearApproxProb (by decide : 1 ≤ 8) (by decide : 1 ≤ 8) aesSBox = (1 : ℝ) / 16 := by
  rw [linearApproxProb_eq, aesSBox_maxNontrivialWalsh]
  norm_num

/-- **Refutation of the Conclusion's `109.5` optimality claim (`paper.md`, line 203)**:
the standard bijective FIPS-197 AES S-box achieves both average coordinate nonlinearity `112`
and vectorial nonlinearity `112`, strictly exceeding `109.5`. -/
theorem aesSBox_refutes_109_5_optimality :
    ∃ S : SBox 8 8, Function.Bijective S ∧
      (1095 : ℝ) / 10 < avgCoordNonlinearity S ∧
      (1095 : ℝ) / 10 < (vectorialNonlinearity (by decide : 1 ≤ 8) S : ℝ) := by
  refine ⟨aesSBox, aesSBox_bijective, ?_, ?_⟩
  · rw [aesSBox_avgCoordNonlinearity]; norm_num
  · rw [aesSBox_vectorialNonlinearity]; norm_num

end Papers.arxiv_2311_16107
