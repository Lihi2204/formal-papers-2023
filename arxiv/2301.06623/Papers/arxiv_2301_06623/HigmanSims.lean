module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.GegenbauerAndDesigns
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum

/-!
# Higman–Sims Configurations on `S^{21}` from the Leech Lattice

Constructs the Case I Higman–Sims configuration `hs100` (`\overline{\omega}_{100}`) and its
`352`-point antipodal dual subset `hs352` (`\overline{\omega}_{352}`) on `UnitSphere 21`
from `TauCeti.leechLattice` and `TauCeti.BinaryGolay.code` (`main.tex` lines 548–560), with
reusable integer-coordinate Leech lattice and codimension-two orthogonal-complement helpers.

## Main declarations

* `Papers.«arxiv-2301.06623».leechIntCarrier`, `Papers.«arxiv-2301.06623».leechIntDot`,
  `Papers.«arxiv-2301.06623».dvd_eight_leechIntDot`,
  `Papers.«arxiv-2301.06623».thirtyTwo_le_leechIntDot_self`: Leech integer API.
* `Papers.«arxiv-2301.06623».intVecToEuclidean`, `finrank_orth_pair_eq_22`, `orthPairEquiv22`:
  isometric embedding of codimension-two orthogonal complements into `ℝ^{22}`.
* `Papers.«arxiv-2301.06623».hs100`, `Papers.«arxiv-2301.06623».hs352`: the `100`-point
  Higman–Sims `3`-design (`2`-stiff) and its `352`-point antipodal dual subset on `S^{21}`.

## Source correspondence & errata

`main.tex` §5, Case I (lines 548–560). Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_06623

open Metric Polynomial Quadrature
open scoped RealInnerProductSpace

/-! ### 1. Reusable Leech Lattice and Orthogonal Complement Helpers -/

/-- Membership predicate for scaled integer vectors `a / 2` in `TauCeti.leechLattice`. -/
@[expose] def leechIntCarrier (a : Fin 24 → ℤ) : Prop :=
  (fun i : Fin 24 ↦ (a i : ℚ) / 2) ∈ TauCeti.leechLattice.carrier
/-- Definitional unfolding of `leechIntCarrier`. -/
theorem leechIntCarrier_def (a : Fin 24 → ℤ) :
    leechIntCarrier a = ((fun i : Fin 24 ↦ (a i : ℚ) / 2) ∈ TauCeti.leechLattice.carrier) := rfl
/-- Equivalence characterization of `leechIntCarrier`. -/
@[simp, grind =] theorem leechIntCarrier_iff (a : Fin 24 → ℤ) :
    leechIntCarrier a ↔ (fun i : Fin 24 ↦ (a i : ℚ) / 2) ∈ TauCeti.leechLattice.carrier := Iff.rfl
theorem leechIntCarrier_zero : leechIntCarrier 0 := by
  rw [leechIntCarrier_iff]; convert TauCeti.leechLattice.carrier.zero_mem using 1; ext; simp
theorem leechIntCarrier_add {a b : Fin 24 → ℤ} (ha : leechIntCarrier a) (hb : leechIntCarrier b) :
    leechIntCarrier (a + b) := by
  rw [leechIntCarrier_iff] at ha hb ⊢
  convert TauCeti.leechLattice.carrier.add_mem ha hb using 1; ext; simp [add_div]
theorem leechIntCarrier_neg {a : Fin 24 → ℤ} (ha : leechIntCarrier a) : leechIntCarrier (-a) := by
  rw [leechIntCarrier_iff] at ha ⊢
  convert TauCeti.leechLattice.carrier.neg_mem ha using 1; ext; simp [neg_div]
theorem leechIntCarrier_sub {a b : Fin 24 → ℤ} (ha : leechIntCarrier a) (hb : leechIntCarrier b) :
    leechIntCarrier (a - b) :=
  sub_eq_add_neg a b ▸ leechIntCarrier_add ha (leechIntCarrier_neg hb)

/-- Integer dot product of two `Fin 24 → ℤ` vectors. -/
@[expose] def leechIntDot (a b : Fin 24 → ℤ) : ℤ := ∑ i : Fin 24, a i * b i
/-- Definitional unfolding of `leechIntDot`. -/
theorem leechIntDot_def (a b : Fin 24 → ℤ) : leechIntDot a b = ∑ i : Fin 24, a i * b i := rfl
/-- Evaluation lemma for `leechIntDot`. -/
@[simp, grind =] theorem leechIntDot_apply (a b : Fin 24 → ℤ) :
    leechIntDot a b = ∑ i : Fin 24, a i * b i := rfl
theorem leechIntDot_comm (a b : Fin 24 → ℤ) : leechIntDot a b = leechIntDot b a := by
  simp only [leechIntDot_apply, mul_comm]
theorem leechIntDot_add_left (a b c : Fin 24 → ℤ) : leechIntDot (a + b) c =
    leechIntDot a c + leechIntDot b c := by simp [add_mul, Finset.sum_add_distrib]
theorem leechIntDot_add_right (a b c : Fin 24 → ℤ) : leechIntDot a (b + c) =
    leechIntDot a b + leechIntDot a c := by simp [mul_add, Finset.sum_add_distrib]
theorem leechIntDot_sub_left (a b c : Fin 24 → ℤ) : leechIntDot (a - b) c =
    leechIntDot a c - leechIntDot b c := by simp [sub_mul, Finset.sum_sub_distrib]
theorem leechIntDot_sub_right (a b c : Fin 24 → ℤ) : leechIntDot a (b - c) =
    leechIntDot a b - leechIntDot a c := by simp [mul_sub, Finset.sum_sub_distrib]
theorem leechIntDot_self_eq_sum_sq (a : Fin 24 → ℤ) : leechIntDot a a = ∑ i : Fin 24, a i ^ 2 := by
  simp only [leechIntDot_apply, sq]

/-- Integrality of the Leech lattice form implies `8 ∣ a · b` for integer representatives. -/
theorem dvd_eight_leechIntDot {a b : Fin 24 → ℤ} (ha : leechIntCarrier a)
    (hb : leechIntCarrier b) : (8 : ℤ) ∣ leechIntDot a b := by
  let xa : TauCeti.leechLattice := ⟨_, ha⟩; let xb : TauCeti.leechLattice := ⟨_, hb⟩
  have hcast := TauCeti.IntegralLattice.integralForm_cast TauCeti.leechLattice xa xb
  rw [TauCeti.leechLattice_form, TauCeti.ConstructionA.form_apply] at hcast
  have hdot : ((xa : Fin 24 → ℚ) ⬝ᵥ (xb : Fin 24 → ℚ)) / 2 = (leechIntDot a b : ℚ) / 8 := by
    simp only [dotProduct, leechIntDot_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, xa, xb]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show ((2 : ℕ) : ℚ) = 2 by norm_num, hdot] at hcast
  exact ⟨TauCeti.leechLattice.integralForm xa xb, by exact_mod_cast (by linarith :
    (leechIntDot a b : ℚ) = 8 * (TauCeti.leechLattice.integralForm xa xb : ℚ))⟩

/-- Minimum norm of the Leech lattice implies `32 ≤ a · a` for nonzero integer vectors. -/
theorem thirtyTwo_le_leechIntDot_self {a : Fin 24 → ℤ} (ha : leechIntCarrier a) (hne : a ≠ 0) :
    32 ≤ leechIntDot a a := by
  have hne_q : (fun i : Fin 24 ↦ (a i : ℚ) / 2) ≠ 0 := fun h0 ↦ hne <| funext fun i ↦ by
    exact_mod_cast (div_eq_zero_iff.mp (congrFun h0 i)).resolve_right (by norm_num)
  have hnorm := TauCeti.four_le_norm_leechLattice ha hne_q
  rw [TauCeti.leechLattice_norm_intCast_div_two a, ← leechIntDot_self_eq_sum_sq] at hnorm
  exact_mod_cast (by linarith : (32 : ℚ) ≤ (leechIntDot a a : ℚ))

/-- Embed an integer vector `Fin 24 → ℤ` into `EuclideanSpace ℝ (Fin 24)`. -/
@[expose] def intVecToEuclidean (a : Fin 24 → ℤ) : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 (fun i : Fin 24 ↦ (a i : ℝ))
/-- Definitional unfolding of `intVecToEuclidean`. -/
theorem intVecToEuclidean_def (a : Fin 24 → ℤ) :
    intVecToEuclidean a = WithLp.toLp 2 (fun i : Fin 24 ↦ (a i : ℝ)) := rfl
/-- Coordinate evaluation for `intVecToEuclidean`. -/
@[simp, grind =] theorem intVecToEuclidean_apply (a : Fin 24 → ℤ) (i : Fin 24) :
    intVecToEuclidean a i = (a i : ℝ) := rfl
theorem intVecToEuclidean_sub (a b : Fin 24 → ℤ) :
    intVecToEuclidean (a - b) = intVecToEuclidean a - intVecToEuclidean b := by ext; simp
theorem intVecToEuclidean_injective : Function.Injective intVecToEuclidean := fun _ _ hab ↦
  funext fun i ↦ Int.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 24) ↦ v i) hab)

/-- The Euclidean inner product of embedded integer vectors equals `leechIntDot`. -/
theorem inner_intVecToEuclidean_eq_leechIntDot (a b : Fin 24 → ℤ) :
    ⟪intVecToEuclidean a, intVecToEuclidean b⟫ = (leechIntDot a b : ℝ) := by
  rw [PiLp.inner_apply, leechIntDot_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- A pair in `ℝ^{24}` with nonzero Gram determinant has `22`-dim orthogonal complement. -/
theorem finrank_orth_pair_eq_22 {u v : EuclideanSpace ℝ (Fin 24)}
    (hgram : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 24))))ᗮ = 22 := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hdot (w : EuclideanSpace ℝ (Fin 24)) : c 0 * ⟪w, u⟫ + c 1 * ⟪w, v⟫ = 0 := by
      have := congrArg (⟪w, ·⟫) (show c 0 • u + c 1 • v = 0 by simpa [Fin.sum_univ_two] using hc)
      simp only [inner_add_right, inner_smul_right, inner_zero_right] at this; linarith
    have h1 := hdot u; have h2 : c 0 * ⟪u, v⟫ + c 1 * ⟪v, v⟫ = 0 := real_inner_comm v u ▸ hdot v
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (show c 0 * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) = 0 by
      linear_combination ⟪v, v⟫ * h1 - ⟪u, v⟫ * h2)).resolve_right hgram
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (show c 1 * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) = 0 by
      linear_combination -⟪u, v⟫ * h1 + ⟪u, u⟫ * h2)).resolve_right hgram
    intro i; fin_cases i <;> assumption
  have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u, v} : Set _))
  rw [show Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set _)) = 2 by
    rw [← show Set.range ![u, v] = ({u, v} : Set (EuclideanSpace ℝ (Fin 24))) by
      ext; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin],
    finrank_euclideanSpace_fin] at htot; omega

/-- Isometric identification of `(span {u, v})ᗮ` in `ℝ^{24}` with `EuclideanSpace ℝ (Fin 22)`. -/
def orthPairEquiv22 {u v : EuclideanSpace ℝ (Fin 24)}
    (hgram : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 ≠ 0) :
    (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 24))))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 22) :=
  ((stdOrthonormalBasis ℝ (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 24))))ᗮ).reindex
    (finCongr (finrank_orth_pair_eq_22 hgram))).repr

/-! ### 2. Fast Binary Golay Bitmask Bridge and Octad Enumeration -/

/-- Bitmask of row `i` of the `12 × 12` parity block of `TauCeti.BinaryGolay.block`. -/
@[expose] def blockRowMask (i : Fin 12) : ℕ :=
  match i.val with
  | 0 => 0xffe | 1 => 0x477 | 2 => 0xa3b | 3 => 0xd1d | 4 => 0x68f | 5 => 0xb47
  | 6 => 0xda3 | 7 => 0xed1 | 8 => 0x769 | 9 => 0x3b5 | 10 => 0x1db | _ => 0x8ed

/-- `12`-bit parity mask for the extended binary Golay codeword indexed by `n < 4096`. -/
@[expose] def golayParityMask (n : ℕ) : ℕ :=
  (if n.testBit 0 then 0xffe else 0) ^^^ (if n.testBit 1 then 0x477 else 0) ^^^
  (if n.testBit 2 then 0xa3b else 0) ^^^ (if n.testBit 3 then 0xd1d else 0) ^^^
  (if n.testBit 4 then 0x68f else 0) ^^^ (if n.testBit 5 then 0xb47 else 0) ^^^
  (if n.testBit 6 then 0xda3 else 0) ^^^ (if n.testBit 7 then 0xed1 else 0) ^^^
  (if n.testBit 8 then 0x769 else 0) ^^^ (if n.testBit 9 then 0x3b5 else 0) ^^^
  (if n.testBit 10 then 0x1db else 0) ^^^ (if n.testBit 11 then 0x8ed else 0)

/-- `24`-bit extended binary Golay codeword mask indexed by `n < 4096`. -/
@[expose] def golayWordMask (n : ℕ) : ℕ := (n % 4096) + 4096 * golayParityMask n

/-- Bit-count of the lowest `k` bits of `w`. -/
@[expose] def popcountAux (w : ℕ) : ℕ → ℕ
  | 0 => 0 | k + 1 => popcountAux w k + if w.testBit k then 1 else 0

/-- Lowest `12` bits of `n` as a vector in `Fin 12 → ZMod 2`. -/
@[expose] def bitsToZMod12 (n : ℕ) (i : Fin 12) : ZMod 2 := if n.testBit i.val then 1 else 0

/-- Extended binary Golay codeword indexed by `n`. -/
@[expose] def golayCodewordOfNat (n : ℕ) : Fin 24 → ZMod 2 :=
  Fin.append (bitsToZMod12 n) (Matrix.vecMul (bitsToZMod12 n) TauCeti.BinaryGolay.block)

/-- Every `golayCodewordOfNat n` belongs to `TauCeti.BinaryGolay.code`. -/
theorem golayCodewordOfNat_mem_code (n : ℕ) :
    golayCodewordOfNat n ∈ TauCeti.BinaryGolay.code :=
  TauCeti.BinaryGolay.mem_code_iff.mpr ⟨bitsToZMod12 n, rfl⟩

/-- Bit `k` of `golayWordMask n` matches `n` on `k < 12` and `golayParityMask n` on `k ≥ 12`. -/
theorem testBit_golayWordMask {n k : ℕ} (hn : n < 4096) : (golayWordMask n).testBit k =
    if k < 12 then n.testBit k else (golayParityMask n).testBit (k - 12) := by
  unfold golayWordMask; rw [Nat.mod_eq_of_lt hn, add_comm, show (4096 : ℕ) = 2 ^ 12 by norm_num]
  exact Nat.testBit_two_pow_mul_add (golayParityMask n) (by norm_num; exact hn) k

/-- Coordinate evaluation of `golayCodewordOfNat n` via `golayWordMask n`. -/
theorem golayCodewordOfNat_apply {n : ℕ} (hn : n < 4096) (k : Fin 24) :
    golayCodewordOfNat n k = if (golayWordMask n).testBit k.val then 1 else 0 := by
  have hblk (i j : Fin 12) : TauCeti.BinaryGolay.block i j =
      if (blockRowMask i).testBit j.val then 1 else 0 := by
    rw [TauCeti.BinaryGolay.block_apply]; fin_cases i <;> fin_cases j <;> decide +kernel
  have hvec (j : Fin 12) : (Matrix.vecMul (bitsToZMod12 n) TauCeti.BinaryGolay.block) j =
      if (golayParityMask n).testBit j.val then 1 else 0 := by
    have hxor (a b m : ℕ) : (if (a ^^^ b).testBit m then (1 : ZMod 2) else 0) =
        (if a.testBit m then 1 else 0) + (if b.testBit m then 1 else 0) := by
      rw [Nat.testBit_xor]; cases a.testBit m <;> cases b.testBit m <;> decide
    have hmul (p : Bool) (m r : ℕ) : (if p then (1 : ZMod 2) else 0) *
        (if m.testBit r then 1 else 0) = if (if p then m else 0).testBit r then 1 else 0 := by
      cases p <;> simp
    simp only [Matrix.vecMul, dotProduct, bitsToZMod12, hblk]; repeat rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero, add_zero, blockRowMask, Fin.val_zero, Fin.val_succ,
      Nat.reduceAdd, hmul]
    repeat rw [← add_assoc]
    simp only [← hxor]; rfl
  unfold golayCodewordOfNat; refine Fin.addCases (m := 12) (n := 12) (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [bitsToZMod12, testBit_golayWordMask hn, i.isLt]
  · rw [Fin.append_right, hvec]; simp [testBit_golayWordMask hn]

/-- Hamming weight of `golayCodewordOfNat n` equals `popcountAux (golayWordMask n) 24`. -/
theorem hammingNorm_golayCodewordOfNat {n : ℕ} (hn : n < 4096) :
    hammingNorm (golayCodewordOfNat n) = popcountAux (golayWordMask n) 24 := by
  have hpop (w n : ℕ) : popcountAux w n = ∑ k ∈ Finset.range n, if w.testBit k then 1 else 0 := by
    induction n with | zero => rfl | succ k ih => rw [popcountAux, Finset.sum_range_succ, ih]
  rw [hammingNorm, hpop, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ if (golayWordMask n).testBit k then 1 else 0) 24]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [golayCodewordOfNat_apply hn k]; cases (golayWordMask n).testBit k.val <;> simp

/-- Chunk `q ∈ {0, 1, 2, 3}` of `256` indices `m` where `b + 4 * m` defines a Golay octad. -/
@[expose] def octadChunk (b q : ℕ) : List ℕ :=
  ((List.range 256).map (256 * q + ·)).filter fun m ↦
    popcountAux (golayWordMask (b + 4 * m)) 24 == 8

/-- Full list of indices `m < 1024` such that `b + 4 * m` defines a Golay octad. -/
@[expose] def octadIdxList (b : ℕ) : List ℕ :=
  octadChunk b 0 ++ octadChunk b 1 ++ octadChunk b 2 ++ octadChunk b 3

/-- Definitional unfolding of `octadIdxList`. -/
theorem octadIdxList_def (b : ℕ) :
    octadIdxList b = octadChunk b 0 ++ octadChunk b 1 ++ octadChunk b 2 ++ octadChunk b 3 := rfl

/-- There are `77` Golay octads containing both coordinates `0` and `1` (`b = 3`). -/
theorem s100IdxList_length : (octadIdxList 3).length = 77 := by
  simp [octadIdxList, show (octadChunk 3 0).length = 40 by decide +kernel,
    show (octadChunk 3 1).length = 16 by decide +kernel,
    show (octadChunk 3 2).length = 16 by decide +kernel,
    show (octadChunk 3 3).length = 5 by decide +kernel]

/-- There are `176` Golay octads containing coordinate `0` and avoiding `1` (`b = 1`). -/
theorem s352IdxList_length : (octadIdxList 1).length = 176 := by
  simp [octadIdxList, show (octadChunk 1 0).length = 80 by decide +kernel,
    show (octadChunk 1 1).length = 40 by decide +kernel,
    show (octadChunk 1 2).length = 40 by decide +kernel,
    show (octadChunk 1 3).length = 16 by decide +kernel]

/-- There are `176` Golay octads avoiding coordinate `0` and containing `1` (`b = 2`). -/
theorem octadIdxList_two_length : (octadIdxList 2).length = 176 := by
  simp [octadIdxList, show (octadChunk 2 0).length = 80 by decide +kernel,
    show (octadChunk 2 1).length = 40 by decide +kernel,
    show (octadChunk 2 2).length = 40 by decide +kernel,
    show (octadChunk 2 3).length = 16 by decide +kernel]

/-- Elements of `octadChunk b q` lie in `[256*q, 256*(q+1))` and yield weight-`8` codewords. -/
theorem mem_octadChunk_bounds {b q m : ℕ} (hm : m ∈ octadChunk b q) :
    256 * q ≤ m ∧ m < 256 * (q + 1) ∧ popcountAux (golayWordMask (b + 4 * m)) 24 = 8 := by
  simp only [octadChunk, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq] at hm
  rcases hm with ⟨⟨_, _, rfl⟩, hp⟩; exact ⟨by omega, by omega, hp⟩

/-- Every element of `octadIdxList b` is `< 1024` and gives a weight-`8` Golay codeword. -/
theorem octadIdx_prop {b n : ℕ} (hi : n < (octadIdxList b).length) :
    (octadIdxList b)[n] < 1024 ∧
      popcountAux (golayWordMask (b + 4 * (octadIdxList b)[n])) 24 = 8 := by
  have hm := List.getElem_mem hi; change _ ∈ octadChunk b 0 ++ _ ++ _ ++ _ at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h <;> have hb := mem_octadChunk_bounds h <;>
    exact ⟨by omega, hb.2.2⟩

/-- The `i`-th Golay octad with first two bits prescribed by `b`. -/
@[expose] def octadCode (b m : ℕ) (hm : (octadIdxList b).length = m) (i : Fin m) :
    Fin 24 → ZMod 2 :=
  golayCodewordOfNat (b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt))

/-- Evaluation lemma for `octadCode`. -/
theorem octadCode_apply {b m : ℕ} (hm : (octadIdxList b).length = m) (i : Fin m) (k : Fin 24) :
    octadCode b m hm i k =
      golayCodewordOfNat (b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt)) k := rfl

private abbrev s100OctadCodes := octadCode 3 77 s100IdxList_length
private abbrev s352OctadCodes := octadCode 1 176 s352IdxList_length

/-- Every `octadCode b m hm i` lies in `TauCeti.BinaryGolay.code`. -/
theorem octadCode_mem_code {b m : ℕ} (hm : (octadIdxList b).length = m) (i : Fin m) :
    octadCode b m hm i ∈ TauCeti.BinaryGolay.code :=
  golayCodewordOfNat_mem_code _

/-- Every `octadCode b m hm i` (`b < 4`) has Hamming weight `8`. -/
theorem octadCode_hammingNorm {b m : ℕ} (hb : b < 4) (hm : (octadIdxList b).length = m)
    (i : Fin m) : hammingNorm (octadCode b m hm i) = 8 := by
  have hp := octadIdx_prop (b := b) (by rw [hm]; exact i.isLt)
  unfold octadCode; rw [hammingNorm_golayCodewordOfNat (by omega)]; exact hp.2

/-- Coordinates `0` and `1` of `octadCode b m hm i` match the low two bits of `b`. -/
theorem octadCode_head {b m : ℕ} (hb : b < 4) (hm : (octadIdxList b).length = m) (i : Fin m) :
    octadCode b m hm i 0 = (if b % 2 = 1 then 1 else 0) ∧
    octadCode b m hm i 1 = (if (b / 2) % 2 = 1 then 1 else 0) := by
  have hlt : b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt) < 4096 := by
    have := (octadIdx_prop (b := b) (by rw [hm]; exact i.isLt)).1; omega
  unfold octadCode
  simp only [golayCodewordOfNat_apply hlt, testBit_golayWordMask hlt, Fin.val_zero, Fin.val_one,
    Nat.ofNat_pos, show (1 : ℕ) < 12 by omega, ↓reduceIte, Nat.testBit_zero, Nat.testBit_succ]
  rw [show (b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt)) % 2 = b % 2 by omega,
    show (b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt)) / 2 % 2 =
      (b / 2) % 2 by omega]
  constructor <;> [cases hc : decide (b % 2 = 1); cases hc : decide (b / 2 % 2 = 1)] <;> simp_all

/-- `octadIdxList b` has no duplicate entries. -/
theorem octadIdxList_nodup (b : ℕ) : (octadIdxList b).Nodup := by
  have hc (q : ℕ) : (octadChunk b q).Nodup :=
    (List.nodup_range.map fun _ _ h ↦ by omega).filter _
  have hd {q₁ q₂ : ℕ} (hq : q₁ ≠ q₂) : List.Disjoint (octadChunk b q₁) (octadChunk b q₂) :=
    fun _ hx hy ↦ by
      have h1 := mem_octadChunk_bounds hx; have h2 := mem_octadChunk_bounds hy; omega
  exact (((hc 0).append (hc 1) (hd (by omega))).append (hc 2)
    (List.disjoint_append_left.mpr ⟨hd (by omega), hd (by omega)⟩)).append (hc 3)
    (List.disjoint_append_left.mpr ⟨List.disjoint_append_left.mpr
      ⟨hd (by omega), hd (by omega)⟩, hd (by omega)⟩)

/-- `octadCode b m hm` is injective whenever `b < 4`. -/
theorem octadCode_injective {b m : ℕ} (hb : b < 4) (hm : (octadIdxList b).length = m) :
    Function.Injective (octadCode b m hm) := by
  intro i j hij
  have hi_lt : b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt) < 4096 := by
    have := (octadIdx_prop (b := b) (by rw [hm]; exact i.isLt)).1; omega
  have hj_lt : b + 4 * (octadIdxList b)[j.val]'(by rw [hm]; exact j.isLt) < 4096 := by
    have := (octadIdx_prop (b := b) (by rw [hm]; exact j.isLt)).1; omega
  have hnat : b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt) =
      b + 4 * (octadIdxList b)[j.val]'(by rw [hm]; exact j.isLt) := by
    apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < 12
    · have hk' := congrFun hij ⟨k, by omega⟩; dsimp only [octadCode] at hk'
      rw [golayCodewordOfNat_apply hi_lt, golayCodewordOfNat_apply hj_lt,
        testBit_golayWordMask hi_lt, testBit_golayWordMask hj_lt] at hk'
      simp only [hk, ↓reduceIte] at hk'
      cases hi_b : (b + 4 * (octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt)).testBit k <;>
      cases hj_b : (b + 4 * (octadIdxList b)[j.val]'(by rw [hm]; exact j.isLt)).testBit k <;>
        simp [hi_b, hj_b] at hk' ⊢
    · have hpow : (4096 : ℕ) ≤ 2 ^ k :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ k))
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi_lt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hj_lt hpow)]
  exact Fin.ext ((List.Nodup.getElem_inj_iff (octadIdxList_nodup b)).mp (by omega))

/-- Filtering `Fin m` by a boolean predicate on list elements matches `List.countP`. -/
theorem card_filter_getElem_eq_countP {α : Type*} (p : α → Bool) (l : List α) {m : ℕ}
    (hm : l.length = m) :
    (Finset.univ.filter fun i : Fin m ↦ p (l[i.val]'(by omega)) = true).card = l.countP p := by
  subst hm; induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons]
    have hcard :
        (Finset.univ.filter fun i : Fin (x :: xs).length ↦ p ((x :: xs)[i.val]) = true).card =
        (if p x = true then 1 else 0) +
          (Finset.univ.filter fun i : Fin xs.length ↦ p (xs[i.val]) = true).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Fin.sum_univ_succ (n := xs.length) fun i : Fin (xs.length + 1) ↦
        if p ((x :: xs)[i.val]) = true then 1 else 0
    rw [hcard, ih]; cases p x <;> simp [Nat.add_comm]

private theorem s100OctadCodes_coord_card (k : Fin 24) (hk : 2 ≤ k.val) :
    (Finset.univ.filter fun i : Fin 77 ↦ s100OctadCodes i k = 1).card = 21 := by
  let j : Fin 22 := ⟨k.val - 2, by omega⟩
  let p : ℕ → Bool := fun m ↦ (golayWordMask (3 + 4 * m)).testBit (j.val + 2)
  let cnts (q : ℕ) : List ℕ := (List.range 22).map fun t ↦
    ((octadChunk 3 q).map fun m ↦ golayWordMask (3 + 4 * m)).countP fun w ↦ w.testBit (t + 2)
  have hfilt : (Finset.univ.filter fun i : Fin 77 ↦ s100OctadCodes i k = 1) =
      Finset.univ.filter fun i : Fin 77 ↦
        p ((octadIdxList 3)[i.val]'(by rw [s100IdxList_length]; exact i.isLt)) = true := by
    refine Finset.filter_congr fun i _ ↦ ?_
    have hp := octadIdx_prop (b := 3) (by rw [s100IdxList_length]; exact i.isLt)
    dsimp only [s100OctadCodes, octadCode, p]
    rw [golayCodewordOfNat_apply (by omega) k, show k.val = j.val + 2 by dsimp [j]; omega]
    cases (golayWordMask (3 + 4 * (octadIdxList 3)[i.val]'(by
      rw [s100IdxList_length]; exact i.isLt))).testBit (j.val + 2) <;> simp
  have hgetD (q : ℕ) : (cnts q).getD j.val 0 = (octadChunk 3 q).countP p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    simp [List.countP_map, Function.comp_def, p]
  have hsum : ∀ n : Fin 22, (cnts 0).getD n.val 0 + (cnts 1).getD n.val 0 +
      (cnts 2).getD n.val 0 + (cnts 3).getD n.val 0 = 21 := by
    rw [show cnts 0 = List.replicate 8 12 ++ [0, 0] ++ List.replicate 12 12 by decide +kernel,
      show cnts 1 = List.replicate 8 4 ++ [16, 0] ++ List.replicate 12 4 by decide +kernel,
      show cnts 2 = List.replicate 8 4 ++ [0, 16] ++ List.replicate 12 4 by decide +kernel,
      show cnts 3 = List.replicate 8 1 ++ [5, 5] ++ List.replicate 12 1 by decide +kernel]
    intro n; fin_cases n <;> decide
  rw [hfilt, card_filter_getElem_eq_countP p _ s100IdxList_length, octadIdxList,
    List.countP_append, List.countP_append, List.countP_append, ← hgetD 0, ← hgetD 1,
    ← hgetD 2, ← hgetD 3]
  exact hsum j


/-! ### 3. Integer Leech Realizations `s100Int` and `s352Int` -/

private def w1d : Fin 24 → ℤ := TauCeti.leechPairVector 0 1 1 (-1)
private def w2d (k : Fin 24) : ℤ := if k = 0 then 5 else 1
private theorem w2d_carrier : leechIntCarrier w2d := by
  have heq : w2d = TauCeti.leechOddVector 0 0 +
      TauCeti.leechPairVector 0 1 1 1 + TauCeti.leechPairVector 0 1 1 (-1) := by
    ext k; simp only [w2d, Pi.add_apply, TauCeti.leechOddVector_apply,
      TauCeti.leechPairVector_apply, Pi.zero_apply, ZMod.val_zero, mul_one, Units.val_one,
      Units.val_neg]
    by_cases h0 : k = 0 <;> [subst h0; (by_cases h1 : k = 1 <;> [subst h1; skip])] <;> simp [*]
  rw [heq]; exact leechIntCarrier_add (leechIntCarrier_add
    (TauCeti.leechOddVector_mem TauCeti.BinaryGolay.code.zero_mem 0).1
    (TauCeti.leechPairVector_mem (by decide : (0 : Fin 24) ≠ 1) 1 1).1)
    (TauCeti.leechPairVector_mem (by decide : (0 : Fin 24) ≠ 1) 1 (-1)).1
private theorem dot_w1d_w1d : leechIntDot w1d w1d = 32 :=
  leechIntDot_self_eq_sum_sq w1d ▸
    (TauCeti.leechPairVector_mem (by decide : (0 : Fin 24) ≠ 1) 1 (-1)).2
private theorem dot_w1d_w2d : leechIntDot w1d w2d = 16 := by
  simp only [leechIntDot_apply, show ∀ k, w1d k * w2d k =
    if k = 0 then 20 else if k = 1 then -4 else 0 by
      intro k; unfold w1d w2d; simp [TauCeti.leechPairVector_apply]; split_ifs <;> omega]
  decide +kernel
private theorem dot_w2d_w2d : leechIntDot w2d w2d = 48 := by
  simp only [leechIntDot_apply, show ∀ k, w2d k * w2d k = if k = 0 then 25 else 1 by
    intro k; unfold w2d; split_ifs <;> omega]; decide +kernel
private theorem dot_w1d_eq (a : Fin 24 → ℤ) : leechIntDot a w1d = 4 * a 0 - 4 * a 1 := by
  have h (k : Fin 24) : a k * w1d k =
      (if k = 0 then 4 * a 0 else 0) + (if k = 1 then -4 * a 1 else 0) := by
    simp only [w1d, TauCeti.leechPairVector_apply, Units.val_one, Units.val_neg]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp_all <;> ring
  simp only [leechIntDot_apply, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; ring
private theorem dot_w2d_eq (a : Fin 24 → ℤ) :
    leechIntDot a w2d = 4 * a 0 + ∑ k : Fin 24, a k := by
  have h (k : Fin 24) : a k * w2d k = (if k = 0 then 4 * a 0 else 0) + a k := by
    unfold w2d; split_ifs with h0 <;> [subst h0; skip] <;> ring
  simp only [leechIntDot_apply, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
/-- The integer sum of `ZMod 2` coordinate values equals the Hamming weight. -/
theorem sum_zmod2_val_eq_hammingNorm (c : Fin 24 → ZMod 2) :
    (∑ k : Fin 24, ((c k).val : ℤ)) = (hammingNorm c : ℤ) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; generalize c k = x; fin_cases x <;> rfl
private def s100Int (i : Fin 100) : Fin 24 → ℤ :=
  if hi : i.val < 22 then TauCeti.leechPairVector 0 ⟨i.val + 2, by omega⟩ 1 1
  else if i.val = 22 then TauCeti.leechOddVector 0 1
  else TauCeti.leechOddVector (s100OctadCodes ⟨i.val - 23, by omega⟩) 0
private def s352Int (i : Fin 352) : Fin 24 → ℤ :=
  if h176 : i.val < 176 then TauCeti.leechOctadVector (s352OctadCodes ⟨i.val, h176⟩) 0
  else w2d - TauCeti.leechOctadVector (s352OctadCodes ⟨i.val - 176, by omega⟩) 0
private theorem s100Int_props (i : Fin 100) :
    (leechIntCarrier (s100Int i) ∧ leechIntDot (s100Int i) (s100Int i) = 32) ∧
    leechIntDot (s100Int i) w1d = 16 ∧ leechIntDot (s100Int i) w2d = 24 := by
  unfold s100Int; split_ifs with h22 h23
  · let t : Fin 24 := ⟨i.val + 2, by omega⟩
    have ht0 : (0 : Fin 24) ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [t] at this; omega
    have hm := TauCeti.leechPairVector_mem ht0 1 1
    have hpt (k : Fin 24) : TauCeti.leechPairVector 0 t 1 1 k =
        (if k = 0 then (4 : ℤ) else 0) + (if k = t then 4 else 0) := by
      simp only [TauCeti.leechPairVector_apply, Units.val_one, mul_one]
      by_cases h0 : k = 0 <;> [subst h0; skip] <;>
        [simp [ht0]; (by_cases ht : k = t <;> simp [h0, ht, ht0.symm])]
    refine ⟨⟨hm.1, leechIntDot_self_eq_sum_sq _ ▸ hm.2⟩,
      by rw [dot_w1d_eq]; simp [TauCeti.leechPairVector_apply], ?_⟩
    rw [dot_w2d_eq, Finset.sum_congr rfl (fun k _ ↦ hpt k), Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [TauCeti.leechPairVector_apply]
  · have hm := TauCeti.leechOddVector_mem TauCeti.BinaryGolay.code.zero_mem 1
    refine ⟨⟨hm.1, leechIntDot_self_eq_sum_sq _ ▸ hm.2⟩,
      by rw [dot_w1d_eq]; simp [TauCeti.leechOddVector_apply], ?_⟩
    rw [dot_w2d_eq, show ∑ k : Fin 24, TauCeti.leechOddVector 0 1 k = 20 by
      simp only [show ∀ k : Fin 24, TauCeti.leechOddVector 0 1 k = if k = 1 then -3 else 1 by
        intro k; simp [TauCeti.leechOddVector_apply]]; decide +kernel]
    simp [TauCeti.leechOddVector_apply]
  · set c := s100OctadCodes ⟨i.val - 23, by omega⟩
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    have hhead : c 0 = 1 ∧ c 1 = 1 := by
      simpa using octadCode_head (by omega) s100IdxList_length ⟨i.val - 23, by omega⟩
    have hm := TauCeti.leechOddVector_mem
      (octadCode_mem_code s100IdxList_length ⟨i.val - 23, by omega⟩) 0
    have hsplit (k : Fin 24) : TauCeti.leechOddVector c 0 k =
        (1 - 2 * ((c k).val : ℤ)) + (if k = 0 then (4 : ℤ) else 0) := by
      by_cases h0 : k = 0 <;> [subst h0; skip] <;> simp [TauCeti.leechOddVector_apply, *]
    have hsum : ∑ k : Fin 24, TauCeti.leechOddVector c 0 k = 12 := by
      rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_zmod2_val_eq_hammingNorm,
        octadCode_hammingNorm (by omega) s100IdxList_length _]
      simp only [Finset.mem_univ, ↓reduceIte]; norm_num
    refine ⟨⟨hm.1, leechIntDot_self_eq_sum_sq _ ▸ hm.2⟩,
      by rw [dot_w1d_eq]; simp [TauCeti.leechOddVector_apply, hhead.1, hhead.2, hz1],
      by rw [dot_w2d_eq, hsum, show TauCeti.leechOddVector c 0 0 = 3 by
        simp [TauCeti.leechOddVector_apply, hhead.1, hz1]]; norm_num⟩
private theorem s100Int_injective : Function.Injective s100Int := by
  intro i j hij; have h0 := congrFun hij 0
  have hz (m : Fin 100) : s100Int m 0 =
      if m.val < 22 then 4 else if m.val = 22 then 1 else 3 := by
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    unfold s100Int; split_ifs
    · simp [TauCeti.leechPairVector_apply]
    · simp [TauCeti.leechOddVector_apply]
    · have hh := octadCode_head (by omega) s100IdxList_length ⟨m.val - 23, by omega⟩
      simp [TauCeti.leechOddVector_apply, (by simpa using hh.1 : s100OctadCodes _ 0 = 1), hz1]
  rw [hz, hz] at h0; by_cases hi22 : i.val < 22 <;> by_cases hj22 : j.val < 22
  · have h2 : s100Int j ⟨i.val + 2, by omega⟩ = 4 := by
      rw [← hij]; simp [s100Int, hi22, TauCeti.leechPairVector_apply]
    simp only [s100Int, hj22, ↓reduceDIte, TauCeti.leechPairVector_apply, Units.val_one,
      mul_one] at h2
    split_ifs at h2 with h0' heq
    · exact absurd (congrArg Fin.val h0') (by simp)
    · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · norm_num at h2
  · split_ifs at h0 <;> omega
  · split_ifs at h0 <;> omega
  · by_cases hi23 : i.val = 22 <;> by_cases hj23 : j.val = 22
    · exact Fin.ext (by omega)
    · split_ifs at h0; omega
    · split_ifs at h0; omega
    · have hc : s100OctadCodes ⟨i.val - 23, by omega⟩ =
          s100OctadCodes ⟨j.val - 23, by omega⟩ := by
        ext k; have hk := congrFun hij k
        simp only [s100Int, hi22, hi23, hj22, hj23, ↓reduceDIte, ↓reduceIte,
          TauCeti.leechOddVector_apply] at hk
        have hnz : (if k = 0 then (-3 : ℤ) else 1) ≠ 0 := by split_ifs <;> norm_num
        exact ZMod.val_injective 2 (by have := mul_left_cancel₀ hnz hk; omega)
      have hfin := congrArg Fin.val (octadCode_injective (by omega) s100IdxList_length hc)
      dsimp at hfin; exact Fin.ext (by omega)
private theorem s100Int_sum : ∑ i : Fin 100, s100Int i = (30 : ℤ) • w1d + (40 : ℤ) • w2d := by
  ext k; rw [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [smul_eq_mul]
  have hsplit : ∑ i : Fin 100, s100Int i k =
      (∑ i : Fin 22, TauCeti.leechPairVector 0 ⟨i.val + 2, by omega⟩ 1 1 k) +
      TauCeti.leechOddVector 0 1 k +
      ∑ i : Fin 77, TauCeti.leechOddVector (s100OctadCodes i) 0 k := by
    rw [← Equiv.sum_comp (finCongr (by decide : 22 + (1 + 77) = 100)), Fin.sum_univ_add,
      Fin.sum_univ_add, Fin.sum_univ_one, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
      simp [s100Int, i.isLt]) (by simp [s100Int])) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have h3 : (⟨22 + (1 + i.val) - 23, by omega⟩ : Fin 77) = i := Fin.ext (by dsimp; omega)
    simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, s100Int, h3,
      show ¬(22 + (1 + i.val) < 22) by omega, show 22 + (1 + i.val) ≠ 22 by omega,
      ↓reduceDIte, ↓reduceIte]
  have hhead (i : Fin 77) : s100OctadCodes i 0 = 1 ∧ s100OctadCodes i 1 = 1 := by
    simpa using octadCode_head (by omega) s100IdxList_length i
  have hw1 (m : Fin 24) : w1d m = if m = 0 then 4 else if m = 1 then -4 else 0 := by
    simp [w1d, TauCeti.leechPairVector_apply]
  rw [hsplit, hw1, w2d]; have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
  by_cases hk0 : k = 0
  · subst hk0
    rw [show ∑ i : Fin 22, TauCeti.leechPairVector 0 ⟨i.val + 2, by omega⟩ 1 1 0 = 88 by
      simp [TauCeti.leechPairVector_apply]]
    simp [TauCeti.leechOddVector_apply, fun i ↦ (hhead i).1, hz1]
  · by_cases hk1 : k = 1
    · subst hk1
      rw [Finset.sum_eq_zero fun i _ ↦ by
        have hne : (1 : Fin 24) ≠ ⟨i.val + 2, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [TauCeti.leechPairVector_apply, hne]]
      simp [TauCeti.leechOddVector_apply, fun i ↦ (hhead i).2, hz1]
    · have hk2 : 2 ≤ k.val := by have := Fin.val_ne_of_ne hk0; have := Fin.val_ne_of_ne hk1; omega
      have hp : ∑ i : Fin 22, TauCeti.leechPairVector 0 ⟨i.val + 2, by omega⟩ 1 1 k = 4 := by
        rw [Finset.sum_eq_single ⟨k.val - 2, by omega⟩]
        · have heq : (⟨(⟨k.val - 2, by omega⟩ : Fin 22).val + 2, by omega⟩ : Fin 24) = k :=
            Fin.ext (by dsimp; omega)
          simp [TauCeti.leechPairVector_apply, hk0, heq]
        · intro b _ hb
          have hne : k ≠ ⟨b.val + 2, by omega⟩ := fun h ↦ hb (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega))
          simp [TauCeti.leechPairVector_apply, hk0, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h77 : ∑ i : Fin 77, TauCeti.leechOddVector (s100OctadCodes i) 0 k = 35 := by
        have ht (i : Fin 77) : TauCeti.leechOddVector (s100OctadCodes i) 0 k =
            1 - 2 * if s100OctadCodes i k = 1 then (1 : ℤ) else 0 := by
          simp only [TauCeti.leechOddVector_apply, hk0, ↓reduceIte, one_mul]
          generalize s100OctadCodes i k = x; fin_cases x <;> decide
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
          s100OctadCodes_coord_card k hk2]; simp
      rw [hp, h77]; simp [TauCeti.leechOddVector_apply, hk0, hk1]
private theorem s352Int_props (i : Fin 352) :
    (leechIntCarrier (s352Int i) ∧ leechIntDot (s352Int i) (s352Int i) = 32) ∧
    leechIntDot (s352Int i) w1d = 8 ∧ leechIntDot (s352Int i) w2d = 24 := by
  have ho (m : Fin 176) :
      (leechIntCarrier (TauCeti.leechOctadVector (s352OctadCodes m) 0) ∧
        leechIntDot (TauCeti.leechOctadVector (s352OctadCodes m) 0)
          (TauCeti.leechOctadVector (s352OctadCodes m) 0) = 32) ∧
      leechIntDot (TauCeti.leechOctadVector (s352OctadCodes m) 0) w1d = 8 ∧
      leechIntDot (TauCeti.leechOctadVector (s352OctadCodes m) 0) w2d = 24 := by
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    have hhead : s352OctadCodes m 0 = 1 ∧ s352OctadCodes m 1 = 0 := by
      simpa using octadCode_head (by omega) s352IdxList_length m
    have hm := TauCeti.leechOctadVector_mem (octadCode_mem_code s352IdxList_length m)
      (octadCode_hammingNorm (by omega) s352IdxList_length m) (fun _ _ ↦ rfl) (by
        change Even (hammingNorm (0 : Fin 24 → ZMod 2)); rw [hammingNorm_zero]; exact Even.zero)
    have hsum : ∑ k : Fin 24, TauCeti.leechOctadVector (s352OctadCodes m) 0 k = 16 := by
      simp_rw [show ∀ k, TauCeti.leechOctadVector (s352OctadCodes m) 0 k =
        2 * ((s352OctadCodes m k).val : ℤ) from fun k ↦ by simp [TauCeti.leechOctadVector_apply],
        ← Finset.mul_sum, sum_zmod2_val_eq_hammingNorm,
        octadCode_hammingNorm (by omega) s352IdxList_length m]; norm_num
    refine ⟨⟨hm.1, leechIntDot_self_eq_sum_sq _ ▸ hm.2⟩,
      by rw [dot_w1d_eq]; simp [TauCeti.leechOctadVector_apply, hhead.1, hhead.2, hz1],
      by rw [dot_w2d_eq, hsum]; simp [TauCeti.leechOctadVector_apply, hhead.1, hz1]⟩
  unfold s352Int; split_ifs with hi
  · exact ho _
  · have hp := ho ⟨i.val - 176, by omega⟩
    refine ⟨⟨leechIntCarrier_sub w2d_carrier hp.1.1, ?_⟩, ?_, ?_⟩
    · rw [leechIntDot_sub_left, leechIntDot_sub_right, leechIntDot_sub_right, dot_w2d_w2d,
        leechIntDot_comm w2d, hp.2.2, hp.1.2]; norm_num
    · rw [leechIntDot_sub_left, leechIntDot_comm w2d, dot_w1d_w2d, hp.2.1]; norm_num
    · rw [leechIntDot_sub_left, dot_w2d_w2d, hp.2.2]; norm_num
private theorem s352Int_injective : Function.Injective s352Int := by
  intro i j hij; have h0 := congrFun hij 0
  have hz (m : Fin 352) : s352Int m 0 = if m.val < 176 then 2 else 3 := by
    have h1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    have hh (t : Fin 176) : s352OctadCodes t 0 = 1 := by
      simpa using (octadCode_head (by omega) s352IdxList_length t).1
    unfold s352Int; split_ifs <;> simp [w2d, TauCeti.leechOctadVector_apply, hh, h1]
  have hc_inj (a b : Fin 176) (heq : TauCeti.leechOctadVector (s352OctadCodes a) 0 =
      TauCeti.leechOctadVector (s352OctadCodes b) 0) : a.val = b.val := by
    have hc : s352OctadCodes a = s352OctadCodes b := by
      ext k; have hk := congrFun heq k
      simp only [TauCeti.leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero] at hk
      exact ZMod.val_injective 2 (by omega)
    exact congrArg Fin.val (octadCode_injective (by omega) s352IdxList_length hc)
  rw [hz, hz] at h0; by_cases hi : i.val < 176 <;> by_cases hj : j.val < 176
  · exact Fin.ext (hc_inj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by simpa [s352Int, hi, hj] using hij))
  · simp [hi, hj] at h0
  · simp [hi, hj] at h0
  · have hsub : TauCeti.leechOctadVector (s352OctadCodes ⟨i.val - 176, by omega⟩) 0 =
        TauCeti.leechOctadVector (s352OctadCodes ⟨j.val - 176, by omega⟩) 0 := by
      ext k; have hk := congrFun hij k
      simp only [s352Int, hi, hj, ↓reduceDIte, Pi.sub_apply] at hk; omega
    have hfin := hc_inj ⟨i.val - 176, by omega⟩ ⟨j.val - 176, by omega⟩ hsub
    dsimp at hfin; exact Fin.ext (by omega)

/-! ### 4. Algebraic `{8, 16}` Integer Inner-Product Theorem -/

private theorem int_dot_eight_or_sixteen {x y : Fin 24 → ℤ} (hx : leechIntCarrier x)
    (hy : leechIntCarrier y) (hx2 : leechIntDot x x = 32) (hy2 : leechIntDot y y = 32)
    (hxw2 : leechIntDot x w2d = 24) (hyw2 : leechIntDot y w2d = 24)
    (hsub_ne : x - y ≠ 0) (hne16 : leechIntDot x w1d + leechIntDot y w1d ≠ 16) :
    leechIntDot x y = 8 ∨ leechIntDot x y = 16 := by
  have hsum_ne : x + y - w2d ≠ 0 := by
    intro h0; have hdot := congrArg (fun v ↦ leechIntDot v w1d) h0
    rw [leechIntDot_sub_left, leechIntDot_add_left, leechIntDot_comm w2d, dot_w1d_w2d,
      show leechIntDot 0 w1d = 0 by simp [leechIntDot_apply]] at hdot; exact hne16 (by omega)
  have hdvd := dvd_eight_leechIntDot hx hy
  have hsub_ge := thirtyTwo_le_leechIntDot_self (leechIntCarrier_sub hx hy) hsub_ne
  rw [leechIntDot_sub_left, leechIntDot_sub_right, leechIntDot_sub_right,
    hx2, hy2, leechIntDot_comm y x] at hsub_ge
  have hsum_ge := thirtyTwo_le_leechIntDot_self
    (leechIntCarrier_sub (leechIntCarrier_add hx hy) w2d_carrier) hsum_ne
  rw [leechIntDot_sub_left, leechIntDot_sub_right, leechIntDot_sub_right, leechIntDot_add_left,
    leechIntDot_add_right, leechIntDot_add_right, leechIntDot_add_left, leechIntDot_comm w2d,
    leechIntDot_add_left, hx2, hy2, dot_w2d_w2d, hxw2, hyw2, leechIntDot_comm y x] at hsum_ge
  rcases hdvd with ⟨q, hq⟩; rw [hq] at hsub_ge hsum_ge
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;> [left; right] <;> omega

/-! ### 5. Orthogonal Projection to `UnitSphere 21` and `hs100` / `hs352` -/

private abbrev w1dR : EuclideanSpace ℝ (Fin 24) := intVecToEuclidean w1d
private abbrev w2dR : EuclideanSpace ℝ (Fin 24) := intVecToEuclidean w2d
private abbrev hsSubspace := Submodule.span ℝ ({w1dR, w2dR} : Set (EuclideanSpace ℝ (Fin 24)))
private def hsEquiv : hsSubspaceᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 22) :=
  orthPairEquiv22 (by
    simp only [inner_intVecToEuclidean_eq_leechIntDot, dot_w1d_w1d, dot_w2d_w2d, dot_w1d_w2d]
    norm_num)
private def hs100ProjVec (i : Fin 100) : EuclideanSpace ℝ (Fin 24) :=
  intVecToEuclidean (s100Int i) - (3 / 10 : ℝ) • w1dR - (2 / 5 : ℝ) • w2dR
private def hs352ProjVec (i : Fin 352) : EuclideanSpace ℝ (Fin 24) :=
  intVecToEuclidean (s352Int i) - (1 / 2 : ℝ) • w2dR
private theorem hsProj_orth {z : EuclideanSpace ℝ (Fin 24)} (h1 : ⟪w1dR, z⟫ = 0)
    (h2 : ⟪w2dR, z⟫ = 0) : z ∈ hsSubspaceᗮ := by
  rw [Submodule.mem_orthogonal]; intro y hy
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
    rw [inner_add_left, hx, hy, add_zero]) (fun _ _ _ hx ↦ by
    rw [inner_smul_left, hx, mul_zero]) hy
  rintro x (rfl | rfl) <;> assumption
private theorem hs100ProjVec_mem_orth (i : Fin 100) : hs100ProjVec i ∈ hsSubspaceᗮ := by
  refine hsProj_orth ?_ ?_ <;> simp only [hs100ProjVec, inner_sub_right, inner_smul_right,
    inner_intVecToEuclidean_eq_leechIntDot]
  · rw [leechIntDot_comm w1d, dot_w1d_w1d, dot_w1d_w2d, (s100Int_props i).2.1]; norm_num
  · rw [leechIntDot_comm w2d, leechIntDot_comm w2d w1d, dot_w1d_w2d, dot_w2d_w2d,
      (s100Int_props i).2.2]; norm_num
private theorem hs352ProjVec_mem_orth (i : Fin 352) : hs352ProjVec i ∈ hsSubspaceᗮ := by
  refine hsProj_orth ?_ ?_ <;> simp only [hs352ProjVec, inner_sub_right, inner_smul_right,
    inner_intVecToEuclidean_eq_leechIntDot]
  · rw [leechIntDot_comm w1d, dot_w1d_w2d, (s352Int_props i).2.1]; norm_num
  · rw [leechIntDot_comm w2d, dot_w2d_w2d, (s352Int_props i).2.2]; norm_num
private theorem inner_hs100ProjVec (i j : Fin 100) :
    ⟪hs100ProjVec i, hs100ProjVec j⟫ = (leechIntDot (s100Int i) (s100Int j) : ℝ) - 72 / 5 := by
  simp only [hs100ProjVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, inner_intVecToEuclidean_eq_leechIntDot]
  rw [leechIntDot_comm w1d (s100Int j), leechIntDot_comm w2d (s100Int j),
    leechIntDot_comm w2d w1d, dot_w1d_w1d, dot_w1d_w2d, dot_w2d_w2d, (s100Int_props i).2.1,
    (s100Int_props j).2.1, (s100Int_props i).2.2, (s100Int_props j).2.2]; norm_num; ring

/-- **The `100`-point Higman–Sims configuration** `\overline{\omega}_{100} \subset S^{21}`
constructed from the Leech lattice (`main.tex` lines 548–560). -/
def hs100 (i : Fin 100) : UnitSphere 21 :=
  ⟨(Real.sqrt (88 / 5 : ℝ))⁻¹ • hsEquiv ⟨hs100ProjVec i, hs100ProjVec_mem_orth i⟩, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      hsEquiv.norm_map, show ‖(⟨hs100ProjVec i, hs100ProjVec_mem_orth i⟩ : hsSubspaceᗮ)‖ =
        Real.sqrt (88 / 5 : ℝ) from by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, Submodule.coe_inner,
          inner_hs100ProjVec, (s100Int_props i).1.2]; norm_num,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']⟩

/-- **The `352`-point antipodal dual configuration** `\overline{\omega}_{352} \subset S^{21}`
(`176` antipodal pairs) associated with `hs100` (`main.tex` lines 555–556). -/
def hs352 (i : Fin 352) : UnitSphere 21 :=
  ⟨(Real.sqrt 20)⁻¹ • hsEquiv ⟨hs352ProjVec i, hs352ProjVec_mem_orth i⟩, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      hsEquiv.norm_map, show ‖(⟨hs352ProjVec i, hs352ProjVec_mem_orth i⟩ : hsSubspaceᗮ)‖ =
        Real.sqrt 20 from by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, Submodule.coe_inner]
        simp only [hs352ProjVec, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, conj_trivial, inner_intVecToEuclidean_eq_leechIntDot]
        rw [leechIntDot_comm w2d, dot_w2d_w2d, (s352Int_props i).1.2, (s352Int_props i).2.2]
        norm_num,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']⟩

/-! ### 6. Main Properties of `hs100` and `hs352` -/

/-- Distinct points of `hs100` form only dot products `-4/11` and `1/11`. -/
theorem hs100_inner_mem {i j : Fin 100} (hij : i ≠ j) :
    ⟪(hs100 i : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ ∈
      ({-(4 / 11 : ℝ), (1 / 11 : ℝ)} : Set ℝ) := by
  have heq : ⟪(hs100 i : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ =
      ((leechIntDot (s100Int i) (s100Int j) : ℝ) - 72 / 5) / (88 / 5) := by
    simp only [hs100, inner_smul_left, inner_smul_right, conj_trivial, hsEquiv.inner_map_map,
      Submodule.coe_inner, inner_hs100ProjVec]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring
  have hdot := int_dot_eight_or_sixteen (s100Int_props i).1.1 (s100Int_props j).1.1
    (s100Int_props i).1.2 (s100Int_props j).1.2 (s100Int_props i).2.2 (s100Int_props j).2.2
    (sub_ne_zero.mpr fun h ↦ hij (s100Int_injective h))
    (by rw [(s100Int_props i).2.1, (s100Int_props j).2.1]; omega)
  rw [heq]; rcases hdot with h | h <;> rw [h] <;> [left; right] <;> norm_num

/-- `hs100` is injective (`100` distinct points on `S^{21}`). -/
theorem hs100_injective : Function.Injective hs100 := fun i j hij ↦ by
  by_contra hne; have h1 := (sphere_inner_eq_one_iff (hs100 i) (hs100 j)).mpr hij
  rcases hs100_inner_mem hne with h | h <;> simp at h <;> linarith

/-- `hs100` contains no antipodal pair. -/
theorem hs100_no_antipodal (i j : Fin 100) : hs100 i ≠ -hs100 j := fun hneg ↦ by
  have hne : i ≠ j := by
    rintro rfl; have h1 := (sphere_inner_eq_one_iff (hs100 i) (hs100 i)).mpr rfl
    have h2 := (sphere_inner_eq_neg_one_iff (hs100 i) (hs100 i)).mpr hneg; linarith
  have h1 := (sphere_inner_eq_neg_one_iff (hs100 i) (hs100 j)).mpr hneg
  rcases hs100_inner_mem hne with h | h <;> simp at h <;> linarith

/-- The centroid of `hs100` is the origin. -/
theorem hs100_sum_eq_zero : ∑ i : Fin 100, (hs100 i : EuclideanSpace ℝ (Fin 22)) = 0 := by
  have hproj_sum : ∑ i : Fin 100, hs100ProjVec i = 0 := by
    simp only [hs100ProjVec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    have hsumE : ∑ i : Fin 100, intVecToEuclidean (s100Int i) =
        (30 : ℝ) • w1dR + (40 : ℝ) • w2dR := by
      ext k; have hk := congrFun s100Int_sum k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        show (∑ i : Fin 100, intVecToEuclidean (s100Int i)) =
          WithLp.toLp 2 (∑ i : Fin 100, fun j ↦ (s100Int i j : ℝ)) from by
            rw [WithLp.toLp_sum]; rfl, PiLp.toLp_apply, Finset.sum_apply]
      simp only [intVecToEuclidean_apply]; exact_mod_cast hk
    rw [hsumE]; module
  have hsub_sum : (∑ i : Fin 100, (⟨hs100ProjVec i, hs100ProjVec_mem_orth i⟩ : hsSubspaceᗮ)) = 0 :=
    Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hproj_sum)
  rw [show (∑ i : Fin 100, (hs100 i : EuclideanSpace ℝ (Fin 22))) = (Real.sqrt (88 / 5 : ℝ))⁻¹ •
      hsEquiv (∑ i : Fin 100, ⟨hs100ProjVec i, hs100ProjVec_mem_orth i⟩) from by
        rw [map_sum, Finset.smul_sum]; rfl, hsub_sum, map_zero, smul_zero]

private theorem hs100_sum_eval_eq (i₀ : Fin 100) (f : ℝ → ℝ) :
    let s1 := Finset.univ.filter fun j : Fin 100 ↦
      ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ =
        (1 / 11 : ℝ)
    let s2 := Finset.univ.filter fun j : Fin 100 ↦
      ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ =
        -(4 / 11 : ℝ)
    s1.card + s2.card = 99 ∧
    ∑ j : Fin 100, f ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)),
      (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ =
      f 1 + (s1.card : ℝ) * f (1 / 11 : ℝ) + (s2.card : ℝ) * f (-(4 / 11 : ℝ)) := by
  intro s1 s2
  have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
  have hunion : s1 ∪ s2 = Finset.univ.erase i₀ := by
    ext j; simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    refine ⟨?_, fun ⟨hne, _⟩ ↦
      (hs100_inner_mem hne.symm).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)⟩
    rintro (h | h) <;> refine ⟨fun heq ↦ ?_, trivial⟩ <;> subst heq <;>
      rw [(sphere_inner_eq_one_iff _ _).mpr rfl] at h <;> norm_num at h
  refine ⟨by rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin], ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), (sphere_inner_eq_one_iff _ _).mpr rfl,
    ← hunion, Finset.sum_union hdisj, ← add_assoc,
    Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
    Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]

/-- For every point `hs100 i₀`, `77` points have dot `1/11` and `22` points have dot `-4/11`. -/
theorem hs100_inner_multiplicities (i₀ : Fin 100) :
    (Finset.univ.filter fun j : Fin 100 ↦ ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)),
      (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = (1 / 11 : ℝ)).card = 77 ∧
    (Finset.univ.filter fun j : Fin 100 ↦ ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)),
      (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = -(4 / 11 : ℝ)).card = 22 := by
  obtain ⟨hcard_sum, hsum⟩ := hs100_sum_eval_eq i₀ id
  have hdot0 : ∑ j : Fin 100,
      ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = 0 := by
    rw [← inner_sum, hs100_sum_eq_zero, inner_zero_right]
  dsimp only [id_eq] at hsum; rw [hdot0] at hsum
  set k1 := (Finset.univ.filter fun j : Fin 100 ↦ ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)),
    (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = (1 / 11 : ℝ)).card
  set k2 := (Finset.univ.filter fun j : Fin 100 ↦ ⟪(hs100 i₀ : EuclideanSpace ℝ (Fin 22)),
    (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = -(4 / 11 : ℝ)).card
  have hcard_r : (k1 : ℝ) + (k2 : ℝ) = 99 := by exact_mod_cast hcard_sum
  exact ⟨by exact_mod_cast (by linarith : (k1 : ℝ) = 77),
    by exact_mod_cast (by linarith : (k2 : ℝ) = 22)⟩

/-- The set of distinct pairwise inner products of `hs100` is precisely `{-4/11, 1/11}`. -/
theorem hs100_distinct_inner_eq :
    {t : ℝ | ∃ i j : Fin 100, i ≠ j ∧
      ⟪(hs100 i : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = t} =
      {-(4 / 11 : ℝ), (1 / 11 : ℝ)} := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, j, hij, ht⟩ ↦ ht ▸ hs100_inner_mem hij, fun ht ↦ ?_⟩
  have wit {c : ℝ} (hc : c ≠ 1) (hpos : 0 < (Finset.univ.filter fun j : Fin 100 ↦
      ⟪(hs100 0 : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = c).card) :
      ∃ i j : Fin 100, i ≠ j ∧
        ⟪(hs100 i : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ = c := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos; have hdot := (Finset.mem_filter.mp hj).2
    exact ⟨0, j, fun h ↦ hc (by subst h; rw [← hdot, (sphere_inner_eq_one_iff _ _).mpr rfl]), hdot⟩
  rcases ht with rfl | rfl
  · exact wit (by norm_num) (by rw [(hs100_inner_multiplicities 0).2]; omega)
  · exact wit (by norm_num) (by rw [(hs100_inner_multiplicities 0).1]; omega)

/-- `hs100` is a spherical `3`-design on `S^{21}`. -/
theorem hs100_isSphericalDesign : IsSphericalDesign 21 3 hs100 := by
  rw [theorem_cd_i_iff_ii (by omega) (by omega) hs100]
  intro k hk; rw [Set.mem_Icc] at hk; rw [mem_indexSet_iff]
  refine ⟨hk.1, Finset.sum_eq_zero fun i₀ _ ↦ ?_⟩
  obtain ⟨_, hsum⟩ := hs100_sum_eval_eq i₀ (sphericalGegenbauerPoly ℝ 22 k).eval
  rw [hsum, (hs100_inner_multiplicities i₀).1, (hs100_inner_multiplicities i₀).2]
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · simp only [sphericalGegenbauerPoly_one, eval_X]; norm_num
  · rw [sphericalGegenbauerPoly_two]; simp; norm_num
  · rw [sphericalGegenbauerPoly_add_two ℝ 22 1, sphericalGegenbauerPoly_two,
      sphericalGegenbauerPoly_one]; simp; norm_num

/-- `hs352` is injective (`352` distinct points on `S^{21}`). -/
theorem hs352_injective : Function.Injective hs352 := fun i j hij ↦ by
  have hproj : hs352ProjVec i = hs352ProjVec j := congrArg Subtype.val (hsEquiv.injective
    (smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
      (congrArg Subtype.val hij)))
  exact s352Int_injective (intVecToEuclidean_injective (sub_left_inj.mp hproj))

/-- `hs352` is closed under negation (`176` antipodal pairs). -/
theorem hs352_neg_mem_range {z : UnitSphere 21} (hz : z ∈ Set.range hs352) :
    -z ∈ Set.range hs352 := by
  rcases hz with ⟨i, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 352, s352Int j = w2d - s352Int i := by
    by_cases hi : i.val < 176
    · exact ⟨⟨i.val + 176, by omega⟩, by simp [s352Int, hi, show ¬(i.val + 176 < 176) by omega]⟩
    · exact ⟨⟨i.val - 176, by omega⟩, by
        simp only [s352Int, hi, show i.val - 176 < 176 by omega, ↓reduceDIte, sub_sub_cancel]⟩
  refine ⟨j, Subtype.ext ?_⟩
  have hsub : (⟨hs352ProjVec j, hs352ProjVec_mem_orth j⟩ : hsSubspaceᗮ) =
      -⟨hs352ProjVec i, hs352ProjVec_mem_orth i⟩ := Subtype.ext (by
    change hs352ProjVec j = -hs352ProjVec i; unfold hs352ProjVec; rw [hj, intVecToEuclidean_sub]
    module)
  change (Real.sqrt 20)⁻¹ • hsEquiv ⟨hs352ProjVec j, hs352ProjVec_mem_orth j⟩ =
    -((Real.sqrt 20)⁻¹ • hsEquiv ⟨hs352ProjVec i, hs352ProjVec_mem_orth i⟩)
  rw [hsub, map_neg, smul_neg]

/-- Every point of `hs352` forms only dot products `-1/√22` and `1/√22` with `hs100`. -/
theorem hs352_hs100_inner_mem (i : Fin 352) (j : Fin 100) :
    ⟪(hs352 i : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ ∈
      ({-(1 / Real.sqrt 22), 1 / Real.sqrt 22} : Set ℝ) := by
  have hinner : ⟪hs352ProjVec i, hs100ProjVec j⟫ =
      (leechIntDot (s352Int i) (s100Int j) : ℝ) - 12 := by
    simp only [hs352ProjVec, hs100ProjVec, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial, inner_intVecToEuclidean_eq_leechIntDot]
    rw [leechIntDot_comm w2d (s100Int j), leechIntDot_comm w2d w1d, dot_w1d_w2d, dot_w2d_w2d,
      (s352Int_props i).2.1, (s352Int_props i).2.2, (s100Int_props j).2.2]; norm_num
  have hprod : Real.sqrt 20 * Real.sqrt (88 / 5 : ℝ) = 4 * Real.sqrt 22 := by
    rw [← Real.sqrt_mul (by norm_num), show (20 : ℝ) * (88 / 5) = 4 ^ 2 * 22 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have heq : ⟪(hs352 i : EuclideanSpace ℝ (Fin 22)), (hs100 j : EuclideanSpace ℝ (Fin 22))⟫ =
      ((leechIntDot (s352Int i) (s100Int j) : ℝ) - 12) / (4 * Real.sqrt 22) := by
    simp only [hs352, hs100, inner_smul_left, inner_smul_right, conj_trivial,
      hsEquiv.inner_map_map, Submodule.coe_inner, hinner]
    rw [← mul_assoc, ← mul_inv, mul_comm (Real.sqrt (88 / 5)), hprod, div_eq_inv_mul]
  have hdot := int_dot_eight_or_sixteen (s352Int_props i).1.1 (s100Int_props j).1.1
    (s352Int_props i).1.2 (s100Int_props j).1.2 (s352Int_props i).2.2 (s100Int_props j).2.2
    (fun h0 ↦ by
      have hdot := congrArg (fun v ↦ leechIntDot v w1d) h0
      rw [leechIntDot_sub_left, (s352Int_props i).2.1, (s100Int_props j).2.1,
        show leechIntDot 0 w1d = 0 by simp [leechIntDot_apply]] at hdot; omega)
    (by rw [(s352Int_props i).2.1, (s100Int_props j).2.1]; omega)
  rw [heq]; have hsq : Real.sqrt 22 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases hdot with h | h <;> rw [h]
  · left; push_cast; rw [one_div]; field_simp [hsq]; ring
  · right; simp only [Set.mem_singleton_iff]; push_cast; rw [one_div]; field_simp [hsq]; ring

/-- The `352`-point configuration `hs352` lies inside the `2`-dual `dualConfig 2 hs100`. -/
theorem hs352_subset_dualConfig : Set.range hs352 ⊆ dualConfig 2 hs100 := by
  rintro _ ⟨i, rfl⟩; rw [mem_dualConfig_iff]
  have hsub : dotSet hs100 (hs352 i) ⊆ ({-(1 / Real.sqrt 22), 1 / Real.sqrt 22} : Set ℝ) :=
    fun _ ht ↦ by rcases (mem_dotSet_iff _ _ _).mp ht with ⟨j, rfl⟩; exact hs352_hs100_inner_mem i j
  calc (dotSet hs100 (hs352 i)).encard
      ≤ ({-(1 / Real.sqrt 22), 1 / Real.sqrt 22} : Set ℝ).encard := Set.encard_le_encard hsub
    _ ≤ ({1 / Real.sqrt 22} : Set ℝ).encard + 1 := Set.encard_insert_le _ _
    _ = 2 := by rw [Set.encard_singleton]; norm_num

/-- `hs100` is a `2`-stiff configuration on `S^{21}`. -/
theorem hs100_isMStiff : IsMStiff 2 hs100 :=
  (isMStiff_iff 2 hs100).mpr
    ⟨by omega, by omega, hs100_isSphericalDesign, ⟨hs352 0, hs352_subset_dualConfig ⟨0, rfl⟩⟩⟩

end Papers.arxiv_2301_06623

end
