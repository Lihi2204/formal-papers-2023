module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "An
   Implementation of the Optimal Scheme for Energy Efficient Bus Encoding", arXiv:2303.06409
   (v1), https://arxiv.org/abs/2303.06409. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2303_06409.Defs
public import Papers.arxiv_2303_06409.ExtremalSchemes
public import Papers.arxiv_2303_06409.SyndromeCoding
public import TauCeti.InformationTheory.Coding.Binary.Golay.Punctured
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Hamming

/-!
# Concrete Perfect-Code Bus Encoding Schemes (Repetition, Hamming, Golay)

Formalizes the concrete perfect-code constructions and benchmarks in Section III.C
(`subsec:syndromeLike`, `arxiv2024.tex:310-318`) of Valentini and Chiani (`arXiv:2303.06409v1`):

1. **Odd repetition `(2 * m + 1, 1)` (`t = m`)**: `m`-perfection, standard `[I | 1]` parity-check
   matrix, explicit `repCosetDecoder m`, optimality `dOpt (2 * m) 1`, and direct equivalence with
   Data Bus Inversion (`dbiEncoder (2 * m)`).
2. **Binary Hamming `(2^m - 1, 2^m - 1 - m)` (`t = 1`)**: optimality `1 - 1 / 2^m`, explicit
   `hammingCosetDecoder`, and the `(15, 11)` benchmark (`15 / 16`, uncoded `2`, ratio `15 / 32`).
3. **Punctured binary Golay `(23, 12)` (`t = 3`)**: `3`-perfection `isPerfectCode_puncturedGolay`,
   optimal `(11, 23)` syndrome bus encoder existence, `dOpt 11 12 = 2921 / 1024`, transition ratio
   `2921 / 5632 ≈ 0.5186`, and multi-block Golay partitioning for larger `k = 11 * r`.

## Source correspondence

- `arxiv2024.tex:310-312`: `isPerfectCode_repetitionCode_odd`, `repParityCheckMatrix`,
  `repCosetDecoder`, `avgHammingDist_syndromeBusEncoder_repCosetDecoder`,
  `syndromeBusEncoder_repCosetDecoder_eq_dbi`, `syndromeBusEncoder_repCosetDecoder_eq_dbiEncoder`.
- `arxiv2024.tex:310, 314`: `hammingBusCode`, `hammingCosetDecoder`, `dOpt_binaryHamming`,
  `avgHammingDist_syndromeBusEncoder_hamming`, `dOpt_four_eleven_div_dUnc`,
  `hamming15_11_busEncoder`.
- `arxiv2024.tex:310, 316-317`: `isPerfectCode_puncturedGolay`, `dOpt_eleven_twelve`,
  `dOpt_eleven_twelve_div_dUnc`, `exists_golay23_syndromeBusEncoder`, `blockBusEncoder`,
  `avgHammingDist_blockBusEncoder`, `golayBlockPartition_ratio`.
-/

public section

namespace Papers.arxiv_2303_06409

open TauCeti Matrix

private lemma zmod2_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private lemma zmod2_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  revert a b
  decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

section ConcretePerfectSchemes

/-! ### 1. Odd Repetition Code `(2 * m + 1, 1)` and DBI Equivalence (`arxiv2024.tex:310, 312`) -/

/-- Every odd binary repetition code `repetitionCode (ZMod 2) (Fin (2 * m + 1))` is `m`-perfect. -/
theorem isPerfectCode_repetitionCode_odd (m : ℕ) :
    IsPerfectCode (repetitionCode (ZMod 2) (Fin (2 * m + 1)) : Set (Fin (2 * m + 1) → ZMod 2))
      m := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  have hd : 2 * m + 1 ≤ Set.hammingMinDist
      (repetitionCode (ZMod 2) (Fin (2 * m + 1)) : Set (Fin (2 * m + 1) → ZMod 2)) := by
    simp [hammingMinDist_repetitionCode]
  have hcard : Nat.card
      (repetitionCode (ZMod 2) (Fin (2 * m + 1)) : Set (Fin (2 * m + 1) → ZMod 2)) = 2 := by
    change Nat.card (repetitionCode (ZMod 2) (Fin (2 * m + 1))) = 2
    rw [natCard_repetitionCode]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hd, ?_⟩
  rw [hcard, Fintype.card_fin, ZMod.card, hammingBallVolume_def]
  simp only [Nat.reduceSub, one_pow, mul_one, Nat.sum_range_choose_halfway]
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_succ']

/-- Standard `[I_k | 1]` parity-check matrix for `repetitionCode (ZMod 2) (Fin (k + 1))`
(`arxiv2024.tex:310, 312`). -/
def repParityCheckMatrix (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ Fin.lastCases 1 (fun j' ↦ if i = j' then 1 else 0) j

/-- Definitional expansion of `repParityCheckMatrix`. -/
theorem repParityCheckMatrix_def (k : ℕ) :
    repParityCheckMatrix k =
      Matrix.of fun i j ↦ Fin.lastCases 1 (fun j' ↦ if i = j' then 1 else 0) j := by rfl

/-- Entrywise evaluation of `repParityCheckMatrix`. -/
@[simp]
theorem repParityCheckMatrix_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    repParityCheckMatrix k i j = Fin.lastCases 1 (fun j' ↦ if i = j' then 1 else 0) j := by rfl

/-- Action of `repParityCheckMatrix k` on `Fin.snoc`:
`(repParityCheckMatrix k *ᵥ Fin.snoc s b) i = s i + b`. -/
@[simp]
theorem repParityCheckMatrix_mulVec_snoc {k : ℕ} (s : Fin k → ZMod 2) (b : ZMod 2) :
    repParityCheckMatrix k *ᵥ Fin.snoc (α := fun _ ↦ ZMod 2) s b = fun i ↦ s i + b := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [repParityCheckMatrix_apply, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.lastCases_castSucc, Fin.lastCases_last, one_mul, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp

/-- Action of `repParityCheckMatrix k` on an arbitrary `(k + 1)`-tuple `x`. -/
theorem repParityCheckMatrix_mulVec_apply {k : ℕ} (x : Fin (k + 1) → ZMod 2) (i : Fin k) :
    (repParityCheckMatrix k *ᵥ x) i = x i.castSucc + x (Fin.last k) := by
  have hsnoc : Fin.snoc (α := fun _ ↦ ZMod 2) (Fin.init x) (x (Fin.last k)) = x :=
    Fin.snoc_init_self x
  have hm := congrFun (repParityCheckMatrix_mulVec_snoc (Fin.init x) (x (Fin.last k))) i
  rwa [hsnoc] at hm

/-- `repParityCheckMatrix k` is a parity-check matrix for
`repetitionCode (ZMod 2) (Fin (k + 1))`. -/
theorem isParityCheckMatrix_rep (k : ℕ) :
    LinearCode.IsParityCheckMatrix (repetitionCode (ZMod 2) (Fin (k + 1)))
      (repParityCheckMatrix k) := by
  rw [LinearCode.isParityCheckMatrix_iff_mem]
  intro x
  rw [mem_repetitionCode]
  constructor
  · rintro ⟨a, rfl⟩
    ext i
    rw [repParityCheckMatrix_mulVec_apply]
    exact CharTwo.add_self_eq_zero a
  · intro hx
    refine ⟨x (Fin.last k), ?_⟩
    ext j
    refine Fin.lastCases rfl (fun i ↦ ?_) j
    have hi := congrFun hx i
    rw [repParityCheckMatrix_mulVec_apply, Pi.zero_apply, zmod2_add_eq_zero_iff] at hi
    exact hi.symm

/-- `repParityCheckMatrix k` has surjective `mulVecLin`. -/
theorem surjective_repParityCheckMatrix (k : ℕ) :
    Function.Surjective (repParityCheckMatrix k).mulVecLin := fun s ↦
  ⟨Fin.snoc (α := fun _ ↦ ZMod 2) s 0, by simp⟩

/-- Explicit minimum-weight coset-leader syndrome decoder for the `(2 * m + 1, 1)` odd
repetition code: returns `(s, 0)` if `hammingNorm s ≤ m`, else `(s ⊕ 1, 1)`. -/
def repCosetDecoder (m : ℕ) (s : Fin (2 * m) → ZMod 2) : Fin (2 * m + 1) → ZMod 2 :=
  if hammingNorm s ≤ m then Fin.snoc (α := fun _ ↦ ZMod 2) s 0
  else Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ s i + 1) 1

/-- Definitional expansion of `repCosetDecoder`. -/
theorem repCosetDecoder_def (m : ℕ) :
    repCosetDecoder m = fun s ↦
      if hammingNorm s ≤ m then Fin.snoc (α := fun _ ↦ ZMod 2) s 0
      else Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ s i + 1) 1 := by rfl

/-- Evaluation of `repCosetDecoder`. -/
theorem repCosetDecoder_apply (m : ℕ) (s : Fin (2 * m) → ZMod 2) :
    repCosetDecoder m s =
      if hammingNorm s ≤ m then Fin.snoc (α := fun _ ↦ ZMod 2) s 0
      else Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ s i + 1) 1 := by rfl

/-- `repCosetDecoder m` is a right inverse to `repParityCheckMatrix (2 * m)`. -/
@[simp]
theorem repParityCheckMatrix_mulVec_repCosetDecoder (m : ℕ) (s : Fin (2 * m) → ZMod 2) :
    repParityCheckMatrix (2 * m) *ᵥ repCosetDecoder m s = s := by
  rw [repCosetDecoder_apply]
  split_ifs
  · simp
  · ext i; simp [add_assoc, (by decide : (1 : ZMod 2) + 1 = 0)]

private lemma hammingNorm_snoc {k : ℕ} (v : Fin k → ZMod 2) (b : ZMod 2) :
    hammingNorm (Fin.snoc (α := fun _ ↦ ZMod 2) v b) =
      hammingNorm v + if b = 0 then 0 else 1 := by
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change (∑ x : Fin k, if v x ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) =
    hammingNorm v + if b = 0 then 0 else 1
  rw [← Finset.card_filter]
  by_cases hb : b = 0 <;> simp [hammingNorm, hb]

private lemma hammingNorm_add_one {k : ℕ} (s : Fin k → ZMod 2) :
    hammingNorm (fun i ↦ s i + 1) = k - hammingNorm s := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i ↦ s i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hnorm_s : hammingNorm s = (Finset.univ.filter fun i ↦ s i ≠ 0).card := rfl
  have hnorm_inv : hammingNorm (fun i ↦ s i + 1) =
      (Finset.univ.filter fun i ↦ ¬ s i ≠ 0).card := by
    simp only [hammingNorm, not_not]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (s i) with h | h <;>
      simp [h, (by decide : (1 : ZMod 2) + 1 = 0)]
  omega

/-- Every word emitted by `repCosetDecoder m` has Hamming weight at most `m`. -/
theorem hammingNorm_repCosetDecoder_le (m : ℕ) (s : Fin (2 * m) → ZMod 2) :
    hammingNorm (repCosetDecoder m s) ≤ m := by
  have hle : hammingNorm s ≤ 2 * m := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := s)
  rw [repCosetDecoder_apply]
  split_ifs with hs
  · simp [hammingNorm_snoc, hs]
  · simp [hammingNorm_snoc, one_ne_zero, hammingNorm_add_one]; omega

/-- Every word emitted by `repCosetDecoder m` is a coset leader for
`repetitionCode (ZMod 2) (Fin (2 * m + 1))`. -/
theorem isCosetLeader_repCosetDecoder (m : ℕ) (s : Fin (2 * m) → ZMod 2) :
    LinearCode.IsCosetLeader (repetitionCode (ZMod 2) (Fin (2 * m + 1)))
      (repCosetDecoder m s) :=
  LinearCode.isCosetLeader_of_hammingNorm_le (t := m) (by simp [hammingMinDist_repetitionCode])
    (hammingNorm_repCosetDecoder_le m s)

/-- Optimality of the odd-repetition syndrome bus encoder (`arxiv2024.tex:310, 312`):
`avgHammingDist (syndromeBusEncoder (repCosetDecoder m)) xPrev = dOpt (2 * m) 1`. -/
theorem avgHammingDist_syndromeBusEncoder_repCosetDecoder (m : ℕ)
    (xPrev : Fin (2 * m + 1) → ZMod 2) :
    avgHammingDist (syndromeBusEncoder (repCosetDecoder m)) xPrev = dOpt (2 * m) 1 := by
  have h := avgHammingDist_syndromeBusEncoder_of_isPerfectCode
    (isPerfectCode_repetitionCode_odd m) (by omega : m ≤ 2 * m + 1)
    (isParityCheckMatrix_rep (2 * m))
    (fun s ↦ ⟨repParityCheckMatrix_mulVec_repCosetDecoder m s,
      isCosetLeader_repCosetDecoder m s⟩) xPrev
  simpa only [Nat.add_sub_cancel_left] using h

/-- Uniform average Hamming distance of the odd-repetition syndrome bus encoder. -/
theorem uniformAvgHammingDist_syndromeBusEncoder_repCosetDecoder (m : ℕ) :
    uniformAvgHammingDist (syndromeBusEncoder (repCosetDecoder m)) = dOpt (2 * m) 1 := by
  have h := uniformAvgHammingDist_syndromeBusEncoder_of_isPerfectCode
    (isPerfectCode_repetitionCode_odd m) (by omega : m ≤ 2 * m + 1)
    (isParityCheckMatrix_rep (2 * m))
    (fun s ↦ ⟨repParityCheckMatrix_mulVec_repCosetDecoder m s,
      isCosetLeader_repCosetDecoder m s⟩)
  simpa only [Nat.add_sub_cancel_left] using h

private lemma hammingDist_snoc_complement {k : ℕ} (u : Fin k → ZMod 2)
    (xPrev : Fin (k + 1) → ZMod 2) :
    hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) u 0) xPrev +
        hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ u i + 1) 1) xPrev =
      k + 1 := by
  have hsum : ∀ j : Fin (k + 1),
      (if Fin.snoc (α := fun _ ↦ ZMod 2) u 0 j ≠ xPrev j then 1 else 0) +
        (if Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ u i + 1) 1 j ≠ xPrev j then 1 else 0) =
          1 := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      rcases zmod2_eq_zero_or_one (xPrev (Fin.last k)) with h | h <;> simp [h]
    · simp only [Fin.snoc_castSucc]
      rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (xPrev i.castSucc) with hx | hx <;>
        simp [hu, hx, (by decide : (1 : ZMod 2) + 1 = 0)]
  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **Equivalence of the odd-repetition syndrome scheme with Data Bus Inversion
(`arxiv2024.tex:312`)**: feeding the differential syndrome
`u + repParityCheckMatrix (2 * m) *ᵥ xPrev` into `syndromeBusEncoder (repCosetDecoder m)` chooses
whichever of `(u, 0)` and `(u ⊕ 1, 1)` is closer in Hamming distance to `xPrev`. -/
theorem syndromeBusEncoder_repCosetDecoder_eq_dbi (m : ℕ)
    (u : Fin (2 * m) → ZMod 2) (xPrev : Fin (2 * m + 1) → ZMod 2) :
    syndromeBusEncoder (repCosetDecoder m)
        (u + repParityCheckMatrix (2 * m) *ᵥ xPrev) xPrev =
      if hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) u 0) xPrev ≤
          hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ u i + 1) 1) xPrev
      then Fin.snoc (α := fun _ ↦ ZMod 2) u 0
      else Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ u i + 1) 1 := by
  set x := syndromeBusEncoder (repCosetDecoder m)
    (u + repParityCheckMatrix (2 * m) *ᵥ xPrev) xPrev
  set x₀ := Fin.snoc (α := fun _ ↦ ZMod 2) u 0
  set x₁ := Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ u i + 1) 1
  have hx_mul : repParityCheckMatrix (2 * m) *ᵥ x = u := by
    rw [show x = xPrev + repCosetDecoder m (u + repParityCheckMatrix (2 * m) *ᵥ xPrev) from
        syndromeBusEncoder_apply _ _ _,
      Matrix.mulVec_add, repParityCheckMatrix_mulVec_repCosetDecoder, add_comm u, ← add_assoc,
      zmod2_add_self, zero_add]
  have hx0_mul : repParityCheckMatrix (2 * m) *ᵥ x₀ = u := by simp [x₀]
  have hmem : x - x₀ ∈ repetitionCode (ZMod 2) (Fin (2 * m + 1)) := by
    rw [(isParityCheckMatrix_rep (2 * m)).sub_mem_iff_mulVec_eq, hx_mul, hx0_mul]
  obtain ⟨a, ha⟩ := (mem_repetitionCode (ZMod 2) (Fin (2 * m + 1))).mp hmem
  have hcases : x = x₀ ∨ x = x₁ := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · exact Or.inl (sub_eq_zero.mp ha.symm)
    · right
      have hx_eq : x = x₀ + Function.const (Fin (2 * m + 1)) 1 := by
        calc x = x₀ + (x - x₀) := by abel
          _ = x₀ + Function.const (Fin (2 * m + 1)) 1 := by rw [← ha]
      rw [hx_eq]; ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [x₀, x₁]
  have hx_dist : hammingDist x xPrev ≤ m := by
    rw [hammingDist_eq_hammingNorm_add,
      show x + xPrev = repCosetDecoder m (u + repParityCheckMatrix (2 * m) *ᵥ xPrev) by
        dsimp only [x]; rw [syndromeBusEncoder_apply, add_right_comm, zmod2_add_self, zero_add]]
    exact hammingNorm_repCosetDecoder_le m _
  have hsum : hammingDist x₀ xPrev + hammingDist x₁ xPrev = 2 * m + 1 :=
    hammingDist_snoc_complement u xPrev
  split_ifs with hle
  · rcases hcases with h | h
    · exact h
    · rw [h] at hx_dist; omega
  · rcases hcases with h | h
    · rw [h] at hx_dist; omega
    · exact h

/-- Direct identification of the odd-repetition syndrome bus encoder (with differential syndrome
input) with `dbiEncoder (2 * m)` (`arxiv2024.tex:312`). -/
theorem syndromeBusEncoder_repCosetDecoder_eq_dbiEncoder (m : ℕ)
    (u : Fin (2 * m) → ZMod 2) (xPrev : Fin (2 * m + 1) → ZMod 2) :
    syndromeBusEncoder (repCosetDecoder m)
        (u + repParityCheckMatrix (2 * m) *ᵥ xPrev) xPrev =
      dbiEncoder (2 * m) u xPrev := by
  rw [syndromeBusEncoder_repCosetDecoder_eq_dbi, dbiEncoder_def, dbiCand0_def, dbiCand1_def]

/-- Equality of differential codebooks for `syndromeBusEncoder (repCosetDecoder m)` (with raw
syndrome input `u`) and `dbiEncoder (2 * m)` (`arxiv2024.tex:312`). -/
theorem diffCodebook_syndromeBusEncoder_repCosetDecoder_eq_dbiEncoder (m : ℕ)
    (xPrev : Fin (2 * m + 1) → ZMod 2) :
    diffCodebook (syndromeBusEncoder (repCosetDecoder m)) xPrev =
      diffCodebook (dbiEncoder (2 * m)) xPrev := by
  ext d
  simp only [mem_diffCodebook]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s + repParityCheckMatrix (2 * m) *ᵥ xPrev, ?_⟩
    rw [← syndromeBusEncoder_repCosetDecoder_eq_dbiEncoder, add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨u, rfl⟩
    refine ⟨u + repParityCheckMatrix (2 * m) *ᵥ xPrev, ?_⟩
    rw [syndromeBusEncoder_repCosetDecoder_eq_dbiEncoder]

/-! ### 2. Binary Hamming Codes `(2^m - 1, 2^m - 1 - m)`, `t = 1` (`arxiv2024.tex:310, 314`) -/

/-- The binary Hamming code of length `2 ^ m - 1` reindexed to `Fin (2 ^ m - 1)` along `e`. -/
noncomputable def hammingBusCode (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    LinearCode (ZMod 2) (Fin (2 ^ m - 1)) :=
  reindex (binaryHammingCode m) e

/-- Definitional expansion of `hammingBusCode`. -/
theorem hammingBusCode_def (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    hammingBusCode m e = reindex (binaryHammingCode m) e := by rfl

/-- Membership characterization for `hammingBusCode`. -/
@[simp]
theorem mem_hammingBusCode_iff {m : ℕ} {e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m}
    {x : Fin (2 ^ m - 1) → ZMod 2} :
    x ∈ hammingBusCode m e ↔ ∃ y ∈ binaryHammingCode m, ∀ j, y (e j) = x j :=
  mem_reindex

/-- Parity-check matrix of `hammingBusCode m e` obtained by reindexing columns of
`hammingParityCheckMatrix m`. -/
def hammingBusParityCheckMatrix (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    Matrix (Fin m) (Fin (2 ^ m - 1)) (ZMod 2) :=
  (hammingParityCheckMatrix m).submatrix id e

/-- Definitional expansion of `hammingBusParityCheckMatrix`. -/
theorem hammingBusParityCheckMatrix_def (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    hammingBusParityCheckMatrix m e = (hammingParityCheckMatrix m).submatrix id e := by rfl

/-- Entrywise evaluation of `hammingBusParityCheckMatrix`. -/
@[simp]
theorem hammingBusParityCheckMatrix_apply (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m)
    (i : Fin m) (j : Fin (2 ^ m - 1)) :
    hammingBusParityCheckMatrix m e i j = (e j).1 i := by
  simp [hammingBusParityCheckMatrix_def]

/-- `hammingBusParityCheckMatrix m e` is a parity-check matrix for `hammingBusCode m e`. -/
theorem isParityCheckMatrix_hammingBusCode (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    (hammingBusCode m e).IsParityCheckMatrix (hammingBusParityCheckMatrix m e) :=
  isParityCheckMatrix_submatrix_equiv (isParityCheckMatrix_binaryHammingCode m) e

/-- `hammingBusParityCheckMatrix m e` has surjective `mulVecLin`. -/
theorem surjective_hammingBusParityCheckMatrix (m : ℕ)
    (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    Function.Surjective (hammingBusParityCheckMatrix m e).mulVecLin := by
  refine surjective_submatrix_equiv_mulVecLin ?_ e
  rw [mulVecLin_hammingParityCheckMatrix]
  exact hammingParityCheck_surjective m

/-- `hammingBusCode m e` is `1`-perfect. -/
theorem isPerfectCode_hammingBusCode (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    IsPerfectCode (hammingBusCode m e : Set (Fin (2 ^ m - 1) → ZMod 2)) 1 :=
  (isPerfectCode_reindex_iff (binaryHammingCode m) e 1).mpr (isPerfectCode_binaryHammingCode m)

/-- Dimension of `hammingBusCode m e` is `2 ^ m - 1 - m`. -/
@[simp]
theorem finrank_hammingBusCode (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) :
    Module.finrank (ZMod 2) (hammingBusCode m e) = 2 ^ m - 1 - m := by
  rw [hammingBusCode_def, finrank_reindex, finrank_binaryHammingCode]

/-- Explicit single-error coset-leader syndrome decoder for the `(2 ^ m - 1, 2 ^ m - 1 - m)`
binary Hamming code: maps `0` to `0`, and any nonzero syndrome `s` to the unit vector at
coordinate `e.symm ⟨s, hs⟩`. -/
noncomputable def hammingCosetDecoder (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m)
    (s : Fin m → ZMod 2) : Fin (2 ^ m - 1) → ZMod 2 :=
  if hs : s = 0 then 0 else Pi.single (e.symm ⟨s, hs⟩) 1

/-- Definitional expansion of `hammingCosetDecoder`. -/
theorem hammingCosetDecoder_def (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m)
    (s : Fin m → ZMod 2) :
    hammingCosetDecoder m e s =
      if hs : s = 0 then 0 else Pi.single (e.symm ⟨s, hs⟩) 1 := by rfl

/-- `hammingCosetDecoder m e` is a right inverse to `hammingBusParityCheckMatrix m e`. -/
@[simp]
theorem hammingBusParityCheckMatrix_mulVec_hammingCosetDecoder (m : ℕ)
    (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) (s : Fin m → ZMod 2) :
    hammingBusParityCheckMatrix m e *ᵥ hammingCosetDecoder m e s = s := by
  classical
  rw [hammingCosetDecoder_def]
  split_ifs with hs
  · simp [hs]
  · ext i
    rw [Matrix.mulVec, dotProduct]
    simp only [hammingBusParityCheckMatrix_apply, Pi.single_apply]
    rw [Finset.sum_eq_single (e.symm ⟨s, hs⟩)]
    · have he : (e (e.symm ⟨s, hs⟩)).1 = s :=
        congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)
      simp [he]
    · intro j _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Every word emitted by `hammingCosetDecoder m e` has Hamming weight at most `1`. -/
theorem hammingNorm_hammingCosetDecoder_le (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m)
    (s : Fin m → ZMod 2) :
    hammingNorm (hammingCosetDecoder m e s) ≤ 1 := by
  classical
  rw [hammingCosetDecoder_def]
  split_ifs with hs
  · simp
  · rw [hammingNorm]
    have hsub : (Finset.univ.filter fun i : Fin (2 ^ m - 1) ↦
        (Pi.single (e.symm ⟨s, hs⟩) (1 : ZMod 2) : Fin (2 ^ m - 1) → ZMod 2) i ≠ 0) ⊆
        {e.symm ⟨s, hs⟩} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply] at hi
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      simp [hne] at hi
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Every word emitted by `hammingCosetDecoder m e` is a coset leader for `hammingBusCode m e`. -/
theorem isCosetLeader_hammingCosetDecoder (m : ℕ) (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m)
    (s : Fin m → ZMod 2) :
    (hammingBusCode m e).IsCosetLeader (hammingCosetDecoder m e s) := by
  rw [LinearCode.isCosetLeader_iff]
  intro c hc
  by_cases hc0 : c = 0
  · simp [hc0]
  · have h3 : 3 ≤ hammingNorm c := by
      obtain ⟨y, hy, hyx⟩ := mem_hammingBusCode_iff.mp hc
      have hce : c = y ∘ e := funext fun j ↦ (hyx j).symm
      have hy0 : y ≠ 0 := fun h ↦ hc0 (by simp [hce, h])
      rw [hce, Equiv.hammingNorm_comp]
      exact three_le_hammingNorm_of_mem_binaryHammingCode hy hy0
    have htri := hammingNorm_add_le (hammingCosetDecoder m e s + c) (hammingCosetDecoder m e s)
    have hid : hammingCosetDecoder m e s + c + hammingCosetDecoder m e s = c := by
      rw [add_right_comm, zmod2_add_self, zero_add]
    rw [hid] at htri
    have h1 := hammingNorm_hammingCosetDecoder_le m e s
    omega

/-- Exact maximum weight `dMax m (2 ^ m - 1 - m) = 1` for `1 ≤ m`. -/
theorem dMax_binaryHamming {m : ℕ} (hm : 1 ≤ m) : dMax m (2 ^ m - 1 - m) = 1 := by
  have hm_le : m ≤ 2 ^ m - 1 := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
  have hadd : m + (2 ^ m - 1 - m) = 2 ^ m - 1 := Nat.add_sub_of_le hm_le
  have h2m : 2 ≤ 2 ^ m := Nat.le_pow hm
  refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩
  · rw [hadd, hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.reduceSub, pow_zero, mul_one, Nat.choose_one_right,
      pow_one]
    omega
  · rw [hadd, hammingBallVolume_zero_right]
    exact h2m

/-- Exact optimal average Hamming distance for the `(2 ^ m - 1, 2 ^ m - 1 - m)` Hamming bus
encoder (`eq:DPPM`, `arxiv2024.tex:314`): `dOpt m (2 ^ m - 1 - m) = 1 - 1 / (2 ^ m : ℝ)`. -/
theorem dOpt_binaryHamming (m : ℕ) :
    dOpt m (2 ^ m - 1 - m) = 1 - 1 / (2 ^ m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dUnc_def]
  · rw [dOpt_def, dMax_binaryHamming hm, Finset.sum_range_one]
    simp [div_eq_mul_inv]

/-- Any complete coset-leader syndrome decoder of the `(2 ^ m - 1, 2 ^ m - 1 - m)` binary Hamming
code (`1 ≤ m`) implements an optimal `(m, 2 ^ m - 1)` bus encoder achieving `1 - 1 / 2^m`. -/
theorem avgHammingDist_syndromeBusEncoder_hamming {m : ℕ} (hm : 1 ≤ m)
    (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m)
    {dec : (Fin m → ZMod 2) → (Fin (2 ^ m - 1) → ZMod 2)}
    (hdec : ∀ s, hammingBusParityCheckMatrix m e *ᵥ dec s = s ∧
      (hammingBusCode m e).IsCosetLeader (dec s))
    (xPrev : Fin (2 ^ m - 1) → ZMod 2) :
    avgHammingDist (syndromeBusEncoder dec) xPrev = dOpt m (2 ^ m - 1 - m) ∧
      avgHammingDist (syndromeBusEncoder dec) xPrev = 1 - 1 / (2 ^ m : ℝ) := by
  have hm_le : m ≤ 2 ^ m - 1 := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ m - 1 := hm.trans hm_le
  have havg := avgHammingDist_syndromeBusEncoder_of_isPerfectCode
    (isPerfectCode_hammingBusCode m e) h1 (isParityCheckMatrix_hammingBusCode m e) hdec xPrev
  exact ⟨havg, havg.trans (dOpt_binaryHamming m)⟩

/-- Optimality of the explicit decoder `hammingCosetDecoder m e` (`arxiv2024.tex:314`). -/
theorem avgHammingDist_syndromeBusEncoder_hammingCosetDecoder {m : ℕ} (hm : 1 ≤ m)
    (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m) (xPrev : Fin (2 ^ m - 1) → ZMod 2) :
    avgHammingDist (syndromeBusEncoder (hammingCosetDecoder m e)) xPrev = 1 - 1 / (2 ^ m : ℝ) :=
  (avgHammingDist_syndromeBusEncoder_hamming hm e
    (fun s ↦ ⟨hammingBusParityCheckMatrix_mulVec_hammingCosetDecoder m e s,
      isCosetLeader_hammingCosetDecoder m e s⟩) xPrev).2

/-- Canonical existence of a coordinate equivalence `Fin (2 ^ m - 1) ≃ NonzeroBitVec m` via
`Fintype.equivFinOfCardEq`, yielding an optimal `(m, 2 ^ m - 1)` Hamming syndrome bus encoder. -/
theorem exists_hammingBusEncoder_equiv {m : ℕ} (hm : 1 ≤ m) :
    ∃ (e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m),
      IsInvertibleBusEncoder (syndromeBusEncoder (hammingCosetDecoder m e)) ∧
        (∀ s, hammingNorm (hammingCosetDecoder m e s) ≤ 1) ∧
        (∀ xPrev, avgHammingDist (syndromeBusEncoder (hammingCosetDecoder m e)) xPrev =
          1 - 1 / (2 ^ m : ℝ)) := by
  let e : Fin (2 ^ m - 1) ≃ NonzeroBitVec m :=
    (Fintype.equivFinOfCardEq (card_nonzeroBitVec m)).symm
  refine ⟨e, isInvertibleBusEncoder_syndromeBusEncoder
    (hammingBusParityCheckMatrix_mulVec_hammingCosetDecoder m e),
    hammingNorm_hammingCosetDecoder_le m e,
    avgHammingDist_syndromeBusEncoder_hammingCosetDecoder hm e⟩

/-- Concrete `(15, 11)` Hamming benchmark (`m = 4`, `k = 4`, `n = 15`, `b = 11`,
`arxiv2024.tex:314`): `dOpt 4 11 = 15 / 16`. -/
theorem dOpt_four_eleven : dOpt 4 11 = 15 / 16 := by
  have h := dOpt_binaryHamming 4
  norm_num at h ⊢
  exact h

/-- Concrete `(15, 11)` uncoded average distance: `dUnc 4 = 2`. -/
theorem dUnc_four : dUnc 4 = 2 := by
  rw [dUnc_def]
  norm_num

/-- Concrete `(15, 11)` Hamming transition-reduction ratio (`arxiv2024.tex:314`):
`dOpt 4 11 / dUnc 4 = 15 / 32`. -/
theorem dOpt_four_eleven_div_dUnc : dOpt 4 11 / dUnc 4 = 15 / 32 := by
  rw [dOpt_four_eleven, dUnc_four]
  norm_num

/-- Concrete `(15, 11)` Hamming syndrome bus encoder corollary (`arxiv2024.tex:314`):
for any coordinate identification `e : Fin 15 ≃ NonzeroBitVec 4`, `hammingCosetDecoder 4 e`
achieves max weight `1`, `avgHammingDist = 15 / 16`, and transition ratio `15 / 32`. -/
theorem hamming15_11_busEncoder (e : Fin 15 ≃ NonzeroBitVec 4) (xPrev : Fin 15 → ZMod 2) :
    IsInvertibleBusEncoder (syndromeBusEncoder (hammingCosetDecoder 4 e)) ∧
      (∀ s, hammingNorm (hammingCosetDecoder 4 e s) ≤ 1) ∧
      avgHammingDist (syndromeBusEncoder (hammingCosetDecoder 4 e)) xPrev = 15 / 16 ∧
      avgHammingDist (syndromeBusEncoder (hammingCosetDecoder 4 e)) xPrev / dUnc 4 = 15 / 32 := by
  have h := avgHammingDist_syndromeBusEncoder_hammingCosetDecoder (m := 4) (by decide) e xPrev
  norm_num at h
  refine ⟨isInvertibleBusEncoder_syndromeBusEncoder
    (hammingBusParityCheckMatrix_mulVec_hammingCosetDecoder 4 e),
    hammingNorm_hammingCosetDecoder_le 4 e, h, ?_⟩
  rw [h, dUnc_four]
  norm_num

/-! ### 3. Punctured Binary Golay Code `(23, 12)`, `t = 3` (`arxiv2024.tex:310, 316-317`) -/

/-- Every punctured binary Golay code `punctureAt BinaryGolay.code i` (`[23, 12, 7]`)
is `3`-perfect. -/
theorem isPerfectCode_puncturedGolay (i : Fin 24) :
    IsPerfectCode (punctureAt BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) 3 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  have hd : 2 * 3 + 1 ≤ Set.hammingMinDist
      (punctureAt BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) := by
    rw [BinaryGolay.hammingMinDist_punctureAt_code]
  refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hd, ?_⟩
  have hcard : Nat.card
      (punctureAt BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) = 4096 :=
    BinaryGolay.natCard_punctureAt_code i
  have h23 : Fintype.card ({i}ᶜ : Set (Fin 24)) = 23 := by
    rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique]
  rw [hcard, h23, ZMod.card, hammingBallVolume_def]
  decide

/-- The `[23, 12, 7]` punctured binary Golay code reindexed onto `Fin 23` along `e`. -/
noncomputable def golay23Code (i : Fin 24) (e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24))) :
    LinearCode (ZMod 2) (Fin 23) :=
  reindex (punctureAt BinaryGolay.code i) e

/-- Definitional expansion of `golay23Code`. -/
theorem golay23Code_def (i : Fin 24) (e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24))) :
    golay23Code i e = reindex (punctureAt BinaryGolay.code i) e := by rfl

/-- Membership characterization for `golay23Code`. -/
@[simp]
theorem mem_golay23Code_iff {i : Fin 24} {e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24))}
    {x : Fin 23 → ZMod 2} :
    x ∈ golay23Code i e ↔
      ∃ y ∈ punctureAt BinaryGolay.code i, ∀ j, y (e j) = x j :=
  mem_reindex

/-- `golay23Code i e` is `3`-perfect. -/
theorem isPerfectCode_golay23Code (i : Fin 24) (e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24))) :
    IsPerfectCode (golay23Code i e : Set (Fin 23 → ZMod 2)) 3 :=
  (isPerfectCode_reindex_iff _ e 3).mpr (isPerfectCode_puncturedGolay i)

/-- `golay23Code i e` has dimension `12`. -/
@[simp]
theorem finrank_golay23Code (i : Fin 24) (e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24))) :
    Module.finrank (ZMod 2) (golay23Code i e) = 12 := by
  rw [golay23Code_def, finrank_reindex, BinaryGolay.finrank_punctureAt_code]

/-- `golay23Code i e` has minimum Hamming distance `7`. -/
@[simp]
theorem hammingMinDist_golay23Code (i : Fin 24) (e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24))) :
    (golay23Code i e : Set (Fin 23 → ZMod 2)).hammingMinDist = 7 := by
  rw [golay23Code_def, hammingMinDist_reindex, BinaryGolay.hammingMinDist_punctureAt_code]

/-- Exact maximum weight `dMax 11 12 = 3` (`arxiv2024.tex:316`). -/
theorem dMax_eleven_twelve : dMax 11 12 = 3 := by
  refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩ <;>
  · rw [hammingBallVolume_def]
    decide

/-- Exact optimal average Hamming distance `dOpt 11 12 = 2921 / 1024` (`arxiv2024.tex:316`). -/
theorem dOpt_eleven_twelve : dOpt 11 12 = 2921 / 1024 := by
  have hc2 : Nat.choose 23 2 = 253 := by decide
  rw [dOpt_def, dMax_eleven_twelve]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, hc2]
  norm_num

/-- Uncoded average Hamming distance for `k = 11`: `dUnc 11 = 11 / 2`. -/
theorem dUnc_eleven : dUnc 11 = 11 / 2 := by
  rw [dUnc_def]
  norm_num

/-- Exact transition-reduction ratio `dOpt 11 12 / dUnc 11 = 2921 / 5632` (`arxiv2024.tex:316`). -/
theorem dOpt_eleven_twelve_div_dUnc : dOpt 11 12 / dUnc 11 = 2921 / 5632 := by
  rw [dOpt_eleven_twelve, dUnc_eleven]
  norm_num

/-- Numeric bounds validating the rounded value `0.5186` reported in `arxiv2024.tex:316`:
`0.5185 < dOpt 11 12 / dUnc 11 < 0.5187`. -/
theorem dOpt_eleven_twelve_div_dUnc_bounds :
    (5185 / 10000 : ℝ) < dOpt 11 12 / dUnc 11 ∧ dOpt 11 12 / dUnc 11 < 5187 / 10000 := by
  rw [dOpt_eleven_twelve_div_dUnc]
  norm_num

/-- Every complete coset-leader syndrome decoder for `golay23Code i e` against any `11 × 23`
parity-check matrix `H` has max weight `3` and implements an optimal `(11, 23)` bus encoder
achieving `dOpt 11 12 = 2921 / 1024`. -/
theorem avgHammingDist_golay23_of_isCosetLeaderDecoder (i : Fin 24)
    (e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24)))
    {H : Matrix (Fin 11) (Fin 23) (ZMod 2)}
    (hH : (golay23Code i e).IsParityCheckMatrix H)
    {dec : (Fin 11 → ZMod 2) → (Fin 23 → ZMod 2)}
    (hdec : ∀ s, H *ᵥ dec s = s ∧ (golay23Code i e).IsCosetLeader (dec s))
    (xPrev : Fin 23 → ZMod 2) :
    IsInvertibleBusEncoder (syndromeBusEncoder dec) ∧
      (∀ s, hammingNorm (dec s) ≤ 3) ∧
      avgHammingDist (syndromeBusEncoder dec) xPrev = dOpt 11 12 ∧
      avgHammingDist (syndromeBusEncoder dec) xPrev = 2921 / 1024 ∧
      uniformAvgHammingDist (syndromeBusEncoder dec) = 2921 / 1024 := by
  have havg := avgHammingDist_syndromeBusEncoder_of_isPerfectCode
    (isPerfectCode_golay23Code i e) (by decide : 3 ≤ 23) hH hdec xPrev
  have hunif := uniformAvgHammingDist_syndromeBusEncoder_of_isPerfectCode
    (isPerfectCode_golay23Code i e) (by decide : 3 ≤ 23) hH hdec
  norm_num at havg hunif
  refine ⟨isInvertibleBusEncoder_syndromeBusEncoder (fun s ↦ (hdec s).1),
    fun s ↦ hammingNorm_le_of_isCosetLeader_of_isPerfectCode (isPerfectCode_golay23Code i e)
      (hdec s).2,
    havg, havg.trans dOpt_eleven_twelve, hunif.trans dOpt_eleven_twelve⟩

/-- Existence of a surjective `11 × 23` parity-check matrix and complete coset-leader syndrome
decoder for the punctured Golay `(23, 12)` code implementing an optimal `(11, 23)` bus encoder
with max weight `3` and average Hamming distance `2921 / 1024` (`arxiv2024.tex:316`). -/
theorem exists_golay23_syndromeBusEncoder (i : Fin 24) (e : Fin 23 ≃ ({i}ᶜ : Set (Fin 24))) :
    ∃ (H : Matrix (Fin 11) (Fin 23) (ZMod 2))
      (dec : (Fin 11 → ZMod 2) → (Fin 23 → ZMod 2)),
      (golay23Code i e).IsParityCheckMatrix H ∧
        Function.Surjective H.mulVecLin ∧
        (∀ s, H *ᵥ dec s = s ∧ (golay23Code i e).IsCosetLeader (dec s) ∧
          hammingNorm (dec s) ≤ 3) ∧
        IsInvertibleBusEncoder (syndromeBusEncoder dec) ∧
        (∀ xPrev, avgHammingDist (syndromeBusEncoder dec) xPrev = 2921 / 1024) ∧
        uniformAvgHammingDist (syndromeBusEncoder dec) = 2921 / 1024 := by
  obtain ⟨H0, hH0, hsurj0⟩ := exists_parityCheckMatrix_surjective (golay23Code i e)
  have hdim : 11 = Fintype.card (Fin 23) - Module.finrank (ZMod 2) (golay23Code i e) := by
    rw [Fintype.card_fin, finrank_golay23Code]
  let H : Matrix (Fin 11) (Fin 23) (ZMod 2) := H0.submatrix (finCongr hdim) id
  have hH : (golay23Code i e).IsParityCheckMatrix H :=
    isParityCheckMatrix_submatrix_rows_equiv hH0 (finCongr hdim)
  have hsurj : Function.Surjective H.mulVecLin :=
    surjective_submatrix_rows_equiv_mulVecLin hsurj0 (finCongr hdim)
  obtain ⟨dec, hdec⟩ := exists_cosetLeaderDecoder hH hsurj
  have hperf := avgHammingDist_golay23_of_isCosetLeaderDecoder i e hH hdec
  exact ⟨H, dec, hH, hsurj,
    fun s ↦ ⟨(hdec s).1, (hdec s).2, (hperf 0).2.1 s⟩,
    (hperf 0).1,
    fun xPrev ↦ (hperf xPrev).2.2.2.1,
    (hperf 0).2.2.2.2⟩

/-- Projection onto block `j : Fin r` of a concatenated `r * m`-bit bus vector. -/
def blockSlice {r m : ℕ} (x : Fin (r * m) → ZMod 2) (j : Fin r) : Fin m → ZMod 2 :=
  fun t ↦ x (finProdFinEquiv (j, t))

/-- Definitional expansion of `blockSlice`. -/
theorem blockSlice_def {r m : ℕ} (x : Fin (r * m) → ZMod 2) (j : Fin r) :
    blockSlice x j = fun t ↦ x (finProdFinEquiv (j, t)) := by rfl

/-- Coordinate evaluation of `blockSlice`. -/
@[simp]
theorem blockSlice_apply {r m : ℕ} (x : Fin (r * m) → ZMod 2) (j : Fin r) (t : Fin m) :
    blockSlice x j t = x (finProdFinEquiv (j, t)) := by rfl

private lemma blockSlice_inj {r m : ℕ} {x y : Fin (r * m) → ZMod 2}
    (h : ∀ j, blockSlice x j = blockSlice y j) : x = y := by
  ext p
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective p
  exact congrFun (h j) t

private lemma hammingDist_eq_sum_blockSlice {r m : ℕ} (x y : Fin (r * m) → ZMod 2) :
    hammingDist x y = ∑ j : Fin r, hammingDist (blockSlice x j) (blockSlice y j) := by
  simp only [hammingDist, Finset.card_filter, blockSlice_apply]
  rw [Fintype.sum_equiv finProdFinEquiv.symm
    (fun i ↦ if x i ≠ y i then 1 else 0)
    (fun p ↦ if x (finProdFinEquiv p) ≠ y (finProdFinEquiv p) then 1 else 0)
    (fun i ↦ by rw [finProdFinEquiv.apply_symm_apply])]
  exact Fintype.sum_prod_type _

private def blockPiEquiv (r k₀ : ℕ) :
    (Fin (r * k₀) → ZMod 2) ≃ (Fin r → (Fin k₀ → ZMod 2)) where
  toFun u := blockSlice u
  invFun v p := v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  left_inv u := by
    ext p
    dsimp only
    rw [blockSlice_apply, finProdFinEquiv.apply_symm_apply]
  right_inv v := by
    ext j t
    dsimp only
    rw [blockSlice_apply, finProdFinEquiv.symm_apply_apply]

private def piSplitAtEquiv (r : ℕ) (α : Type*) (j : Fin r) :
    (α × ({j' : Fin r // j' ≠ j} → α)) ≃ (Fin r → α) where
  toFun p j' := if h : j' = j then p.1 else p.2 ⟨j', h⟩
  invFun v := ⟨v j, fun j' ↦ v j'.1⟩
  left_inv p := by
    rcases p with ⟨a, rest⟩
    ext1
    · simp
    · ext j'; simp [j'.2]
  right_inv v := by
    ext j'
    dsimp only
    split_ifs with h
    · exact h ▸ rfl
    · rfl

private lemma sum_eval_pi_eq {r k₀ : ℕ} (j : Fin r) (g : (Fin k₀ → ZMod 2) → ℝ) :
    ∑ v : Fin r → (Fin k₀ → ZMod 2), g (v j) =
      (2 ^ ((r - 1) * k₀) : ℝ) * ∑ a : Fin k₀ → ZMod 2, g a := by
  rw [Fintype.sum_equiv (piSplitAtEquiv r (Fin k₀ → ZMod 2) j).symm
    (fun v ↦ g (v j)) (fun p ↦ g p.1) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type_right]
  have hcard : Fintype.card {j' : Fin r // j' ≠ j} = r - 1 := by
    simp [Fintype.card_subtype_compl]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, mul_comm k₀ (r - 1), mul_comm]

/-- Block-partitioned `(r * k₀, r * n₀)` bus encoder applying a `(k₀, n₀)` block encoder
`enc` independently across `r` blocks (`arxiv2024.tex:317`). -/
def blockBusEncoder (r k₀ n₀ : ℕ)
    (enc : (Fin k₀ → ZMod 2) → (Fin n₀ → ZMod 2) → (Fin n₀ → ZMod 2))
    (u : Fin (r * k₀) → ZMod 2) (xPrev : Fin (r * n₀) → ZMod 2) :
    Fin (r * n₀) → ZMod 2 :=
  fun p ↦
    let q := finProdFinEquiv.symm p
    enc (blockSlice u q.1) (blockSlice xPrev q.1) q.2

/-- Definitional expansion of `blockBusEncoder`. -/
theorem blockBusEncoder_def (r k₀ n₀ : ℕ)
    (enc : (Fin k₀ → ZMod 2) → (Fin n₀ → ZMod 2) → (Fin n₀ → ZMod 2))
    (u : Fin (r * k₀) → ZMod 2) (xPrev : Fin (r * n₀) → ZMod 2) :
    blockBusEncoder r k₀ n₀ enc u xPrev = fun p ↦
      let q := finProdFinEquiv.symm p
      enc (blockSlice u q.1) (blockSlice xPrev q.1) q.2 := by rfl

/-- Blockwise evaluation of `blockBusEncoder`. -/
@[simp]
theorem blockSlice_blockBusEncoder (r k₀ n₀ : ℕ)
    (enc : (Fin k₀ → ZMod 2) → (Fin n₀ → ZMod 2) → (Fin n₀ → ZMod 2))
    (u : Fin (r * k₀) → ZMod 2) (xPrev : Fin (r * n₀) → ZMod 2) (j : Fin r) :
    blockSlice (blockBusEncoder r k₀ n₀ enc u xPrev) j =
      enc (blockSlice u j) (blockSlice xPrev j) := by
  ext t
  rw [blockSlice_apply, blockBusEncoder_def]
  dsimp only
  rw [finProdFinEquiv.symm_apply_apply]

/-- Block partitioning preserves bus-encoder invertibility. -/
theorem isInvertibleBusEncoder_blockBusEncoder {r k₀ n₀ : ℕ}
    {enc : (Fin k₀ → ZMod 2) → (Fin n₀ → ZMod 2) → (Fin n₀ → ZMod 2)}
    (henc : IsInvertibleBusEncoder enc) :
    IsInvertibleBusEncoder (blockBusEncoder r k₀ n₀ enc) := by
  rw [isInvertibleBusEncoder_iff] at henc ⊢
  intro xPrev u₁ u₂ h
  refine blockSlice_inj fun j ↦ henc (blockSlice xPrev j) ?_
  have hj := congrArg (fun z ↦ blockSlice z j) h
  simpa using hj

/-- Average Hamming transition distance of `blockBusEncoder` equals the sum of per-block
average Hamming transition distances (`arxiv2024.tex:317`). -/
theorem avgHammingDist_blockBusEncoder (r k₀ n₀ : ℕ)
    (enc : (Fin k₀ → ZMod 2) → (Fin n₀ → ZMod 2) → (Fin n₀ → ZMod 2))
    (xPrev : Fin (r * n₀) → ZMod 2) :
    avgHammingDist (blockBusEncoder r k₀ n₀ enc) xPrev =
      ∑ j : Fin r, avgHammingDist enc (blockSlice xPrev j) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [avgHammingDist_eq_sum_hammingNorm_add]
    have hz : ∀ u : Fin (0 * k₀) → ZMod 2,
        blockBusEncoder 0 k₀ n₀ enc u xPrev + xPrev = 0 := fun u ↦ funext fun i ↦
      absurd i.2 (by simp)
    simp [hz]
  · rw [avgHammingDist_def]
    simp_rw [hammingDist_eq_sum_blockSlice, blockSlice_blockBusEncoder, Nat.cast_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin r,
        (∑ u : Fin (r * k₀) → ZMod 2,
          (hammingDist (enc (blockSlice u j) (blockSlice xPrev j)) (blockSlice xPrev j) : ℝ)) =
          (2 ^ ((r - 1) * k₀) : ℝ) * ∑ a : Fin k₀ → ZMod 2,
            (hammingDist (enc a (blockSlice xPrev j)) (blockSlice xPrev j) : ℝ) := by
      intro j
      rw [Fintype.sum_equiv (blockPiEquiv r k₀)
        (fun u ↦ (hammingDist (enc (blockSlice u j) (blockSlice xPrev j)) (blockSlice xPrev j) : ℝ))
        (fun v ↦ (hammingDist (enc (v j) (blockSlice xPrev j)) (blockSlice xPrev j) : ℝ))
        (fun _ ↦ rfl)]
      exact sum_eval_pi_eq j
        (fun a ↦ (hammingDist (enc a (blockSlice xPrev j)) (blockSlice xPrev j) : ℝ))
    simp_rw [hterm]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [avgHammingDist_def]
    have hpow : (2 : ℝ) ^ (r * k₀) = (2 : ℝ) ^ ((r - 1) * k₀) * (2 : ℝ) ^ k₀ := by
      rw [← pow_add, show (r - 1) * k₀ + k₀ = r * k₀ by
        calc (r - 1) * k₀ + k₀ = (r - 1 + 1) * k₀ := by ring
          _ = r * k₀ := by rw [Nat.sub_add_cancel hr]]
    have hne1 : (2 : ℝ) ^ ((r - 1) * k₀) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ k₀ ≠ 0 := by positivity
    rw [hpow]
    field_simp

/-- Block-partitioned Golay `(23, 12)` bus encoding over `r ≥ 1` blocks of `11` bits onto
`r * 23` lines preserves the transition-reduction ratio `2921 / 5632` (`arxiv2024.tex:317`). -/
theorem golayBlockPartition_ratio {r : ℕ} (hr : 1 ≤ r)
    {dec : (Fin 11 → ZMod 2) → (Fin 23 → ZMod 2)}
    (havg : ∀ x0, avgHammingDist (syndromeBusEncoder dec) x0 = 2921 / 1024)
    (xPrev : Fin (r * 23) → ZMod 2) :
    avgHammingDist (blockBusEncoder r 11 23 (syndromeBusEncoder dec)) xPrev =
        (r : ℝ) * (2921 / 1024) ∧
      avgHammingDist (blockBusEncoder r 11 23 (syndromeBusEncoder dec)) xPrev / dUnc (r * 11) =
        2921 / 5632 := by
  have heq : avgHammingDist (blockBusEncoder r 11 23 (syndromeBusEncoder dec)) xPrev =
      (r : ℝ) * (2921 / 1024) := by
    rw [avgHammingDist_blockBusEncoder]
    simp [havg]
  refine ⟨heq, ?_⟩
  rw [heq, dUnc_def, Nat.cast_mul]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  field_simp
  norm_num

end ConcretePerfectSchemes

end Papers.arxiv_2303_06409
