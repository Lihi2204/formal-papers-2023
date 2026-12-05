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

public import Papers.arxiv_2301_06623.HigmanSims

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic

/-!
# McLaughlin Configurations on `S^{21}` and `S^{20}` from the Leech Lattice

Constructs Case II (`main.tex` lines 564–575): the `275`-point McLaughlin configuration `mcl275`
(`\overline{\omega}_{275} \subset S^{21}`) from `TauCeti.leechLattice`, its partition into the
`162`-point and `112`-point hyperplane sections `mcl162Lift` (`\omega_{162}^{x_0}`) and
`mcl112Lift` (`\omega_{112}^{x_0}`), their homothetic images `mcl162OnH` and `mcl112OnH` on
`\widetilde{S}^{20} = S^{21} \cap H`, and the transferred sharp `3`-designs `mcl162` and `mcl112`
on `UnitSphere 20`, proving mutual `2`-duality and `2`-stiffness under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06623».mcl275`, `mcl275_injective`, `mcl275_inner_mem`: the `275`-point
  McLaughlin two-distance set (`{-1/4, 1/6}`) on `S^{21}`.
* `Papers.«arxiv-2301.06623».mclBasePoint`, `mclHyperplane`, `mclHyperplaneEquiv`: base point
  `x_0 = mcl275 0`, orthogonal hyperplane `H = (ℝ ∙ x_0)ᗮ`, and isometry `H ≃ₗᵢ[ℝ] ℝ^{21}`.
* `Papers.«arxiv-2301.06623».mcl162Lift`, `mcl112Lift`, `mcl162OnH`, `mcl112OnH`: the `162`-point
  and `112`-point sections on `S^{21}` and their rescaled copies on `S^{21} \cap H`.
* `Papers.«arxiv-2301.06623».mcl162`, `mcl112`: the sharp `3`-designs and mutually `2`-dual
  `2`-stiff configurations on `S^{20}`.

## Source correspondence & errata

`main.tex` §5, Case II (lines 564–575). Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_06623

open Metric Polynomial Quadrature
open scoped RealInnerProductSpace

/-! ### 1. Golay Bit-2 Counting Helpers -/

private abbrev mclOctad3 := octadCode 3 77 s100IdxList_length
private abbrev mclOctad2 := octadCode 2 176 octadIdxList_two_length

private def mclCoordCounts (b : ℕ) (bit2 : Bool) (q : ℕ) : List ℕ :=
  let ws := ((octadChunk b q).map fun m ↦ golayWordMask (b + 4 * m)).filter fun w ↦
    w.testBit 2 == bit2
  (List.range 21).map fun t ↦ ws.countP fun w ↦ w.testBit (t + 3)

private def mclCoordSums (b : ℕ) (bit2 : Bool) : List ℕ :=
  let c0 := mclCoordCounts b bit2 0
  let c1 := mclCoordCounts b bit2 1
  let c2 := mclCoordCounts b bit2 2
  let c3 := mclCoordCounts b bit2 3
  (List.range 21).map fun t ↦ c0.getD t 0 + c1.getD t 0 + c2.getD t 0 + c3.getD t 0

private def octadBit2Count (b : ℕ) (bit2 : Bool) : ℕ :=
  let p (m : ℕ) : Bool := (golayWordMask (b + 4 * m)).testBit 2 == bit2
  (octadChunk b 0).countP p + (octadChunk b 1).countP p +
    (octadChunk b 2).countP p + (octadChunk b 3).countP p

private theorem octadCode_bit2_card {b m c : ℕ} (hb : b < 4) (hm : (octadIdxList b).length = m)
    (bit2 : Bool) (hcnt : octadBit2Count b bit2 = c) :
    (Finset.univ.filter fun i : Fin m ↦
      octadCode b m hm i 2 = if bit2 then 1 else 0).card = c := by
  let p : ℕ → Bool := fun x ↦ (golayWordMask (b + 4 * x)).testBit 2 == bit2
  have hfilt : (Finset.univ.filter fun i : Fin m ↦
      octadCode b m hm i 2 = if bit2 then 1 else 0) =
      Finset.univ.filter fun i : Fin m ↦
        p ((octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt)) = true := by
    refine Finset.filter_congr fun i _ ↦ ?_
    have hp := octadIdx_prop (b := b) (by rw [hm]; exact i.isLt)
    dsimp only [p]
    rw [octadCode_apply, golayCodewordOfNat_apply (by omega) 2, show (2 : Fin 24).val = 2 by rfl]
    generalize (golayWordMask (b + 4 * (octadIdxList b)[i.val]'(by
      rw [hm]; exact i.isLt))).testBit 2 = t
    cases t <;> cases bit2 <;> simp
  rw [hfilt, card_filter_getElem_eq_countP p _ hm, octadIdxList_def, List.countP_append,
    List.countP_append, List.countP_append]
  exact hcnt

private theorem octadCode_bit2_and_coord_card {b m c : ℕ} (hb : b < 4)
    (hm : (octadIdxList b).length = m) (bit2 : Bool)
    (hsums : mclCoordSums b bit2 = List.replicate 21 c) (k : Fin 24) (hk : 3 ≤ k.val) :
    (Finset.univ.filter fun i : Fin m ↦
      octadCode b m hm i 2 = (if bit2 then 1 else 0) ∧ octadCode b m hm i k = 1).card = c := by
  let j : Fin 21 := ⟨k.val - 3, by omega⟩
  let p : ℕ → Bool := fun x ↦
    ((golayWordMask (b + 4 * x)).testBit 2 == bit2) &&
      (golayWordMask (b + 4 * x)).testBit (j.val + 3)
  have hfilt : (Finset.univ.filter fun i : Fin m ↦
      octadCode b m hm i 2 = (if bit2 then 1 else 0) ∧ octadCode b m hm i k = 1) =
      Finset.univ.filter fun i : Fin m ↦
        p ((octadIdxList b)[i.val]'(by rw [hm]; exact i.isLt)) = true := by
    refine Finset.filter_congr fun i _ ↦ ?_
    have hp := octadIdx_prop (b := b) (by rw [hm]; exact i.isLt)
    dsimp only [p]
    rw [octadCode_apply, octadCode_apply, golayCodewordOfNat_apply (by omega) 2,
      golayCodewordOfNat_apply (by omega) k, show (2 : Fin 24).val = 2 by rfl,
      show k.val = j.val + 3 by dsimp [j]; omega]
    generalize (golayWordMask (b + 4 * (octadIdxList b)[i.val]'(by
      rw [hm]; exact i.isLt))).testBit 2 = t2
    generalize (golayWordMask (b + 4 * (octadIdxList b)[i.val]'(by
      rw [hm]; exact i.isLt))).testBit (j.val + 3) = tk
    cases t2 <;> cases tk <;> cases bit2 <;> simp
  have hgetD (q : ℕ) : (mclCoordCounts b bit2 q).getD j.val 0 = (octadChunk b q).countP p := by
    rw [mclCoordCounts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    simp only [Option.map_some, Option.getD_some, List.countP_filter, List.countP_map]
    refine List.countP_congr fun x _ ↦ ?_
    simp [p, Bool.and_comm]
  have hsum_eq : (mclCoordSums b bit2).getD j.val 0 = c := by
    rw [hsums, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [j.isLt]
  have hsum_unfold : (mclCoordSums b bit2).getD j.val 0 =
      (mclCoordCounts b bit2 0).getD j.val 0 + (mclCoordCounts b bit2 1).getD j.val 0 +
      (mclCoordCounts b bit2 2).getD j.val 0 + (mclCoordCounts b bit2 3).getD j.val 0 := by
    rw [mclCoordSums, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    simp
  rw [hfilt, card_filter_getElem_eq_countP p _ hm, octadIdxList_def, List.countP_append,
    List.countP_append, List.countP_append, ← hgetD 0, ← hgetD 1, ← hgetD 2, ← hgetD 3,
    ← hsum_unfold, hsum_eq]

private theorem octad3_bit2_true_card :
    (Finset.univ.filter fun i : Fin 77 ↦ mclOctad3 i 2 = 1).card = 21 :=
  octadCode_bit2_card (by omega) s100IdxList_length true (by decide +kernel)

private theorem octad3_bit2_false_card :
    (Finset.univ.filter fun i : Fin 77 ↦ mclOctad3 i 2 = 0).card = 56 :=
  octadCode_bit2_card (by omega) s100IdxList_length false (by decide +kernel)

private theorem octad2_bit2_false_card :
    (Finset.univ.filter fun i : Fin 176 ↦ mclOctad2 i 2 = 0).card = 120 :=
  octadCode_bit2_card (by omega) octadIdxList_two_length false (by decide +kernel)

private theorem octad2_bit2_true_card :
    (Finset.univ.filter fun i : Fin 176 ↦ mclOctad2 i 2 = 1).card = 56 :=
  octadCode_bit2_card (by omega) octadIdxList_two_length true (by decide +kernel)

private theorem octad3_bit2_true_coord_card (k : Fin 24) (hk : 3 ≤ k.val) :
    (Finset.univ.filter fun i : Fin 77 ↦ mclOctad3 i 2 = 1 ∧ mclOctad3 i k = 1).card = 5 :=
  octadCode_bit2_and_coord_card (by omega) s100IdxList_length true (by decide +kernel) k hk

private theorem octad3_bit2_false_coord_card (k : Fin 24) (hk : 3 ≤ k.val) :
    (Finset.univ.filter fun i : Fin 77 ↦ mclOctad3 i 2 = 0 ∧ mclOctad3 i k = 1).card = 16 :=
  octadCode_bit2_and_coord_card (by omega) s100IdxList_length false (by decide +kernel) k hk

private theorem octad2_bit2_false_coord_card (k : Fin 24) (hk : 3 ≤ k.val) :
    (Finset.univ.filter fun i : Fin 176 ↦ mclOctad2 i 2 = 0 ∧ mclOctad2 i k = 1).card = 40 :=
  octadCode_bit2_and_coord_card (by omega) octadIdxList_two_length false (by decide +kernel) k hk

private theorem octad2_bit2_true_coord_card (k : Fin 24) (hk : 3 ≤ k.val) :
    (Finset.univ.filter fun i : Fin 176 ↦ mclOctad2 i 2 = 1 ∧ mclOctad2 i k = 1).card = 16 :=
  octadCode_bit2_and_coord_card (by omega) octadIdxList_two_length true (by decide +kernel) k hk

/-! ### 2. Integer Leech Realization of the `275`-Point McLaughlin Set -/

private def uMcl : Fin 24 → ℤ := TauCeti.leechPairVector 0 1 1 1
private def vMcl : Fin 24 → ℤ := -TauCeti.leechOddVector 0 0
private def mask01 (k : Fin 24) : ZMod 2 := if k = 0 ∨ k = 1 then 1 else 0

private theorem uMcl_carrier : leechIntCarrier uMcl :=
  (TauCeti.leechPairVector_mem (by decide : (0 : Fin 24) ≠ 1) 1 1).1

private theorem vMcl_carrier : leechIntCarrier vMcl :=
  leechIntCarrier_neg (TauCeti.leechOddVector_mem TauCeti.BinaryGolay.code.zero_mem 0).1

private theorem dot_uMcl_uMcl : leechIntDot uMcl uMcl = 32 :=
  leechIntDot_self_eq_sum_sq uMcl ▸
    (TauCeti.leechPairVector_mem (by decide : (0 : Fin 24) ≠ 1) 1 1).2

private theorem dot_vMcl_vMcl : leechIntDot vMcl vMcl = 32 := by
  have hm := (TauCeti.leechOddVector_mem TauCeti.BinaryGolay.code.zero_mem 0).2
  rw [leechIntDot_self_eq_sum_sq]; simpa [vMcl] using hm

private theorem dot_uMcl_eq (a : Fin 24 → ℤ) : leechIntDot a uMcl = 4 * a 0 + 4 * a 1 := by
  have h (k : Fin 24) : a k * uMcl k =
      (if k = 0 then 4 * a 0 else 0) + (if k = 1 then 4 * a 1 else 0) := by
    simp only [uMcl, TauCeti.leechPairVector_apply, Units.val_one]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp_all <;> ring
  simp only [leechIntDot_apply, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem dot_vMcl_eq (a : Fin 24 → ℤ) :
    leechIntDot a vMcl = 4 * a 0 - ∑ k : Fin 24, a k := by
  have h (k : Fin 24) : a k * vMcl k = (if k = 0 then 4 * a 0 else 0) - a k := by
    simp only [vMcl, Pi.neg_apply, TauCeti.leechOddVector_apply, Pi.zero_apply, ZMod.val_zero]
    split_ifs with h0 <;> [subst h0; skip] <;> ring
  simp only [leechIntDot_apply, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem dot_uMcl_vMcl : leechIntDot uMcl vMcl = 8 := by
  rw [leechIntDot_comm, dot_uMcl_eq]
  simp [vMcl, TauCeti.leechOddVector_apply]

private def s275Int (i : Fin 275) : Fin 24 → ℤ :=
  if h22 : i.val < 22 then TauCeti.leechPairVector 0 ⟨i.val + 2, by omega⟩ 1 (-1)
  else if h99 : i.val < 99 then -TauCeti.leechOctadVector (mclOctad3 ⟨i.val - 22, by omega⟩) mask01
  else -TauCeti.leechOddVector (mclOctad2 ⟨i.val - 99, by omega⟩) 0

private theorem s275Int_props (i : Fin 275) :
    (leechIntCarrier (s275Int i) ∧ leechIntDot (s275Int i) (s275Int i) = 32) ∧
    leechIntDot (s275Int i) uMcl = 16 ∧ leechIntDot (s275Int i) vMcl = 16 := by
  unfold s275Int; split_ifs with h22 h99
  · let t : Fin 24 := ⟨i.val + 2, by omega⟩
    have ht0 : (0 : Fin 24) ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [t] at this; omega
    have hm := TauCeti.leechPairVector_mem ht0 1 (-1)
    have hpt (k : Fin 24) : TauCeti.leechPairVector 0 t 1 (-1) k =
        (if k = 0 then (4 : ℤ) else 0) - (if k = t then 4 else 0) := by
      simp only [TauCeti.leechPairVector_apply, Units.val_one, Units.val_neg]
      by_cases h0 : k = 0 <;> [subst h0; skip] <;>
        [simp [ht0]; (by_cases ht : k = t <;> simp [h0, ht, ht0.symm])]
    refine ⟨⟨hm.1, leechIntDot_self_eq_sum_sq _ ▸ hm.2⟩,
      by rw [dot_uMcl_eq]; simp [TauCeti.leechPairVector_apply], ?_⟩
    rw [dot_vMcl_eq, Finset.sum_congr rfl (fun k _ ↦ hpt k), Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [TauCeti.leechPairVector_apply]
  · set c := mclOctad3 ⟨i.val - 22, by omega⟩
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    have hhead : c 0 = 1 ∧ c 1 = 1 := by
      simpa using octadCode_head (by omega) s100IdxList_length ⟨i.val - 22, by omega⟩
    have hsub : ∀ k, c k = 0 → mask01 k = 0 := fun k hk ↦ by
      have hk0 : k ≠ 0 := fun h ↦ by subst h; simp [hhead.1] at hk
      have hk1 : k ≠ 1 := fun h ↦ by subst h; simp [hhead.2] at hk
      simp [mask01, hk0, hk1]
    have heven : Even (hammingNorm mask01) := by
      rw [show hammingNorm mask01 = 2 by decide +kernel]; exact ⟨1, rfl⟩
    have hm := TauCeti.leechOctadVector_mem (octadCode_mem_code s100IdxList_length _)
      (octadCode_hammingNorm (by omega) s100IdxList_length _) hsub heven
    have hcoord (k : Fin 24) : (-TauCeti.leechOctadVector c mask01) k =
        -2 * ((c k).val : ℤ) + (if k = 0 then (4 : ℤ) else 0) + (if k = 1 then (4 : ℤ) else 0) := by
      simp only [Pi.neg_apply, TauCeti.leechOctadVector_apply, mask01]
      by_cases h0 : k = 0
      · subst h0; simp [hhead.1, hz1]
      · by_cases h1 : k = 1
        · subst h1; simp [hhead.2, hz1]
        · simp [h0, h1]
    have hsum : ∑ k : Fin 24, (-TauCeti.leechOctadVector c mask01) k = -8 := by
      rw [Finset.sum_congr rfl (fun k _ ↦ hcoord k), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.mul_sum, sum_zmod2_val_eq_hammingNorm,
        octadCode_hammingNorm (by omega) s100IdxList_length _]
      simp only [Finset.mem_univ, ↓reduceIte]; norm_num
    refine ⟨⟨leechIntCarrier_neg hm.1, by rw [leechIntDot_self_eq_sum_sq]; simpa using hm.2⟩,
      by rw [dot_uMcl_eq, hcoord 0, hcoord 1]; simp [hhead.1, hhead.2, hz1],
      by rw [dot_vMcl_eq, hsum, hcoord 0]; simp [hhead.1, hz1]⟩
  · set c := mclOctad2 ⟨i.val - 99, by omega⟩
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    have hhead : c 0 = 0 ∧ c 1 = 1 := by
      simpa using octadCode_head (by omega) octadIdxList_two_length ⟨i.val - 99, by omega⟩
    have hm := TauCeti.leechOddVector_mem
      (octadCode_mem_code octadIdxList_two_length ⟨i.val - 99, by omega⟩) 0
    have hsplit (k : Fin 24) : (-TauCeti.leechOddVector c 0) k =
        (2 * ((c k).val : ℤ) - 1) + (if k = 0 then (4 : ℤ) else 0) := by
      by_cases h0 : k = 0
      · subst h0; simp [TauCeti.leechOddVector_apply, hhead.1]
      · simp [TauCeti.leechOddVector_apply, h0]
    have hsum : ∑ k : Fin 24, (-TauCeti.leechOddVector c 0) k = -4 := by
      rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_zmod2_val_eq_hammingNorm,
        octadCode_hammingNorm (by omega) octadIdxList_two_length _]
      simp only [Finset.mem_univ, ↓reduceIte]; norm_num
    refine ⟨⟨leechIntCarrier_neg hm.1, by rw [leechIntDot_self_eq_sum_sq]; simpa using hm.2⟩,
      by rw [dot_uMcl_eq, hsplit 0, hsplit 1]; simp [hhead.1, hhead.2, hz1],
      by rw [dot_vMcl_eq, hsum, hsplit 0]; simp [hhead.1]⟩

private theorem s275Int_injective : Function.Injective s275Int := by
  intro i j hij; have h0 := congrFun hij 0
  have hz (m : Fin 275) : s275Int m 0 =
      if m.val < 22 then 4 else if m.val < 99 then 2 else 3 := by
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    unfold s275Int; split_ifs
    · simp [TauCeti.leechPairVector_apply]
    · have hh := octadCode_head (by omega) s100IdxList_length ⟨m.val - 22, by omega⟩
      simp [TauCeti.leechOctadVector_apply, mask01,
        (by simpa using hh.1 : mclOctad3 _ 0 = 1), hz1]
    · have hh := octadCode_head (by omega) octadIdxList_two_length ⟨m.val - 99, by omega⟩
      simp [TauCeti.leechOddVector_apply, (by simpa using hh.1 : mclOctad2 _ 0 = 0)]
  rw [hz, hz] at h0; by_cases hi22 : i.val < 22 <;> by_cases hj22 : j.val < 22
  · have hne0 : (⟨i.val + 2, by omega⟩ : Fin 24) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : s275Int j ⟨i.val + 2, by omega⟩ = -4 := by
      rw [← hij]; simp [s275Int, hi22, TauCeti.leechPairVector_apply, hne0]
    simp only [s275Int, hj22, ↓reduceDIte, TauCeti.leechPairVector_apply, Units.val_one,
      Units.val_neg, hne0, ↓reduceIte] at h2
    split_ifs at h2 with heq
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · split_ifs at h0 <;> omega
  · split_ifs at h0 <;> omega
  · by_cases hi99 : i.val < 99 <;> by_cases hj99 : j.val < 99
    · have hc : mclOctad3 ⟨i.val - 22, by omega⟩ = mclOctad3 ⟨j.val - 22, by omega⟩ := by
        ext k; have hk := congrFun hij k
        simp only [s275Int, hi22, hi99, hj22, hj99, ↓reduceDIte, Pi.neg_apply,
          TauCeti.leechOctadVector_apply] at hk
        have hnz : 1 - 2 * ((mask01 k).val : ℤ) ≠ 0 := by
          unfold mask01; split_ifs <;> decide
        have heq : (2 : ℤ) * ((mclOctad3 ⟨i.val - 22, by omega⟩ k).val : ℤ) =
            (2 : ℤ) * ((mclOctad3 ⟨j.val - 22, by omega⟩ k).val : ℤ) :=
          mul_right_cancel₀ hnz (by linarith)
        exact ZMod.val_injective 2 (by omega)
      have hfin := congrArg Fin.val (octadCode_injective (by omega) s100IdxList_length hc)
      dsimp at hfin; exact Fin.ext (by omega)
    · omega
    · omega
    · have hc : mclOctad2 ⟨i.val - 99, by omega⟩ = mclOctad2 ⟨j.val - 99, by omega⟩ := by
        ext k; have hk := congrFun hij k
        simp only [s275Int, hi22, hi99, hj22, hj99, ↓reduceDIte, Pi.neg_apply,
          TauCeti.leechOddVector_apply] at hk
        have hnz : (if k = 0 then (-3 : ℤ) else 1) ≠ 0 := by split_ifs <;> norm_num
        have heq := mul_left_cancel₀ hnz (neg_inj.mp hk)
        exact ZMod.val_injective 2 (by omega)
      have hfin := congrArg Fin.val (octadCode_injective (by omega) octadIdxList_two_length hc)
      dsimp at hfin; exact Fin.ext (by omega)

private theorem mcl_int_dot_eight_or_sixteen {x y : Fin 24 → ℤ} (hx : leechIntCarrier x)
    (hy : leechIntCarrier y) (hx2 : leechIntDot x x = 32) (hy2 : leechIntDot y y = 32)
    (hxu : leechIntDot x uMcl = 16) (hyu : leechIntDot y uMcl = 16)
    (hxv : leechIntDot x vMcl = 16) (hyv : leechIntDot y vMcl = 16) (hne : x ≠ y) :
    leechIntDot x y = 8 ∨ leechIntDot x y = 16 := by
  have hdvd := dvd_eight_leechIntDot hx hy
  have hsub_ge := thirtyTwo_le_leechIntDot_self (leechIntCarrier_sub hx hy) (sub_ne_zero.mpr hne)
  rw [leechIntDot_sub_left, leechIntDot_sub_right, leechIntDot_sub_right,
    hx2, hy2, leechIntDot_comm y x] at hsub_ge
  have ha_ne : x + y - uMcl - vMcl ≠ 0 := by
    intro h0; have hd := congrArg (fun z ↦ leechIntDot z uMcl) h0
    rw [leechIntDot_sub_left, leechIntDot_sub_left, leechIntDot_add_left,
      hxu, hyu, dot_uMcl_uMcl, leechIntDot_comm vMcl, dot_uMcl_vMcl,
      show leechIntDot 0 uMcl = 0 by simp [leechIntDot_apply]] at hd; omega
  have ha_ge := thirtyTwo_le_leechIntDot_self
    (leechIntCarrier_sub (leechIntCarrier_sub (leechIntCarrier_add hx hy) uMcl_carrier)
      vMcl_carrier) ha_ne
  simp only [leechIntDot_sub_left, leechIntDot_sub_right, leechIntDot_add_left,
    leechIntDot_add_right] at ha_ge
  rw [leechIntDot_comm uMcl x, leechIntDot_comm uMcl y, leechIntDot_comm vMcl x,
    leechIntDot_comm vMcl y, leechIntDot_comm vMcl uMcl, leechIntDot_comm y x, hx2, hy2,
    dot_uMcl_uMcl, dot_vMcl_vMcl, dot_uMcl_vMcl, hxu, hyu, hxv, hyv] at ha_ge
  rcases hdvd with ⟨q, hq⟩; rw [hq] at hsub_ge ha_ge
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;> [left; right] <;> omega

/-! ### 3. Projection to `mcl275 : Fin 275 → UnitSphere 21` -/

private abbrev uMclR : EuclideanSpace ℝ (Fin 24) := intVecToEuclidean uMcl
private abbrev vMclR : EuclideanSpace ℝ (Fin 24) := intVecToEuclidean vMcl
private abbrev mclSubspace := Submodule.span ℝ ({uMclR, vMclR} : Set (EuclideanSpace ℝ (Fin 24)))

private def mclEquiv : mclSubspaceᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 22) :=
  orthPairEquiv22 (by
    simp only [inner_intVecToEuclidean_eq_leechIntDot, dot_uMcl_uMcl, dot_vMcl_vMcl, dot_uMcl_vMcl]
    norm_num)

private def mcl275ProjVec (i : Fin 275) : EuclideanSpace ℝ (Fin 24) :=
  intVecToEuclidean (s275Int i) - (2 / 5 : ℝ) • uMclR - (2 / 5 : ℝ) • vMclR

private theorem mcl275ProjVec_mem_orth (i : Fin 275) : mcl275ProjVec i ∈ mclSubspaceᗮ := by
  rw [Submodule.mem_orthogonal]; intro y hy
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
    rw [inner_add_left, hx, hy, add_zero]) (fun _ _ _ hx ↦ by
    rw [inner_smul_left, hx, mul_zero]) hy
  rintro x (rfl | rfl) <;> simp only [mcl275ProjVec, inner_sub_right, inner_smul_right,
    inner_intVecToEuclidean_eq_leechIntDot]
  · rw [leechIntDot_comm uMcl, dot_uMcl_uMcl, dot_uMcl_vMcl, (s275Int_props i).2.1]; norm_num
  · rw [leechIntDot_comm vMcl, leechIntDot_comm vMcl uMcl, dot_uMcl_vMcl, dot_vMcl_vMcl,
      (s275Int_props i).2.2]; norm_num

private theorem inner_mcl275ProjVec (i j : Fin 275) :
    ⟪mcl275ProjVec i, mcl275ProjVec j⟫ = (leechIntDot (s275Int i) (s275Int j) : ℝ) - 64 / 5 := by
  simp only [mcl275ProjVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, inner_intVecToEuclidean_eq_leechIntDot]
  rw [leechIntDot_comm uMcl (s275Int j), leechIntDot_comm vMcl (s275Int j),
    leechIntDot_comm vMcl uMcl, dot_uMcl_uMcl, dot_uMcl_vMcl, dot_vMcl_vMcl,
    (s275Int_props i).2.1, (s275Int_props j).2.1, (s275Int_props i).2.2, (s275Int_props j).2.2]
  norm_num; ring

/-- **The `275`-point McLaughlin configuration** `\overline{\omega}_{275} \subset S^{21}`
constructed from the Leech lattice (`main.tex` lines 564–565). -/
def mcl275 (i : Fin 275) : UnitSphere 21 :=
  ⟨(Real.sqrt (96 / 5 : ℝ))⁻¹ • mclEquiv ⟨mcl275ProjVec i, mcl275ProjVec_mem_orth i⟩, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mclEquiv.norm_map, show ‖(⟨mcl275ProjVec i, mcl275ProjVec_mem_orth i⟩ : mclSubspaceᗮ)‖ =
        Real.sqrt (96 / 5 : ℝ) from by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, Submodule.coe_inner,
          inner_mcl275ProjVec, (s275Int_props i).1.2]; norm_num,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']⟩

private theorem mcl275_inner_eq (i j : Fin 275) :
    ⟪(mcl275 i : EuclideanSpace ℝ (Fin 22)), (mcl275 j : EuclideanSpace ℝ (Fin 22))⟫ =
      ((leechIntDot (s275Int i) (s275Int j) : ℝ) - 64 / 5) / (96 / 5) := by
  simp only [mcl275, inner_smul_left, inner_smul_right, conj_trivial, mclEquiv.inner_map_map,
    Submodule.coe_inner, inner_mcl275ProjVec]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring

/-- Distinct points of `mcl275` form only dot products `-1/4` and `1/6`. -/
theorem mcl275_inner_mem {i j : Fin 275} (hij : i ≠ j) :
    ⟪(mcl275 i : EuclideanSpace ℝ (Fin 22)), (mcl275 j : EuclideanSpace ℝ (Fin 22))⟫ ∈
      ({-(1 / 4 : ℝ), (1 / 6 : ℝ)} : Set ℝ) := by
  have hdot := mcl_int_dot_eight_or_sixteen (s275Int_props i).1.1 (s275Int_props j).1.1
    (s275Int_props i).1.2 (s275Int_props j).1.2 (s275Int_props i).2.1 (s275Int_props j).2.1
    (s275Int_props i).2.2 (s275Int_props j).2.2 (fun h ↦ hij (s275Int_injective h))
  rw [mcl275_inner_eq]; rcases hdot with h | h <;> rw [h] <;> [left; right] <;> norm_num

/-- `mcl275` is injective (`275` distinct points on `S^{21}`). -/
theorem mcl275_injective : Function.Injective mcl275 := fun i j hij ↦ by
  by_contra hne; have h1 := (sphere_inner_eq_one_iff (mcl275 i) (mcl275 j)).mpr hij
  rcases mcl275_inner_mem hne with h | h <;> simp at h <;> linarith

/-! ### 4. Base Point, Hyperplane Sections (`162` + `112`), and Homotheties -/

/-- Distinguished base point `x_0 = mcl275 0 \in \overline{\omega}_{275}`. -/
def mclBasePoint : UnitSphere 21 := mcl275 0

/-- The `21`-dimensional linear hyperplane `H = (ℝ ∙ x_0)ᗮ \subset ℝ^{22}` (`main.tex` §5). -/
def mclHyperplane : Submodule ℝ (EuclideanSpace ℝ (Fin 22)) :=
  (Submodule.span ℝ ({(mclBasePoint : EuclideanSpace ℝ (Fin 22))} :
    Set (EuclideanSpace ℝ (Fin 22))))ᗮ

/-- `mclHyperplane` has real dimension `21`. -/
theorem finrank_mclHyperplane : Module.finrank ℝ mclHyperplane = 21 := by
  have hne : (mclBasePoint : EuclideanSpace ℝ (Fin 22)) ≠ 0 := by
    intro h0; have hn : ‖(mclBasePoint : EuclideanSpace ℝ (Fin 22))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp mclBasePoint.2
    rw [h0, norm_zero] at hn; norm_num at hn
  have htot := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({(mclBasePoint : EuclideanSpace ℝ (Fin 22))} :
      Set (EuclideanSpace ℝ (Fin 22))))
  rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at htot
  unfold mclHyperplane; omega

/-- Isometric identification `mclHyperplane ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 21)`. -/
def mclHyperplaneEquiv : mclHyperplane ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 21) :=
  ((stdOrthonormalBasis ℝ mclHyperplane).reindex (finCongr finrank_mclHyperplane)).repr

private theorem mem_mclHyperplane_iff (z : EuclideanSpace ℝ (Fin 22)) :
    z ∈ mclHyperplane ↔ ⟪(mclBasePoint : EuclideanSpace ℝ (Fin 22)), z⟫ = 0 := by
  rw [mclHyperplane, Submodule.mem_orthogonal]
  refine ⟨fun h ↦ h _ (Submodule.subset_span rfl), fun h y hy ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩; rw [inner_smul_left, conj_trivial, h, mul_zero]

private theorem dot_s275Int_zero (a : Fin 24 → ℤ) :
    leechIntDot a (s275Int 0) = 4 * a 0 - 4 * a 2 := by
  have hs0 (k : Fin 24) : s275Int 0 k = if k = 0 then 4 else if k = 2 then -4 else 0 := by
    simp only [s275Int, Fin.val_zero, show (0 : ℕ) < 22 by decide, ↓reduceDIte,
      TauCeti.leechPairVector_apply, Units.val_one, Units.val_neg]; rfl
  have h (k : Fin 24) : a k * s275Int 0 k =
      (if k = 0 then 4 * a 0 else 0) + (if k = 2 then -4 * a 2 else 0) := by
    rw [hs0]; by_cases h0 : k = 0 <;> by_cases h2 : k = 2 <;> simp_all <;> ring
  simp only [leechIntDot_apply, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; ring

private def mcl162Finset : Finset (Fin 275) :=
  Finset.univ.filter fun i ↦ leechIntDot (s275Int i) (s275Int 0) = 16

private def mcl112Finset : Finset (Fin 275) :=
  Finset.univ.filter fun i ↦ leechIntDot (s275Int i) (s275Int 0) = 8

private theorem s275Int_dot_zero_cases :
    (∀ i : Fin 22, leechIntDot (s275Int ⟨i.val, by omega⟩) (s275Int 0) =
      if i = 0 then 32 else 16) ∧
    (∀ i : Fin 77, leechIntDot (s275Int ⟨i.val + 22, by omega⟩) (s275Int 0) =
      if mclOctad3 i 2 = 1 then 16 else 8) ∧
    (∀ i : Fin 176, leechIntDot (s275Int ⟨i.val + 99, by omega⟩) (s275Int 0) =
      if mclOctad2 i 2 = 0 then 16 else 8) := by
  have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [dot_s275Int_zero]
    simp only [s275Int, i.isLt, ↓reduceDIte, TauCeti.leechPairVector_apply, Units.val_one,
      Units.val_neg]
    by_cases hi : i = 0
    · subst hi; simp [show (⟨0 + 2, by omega⟩ : Fin 24) = 2 from rfl]
    · have hne : (2 : Fin 24) ≠ ⟨i.val + 2, by omega⟩ := fun h ↦ hi (Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))
      simp [hi, hne]
  · rw [dot_s275Int_zero]
    have hh := (octadCode_head (by omega) s100IdxList_length i).1
    have hidx : (⟨i.val + 22 - 22, by omega⟩ : Fin 77) = i := Fin.ext (by dsimp; omega)
    simp only [s275Int, show ¬(i.val + 22 < 22) by omega, show i.val + 22 < 99 by omega,
      ↓reduceDIte, hidx, Pi.neg_apply, TauCeti.leechOctadVector_apply, mask01,
      (by simpa using hh : mclOctad3 i 0 = 1), hz1]
    generalize mclOctad3 i 2 = x; fin_cases x <;> decide
  · rw [dot_s275Int_zero]
    have hh := (octadCode_head (by omega) octadIdxList_two_length i).1
    have hidx : (⟨i.val + 99 - 99, by omega⟩ : Fin 176) = i := Fin.ext (by dsimp; omega)
    simp only [s275Int, show ¬(i.val + 99 < 22) by omega, show ¬(i.val + 99 < 99) by omega,
      ↓reduceDIte, hidx, Pi.neg_apply, TauCeti.leechOddVector_apply,
      (by simpa using hh : mclOctad2 i 0 = 0)]
    generalize mclOctad2 i 2 = x; fin_cases x <;> decide

private theorem fin275_sum_split {M : Type*} [AddCommMonoid M] (f : Fin 275 → M) :
    ∑ i : Fin 275, f i =
      (∑ i : Fin 22, f ⟨i.val, by omega⟩) +
      (∑ i : Fin 77, f ⟨i.val + 22, by omega⟩) +
      (∑ i : Fin 176, f ⟨i.val + 99, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (by decide : 22 + 77 + 176 = 275)), Fin.sum_univ_add,
    Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ rfl)
    (Finset.sum_congr rfl fun i _ ↦ ?_)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  · congr 1; exact Fin.ext (by simp [Nat.add_comm])
  · congr 1; exact Fin.ext (by simp; omega)

private theorem mcl162Finset_card : mcl162Finset.card = 162 := by
  rw [mcl162Finset, Finset.card_filter, fin275_sum_split]
  have h1 : (∑ i : Fin 22, if leechIntDot (s275Int ⟨i.val, by omega⟩) (s275Int 0) = 16
      then 1 else 0) = 21 := by
    simp_rw [s275Int_dot_zero_cases.1]
    have hcongr : ∀ i : Fin 22, (if (if i = 0 then (32 : ℤ) else 16) = 16 then 1 else 0) =
        if i ≠ 0 then 1 else 0 := fun i ↦ by by_cases h : i = 0 <;> simp [h]
    simp_rw [hcongr, ← Finset.card_filter, show Finset.univ.filter (fun i : Fin 22 ↦ i ≠ 0) =
      Finset.univ.erase 0 by ext; simp]
    simp
  have h2 : (∑ i : Fin 77, if leechIntDot (s275Int ⟨i.val + 22, by omega⟩) (s275Int 0) = 16
      then 1 else 0) = 21 := by
    simp_rw [s275Int_dot_zero_cases.2.1]
    have hcongr : ∀ i : Fin 77, (if (if mclOctad3 i 2 = 1 then (16 : ℤ) else 8) = 16
        then 1 else 0) = if mclOctad3 i 2 = 1 then 1 else 0 := fun i ↦ by
      by_cases h : mclOctad3 i 2 = 1 <;> simp [h]
    simp_rw [hcongr, ← Finset.card_filter]; exact octad3_bit2_true_card
  have h3 : (∑ i : Fin 176, if leechIntDot (s275Int ⟨i.val + 99, by omega⟩) (s275Int 0) = 16
      then 1 else 0) = 120 := by
    simp_rw [s275Int_dot_zero_cases.2.2]
    have hcongr : ∀ i : Fin 176, (if (if mclOctad2 i 2 = 0 then (16 : ℤ) else 8) = 16
        then 1 else 0) = if mclOctad2 i 2 = 0 then 1 else 0 := fun i ↦ by
      by_cases h : mclOctad2 i 2 = 0 <;> simp [h]
    simp_rw [hcongr, ← Finset.card_filter]; exact octad2_bit2_false_card
  rw [h1, h2, h3]

private theorem mcl112Finset_card : mcl112Finset.card = 112 := by
  rw [mcl112Finset, Finset.card_filter, fin275_sum_split]
  have h1 : (∑ i : Fin 22, if leechIntDot (s275Int ⟨i.val, by omega⟩) (s275Int 0) = 8
      then 1 else 0) = 0 := by
    simp_rw [s275Int_dot_zero_cases.1]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases h : i = 0 <;> simp [h]
  have h2 : (∑ i : Fin 77, if leechIntDot (s275Int ⟨i.val + 22, by omega⟩) (s275Int 0) = 8
      then 1 else 0) = 56 := by
    simp_rw [s275Int_dot_zero_cases.2.1]
    have hcongr : ∀ i : Fin 77, (if (if mclOctad3 i 2 = 1 then (16 : ℤ) else 8) = 8
        then 1 else 0) = if mclOctad3 i 2 = 0 then 1 else 0 := fun i ↦ by
      generalize mclOctad3 i 2 = x; fin_cases x <;> decide
    simp_rw [hcongr, ← Finset.card_filter]; exact octad3_bit2_false_card
  have h3 : (∑ i : Fin 176, if leechIntDot (s275Int ⟨i.val + 99, by omega⟩) (s275Int 0) = 8
      then 1 else 0) = 56 := by
    simp_rw [s275Int_dot_zero_cases.2.2]
    have hcongr : ∀ i : Fin 176, (if (if mclOctad2 i 2 = 0 then (16 : ℤ) else 8) = 8
        then 1 else 0) = if mclOctad2 i 2 = 1 then 1 else 0 := fun i ↦ by
      generalize mclOctad2 i 2 = x; fin_cases x <;> decide
    simp_rw [hcongr, ← Finset.card_filter]; exact octad2_bit2_true_card
  rw [h1, h2, h3]

private def mcl162Idx : Fin 162 ↪o Fin 275 := mcl162Finset.orderEmbOfFin mcl162Finset_card
private def mcl112Idx : Fin 112 ↪o Fin 275 := mcl112Finset.orderEmbOfFin mcl112Finset_card

/-- The `162`-point hyperplane section `\omega_{162}^{x_0} \subset \overline{\omega}_{275}`
consisting of points with dot product `1/6` with `mclBasePoint`. -/
def mcl162Lift (i : Fin 162) : UnitSphere 21 := mcl275 (mcl162Idx i)

/-- The `112`-point hyperplane section `\omega_{112}^{x_0} \subset \overline{\omega}_{275}`
consisting of points with dot product `-1/4` with `mclBasePoint`. -/
def mcl112Lift (i : Fin 112) : UnitSphere 21 := mcl275 (mcl112Idx i)

/-- Every point of `mcl162Lift` forms dot product `1/6` with `mclBasePoint`. -/
theorem inner_mclBasePoint_mcl162Lift (i : Fin 162) :
    ⟪(mclBasePoint : EuclideanSpace ℝ (Fin 22)),
      (mcl162Lift i : EuclideanSpace ℝ (Fin 22))⟫ = (1 / 6 : ℝ) := by
  have hmem : mcl162Idx i ∈ mcl162Finset := Finset.orderEmbOfFin_mem _ _ i
  have hdot : leechIntDot (s275Int (mcl162Idx i)) (s275Int 0) = 16 := (Finset.mem_filter.mp hmem).2
  rw [mclBasePoint, mcl162Lift, mcl275_inner_eq, leechIntDot_comm, hdot]; norm_num

/-- Every point of `mcl112Lift` forms dot product `-1/4` with `mclBasePoint`. -/
theorem inner_mclBasePoint_mcl112Lift (i : Fin 112) :
    ⟪(mclBasePoint : EuclideanSpace ℝ (Fin 22)),
      (mcl112Lift i : EuclideanSpace ℝ (Fin 22))⟫ = -(1 / 4 : ℝ) := by
  have hmem : mcl112Idx i ∈ mcl112Finset := Finset.orderEmbOfFin_mem _ _ i
  have hdot : leechIntDot (s275Int (mcl112Idx i)) (s275Int 0) = 8 := (Finset.mem_filter.mp hmem).2
  rw [mclBasePoint, mcl112Lift, mcl275_inner_eq, leechIntDot_comm, hdot]; norm_num

private def mcl162ProjH (i : Fin 162) : EuclideanSpace ℝ (Fin 22) :=
  (mcl162Lift i : EuclideanSpace ℝ (Fin 22)) -
    (1 / 6 : ℝ) • (mclBasePoint : EuclideanSpace ℝ (Fin 22))

private def mcl112ProjH (i : Fin 112) : EuclideanSpace ℝ (Fin 22) :=
  (mcl112Lift i : EuclideanSpace ℝ (Fin 22)) +
    (1 / 4 : ℝ) • (mclBasePoint : EuclideanSpace ℝ (Fin 22))

private theorem inner_mcl162ProjH (i j : Fin 162) :
    ⟪mcl162ProjH i, mcl162ProjH j⟫ =
      ⟪(mcl162Lift i : EuclideanSpace ℝ (Fin 22)),
        (mcl162Lift j : EuclideanSpace ℝ (Fin 22))⟫ - 1 / 36 := by
  simp only [mcl162ProjH, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial,
    real_inner_comm (mclBasePoint : EuclideanSpace ℝ (Fin 22))
      (mcl162Lift i : EuclideanSpace ℝ (Fin 22)),
    inner_mclBasePoint_mcl162Lift, (sphere_inner_eq_one_iff mclBasePoint mclBasePoint).mpr rfl]
  ring

private theorem inner_mcl112ProjH (i j : Fin 112) :
    ⟪mcl112ProjH i, mcl112ProjH j⟫ =
      ⟪(mcl112Lift i : EuclideanSpace ℝ (Fin 22)),
        (mcl112Lift j : EuclideanSpace ℝ (Fin 22))⟫ - 1 / 16 := by
  simp only [mcl112ProjH, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial,
    real_inner_comm (mclBasePoint : EuclideanSpace ℝ (Fin 22))
      (mcl112Lift i : EuclideanSpace ℝ (Fin 22)),
    inner_mclBasePoint_mcl112Lift, (sphere_inner_eq_one_iff mclBasePoint mclBasePoint).mpr rfl]
  ring

private theorem inner_mcl162ProjH_mcl112ProjH (i : Fin 162) (j : Fin 112) :
    ⟪mcl162ProjH i, mcl112ProjH j⟫ =
      ⟪(mcl162Lift i : EuclideanSpace ℝ (Fin 22)),
        (mcl112Lift j : EuclideanSpace ℝ (Fin 22))⟫ + 1 / 24 := by
  simp only [mcl162ProjH, mcl112ProjH, inner_sub_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial,
    real_inner_comm (mclBasePoint : EuclideanSpace ℝ (Fin 22))
      (mcl162Lift i : EuclideanSpace ℝ (Fin 22)),
    inner_mclBasePoint_mcl162Lift, inner_mclBasePoint_mcl112Lift,
    (sphere_inner_eq_one_iff mclBasePoint mclBasePoint).mpr rfl]
  ring

/-- The `162`-point configuration `\overline{\omega}_{162}` realized on
`\widetilde{S}^{20} = S^{21} \cap H` (`main.tex` lines 567–568). -/
def mcl162OnH (i : Fin 162) : UnitSphere 21 :=
  ⟨(Real.sqrt (35 / 36 : ℝ))⁻¹ • mcl162ProjH i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show ‖mcl162ProjH i‖ = Real.sqrt (35 / 36 : ℝ) from by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_mcl162ProjH,
          (sphere_inner_eq_one_iff _ _).mpr rfl]; norm_num,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']⟩

/-- The `112`-point configuration `\overline{\omega}_{112}` realized on
`\widetilde{S}^{20} = S^{21} \cap H` (`main.tex` lines 567–568). -/
def mcl112OnH (i : Fin 112) : UnitSphere 21 :=
  ⟨(Real.sqrt (15 / 16 : ℝ))⁻¹ • mcl112ProjH i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show ‖mcl112ProjH i‖ = Real.sqrt (15 / 16 : ℝ) from by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_mcl112ProjH,
          (sphere_inner_eq_one_iff _ _).mpr rfl]; norm_num,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']⟩

/-- Every point of `mcl162OnH` lies in the orthogonal hyperplane `mclHyperplane`. -/
theorem mcl162OnH_mem_hyperplane (i : Fin 162) :
    (mcl162OnH i : EuclideanSpace ℝ (Fin 22)) ∈ mclHyperplane := by
  rw [mem_mclHyperplane_iff]
  simp only [mcl162OnH, mcl162ProjH, inner_smul_right, inner_sub_right,
    inner_mclBasePoint_mcl162Lift, (sphere_inner_eq_one_iff mclBasePoint mclBasePoint).mpr rfl]
  ring

/-- Every point of `mcl112OnH` lies in the orthogonal hyperplane `mclHyperplane`. -/
theorem mcl112OnH_mem_hyperplane (i : Fin 112) :
    (mcl112OnH i : EuclideanSpace ℝ (Fin 22)) ∈ mclHyperplane := by
  rw [mem_mclHyperplane_iff]
  simp only [mcl112OnH, mcl112ProjH, inner_smul_right, inner_add_right,
    inner_mclBasePoint_mcl112Lift, (sphere_inner_eq_one_iff mclBasePoint mclBasePoint).mpr rfl]
  ring

/-- **The `162`-point McLaughlin configuration** `\overline{\omega}_{162} \subset S^{20}`
transferred via `mclHyperplaneEquiv` (`main.tex` lines 567–570). -/
def mcl162 (i : Fin 162) : UnitSphere 20 :=
  ⟨mclHyperplaneEquiv ⟨mcl162OnH i, mcl162OnH_mem_hyperplane i⟩, by
    rw [mem_sphere_zero_iff_norm, mclHyperplaneEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp (mcl162OnH i).2⟩

/-- **The `112`-point McLaughlin configuration** `\overline{\omega}_{112} \subset S^{20}`
transferred via `mclHyperplaneEquiv` (`main.tex` lines 567–570). -/
def mcl112 (i : Fin 112) : UnitSphere 20 :=
  ⟨mclHyperplaneEquiv ⟨mcl112OnH i, mcl112OnH_mem_hyperplane i⟩, by
    rw [mem_sphere_zero_iff_norm, mclHyperplaneEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp (mcl112OnH i).2⟩

/-- Ambient coordinate expression for `mcl162` in terms of `mcl162OnH`. -/
theorem mcl162_coe (i : Fin 162) :
    (mcl162 i : EuclideanSpace ℝ (Fin 21)) =
      mclHyperplaneEquiv ⟨mcl162OnH i, mcl162OnH_mem_hyperplane i⟩ := by rfl

/-- Ambient coordinate expression for `mcl112` in terms of `mcl112OnH`. -/
theorem mcl112_coe (i : Fin 112) :
    (mcl112 i : EuclideanSpace ℝ (Fin 21)) =
      mclHyperplaneEquiv ⟨mcl112OnH i, mcl112OnH_mem_hyperplane i⟩ := by rfl

/-! ### 5. Centroids of `mcl162` and `mcl112` -/

private theorem sum_mclOctad3_bit2 (b2 : ZMod 2) (N c : ℕ)
    (hN : (Finset.univ.filter fun i : Fin 77 ↦ mclOctad3 i 2 = b2).card = N)
    (hc : ∀ k : Fin 24, 3 ≤ k.val →
      (Finset.univ.filter fun i : Fin 77 ↦ mclOctad3 i 2 = b2 ∧ mclOctad3 i k = 1).card = c)
    (k : Fin 24) :
    ∑ i : Fin 77,
        (if mclOctad3 i 2 = b2 then (-TauCeti.leechOctadVector (mclOctad3 i) mask01) k else 0) =
      if k = 0 ∨ k = 1 then 2 * (N : ℤ)
      else if k = 2 then -2 * (b2.val : ℤ) * (N : ℤ) else -2 * (c : ℤ) := by
  have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
  by_cases hk01 : k = 0 ∨ k = 1
  · have hv (i : Fin 77) : (-TauCeti.leechOctadVector (mclOctad3 i) mask01) k = 2 := by
      have hh := octadCode_head (by omega) s100IdxList_length i
      rcases hk01 with rfl | rfl
      · simp [TauCeti.leechOctadVector_apply, mask01, (by simpa using hh.1 : mclOctad3 i 0 = 1),
          hz1]
      · simp [TauCeti.leechOctadVector_apply, mask01, (by simpa using hh.2 : mclOctad3 i 1 = 1),
          hz1]
    simp only [hk01, ↓reduceIte]
    simp_rw [hv, ← Finset.sum_filter, Finset.sum_const, hN, nsmul_eq_mul]; ring
  · push Not at hk01; rcases hk01 with ⟨hk0, hk1⟩
    by_cases hk2 : k = 2
    · subst hk2
      have hv (i : Fin 77) : (if mclOctad3 i 2 = b2 then
          (-TauCeti.leechOctadVector (mclOctad3 i) mask01) 2 else 0) =
          if mclOctad3 i 2 = b2 then -2 * (b2.val : ℤ) else 0 := by
        split_ifs with h <;> simp [TauCeti.leechOctadVector_apply, mask01, h]
      simp only [show ¬((2 : Fin 24) = 0 ∨ (2 : Fin 24) = 1) by decide, ↓reduceIte]
      simp_rw [hv, ← Finset.sum_filter, Finset.sum_const, hN, nsmul_eq_mul]; ring
    · have hk3 : 3 ≤ k.val := by
        have := Fin.val_ne_of_ne hk0; have := Fin.val_ne_of_ne hk1
        have := Fin.val_ne_of_ne hk2; omega
      have hv (i : Fin 77) : (if mclOctad3 i 2 = b2 then
          (-TauCeti.leechOctadVector (mclOctad3 i) mask01) k else 0) =
          if mclOctad3 i 2 = b2 ∧ mclOctad3 i k = 1 then (-2 : ℤ) else 0 := by
        simp only [Pi.neg_apply, TauCeti.leechOctadVector_apply, mask01, hk0, hk1, or_self,
          ↓reduceIte, ZMod.val_zero]
        by_cases h2' : mclOctad3 i 2 = b2
        · simp only [h2', true_and]
          generalize mclOctad3 i k = x; fin_cases x <;> decide
        · simp [h2']
      simp only [hk0, hk1, hk2, or_self, ↓reduceIte]
      simp_rw [hv, ← Finset.sum_filter, Finset.sum_const, hc k hk3, nsmul_eq_mul]; ring

private theorem sum_mclOctad2_bit2 (b2 : ZMod 2) (N c : ℕ)
    (hN : (Finset.univ.filter fun i : Fin 176 ↦ mclOctad2 i 2 = b2).card = N)
    (hc : ∀ k : Fin 24, 3 ≤ k.val →
      (Finset.univ.filter fun i : Fin 176 ↦ mclOctad2 i 2 = b2 ∧ mclOctad2 i k = 1).card = c)
    (k : Fin 24) :
    ∑ i : Fin 176,
        (if mclOctad2 i 2 = b2 then (-TauCeti.leechOddVector (mclOctad2 i) 0) k else 0) =
      if k = 0 then 3 * (N : ℤ) else if k = 1 then (N : ℤ)
      else if k = 2 then (2 * (b2.val : ℤ) - 1) * (N : ℤ) else 2 * (c : ℤ) - (N : ℤ) := by
  have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
  by_cases hk0 : k = 0
  · subst hk0
    have hv (i : Fin 176) : (-TauCeti.leechOddVector (mclOctad2 i) 0) 0 = 3 := by
      have hh := (octadCode_head (by omega) octadIdxList_two_length i).1
      simp [TauCeti.leechOddVector_apply, (by simpa using hh : mclOctad2 i 0 = 0)]
    simp_rw [hv, ← Finset.sum_filter, Finset.sum_const, hN, nsmul_eq_mul]; simp; ring
  · by_cases hk1 : k = 1
    · subst hk1
      have hv (i : Fin 176) : (-TauCeti.leechOddVector (mclOctad2 i) 0) 1 = 1 := by
        have hh := (octadCode_head (by omega) octadIdxList_two_length i).2
        simp [TauCeti.leechOddVector_apply, (by simpa using hh : mclOctad2 i 1 = 1), hz1]
      simp_rw [hv, ← Finset.sum_filter, Finset.sum_const, hN, nsmul_eq_mul]; simp
    · by_cases hk2 : k = 2
      · subst hk2
        have hv (i : Fin 176) : (if mclOctad2 i 2 = b2 then
            (-TauCeti.leechOddVector (mclOctad2 i) 0) 2 else 0) =
            if mclOctad2 i 2 = b2 then 2 * (b2.val : ℤ) - 1 else 0 := by
          split_ifs with h <;> [simp [TauCeti.leechOddVector_apply, h]; rfl]
        simp only [show (2 : Fin 24) ≠ 0 by decide, show (2 : Fin 24) ≠ 1 by decide, ↓reduceIte]
        simp_rw [hv, ← Finset.sum_filter, Finset.sum_const, hN, nsmul_eq_mul]; ring
      · have hk3 : 3 ≤ k.val := by
          have := Fin.val_ne_of_ne hk0; have := Fin.val_ne_of_ne hk1
          have := Fin.val_ne_of_ne hk2; omega
        have hv (i : Fin 176) : (if mclOctad2 i 2 = b2 then
            (-TauCeti.leechOddVector (mclOctad2 i) 0) k else 0) =
            (if mclOctad2 i 2 = b2 ∧ mclOctad2 i k = 1 then (2 : ℤ) else 0) -
            (if mclOctad2 i 2 = b2 then (1 : ℤ) else 0) := by
          simp only [Pi.neg_apply, TauCeti.leechOddVector_apply, hk0, ↓reduceIte, one_mul]
          by_cases h2' : mclOctad2 i 2 = b2
          · simp only [h2', true_and, ↓reduceIte]
            generalize mclOctad2 i k = x; fin_cases x <;> decide
          · simp [h2']
        simp only [hk0, hk1, hk2, ↓reduceIte]
        simp_rw [hv, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
          hc k hk3, hN, nsmul_eq_mul]; ring

private theorem mcl162Finset_sum :
    ∑ i ∈ mcl162Finset, s275Int i = (54 : ℤ) • uMcl + (54 : ℤ) • vMcl + (27 : ℤ) • s275Int 0 := by
  ext k; rw [Finset.sum_apply]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i ∈ mcl162Finset, s275Int i k =
      ∑ i : Fin 275, if leechIntDot (s275Int i) (s275Int 0) = 16 then s275Int i k else 0 by
        rw [mcl162Finset, Finset.sum_filter], fin275_sum_split]
  have h1 : ∑ i : Fin 22, (if leechIntDot (s275Int ⟨i.val, by omega⟩) (s275Int 0) = 16
      then s275Int ⟨i.val, by omega⟩ k else 0) =
      if k = 0 then 84 else if k = 1 ∨ k = 2 then 0 else -4 := by
    simp_rw [s275Int_dot_zero_cases.1]
    have ht (i : Fin 22) : (if (if i = 0 then (32 : ℤ) else 16) = 16
        then s275Int ⟨i.val, by omega⟩ k else 0) =
        if i = 0 then 0 else TauCeti.leechPairVector 0 ⟨i.val + 2, by omega⟩ 1 (-1) k := by
      by_cases hi : i = 0 <;> simp [hi, s275Int, i.isLt]
    simp_rw [ht]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [TauCeti.leechPairVector_apply, ↓reduceIte, Units.val_one, mul_one,
        show ∀ i : Fin 22, (if i = 0 then (0 : ℤ) else 4) = if i ≠ 0 then 4 else 0 from
          fun i ↦ by by_cases h : i = 0 <;> simp [h],
        ← Finset.sum_filter, show Finset.univ.filter (fun i : Fin 22 ↦ i ≠ 0) =
          Finset.univ.erase 0 by ext; simp, Finset.sum_const]
      simp
    · by_cases hk1 : k = 1
      · subst hk1; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = 0
        · simp [hi]
        · have hne : (1 : Fin 24) ≠ ⟨i.val + 2, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hi, TauCeti.leechPairVector_apply, hne]
      · by_cases hk2 : k = 2
        · subst hk2; refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i = 0
          · simp [hi]
          · have hne : (2 : Fin 24) ≠ ⟨i.val + 2, by omega⟩ := fun h ↦ hi (Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))
            simp [hi, TauCeti.leechPairVector_apply, hne]
        · have hk3 : 3 ≤ k.val := by
            have := Fin.val_ne_of_ne hk0; have := Fin.val_ne_of_ne hk1
            have := Fin.val_ne_of_ne hk2; omega
          simp only [hk0, hk1, hk2, or_self, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨k.val - 2, by omega⟩]
          · have hi0 : (⟨k.val - 2, by omega⟩ : Fin 22) ≠ 0 := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have heq : (⟨(⟨k.val - 2, by omega⟩ : Fin 22).val + 2, by omega⟩ : Fin 24) = k :=
              Fin.ext (by dsimp; omega)
            simp [hi0, TauCeti.leechPairVector_apply, hk0, heq]
          · intro b _ hb
            by_cases hb0 : b = 0
            · simp [hb0]
            · have hne : k ≠ ⟨b.val + 2, by omega⟩ := fun h ↦ hb (Fin.ext (by
                have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega))
              simp [hb0, TauCeti.leechPairVector_apply, hk0, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ i : Fin 77, (if leechIntDot (s275Int ⟨i.val + 22, by omega⟩) (s275Int 0) = 16
      then s275Int ⟨i.val + 22, by omega⟩ k else 0) =
      if k = 0 ∨ k = 1 then 42 else if k = 2 then -42 else -10 := by
    simp_rw [s275Int_dot_zero_cases.2.1]
    have ht (i : Fin 77) : (if (if mclOctad3 i 2 = 1 then (16 : ℤ) else 8) = 16
        then s275Int ⟨i.val + 22, by omega⟩ k else 0) =
        if mclOctad3 i 2 = 1 then (-TauCeti.leechOctadVector (mclOctad3 i) mask01) k else 0 := by
      by_cases h : mclOctad3 i 2 = 1 <;>
        simp [h, s275Int, show ¬(i.val + 22 < 22) by omega, show i.val + 22 < 99 by omega]
    simp_rw [ht, sum_mclOctad3_bit2 1 21 5 octad3_bit2_true_card octad3_bit2_true_coord_card k]
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    rw [hz1]; norm_num
  have h3 : ∑ i : Fin 176, (if leechIntDot (s275Int ⟨i.val + 99, by omega⟩) (s275Int 0) = 16
      then s275Int ⟨i.val + 99, by omega⟩ k else 0) =
      if k = 0 then 360 else if k = 1 then 120 else if k = 2 then -120 else -40 := by
    simp_rw [s275Int_dot_zero_cases.2.2]
    have ht (i : Fin 176) : (if (if mclOctad2 i 2 = 0 then (16 : ℤ) else 8) = 16
        then s275Int ⟨i.val + 99, by omega⟩ k else 0) =
        if mclOctad2 i 2 = 0 then (-TauCeti.leechOddVector (mclOctad2 i) 0) k else 0 := by
      by_cases h : mclOctad2 i 2 = 0 <;>
        simp [h, s275Int, show ¬(i.val + 99 < 22) by omega, show ¬(i.val + 99 < 99) by omega]
    simp_rw [ht, sum_mclOctad2_bit2 0 120 40 octad2_bit2_false_card octad2_bit2_false_coord_card k]
    simp only [ZMod.val_zero]; norm_num
  rw [h1, h2, h3]
  have hs0 : s275Int 0 k = if k = 0 then 4 else if k = 2 then -4 else 0 := by
    simp only [s275Int, show (0 : Fin 275).val < 22 by decide, ↓reduceDIte,
      TauCeti.leechPairVector_apply, Units.val_one, Units.val_neg]; rfl
  rw [hs0]; simp only [uMcl, vMcl, Pi.neg_apply, TauCeti.leechPairVector_apply,
    TauCeti.leechOddVector_apply, Pi.zero_apply, ZMod.val_zero, mul_one, Units.val_one]
  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> simp_all

private theorem mcl112Finset_sum :
    ∑ i ∈ mcl112Finset, s275Int i = (56 : ℤ) • uMcl + (56 : ℤ) • vMcl + (-28 : ℤ) • s275Int 0 := by
  ext k; rw [Finset.sum_apply]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i ∈ mcl112Finset, s275Int i k =
      ∑ i : Fin 275, if leechIntDot (s275Int i) (s275Int 0) = 8 then s275Int i k else 0 by
        rw [mcl112Finset, Finset.sum_filter], fin275_sum_split]
  have h1 : ∑ i : Fin 22, (if leechIntDot (s275Int ⟨i.val, by omega⟩) (s275Int 0) = 8
      then s275Int ⟨i.val, by omega⟩ k else 0) = 0 := by
    simp_rw [s275Int_dot_zero_cases.1]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases h : i = 0 <;> simp [h]
  have h2 : ∑ i : Fin 77, (if leechIntDot (s275Int ⟨i.val + 22, by omega⟩) (s275Int 0) = 8
      then s275Int ⟨i.val + 22, by omega⟩ k else 0) =
      if k = 0 ∨ k = 1 then 112 else if k = 2 then 0 else -32 := by
    simp_rw [s275Int_dot_zero_cases.2.1]
    have ht (i : Fin 77) : (if (if mclOctad3 i 2 = 1 then (16 : ℤ) else 8) = 8
        then s275Int ⟨i.val + 22, by omega⟩ k else 0) =
        if mclOctad3 i 2 = 0 then (-TauCeti.leechOctadVector (mclOctad3 i) mask01) k else 0 := by
      have h01 : mclOctad3 i 2 = 0 ∨ mclOctad3 i 2 = 1 := by
        generalize mclOctad3 i 2 = x; fin_cases x <;> [left; right] <;> rfl
      rcases h01 with h | h <;>
        simp [h, s275Int, show ¬(i.val + 22 < 22) by omega, show i.val + 22 < 99 by omega]
    simp_rw [ht, sum_mclOctad3_bit2 0 56 16 octad3_bit2_false_card octad3_bit2_false_coord_card k]
    simp only [ZMod.val_zero]; norm_num
  have h3 : ∑ i : Fin 176, (if leechIntDot (s275Int ⟨i.val + 99, by omega⟩) (s275Int 0) = 8
      then s275Int ⟨i.val + 99, by omega⟩ k else 0) =
      if k = 0 then 168 else if k = 1 then 56 else if k = 2 then 56 else -24 := by
    simp_rw [s275Int_dot_zero_cases.2.2]
    have ht (i : Fin 176) : (if (if mclOctad2 i 2 = 0 then (16 : ℤ) else 8) = 8
        then s275Int ⟨i.val + 99, by omega⟩ k else 0) =
        if mclOctad2 i 2 = 1 then (-TauCeti.leechOddVector (mclOctad2 i) 0) k else 0 := by
      have h01 : mclOctad2 i 2 = 0 ∨ mclOctad2 i 2 = 1 := by
        generalize mclOctad2 i 2 = x; fin_cases x <;> [left; right] <;> rfl
      rcases h01 with h | h <;>
        simp [h, s275Int, show ¬(i.val + 99 < 22) by omega, show ¬(i.val + 99 < 99) by omega]
    simp_rw [ht, sum_mclOctad2_bit2 1 56 16 octad2_bit2_true_card octad2_bit2_true_coord_card k]
    have hz1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    rw [hz1]; norm_num
  rw [h1, h2, h3]
  have hs0 : s275Int 0 k = if k = 0 then 4 else if k = 2 then -4 else 0 := by
    simp only [s275Int, show (0 : Fin 275).val < 22 by decide, ↓reduceDIte,
      TauCeti.leechPairVector_apply, Units.val_one, Units.val_neg]; rfl
  rw [hs0]; simp only [uMcl, vMcl, Pi.neg_apply, TauCeti.leechPairVector_apply,
    TauCeti.leechOddVector_apply, Pi.zero_apply, ZMod.val_zero, mul_one, Units.val_one]
  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> simp_all

private theorem sum_intVecToEuclidean_finset {S : Finset (Fin 275)} {a b c : ℤ}
    (hsum : ∑ i ∈ S, s275Int i = a • uMcl + b • vMcl + c • s275Int 0) :
    ∑ i ∈ S, intVecToEuclidean (s275Int i) =
      (a : ℝ) • uMclR + (b : ℝ) • vMclR + (c : ℝ) • intVecToEuclidean (s275Int 0) := by
  ext k; have hk := congrFun hsum k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
  rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (∑ i ∈ S, intVecToEuclidean (s275Int i)) =
      WithLp.toLp 2 (∑ i ∈ S, fun j ↦ (s275Int i j : ℝ)) from by
        rw [WithLp.toLp_sum]; rfl, PiLp.toLp_apply, Finset.sum_apply]
  simp only [intVecToEuclidean_apply]; exact_mod_cast hk

private theorem mcl162Lift_sum :
    ∑ i : Fin 162, (mcl162Lift i : EuclideanSpace ℝ (Fin 22)) =
      (27 : ℝ) • (mclBasePoint : EuclideanSpace ℝ (Fin 22)) := by
  have himg : Finset.univ.image (fun i : Fin 162 ↦ mcl162Idx i) = mcl162Finset := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← Set.mem_range, show Set.range (mcl162Idx : Fin 162 → Fin 275) = (mcl162Finset : Set _)
      from Finset.range_orderEmbOfFin mcl162Finset mcl162Finset_card, Finset.mem_coe]
  have hreidx : ∑ i : Fin 162, mcl275ProjVec (mcl162Idx i) =
      ∑ i ∈ mcl162Finset, mcl275ProjVec i := by
    rw [← Finset.sum_image (f := mcl275ProjVec) (g := fun i : Fin 162 ↦ mcl162Idx i)
      (fun _ _ _ _ h ↦ mcl162Idx.injective h), himg]
  have hproj : ∑ i : Fin 162, mcl275ProjVec (mcl162Idx i) = (27 : ℝ) • mcl275ProjVec 0 := by
    rw [hreidx]; simp only [mcl275ProjVec, Finset.sum_sub_distrib, Finset.sum_const,
      mcl162Finset_card, sum_intVecToEuclidean_finset mcl162Finset_sum]; push_cast; module
  have hsub : (∑ i : Fin 162, (⟨mcl275ProjVec (mcl162Idx i),
      mcl275ProjVec_mem_orth _⟩ : mclSubspaceᗮ)) =
      (27 : ℝ) • (⟨mcl275ProjVec 0, mcl275ProjVec_mem_orth 0⟩ : mclSubspaceᗮ) :=
    Subtype.ext (by rw [Submodule.coe_sum, SetLike.val_smul]; exact hproj)
  rw [show (∑ i : Fin 162, (mcl162Lift i : EuclideanSpace ℝ (Fin 22))) =
      (Real.sqrt (96 / 5 : ℝ))⁻¹ • mclEquiv (∑ i : Fin 162,
        ⟨mcl275ProjVec (mcl162Idx i), mcl275ProjVec_mem_orth _⟩) from by
        rw [map_sum, Finset.smul_sum]; rfl, hsub, map_smul, smul_comm]; rfl

private theorem mcl112Lift_sum :
    ∑ i : Fin 112, (mcl112Lift i : EuclideanSpace ℝ (Fin 22)) =
      (-28 : ℝ) • (mclBasePoint : EuclideanSpace ℝ (Fin 22)) := by
  have himg : Finset.univ.image (fun i : Fin 112 ↦ mcl112Idx i) = mcl112Finset := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← Set.mem_range, show Set.range (mcl112Idx : Fin 112 → Fin 275) = (mcl112Finset : Set _)
      from Finset.range_orderEmbOfFin mcl112Finset mcl112Finset_card, Finset.mem_coe]
  have hreidx : ∑ i : Fin 112, mcl275ProjVec (mcl112Idx i) =
      ∑ i ∈ mcl112Finset, mcl275ProjVec i := by
    rw [← Finset.sum_image (f := mcl275ProjVec) (g := fun i : Fin 112 ↦ mcl112Idx i)
      (fun _ _ _ _ h ↦ mcl112Idx.injective h), himg]
  have hproj : ∑ i : Fin 112, mcl275ProjVec (mcl112Idx i) = (-28 : ℝ) • mcl275ProjVec 0 := by
    rw [hreidx]; simp only [mcl275ProjVec, Finset.sum_sub_distrib, Finset.sum_const,
      mcl112Finset_card, sum_intVecToEuclidean_finset mcl112Finset_sum]; push_cast; module
  have hsub : (∑ i : Fin 112, (⟨mcl275ProjVec (mcl112Idx i),
      mcl275ProjVec_mem_orth _⟩ : mclSubspaceᗮ)) =
      (-28 : ℝ) • (⟨mcl275ProjVec 0, mcl275ProjVec_mem_orth 0⟩ : mclSubspaceᗮ) :=
    Subtype.ext (by rw [Submodule.coe_sum, SetLike.val_smul]; exact hproj)
  rw [show (∑ i : Fin 112, (mcl112Lift i : EuclideanSpace ℝ (Fin 22))) =
      (Real.sqrt (96 / 5 : ℝ))⁻¹ • mclEquiv (∑ i : Fin 112,
        ⟨mcl275ProjVec (mcl112Idx i), mcl275ProjVec_mem_orth _⟩) from by
        rw [map_sum, Finset.smul_sum]; rfl, hsub, map_smul, smul_comm]; rfl

/-- The centroid of `mcl162` is the origin. -/
theorem mcl162_sum_eq_zero : ∑ i : Fin 162, (mcl162 i : EuclideanSpace ℝ (Fin 21)) = 0 := by
  have hproj : ∑ i : Fin 162, mcl162ProjH i = 0 := by
    simp only [mcl162ProjH, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, mcl162Lift_sum]; module
  have honH : ∑ i : Fin 162, (mcl162OnH i : EuclideanSpace ℝ (Fin 22)) = 0 := by
    change ∑ i : Fin 162, (Real.sqrt (35 / 36 : ℝ))⁻¹ • mcl162ProjH i = 0
    rw [← Finset.smul_sum, hproj, smul_zero]
  have hsub : (∑ i : Fin 162,
      (⟨mcl162OnH i, mcl162OnH_mem_hyperplane i⟩ : mclHyperplane)) = 0 :=
    Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact honH)
  rw [show (∑ i : Fin 162, (mcl162 i : EuclideanSpace ℝ (Fin 21))) =
      mclHyperplaneEquiv (∑ i : Fin 162, ⟨mcl162OnH i, mcl162OnH_mem_hyperplane i⟩) from by
        rw [map_sum]; rfl, hsub, map_zero]

/-- The centroid of `mcl112` is the origin. -/
theorem mcl112_sum_eq_zero : ∑ i : Fin 112, (mcl112 i : EuclideanSpace ℝ (Fin 21)) = 0 := by
  have hproj : ∑ i : Fin 112, mcl112ProjH i = 0 := by
    simp only [mcl112ProjH, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, mcl112Lift_sum]; module
  have honH : ∑ i : Fin 112, (mcl112OnH i : EuclideanSpace ℝ (Fin 22)) = 0 := by
    change ∑ i : Fin 112, (Real.sqrt (15 / 16 : ℝ))⁻¹ • mcl112ProjH i = 0
    rw [← Finset.smul_sum, hproj, smul_zero]
  have hsub : (∑ i : Fin 112,
      (⟨mcl112OnH i, mcl112OnH_mem_hyperplane i⟩ : mclHyperplane)) = 0 :=
    Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact honH)
  rw [show (∑ i : Fin 112, (mcl112 i : EuclideanSpace ℝ (Fin 21))) =
      mclHyperplaneEquiv (∑ i : Fin 112, ⟨mcl112OnH i, mcl112OnH_mem_hyperplane i⟩) from by
        rw [map_sum]; rfl, hsub, map_zero]

/-! ### 6. Main Properties of `mcl162` and `mcl112` on `S^{20}` -/

/-- Distinct points of `mcl162` form only dot products `-2/7` and `1/7`. -/
theorem mcl162_inner_mem {i j : Fin 162} (hij : i ≠ j) :
    ⟪(mcl162 i : EuclideanSpace ℝ (Fin 21)), (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ ∈
      ({-(2 / 7 : ℝ), (1 / 7 : ℝ)} : Set ℝ) := by
  have heq : ⟪(mcl162 i : EuclideanSpace ℝ (Fin 21)), (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ =
      (⟪(mcl162Lift i : EuclideanSpace ℝ (Fin 22)),
        (mcl162Lift j : EuclideanSpace ℝ (Fin 22))⟫ - 1 / 36) / (35 / 36) := by
    simp only [mcl162, mclHyperplaneEquiv.inner_map_map, Submodule.coe_inner, mcl162OnH,
      inner_smul_left, inner_smul_right, conj_trivial, inner_mcl162ProjH]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring
  have hdot := mcl275_inner_mem (fun h ↦ hij (mcl162Idx.injective h))
  rw [heq]; rcases hdot with h | h <;> rw [mcl162Lift, mcl162Lift, h] <;> [left; right] <;> norm_num

/-- `mcl162` is injective (`162` distinct points on `S^{20}`). -/
theorem mcl162_injective : Function.Injective mcl162 := fun i j hij ↦ by
  by_contra hne; have h1 := (sphere_inner_eq_one_iff (mcl162 i) (mcl162 j)).mpr hij
  rcases mcl162_inner_mem hne with h | h <;> simp at h <;> linarith

/-- `mcl162` contains no antipodal pair. -/
theorem mcl162_no_antipodal (i j : Fin 162) : mcl162 i ≠ -mcl162 j := fun hneg ↦ by
  have hne : i ≠ j := by
    rintro rfl; have h1 := (sphere_inner_eq_one_iff (mcl162 i) (mcl162 i)).mpr rfl
    have h2 := (sphere_inner_eq_neg_one_iff (mcl162 i) (mcl162 i)).mpr hneg; linarith
  have h1 := (sphere_inner_eq_neg_one_iff (mcl162 i) (mcl162 j)).mpr hneg
  rcases mcl162_inner_mem hne with h | h <;> simp at h <;> linarith

private theorem mcl162_sum_eval_eq (i₀ : Fin 162) (f : ℝ → ℝ) :
    let s1 := Finset.univ.filter fun j : Fin 162 ↦
      ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)), (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ =
        (1 / 7 : ℝ)
    let s2 := Finset.univ.filter fun j : Fin 162 ↦
      ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)), (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ =
        -(2 / 7 : ℝ)
    s1.card + s2.card = 161 ∧
    ∑ j : Fin 162, f ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)),
      (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ =
      f 1 + (s1.card : ℝ) * f (1 / 7 : ℝ) + (s2.card : ℝ) * f (-(2 / 7 : ℝ)) := by
  intro s1 s2
  have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
  have hunion : s1 ∪ s2 = Finset.univ.erase i₀ := by
    ext j; simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    refine ⟨?_, fun ⟨hne, _⟩ ↦
      (mcl162_inner_mem hne.symm).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)⟩
    rintro (h | h) <;> refine ⟨fun heq ↦ ?_, trivial⟩ <;> subst heq <;>
      rw [(sphere_inner_eq_one_iff _ _).mpr rfl] at h <;> norm_num at h
  refine ⟨by rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin], ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), (sphere_inner_eq_one_iff _ _).mpr rfl,
    ← hunion, Finset.sum_union hdisj, ← add_assoc,
    Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
    Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]

/-- For every point `mcl162 i₀`, `105` points have dot `1/7` and `56` points have dot `-2/7`. -/
theorem mcl162_inner_multiplicities (i₀ : Fin 162) :
    (Finset.univ.filter fun j : Fin 162 ↦ ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)),
      (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ = (1 / 7 : ℝ)).card = 105 ∧
    (Finset.univ.filter fun j : Fin 162 ↦ ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)),
      (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ = -(2 / 7 : ℝ)).card = 56 := by
  obtain ⟨hcard_sum, hsum⟩ := mcl162_sum_eval_eq i₀ id
  have hdot0 : ∑ j : Fin 162,
      ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)), (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ = 0 := by
    rw [← inner_sum, mcl162_sum_eq_zero, inner_zero_right]
  dsimp only [id_eq] at hsum; rw [hdot0] at hsum
  set k1 := (Finset.univ.filter fun j : Fin 162 ↦ ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)),
    (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ = (1 / 7 : ℝ)).card
  set k2 := (Finset.univ.filter fun j : Fin 162 ↦ ⟪(mcl162 i₀ : EuclideanSpace ℝ (Fin 21)),
    (mcl162 j : EuclideanSpace ℝ (Fin 21))⟫ = -(2 / 7 : ℝ)).card
  have hcard_r : (k1 : ℝ) + (k2 : ℝ) = 161 := by exact_mod_cast hcard_sum
  exact ⟨by exact_mod_cast (by linarith : (k1 : ℝ) = 105),
    by exact_mod_cast (by linarith : (k2 : ℝ) = 56)⟩

/-- `mcl162` is a spherical `3`-design on `S^{20}`. -/
theorem mcl162_isSphericalDesign : IsSphericalDesign 20 3 mcl162 := by
  rw [theorem_cd_i_iff_ii (by omega) (by omega) mcl162]
  intro k hk; rw [Set.mem_Icc] at hk; rw [mem_indexSet_iff]
  refine ⟨hk.1, Finset.sum_eq_zero fun i₀ _ ↦ ?_⟩
  obtain ⟨_, hsum⟩ := mcl162_sum_eval_eq i₀ (sphericalGegenbauerPoly ℝ 21 k).eval
  rw [hsum, (mcl162_inner_multiplicities i₀).1, (mcl162_inner_multiplicities i₀).2]
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · simp only [sphericalGegenbauerPoly_one, eval_X]; norm_num
  · rw [sphericalGegenbauerPoly_two]; simp; norm_num
  · rw [sphericalGegenbauerPoly_add_two ℝ 21 1, sphericalGegenbauerPoly_two,
      sphericalGegenbauerPoly_one]; simp; norm_num

/-- Distinct points of `mcl112` form only dot products `-1/3` and `1/9`. -/
theorem mcl112_inner_mem {i j : Fin 112} (hij : i ≠ j) :
    ⟪(mcl112 i : EuclideanSpace ℝ (Fin 21)), (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ ∈
      ({-(1 / 3 : ℝ), (1 / 9 : ℝ)} : Set ℝ) := by
  have heq : ⟪(mcl112 i : EuclideanSpace ℝ (Fin 21)), (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ =
      (⟪(mcl112Lift i : EuclideanSpace ℝ (Fin 22)),
        (mcl112Lift j : EuclideanSpace ℝ (Fin 22))⟫ - 1 / 16) / (15 / 16) := by
    simp only [mcl112, mclHyperplaneEquiv.inner_map_map, Submodule.coe_inner, mcl112OnH,
      inner_smul_left, inner_smul_right, conj_trivial, inner_mcl112ProjH]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring
  have hdot := mcl275_inner_mem (fun h ↦ hij (mcl112Idx.injective h))
  rw [heq]; rcases hdot with h | h <;> rw [mcl112Lift, mcl112Lift, h] <;> [left; right] <;> norm_num

/-- `mcl112` is injective (`112` distinct points on `S^{20}`). -/
theorem mcl112_injective : Function.Injective mcl112 := fun i j hij ↦ by
  by_contra hne; have h1 := (sphere_inner_eq_one_iff (mcl112 i) (mcl112 j)).mpr hij
  rcases mcl112_inner_mem hne with h | h <;> simp at h <;> linarith

/-- `mcl112` contains no antipodal pair. -/
theorem mcl112_no_antipodal (i j : Fin 112) : mcl112 i ≠ -mcl112 j := fun hneg ↦ by
  have hne : i ≠ j := by
    rintro rfl; have h1 := (sphere_inner_eq_one_iff (mcl112 i) (mcl112 i)).mpr rfl
    have h2 := (sphere_inner_eq_neg_one_iff (mcl112 i) (mcl112 i)).mpr hneg; linarith
  have h1 := (sphere_inner_eq_neg_one_iff (mcl112 i) (mcl112 j)).mpr hneg
  rcases mcl112_inner_mem hne with h | h <;> simp at h <;> linarith

private theorem mcl112_sum_eval_eq (i₀ : Fin 112) (f : ℝ → ℝ) :
    let s1 := Finset.univ.filter fun j : Fin 112 ↦
      ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)), (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ =
        (1 / 9 : ℝ)
    let s2 := Finset.univ.filter fun j : Fin 112 ↦
      ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)), (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ =
        -(1 / 3 : ℝ)
    s1.card + s2.card = 111 ∧
    ∑ j : Fin 112, f ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)),
      (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ =
      f 1 + (s1.card : ℝ) * f (1 / 9 : ℝ) + (s2.card : ℝ) * f (-(1 / 3 : ℝ)) := by
  intro s1 s2
  have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
  have hunion : s1 ∪ s2 = Finset.univ.erase i₀ := by
    ext j; simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    refine ⟨?_, fun ⟨hne, _⟩ ↦
      (mcl112_inner_mem hne.symm).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)⟩
    rintro (h | h) <;> refine ⟨fun heq ↦ ?_, trivial⟩ <;> subst heq <;>
      rw [(sphere_inner_eq_one_iff _ _).mpr rfl] at h <;> norm_num at h
  refine ⟨by rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin], ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), (sphere_inner_eq_one_iff _ _).mpr rfl,
    ← hunion, Finset.sum_union hdisj, ← add_assoc,
    Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
    Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]

/-- For every point `mcl112 i₀`, `81` points have dot `1/9` and `30` points have dot `-1/3`. -/
theorem mcl112_inner_multiplicities (i₀ : Fin 112) :
    (Finset.univ.filter fun j : Fin 112 ↦ ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)),
      (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ = (1 / 9 : ℝ)).card = 81 ∧
    (Finset.univ.filter fun j : Fin 112 ↦ ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)),
      (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ = -(1 / 3 : ℝ)).card = 30 := by
  obtain ⟨hcard_sum, hsum⟩ := mcl112_sum_eval_eq i₀ id
  have hdot0 : ∑ j : Fin 112,
      ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)), (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ = 0 := by
    rw [← inner_sum, mcl112_sum_eq_zero, inner_zero_right]
  dsimp only [id_eq] at hsum; rw [hdot0] at hsum
  set k1 := (Finset.univ.filter fun j : Fin 112 ↦ ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)),
    (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ = (1 / 9 : ℝ)).card
  set k2 := (Finset.univ.filter fun j : Fin 112 ↦ ⟪(mcl112 i₀ : EuclideanSpace ℝ (Fin 21)),
    (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ = -(1 / 3 : ℝ)).card
  have hcard_r : (k1 : ℝ) + (k2 : ℝ) = 111 := by exact_mod_cast hcard_sum
  exact ⟨by exact_mod_cast (by linarith : (k1 : ℝ) = 81),
    by exact_mod_cast (by linarith : (k2 : ℝ) = 30)⟩

/-- `mcl112` is a spherical `3`-design on `S^{20}`. -/
theorem mcl112_isSphericalDesign : IsSphericalDesign 20 3 mcl112 := by
  rw [theorem_cd_i_iff_ii (by omega) (by omega) mcl112]
  intro k hk; rw [Set.mem_Icc] at hk; rw [mem_indexSet_iff]
  refine ⟨hk.1, Finset.sum_eq_zero fun i₀ _ ↦ ?_⟩
  obtain ⟨_, hsum⟩ := mcl112_sum_eval_eq i₀ (sphericalGegenbauerPoly ℝ 21 k).eval
  rw [hsum, (mcl112_inner_multiplicities i₀).1, (mcl112_inner_multiplicities i₀).2]
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · simp only [sphericalGegenbauerPoly_one, eval_X]; norm_num
  · rw [sphericalGegenbauerPoly_two]; simp; norm_num
  · rw [sphericalGegenbauerPoly_add_two ℝ 21 1, sphericalGegenbauerPoly_two,
      sphericalGegenbauerPoly_one]; simp; norm_num

/-- Every point of `mcl162` and every point of `mcl112` form dot product `-1/√21` or `1/√21`. -/
theorem mcl162_mcl112_inner_mem (i : Fin 162) (j : Fin 112) :
    ⟪(mcl162 i : EuclideanSpace ℝ (Fin 21)), (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ ∈
      ({-(1 / Real.sqrt 21), 1 / Real.sqrt 21} : Set ℝ) := by
  have hprod : Real.sqrt (35 / 36 : ℝ) * Real.sqrt (15 / 16 : ℝ) =
      (5 / 24 : ℝ) * Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num),
      show (35 / 36 : ℝ) * (15 / 16) = (5 / 24 : ℝ) ^ 2 * 21 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have heq : ⟪(mcl162 i : EuclideanSpace ℝ (Fin 21)), (mcl112 j : EuclideanSpace ℝ (Fin 21))⟫ =
      (⟪(mcl162Lift i : EuclideanSpace ℝ (Fin 22)),
        (mcl112Lift j : EuclideanSpace ℝ (Fin 22))⟫ + 1 / 24) / ((5 / 24 : ℝ) * Real.sqrt 21) := by
    simp only [mcl162, mcl112, mclHyperplaneEquiv.inner_map_map, Submodule.coe_inner,
      mcl162OnH, mcl112OnH, inner_smul_left, inner_smul_right, conj_trivial,
      inner_mcl162ProjH_mcl112ProjH]
    rw [← mul_assoc, ← mul_inv, mul_comm (Real.sqrt (15 / 16)), hprod]; ring
  have hne : mcl162Idx i ≠ mcl112Idx j := by
    intro h
    have h1 : leechIntDot (s275Int (mcl162Idx i)) (s275Int 0) = 16 :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem mcl162Finset mcl162Finset_card i)).2
    have h2 : leechIntDot (s275Int (mcl112Idx j)) (s275Int 0) = 8 :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem mcl112Finset mcl112Finset_card j)).2
    rw [h] at h1; omega
  have hdot := mcl275_inner_mem hne
  have hsq : Real.sqrt 21 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [heq]; rcases hdot with h | h <;> rw [mcl162Lift, mcl112Lift, h]
  · left; rw [one_div]; field_simp [hsq]; ring
  · right; simp only [Set.mem_singleton_iff]; rw [one_div]; field_simp [hsq]; ring

/-- `mcl112` lies inside the `2`-dual `dualConfig 2 mcl162`. -/
theorem mcl112_subset_dualConfig_mcl162 : Set.range mcl112 ⊆ dualConfig 2 mcl162 := by
  rintro _ ⟨j, rfl⟩; rw [mem_dualConfig_iff]
  have hsub : dotSet mcl162 (mcl112 j) ⊆ ({-(1 / Real.sqrt 21), 1 / Real.sqrt 21} : Set ℝ) :=
    fun _ ht ↦ by
      rcases (mem_dotSet_iff _ _ _).mp ht with ⟨i, rfl⟩
      rw [real_inner_comm]; exact mcl162_mcl112_inner_mem i j
  calc (dotSet mcl162 (mcl112 j)).encard
      ≤ ({-(1 / Real.sqrt 21), 1 / Real.sqrt 21} : Set ℝ).encard := Set.encard_le_encard hsub
    _ ≤ ({1 / Real.sqrt 21} : Set ℝ).encard + 1 := Set.encard_insert_le _ _
    _ = 2 := by rw [Set.encard_singleton]; norm_num

/-- `mcl162` lies inside the `2`-dual `dualConfig 2 mcl112`. -/
theorem mcl162_subset_dualConfig_mcl112 : Set.range mcl162 ⊆ dualConfig 2 mcl112 := by
  rintro _ ⟨i, rfl⟩; rw [mem_dualConfig_iff]
  have hsub : dotSet mcl112 (mcl162 i) ⊆ ({-(1 / Real.sqrt 21), 1 / Real.sqrt 21} : Set ℝ) :=
    fun _ ht ↦ by
      rcases (mem_dotSet_iff _ _ _).mp ht with ⟨j, rfl⟩
      exact mcl162_mcl112_inner_mem i j
  calc (dotSet mcl112 (mcl162 i)).encard
      ≤ ({-(1 / Real.sqrt 21), 1 / Real.sqrt 21} : Set ℝ).encard := Set.encard_le_encard hsub
    _ ≤ ({1 / Real.sqrt 21} : Set ℝ).encard + 1 := Set.encard_insert_le _ _
    _ = 2 := by rw [Set.encard_singleton]; norm_num

/-- `mcl162` is a `2`-stiff configuration on `S^{20}`. -/
theorem mcl162_isMStiff : IsMStiff 2 mcl162 :=
  (isMStiff_iff 2 mcl162).mpr
    ⟨by omega, by omega, mcl162_isSphericalDesign,
      ⟨mcl112 0, mcl112_subset_dualConfig_mcl162 ⟨0, rfl⟩⟩⟩

/-- `mcl112` is a `2`-stiff configuration on `S^{20}`. -/
theorem mcl112_isMStiff : IsMStiff 2 mcl112 :=
  (isMStiff_iff 2 mcl112).mpr
    ⟨by omega, by omega, mcl112_isSphericalDesign,
      ⟨mcl162 0, mcl162_subset_dualConfig_mcl112 ⟨0, rfl⟩⟩⟩

end Papers.arxiv_2301_06623

end
