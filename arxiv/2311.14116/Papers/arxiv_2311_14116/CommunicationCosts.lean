module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Anoop Thomas, Birenjith
   Sasidharan, "Hierarchical Coded Gradient Aggregation Based on Layered MDS Codes",
   arXiv:2311.14116 (v1), https://arxiv.org/abs/2311.14116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Papers.arxiv_2311_14116.Aggregation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-Case Communication Costs, Extreme Regimes, and Worked Examples

This module formalizes Section III of `arXiv:2311.14116v1`: the exact edge-to-helper
communication cost `C_EH = (ν + s) / ν`, the per-realization helper-to-master cost formula
`C_HM(ε) = (1 / L) ∑_ℓ β^{(ℓ)}`, Lemma 1 (`C_HM ≤ min {n_e, choose (ν + s) s}`), Theorem 2
(`C_HM = choose (ν + s) s` when `n_e ≥ choose n_h s`), the ARC (`ν = 1`) and AMC (`ν = n_h - s`)
extreme operating regimes and monotone tradeoff, Reed–Solomon MDS instantiation, and the concrete
worked examples from Section II-B.1 and Figure 2.

## Main declarations

- `Papers.arxiv_2311_14116.commCostEH_layeredScheme`: exact edge-to-helper cost
  `C_EH = (ν + s) / ν` (Section III-A).
- `Papers.arxiv_2311_14116.commCostHMOf_layeredAggregationStrategy`: per-realization
  helper-to-master cost `C_HM(ε) = (1 / L) ∑_ℓ β^{(ℓ)}` (`\eqref{eq:chmscheme}`).
- `Papers.arxiv_2311_14116.commCostHMWorst_layeredAggregationStrategy_le`,
  `Papers.arxiv_2311_14116.commCostHMWorst_layeredAggregationStrategy_exact_le`: Lemma 1
  (`C_HM ≤ min {n_e, choose (ν + s) s}`).
- `Papers.arxiv_2311_14116.commCostHMWorst_layeredAggregationStrategy_eq`,
  `Papers.arxiv_2311_14116.commCostHMWorst_layeredAggregationStrategy_exact_eq`: Theorem 2
  (`C_HM = choose (ν + s) s` for `n_e ≥ choose n_h s`).
- `Papers.arxiv_2311_14116.arc_commCostEH`,
  `Papers.arxiv_2311_14116.arc_commCostHMWorst`,
  `Papers.arxiv_2311_14116.amc_commCostEH`,
  `Papers.arxiv_2311_14116.amc_commCostHMWorst`,
  `Papers.arxiv_2311_14116.commCostEH_anti`,
  `Papers.arxiv_2311_14116.commCostHMWorst_mono`: ARC/AMC corner regimes and monotone
  communication tradeoff (Section I-C, Section III-B, and Figure 2).
- `Papers.arxiv_2311_14116.reedSolomon_layeredScheme_isValid`: Reed–Solomon MDS realization
  proving joint satisfiability of scheme validity.

## Source correspondence

- `arXiv:2311.14116v1`, Section III-A: calculation of `C_EH`.
- `arXiv:2311.14116v1`, Section III-B (`\eqref{eq:chmscheme}`, Lemma 1 `\label{lem:chmbound}`,
  and Theorem 2 `\eqref{eq:chmeq}`): worst-case helper-to-master communication cost.
- `arXiv:2311.14116v1`, Section I-C, Section II-B.1, and Figure 2: ARC/AMC endpoints, tradeoff
  monotonicity, and worked examples.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2311_14116

/-- **Section II-A.1 worked example (`n_h = 4, s = 1`)**: layer counts `L` and subpacketization
levels `b` for `ν ∈ {1, 2, 3}`, confirming `b = 3` for `ν ∈ {1, 2}` and `b = 1` for `ν = 3`. -/
theorem section211_subpacketization_example :
    numLayers 4 1 1 = 6 ∧ subpacketization 4 1 1 = 3 ∧
      numLayers 4 1 2 = 4 ∧ subpacketization 4 1 2 = 3 ∧
      numLayers 4 1 3 = 1 ∧ subpacketization 4 1 3 = 1 := by
  simp only [numLayers_def, subpacketization_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Section III-A**: for `1 ≤ ν`, `ν + s ≤ n_h`, `1 ≤ d`, and `p = λ * d`, the normalized
edge-to-helper communication cost of the layered coding scheme equals `(ν + s) / ν`. -/
theorem commCostEH_layeredScheme {n_h s ν d p : ℕ}
    (hν : 1 ≤ ν) (h2 : ν + s ≤ n_h) (hd : 1 ≤ d) (hp : p = numPartitions n_h s ν * d) :
    commCostEH p n_h d (subpacketization n_h s ν) = ((ν + s : ℕ) : ℚ) / (ν : ℚ) := by
  have h1 : 1 ≤ ν + s := by omega
  have hL_pos : (0 : ℚ) < (numLayers n_h s ν : ℚ) := Nat.cast_pos.mpr (numLayers_pos h2)
  have hν_pos : (0 : ℚ) < (ν : ℚ) := Nat.cast_pos.mpr hν
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hmul := mul_subpacketization_eq_numLayers_mul h1 h2
  rw [commCostEH_def, hp, numPartitions_def]
  have hnum : n_h * d * subpacketization n_h s ν = numLayers n_h s ν * (ν + s) * d := by
    calc
      n_h * d * subpacketization n_h s ν = (n_h * subpacketization n_h s ν) * d := by ring
      _ = numLayers n_h s ν * (ν + s) * d := by rw [hmul]
  rw [hnum]
  push_cast
  have hL_ne : (numLayers n_h s ν : ℚ) ≠ 0 := hL_pos.ne'
  have hν_ne : (ν : ℚ) ≠ 0 := hν_pos.ne'
  have hd_ne : (d : ℚ) ≠ 0 := hd_pos.ne'
  field_simp

/-- **Equation `\eqref{eq:chmscheme}`**: for any realization `ε ∈ erasureMatrices n_e n_h s`,
the normalized helper-to-master communication cost of `𝒜_ν` equals `(1 / L) ∑_ℓ β^{(ℓ)}`. -/
theorem commCostHMOf_layeredAggregationStrategy {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d p : ℕ} (hν : 1 ≤ ν) (h2 : ν + s ≤ n_h) (hd : 1 ≤ d)
    (hp : p = numPartitions n_h s ν * d)
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ erasureMatrices n_e n_h s) :
    commCostHMOf (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p ε =
      ((∑ ℓ : Fin (numLayers n_h s ν), layerBeta s ν ε ℓ : ℕ) : ℚ) /
        (numLayers n_h s ν : ℚ) := by
  have h1 : 1 ≤ ν + s := by omega
  have hL_pos : (0 : ℚ) < (numLayers n_h s ν : ℚ) := Nat.cast_pos.mpr (numLayers_pos h2)
  have hν_pos : (0 : ℚ) < (ν : ℚ) := Nat.cast_pos.mpr hν
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  rw [commCostHMOf_eq_mul_sum, sum_layeredAggregationStrategy_msgLen h1 hε,
    ← Finset.mul_sum, hp, numPartitions_def]
  push_cast
  have hL_ne : (numLayers n_h s ν : ℚ) ≠ 0 := hL_pos.ne'
  have hν_ne : (ν : ℚ) ≠ 0 := hν_pos.ne'
  have hd_ne : (d : ℚ) ≠ 0 := hd_pos.ne'
  field_simp

/-- **Lemma 1**: the worst-case helper-to-master communication cost of the
layered aggregation strategy `𝒜_ν` over `erasureMatrices n_e n_h s` is at most
`min {n_e, choose (ν + s) s}`. -/
theorem commCostHMWorst_layeredAggregationStrategy_le {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d p : ℕ} (hν : 1 ≤ ν) (h2 : ν + s ≤ n_h) (hd : 1 ≤ d)
    (hp : p = numPartitions n_h s ν * d) :
    commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
        (erasureMatrices n_e n_h s) (erasureMatrices_nonempty n_e n_h s) ≤
      ((min n_e (Nat.choose (ν + s) s) : ℕ) : ℚ) := by
  rw [commCostHMWorst_le_iff]
  intro ε hε
  rw [commCostHMOf_layeredAggregationStrategy hν h2 hd hp hε]
  have hL_pos : (0 : ℚ) < (numLayers n_h s ν : ℚ) := Nat.cast_pos.mpr (numLayers_pos h2)
  rw [div_le_iff₀ hL_pos]
  have hsum_nat :
      (∑ ℓ : Fin (numLayers n_h s ν), layerBeta s ν ε ℓ) ≤
        numLayers n_h s ν * min n_e (Nat.choose (ν + s) s) := by
    calc
      ∑ ℓ : Fin (numLayers n_h s ν), layerBeta s ν ε ℓ
        ≤ ∑ _ℓ : Fin (numLayers n_h s ν), min n_e (Nat.choose (ν + s) s) :=
          Finset.sum_le_sum fun ℓ _ ↦ layerBeta_le hε ℓ
      _ = numLayers n_h s ν * min n_e (Nat.choose (ν + s) s) := by
          simp
  have hsum_rat :
      ((∑ ℓ : Fin (numLayers n_h s ν), layerBeta s ν ε ℓ : ℕ) : ℚ) ≤
        ((numLayers n_h s ν * min n_e (Nat.choose (ν + s) s) : ℕ) : ℚ) :=
    Nat.cast_le.mpr hsum_nat
  rw [Nat.cast_mul, mul_comm] at hsum_rat
  exact hsum_rat

/-- **Lemma 1 on `exactErasureMatrices`**: the worst-case helper-to-master
communication cost of `𝒜_ν` over erasure matrices with exactly `s` failures per edge is also at
most `min {n_e, choose (ν + s) s}`. -/
theorem commCostHMWorst_layeredAggregationStrategy_exact_le {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d p : ℕ} (hν : 1 ≤ ν) (h2 : ν + s ≤ n_h) (hd : 1 ≤ d)
    (hp : p = numPartitions n_h s ν * d) :
    commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
        (exactErasureMatrices n_e n_h s)
        (exactErasureMatrices_nonempty n_e n_h s (by omega)) ≤
      ((min n_e (Nat.choose (ν + s) s) : ℕ) : ℚ) := by
  rw [commCostHMWorst_le_iff]
  intro ε hε
  have hε' := exactErasureMatrices_subset_erasureMatrices n_e n_h s hε
  exact (commCostHMOf_le_commCostHMWorst _ p (erasureMatrices n_e n_h s)
    (erasureMatrices_nonempty n_e n_h s) hε').trans
    (commCostHMWorst_layeredAggregationStrategy_le hν h2 hd hp)

/-- **Theorem 2 (`\eqref{eq:chmeq}`)**: when `n_e ≥ choose n_h s` and `1 ≤ ν`, `ν + s ≤ n_h`, the
worst-case helper-to-master communication cost of the layered coding scheme equals
`choose (ν + s) s`. -/
theorem commCostHMWorst_layeredAggregationStrategy_eq {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d p : ℕ} (hν : 1 ≤ ν) (h2 : ν + s ≤ n_h) (hd : 1 ≤ d)
    (hp : p = numPartitions n_h s ν * d) (hne : Nat.choose n_h s ≤ n_e) :
    commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
        (erasureMatrices n_e n_h s) (erasureMatrices_nonempty n_e n_h s) =
      ((Nat.choose (ν + s) s : ℕ) : ℚ) := by
  have hchoose_le : Nat.choose (ν + s) s ≤ n_e :=
    (Nat.choose_le_choose s h2).trans hne
  have hle :
      commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
          (erasureMatrices n_e n_h s) (erasureMatrices_nonempty n_e n_h s) ≤
        ((Nat.choose (ν + s) s : ℕ) : ℚ) := by
    have h1 := commCostHMWorst_layeredAggregationStrategy_le (F := F) (n_e := n_e) hν h2 hd hp
    rwa [Nat.min_eq_right hchoose_le] at h1
  have hge :
      ((Nat.choose (ν + s) s : ℕ) : ℚ) ≤
        commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
          (erasureMatrices n_e n_h s) (erasureMatrices_nonempty n_e n_h s) := by
    let εStar := worstCaseErasureMatrix n_e n_h s (by omega)
    have hεStar : εStar ∈ erasureMatrices n_e n_h s :=
      worstCaseErasureMatrix_mem_erasureMatrices n_e n_h s (by omega)
    have hcost := commCostHMOf_le_commCostHMWorst
      (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
      (erasureMatrices n_e n_h s) (erasureMatrices_nonempty n_e n_h s) hεStar
    rw [commCostHMOf_layeredAggregationStrategy hν h2 hd hp hεStar] at hcost
    have hsum :
        (∑ ℓ : Fin (numLayers n_h s ν), layerBeta s ν εStar ℓ) =
          numLayers n_h s ν * Nat.choose (ν + s) s := by
      simp_rw [εStar, layerBeta_worstCaseErasureMatrix h2 hne]
      simp
    rw [hsum] at hcost
    have hL_pos : (0 : ℚ) < (numLayers n_h s ν : ℚ) := Nat.cast_pos.mpr (numLayers_pos h2)
    have hL_ne : (numLayers n_h s ν : ℚ) ≠ 0 := hL_pos.ne'
    push_cast at hcost
    have hsimp :
        ((numLayers n_h s ν : ℚ) * (Nat.choose (ν + s) s : ℚ)) / (numLayers n_h s ν : ℚ) =
          (Nat.choose (ν + s) s : ℚ) := by
      field_simp
    rwa [hsimp] at hcost
  exact le_antisymm hle hge

/-- **Theorem 2 (`\eqref{eq:chmeq}`) on `exactErasureMatrices`**: when `n_e ≥ choose n_h s`, the
worst-case helper-to-master cost over `exactErasureMatrices n_e n_h s` also equals
`choose (ν + s) s`. -/
theorem commCostHMWorst_layeredAggregationStrategy_exact_eq {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d p : ℕ} (hν : 1 ≤ ν) (h2 : ν + s ≤ n_h) (hd : 1 ≤ d)
    (hp : p = numPartitions n_h s ν * d) (hne : Nat.choose n_h s ≤ n_e) :
    commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
        (exactErasureMatrices n_e n_h s)
        (exactErasureMatrices_nonempty n_e n_h s (by omega)) =
      ((Nat.choose (ν + s) s : ℕ) : ℚ) := by
  have hle :
      commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
          (exactErasureMatrices n_e n_h s)
          (exactErasureMatrices_nonempty n_e n_h s (by omega)) ≤
        ((Nat.choose (ν + s) s : ℕ) : ℚ) := by
    have hchoose_le : Nat.choose (ν + s) s ≤ n_e := (Nat.choose_le_choose s h2).trans hne
    have h1 := commCostHMWorst_layeredAggregationStrategy_exact_le (F := F) (n_e := n_e) hν h2 hd hp
    rwa [Nat.min_eq_right hchoose_le] at h1
  have hge :
      ((Nat.choose (ν + s) s : ℕ) : ℚ) ≤
        commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
          (exactErasureMatrices n_e n_h s)
          (exactErasureMatrices_nonempty n_e n_h s (by omega)) := by
    let εStar := worstCaseErasureMatrix n_e n_h s (by omega)
    have hεStar : εStar ∈ exactErasureMatrices n_e n_h s :=
      worstCaseErasureMatrix_mem_exactErasureMatrices n_e n_h s (by omega)
    have hεStar' := exactErasureMatrices_subset_erasureMatrices n_e n_h s hεStar
    have hcost := commCostHMOf_le_commCostHMWorst
      (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s)) p
      (exactErasureMatrices n_e n_h s)
      (exactErasureMatrices_nonempty n_e n_h s (by omega)) hεStar
    rw [commCostHMOf_layeredAggregationStrategy hν h2 hd hp hεStar'] at hcost
    have hsum :
        (∑ ℓ : Fin (numLayers n_h s ν), layerBeta s ν εStar ℓ) =
          numLayers n_h s ν * Nat.choose (ν + s) s := by
      simp_rw [εStar, layerBeta_worstCaseErasureMatrix h2 hne]
      simp
    rw [hsum] at hcost
    have hL_pos : (0 : ℚ) < (numLayers n_h s ν : ℚ) := Nat.cast_pos.mpr (numLayers_pos h2)
    have hL_ne : (numLayers n_h s ν : ℚ) ≠ 0 := hL_pos.ne'
    push_cast at hcost
    have hsimp :
        ((numLayers n_h s ν : ℚ) * (Nat.choose (ν + s) s : ℚ)) / (numLayers n_h s ν : ℚ) =
          (Nat.choose (ν + s) s : ℚ) := by
      field_simp
    rwa [hsimp] at hcost
  exact le_antisymm hle hge

/-- **ARC corner point (`ν = 1`)**: at `ν = 1`, `C_EH = s + 1`. -/
theorem arc_commCostEH {n_h s d p : ℕ} (h2 : 1 + s ≤ n_h) (hd : 1 ≤ d)
    (hp : p = numPartitions n_h s 1 * d) :
    commCostEH p n_h d (subpacketization n_h s 1) = (s : ℚ) + 1 := by
  rw [commCostEH_layeredScheme le_rfl h2 hd hp]
  push_cast
  ring

/-- **ARC corner point (`ν = 1`)**: when `n_e ≥ choose n_h s`, `C_HM = s + 1`. -/
theorem arc_commCostHMWorst {F : Type*} [AddCommMonoid F] {n_e n_h s d p : ℕ}
    (h2 : 1 + s ≤ n_h) (hd : 1 ≤ d) (hp : p = numPartitions n_h s 1 * d)
    (hne : Nat.choose n_h s ≤ n_e) :
    commCostHMWorst (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ 1 + s)) p
        (erasureMatrices n_e n_h s) (erasureMatrices_nonempty n_e n_h s) =
      (s : ℚ) + 1 := by
  rw [commCostHMWorst_layeredAggregationStrategy_eq le_rfl h2 hd hp hne]
  have hch : Nat.choose (1 + s) s = s + 1 := by
    rw [Nat.add_comm 1 s, Nat.choose_succ_self_right]
  rw [hch]
  push_cast
  ring

/-- **AMC corner parameters (`ν = n_h - s`)**: for `s < n_h`, the AMC regime uses a single layer
`L = 1` and scalar subpacketization `b = 1`. -/
theorem amc_numLayers_and_subpacketization {n_h s : ℕ} (hs : s < n_h) :
    numLayers n_h s (n_h - s) = 1 ∧ subpacketization n_h s (n_h - s) = 1 := by
  have h1 : n_h - s + s = n_h := by omega
  have h2 : n_h - s + s - 1 = n_h - 1 := by omega
  refine ⟨?_, ?_⟩
  · simp [numLayers_def, h1]
  · simp [subpacketization_def, h2]

/-- **AMC corner point (`ν = n_h - s`)**: for `s < n_h`, `C_EH = n_h / (n_h - s)`. -/
theorem amc_commCostEH {n_h s d p : ℕ} (hs : s < n_h) (hd : 1 ≤ d)
    (hp : p = numPartitions n_h s (n_h - s) * d) :
    commCostEH p n_h d (subpacketization n_h s (n_h - s)) =
      (n_h : ℚ) / ((n_h - s : ℕ) : ℚ) := by
  rw [commCostEH_layeredScheme (by omega) (by omega) hd hp]
  have h1 : n_h - s + s = n_h := by omega
  rw [h1]

/-- **AMC corner point (`ν = n_h - s`)**: for `s < n_h` and `n_e ≥ choose n_h s`,
`C_HM = choose n_h s`. -/
theorem amc_commCostHMWorst {F : Type*} [AddCommMonoid F] {n_e n_h s d p : ℕ}
    (hs : s < n_h) (hd : 1 ≤ d) (hp : p = numPartitions n_h s (n_h - s) * d)
    (hne : Nat.choose n_h s ≤ n_e) :
    commCostHMWorst
        (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ (n_h - s) + s)) p
        (erasureMatrices n_e n_h s) (erasureMatrices_nonempty n_e n_h s) =
      ((Nat.choose n_h s : ℕ) : ℚ) := by
  rw [commCostHMWorst_layeredAggregationStrategy_eq (by omega) (by omega) hd hp hne]
  have h1 : n_h - s + s = n_h := by omega
  rw [h1]

/-- **Tradeoff monotonicity (`C_EH` decreases with `ν`)**: for `1 ≤ ν₁ ≤ ν₂`,
`(ν₂ + s) / ν₂ ≤ (ν₁ + s) / ν₁`. -/
theorem commCostEH_anti {s ν₁ ν₂ : ℕ} (hν₁ : 1 ≤ ν₁) (hle : ν₁ ≤ ν₂) :
    ((ν₂ + s : ℕ) : ℚ) / (ν₂ : ℚ) ≤ ((ν₁ + s : ℕ) : ℚ) / (ν₁ : ℚ) := by
  have h1 : (0 : ℚ) < (ν₁ : ℚ) := Nat.cast_pos.mpr hν₁
  have h2 : (0 : ℚ) < (ν₂ : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hν₁ hle)
  rw [div_le_div_iff₀ h2 h1]
  have hle_q : (ν₁ : ℚ) ≤ (ν₂ : ℚ) := Nat.cast_le.mpr hle
  have hs_q : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
  push_cast
  nlinarith

/-- **Tradeoff monotonicity (`C_HM` increases with `ν`)**: for `ν₁ ≤ ν₂`,
`choose (ν₁ + s) s ≤ choose (ν₂ + s) s`. -/
theorem commCostHMWorst_mono {s ν₁ ν₂ : ℕ} (hle : ν₁ ≤ ν₂) :
    ((Nat.choose (ν₁ + s) s : ℕ) : ℚ) ≤ ((Nat.choose (ν₂ + s) s : ℕ) : ℚ) :=
  Nat.cast_le.mpr (Nat.choose_le_choose s (Nat.add_le_add_right hle s))

/-- **Joint Reed–Solomon realization**: for any field `F` and injective evaluation points
`α : Fin (ν + s) → F` (available whenever `ν + s ≤ Fintype.card F`), the layered coding scheme
built from the `[ν + s, ν]` Reed–Solomon Vandermonde generator matrix is injective and valid over
`erasureMatrices n_e n_h s`. -/
theorem reedSolomon_layeredScheme_isValid {F : Type*} [Field F]
    {p n_e n_h s ν d : ℕ} (hν : 1 ≤ ν) (hp : p = numPartitions n_h s ν * d)
    {α : Fin (ν + s) → F} (hα : Function.Injective α) :
    Function.Injective
        (layeredClientCode (by omega : 1 ≤ ν + s) hp (TauCeti.grsVandermonde α 1 ν)) ∧
      IsValidScheme
        (layeredClientCode (by omega : 1 ≤ ν + s) hp (TauCeti.grsVandermonde α 1 ν))
        (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s))
        (erasureMatrices n_e n_h s) := by
  classical
  have hle : ν ≤ Fintype.card (Fin (ν + s)) := by
    rw [Fintype.card_fin]
    omega
  have hMDS := TauCeti.isMDS_reedSolomonCode (α := α) (k := ν) hα hν hle
  have hG := TauCeti.isGeneratorMatrix_reedSolomonCode α ν
  have hli := TauCeti.linearIndependent_row_grsVandermonde hα 1 hle
  exact ⟨layeredClientCode_injective hν hp hMDS hG hli,
    layeredScheme_isValid hν hp hMDS hG hli⟩

/-- **Figure 2 benchmark (`n_h = 10, s = 2, n_e = 50`)**: exact `(C_EH, C_HM)` operating points
at the ARC (`ν = 1`) and AMC (`ν = 8`) endpoints. -/
theorem fig2_tradeoff_endpoints {F : Type*} [AddCommMonoid F] :
    commCostEH (numPartitions 10 2 1) 10 1 (subpacketization 10 2 1) = 3 ∧
      commCostHMWorst (layeredAggregationStrategy (F := F) (d := 1) (by omega : 1 ≤ 1 + 2))
        (numPartitions 10 2 1) (erasureMatrices 50 10 2)
        (erasureMatrices_nonempty 50 10 2) = 3 ∧
      commCostEH (numPartitions 10 2 8) 10 1 (subpacketization 10 2 8) = 5 / 4 ∧
      commCostHMWorst (layeredAggregationStrategy (F := F) (d := 1) (by omega : 1 ≤ 8 + 2))
        (numPartitions 10 2 8) (erasureMatrices 50 10 2)
        (erasureMatrices_nonempty 50 10 2) = 45 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := arc_commCostEH (n_h := 10) (s := 2) (d := 1) (by omega) le_rfl (mul_one _).symm
    norm_num at h ⊢
    exact h
  · have h := arc_commCostHMWorst (F := F) (n_e := 50) (n_h := 10) (s := 2) (d := 1)
      (by omega) le_rfl (mul_one _).symm (by decide)
    norm_num at h ⊢
    exact h
  · have h := amc_commCostEH (n_h := 10) (s := 2) (d := 1) (by omega) le_rfl (mul_one _).symm
    norm_num at h ⊢
    exact h
  · have h := amc_commCostHMWorst (F := F) (n_e := 50) (n_h := 10) (s := 2) (d := 1)
      (by omega) le_rfl (mul_one _).symm (by decide)
    norm_num at h ⊢
    exact h

/-- Erasure matrix from Section II-B.1 (`n_e = 7, n_h = 6, s = 2`) where edges `0, 1` fail `{4, 5}`,
edge `2` fails `{3, 4}`, edges `3, 4` fail `{2, 3}`, and edges `5, 6` fail `{0, 1}`. -/
def section221ErasureMatrix : Matrix (Fin 7) (Fin 6) Bool :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 | 1 => decide (j.1 = 4 ∨ j.1 = 5)
    | 2 => decide (j.1 = 3 ∨ j.1 = 4)
    | 3 | 4 => decide (j.1 = 2 ∨ j.1 = 3)
    | _ => decide (j.1 = 0 ∨ j.1 = 1)

/-- Every row of `section221ErasureMatrix` has erasure cardinality `s = 2`. -/
theorem section221ErasureMatrix_card_erasureSet (i : Fin 7) :
    (erasureSet section221ErasureMatrix i).card = 2 := by
  fin_cases i <;> rw [erasureSet_def] <;> decide

/-- Layer `0` in `(n_h = 6, s = 2, ν = 2)` is the lexicographically smallest 4-subset
`{0, 1, 2, 3}` of `Fin 6`. -/
theorem section221_layerSet_zero :
    layerSet 6 2 2 ⟨0, numLayers_pos (by omega)⟩ = ({0, 1, 2, 3} : Finset (Fin 6)) := by
  let H₀ : Finset (Fin 6) := {0, 1, 2, 3}
  have hH₀_mem : H₀ ∈ layerSubsets 6 2 2 := by
    rw [layerSubsets_def, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by decide⟩
  have hmin : ∀ B ∈ layerSubsets 6 2 2, @LE.le _ (finsetLexLinearOrder 6).toLE H₀ B := by
    intro B hB
    rw [layerSubsets_def, Finset.mem_powersetCard] at hB
    by_contra hlt
    have hlt' : @LT.lt _ (finsetLexLinearOrder 6).toLT B H₀ :=
      @lt_of_not_ge _ (finsetLexLinearOrder 6) _ _ hlt
    rw [finsetLexLinearOrder_lt_iff] at hlt'
    obtain ⟨k, hprev, hkB, hk_not_H₀⟩ := hlt'
    have hsub : H₀ ⊆ B := by
      intro x hx
      have hxk : x < k := by
        fin_cases x <;> fin_cases k <;> simp_all [H₀]
      exact (hprev x hxk).mpr hx
    have hcard_le := Finset.card_le_card hsub
    have hcardH₀ : H₀.card = 4 := by decide
    have hBcard : B.card = 4 := hB.2
    have hEq : H₀ = B := Finset.eq_of_subset_of_card_le hsub (by rw [hcardH₀, hBcard])
    subst hEq
    exact hlt (@le_refl _ (finsetLexLinearOrder 6).toPreorder _)
  rw [layerSet_zero_eq_min' 6 2 2 (by omega)]
  refine @le_antisymm _ (finsetLexLinearOrder 6).toPartialOrder _ _ ?_
    (hmin _ (@Finset.min'_mem _ (finsetLexLinearOrder 6) _ _))
  exact @Finset.min'_le _ (finsetLexLinearOrder 6) _ H₀ hH₀_mem

private theorem section221_layerZero_beta_and_fiber_aux
    (ε : Matrix (Fin 7) (Fin 6) Bool) (hε : ε ∈ erasureMatrices 7 6 2)
    (ℓ₀ : Fin (numLayers 6 2 2)) (hH₀ : layerSet 6 2 2 ℓ₀ = ({0, 1, 2, 3} : Finset (Fin 6)))
    (her0 : layerErasure 2 2 ε ℓ₀ 0 = ∅)
    (her1 : layerErasure 2 2 ε ℓ₀ 1 = ∅)
    (her2 : layerErasure 2 2 ε ℓ₀ 2 = {3})
    (her3 : layerErasure 2 2 ε ℓ₀ 3 = {2, 3})
    (her4 : layerErasure 2 2 ε ℓ₀ 4 = {2, 3})
    (her5 : layerErasure 2 2 ε ℓ₀ 5 = {0, 1})
    (her6 : layerErasure 2 2 ε ℓ₀ 6 = {0, 1}) :
    layerBeta 2 2 ε ℓ₀ = 3 ∧
      candidateFiber 2 2 ε ℓ₀ ({2, 3} : Finset (Fin 6)) =
        ({3, 4} : Finset (Fin 7)) := by
  have hc3 : edgeCandidate 2 2 ε ℓ₀ 3 = {2, 3} := by
    rw [edgeCandidate_eq_of_card_layerErasure_eq (s := 2) (ν := 2) hε ℓ₀ 3
      (by rw [her3]; simp), her3]
  have hc4 : edgeCandidate 2 2 ε ℓ₀ 4 = {2, 3} := by
    rw [edgeCandidate_eq_of_card_layerErasure_eq (s := 2) (ν := 2) hε ℓ₀ 4
      (by rw [her4]; simp), her4]
  have hc5 : edgeCandidate 2 2 ε ℓ₀ 5 = {0, 1} := by
    rw [edgeCandidate_eq_of_card_layerErasure_eq (s := 2) (ν := 2) hε ℓ₀ 5
      (by rw [her5]; simp), her5]
  have hc6 : edgeCandidate 2 2 ε ℓ₀ 6 = {0, 1} := by
    rw [edgeCandidate_eq_of_card_layerErasure_eq (s := 2) (ν := 2) hε ℓ₀ 6
      (by rw [her6]; simp), her6]
  have hc0 : edgeCandidate 2 2 ε ℓ₀ 0 = {0, 1} := by
    have h01 : ({0, 1} : Finset (Fin 6)) ∈
        coveringCandidates 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 0) := by
      rw [mem_coveringCandidates, hH₀, her0]
      exact ⟨⟨by decide, by simp⟩, Finset.empty_subset _⟩
    have hne : (coveringCandidates 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 0)).Nonempty :=
      ⟨{0, 1}, h01⟩
    have hle :
        ∀ S ∈ coveringCandidates 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 0),
          @LE.le _ (finsetLexLinearOrder 6).toLE ({0, 1} : Finset (Fin 6)) S := by
      intro S hS
      rw [mem_coveringCandidates, hH₀] at hS
      obtain ⟨⟨_, hScard⟩, _⟩ := hS
      by_contra hlt
      have hlt' : @LT.lt _ (finsetLexLinearOrder 6).toLT S ({0, 1} : Finset (Fin 6)) :=
        @lt_of_not_ge _ (finsetLexLinearOrder 6) _ _ hlt
      rw [finsetLexLinearOrder_lt_iff] at hlt'
      obtain ⟨k, hprev, hkS, hk01⟩ := hlt'
      have h01sub : ({0, 1} : Finset (Fin 6)) ⊆ S := by
        intro x hx
        have hxk : x < k := by
          fin_cases x <;> fin_cases k <;> simp_all
        exact (hprev x hxk).mpr hx
      have h01card : ({0, 1} : Finset (Fin 6)).card = 2 := by simp
      have hEq : ({0, 1} : Finset (Fin 6)) = S :=
        Finset.eq_of_subset_of_card_le h01sub (by rw [h01card, hScard])
      subst hEq
      exact hlt (@le_refl _ (finsetLexLinearOrder 6).toPreorder _)
    have hmin_eq :
        minCoveringCandidate 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 0) hne =
          {0, 1} := by
      refine @le_antisymm _ (finsetLexLinearOrder 6).toPartialOrder _ _ ?_
        (hle _ (minCoveringCandidate_mem 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 0) hne))
      exact minCoveringCandidate_le 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 0) hne h01
    rw [edgeCandidate_of_nonempty 2 2 ε ℓ₀ 0 hne, hmin_eq]
  have hc1 : edgeCandidate 2 2 ε ℓ₀ 1 = {0, 1} := by
    rw [edgeCandidate_congr_layerErasure 2 2 ε ℓ₀ (her1.trans her0.symm), hc0]
  have hc2 : edgeCandidate 2 2 ε ℓ₀ 2 = {0, 3} := by
    have h03 : ({0, 3} : Finset (Fin 6)) ∈
        coveringCandidates 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 2) := by
      rw [mem_coveringCandidates, hH₀, her2]
      exact ⟨⟨by decide, by simp⟩, by decide⟩
    have hne : (coveringCandidates 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 2)).Nonempty :=
      ⟨{0, 3}, h03⟩
    have hle :
        ∀ S ∈ coveringCandidates 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 2),
          @LE.le _ (finsetLexLinearOrder 6).toLE ({0, 3} : Finset (Fin 6)) S := by
      intro S hS
      rw [mem_coveringCandidates, hH₀, her2] at hS
      obtain ⟨⟨_, hScard⟩, h3S⟩ := hS
      have h3in : (3 : Fin 6) ∈ S := h3S (by decide)
      by_contra hlt
      have hlt' : @LT.lt _ (finsetLexLinearOrder 6).toLT S ({0, 3} : Finset (Fin 6)) :=
        @lt_of_not_ge _ (finsetLexLinearOrder 6) _ _ hlt
      rw [finsetLexLinearOrder_lt_iff] at hlt'
      obtain ⟨k, hprev, hkS, hk03⟩ := hlt'
      have h0in : (0 : Fin 6) ∈ S := by
        have h0k : (0 : Fin 6) < k := by fin_cases k <;> simp_all
        exact (hprev 0 h0k).mpr (by decide)
      have hsub : ({0, 3} : Finset (Fin 6)) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0in
        · rw [Finset.mem_singleton.mp hx']
          exact h3in
      have h03card : ({0, 3} : Finset (Fin 6)).card = 2 := by simp
      have hEq : ({0, 3} : Finset (Fin 6)) = S :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h03card, hScard])
      subst hEq
      exact hlt (@le_refl _ (finsetLexLinearOrder 6).toPreorder _)
    have hmin_eq :
        minCoveringCandidate 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 2) hne =
          {0, 3} := by
      refine @le_antisymm _ (finsetLexLinearOrder 6).toPartialOrder _ _ ?_
        (hle _ (minCoveringCandidate_mem 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 2) hne))
      exact minCoveringCandidate_le 6 2 2 ℓ₀ (layerErasure 2 2 ε ℓ₀ 2) hne h03
    rw [edgeCandidate_of_nonempty 2 2 ε ℓ₀ 2 hne, hmin_eq]
  refine ⟨?_, ?_⟩
  · rw [layerBeta_def, activeCandidateSets_eq_image_edgeCandidate]
    have himg :
        Finset.univ.image (edgeCandidate 2 2 ε ℓ₀) =
          ({({0, 1} : Finset (Fin 6)), {0, 3}, {2, 3}} : Finset (Finset (Fin 6))) := by
      ext S
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, hc0⟩
        · exact ⟨2, hc2⟩
        · exact ⟨3, hc3⟩
    rw [himg, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  · ext i
    simp only [mem_candidateFiber, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · change edgeCandidate 2 2 ε ℓ₀ 0 = {2, 3} ↔ (0 : Fin 7) = 3 ∨ (0 : Fin 7) = 4
      rw [hc0]; decide
    · change edgeCandidate 2 2 ε ℓ₀ 1 = {2, 3} ↔ (1 : Fin 7) = 3 ∨ (1 : Fin 7) = 4
      rw [hc1]; decide
    · change edgeCandidate 2 2 ε ℓ₀ 2 = {2, 3} ↔ (2 : Fin 7) = 3 ∨ (2 : Fin 7) = 4
      rw [hc2]; decide
    · change edgeCandidate 2 2 ε ℓ₀ 3 = {2, 3} ↔ (3 : Fin 7) = 3 ∨ (3 : Fin 7) = 4
      rw [hc3]; decide
    · change edgeCandidate 2 2 ε ℓ₀ 4 = {2, 3} ↔ (4 : Fin 7) = 3 ∨ (4 : Fin 7) = 4
      rw [hc4]; decide
    · change edgeCandidate 2 2 ε ℓ₀ 5 = {2, 3} ↔ (5 : Fin 7) = 3 ∨ (5 : Fin 7) = 4
      rw [hc5]; decide
    · change edgeCandidate 2 2 ε ℓ₀ 6 = {2, 3} ↔ (6 : Fin 7) = 3 ∨ (6 : Fin 7) = 4
      rw [hc6]; decide

/-- **Section II-B.1 worked example**: on `section221ErasureMatrix` (`n_e = 7, n_h = 6, s = 2,
ν = 2`), at layer `0` (`ℋ_0 = {0, 1, 2, 3}`), the candidate map `φ` produces `β^{(0)} = 3`
distinct 2-subsets (`{0, 1}`, `{0, 3}`, `{2, 3}`), and the preimage fiber of `{2, 3}` is
`{3, 4}`. -/
theorem section221_layerZero_beta_and_fiber :
    let ℓ₀ : Fin (numLayers 6 2 2) := ⟨0, numLayers_pos (by omega)⟩
    layerBeta 2 2 section221ErasureMatrix ℓ₀ = 3 ∧
      candidateFiber 2 2 section221ErasureMatrix ℓ₀ ({2, 3} : Finset (Fin 6)) =
        ({3, 4} : Finset (Fin 7)) := by
  intro ℓ₀
  have hH₀ : layerSet 6 2 2 ℓ₀ = ({0, 1, 2, 3} : Finset (Fin 6)) := section221_layerSet_zero
  have hε : section221ErasureMatrix ∈ erasureMatrices 7 6 2 :=
    mem_erasureMatrices.mpr fun i ↦ (section221ErasureMatrix_card_erasureSet i).le
  refine section221_layerZero_beta_and_fiber_aux
      section221ErasureMatrix hε ℓ₀ hH₀ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext j; simp only [mem_layerErasure, mem_erasureSet, hH₀]; fin_cases j <;> decide
  · ext j; simp only [mem_layerErasure, mem_erasureSet, hH₀]; fin_cases j <;> decide
  · ext j; simp only [mem_layerErasure, mem_erasureSet, hH₀]; fin_cases j <;> decide
  · ext j; simp only [mem_layerErasure, mem_erasureSet, hH₀]; fin_cases j <;> decide
  · ext j; simp only [mem_layerErasure, mem_erasureSet, hH₀]; fin_cases j <;> decide
  · ext j; simp only [mem_layerErasure, mem_erasureSet, hH₀]; fin_cases j <;> decide
  · ext j; simp only [mem_layerErasure, mem_erasureSet, hH₀]; fin_cases j <;> decide

end Papers.arxiv_2311_14116
