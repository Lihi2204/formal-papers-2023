module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan, "Segmented
   GRAND: Complexity Reduction through Sub-Pattern Combination", arXiv:2305.14892 (v2),
   https://arxiv.org/abs/2305.14892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_14892.DistinctPartitionGen
public import Papers.arxiv_2305_14892.NearMLOrdering
public import Papers.arxiv_2305_14892.Prelims
public import Papers.arxiv_2305_14892.SegmentedCodes
public import Papers.arxiv_2305_14892.SubpatternBases

import Mathlib.Tactic.FinCases

/-!
# Segmented GRAND: Remaining Examples, Complexity Analysis, and End-to-End Pipeline

Formalizes the remaining mathematical results across Sections II, V, VI, VII, and VIII of
*Segmented GRAND: Complexity Reduction through Sub-Pattern Combination* (`arXiv:2305.14892v2`,
`main_final_arxiv.tex`) and integrates all components into an end-to-end decoding pipeline:
- Section II weight bounds: `w_H(z) * (w_H(z) + 1) / 2 ≤ w_L(z) ≤ n * (n + 1) / 2` and sharpness.
- Section V worked enumerations and distance non-monotonicity: Fig. 5, Example 4, and
  non-monotonicity of squared Euclidean distance under segmented ORBGRAND (Fig. 8).
- Section VI expected low-reliability symbol count `μ_e = L * 2 P(|r| < ε)` under `N(1, σ_n²)`
  and integer-ceiling sign note for `ρ < 0`.
- Section VII complexity analysis (Fig. 9): inhomogeneous-geometric query model,
  survival/tail-sum monotonicity under abandonment and search-space reduction, and deterministic
  query-index compression under parity-constraint filtering.
- Section VIII parity-filtered level-2 union `algDistPartsParity`, end-to-end theorem
  `segmentedGRAND_complete_pipeline`, and joint witness `segmentedGRAND_nonvacuity_witness`.

## Main declarations
- `hammingNorm_triangular_le_logisticWeight`, `exists_logisticWeight_eq_triangular`,
  `logisticWeight_le_triangular`
- `exFig2SegLevel1Parts`, `exThreeSegZeroThreeFive_partitions`,
  `segmentedOrder_sqEuclidDist_nonmonotone`
- `expectedLowRelCount`, `expectedLowRelCount_eq_integral`, `expectedLowRelCount_pos`,
  `tuning_int_ceil_nonpos_of_neg_rho`
- `inhomGeomPMF`, `inhomGeomSurvival`, `inhomGeomTruncSuccessProb`, `inhomGeomTruncQueries`,
  `inhomGeomTruncSuccessProb_mono`, `inhomGeomTruncQueries_antitone`,
  `queryPosition_filter_add_invalid`, `figSuccessQuery_example`
- `algDistPartsAllT`, `algDistPartsParity`, `mem_algDistPartsParity_iff`,
  `algDistPartsParity_equiv`, `algDistPartsParity_card_split`
- `segmentedGRAND_complete_pipeline`, `segmentedGRAND_nonvacuity_witness`

## Source correspondence
- Sections II, V, VI, VII, and VIII (`main_final_arxiv.tex`).
-/

public section

namespace Papers.arxiv_2305_14892

open Matrix MeasureTheory NNReal ProbabilityTheory TauCeti

/-! ### Section II Logistic Weight Bounds -/

private lemma two_mul_sum_fin_succ (k : ℕ) : 2 * ∑ j : Fin k, ((j : ℕ) + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast : (∑ i : Fin k, ((i.castSucc : ℕ) + 1)) = ∑ j : Fin k, ((j : ℕ) + 1) := rfl
    rw [Fin.sum_univ_castSucc, hcast, mul_add, ih]
    simp only [Fin.val_last]
    ring

private lemma sum_fin_succ_eq (k : ℕ) : ∑ j : Fin k, ((j : ℕ) + 1) = k * (k + 1) / 2 := by
  have h := two_mul_sum_fin_succ k
  omega

private lemma orderEmbOfFin_ge {n k : ℕ} (S : Finset (Fin n)) (hcard : S.card = k) :
    ∀ (m : ℕ) (hm : m < k), m ≤ ((S.orderEmbOfFin hcard ⟨m, hm⟩ : Fin n) : ℕ)
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
    have hm0 : m < k := Nat.lt_of_succ_lt hm
    have ih := orderEmbOfFin_ge S hcard m hm0
    have hlt : (S.orderEmbOfFin hcard ⟨m, hm0⟩ : Fin n) <
        (S.orderEmbOfFin hcard ⟨m + 1, hm⟩ : Fin n) :=
      (S.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hlt' : ((S.orderEmbOfFin hcard ⟨m, hm0⟩ : Fin n) : ℕ) <
        ((S.orderEmbOfFin hcard ⟨m + 1, hm⟩ : Fin n) : ℕ) := hlt
    omega

/-- Triangular lower bound `w_H(z) * (w_H(z) + 1) / 2 ≤ w_L(z)` (`main.tex:415-417`): increasing
Hamming weight forces larger logistic weights. -/
theorem hammingNorm_triangular_le_logisticWeight {n : ℕ} (z : Fin n → ZMod 2) :
    hammingNorm z * (hammingNorm z + 1) / 2 ≤ logisticWeight z := by
  rw [← card_supportFinset, logisticWeight_eq_sum_support]
  let S := supportFinset z
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have hsum :
      ∑ i ∈ S, ((i : ℕ) + 1) = ∑ j : Fin S.card, (((e j : Fin n) : ℕ) + 1) := by
    have hbij : Finset.univ.map e.toEmbedding = S := Finset.map_orderEmbOfFin_univ S rfl
    calc ∑ i ∈ S, ((i : ℕ) + 1)
        = ∑ i ∈ Finset.univ.map e.toEmbedding, ((i : ℕ) + 1) := by rw [hbij]
      _ = ∑ j : Fin S.card, (((e j : Fin n) : ℕ) + 1) := by
          rw [Finset.sum_map]
          rfl
  rw [hsum, ← sum_fin_succ_eq S.card]
  exact Finset.sum_le_sum fun j _ ↦ by
    have hle := orderEmbOfFin_ge S rfl j.1 j.isLt
    have heq : S.orderEmbOfFin rfl ⟨j.1, j.isLt⟩ = e j := rfl
    omega

/-- Sharpness of `hammingNorm_triangular_le_logisticWeight`: for every `k ≤ n`, flipping the `k`
least reliable positions attains `w_H(z) = k` and `w_L(z) = k * (k + 1) / 2`. -/
theorem exists_logisticWeight_eq_triangular {n k : ℕ} (hk : k ≤ n) :
    ∃ z : Fin n → ZMod 2, hammingNorm z = k ∧ logisticWeight z = k * (k + 1) / 2 := by
  let z : Fin n → ZMod 2 := fun i ↦ if (i : ℕ) < k then 1 else 0
  have hsup : supportFinset z = (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [z, mem_supportFinset, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
      Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply, true_and]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  refine ⟨z, ?_, ?_⟩
  · rw [← card_supportFinset, hsup, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [logisticWeight_eq_sum_support, hsup, Finset.sum_map]
    simpa [Fin.castLEEmb_apply] using sum_fin_succ_eq k

/-- Maximum logistic weight bound `w_L(z) ≤ n * (n + 1) / 2` (`main.tex:367`), attained by the
all-ones vector `z = 1`. -/
theorem logisticWeight_le_triangular {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z ≤ n * (n + 1) / 2 := by
  rw [logisticWeight_eq_sum_support, ← sum_fin_succ_eq n]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### Section V Worked Enumerations and Distance Non-Monotonicity -/

private lemma zmod2_val_one_aux : (1 : ZMod 2).val = 1 := by decide

/-- Enumeration of all valid two-segment sub-weights for `s = ![1, 0]` (`fig:2seg_level1_parts`,
`main.tex:814-820`) across `w_L = 1..6` and bases `![true, false]` and `![true, true]`. -/
theorem exFig2SegLevel1Parts :
    let s : Fin 2 → ZMod 2 := ![1, 0]
    (∀ (wL : ℕ) (q : ℕ × ℕ), 1 ≤ wL →
      ((IsValidSubweights s ![true, false] ![q.1, q.2] ∧ q.1 + q.2 = wL) ↔ q = (wL, 0))) ∧
    (∀ (wL : ℕ) (q : ℕ × ℕ), wL ≤ 3 →
      ¬ (IsValidSubweights s ![true, true] ![q.1, q.2] ∧ q.1 + q.2 = wL)) ∧
    (∀ q : ℕ × ℕ,
      (IsValidSubweights s ![true, true] ![q.1, q.2] ∧ q.1 + q.2 = 4) ↔ q = (1, 3)) ∧
    (∀ q : ℕ × ℕ,
      (IsValidSubweights s ![true, true] ![q.1, q.2] ∧ q.1 + q.2 = 5) ↔
        q = (2, 3) ∨ q = (1, 4)) ∧
    (∀ q : ℕ × ℕ,
      (IsValidSubweights s ![true, true] ![q.1, q.2] ∧ q.1 + q.2 = 6) ↔
        q = (3, 3) ∨ q = (2, 4) ∨ q = (1, 5)) := by
  intro s
  have hb0 : isValidPatternBase s ![true, false] := by
    rw [isValidPatternBase_iff]
    intro j hj; fin_cases j <;> simp [s] at hj ⊢
  have hb1 : isValidPatternBase s ![true, true] := by
    rw [isValidPatternBase_iff]
    intro j hj; fin_cases j <;> simp [s] at hj ⊢
  have hiff0 : ∀ q : ℕ × ℕ, IsValidSubweights s ![true, false] ![q.1, q.2] ↔ 1 ≤ q.1 ∧ q.2 = 0 := by
    intro q
    rw [isValidSubweights_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hb0, fun j ↦ ?_⟩⟩
    · exact ⟨by simpa [s, minSubweight_def, zmod2_val_one_aux] using h.2 0,
        by simpa [s, minSubweight_def, zmod2_val_one_aux] using h.2 1⟩
    · fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one_aux, h.1, h.2]
  have hiff1 : ∀ q : ℕ × ℕ, IsValidSubweights s ![true, true] ![q.1, q.2] ↔ 1 ≤ q.1 ∧ 3 ≤ q.2 := by
    intro q
    rw [isValidSubweights_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hb1, fun j ↦ ?_⟩⟩
    · exact ⟨by simpa [s, minSubweight_def, zmod2_val_one_aux] using h.2 0,
        by simpa [s, minSubweight_def, zmod2_val_one_aux] using h.2 1⟩
    · fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one_aux, h.1, h.2]
  refine ⟨fun wL q hwL ↦ ?_, fun wL q hwL ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [hiff0]; constructor
    · rintro ⟨⟨_, h2⟩, hs⟩; ext <;> simp <;> omega
    · rintro rfl; exact ⟨⟨hwL, rfl⟩, rfl⟩
  · rw [hiff1]; omega
  · rw [hiff1]; constructor
    · rintro ⟨⟨_, _⟩, _⟩; ext <;> simp <;> omega
    · rintro rfl; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rw [hiff1]; constructor
    · rintro ⟨⟨_, _⟩, _⟩
      by_cases h1 : q.1 = 2
      · left; ext <;> simp <;> omega
      · right; ext <;> simp <;> omega
    · rintro (rfl | rfl) <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rw [hiff1]; constructor
    · rintro ⟨⟨_, _⟩, _⟩
      rcases (by omega : q.1 = 3 ∨ q.1 = 2 ∨ q.1 = 1) with h | h | h
      · left; ext <;> simp <;> omega
      · right; left; ext <;> simp <;> omega
      · right; right; ext <;> simp <;> omega
    · rintro (rfl | rfl | rfl) <;> exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma distinctPartitions_eq_filter' (w : ℕ) :
    distinctPartitions w = (Finset.Icc 1 w).powerset.filter fun J ↦ ∑ j ∈ J, j = w := by
  ext I; simp [mem_distinctPartitions]

/-- Explicit enumeration of the six level-2 sub-pattern combinations for `[0, 3, 5]`
(`main.tex:717-720`). -/
theorem exThreeSegZeroThreeFive_partitions :
    distinctPartitions 0 ×ˢ (distinctPartitions 3 ×ˢ distinctPartitions 5) =
      ({ (∅, {3}, {5}), (∅, {1, 2}, {5}), (∅, {3}, {1, 4}), (∅, {1, 2}, {1, 4}),
         (∅, {3}, {2, 3}), (∅, {1, 2}, {2, 3}) } :
          Finset (Finset ℕ × Finset ℕ × Finset ℕ)) := by
  rw [distinctPartitions_eq_filter' 0, distinctPartitions_eq_filter' 3,
    distinctPartitions_eq_filter' 5]
  decide

private lemma seg4_localOrder {r : Fin 8 → ℝ}
    (hr1 : |r 0| < |r 1| ∧ |r 1| < |r 2| ∧ |r 2| < |r 3|)
    (hr2 : |r 4| < |r 5| ∧ |r 5| < |r 6| ∧ |r 6| < |r 7|) :
    let S₁ : Finset (Fin 8) := {0, 1, 2, 3}
    let S₂ : Finset (Fin 8) := {4, 5, 6, 7}
    (∀ k : Fin S₁.card, ((localReliabilityOrder r S₁ k : Fin 8) : ℕ) = k.1) ∧
      (∀ k : Fin S₂.card, ((localReliabilityOrder r S₂ k : Fin 8) : ℕ) = k.1 + 4) := by
  intro S₁ S₂
  have hc1 : S₁.card = 4 := by decide
  have hc2 : S₂.card = 4 := by decide
  let e10 : Fin 4 ≃ S₁ :=
    { toFun := fun k ↦ ⟨⟨k.1, by omega⟩, by fin_cases k <;> simp [S₁]⟩
      invFun := fun x ↦ ⟨x.1.1, by
        have hx := x.2
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h <;> rw [h] <;> decide⟩
      left_inv := fun k ↦ Fin.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e1 : Fin S₁.card ≃ S₁ := (Fin.castOrderIso hc1).toEquiv.trans e10
  have hord1 : localReliabilityOrder r S₁ = e1 := by
    rw [localReliabilityOrder_eq_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hval ↦ ?_⟩
    · obtain ⟨i', rfl⟩ := (Fin.castOrderIso hc1.symm).surjective i
      obtain ⟨j', rfl⟩ := (Fin.castOrderIso hc1.symm).surjective j
      rw [(Fin.castOrderIso hc1.symm).le_iff_le] at hij
      change |r (e10 i')| ≤ |r (e10 j')|
      fin_cases i' <;> fin_cases j' <;> first | exact absurd hij (by decide) | exact le_rfl |
        (dsimp [e10]; linarith [hr1.1, hr1.2.1, hr1.2.2])
    · obtain ⟨i', rfl⟩ := (Fin.castOrderIso hc1.symm).surjective i
      obtain ⟨j', rfl⟩ := (Fin.castOrderIso hc1.symm).surjective j
      rw [(Fin.castOrderIso hc1.symm).le_iff_le]
      change |r (e10 i')| = |r (e10 j')| at hval
      fin_cases i' <;> fin_cases j' <;> first | exact iff_of_true le_rfl le_rfl |
        (exfalso; dsimp [e10] at hval; linarith [hr1.1, hr1.2.1, hr1.2.2])
  let e20 : Fin 4 ≃ S₂ :=
    { toFun := fun k ↦ ⟨⟨k.1 + 4, by omega⟩, by fin_cases k <;> simp [S₂]⟩
      invFun := fun x ↦ ⟨x.1.1 - 4, by
        have hx := x.2
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h <;> simp [h]⟩
      left_inv := fun k ↦ Fin.ext (by simp)
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h <;> simp [h])) }
  let e2 : Fin S₂.card ≃ S₂ := (Fin.castOrderIso hc2).toEquiv.trans e20
  have hord2 : localReliabilityOrder r S₂ = e2 := by
    rw [localReliabilityOrder_eq_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hval ↦ ?_⟩
    · obtain ⟨i', rfl⟩ := (Fin.castOrderIso hc2.symm).surjective i
      obtain ⟨j', rfl⟩ := (Fin.castOrderIso hc2.symm).surjective j
      rw [(Fin.castOrderIso hc2.symm).le_iff_le] at hij
      change |r (e20 i')| ≤ |r (e20 j')|
      fin_cases i' <;> fin_cases j' <;> first | exact absurd hij (by decide) | exact le_rfl |
        (dsimp [e20]; linarith [hr2.1, hr2.2.1, hr2.2.2])
    · obtain ⟨i', rfl⟩ := (Fin.castOrderIso hc2.symm).surjective i
      obtain ⟨j', rfl⟩ := (Fin.castOrderIso hc2.symm).surjective j
      rw [(Fin.castOrderIso hc2.symm).le_iff_le]
      change |r (e20 i')| = |r (e20 j')| at hval
      fin_cases i' <;> fin_cases j' <;> first | exact iff_of_true le_rfl le_rfl |
        (exfalso; dsimp [e20] at hval; linarith [hr2.1, hr2.2.1, hr2.2.2])
  exact ⟨fun k ↦ by rw [hord1]; rfl, fun k ↦ by rw [hord2]; rfl⟩

/-- Non-monotonicity of squared Euclidean distance along the segmented ORBGRAND order
`[3, 0], [4, 0], [1, 3], [5, 0]` (`main.tex:865-896`, `fig:ex_queries_seq`): the query `[1, 3]`
achieves strictly lower squared Euclidean distance than the earlier queries `[4, 0]` and `[3, 0]`,
while `[5, 0]` rises again above `[4, 0]`. -/
theorem segmentedOrder_sqEuclidDist_nonmonotone :
    let r : Fin 8 → ℝ := ![0.1, 0.2, 1.0, 2.0, -0.15, 0.25, -1.5, 2.5]
    let S : Fin 2 → Finset (Fin 8) := ![{0, 1, 2, 3}, {4, 5, 6, 7}]
    let z30 : ∀ t : Fin 2, Fin (S t).card → ZMod 2 := fun t k ↦
      if h : t = 0 then partToErrorVec (S 0).card {3} (Fin.cast (by rw [h]) k) else 0
    let z40 : ∀ t : Fin 2, Fin (S t).card → ZMod 2 := fun t k ↦
      if h : t = 0 then partToErrorVec (S 0).card {4} (Fin.cast (by rw [h]) k) else 0
    let z13 : ∀ t : Fin 2, Fin (S t).card → ZMod 2 := fun t k ↦
      if h : t = 0 then partToErrorVec (S 0).card {1} (Fin.cast (by rw [h]) k)
      else partToErrorVec (S 1).card {1, 2} (Fin.cast (by
        have ht1 : t = 1 := by
          fin_cases t
          · exact absurd rfl h
          · rfl
        rw [ht1]) k)
    let z50 : ∀ t : Fin 2, Fin (S t).card → ZMod 2 := fun t k ↦
      if h : t = 0 then partToErrorVec (S 0).card {1, 4} (Fin.cast (by rw [h]) k) else 0
    let e30 := assembleSegmentedPattern r S z30
    let e40 := assembleSegmentedPattern r S z40
    let e13 := assembleSegmentedPattern r S z13
    let e50 := assembleSegmentedPattern r S z50
    let dSq := fun e : Fin 8 → ZMod 2 ↦
      dist ((WithLp.equiv 2 (Fin 8 → ℝ)).symm r) (bpskVec (hardDemodVec r + e)) ^ 2
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      Finset.univ.biUnion S = Finset.univ ∧
      segmentedLogisticWeight z30 = 3 ∧
      segmentedLogisticWeight z40 = 4 ∧
      segmentedLogisticWeight z13 = 4 ∧
      segmentedLogisticWeight z50 = 5 ∧
      dSq e13 < dSq e30 ∧ dSq e30 < dSq e40 ∧ dSq e40 < dSq e50 := by
  intro r S z30 z40 z13 z50 e30 e40 e13 e50 dSq
  have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hcov : Finset.univ.biUnion S = Finset.univ := by decide
  have hr1 : |r 0| < |r 1| ∧ |r 1| < |r 2| ∧ |r 2| < |r 3| := by dsimp [r]; norm_num
  have hr2 : |r 4| < |r 5| ∧ |r 5| < |r 6| ∧ |r 6| < |r 7| := by dsimp [r]; norm_num
  obtain ⟨hord0, hord1⟩ := seg4_localOrder hr1 hr2
  have hord0' : ∀ k : Fin (S 0).card, ((localReliabilityOrder r (S 0) k : Fin 8) : ℕ) = k.1 :=
    hord0
  have hord1' : ∀ k : Fin (S 1).card, ((localReliabilityOrder r (S 1) k : Fin 8) : ℕ) = k.1 + 4 :=
    hord1
  have hc0 : (S 0).card = 4 := by decide
  have hc1 : (S 1).card = 4 := by decide
  have hz30_0 : z30 0 = partToErrorVec (S 0).card {3} := by funext k; dsimp [z30]
  have hz30_1 : z30 1 = 0 := by funext k; dsimp [z30]
  have hz40_0 : z40 0 = partToErrorVec (S 0).card {4} := by funext k; dsimp [z40]
  have hz40_1 : z40 1 = 0 := by funext k; dsimp [z40]
  have hz13_0 : z13 0 = partToErrorVec (S 0).card {1} := by funext k; dsimp [z13]
  have hz13_1 : z13 1 = partToErrorVec (S 1).card {1, 2} := by funext k; dsimp [z13]
  have hz50_0 : z50 0 = partToErrorVec (S 0).card {1, 4} := by funext k; dsimp [z50]
  have hz50_1 : z50 1 = 0 := by funext k; dsimp [z50]
  have hw30 : segmentedLogisticWeight z30 = 3 := by
    rw [segmentedLogisticWeight_def, Fin.sum_univ_two, hz30_0, hz30_1]
    have hs1 : ({3} : Finset ℕ) ⊆ Finset.Icc 1 (S 0).card := by rw [hc0]; decide
    rw [logisticWeight_partToErrorVec hs1, logisticWeight_zero]; decide
  have hw40 : segmentedLogisticWeight z40 = 4 := by
    rw [segmentedLogisticWeight_def, Fin.sum_univ_two, hz40_0, hz40_1]
    have hs1 : ({4} : Finset ℕ) ⊆ Finset.Icc 1 (S 0).card := by rw [hc0]; decide
    rw [logisticWeight_partToErrorVec hs1, logisticWeight_zero]; decide
  have hw13 : segmentedLogisticWeight z13 = 4 := by
    rw [segmentedLogisticWeight_def, Fin.sum_univ_two, hz13_0, hz13_1]
    have hs0 : ({1} : Finset ℕ) ⊆ Finset.Icc 1 (S 0).card := by rw [hc0]; decide
    have hs1 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (S 1).card := by rw [hc1]; decide
    rw [logisticWeight_partToErrorVec hs0, logisticWeight_partToErrorVec hs1]; decide
  have hw50 : segmentedLogisticWeight z50 = 5 := by
    rw [segmentedLogisticWeight_def, Fin.sum_univ_two, hz50_0, hz50_1]
    have hs1 : ({1, 4} : Finset ℕ) ⊆ Finset.Icc 1 (S 0).card := by rw [hc0]; decide
    rw [logisticWeight_partToErrorVec hs1, logisticWeight_zero]; decide
  have heval0 : ∀ (z : ∀ t : Fin 2, Fin (S t).card → ZMod 2) (k : ℕ) (hk : k < 4),
      assembleSegmentedPattern r S z ⟨k, by omega⟩ = z 0 ⟨k, by rw [hc0]; exact hk⟩ := by
    intro z k hk
    have hj : (⟨k, by omega⟩ : Fin 8) ∈ S 0 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        (dsimp [S]; decide)
    rw [assembleSegmentedPattern_apply_of_mem r hdisj z (t := 0) hj]
    congr 1
    apply (localReliabilityOrder r (S 0)).injective
    apply Subtype.ext; apply Fin.ext
    rw [Equiv.apply_symm_apply]
    exact (hord0' ⟨k, by rw [hc0]; exact hk⟩).symm
  have heval1 : ∀ (z : ∀ t : Fin 2, Fin (S t).card → ZMod 2) (k : ℕ) (hk : k < 4),
      assembleSegmentedPattern r S z ⟨k + 4, by omega⟩ = z 1 ⟨k, by rw [hc1]; exact hk⟩ := by
    intro z k hk
    have hj : (⟨k + 4, by omega⟩ : Fin 8) ∈ S 1 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        (dsimp [S]; decide)
    rw [assembleSegmentedPattern_apply_of_mem r hdisj z (t := 1) hj]
    congr 1
    apply (localReliabilityOrder r (S 1)).injective
    apply Subtype.ext; apply Fin.ext
    rw [Equiv.apply_symm_apply]
    exact (hord1' ⟨k, by rw [hc1]; exact hk⟩).symm
  have hd_eq : ∀ e : Fin 8 → ZMod 2,
      dSq e = ∑ j : Fin 8, (r j - bpskMod (hardDemod (r j) + e j)) ^ 2 := fun e ↦ by
    dsimp [dSq]; rw [EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.dist_eq, sq_abs, bpskVec_apply, Pi.add_apply, hardDemodVec_apply]
  have he30 : e30 = ![0, 0, 1, 0, 0, 0, 0, 0] := by
    ext j; fin_cases j
    · simpa [e30, hz30_0, partToErrorVec_apply] using heval0 z30 0 (by omega)
    · simpa [e30, hz30_0, partToErrorVec_apply] using heval0 z30 1 (by omega)
    · simpa [e30, hz30_0, partToErrorVec_apply] using heval0 z30 2 (by omega)
    · simpa [e30, hz30_0, partToErrorVec_apply] using heval0 z30 3 (by omega)
    · simpa [e30, hz30_1] using heval1 z30 0 (by omega)
    · simpa [e30, hz30_1] using heval1 z30 1 (by omega)
    · simpa [e30, hz30_1] using heval1 z30 2 (by omega)
    · simpa [e30, hz30_1] using heval1 z30 3 (by omega)
  have he40 : e40 = ![0, 0, 0, 1, 0, 0, 0, 0] := by
    ext j; fin_cases j
    · simpa [e40, hz40_0, partToErrorVec_apply] using heval0 z40 0 (by omega)
    · simpa [e40, hz40_0, partToErrorVec_apply] using heval0 z40 1 (by omega)
    · simpa [e40, hz40_0, partToErrorVec_apply] using heval0 z40 2 (by omega)
    · simpa [e40, hz40_0, partToErrorVec_apply] using heval0 z40 3 (by omega)
    · simpa [e40, hz40_1] using heval1 z40 0 (by omega)
    · simpa [e40, hz40_1] using heval1 z40 1 (by omega)
    · simpa [e40, hz40_1] using heval1 z40 2 (by omega)
    · simpa [e40, hz40_1] using heval1 z40 3 (by omega)
  have he13 : e13 = ![1, 0, 0, 0, 1, 1, 0, 0] := by
    ext j; fin_cases j
    · simpa [e13, hz13_0, partToErrorVec_apply] using heval0 z13 0 (by omega)
    · simpa [e13, hz13_0, partToErrorVec_apply] using heval0 z13 1 (by omega)
    · simpa [e13, hz13_0, partToErrorVec_apply] using heval0 z13 2 (by omega)
    · simpa [e13, hz13_0, partToErrorVec_apply] using heval0 z13 3 (by omega)
    · simpa [e13, hz13_1, partToErrorVec_apply] using heval1 z13 0 (by omega)
    · simpa [e13, hz13_1, partToErrorVec_apply] using heval1 z13 1 (by omega)
    · simpa [e13, hz13_1, partToErrorVec_apply] using heval1 z13 2 (by omega)
    · simpa [e13, hz13_1, partToErrorVec_apply] using heval1 z13 3 (by omega)
  have he50 : e50 = ![1, 0, 0, 1, 0, 0, 0, 0] := by
    ext j; fin_cases j
    · simpa [e50, hz50_0, partToErrorVec_apply] using heval0 z50 0 (by omega)
    · simpa [e50, hz50_0, partToErrorVec_apply] using heval0 z50 1 (by omega)
    · simpa [e50, hz50_0, partToErrorVec_apply] using heval0 z50 2 (by omega)
    · simpa [e50, hz50_0, partToErrorVec_apply] using heval0 z50 3 (by omega)
    · simpa [e50, hz50_1] using heval1 z50 0 (by omega)
    · simpa [e50, hz50_1] using heval1 z50 1 (by omega)
    · simpa [e50, hz50_1] using heval1 z50 2 (by omega)
    · simpa [e50, hz50_1] using heval1 z50 3 (by omega)
  have h13 : dSq e13 < dSq e30 := by
    rw [hd_eq, hd_eq, he13, he30, Fin.sum_univ_eight, Fin.sum_univ_eight]
    dsimp [r]; simp only [bpskMod_hardDemod_add, bipolarSgn_def]
    norm_num
  have h30 : dSq e30 < dSq e40 := by
    rw [hd_eq, hd_eq, he30, he40, Fin.sum_univ_eight, Fin.sum_univ_eight]
    dsimp [r]; simp only [bpskMod_hardDemod_add, bipolarSgn_def]
    norm_num
  have h40 : dSq e40 < dSq e50 := by
    rw [hd_eq, hd_eq, he40, he50, Fin.sum_univ_eight, Fin.sum_univ_eight]
    dsimp [r]; simp only [bpskMod_hardDemod_add, bipolarSgn_def]
    norm_num
  exact ⟨hdisj, hcov, hw30, hw40, hw13, hw50, h13, h30, h40⟩

/-! ### Section VI Expected Low-Reliability Count and Negative-`ρ` Ceiling Note -/

/-- Expected low-reliability symbol count `μ_e = L * 2 P(|r| < ε)` in a segment of length `L`
under BPSK `+1` over AWGN with variance `v` (`main.tex:905-907`). -/
noncomputable def expectedLowRelCount (L : ℕ) (v : ℝ≥0) (ε : ℝ) : ℝ :=
  (L : ℝ) * (2 * (ProbabilityTheory.gaussianReal 1 v).real {x : ℝ | |x| < ε})

/-- Definitional expansion of `expectedLowRelCount`. -/
theorem expectedLowRelCount_def (L : ℕ) (v : ℝ≥0) (ε : ℝ) :
    expectedLowRelCount L v ε =
      (L : ℝ) * (2 * (ProbabilityTheory.gaussianReal 1 v).real {x : ℝ | |x| < ε}) := by
  rw [expectedLowRelCount]

/-- Nonnegativity of `expectedLowRelCount`. -/
theorem expectedLowRelCount_nonneg (L : ℕ) (v : ℝ≥0) (ε : ℝ) :
    0 ≤ expectedLowRelCount L v ε := by
  rw [expectedLowRelCount_def]
  positivity

/-- Integral expression for `expectedLowRelCount` against `gaussianPDFReal 1 v` when `v ≠ 0`. -/
theorem expectedLowRelCount_eq_integral (L : ℕ) {v : ℝ≥0} (hv : v ≠ 0) (ε : ℝ) :
    expectedLowRelCount L v ε =
      (L : ℝ) * (2 * ∫ x in {x : ℝ | |x| < ε}, ProbabilityTheory.gaussianPDFReal 1 v x) := by
  rw [expectedLowRelCount_def, MeasureTheory.measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 1 hv {x : ℝ | |x| < ε},
    ENNReal.toReal_ofReal]
  exact MeasureTheory.setIntegral_nonneg
    (measurableSet_lt continuous_abs.measurable measurable_const)
    fun x _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 1 v x

/-- Strict positivity of `expectedLowRelCount L v ε` whenever `0 < L`, `0 < v`, and `0 < ε`. -/
theorem expectedLowRelCount_pos {L : ℕ} {v : ℝ≥0} {ε : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hε : 0 < ε) :
    0 < expectedLowRelCount L v ε := by
  have hv0 : v ≠ 0 := hv.ne'
  rw [expectedLowRelCount_def]
  refine mul_pos (Nat.cast_pos.mpr hL) (mul_pos (by norm_num) ?_)
  rw [MeasureTheory.measureReal_def]
  refine ENNReal.toReal_pos ?_ (MeasureTheory.measure_ne_top _ _)
  rw [ProbabilityTheory.gaussianReal_apply 1 hv0]
  refine ne_of_gt ?_
  rw [MeasureTheory.setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 1 v)]
  have hsupp : Function.support (ProbabilityTheory.gaussianPDF 1 v) = Set.univ := by
    ext x
    simp [(ProbabilityTheory.gaussianPDF_pos 1 hv0 x).ne']
  rw [hsupp, Set.univ_inter]
  have hsub : Set.Ioo (-ε) ε ⊆ {x : ℝ | |x| < ε} := fun x hx ↦ abs_lt.mpr hx
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
  rw [Real.volume_Ioo]
  simp only [ENNReal.ofReal_pos]
  linarith

/-- Integer ceiling counterpart of the Section VI sign typo (`main.tex:909-911`): when `aJ < aMax`,
`ρ < 0`, and `0 < μ`, both `Int.ceil` and `Nat.ceil` of `(aMax - aJ) / (ρ * μ)` are nonpositive,
and `ρ = 0` gives `tuningOffset = 0`. -/
theorem tuning_int_ceil_nonpos_of_neg_rho {aMax aJ ρ μ : ℝ}
    (ha : aJ < aMax) (hρ : ρ < 0) (hμ : 0 < μ) :
    Int.ceil ((aMax - aJ) / (ρ * μ)) ≤ 0 ∧ tuningOffset aMax aJ ρ μ = 0 ∧
      tuningOffset aMax aJ 0 μ = 0 := by
  have hdiv : (aMax - aJ) / (ρ * μ) < 0 :=
    div_neg_of_pos_of_neg (sub_pos.mpr ha) (mul_neg_of_neg_of_pos hρ hμ)
  refine ⟨Int.ceil_le.mpr (by simpa using hdiv.le), ?_, ?_⟩
  · rw [tuningOffset_def]; exact Nat.ceil_eq_zero.mpr hdiv.le
  · rw [tuningOffset_def, zero_mul, div_zero, Nat.ceil_zero]

/-! ### Section VII Complexity Analysis and Query Reduction -/

/-- Inhomogeneous-geometric PMF `P(X = m + 1) = (∏_{i < m} (1 - q i)) * q m` (`main.tex:961`). -/
def inhomGeomPMF (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Finset.range m, (1 - q i)) * q m

/-- Definitional expansion of `inhomGeomPMF`. -/
theorem inhomGeomPMF_def (q : ℕ → ℝ) (m : ℕ) :
    inhomGeomPMF q m = (∏ i ∈ Finset.range m, (1 - q i)) * q m := by
  rw [inhomGeomPMF]

/-- Survival probability `∏_{i < k} (1 - q i)` after `k` unsuccessful queries. -/
def inhomGeomSurvival (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 - q i)

/-- Definitional expansion of `inhomGeomSurvival`. -/
theorem inhomGeomSurvival_def (q : ℕ → ℝ) (k : ℕ) :
    inhomGeomSurvival q k = ∏ i ∈ Finset.range k, (1 - q i) := by
  rw [inhomGeomSurvival]

/-- Decoding success probability within abandonment threshold `B`:
`∑_{m < B} P(X = m + 1)`. -/
def inhomGeomTruncSuccessProb (q : ℕ → ℝ) (B : ℕ) : ℝ :=
  ∑ m ∈ Finset.range B, inhomGeomPMF q m

/-- Definitional expansion of `inhomGeomTruncSuccessProb`. -/
theorem inhomGeomTruncSuccessProb_def (q : ℕ → ℝ) (B : ℕ) :
    inhomGeomTruncSuccessProb q B = ∑ m ∈ Finset.range B, inhomGeomPMF q m := by
  rw [inhomGeomTruncSuccessProb]

/-- Truncated expected query count `E[min(X, B)]` with abandonment threshold `B`. -/
def inhomGeomTruncQueries (q : ℕ → ℝ) (B : ℕ) : ℝ :=
  ∑ m ∈ Finset.range B, ((m : ℝ) + 1) * inhomGeomPMF q m + (B : ℝ) * inhomGeomSurvival q B

/-- Definitional expansion of `inhomGeomTruncQueries`. -/
theorem inhomGeomTruncQueries_def (q : ℕ → ℝ) (B : ℕ) :
    inhomGeomTruncQueries q B =
      ∑ m ∈ Finset.range B, ((m : ℝ) + 1) * inhomGeomPMF q m + (B : ℝ) * inhomGeomSurvival q B := by
  rw [inhomGeomTruncQueries]

/-- Nonnegativity of `inhomGeomSurvival` when `q i ≤ 1` for `i < k`. -/
theorem inhomGeomSurvival_nonneg {q : ℕ → ℝ} {k : ℕ} (hq : ∀ i < k, q i ≤ 1) :
    0 ≤ inhomGeomSurvival q k := by
  rw [inhomGeomSurvival_def]
  exact Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hq i (Finset.mem_range.mp hi))

/-- Nonnegativity of `inhomGeomPMF` when `0 ≤ q i ≤ 1` for `i ≤ m`. -/
theorem inhomGeomPMF_nonneg {q : ℕ → ℝ} {m : ℕ} (hq0 : ∀ i ≤ m, 0 ≤ q i)
    (hq1 : ∀ i ≤ m, q i ≤ 1) :
    0 ≤ inhomGeomPMF q m := by
  rw [inhomGeomPMF_def]
  refine mul_nonneg ?_ (hq0 m le_rfl)
  exact Finset.prod_nonneg fun i hi ↦
    sub_nonneg.mpr (hq1 i (le_of_lt (Finset.mem_range.mp hi)))

/-- Pointwise dominance `q₁ ≤ q₂` reduces survival probability `inhomGeomSurvival q₂ k ≤
inhomGeomSurvival q₁ k`. -/
theorem inhomGeomSurvival_antitone_pointwise {q₁ q₂ : ℕ → ℝ} {k : ℕ}
    (hq₁ : ∀ i < k, q₁ i ≤ 1) (hq₂ : ∀ i < k, q₂ i ≤ 1) (hle : ∀ i < k, q₁ i ≤ q₂ i) :
    inhomGeomSurvival q₂ k ≤ inhomGeomSurvival q₁ k := by
  rw [inhomGeomSurvival_def, inhomGeomSurvival_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul (ih (fun i hi ↦ hq₁ i (by omega)) (fun i hi ↦ hq₂ i (by omega))
      (fun i hi ↦ hle i (by omega))) (sub_le_sub_left (hle k (by omega)) 1) ?_ ?_
    · exact sub_nonneg.mpr (hq₂ k (by omega))
    · exact Finset.prod_nonneg fun i hi ↦
        sub_nonneg.mpr (hq₁ i (by have := Finset.mem_range.mp hi; omega))

/-- Partition of unity up to threshold `B`: `inhomGeomTruncSuccessProb q B +
inhomGeomSurvival q B = 1`. -/
theorem inhomGeomTruncSuccessProb_add_survival (q : ℕ → ℝ) (B : ℕ) :
    inhomGeomTruncSuccessProb q B + inhomGeomSurvival q B = 1 := by
  induction B with
  | zero => simp [inhomGeomTruncSuccessProb_def, inhomGeomSurvival_def]
  | succ B ih =>
    rw [inhomGeomTruncSuccessProb_def, Finset.sum_range_succ, ← inhomGeomTruncSuccessProb_def,
      inhomGeomSurvival_def, Finset.prod_range_succ, ← inhomGeomSurvival_def, inhomGeomPMF_def,
      ← inhomGeomSurvival_def]
    linarith

/-- Increasing per-query success probabilities increases decoding success probability under
abandonment threshold `B` (`main.tex:966-975`, `fig:success_query`). -/
theorem inhomGeomTruncSuccessProb_mono {q₁ q₂ : ℕ → ℝ} {B : ℕ}
    (hq₁ : ∀ i < B, q₁ i ≤ 1) (hq₂ : ∀ i < B, q₂ i ≤ 1) (hle : ∀ i < B, q₁ i ≤ q₂ i) :
    inhomGeomTruncSuccessProb q₁ B ≤ inhomGeomTruncSuccessProb q₂ B := by
  have h1 := inhomGeomTruncSuccessProb_add_survival q₁ B
  have h2 := inhomGeomTruncSuccessProb_add_survival q₂ B
  have hs := inhomGeomSurvival_antitone_pointwise hq₁ hq₂ hle
  linarith

/-- Tail-sum identity for truncated expected query count:
`inhomGeomTruncQueries q B = ∑_{m < B} inhomGeomSurvival q m`. -/
theorem inhomGeomTruncQueries_eq_sum_survival (q : ℕ → ℝ) (B : ℕ) :
    inhomGeomTruncQueries q B = ∑ m ∈ Finset.range B, inhomGeomSurvival q m := by
  induction B with
  | zero => simp [inhomGeomTruncQueries_def]
  | succ B ih =>
    rw [inhomGeomTruncQueries_def, Finset.sum_range_succ, Finset.sum_range_succ,
      inhomGeomSurvival_def, Finset.prod_range_succ, ← inhomGeomSurvival_def, inhomGeomPMF_def,
      ← inhomGeomSurvival_def]
    have hstep : ∑ m ∈ Finset.range B, ((m : ℝ) + 1) * inhomGeomPMF q m =
        inhomGeomTruncQueries q B - (B : ℝ) * inhomGeomSurvival q B := by
      rw [inhomGeomTruncQueries_def]; ring
    rw [hstep, ih]
    push_cast
    ring

/-- Increasing per-query success probabilities decreases truncated expected query count
(`main.tex:960-965`). -/
theorem inhomGeomTruncQueries_antitone {q₁ q₂ : ℕ → ℝ} {B : ℕ}
    (hq₁ : ∀ i < B, q₁ i ≤ 1) (hq₂ : ∀ i < B, q₂ i ≤ 1) (hle : ∀ i < B, q₁ i ≤ q₂ i) :
    inhomGeomTruncQueries q₂ B ≤ inhomGeomTruncQueries q₁ B := by
  rw [inhomGeomTruncQueries_eq_sum_survival, inhomGeomTruncQueries_eq_sum_survival]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hmB : m < B := Finset.mem_range.mp hm
  exact inhomGeomSurvival_antitone_pointwise
    (fun i hi ↦ hq₁ i (hi.trans hmB)) (fun i hi ↦ hq₂ i (hi.trans hmB))
    (fun i hi ↦ hle i (hi.trans hmB))

/-- Deterministic query compression under filtering (`fig:success_query`): for `x ∈ L` satisfying
`P x = true`, the sum of the filtered index `(L.filter P).idxOf x` and the number of prefix
elements failing `P` equals `L.idxOf x`. -/
theorem queryPosition_filter_add_invalid {α : Type*} [BEq α] [LawfulBEq α]
    (P : α → Bool) :
    ∀ (L : List α) {x : α}, x ∈ L → P x = true →
      (L.filter P).idxOf x + ((L.take (L.idxOf x)).filter fun y ↦ !P y).length = L.idxOf x
  | [], _, hx, _ => by simp at hx
  | a :: xs, x, hx, hPx => by
    by_cases hax : a = x
    · subst hax
      simp [hPx]
    · have hxs : x ∈ xs := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have hbeq : (a == x) = false := beq_false_of_ne hax
      have ih := queryPosition_filter_add_invalid P xs hxs hPx
      have hidx : (a :: xs).idxOf x = xs.idxOf x + 1 := by simp [List.idxOf_cons, hbeq]
      rw [hidx, List.take_succ_cons]
      cases hPa : P a
      · simp [hPa]
        omega
      · simp [hPa, List.idxOf_cons, hbeq]
        omega

/-- Filtering out invalid candidate patterns weakly decreases (and strictly decreases when any
preceding pattern fails `P`) the query index of a valid codeword (`fig:success_query`). -/
theorem queryPosition_filter_le {α : Type*} [BEq α] [LawfulBEq α]
    (P : α → Bool) {L : List α} {x : α} (hx : x ∈ L) (hPx : P x = true) :
    (L.filter P).idxOf x ≤ L.idxOf x := by
  have h := queryPosition_filter_add_invalid P L hx hPx
  omega

/-- Concrete `fig:success_query` (`main.tex:966-975`) witness: among 16 candidate patterns with
abandonment threshold `b = 8`, the valid codeword at 1-based query 14 misses threshold `8`, while
filtering 7 preceding invalid patterns shifts it to 1-based query 7 `≤ 8`. -/
theorem figSuccessQuery_example :
    let validMask : List Bool :=
      [true, false, false, true, true, false, true, false,
       true, false, false, true, false, true, true, true]
    let candidates : List ℕ := List.range 16
    let P : ℕ → Bool := fun i ↦ validMask.getD i false
    14 > 8 ∧
      candidates.idxOf 13 + 1 = 14 ∧
      (candidates.filter P).idxOf 13 + 1 = 7 ∧
      ((candidates.take (candidates.idxOf 13)).filter fun y ↦ !P y).length = 7 ∧
      (candidates.filter P).idxOf 13 + 1 ≤ 8 := by
  decide

/-! ### Section VIII Parity-Filtered Level-2 Generator and Complete Pipeline -/

/-- Extension of `algDistParts` to every cardinality `t : ℕ` (`t = 0`, `t = 1`, `2 ≤ t`)
(`main.tex:983-989`). -/
def algDistPartsAllT (w t pMax : ℕ) : List (List ℕ) :=
  match t with
  | 0 => if w = 0 then [[]] else []
  | 1 => if 1 ≤ w ∧ w ≤ pMax then [[w]] else []
  | t' + 2 => algDistParts w (t' + 2) pMax

/-- Definitional expansion of `algDistPartsAllT`. -/
theorem algDistPartsAllT_def (w t pMax : ℕ) :
    algDistPartsAllT w t pMax =
      match t with
      | 0 => if w = 0 then [[]] else []
      | 1 => if 1 ≤ w ∧ w ≤ pMax then [[w]] else []
      | t' + 2 => algDistParts w (t' + 2) pMax := by
  cases t with
  | zero => rfl
  | succ t => cases t <;> rfl

/-- `algDistPartsAllT` contains no duplicate tuples. -/
theorem algDistPartsAllT_nodup (w t pMax : ℕ) : (algDistPartsAllT w t pMax).Nodup := by
  cases t with
  | zero => rw [algDistPartsAllT_def]; split_ifs <;> simp
  | succ t => cases t with
    | zero => rw [algDistPartsAllT_def]; split_ifs <;> simp
    | succ t' => rw [algDistPartsAllT_def]; exact algDistParts_nodup w (t' + 2) pMax

/-- Membership in `algDistPartsAllT w t pMax` characterizes `IsValidPartTuple w t pMax` for
all `t : ℕ`. -/
theorem mem_algDistPartsAllT_iff {w t pMax : ℕ} {p : List ℕ} :
    p ∈ algDistPartsAllT w t pMax ↔ IsValidPartTuple w t pMax p := by
  cases t with
  | zero =>
    rw [algDistPartsAllT_def, isValidPartTuple_iff, isValidUnboundedTuple_iff]
    simp only [List.length_eq_zero_iff]
    constructor
    · intro hp; split_ifs at hp with hw
      · rw [List.mem_singleton] at hp; subst hp; subst hw; simp
      · simp at hp
    · rintro ⟨⟨rfl, _, _, hsum⟩, _⟩; simp at hsum; simp [hsum.symm]
  | succ t => cases t with
    | zero =>
      rw [algDistPartsAllT_def, isValidPartTuple_iff, isValidUnboundedTuple_iff]
      dsimp only
      constructor
      · intro hp; split_ifs at hp with hw
        · rw [List.mem_singleton] at hp; subst hp
          refine ⟨⟨rfl, List.pairwise_singleton _ _, ?_, by simp⟩, ?_⟩
          · intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hw.1
          · intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hw.2
        · simp at hp
      · rintro ⟨⟨hlen, _, hpos, hsum⟩, hmax⟩
        have hlen1 : p.length = 1 := hlen
        rw [List.length_eq_one_iff] at hlen1
        rcases hlen1 with ⟨a, rfl⟩
        simp only [List.sum_singleton] at hsum; subst hsum
        have ha := hpos a (by simp)
        have ham := hmax a (by simp)
        simp [ha, ham]
    | succ t' =>
      rw [algDistPartsAllT_def]
      dsimp only
      exact mem_algDistParts_iff (by omega : 2 ≤ t' + 2)

/-- Parity-filtered level-2 generator enumerating all bounded distinct-part partitions of `w` with
parts `≤ pMax` whose cardinality has parity `b : ZMod 2` (`main.tex:983-989`). -/
def algDistPartsParity (w pMax : ℕ) (b : ZMod 2) : List (List ℕ) :=
  (List.range (w + 1)).flatMap fun t : ℕ ↦
    if (t : ZMod 2) = b then algDistPartsAllT w t pMax else []

/-- Definitional expansion of `algDistPartsParity`. -/
theorem algDistPartsParity_def (w pMax : ℕ) (b : ZMod 2) :
    algDistPartsParity w pMax b =
      (List.range (w + 1)).flatMap fun t : ℕ ↦
        if (t : ZMod 2) = b then algDistPartsAllT w t pMax else [] := by
  rw [algDistPartsParity]

/-- `algDistPartsParity w pMax b` contains no duplicate tuples. -/
theorem algDistPartsParity_nodup (w pMax : ℕ) (b : ZMod 2) :
    (algDistPartsParity w pMax b).Nodup := by
  rw [algDistPartsParity_def, List.nodup_flatMap]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · split_ifs
    · exact algDistPartsAllT_nodup w t pMax
    · exact List.nodup_nil
  · exact List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx1 hx2 ↦ by
      dsimp only at hx1 hx2
      split_ifs at hx1 hx2
      · have hlen1 := ((isValidUnboundedTuple_iff w _ _).mp
          ((isValidPartTuple_iff w _ pMax _).mp (mem_algDistPartsAllT_iff.mp hx1)).1).1
        have hlen2 := ((isValidUnboundedTuple_iff w _ _).mp
          ((isValidPartTuple_iff w _ pMax _).mp (mem_algDistPartsAllT_iff.mp hx2)).1).1
        have heq : (List.range (w + 1))[i] = (List.range (w + 1))[j] := hlen1.symm.trans hlen2
        simp only [List.getElem_range] at heq
        omega
      · simp at hx2
      · simp at hx1
      · simp at hx1

private lemma valid_length_le_weight {w t pMax : ℕ} {p : List ℕ}
    (hp : IsValidPartTuple w t pMax p) : t ≤ w := by
  rcases (isValidPartTuple_iff w t pMax p).mp hp with ⟨hu, _⟩
  rcases (isValidUnboundedTuple_iff w t p).mp hu with ⟨hlen, _, hpos, hsum⟩
  have h1 : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a rest ih =>
      have ha : 1 ≤ a := hl a (by simp)
      have hr : rest.length ≤ rest.sum := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      simp only [List.length_cons, List.sum_cons]
      omega
  have hps := h1 p hpos
  omega

/-- Membership in `algDistPartsParity w pMax b` characterizes valid bounded distinct-part tuples
whose number of parts has parity `b : ZMod 2`. -/
theorem mem_algDistPartsParity_iff {w pMax : ℕ} {b : ZMod 2} {p : List ℕ} :
    p ∈ algDistPartsParity w pMax b ↔
      ∃ t : ℕ, (t : ZMod 2) = b ∧ IsValidPartTuple w t pMax p := by
  rw [algDistPartsParity_def, List.mem_flatMap]
  constructor
  · rintro ⟨t, _, hp⟩
    split_ifs at hp with ht
    · exact ⟨t, ht, mem_algDistPartsAllT_iff.mp hp⟩
    · simp at hp
  · rintro ⟨t, ht, hp⟩
    have htw : t ≤ w := valid_length_le_weight hp
    refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
    simp only [ht, ↓reduceIte, mem_algDistPartsAllT_iff]
    exact hp

/-- Bijection between `algDistPartsParity w pMax b` and parity-`b` subsets in
`distinctPartitionsBounded w pMax`. -/
def algDistPartsParity_equiv (w pMax : ℕ) (b : ZMod 2) :
    {p : List ℕ // p ∈ algDistPartsParity w pMax b} ≃
      {I : Finset ℕ // I ∈ distinctPartitionsBounded w pMax ∧ (I.card : ZMod 2) = b} where
  toFun p :=
    have hm := mem_algDistPartsParity_iff.mp p.2
    have hpt := hm.choose_spec.2
    have hp := (isValidUnboundedTuple_iff _ _ _).mp ((isValidPartTuple_iff _ _ _ _).mp hpt).1
    have hmax := ((isValidPartTuple_iff _ _ _ _).mp hpt).2
    ⟨p.1.toFinset, by
      rw [mem_distinctPartitionsBounded]
      refine ⟨⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · rw [List.mem_toFinset] at hx
        exact Finset.mem_Icc.mpr ⟨hp.2.2.1 x hx, le_min (hp.2.2.2 ▸ List.le_sum_of_mem hx)
          (hmax x hx)⟩
      · simpa [List.map_id, hp.2.2.2] using List.sum_toFinset id hp.2.1.nodup
      · rw [List.toFinset_card_of_nodup hp.2.1.nodup, hp.1]
        exact hm.choose_spec.1⟩
  invFun I :=
    ⟨I.1.sort (· ≤ ·), by
      rw [mem_algDistPartsParity_iff]
      obtain ⟨hI_mem, hI_par⟩ := I.2
      rw [mem_distinctPartitionsBounded] at hI_mem
      have hsort_nd := I.1.sort_nodup (· ≤ ·)
      have hsort_le := I.1.pairwise_sort (· ≤ ·)
      refine ⟨I.1.card, hI_par, (isValidPartTuple_iff _ _ _ _).mpr
        ⟨(isValidUnboundedTuple_iff _ _ _).mpr ⟨Finset.length_sort _, ?_, ?_, ?_⟩, ?_⟩⟩
      · rw [List.pairwise_iff_getElem]; intro i j hi hj hij
        exact lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hsort_le) i j hi hj hij)
          ((List.pairwise_iff_getElem.mp hsort_nd) i j hi hj hij)
      · intro x hx; rw [Finset.mem_sort] at hx
        exact (Finset.mem_Icc.mp (hI_mem.1 hx)).1
      · have hs := List.sum_toFinset id hsort_nd
        rw [List.map_id, Finset.sort_toFinset] at hs
        simpa [← hs] using hI_mem.2
      · intro x hx; rw [Finset.mem_sort] at hx
        exact le_trans (Finset.mem_Icc.mp (hI_mem.1 hx)).2 (min_le_right _ _)⟩
  left_inv p := by
    apply Subtype.ext
    have hp := (isValidUnboundedTuple_iff _ _ _).mp
      ((isValidPartTuple_iff _ _ _ _).mp (mem_algDistPartsParity_iff.mp p.2).choose_spec.2).1
    have hnd1 := p.1.toFinset.sort_nodup (· ≤ ·)
    have hnd2 := hp.2.1.nodup
    have hperm : (p.1.toFinset.sort (· ≤ ·)).Perm p.1 := by
      rw [List.perm_iff_count]; intro a; by_cases ha : a ∈ p.1
      · rw [List.count_eq_one_of_mem hnd1 (by simpa [Finset.mem_sort] using ha),
          List.count_eq_one_of_mem hnd2 ha]
      · rw [List.count_eq_zero_of_not_mem (by simpa [Finset.mem_sort] using ha),
          List.count_eq_zero_of_not_mem ha]
    exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba)
      (p.1.toFinset.pairwise_sort (· ≤ ·)) (hp.2.1.imp le_of_lt)
  right_inv I := by
    apply Subtype.ext
    exact Finset.sort_toFinset I.1 (· ≤ ·)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [(left; rfl); (right; rfl)]

/-- Even and odd parity-filtered level-2 lists partition `distinctPartitionsBounded w pMax`
(`main.tex:984`). -/
theorem algDistPartsParity_card_split (w pMax : ℕ) :
    (algDistPartsParity w pMax 0).length + (algDistPartsParity w pMax 1).length =
      (distinctPartitionsBounded w pMax).card := by
  classical
  have hcard : ∀ b : ZMod 2, (algDistPartsParity w pMax b).length =
      ((distinctPartitionsBounded w pMax).filter fun I ↦ (I.card : ZMod 2) = b).card := by
    intro b
    let e1 : {p : List ℕ // p ∈ algDistPartsParity w pMax b} ≃
        {p : List ℕ // p ∈ (algDistPartsParity w pMax b).toFinset} :=
      Equiv.subtypeEquivRight fun _ ↦ (List.mem_toFinset).symm
    let e2 : {I : Finset ℕ // I ∈ distinctPartitionsBounded w pMax ∧ (I.card : ZMod 2) = b} ≃
        {I : Finset ℕ // I ∈ (distinctPartitionsBounded w pMax).filter
          fun I ↦ (I.card : ZMod 2) = b} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter]
    have h := Fintype.card_congr (e1.symm.trans ((algDistPartsParity_equiv w pMax b).trans e2))
    rw [Fintype.card_coe, Fintype.card_coe,
      List.toFinset_card_of_nodup (algDistPartsParity_nodup w pMax b)] at h
    exact h
  have hfil : ((distinctPartitionsBounded w pMax).filter fun I ↦ (I.card : ZMod 2) = 1) =
      ((distinctPartitionsBounded w pMax).filter fun I ↦ ¬ ((I.card : ZMod 2) = 0)) := by
    refine Finset.filter_congr fun I _ ↦ ?_
    rcases zmod2_cases (I.card : ZMod 2) with h | h <;> simp [h]
  rw [hcard 0, hcard 1, hfil, Finset.card_filter_add_card_filter_not]

/-! ### End-to-End Segmented GRAND Pipeline and Joint Non-Vacuity Witness -/

/-- End-to-end segmented GRAND characterization integrating: (1) syndrome membership and `2^(n-p)`
search-space cardinality, (2) two-level segmented reliability assembly and unique valid pattern base
with `minBaseWeight ≤ segmentedLogisticWeight`, (3) parity-filtered level-2 generation of every
active segment sub-pattern, and (4) AWGN maximum-likelihood equivalence via squared Euclidean
distance minimization. -/
theorem segmentedGRAND_complete_pipeline {m n p : ℕ} {N₀ : ℝ≥0} (hN₀ : 0 < (N₀ : ℝ))
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (rows : Fin p → Fin m)
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (rowSupport H (rows t₁)) (rowSupport H (rows t₂)))
    (hcov : Finset.univ.biUnion (fun t ↦ rowSupport H (rows t)) = Finset.univ)
    (hne : ∀ t : Fin p, (rowSupport H (rows t)).Nonempty)
    (r : EuclideanSpace ℝ (Fin n)) :
    let rVec : Fin n → ℝ := fun i ↦ r i
    let segs : Fin p → Finset (Fin n) := fun t ↦ rowSupport H (rows t)
    let θ := hardDemodVec rVec
    let s : Fin p → ZMod 2 := fun t ↦ (H *ᵥ θ) (rows t)
    p ≤ n ∧
      (constrainedSearchSpace H rows s).card = 2 ^ (n - p) ∧
      (∀ e : Fin n → ZMod 2, θ + e ∈ C →
        e ∈ constrainedSearchSpace H rows s ∧
          ∃! zSeg : ∀ t : Fin p, Fin (segs t).card → ZMod 2,
            assembleSegmentedPattern rVec segs zSeg = e ∧
            ∃! f : Fin p → Bool,
              f ∈ validPatternBases s ∧
              IsValidSubweights s f (fun t ↦ logisticWeight (zSeg t)) ∧
              minBaseWeight s f ≤ ∑ t : Fin p, logisticWeight (zSeg t) ∧
              (∀ t : Fin p, ((errorVecToPart (zSeg t)).sort (· ≤ ·)) ∈
                algDistPartsParity (logisticWeight (zSeg t)) (segs t).card (s t))) ∧
      (∀ cHat : Fin n → ZMod 2,
        (∀ c ∈ C, awgnCondLikelihood N₀ r c ≤ awgnCondLikelihood N₀ r cHat) ↔
          (∀ c ∈ C, dist r (bpskVec cHat) ^ 2 ≤ dist r (bpskVec c) ^ 2)) := by
  intro rVec segs θ s
  obtain ⟨hp_le, hcard⟩ := constrainedSearchSpace_card H rows s hdisj hne
  refine ⟨hp_le, hcard, ?_, ?_⟩
  · intro e heC
    have hsyndrome : H *ᵥ e = H *ᵥ θ := (codeword_mem_iff_syndrome hH θ e).mp heC
    have heMem : e ∈ constrainedSearchSpace H rows s := mem_constrainedSearchSpace.mpr fun t ↦ by
      simp [s, hsyndrome]
    obtain ⟨z₀, hz₀⟩ := assembleSegmentedPattern_surjective rVec hdisj hcov e
    refine ⟨heMem, z₀, ⟨hz₀, ?_⟩, ?_⟩
    · have hpar : ∀ t : Fin p, (hammingNorm (z₀ t) : ZMod 2) = s t := by
        intro t
        have hz := zmod_card_supportFinset_inter_assembleSegmentedPattern rVec hdisj z₀ t
        rw [hz₀] at hz
        have hmem := mem_constrainedSearchSpace_iff_card.mp heMem t
        change ((errorSubpattern (segs t) e).card : ZMod 2) = s t at hmem
        have hinter : supportFinset e ∩ segs t = errorSubpattern (segs t) e := by
          rw [errorSubpattern_def, Finset.inter_comm]
        rw [← hinter] at hmem
        dsimp only [segs] at hmem
        rw [hz] at hmem
        exact hmem
      obtain ⟨f, ⟨hf_mem, hf0, hf1, _⟩, huniq_f⟩ := twoLevel_decomposition s z₀ hpar
      have hsw : IsValidSubweights s f (fun t ↦ logisticWeight (z₀ t)) := by
        rw [isValidSubweights_iff]
        refine ⟨mem_validPatternBases.mp hf_mem, fun t ↦ ?_⟩
        cases hft : f t
        · simp [hf0 t hft]
        · simp [hf1 t hft]
      have hmin : minBaseWeight s f ≤ ∑ t : Fin p, logisticWeight (z₀ t) :=
        (twoLevel_def4_decomposition hsw).2.1
      refine ⟨f, ⟨hf_mem, hsw, hmin, fun t ↦ ?_⟩, ?_⟩
      · rw [mem_algDistPartsParity_iff]
        let I := errorVecToPart (z₀ t)
        have hImem := errorVecToPart_mem_distinctPartitionsBounded (z₀ t)
        have hsort_nd := I.sort_nodup (· ≤ ·)
        have hsort_le := I.pairwise_sort (· ≤ ·)
        have hIsub : I ⊆ Finset.Icc 1 (segs t).card := fun j hj ↦
          Finset.Icc_subset_Icc_right (min_le_right _ _)
            ((mem_distinctPartitionsBounded.mp hImem).1 hj)
        have hcardI : (I.card : ZMod 2) = s t := by
          rw [← hammingNorm_partToErrorVec hIsub, partToErrorVec_errorVecToPart, hpar t]
        refine ⟨I.card, hcardI, (isValidPartTuple_iff _ _ _ _).mpr
          ⟨(isValidUnboundedTuple_iff _ _ _).mpr ⟨Finset.length_sort _, ?_, ?_, ?_⟩, ?_⟩⟩
        · rw [List.pairwise_iff_getElem]; intro i j hi hj hij
          exact lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hsort_le) i j hi hj hij)
            ((List.pairwise_iff_getElem.mp hsort_nd) i j hi hj hij)
        · intro x hx; rw [Finset.mem_sort] at hx
          exact (Finset.mem_Icc.mp (hIsub hx)).1
        · have hs := List.sum_toFinset id hsort_nd
          rw [List.map_id, Finset.sort_toFinset] at hs
          rw [← hs]
          change ∑ j ∈ errorVecToPart (z₀ t), j = logisticWeight (z₀ t)
          exact sum_errorVecToPart (z₀ t)
        · intro x hx; rw [Finset.mem_sort] at hx
          exact (Finset.mem_Icc.mp (hIsub hx)).2
      · intro f' ⟨hf'_mem, hf'_sw, _, _⟩
        rw [isValidSubweights_iff] at hf'_sw
        refine huniq_f f' ⟨hf'_mem, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
        · have h := hf'_sw.2 t; simpa [ht] using h
        · have h := hf'_sw.2 t; simpa [ht] using h
        · rw [segmentedLogisticWeight_def]
    · intro z' ⟨hz'_eq, _⟩
      exact assembleSegmentedPattern_injective rVec hdisj (hz'_eq.trans hz₀.symm)
  · intro cHat
    exact mlDecode_iff_min_sqDist hN₀ C r cHat

/-- Joint non-vacuity witness for `segmentedGRAND_complete_pipeline` on the worked three-segment
linear code (`exH1SubsetH2_linearCode`) and received vector `exLocalReceived` with `N₀ = 1 > 0`. -/
theorem segmentedGRAND_nonvacuity_witness :
    let H₀ : Matrix (Fin 3) (Fin 8) (ZMod 2) := Matrix.of ![exH1, exH2, exH3]
    let C : LinearCode (ZMod 2) (Fin 8) := H₀.checkedBy
    let H₁ : Matrix (Fin 3) (Fin 8) (ZMod 2) := addRow (addRow H₀ 0 1) 2 1
    let r : EuclideanSpace ℝ (Fin 8) := (WithLp.equiv 2 (Fin 8 → ℝ)).symm exLocalReceived
    let θ := hardDemodVec fun i ↦ r i
    let e : Fin 8 → ZMod 2 := ![0, 1, 0, 0, 0, 1, 0, 0]
    (0 : ℝ) < ((1 : ℝ≥0) : ℝ) ∧
      C.IsParityCheckMatrix H₁ ∧
      (Pairwise fun t₁ t₂ : Fin 3 ↦ Disjoint (rowSupport H₁ t₁) (rowSupport H₁ t₂)) ∧
      Finset.univ.biUnion (fun t : Fin 3 ↦ rowSupport H₁ t) = Finset.univ ∧
      (∀ t : Fin 3, (rowSupport H₁ t).Nonempty) ∧
      (constrainedSearchSpace H₁ id (fun t ↦ (H₁ *ᵥ θ) t)).card = 32 ∧
      θ + e ∈ C := by
  intro H₀ C H₁ r θ e
  obtain ⟨_, hPCM1, hli, hdisj, _⟩ := exH1SubsetH2_linearCode
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hH₁0 : H₁ 0 = exH1 + exH2 := by
    change addRow (addRow H₀ 0 1) 2 1 0 = exH1 + exH2
    rw [addRow_apply_of_ne (addRow H₀ 0 1) h02, addRow_apply_self H₀ 0 1]; rfl
  have hH₁1 : H₁ 1 = exH2 := by
    change addRow (addRow H₀ 0 1) 2 1 1 = exH2
    rw [addRow_apply_of_ne (addRow H₀ 0 1) h12, addRow_apply_of_ne H₀ h10]; rfl
  have hH₁2 : H₁ 2 = exH3 + exH2 := by
    change addRow (addRow H₀ 0 1) 2 1 2 = exH3 + exH2
    rw [addRow_apply_self (addRow H₀ 0 1) 2 1, addRow_apply_of_ne H₀ h20,
      addRow_apply_of_ne H₀ h10]; rfl
  have hcov : Finset.univ.biUnion (fun t : Fin 3 ↦ rowSupport H₁ t) = Finset.univ := by
    have hex := exH1SubsetH2
    have hU : supportFinset (exH1 + exH2) ∪ supportFinset exH2 ∪ supportFinset (exH3 + exH2) =
        Finset.univ := hex.2.2.2.2.2.2.2.1
    rw [← hU]
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, rowSupport_def, Finset.mem_union]
    constructor
    · rintro ⟨t, ht⟩
      fin_cases t <;> [exact Or.inl (Or.inl (by simpa [hH₁0] using ht));
        exact Or.inl (Or.inr (by simpa [hH₁1] using ht));
        exact Or.inr (by simpa [hH₁2] using ht)]
    · rintro ((h0 | h1) | h2)
      · exact ⟨0, by simpa [hH₁0] using h0⟩
      · exact ⟨1, by simpa [hH₁1] using h1⟩
      · exact ⟨2, by simpa [hH₁2] using h2⟩
  have hne : ∀ t : Fin 3, (rowSupport H₁ t).Nonempty :=
    fun t ↦ rowSupport_nonempty_of_linearIndependent hli t
  have hcard : (constrainedSearchSpace H₁ id (fun t ↦ (H₁ *ᵥ θ) t)).card = 32 := by
    simpa using (constrainedSearchSpace_card H₁ id (fun t ↦ (H₁ *ᵥ θ) t) hdisj hne).2
  have hθ : θ = ![0, 1, 0, 0, 1, 1, 0, 1] := by
    ext i
    dsimp only [θ]
    rw [hardDemodVec_apply]
    fin_cases i <;>
      · dsimp only [r]
        rw [exLocalReceived_def]
        first
        | exact hardDemod_of_nonneg (by norm_num)
        | exact hardDemod_of_neg (by norm_num)
  have hmem : θ + e ∈ C := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hPCM1, hθ]
    ext t
    fin_cases t
    · change (H₁ 0) ⬝ᵥ (![0, 1, 0, 0, 1, 1, 0, 1] + e) = 0
      rw [hH₁0, exH1_def, exH2_def]
      decide
    · change (H₁ 1) ⬝ᵥ (![0, 1, 0, 0, 1, 1, 0, 1] + e) = 0
      rw [hH₁1, exH2_def]
      decide
    · change (H₁ 2) ⬝ᵥ (![0, 1, 0, 0, 1, 1, 0, 1] + e) = 0
      rw [hH₁2, exH3_def, exH2_def]
      decide
  exact ⟨by norm_num, hPCM1, hdisj, hcov, hne, hcard, hmem⟩

end Papers.arxiv_2305_14892

end
