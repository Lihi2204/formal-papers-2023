module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2310_19369.BasisAggregation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Regime Hourly Value Function, Jensen Subadditivity, and ED Bridge

Closed-form merit-order value function for single-bus wind–thermal–NSP Economic Dispatch,
cluster-level Jensen subadditivity, exactness characterization in terms of homogeneous basis
regimes, and exact objective-value bridges to `IsEdHourlyOptimal`, `IsEdFullOptimal`, and
`IsEdAggWeightedOptimal` from Sections II-A–II-B
of Cardona-Vasquez, Klatzer, and Wogrin (`arXiv:2310.19369v1`).

## Main declarations

- `Papers.arxiv_2310_19369.threeRegimeHourlyCost`,
  `Papers.arxiv_2310_19369.threeRegimeHourlyCost_eq_max`,
  `Papers.arxiv_2310_19369.threeRegimeHourlyCost_le_dispatch`,
  `Papers.arxiv_2310_19369.exists_dispatch_eq_threeRegimeHourlyCost`,
  `Papers.arxiv_2310_19369.isLeast_threeRegimeHourlyCost`.
- `Papers.arxiv_2310_19369.clusterAvg`, `Papers.arxiv_2310_19369.fullThreeRegimeCost`,
  `Papers.arxiv_2310_19369.aggregatedThreeRegimeCost`,
  `Papers.arxiv_2310_19369.isLeast_aggregatedThreeRegimeCost`,
  `Papers.arxiv_2310_19369.card_mul_threeRegimeHourlyCost_clusterAvg_le`,
  `Papers.arxiv_2310_19369.aggregatedThreeRegimeCost_le_fullThreeRegimeCost`,
  `Papers.arxiv_2310_19369.threeRegimeIndex`,
  `Papers.arxiv_2310_19369.threeRegime_cluster_zero_error_iff`,
  `Papers.arxiv_2310_19369.threeRegime_cluster_zero_error_iff_pairwise`.
- `Papers.arxiv_2310_19369.edHourlyObj_eq_threeRegimeHourlyCost_of_isEdHourlyOptimal`,
  `Papers.arxiv_2310_19369.edFullObj_eq_fullThreeRegimeCost_of_isEdFullOptimal`,
  `Papers.arxiv_2310_19369.edAggWeightedObj_eq_aggregatedThreeRegimeCost`,
  `Papers.arxiv_2310_19369.exists_isEdFullOptimal_threeRegime`.

## Source correspondence

- `bare_jrnl.tex`, Sections II-A–II-B (`\label{ssec:prevED}`, lines 660–696): closed-form
  3-regime cost value function, Jensen
  subadditivity, cluster regime characterization, and equivalence with `(1)`–`(2)`.

## Formalization Notes

None (uses the repaired weighted objective `edAggWeightedObj` from `BasisAggregation.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Three-regime hourly dispatch value function and LP optimality -/

/-- Exact minimum hourly dispatch cost for single-bus Economic Dispatch with one wind generator
(cost `cW`, availability `wMax`), one thermal generator (cost `cT`, capacity `capT`, minimum
output `0`), non-supplied power (cost `cNsp`), and demand `D`. -/
def threeRegimeHourlyCost (cW cT cNsp capT wMax D : ℝ) : ℝ :=
  cW * min D wMax + cT * min (max (D - wMax) 0) capT + cNsp * max (D - wMax - capT) 0

/-- Unfolding identity for `threeRegimeHourlyCost`. -/
theorem threeRegimeHourlyCost_def (cW cT cNsp capT wMax D : ℝ) :
    threeRegimeHourlyCost cW cT cNsp capT wMax D =
      cW * min D wMax + cT * min (max (D - wMax) 0) capT + cNsp * max (D - wMax - capT) 0 :=
  rfl

/-- Under `D ≤ wMax` and `0 ≤ capT`, only wind power is dispatched, giving `cW * D`. -/
theorem threeRegimeHourlyCost_of_le_wMax {cW cT cNsp capT wMax D : ℝ}
    (hDw : D ≤ wMax) (hcap : 0 ≤ capT) :
    threeRegimeHourlyCost cW cT cNsp capT wMax D = cW * D := by
  rw [threeRegimeHourlyCost_def, min_eq_left hDw, max_eq_right (sub_nonpos.mpr hDw),
    min_eq_left hcap, max_eq_right (by linarith)]
  ring

/-- Under `wMax ≤ D ≤ wMax + capT`, wind produces at `wMax` and thermal serves `D - wMax`. -/
theorem threeRegimeHourlyCost_of_wMax_le_of_le_add {cW cT cNsp capT wMax D : ℝ}
    (hwD : wMax ≤ D) (hDcap : D ≤ wMax + capT) :
    threeRegimeHourlyCost cW cT cNsp capT wMax D = cW * wMax + cT * (D - wMax) := by
  rw [threeRegimeHourlyCost_def, min_eq_right hwD, max_eq_left (sub_nonneg.mpr hwD),
    min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

/-- Under `wMax + capT ≤ D` and `0 ≤ capT`, wind and thermal are at capacity and `D - wMax - capT`
is unserved. -/
theorem threeRegimeHourlyCost_of_add_le {cW cT cNsp capT wMax D : ℝ}
    (hcap : 0 ≤ capT) (hcapD : wMax + capT ≤ D) :
    threeRegimeHourlyCost cW cT cNsp capT wMax D =
      cW * wMax + cT * capT + cNsp * (D - wMax - capT) := by
  rw [threeRegimeHourlyCost_def, min_eq_right (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Representation of `threeRegimeHourlyCost` as the pointwise maximum of three affine
functionals corresponding to the three merit-order Simplex bases. -/
theorem threeRegimeHourlyCost_eq_max {cW cT cNsp capT wMax D : ℝ}
    (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) :
    threeRegimeHourlyCost cW cT cNsp capT wMax D =
      max (cW * D) (max (cW * wMax + cT * (D - wMax))
        (cW * wMax + cT * capT + cNsp * (D - wMax - capT))) := by
  have hWN : cW ≤ cNsp := hWT.trans hTN
  rcases le_total D wMax with hDw | hwD
  · rw [threeRegimeHourlyCost_of_le_wMax hDw hcap]
    have h12 : cW * wMax + cT * (D - wMax) ≤ cW * D := by nlinarith
    have h13 : cW * wMax + cT * capT + cNsp * (D - wMax - capT) ≤ cW * D := by nlinarith
    rw [max_eq_left (max_le h12 h13)]
  · rcases le_total D (wMax + capT) with hDcap | hcapD
    · rw [threeRegimeHourlyCost_of_wMax_le_of_le_add hwD hDcap]
      have h21 : cW * D ≤ cW * wMax + cT * (D - wMax) := by nlinarith
      have h23 : cW * wMax + cT * capT + cNsp * (D - wMax - capT) ≤
          cW * wMax + cT * (D - wMax) := by nlinarith
      rw [max_eq_left h23, max_eq_right h21]
    · rw [threeRegimeHourlyCost_of_add_le hcap hcapD]
      have h31 : cW * D ≤ cW * wMax + cT * capT + cNsp * (D - wMax - capT) := by nlinarith
      have h32 : cW * wMax + cT * (D - wMax) ≤
          cW * wMax + cT * capT + cNsp * (D - wMax - capT) := by nlinarith
      rw [max_eq_right h32, max_eq_right h31]

/-- Any feasible single-hour dispatch `(pW, pT, nsp)` has cost at least `threeRegimeHourlyCost`. -/
theorem threeRegimeHourlyCost_le_dispatch {cW cT cNsp capT wMax D pW pT nsp : ℝ}
    (hpW_le : pW ≤ wMax) (hpT0 : 0 ≤ pT) (hpT_le : pT ≤ capT) (hnsp0 : 0 ≤ nsp)
    (hbal : pW + pT + nsp = D) (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) :
    threeRegimeHourlyCost cW cT cNsp capT wMax D ≤ cW * pW + cT * pT + cNsp * nsp := by
  rw [threeRegimeHourlyCost_eq_max hcap hWT hTN]
  have hWN : cW ≤ cNsp := hWT.trans hTN
  have h1 : cW * D ≤ cW * pW + cT * pT + cNsp * nsp := by
    have hmulT : cW * pT ≤ cT * pT := mul_le_mul_of_nonneg_right hWT hpT0
    have hmulN : cW * nsp ≤ cNsp * nsp := mul_le_mul_of_nonneg_right hWN hnsp0
    have hbal' : cW * D = cW * pW + cW * pT + cW * nsp := by rw [← hbal]; ring
    linarith
  have h2 : cW * wMax + cT * (D - wMax) ≤ cW * pW + cT * pT + cNsp * nsp := by
    have hdiff : 0 ≤ (cT - cW) * (wMax - pW) :=
      mul_nonneg (sub_nonneg.mpr hWT) (sub_nonneg.mpr hpW_le)
    have hmulN : cT * nsp ≤ cNsp * nsp := mul_le_mul_of_nonneg_right hTN hnsp0
    have hid : cW * wMax + cT * (D - wMax) =
        cW * pW + cT * pT + cT * nsp - (cT - cW) * (wMax - pW) := by
      rw [← hbal]; ring
    linarith
  have h3 : cW * wMax + cT * capT + cNsp * (D - wMax - capT) ≤ cW * pW + cT * pT + cNsp * nsp := by
    have hdiffW : 0 ≤ (cNsp - cW) * (wMax - pW) :=
      mul_nonneg (sub_nonneg.mpr hWN) (sub_nonneg.mpr hpW_le)
    have hdiffT : 0 ≤ (cNsp - cT) * (capT - pT) :=
      mul_nonneg (sub_nonneg.mpr hTN) (sub_nonneg.mpr hpT_le)
    have hid : cW * wMax + cT * capT + cNsp * (D - wMax - capT) =
        cW * pW + cT * pT + cNsp * nsp - (cNsp - cW) * (wMax - pW) - (cNsp - cT) * (capT - pT) := by
      rw [← hbal]; ring
    linarith
  exact max_le h1 (max_le h2 h3)

/-- Merit-order dispatch realizes `threeRegimeHourlyCost` feasibly whenever `0 ≤ D`, `0 ≤ wMax`,
and `0 ≤ capT`. -/
theorem exists_dispatch_eq_threeRegimeHourlyCost {cW cT cNsp capT wMax D : ℝ}
    (hD : 0 ≤ D) (hwMax : 0 ≤ wMax) (hcap : 0 ≤ capT) :
    ∃ pW pT nsp : ℝ,
      0 ≤ pW ∧ pW ≤ wMax ∧ 0 ≤ pT ∧ pT ≤ capT ∧ 0 ≤ nsp ∧ pW + pT + nsp = D ∧
        cW * pW + cT * pT + cNsp * nsp = threeRegimeHourlyCost cW cT cNsp capT wMax D := by
  refine ⟨min D wMax, min (max (D - wMax) 0) capT, max (D - wMax - capT) 0,
    le_min hD hwMax, min_le_right D wMax, le_min (le_max_right _ _) hcap, min_le_right _ _,
    le_max_right _ _, ?_, ?_⟩
  · rcases le_total D wMax with hDw | hwD
    · rw [min_eq_left hDw, max_eq_right (sub_nonpos.mpr hDw), min_eq_left hcap,
        max_eq_right (by linarith)]
      ring
    · rcases le_total D (wMax + capT) with hDcap | hcapD
      · rw [min_eq_right hwD, max_eq_left (sub_nonneg.mpr hwD), min_eq_left (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith)]
        ring
  · rfl

/-- `threeRegimeHourlyCost` is the exact least objective value of the single-hour Economic
Dispatch linear program. -/
theorem isLeast_threeRegimeHourlyCost {cW cT cNsp capT wMax D : ℝ}
    (hD : 0 ≤ D) (hwMax : 0 ≤ wMax) (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) :
    IsLeast
      {z : ℝ | ∃ pW pT nsp : ℝ, 0 ≤ pW ∧ pW ≤ wMax ∧ 0 ≤ pT ∧ pT ≤ capT ∧ 0 ≤ nsp ∧
        pW + pT + nsp = D ∧ z = cW * pW + cT * pT + cNsp * nsp}
      (threeRegimeHourlyCost cW cT cNsp capT wMax D) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨pW, pT, nsp, hpW0, hpW_le, hpT0, hpT_le, hnsp0, hbal, hcost⟩ :=
      exists_dispatch_eq_threeRegimeHourlyCost (cW := cW) (cT := cT) (cNsp := cNsp) hD hwMax hcap
    exact ⟨pW, pT, nsp, hpW0, hpW_le, hpT0, hpT_le, hnsp0, hbal, hcost.symm⟩
  · rintro z ⟨pW, pT, nsp, _, hpW_le, hpT0, hpT_le, hnsp0, hbal, rfl⟩
    exact threeRegimeHourlyCost_le_dispatch hpW_le hpT0 hpT_le hnsp0 hbal hcap hWT hTN

/-! ### 2. Aggregated cost, Jensen convexity, and cluster exactness -/

section Aggregation
variable {K : Type*}

/-- Cluster centroid (arithmetic mean) of `f : K → ℝ` over a nonempty cluster `C : Finset K`.
Defined as `0` when `C` is empty; all partition clusters are nonempty. -/
noncomputable def clusterAvg (f : K → ℝ) (C : Finset K) : ℝ :=
  (∑ k ∈ C, f k) / (C.card : ℝ)

/-- Unfolding identity for `clusterAvg`. -/
theorem clusterAvg_def (f : K → ℝ) (C : Finset K) :
    clusterAvg f C = (∑ k ∈ C, f k) / (C.card : ℝ) :=
  rfl

/-- `clusterAvg` coincides definitionally with `edClusterCentroid`. -/
theorem clusterAvg_eq_edClusterCentroid (f : K → ℝ) (C : Finset K) :
    clusterAvg f C = edClusterCentroid f C :=
  rfl

/-- Multiplying the cluster average by the cluster size recovers the cluster sum when `C` is
nonempty. -/
theorem card_mul_clusterAvg (f : K → ℝ) {C : Finset K} (hC : C.Nonempty) :
    (C.card : ℝ) * clusterAvg f C = ∑ k ∈ C, f k := by
  have hpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
  rw [clusterAvg_def, mul_div_cancel₀ _ hpos]

/-- Full-horizon hourly Economic Dispatch optimal objective value. -/
noncomputable def fullThreeRegimeCost [Fintype K] (cW cT cNsp capT : ℝ) (wMax D : K → ℝ) : ℝ :=
  ∑ k : K, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k)

/-- Unfolding identity for `fullThreeRegimeCost`. -/
theorem fullThreeRegimeCost_def [Fintype K] (cW cT cNsp capT : ℝ) (wMax D : K → ℝ) :
    fullThreeRegimeCost cW cT cNsp capT wMax D =
      ∑ k : K, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) :=
  rfl

/-- Weighted cluster-aggregated Economic Dispatch optimal objective value for a partition `P` of
`Finset.univ`, where each representative period `C ∈ P.parts` carries weight `C.card` and centroid
inputs `(clusterAvg wMax C, clusterAvg D C)`. -/
noncomputable def aggregatedThreeRegimeCost [Fintype K] [DecidableEq K]
    (cW cT cNsp capT : ℝ) (wMax D : K → ℝ)
    (P : Finpartition (Finset.univ : Finset K)) : ℝ :=
  ∑ C ∈ P.parts,
    (C.card : ℝ) * threeRegimeHourlyCost cW cT cNsp capT (clusterAvg wMax C) (clusterAvg D C)

/-- Unfolding identity for `aggregatedThreeRegimeCost`. -/
theorem aggregatedThreeRegimeCost_def [Fintype K] [DecidableEq K]
    (cW cT cNsp capT : ℝ) (wMax D : K → ℝ)
    (P : Finpartition (Finset.univ : Finset K)) :
    aggregatedThreeRegimeCost cW cT cNsp capT wMax D P =
      ∑ C ∈ P.parts,
        (C.card : ℝ) * threeRegimeHourlyCost cW cT cNsp capT (clusterAvg wMax C) (clusterAvg D C) :=
  rfl

/-- `aggregatedThreeRegimeCost` is the exact minimum of the weighted cluster-aggregated Economic
Dispatch linear program over `(pW, pT, nsp) : Finset K → ℝ` indexed by `C ∈ P.parts`. -/
theorem isLeast_aggregatedThreeRegimeCost [Fintype K] [DecidableEq K]
    {cW cT cNsp capT : ℝ} {wMax D : K → ℝ}
    (P : Finpartition (Finset.univ : Finset K))
    (hw : ∀ k, 0 ≤ wMax k) (hD : ∀ k, 0 ≤ D k)
    (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) :
    IsLeast
      {z : ℝ | ∃ pW pT nsp : Finset K → ℝ,
        (∀ C ∈ P.parts, 0 ≤ pW C ∧ pW C ≤ clusterAvg wMax C ∧
          0 ≤ pT C ∧ pT C ≤ capT ∧ 0 ≤ nsp C ∧
          pW C + pT C + nsp C = clusterAvg D C) ∧
        z = ∑ C ∈ P.parts, (C.card : ℝ) * (cW * pW C + cT * pT C + cNsp * nsp C)}
      (aggregatedThreeRegimeCost cW cT cNsp capT wMax D P) := by
  have hwC : ∀ C ∈ P.parts, 0 ≤ clusterAvg wMax C := fun C _ ↦
    div_nonneg (Finset.sum_nonneg fun k _ ↦ hw k) (Nat.cast_nonneg _)
  have hDC : ∀ C ∈ P.parts, 0 ≤ clusterAvg D C := fun C _ ↦
    div_nonneg (Finset.sum_nonneg fun k _ ↦ hD k) (Nat.cast_nonneg _)
  refine ⟨?_, ?_⟩
  · choose pW pT nsp hp using fun C (hC : C ∈ P.parts) ↦
      exists_dispatch_eq_threeRegimeHourlyCost (cW := cW) (cT := cT) (cNsp := cNsp)
        (hDC C hC) (hwC C hC) hcap
    classical
    refine ⟨fun C ↦ if hC : C ∈ P.parts then pW C hC else 0,
      fun C ↦ if hC : C ∈ P.parts then pT C hC else 0,
      fun C ↦ if hC : C ∈ P.parts then nsp C hC else 0, fun C hC ↦ ?_, ?_⟩
    · simp only [dite_eq_left, hC]
      have hspec := hp C hC
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩
    · rw [aggregatedThreeRegimeCost_def]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      simp only [dite_eq_left, hC, (hp C hC).2.2.2.2.2.2]
  · rintro z ⟨pW, pT, nsp, hfeas, rfl⟩
    rw [aggregatedThreeRegimeCost_def]
    refine Finset.sum_le_sum fun C hC ↦ ?_
    obtain ⟨_, hpW_le, hpT0, hpT_le, hnsp0, hbal⟩ := hfeas C hC
    exact mul_le_mul_of_nonneg_left
      (threeRegimeHourlyCost_le_dispatch hpW_le hpT0 hpT_le hnsp0 hbal hcap hWT hTN)
      (Nat.cast_nonneg _)

/-- Affine identity on a nonempty cluster: multiplying `L(avg_C wMax, avg_C D)` by `C.card`
equals the sum of `L(wMax k, D k)` over `k ∈ C`. -/
private lemma card_mul_affine_clusterAvg {C : Finset K} (hC : C.Nonempty)
    (a b c : ℝ) (wMax D : K → ℝ) :
    (C.card : ℝ) * (a * clusterAvg wMax C + b * clusterAvg D C + c) =
      ∑ k ∈ C, (a * wMax k + b * D k + c) := by
  calc
    (C.card : ℝ) * (a * clusterAvg wMax C + b * clusterAvg D C + c)
        = a * ((C.card : ℝ) * clusterAvg wMax C) + b * ((C.card : ℝ) * clusterAvg D C) +
            (C.card : ℝ) * c := by ring
    _ = a * (∑ k ∈ C, wMax k) + b * (∑ k ∈ C, D k) + (C.card : ℝ) * c := by
        rw [card_mul_clusterAvg wMax hC, card_mul_clusterAvg D hC]
    _ = ∑ k ∈ C, (a * wMax k + b * D k + c) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

private lemma card_mul_regime0_eq_sum {C : Finset K} (hC : C.Nonempty) (cW : ℝ) (D : K → ℝ) :
    (C.card : ℝ) * (cW * clusterAvg D C) = ∑ k ∈ C, cW * D k := by
  have h := card_mul_affine_clusterAvg hC 0 cW 0 (fun _ ↦ 0) D
  simpa only [zero_mul, zero_add, add_zero] using h

private lemma card_mul_regime1_eq_sum {C : Finset K} (hC : C.Nonempty) (cW cT : ℝ)
    (wMax D : K → ℝ) :
    (C.card : ℝ) * (cW * clusterAvg wMax C + cT * (clusterAvg D C - clusterAvg wMax C)) =
      ∑ k ∈ C, (cW * wMax k + cT * (D k - wMax k)) := by
  have h := card_mul_affine_clusterAvg hC (cW - cT) cT 0 wMax D
  have hlhs : (cW - cT) * clusterAvg wMax C + cT * clusterAvg D C + 0 =
      cW * clusterAvg wMax C + cT * (clusterAvg D C - clusterAvg wMax C) := by ring
  have hrhs : ∀ k ∈ C, (cW - cT) * wMax k + cT * D k + 0 = cW * wMax k + cT * (D k - wMax k) :=
    fun _ _ ↦ by ring
  rw [hlhs] at h
  exact h.trans (Finset.sum_congr rfl hrhs)

private lemma card_mul_regime2_eq_sum {C : Finset K} (hC : C.Nonempty) (cW cT cNsp capT : ℝ)
    (wMax D : K → ℝ) :
    (C.card : ℝ) *
        (cW * clusterAvg wMax C + cT * capT +
          cNsp * (clusterAvg D C - clusterAvg wMax C - capT)) =
      ∑ k ∈ C, (cW * wMax k + cT * capT + cNsp * (D k - wMax k - capT)) := by
  have h := card_mul_affine_clusterAvg hC (cW - cNsp) cNsp ((cT - cNsp) * capT) wMax D
  have hlhs : (cW - cNsp) * clusterAvg wMax C + cNsp * clusterAvg D C + (cT - cNsp) * capT =
      cW * clusterAvg wMax C + cT * capT +
        cNsp * (clusterAvg D C - clusterAvg wMax C - capT) := by ring
  have hrhs : ∀ k ∈ C, (cW - cNsp) * wMax k + cNsp * D k + (cT - cNsp) * capT =
      cW * wMax k + cT * capT + cNsp * (D k - wMax k - capT) := fun _ _ ↦ by ring
  rw [hlhs] at h
  exact h.trans (Finset.sum_congr rfl hrhs)

/-- Cluster-level Jensen inequality: the weighted centroid cost on any nonempty cluster `C` is at
most the sum of hourly costs over `k ∈ C`. -/
theorem card_mul_threeRegimeHourlyCost_clusterAvg_le {cW cT cNsp capT : ℝ}
    {wMax D : K → ℝ} {C : Finset K} (hC : C.Nonempty)
    (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) :
    (C.card : ℝ) * threeRegimeHourlyCost cW cT cNsp capT (clusterAvg wMax C) (clusterAvg D C) ≤
      ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
  rw [threeRegimeHourlyCost_eq_max hcap hWT hTN]
  have hnonneg : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  rw [mul_max_of_nonneg _ _ hnonneg, mul_max_of_nonneg _ _ hnonneg,
    card_mul_regime0_eq_sum hC, card_mul_regime1_eq_sum hC, card_mul_regime2_eq_sum hC]
  refine max_le (Finset.sum_le_sum fun k _ ↦ ?_)
    (max_le (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_))
  · rw [threeRegimeHourlyCost_eq_max hcap hWT hTN]; exact le_max_left _ _
  · rw [threeRegimeHourlyCost_eq_max hcap hWT hTN]; exact le_max_of_le_right (le_max_left _ _)
  · rw [threeRegimeHourlyCost_eq_max hcap hWT hTN]; exact le_max_of_le_right (le_max_right _ _)

/-- Jensen subadditivity: for any clustering `P` of `Finset.univ`, the aggregated three-regime
dispatch cost never exceeds the full hourly cost. -/
theorem aggregatedThreeRegimeCost_le_fullThreeRegimeCost [Fintype K] [DecidableEq K]
    {cW cT cNsp capT : ℝ} {wMax D : K → ℝ} (P : Finpartition (Finset.univ : Finset K))
    (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) :
    aggregatedThreeRegimeCost cW cT cNsp capT wMax D P ≤
      fullThreeRegimeCost cW cT cNsp capT wMax D := by
  have hsum : fullThreeRegimeCost cW cT cNsp capT wMax D =
      ∑ C ∈ P.parts, ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
    rw [fullThreeRegimeCost_def]
    calc
      ∑ k : K, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k)
          = ∑ k ∈ P.parts.biUnion id, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
            rw [P.biUnion_parts]
      _ = ∑ C ∈ P.parts, ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) :=
            Finset.sum_biUnion (fun C₁ hC₁ C₂ hC₂ hne ↦ P.disjoint hC₁ hC₂ hne)
  rw [hsum, aggregatedThreeRegimeCost_def]
  exact Finset.sum_le_sum fun C hC ↦
    card_mul_threeRegimeHourlyCost_clusterAvg_le (P.nonempty_of_mem_parts hC) hcap hWT hTN

/-- Basis regime index `0, 1, 2` for an hour `(wMax, D)` given thermal capacity `capT`:
`0` when `D < wMax` (wind-abundant), `1` when `wMax ≤ D < wMax + capT` (thermal-marginal), and
`2` when `wMax + capT ≤ D` (non-supplied power, for `0 ≤ capT`). -/
noncomputable def threeRegimeIndex (capT wMax D : ℝ) : Fin 3 :=
  if D < wMax then 0
  else if D < wMax + capT then 1
  else 2

/-- Unfolding identity for `threeRegimeIndex`. -/
theorem threeRegimeIndex_def (capT wMax D : ℝ) :
    threeRegimeIndex capT wMax D =
      if D < wMax then 0 else if D < wMax + capT then 1 else 2 :=
  rfl

/-- Characterization of regime `0` (wind-abundant). -/
@[simp, grind =]
theorem threeRegimeIndex_eq_zero_iff (capT wMax D : ℝ) :
    threeRegimeIndex capT wMax D = 0 ↔ D < wMax := by
  rw [threeRegimeIndex_def]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

/-- Characterization of regime `1` (thermal-marginal). -/
@[simp, grind =]
theorem threeRegimeIndex_eq_one_iff (capT wMax D : ℝ) :
    threeRegimeIndex capT wMax D = 1 ↔ wMax ≤ D ∧ D < wMax + capT := by
  rw [threeRegimeIndex_def]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (fun h ↦ not_le.mpr h1 h.1)
  · exact iff_of_true rfl ⟨not_lt.mp h1, h2⟩
  · exact iff_of_false (by decide) (fun h ↦ h2 h.2)

/-- Characterization of regime `2` (non-supplied power) under `0 ≤ capT`. -/
theorem threeRegimeIndex_eq_two_iff {capT : ℝ} (hcap : 0 ≤ capT) (wMax D : ℝ) :
    threeRegimeIndex capT wMax D = 2 ↔ wMax + capT ≤ D := by
  rw [threeRegimeIndex_def]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (fun h ↦ by linarith)
  · exact iff_of_false (by decide) (fun h ↦ not_le.mpr h2 h)
  · exact iff_of_true rfl (not_lt.mp h2)

/-- **Exactness-iff-homogeneous-regimes lemma**: under strict cost separation `cW < cT < cNsp`,
positive thermal capacity `0 < capT`, and strict open-cone inputs on a nonempty cluster `C`, the
cluster achieves zero aggregation error if and only if all hours in `C` belong to the same basis
regime. -/
theorem threeRegime_cluster_zero_error_iff {cW cT cNsp capT : ℝ} {wMax D : K → ℝ}
    {C : Finset K} (hC : C.Nonempty) (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k ∈ C,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k) :
    (C.card : ℝ) * threeRegimeHourlyCost cW cT cNsp capT (clusterAvg wMax C) (clusterAvg D C) =
        ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) ↔
      ∃ i : Fin 3, ∀ k ∈ C, threeRegimeIndex capT (wMax k) (D k) = i := by
  have hWT' : cW ≤ cT := hWT.le
  have hTN' : cT ≤ cNsp := hTN.le
  have hWN : cW < cNsp := hWT.trans hTN
  have hcap' : 0 ≤ capT := hcap.le
  have hnonneg : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  constructor
  · intro heq
    rw [threeRegimeHourlyCost_eq_max hcap' hWT' hTN', mul_max_of_nonneg _ _ hnonneg,
      mul_max_of_nonneg _ _ hnonneg, card_mul_regime0_eq_sum hC, card_mul_regime1_eq_sum hC,
      card_mul_regime2_eq_sum hC] at heq
    have h0_le : ∀ k ∈ C, cW * D k ≤ threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
      intro k _; rw [threeRegimeHourlyCost_eq_max hcap' hWT' hTN']; exact le_max_left _ _
    have h1_le : ∀ k ∈ C, cW * wMax k + cT * (D k - wMax k) ≤
        threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
      intro k _
      rw [threeRegimeHourlyCost_eq_max hcap' hWT' hTN']
      exact le_max_of_le_right (le_max_left _ _)
    have h2_le : ∀ k ∈ C, cW * wMax k + cT * capT + cNsp * (D k - wMax k - capT) ≤
        threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
      intro k _
      rw [threeRegimeHourlyCost_eq_max hcap' hWT' hTN']
      exact le_max_of_le_right (le_max_right _ _)
    rcases le_total (∑ k ∈ C, cW * D k)
        (max (∑ k ∈ C, (cW * wMax k + cT * (D k - wMax k)))
          (∑ k ∈ C, (cW * wMax k + cT * capT + cNsp * (D k - wMax k - capT)))) with h0 | h0
    · rw [max_eq_right h0] at heq
      rcases le_total (∑ k ∈ C, (cW * wMax k + cT * (D k - wMax k)))
          (∑ k ∈ C, (cW * wMax k + cT * capT + cNsp * (D k - wMax k - capT))) with h12 | h12
      · rw [max_eq_right h12] at heq
        have hpt := (Finset.sum_eq_sum_iff_of_le h2_le).1 heq
        refine ⟨2, fun k hk ↦ (threeRegimeIndex_eq_two_iff hcap' _ _).2 ?_⟩
        rcases hstrict k hk with hlt | ⟨hwD, hDcap⟩ | hcapD
        · exfalso
          have hcost := threeRegimeHourlyCost_of_le_wMax (cW := cW) (cT := cT) (cNsp := cNsp)
            hlt.le hcap'
          have hptk := hpt k hk
          rw [hcost] at hptk
          nlinarith
        · exfalso
          have hcost := threeRegimeHourlyCost_of_wMax_le_of_le_add (cW := cW) (cT := cT)
            (cNsp := cNsp) hwD.le hDcap.le
          have hptk := hpt k hk
          rw [hcost] at hptk
          nlinarith
        · exact hcapD.le
      · rw [max_eq_left h12] at heq
        have hpt := (Finset.sum_eq_sum_iff_of_le h1_le).1 heq
        refine ⟨1, fun k hk ↦ (threeRegimeIndex_eq_one_iff _ _ _).2 ?_⟩
        rcases hstrict k hk with hlt | ⟨hwD, hDcap⟩ | hcapD
        · exfalso
          have hcost := threeRegimeHourlyCost_of_le_wMax (cW := cW) (cT := cT) (cNsp := cNsp)
            hlt.le hcap'
          have hptk := hpt k hk
          rw [hcost] at hptk
          nlinarith
        · exact ⟨hwD.le, hDcap⟩
        · exfalso
          have hcost := threeRegimeHourlyCost_of_add_le (cW := cW) (cT := cT) (cNsp := cNsp)
            hcap' hcapD.le
          have hptk := hpt k hk
          rw [hcost] at hptk
          nlinarith
    · rw [max_eq_left h0] at heq
      have hpt := (Finset.sum_eq_sum_iff_of_le h0_le).1 heq
      refine ⟨0, fun k hk ↦ (threeRegimeIndex_eq_zero_iff _ _ _).2 ?_⟩
      rcases hstrict k hk with hlt | ⟨hwD, hDcap⟩ | hcapD
      · exact hlt
      · exfalso
        have hcost := threeRegimeHourlyCost_of_wMax_le_of_le_add (cW := cW) (cT := cT)
          (cNsp := cNsp) hwD.le hDcap.le
        have hptk := hpt k hk
        rw [hcost] at hptk
        nlinarith
      · exfalso
        have hcost := threeRegimeHourlyCost_of_add_le (cW := cW) (cT := cT) (cNsp := cNsp)
          hcap' hcapD.le
        have hptk := hpt k hk
        rw [hcost] at hptk
        nlinarith
  · rintro ⟨i, hi⟩
    have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
    fin_cases i
    · have hlt : ∀ k ∈ C, D k < wMax k := fun k hk ↦
        (threeRegimeIndex_eq_zero_iff _ _ _).1 (hi k hk)
      have hsum_le : ∑ k ∈ C, D k ≤ ∑ k ∈ C, wMax k :=
        Finset.sum_le_sum fun k hk ↦ (hlt k hk).le
      have havg : clusterAvg D C ≤ clusterAvg wMax C :=
        div_le_div_of_nonneg_right hsum_le hnonneg
      rw [threeRegimeHourlyCost_of_le_wMax havg hcap', card_mul_regime0_eq_sum hC]
      exact Finset.sum_congr rfl fun k hk ↦
        (threeRegimeHourlyCost_of_le_wMax (hlt k hk).le hcap').symm
    · have hmid : ∀ k ∈ C, wMax k ≤ D k ∧ D k < wMax k + capT := fun k hk ↦
        (threeRegimeIndex_eq_one_iff _ _ _).1 (hi k hk)
      have h1 : ∑ k ∈ C, wMax k ≤ ∑ k ∈ C, D k :=
        Finset.sum_le_sum fun k hk ↦ (hmid k hk).1
      have h2 : ∑ k ∈ C, D k ≤ ∑ k ∈ C, (wMax k + capT) :=
        Finset.sum_le_sum fun k hk ↦ (hmid k hk).2.le
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
      have havg1 : clusterAvg wMax C ≤ clusterAvg D C :=
        div_le_div_of_nonneg_right h1 hnonneg
      have havg2 : clusterAvg D C ≤ clusterAvg wMax C + capT := by
        rw [clusterAvg_def, clusterAvg_def, div_le_iff₀ hcard_pos, add_mul,
          div_mul_cancel₀ _ hcard_pos.ne', mul_comm capT (C.card : ℝ)]
        exact h2
      rw [threeRegimeHourlyCost_of_wMax_le_of_le_add havg1 havg2, card_mul_regime1_eq_sum hC]
      exact Finset.sum_congr rfl fun k hk ↦
        (threeRegimeHourlyCost_of_wMax_le_of_le_add (hmid k hk).1 (hmid k hk).2.le).symm
    · have hhi : ∀ k ∈ C, wMax k + capT ≤ D k := fun k hk ↦
        (threeRegimeIndex_eq_two_iff hcap' _ _).1 (hi k hk)
      have hsum : ∑ k ∈ C, (wMax k + capT) ≤ ∑ k ∈ C, D k :=
        Finset.sum_le_sum fun k hk ↦ hhi k hk
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      have havg : clusterAvg wMax C + capT ≤ clusterAvg D C := by
        rw [clusterAvg_def, clusterAvg_def, le_div_iff₀ hcard_pos, add_mul,
          div_mul_cancel₀ _ hcard_pos.ne', mul_comm capT (C.card : ℝ)]
        exact hsum
      rw [threeRegimeHourlyCost_of_add_le hcap' havg, card_mul_regime2_eq_sum hC]
      exact Finset.sum_congr rfl fun k hk ↦
        (threeRegimeHourlyCost_of_add_le hcap' (hhi k hk)).symm

/-- Pairwise-constant formulation of `threeRegime_cluster_zero_error_iff`. -/
theorem threeRegime_cluster_zero_error_iff_pairwise {cW cT cNsp capT : ℝ} {wMax D : K → ℝ}
    {C : Finset K} (hC : C.Nonempty) (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k ∈ C,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k) :
    (C.card : ℝ) * threeRegimeHourlyCost cW cT cNsp capT (clusterAvg wMax C) (clusterAvg D C) =
        ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) ↔
      ∀ k₁ ∈ C, ∀ k₂ ∈ C,
        threeRegimeIndex capT (wMax k₁) (D k₁) = threeRegimeIndex capT (wMax k₂) (D k₂) := by
  rw [threeRegime_cluster_zero_error_iff hC hcap hWT hTN hstrict]
  refine ⟨fun ⟨i, hi⟩ k₁ hk₁ k₂ hk₂ ↦ (hi k₁ hk₁).trans (hi k₂ hk₂).symm, fun hpair ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hC
  exact ⟨threeRegimeIndex capT (wMax k₀) (D k₀), fun k hk ↦ hpair k hk k₀ hk₀⟩

end Aggregation

/-! ### 3. Exact Economic Dispatch LP Bridges `(1)–(2)` -/

section EconomicDispatchBridge

/-- Any optimal solution of the single-hour two-generator (`![cW, cT]`) Economic Dispatch LP
attains objective value `threeRegimeHourlyCost cW cT cNsp capT wMax D`. -/
theorem edHourlyObj_eq_threeRegimeHourlyCost_of_isEdHourlyOptimal
    {cW cT cNsp capT wMax D : ℝ} (hD : 0 ≤ D) (hwMax : 0 ≤ wMax) (hcap : 0 ≤ capT)
    (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) {p : Fin 2 → ℝ} {nsp : ℝ}
    (hopt : IsEdHourlyOptimal ![cW, cT] cNsp D ![0, 0] ![wMax, capT] p nsp) :
    edHourlyObj ![cW, cT] cNsp p nsp = threeRegimeHourlyCost cW cT cNsp capT wMax D := by
  have hfeas := hopt.isEdHourlyFeasible
  have hbal : p 0 + p 1 + nsp = D := by simpa [Fin.sum_univ_two] using hfeas.balance_eq
  have hobj : edHourlyObj ![cW, cT] cNsp p nsp = cW * p 0 + cT * p 1 + cNsp * nsp := by
    simp [edHourlyObj_def, Fin.sum_univ_two]
  have hlo : threeRegimeHourlyCost cW cT cNsp capT wMax D ≤ edHourlyObj ![cW, cT] cNsp p nsp := by
    rw [hobj]
    exact threeRegimeHourlyCost_le_dispatch (hfeas.le_upper 0) (hfeas.lower_le 1)
      (hfeas.le_upper 1) hfeas.nsp_nonneg hbal hcap hWT hTN
  obtain ⟨pW, pT, nsp', hW0, hWle, hT0, hTle, hN0, hbal', hcost'⟩ :=
    exists_dispatch_eq_threeRegimeHourlyCost (cW := cW) (cT := cT) (cNsp := cNsp) hD hwMax hcap
  have hfeas' : IsEdHourlyFeasible D ![0, 0] ![wMax, capT] ![pW, pT] nsp' := by
    refine ⟨by simpa [Fin.sum_univ_two] using hbal', fun g ↦ ?_, hN0⟩
    fin_cases g
    · exact ⟨hW0, hWle⟩
    · exact ⟨hT0, hTle⟩
  have hhi : edHourlyObj ![cW, cT] cNsp p nsp ≤ threeRegimeHourlyCost cW cT cNsp capT wMax D := by
    calc edHourlyObj ![cW, cT] cNsp p nsp
        ≤ edHourlyObj ![cW, cT] cNsp ![pW, pT] nsp' := hopt.le_obj hfeas'
      _ = threeRegimeHourlyCost cW cT cNsp capT wMax D := by
          simpa [edHourlyObj_def, Fin.sum_univ_two] using hcost'
  exact le_antisymm hhi hlo

/-- Any optimal solution of the full-horizon two-generator (`![cW, cT]`) Economic Dispatch LP `(1)`
attains exact objective value `fullThreeRegimeCost cW cT cNsp capT wMax D`. -/
theorem edFullObj_eq_fullThreeRegimeCost_of_isEdFullOptimal {K : Type*} [Fintype K]
    {cW cT cNsp capT : ℝ} {wMax D : K → ℝ} (hD : ∀ k, 0 ≤ D k) (hwMax : ∀ k, 0 ≤ wMax k)
    (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp)
    {p : Fin 2 → K → ℝ} {nsp : K → ℝ}
    (hopt : IsEdFullOptimal ![cW, cT] cNsp D ![0, 0] (fun g k ↦ ![wMax k, capT] g) p nsp) :
    edFullObj ![cW, cT] cNsp p nsp = fullThreeRegimeCost cW cT cNsp capT wMax D := by
  have hHr := isEdFullOptimal_iff_forall_hourly.mp hopt
  rw [edFullObj_eq_sum_edHourlyObj, fullThreeRegimeCost_def]
  exact Finset.sum_congr rfl fun k _ ↦
    edHourlyObj_eq_threeRegimeHourlyCost_of_isEdHourlyOptimal (hD k) (hwMax k) hcap hWT hTN (hHr k)

/-- Any optimal solution of the weighted centroid-aggregated two-generator Economic Dispatch LP
`(2)` over `P` attains exact objective value `aggregatedThreeRegimeCost cW cT cNsp capT wMax D P`.
-/
theorem edAggWeightedObj_eq_aggregatedThreeRegimeCost
    {K : Type*} [Fintype K] [DecidableEq K] {cW cT cNsp capT : ℝ} {wMax D : K → ℝ}
    (P : Finpartition (Finset.univ : Finset K)) (hD : ∀ k, 0 ≤ D k) (hwMax : ∀ k, 0 ≤ wMax k)
    (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp)
    {pAgg : Fin 2 → P.parts → ℝ} {nspAgg : P.parts → ℝ}
    (hopt : IsEdAggWeightedOptimal ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
      (fun cl : P.parts ↦ edClusterCentroid D cl.1) ![0, 0]
      (fun g cl ↦ edClusterCentroid (fun k ↦ ![wMax k, capT] g) cl.1) pAgg nspAgg) :
    edAggWeightedObj ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1) pAgg nspAgg =
      aggregatedThreeRegimeCost cW cT cNsp capT wMax D P := by
  have hCl := (isEdAggWeightedOptimal_iff_forall_hourly
    fun cl : P.parts ↦ edClusterWeight_pos_of_mem_parts P cl.2).mp hopt
  rw [edAggWeightedObj_eq_sum_mul_edHourlyObj, aggregatedThreeRegimeCost_def,
    ← Finset.sum_coe_sort P.parts
      (fun cl ↦ (cl.card : ℝ) *
        threeRegimeHourlyCost cW cT cNsp capT (clusterAvg wMax cl) (clusterAvg D cl))]
  refine Finset.sum_congr rfl fun cl _ ↦ congrArg (edClusterWeight cl.1 * ·) ?_
  have hcne : (cl.1.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (P.nonempty_of_mem_parts cl.2).card_ne_zero
  have hpMaxEq : (fun g ↦ edClusterCentroid (fun k ↦ ![wMax k, capT] g) cl.1) =
      ![clusterAvg wMax cl.1, capT] := by
    ext g; fin_cases g
    · rfl
    · simp [edClusterCentroid_def, hcne]
  have hcl' : IsEdHourlyOptimal ![cW, cT] cNsp (clusterAvg D cl.1) ![0, 0]
      ![clusterAvg wMax cl.1, capT] (fun g ↦ pAgg g cl) (nspAgg cl) := by
    have h := hCl cl
    rw [← clusterAvg_eq_edClusterCentroid D cl.1, hpMaxEq] at h
    exact h
  have hDC : 0 ≤ clusterAvg D cl.1 :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ hD k) (Nat.cast_nonneg _)
  have hwC : 0 ≤ clusterAvg wMax cl.1 :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ hwMax k) (Nat.cast_nonneg _)
  exact edHourlyObj_eq_threeRegimeHourlyCost_of_isEdHourlyOptimal hDC hwC hcap hWT hTN hcl'

/-- Existence of an optimal primal dispatch for the full-horizon two-generator
Economic Dispatch LP `(1)` under `0 ≤ D`, `0 ≤ wMax`, `0 ≤ capT`, and `cW ≤ cT ≤ cNsp`. -/
theorem exists_isEdFullOptimal_threeRegime {K : Type*} [Fintype K]
    {cW cT cNsp capT : ℝ} {wMax D : K → ℝ} (hD : ∀ k, 0 ≤ D k) (hwMax : ∀ k, 0 ≤ wMax k)
    (hcap : 0 ≤ capT) (hWT : cW ≤ cT) (hTN : cT ≤ cNsp) :
    ∃ (p : Fin 2 → K → ℝ) (nsp : K → ℝ),
      IsEdFullOptimal ![cW, cT] cNsp D ![0, 0] (fun g k ↦ ![wMax k, capT] g) p nsp := by
  have hhr : ∀ k : K, ∃ (pk : Fin 2 → ℝ) (nspk : ℝ),
      IsEdHourlyOptimal ![cW, cT] cNsp (D k) ![0, 0] ![wMax k, capT] pk nspk := by
    intro k
    obtain ⟨pW, pT, nsp', hW0, hWle, hT0, hTle, hN0, hbal, hcost⟩ :=
      exists_dispatch_eq_threeRegimeHourlyCost (cW := cW) (cT := cT) (cNsp := cNsp)
        (hD k) (hwMax k) hcap
    refine ⟨![pW, pT], nsp', ⟨?_, fun g ↦ ?_, hN0⟩, fun p' nsp'' hp' ↦ ?_⟩
    · simpa [Fin.sum_univ_two] using hbal
    · fin_cases g
      · exact ⟨hW0, hWle⟩
      · exact ⟨hT0, hTle⟩
    · have hobj : edHourlyObj ![cW, cT] cNsp ![pW, pT] nsp' =
          threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
        simpa [edHourlyObj_def, Fin.sum_univ_two] using hcost
      have hobj' : edHourlyObj ![cW, cT] cNsp p' nsp'' =
          cW * p' 0 + cT * p' 1 + cNsp * nsp'' := by
        simp [edHourlyObj_def, Fin.sum_univ_two]
      have hbal' : p' 0 + p' 1 + nsp'' = D k := by simpa [Fin.sum_univ_two] using hp'.balance_eq
      rw [hobj, hobj']
      exact threeRegimeHourlyCost_le_dispatch (hp'.le_upper 0) (hp'.lower_le 1) (hp'.le_upper 1)
        hp'.nsp_nonneg hbal' hcap hWT hTN
  choose pk nspk hopt using hhr
  refine ⟨fun g k ↦ pk k g, nspk, isEdFullOptimal_iff_forall_hourly.mpr fun k ↦ ?_⟩
  simpa using hopt k

end EconomicDispatchBridge

end Papers.arxiv_2310_19369
