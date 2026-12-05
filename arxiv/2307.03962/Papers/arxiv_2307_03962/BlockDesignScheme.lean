module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.AsymptoticOptimality
public import PaperLib.Combinatorics.Design.Resolvable
public import PaperLib.Combinatorics.Configuration.BlockDesign

import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import Mathlib.Tactic.FinCases

/-!
# Block Design Schemes, Subset Selection, Minimax Optimality, and Asymptotic PUT

This module formalizes combinatorial block design parameter identities, resolutions, the
$\varepsilon$-LDP block design mechanism `blockDesignMech` and its incidence-matrix construction,
the canonical unbiased estimator `blockDesignEstimator` and exact worst-case $\ell_2^2$ risk
`blockDesignRisk n v k ε`, parameter-equality and isomorphism invariance, subset selection (`SS`)
and optimal subset selection (`kStar v ε`), the exact unbiased minimax PUT equality
$M_n^{\mathrm{unbiased}}(v, \varepsilon) = L_n(v, k^*, \varepsilon)$ and threshold criterion
$K_{\mathrm{opt}}(v, \varepsilon)$ for all $v \ge 2$, the general-$v$ asymptotic minimax limit
$\lim_{n \to \infty} n M_n(v, \varepsilon) = L_1(v, k^*, \varepsilon)$.

## Main declarations

- `Papers.arxiv_2307_03962.blockDesign_fund_eq`,
  `Papers.arxiv_2307_03962.blockDesign_param_ineq`: parameter equations
  $v r = b k$, $\lambda(v - 1) = r(k - 1)$ and strict inequalities $0 \le \lambda < r < b$.
- `Papers.arxiv_2307_03962.blockDesignMech`,
  `Papers.arxiv_2307_03962.isNoSharedLDP_blockDesignMech`,
  `Papers.arxiv_2307_03962.commCost_blockDesignMech`: $\varepsilon$-LDP block design mechanism and
  communication cost $\log_2 b$.
- `Papers.arxiv_2307_03962.blockDesignCount`, `Papers.arxiv_2307_03962.blockDesignEstimator`,
  `Papers.arxiv_2307_03962.blockDesignHitProb`,
  `Papers.arxiv_2307_03962.isUnbiasedNoShared_blockDesign`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss_blockDesign`: canonical unbiased estimator and
  worst-case $\ell_2^2$ risk `blockDesignRisk n v k ε`.
- `Papers.arxiv_2307_03962.noSharedSchemeLoss_blockDesign_eq_of_same_params`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss_blockDesign_eq_of_iso`: parameter and
  incidence-isomorphism invariance of worst-case loss.
- `Papers.arxiv_2307_03962.subsetSelectionMech`,
  `Papers.arxiv_2307_03962.subsetSelectionEstimator`,
  `Papers.arxiv_2307_03962.optimalSSMech`, `Papers.arxiv_2307_03962.optimalSSEstimator`,
  `Papers.arxiv_2307_03962.unbiasedOptimalPUT_eq_blockDesignRisk_kStar`,
  `Papers.arxiv_2307_03962.blockDesignScheme_achieves_unbiasedOptimalPUT_iff`,
  `Papers.arxiv_2307_03962.tendsto_mul_optimalPUT`: subset selection, exact unbiased minimax PUT
  optimality, threshold characterization, and asymptotic PUT limit for all $v \ge 2$.

## Source correspondence

From `block.tex`:

- Lemma `\label{lem:blockDesignFundEq}` (`block.tex:38-43`):
  `Papers.arxiv_2307_03962.blockDesign_fund_eq`,
  `Papers.arxiv_2307_03962.blockDesign_param_ineq`.
- Remark `\label{rmk:CBD}` (`block.tex:44-48`):
  `Papers.arxiv_2307_03962.hammingWeightVec_isTactical`,
  `Papers.arxiv_2307_03962.hammingWeightVec_isBlockDesign`,
  `Papers.arxiv_2307_03962.hammingWeightVec_params_strict_ineq`.
- Lemma `\label{lem:res_lem}` (`block.tex:63-70`):
  `Papers.arxiv_2307_03962.resolution_exists_isPointRegular`,
  `Papers.arxiv_2307_03962.resolutionClass_card_mul_eq`,
  `Papers.arxiv_2307_03962.resolution_sum_card_and_alpha`.
- Definition `\label{def:blockDesignMech}` (`block.tex:75-80`, `block.tex:132-142`):
  `Papers.arxiv_2307_03962.blockDesignMech`,
  `Papers.arxiv_2307_03962.blockDesignMech_eq_incidenceMatrix`,
  `Papers.arxiv_2307_03962.isNoSharedLDP_blockDesignMech`.
- Theorem `\label{thm:BDML2risk}` (`block.tex:83-97`):
  `Papers.arxiv_2307_03962.blockDesignCount`,
  `Papers.arxiv_2307_03962.blockDesignEstimator`,
  `Papers.arxiv_2307_03962.isUnbiasedNoShared_blockDesign`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss_blockDesign`.
- Corollaries, Subset Selection, and Proposition `\label{prop:optimal_eqcond}`
  (`block.tex:100-130`):
  `Papers.arxiv_2307_03962.noSharedSchemeLoss_blockDesign_eq_of_same_params`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss_blockDesign_eq_of_iso`,
  `Papers.arxiv_2307_03962.subsetSelectionMech`,
  `Papers.arxiv_2307_03962.optimalSSMech`,
  `Papers.arxiv_2307_03962.blockDesignScheme_achieves_unbiasedOptimalPUT_iff`,
  `Papers.arxiv_2307_03962.subsetSelection_achieves_unbiasedOptimalPUT_iff`.
- Unbiased and asymptotic minimax PUT optimality (`block.tex:185`):
  `Papers.arxiv_2307_03962.unbiasedOptimalPUT_eq_blockDesignRisk_kStar`,
  `Papers.arxiv_2307_03962.tendsto_mul_optimalPUT`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_03962

open InformationTheory ProbabilityTheory Configuration

/-! ### Block design parameter identities and resolutions -/

section BlockDesignParams

/-- Fundamental parameter identities of a finite `(r, k)`-tactical, `m`-pairwise balanced
configuration `(P, L)` on a nonempty point set: `|P| * r = |L| * k` and
`m * (|P| - 1) = r * (k - 1)`. Covers both `k = 1` (`m = 0`) and `k ≥ 2`. -/
theorem blockDesign_fund_eq {P L : Type*} [Fintype P] [Fintype L] [Membership P L]
    [Nonempty P] {r k m : ℕ} [IsTactical P L r k] [IsPairwiseBalanced P L m] :
    Fintype.card P * r = Fintype.card L * k ∧
      m * (Fintype.card P - 1) = r * (k - 1) := by
  have : IsBlockDesign P L k m := ⟨⟩
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have h1 : Fintype.card P * r = Fintype.card L * k :=
    IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
  have h2 :=
    IsBlockDesign.lineCount_mul_pred_eq_fintypeCard (P := P) (L := L) (k := k) (m := m) p₀
  rw [IsPointRegular.lineCount_eq (L := L) (r := r) p₀] at h2
  exact ⟨h1, by rw [mul_comm, ← h2]⟩

/-- Fundamental parameter identities for any finite `(k, m)`-block design with `2 ≤ k`, taking
`r := Configuration.replicationNumber P k m`. -/
theorem blockDesign_fund_eq_of_isBlockDesign {P L : Type*} [Fintype P] [Fintype L]
    [Membership P L] [Nonempty P] {k m : ℕ} [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    Fintype.card P * replicationNumber P k m = Fintype.card L * k ∧
      m * (Fintype.card P - 1) = replicationNumber P k m * (k - 1) := by
  have : IsTactical P L (replicationNumber P k m) k := IsBlockDesign.isTactical hk
  exact blockDesign_fund_eq

/-- Fundamental parameter identities for any finite `(k, m)`-block design with `2 ≤ |P|` and
`1 ≤ m` (automatically ensuring `2 ≤ k`). -/
theorem blockDesign_fund_eq_of_isBlockDesign_of_pos_m {P L : Type*} [Fintype P] [Fintype L]
    [Membership P L] {k m : ℕ} [IsBlockDesign P L k m] (hP : 2 ≤ Fintype.card P) (hm : 1 ≤ m) :
    Fintype.card P * replicationNumber P k m = Fintype.card L * k ∧
      m * (Fintype.card P - 1) = replicationNumber P k m * (k - 1) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hk2 := IsBlockDesign.two_le_of_two_le_card (P := P) (L := L) (k := k) (m := m)
    (by rwa [Nat.card_eq_fintype_card]) hm
  exact blockDesign_fund_eq_of_isBlockDesign hk2

/-- In an incomplete `(r, k)`-tactical design (`0 < k`) with `[Nonempty L]`, the point
replication number `r` is strictly positive. -/
lemma blockDesign_pos_r_of_nonempty {P L : Type*} [Finite P] [Finite L] [Membership P L]
    {r k : ℕ} [IsTactical P L r k] (hk : 0 < k) [Nonempty L] : 0 < r := by
  cases nonempty_fintype P
  cases nonempty_fintype L
  have h1 : Fintype.card P * r = Fintype.card L * k :=
    IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
  have hpos : 0 < Fintype.card L * k := Nat.mul_pos Fintype.card_pos hk
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

/-- Strict parameter inequalities `0 < r`, `m < r`, and `r < |L|` for an incomplete finite
block design with `0 < k < |P|` and `[Nonempty L]`. -/
theorem blockDesign_param_ineq {P L : Type*} [Fintype P] [Fintype L] [Membership P L]
    {r k m : ℕ} [IsTactical P L r k] [IsPairwiseBalanced P L m]
    (hk : 0 < k) (hkv : k < Fintype.card P) [Nonempty L] :
    0 < r ∧ m < r ∧ r < Fintype.card L := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hr : 0 < r := blockDesign_pos_r_of_nonempty (P := P) (L := L) hk
  obtain ⟨hvb, hmr⟩ := blockDesign_fund_eq (P := P) (L := L) (r := r) (k := k) (m := m)
  have hm_lt : m < r := by
    have hlt : m * (Fintype.card P - 1) < r * (Fintype.card P - 1) := by
      rw [hmr]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hr
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hr_lt : r < Fintype.card L := by
    have hlt : r * k < Fintype.card L * k := by
      rw [← hvb, mul_comm r k]
      exact Nat.mul_lt_mul_of_pos_right hkv hr
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hr, hm_lt, hr_lt⟩

/-- The complete `(v, k)`-design `(Fin v, HammingWeightVec (Fin v) k)` is tactical with
bidegree `((v - 1).choose (k - 1), k)` for `1 ≤ k`. -/
theorem hammingWeightVec_isTactical (v : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsTactical (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) k := by
  simpa only [Fintype.card_fin] using isTactical_hammingWeightVec (Fin v) hk

/-- The complete `(v, k)`-design `(Fin v, HammingWeightVec (Fin v) k)` is a block design with
parameters `(k, if 2 ≤ k then (v - 2).choose (k - 2) else 0)` for `1 ≤ k ≤ v`. -/
theorem hammingWeightVec_isBlockDesign {v k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ v) :
    IsBlockDesign (Fin v) (HammingWeightVec (Fin v) k) k
      (if 2 ≤ k then (v - 2).choose (k - 2) else 0) := by
  simpa only [Fintype.card_fin] using
    isBlockDesign_hammingWeightVec (Fin v) hk₁ (by simpa only [Fintype.card_fin] using hk₂)

/-- Number of blocks in the complete `(v, k)`-design `HammingWeightVec (Fin v) k` is
`v.choose k`. -/
lemma card_hammingWeightVec_fin (v k : ℕ) :
    Fintype.card (HammingWeightVec (Fin v) k) = v.choose k := by
  simpa only [Fintype.card_fin] using card_hammingWeightVec (Fin v) k

/-- For `k ≤ v`, `HammingWeightVec (Fin v) k` is nonempty. -/
lemma hammingWeightVec_nonempty {v k : ℕ} (hkv : k ≤ v) :
    Nonempty (HammingWeightVec (Fin v) k) :=
  Fintype.card_pos_iff.mp (by rw [card_hammingWeightVec_fin]; exact Nat.choose_pos hkv)

/-- Strict parameter inequalities for the complete `(v, k)`-design when `1 ≤ k < v`. -/
theorem hammingWeightVec_params_strict_ineq {v k : ℕ} (hk₁ : 1 ≤ k) (hkv : k < v) :
    let b := Fintype.card (HammingWeightVec (Fin v) k)
    let r := (v - 1).choose (k - 1)
    let m := if 2 ≤ k then (v - 2).choose (k - 2) else 0
    0 < k ∧ k < v ∧ m < r ∧ r < b := by
  have : IsTactical (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) k :=
    hammingWeightVec_isTactical v hk₁
  have : IsBlockDesign (Fin v) (HammingWeightVec (Fin v) k) k
      (if 2 ≤ k then (v - 2).choose (k - 2) else 0) :=
    hammingWeightVec_isBlockDesign hk₁ hkv.le
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv.le
  obtain ⟨_, hmr, hrb⟩ := blockDesign_param_ineq (P := Fin v)
    (L := HammingWeightVec (Fin v) k) (r := (v - 1).choose (k - 1)) (k := k)
    (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hk₁ (by simpa using hkv)
  exact ⟨hk₁, hkv, hmr, hrb⟩

/-- Every finite incidence configuration admitting a resolution is `r`-point-regular. -/
theorem resolution_exists_isPointRegular {P L : Type*} [Fintype L] [DecidableEq L]
    [Membership P L] {R : Finpartition (Finset.univ : Finset L)} (hR : IsResolution P R) :
    ∃ r : ℕ, IsPointRegular P L r :=
  IsResolution.exists_isPointRegular hR

/-- For any `α`-resolution class `C` of a `k`-line-regular configuration,
`k * C.card = Fintype.card P * α`. -/
theorem resolutionClass_card_mul_eq {P L : Type*} [Fintype P] [Membership P L] {k α : ℕ}
    [IsLineRegular P L k] {C : Finset L} (hC : IsResolutionClass P C α) :
    k * C.card = Fintype.card P * α :=
  hC.card_mul_eq_card_mul_alpha

/-- For any resolution `R` of an `r`-point-regular configuration on `[Nonempty P]` with class
indices `αFn`, the part sizes sum to `|L|` and the class indices sum to `r`. -/
theorem resolution_sum_card_and_alpha {P L : Type*} [Fintype L] [DecidableEq L] [Membership P L]
    {r : ℕ} [IsPointRegular P L r] [Nonempty P] {R : Finpartition (Finset.univ : Finset L)}
    {αFn : Finset L → ℕ} (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) :
    ∑ C ∈ R.parts, C.card = Fintype.card L ∧ ∑ C ∈ R.parts, αFn C = r :=
  ⟨IsResolution.sum_card_parts_eq (P := P) (isResolution_iff.mpr fun C hC ↦ ⟨αFn C, hR C hC⟩),
    IsResolution.sum_alpha_eq_of_isPointRegular hR⟩

end BlockDesignParams

/-! ### Block design mechanism and incidence matrix representation -/

section BlockDesignMechanism

/-- Block design $\varepsilon$-LDP mechanism $\tilde{Q}(z \mid x)$ on point-line incidence
`(P, L)` with point-regularity parameter $r$:
$\tilde{Q}(z \mid x) = \frac{e^\varepsilon}{(e^\varepsilon - 1) r + |L|}$ if $x \in z$, and
$\frac{1}{(e^\varepsilon - 1) r + |L|}$ otherwise. -/
noncomputable def blockDesignMech (P L : Type*) [Fintype L] [Membership P L]
    (r : ℕ) (ε : ℝ) (x : P) (z : L) : ℝ := by
  classical
  exact if x ∈ z then Real.exp ε / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ))
    else 1 / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ))

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockDesignMech`. -/
lemma blockDesignMech_def (P L : Type*) [Fintype L] [Membership P L] (r : ℕ) (ε : ℝ) :
    blockDesignMech P L r ε = fun x z ↦ by
      classical
      exact if x ∈ z then Real.exp ε / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ))
        else 1 / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)) := by rfl

/-- Evaluation of `blockDesignMech` when `x ∈ z`. -/
@[simp]
lemma blockDesignMech_apply_of_mem {P L : Type*} [Fintype L] [Membership P L]
    (r : ℕ) (ε : ℝ) {x : P} {z : L} (h : x ∈ z) :
    blockDesignMech P L r ε x z =
      Real.exp ε / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)) := by
  classical
  simp [blockDesignMech_def, h]

/-- Evaluation of `blockDesignMech` when `x ∉ z`. -/
@[simp]
lemma blockDesignMech_apply_of_notMem {P L : Type*} [Fintype L] [Membership P L]
    (r : ℕ) (ε : ℝ) {x : P} {z : L} (h : x ∉ z) :
    blockDesignMech P L r ε x z =
      1 / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)) := by
  classical
  simp [blockDesignMech_def, h]

/-- Explicit `if`-formula for `blockDesignMech` under any decidable incidence instance. -/
lemma blockDesignMech_apply {P L : Type*} [Fintype L] [Membership P L]
    (r : ℕ) (ε : ℝ) (x : P) (z : L) [Decidable (x ∈ z)] :
    blockDesignMech P L r ε x z =
      if x ∈ z then Real.exp ε / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ))
      else 1 / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)) := by
  by_cases h : x ∈ z <;> simp [h]

/-- Positivity of the block design normalization denominator `(e^ε - 1) * r + |L|` for `ε ≥ 0`
and `[Nonempty L]`. -/
lemma blockDesignMech_denom_pos (L : Type*) [Fintype L] [Nonempty L] (r : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    0 < (Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ) := by
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hcard : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 ≤ (Real.exp ε - 1) * (r : ℝ) := mul_nonneg hexp (Nat.cast_nonneg r)
  linarith

/-- Incidence-matrix formula for `blockDesignMech`: substituting `0 ↦ 1` and `1 ↦ e^ε` in
`Configuration.incidenceMatrix ℝ P L` and dividing by `(e^ε - 1) * r + |L|`. -/
theorem blockDesignMech_eq_incidenceMatrix (P L : Type*) [Fintype L] [Membership P L]
    (r : ℕ) (ε : ℝ) (x : P) (z : L) :
    blockDesignMech P L r ε x z =
      ((Real.exp ε - 1) * incidenceMatrix ℝ P L x z + 1) /
        ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)) := by
  by_cases h : x ∈ z <;> simp [h]

/-- Every `r`-point-regular configuration `(P, L)` with `[Nonempty P]`, `[Nonempty L]`, and
`ε ≥ 0` defines a valid no-shared privacy mechanism `blockDesignMech P L r ε`. -/
theorem isNoSharedMechanism_blockDesignMech {P L : Type*} [Fintype L] [Membership P L]
    [Nonempty P] [Nonempty L] {r : ℕ} [IsPointRegular P L r] {ε : ℝ} (hε : 0 ≤ ε) :
    IsNoSharedMechanism (blockDesignMech P L r ε) := by
  have hD : 0 < (Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ) :=
    blockDesignMech_denom_pos L r hε
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rw [isNoSharedMechanism_iff]
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩, fun z ↦ ?_⟩
  · rw [blockDesignMech_eq_incidenceMatrix]
    have hinc : 0 ≤ incidenceMatrix ℝ P L x z := by by_cases h : x ∈ z <;> simp [h]
    positivity
  · simp_rw [blockDesignMech_eq_incidenceMatrix, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_incidenceMatrix_row ℝ L x,
      IsPointRegular.lineCount_eq (L := L) (r := r) x, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact div_self hD.ne'
  · obtain ⟨x₀⟩ := ‹Nonempty P›
    refine ⟨x₀, ?_⟩
    rw [blockDesignMech_eq_incidenceMatrix]
    have hinc : 0 ≤ incidenceMatrix ℝ P L x₀ z := by by_cases h : x₀ ∈ z <;> simp [h]
    positivity

/-- For any `r`-point-regular configuration `(P, L)` with `[Nonempty P]`, `[Nonempty L]`, and
`ε > 0`, `blockDesignMech P L r ε` satisfies `IsNoSharedLDP ... ε`. -/
theorem isNoSharedLDP_blockDesignMech {P L : Type*} [Fintype L] [Membership P L]
    [Nonempty P] [Nonempty L] {r : ℕ} [IsPointRegular P L r] {ε : ℝ} (hε : 0 < ε) :
    IsNoSharedLDP (blockDesignMech P L r ε) ε := by
  have hD : 0 < (Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ) :=
    blockDesignMech_denom_pos L r hε.le
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  rw [isNoSharedLDP_iff_pointwise]
  refine ⟨hε, isNoSharedMechanism_blockDesignMech hε.le, fun x x' z ↦ ?_⟩
  by_cases hx : x ∈ z <;> by_cases hx' : x' ∈ z
  · rw [blockDesignMech_apply_of_mem _ _ hx, blockDesignMech_apply_of_mem _ _ hx']
    exact le_mul_of_one_le_left (by positivity) hexp1
  · rw [blockDesignMech_apply_of_mem _ _ hx, blockDesignMech_apply_of_notMem _ _ hx',
      mul_div_assoc', mul_one]
  · rw [blockDesignMech_apply_of_notMem _ _ hx, blockDesignMech_apply_of_mem _ _ hx']
    calc 1 / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ))
        ≤ Real.exp ε / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)) := by gcongr
      _ ≤ Real.exp ε * (Real.exp ε / ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ))) :=
          le_mul_of_one_le_left (by positivity) hexp1
  · rw [blockDesignMech_apply_of_notMem _ _ hx, blockDesignMech_apply_of_notMem _ _ hx']
    exact le_mul_of_one_le_left (by positivity) hexp1

/-- Convenience `IsNoSharedLDP` theorem for `[IsBlockDesign P L k m]` when `2 ≤ k`. -/
theorem isNoSharedLDP_blockDesignMech_of_isBlockDesign {P L : Type*} [Finite P] [Fintype L]
    [Membership P L] [Nonempty P] [Nonempty L] {k m : ℕ} [IsBlockDesign P L k m]
    (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    IsNoSharedLDP (blockDesignMech P L (replicationNumber P k m) ε) ε := by
  have : IsPointRegular P L (replicationNumber P k m) := IsBlockDesign.isPointRegular hk
  exact isNoSharedLDP_blockDesignMech hε

/-- All outputs `z : L` are active under `blockDesignMech P L r ε`. -/
lemma activeOutputs_blockDesignMech {P L : Type*} [Fintype L] [Membership P L]
    [Nonempty P] [Nonempty L] {r : ℕ} [IsPointRegular P L r] {ε : ℝ} (hε : 0 ≤ ε) :
    activeOutputs (fun (_ : Unit) ↦ blockDesignMech P L r ε) () = Finset.univ :=
  activeOutputs_eq_univ_of_forall_exists_pos (isNoSharedMechanism_blockDesignMech hε).exists_pos

/-- Uncoded communication cost of `blockDesignMech P L r ε` equals
`Real.logb 2 (Fintype.card L)`. -/
theorem commCost_blockDesignMech {P L : Type*} [Fintype L] [Membership P L]
    [Nonempty P] [Nonempty L] {r : ℕ} [IsPointRegular P L r] {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ blockDesignMech P L r ε) =
      Real.logb 2 (Fintype.card L) :=
  commCost_noShared_eq (isNoSharedMechanism_blockDesignMech hε)

end BlockDesignMechanism

/-! ### Canonical unbiased estimator and worst-case risk -/

section CanonicalEstimatorAndRisk

/-- Incidence count $N_x(Z_1, \dots, Z_n) = \sum_{i=1}^n \mathbbm{1}(x \in Z_i)$ of observed
blocks containing $x \in P$. -/
noncomputable def blockDesignCount (P L : Type*) [Membership P L] {n : ℕ} (x : P)
    (z : Fin n → L) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ x ∈ z i).card

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockDesignCount`. -/
lemma blockDesignCount_def (P L : Type*) [Membership P L] {n : ℕ} (x : P) (z : Fin n → L) :
    blockDesignCount P L x z =
      by classical exact (Finset.univ.filter fun i : Fin n ↦ x ∈ z i).card := by rfl

/-- Real cast of `blockDesignCount P L x z` as the sum of incidence-matrix entries
`∑ i : Fin n, incidenceMatrix ℝ P L x (z i)`. -/
lemma blockDesignCount_cast_eq_sum_incidenceMatrix (P L : Type*) [Membership P L] {n : ℕ}
    (x : P) (z : Fin n → L) :
    (blockDesignCount P L x z : ℝ) = ∑ i : Fin n, incidenceMatrix ℝ P L x (z i) := by
  classical
  rw [blockDesignCount_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x ∈ z i <;> simp [h]

/-- Real cast of `blockDesignCount P L x z` as an indicator sum under any decidable incidence
instance. -/
lemma blockDesignCount_cast_eq_sum (P L : Type*) [Membership P L] {n : ℕ}
    (x : P) (z : Fin n → L) [∀ i : Fin n, Decidable (x ∈ z i)] :
    (blockDesignCount P L x z : ℝ) = ∑ i : Fin n, if x ∈ z i then (1 : ℝ) else 0 := by
  rw [blockDesignCount_cast_eq_sum_incidenceMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact incidenceMatrix_apply x (z i)

/-- Canonical unbiased estimator $\tilde{P}_{n, x}(Z_1, \dots, Z_n)$ for a
$(v, b, r, k, \lambda, \varepsilon)$-block design mechanism:
$\frac{(v - 1)(k e^\varepsilon + v - k)}{n k (v - k)(e^\varepsilon - 1)} N_x(Z_1, \dots, Z_n) -
\frac{(k - 1)e^\varepsilon + v - k}{(v - k)(e^\varepsilon - 1)}$. -/
noncomputable def blockDesignEstimator (n v k : ℕ) (L : Type*) [Membership (Fin v) L]
    (ε : ℝ) (z : Fin n → L) (x : Fin v) : ℝ :=
  ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) /
      ((n : ℝ) * (k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) *
      (blockDesignCount (Fin v) L x z : ℝ) -
    (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - (k : ℝ)) /
      (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1))

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockDesignEstimator`. -/
lemma blockDesignEstimator_def (n v k : ℕ) (L : Type*) [Membership (Fin v) L] (ε : ℝ) :
    blockDesignEstimator n v k L ε = fun z x ↦
      ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) /
          ((n : ℝ) * (k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) *
          (blockDesignCount (Fin v) L x z : ℝ) -
        (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - (k : ℝ)) /
          (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.blockDesignEstimator`. -/
@[simp]
lemma blockDesignEstimator_apply (n v k : ℕ) (L : Type*) [Membership (Fin v) L] (ε : ℝ)
    (z : Fin n → L) (x : Fin v) :
    blockDesignEstimator n v k L ε z x =
      ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) /
          ((n : ℝ) * (k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) *
          (blockDesignCount (Fin v) L x z : ℝ) -
        (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - (k : ℝ)) /
          (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) := by rfl

private lemma sum_prodTypeDist_coord_mul {n : ℕ} {L : Type*} [Fintype L]
    {q : L → ℝ} (hq : IsProbDist q) (i : Fin n) (f : L → ℝ) :
    ∑ z : Fin n → L, prodTypeDist (fun _ ↦ q) z * f (z i) = ∑ l : L, q l * f l := by
  classical
  rw [sum_typeProfile_eq_sum_otherTypes i]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have ht : ∀ θo : OtherTypes (fun _ : Fin n ↦ L) i,
      prodTypeDist (fun _ ↦ q) (extendProfile i l θo) * f (extendProfile i l θo i) =
        otherTypeDist (fun _ ↦ q) i θo * (q l * f l) := fun θo ↦ by
    rw [prodTypeDist_extendProfile, extendProfile_self]; ring
  simp_rw [ht, ← Finset.sum_mul, sum_otherTypeDist (fun _ ↦ hq) i, one_mul]

private lemma sum_prodTypeDist_pair_mul_eq_zero {n : ℕ} {L : Type*} [Fintype L]
    {q : L → ℝ} {i j : Fin n} (hij : i ≠ j) {f : L → ℝ} (hf : ∑ l : L, q l * f l = 0) :
    ∑ z : Fin n → L, prodTypeDist (fun _ ↦ q) z * (f (z i) * f (z j)) = 0 := by
  classical
  rw [sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun θo _ ↦ ?_
  have hs : ∀ l : L,
      prodTypeDist (fun _ ↦ q) (extendProfile i l θo) *
          (f (extendProfile i l θo i) * f (extendProfile i l θo j)) =
        (otherTypeDist (fun _ ↦ q) i θo * f (θo ⟨j, hij.symm⟩)) * (q l * f l) := fun l ↦ by
    rw [prodTypeDist_extendProfile, extendProfile_self, extendProfile_ne hij.symm]; ring
  simp_rw [hs, ← Finset.mul_sum, hf, mul_zero]

private lemma sum_prodTypeDist_sum_sq {n : ℕ} {L : Type*} [Fintype L]
    {q : L → ℝ} (hq : IsProbDist q) {f : L → ℝ} (hf : ∑ l : L, q l * f l = 0) :
    ∑ z : Fin n → L, prodTypeDist (fun _ ↦ q) z * (∑ i : Fin n, f (z i)) ^ 2 =
      (n : ℝ) * ∑ l : L, q l * f l ^ 2 := by
  have hsq : ∀ z : Fin n → L,
      prodTypeDist (fun _ ↦ q) z * (∑ i : Fin n, f (z i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, prodTypeDist (fun _ ↦ q) z * (f (z i) * f (z j)) := fun z ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      ∑ z : Fin n → L, ∑ j : Fin n, prodTypeDist (fun _ ↦ q) z * (f (z i) * f (z j)) =
        ∑ l : L, q l * f l ^ 2 := fun i ↦ by
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∑ z : Fin n → L, prodTypeDist (fun _ ↦ q) z * (f (z i) * f (z i)) =
        ∑ l : L, q l * f l ^ 2 := by
      simp_rw [← sq]
      exact sum_prodTypeDist_coord_mul hq i fun l ↦ f l ^ 2
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ∑ z : Fin n → L, prodTypeDist (fun _ ↦ q) z * (f (z i) * f (z j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        sum_prodTypeDist_pair_mul_eq_zero (Finset.mem_erase.mp hj).1.symm hf
    rw [hdiag, hoff, add_zero]
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Marginal probability $\mathbb{P}(x \in Z)$ that the block output $Z$ of
`blockDesignMech (Fin v) L r ε` contains $x \in \mathrm{Fin}\,v$ under prior $P_X$. -/
noncomputable def blockDesignHitProb (v : ℕ) (L : Type*) [Fintype L] [Membership (Fin v) L]
    (P_X : Fin v → ℝ) (r : ℕ) (ε : ℝ) (x : Fin v) : ℝ :=
  ∑ z : L, incidenceMatrix ℝ (Fin v) L x z *
    ∑ x' : Fin v, P_X x' * blockDesignMech (Fin v) L r ε x' z

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockDesignHitProb`. -/
lemma blockDesignHitProb_def (v : ℕ) (L : Type*) [Fintype L] [Membership (Fin v) L]
    (P_X : Fin v → ℝ) (r : ℕ) (ε : ℝ) :
    blockDesignHitProb v L P_X r ε = fun x ↦
      ∑ z : L, incidenceMatrix ℝ (Fin v) L x z *
        ∑ x' : Fin v, P_X x' * blockDesignMech (Fin v) L r ε x' z := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.blockDesignHitProb`. -/
@[simp]
lemma blockDesignHitProb_apply (v : ℕ) (L : Type*) [Fintype L] [Membership (Fin v) L]
    (P_X : Fin v → ℝ) (r : ℕ) (ε : ℝ) (x : Fin v) :
    blockDesignHitProb v L P_X r ε x =
      ∑ z : L, incidenceMatrix ℝ (Fin v) L x z *
        ∑ x' : Fin v, P_X x' * blockDesignMech (Fin v) L r ε x' z := by rfl

private lemma isProbDist_blockDesignPushforward {v r : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty (Fin v)] [Nonempty L] [IsPointRegular (Fin v) L r]
    {ε : ℝ} (hε : 0 ≤ ε) {P_X : Fin v → ℝ} (hX : IsProbDist P_X) :
    IsProbDist (fun z : L ↦ ∑ x' : Fin v, P_X x' * blockDesignMech (Fin v) L r ε x' z) := by
  have hmech := isNoSharedMechanism_blockDesignMech (P := Fin v) (L := L) (r := r) hε
  refine isProbDist_iff.mpr ⟨fun z ↦ Finset.sum_nonneg fun x' _ ↦
    mul_nonneg (hX.nonneg x') ((hmech.isProbDist x').nonneg z), ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun x' ↦ (hmech.isProbDist x').sum_eq_one, mul_one, hX.sum_eq_one]

private lemma blockDesign_denoms_pos {n v k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    0 < (n : ℝ) ∧ 0 < (v : ℝ) ∧ 0 < (k : ℝ) ∧ 0 < (v : ℝ) - k ∧ 0 < (v : ℝ) - 1 ∧
      0 < Real.exp ε - 1 ∧ 0 < (k : ℝ) * Real.exp ε + (v : ℝ) - k := by
  have hv1 : (2 : ℝ) ≤ v := by exact_mod_cast (show 2 ≤ v by omega)
  have hexp_pos := Real.exp_pos ε
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hvk : (0 : ℝ) < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkv)
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  exact ⟨Nat.cast_pos.mpr hn, Nat.cast_pos.mpr (lt_trans hk hkv), hk', hvk, by linarith,
    hexp_sub, by nlinarith⟩

private lemma blockDesignHitProb_eq {v : ℕ} {L : Type*} [Fintype L] [Membership (Fin v) L]
    {r k m : ℕ} [IsTactical (Fin v) L r k] [IsPairwiseBalanced (Fin v) L m]
    (hk : 0 < k) (hkv : k < v) [Nonempty L] {ε : ℝ} (hε : 0 < ε)
    {P_X : Fin v → ℝ} (hX : IsProbDist P_X) (x : Fin v) :
    blockDesignHitProb v L P_X r ε x =
      ((k : ℝ) * ((v : ℝ) - k) * (Real.exp ε - 1)) /
          (((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k)) * P_X x +
        ((k : ℝ) * (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - k)) /
          (((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k)) := by
  classical
  have : Nonempty (Fin v) := ⟨⟨0, lt_trans hk hkv⟩⟩
  obtain ⟨hvb_nat, hmr_nat⟩ := blockDesign_fund_eq (P := Fin v) (L := L) (r := r) (k := k) (m := m)
  have hvb : (v : ℝ) * (r : ℝ) = (Fintype.card L : ℝ) * (k : ℝ) := by
    simpa [Fintype.card_fin] using congrArg (Nat.cast (R := ℝ)) hvb_nat
  have hmr : (m : ℝ) * ((v : ℝ) - 1) = (r : ℝ) * ((k : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) hmr_nat
    have hv1 : 1 ≤ v := by omega
    have hk1 : 1 ≤ k := by omega
    rw [Fintype.card_fin] at h
    push_cast [Nat.cast_sub hv1, Nat.cast_sub hk1] at h
    exact h
  let D : ℝ := (Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)
  have hD_pos : 0 < D := blockDesignMech_denom_pos L r hε.le
  have hgram : ∀ x' : Fin v,
      ∑ z : L, incidenceMatrix ℝ (Fin v) L x z * blockDesignMech (Fin v) L r ε x' z =
        ((Real.exp ε - 1) * (if x = x' then (r : ℝ) else (m : ℝ)) + (r : ℝ)) / D := by
    intro x'
    have hmul : ∀ z : L,
        incidenceMatrix ℝ (Fin v) L x z * blockDesignMech (Fin v) L r ε x' z =
          ((Real.exp ε - 1) * (incidenceMatrix ℝ (Fin v) L x z *
            (incidenceMatrix ℝ (Fin v) L)ᵀ z x') + incidenceMatrix ℝ (Fin v) L x z) / D := by
      intro z; rw [blockDesignMech_eq_incidenceMatrix, Matrix.transpose_apply]; dsimp [D]; ring
    simp_rw [hmul, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ z : L, incidenceMatrix ℝ (Fin v) L x z *
        (incidenceMatrix ℝ (Fin v) L)ᵀ z x' = if x = x' then (r : ℝ) else (m : ℝ) := by
      rw [← Matrix.mul_apply]
      rcases eq_or_ne x x' with rfl | hne
      · simp [incidenceMatrix_mul_transpose_diag, IsPointRegular.lineCount_eq (L := L) (r := r) x]
      · simp [hne, IsPairwiseBalanced.incidenceMatrix_mul_transpose_apply_of_ne ℝ (m := m) hne]
    have h2 : ∑ z : L, incidenceMatrix ℝ (Fin v) L x z = (r : ℝ) := by
      rw [sum_incidenceMatrix_row, IsPointRegular.lineCount_eq (L := L) (r := r) x]
    rw [h1, h2]
  have hswap : blockDesignHitProb v L P_X r ε x =
      ∑ x' : Fin v, P_X x' *
        ∑ z : L, incidenceMatrix ℝ (Fin v) L x z * blockDesignMech (Fin v) L r ε x' z := by
    rw [blockDesignHitProb_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hswap]
  simp_rw [hgram]
  have hsum_split : ∑ x' : Fin v, P_X x' *
      (((Real.exp ε - 1) * (if x = x' then (r : ℝ) else (m : ℝ)) + (r : ℝ)) / D) =
      ((Real.exp ε - 1) * ((r : ℝ) - (m : ℝ)) / D) * P_X x +
        ((Real.exp ε - 1) * (m : ℝ) + (r : ℝ)) / D := by
    have hterm : ∀ x' : Fin v,
        P_X x' * (((Real.exp ε - 1) * (if x = x' then (r : ℝ) else (m : ℝ)) + (r : ℝ)) / D) =
          ((Real.exp ε - 1) * ((r : ℝ) - (m : ℝ)) / D) * (if x' = x then P_X x else 0) +
            (((Real.exp ε - 1) * (m : ℝ) + (r : ℝ)) / D) * P_X x' := fun x' ↦ by
      rcases eq_or_ne x' x with rfl | hne
      · simp; ring
      · simp [hne, ne_comm.mp hne]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_ite_eq', hX.sum_eq_one]
  rw [hsum_split]
  obtain ⟨_, _, hk_pos, _, hv1_pos, _, hden2⟩ := blockDesign_denoms_pos one_pos hk hkv hε
  have hkD : (k : ℝ) * D = (r : ℝ) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) := by
    dsimp [D]; linear_combination -hvb
  have hcoeffA : (Real.exp ε - 1) * ((r : ℝ) - (m : ℝ)) / D =
      ((k : ℝ) * ((v : ℝ) - k) * (Real.exp ε - 1)) /
        (((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k)) := by
    rw [div_eq_div_iff hD_pos.ne' (mul_pos hv1_pos hden2).ne']
    have hrm : ((v : ℝ) - 1) * ((r : ℝ) - (m : ℝ)) = (r : ℝ) * ((v : ℝ) - k) := by linarith [hmr]
    linear_combination ((Real.exp ε - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k)) * hrm -
      ((v : ℝ) - k) * (Real.exp ε - 1) * hkD
  have hcoeffB : ((Real.exp ε - 1) * (m : ℝ) + (r : ℝ)) / D =
      ((k : ℝ) * (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - k)) /
        (((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k)) := by
    rw [div_eq_div_iff hD_pos.ne' (mul_pos hv1_pos hden2).ne']
    have hmk : (k : ℝ) * ((v : ℝ) - 1) * ((Real.exp ε - 1) * (m : ℝ) + (r : ℝ)) =
        (r : ℝ) * (k : ℝ) * (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - k) := by
      linear_combination (k : ℝ) * (Real.exp ε - 1) * hmr
    exact mul_right_cancel₀ hk_pos.ne' <| by
      linear_combination ((k : ℝ) * Real.exp ε + (v : ℝ) - k) * hmk -
        (k : ℝ) * (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - k) * hkD
  rw [hcoeffA, hcoeffB]

private lemma sum_blockDesignHitProb {v : ℕ} {L : Type*} [Fintype L] [Membership (Fin v) L]
    {r k : ℕ} [IsTactical (Fin v) L r k] [Nonempty L] {ε : ℝ} (hε : 0 ≤ ε)
    {P_X : Fin v → ℝ} (hX : IsProbDist P_X) :
    ∑ x : Fin v, blockDesignHitProb v L P_X r ε x = (k : ℝ) := by
  have : Nonempty (Fin v) := by
    by_contra! h
    have : IsEmpty (Fin v) := h
    have h0 : ∑ x : Fin v, P_X x = 0 := by simp
    linarith [hX.sum_eq_one]
  let q : L → ℝ := fun z ↦ ∑ x' : Fin v, P_X x' * blockDesignMech (Fin v) L r ε x' z
  have hq : IsProbDist q := isProbDist_blockDesignPushforward hε hX
  simp_rw [blockDesignHitProb_apply]
  change ∑ x : Fin v, ∑ z : L, incidenceMatrix ℝ (Fin v) L x z * q z = (k : ℝ)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_incidenceMatrix_col ℝ (Fin v),
    IsLineRegular.pointCount_eq (P := Fin v) (k := k)]
  rw [← Finset.mul_sum, hq.sum_eq_one, mul_one]

/-- The canonical estimator `blockDesignEstimator n v k L ε` is unbiased for the block design
mechanism `blockDesignMech (Fin v) L r ε` whenever `0 < n`, `0 < k < v`, `0 < ε`, and `(Fin v, L)`
is an `(r, k)`-tactical, `m`-pairwise balanced design with `[Nonempty L]`. -/
theorem isUnbiasedNoShared_blockDesign {n v k r m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedNoShared (blockDesignMech (Fin v) L r ε) (blockDesignEstimator n v k L ε) := by
  have : Nonempty (Fin v) := ⟨⟨0, lt_trans hk hkv⟩⟩
  obtain ⟨hn_pos, _, hk_pos, hvk_pos, hv1_pos, hexp_sub, hden2⟩ :=
    blockDesign_denoms_pos hn hk hkv hε
  rw [isUnbiasedNoShared_iff]
  intro P_X hX x
  let q : L → ℝ := fun z ↦ ∑ x' : Fin v, P_X x' * blockDesignMech (Fin v) L r ε x' z
  have hq : IsProbDist q := isProbDist_blockDesignPushforward hε.le hX
  have hP : IsProbDist (prodTypeDist (fun _ : Fin n ↦ q)) := isProbDist_prodTypeDist fun _ ↦ hq
  have hsw : ∀ z : Fin n → L,
      noSharedSampleWeight n v P_X (blockDesignMech (Fin v) L r ε) z =
        prodTypeDist (fun _ ↦ q) z := fun z ↦ by
    simp only [noSharedSampleWeight_apply, prodTypeDist_apply]; rfl
  let c₁ : ℝ := ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) /
    ((n : ℝ) * (k : ℝ) * ((v : ℝ) - k) * (Real.exp ε - 1))
  let c₀ : ℝ := (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - k) /
    (((v : ℝ) - k) * (Real.exp ε - 1))
  have hsplit : ∀ z : Fin n → L,
      prodTypeDist (fun _ ↦ q) z * blockDesignEstimator n v k L ε z x =
        c₁ * (∑ i : Fin n, prodTypeDist (fun _ ↦ q) z * incidenceMatrix ℝ (Fin v) L x (z i)) -
          c₀ * prodTypeDist (fun _ ↦ q) z := fun z ↦ by
    have hest : blockDesignEstimator n v k L ε z x =
        c₁ * (∑ i : Fin n, incidenceMatrix ℝ (Fin v) L x (z i)) - c₀ := by
      rw [blockDesignEstimator_apply, blockDesignCount_cast_eq_sum_incidenceMatrix]
    rw [hest, mul_sub, mul_left_comm, Finset.mul_sum]; ring
  simp_rw [hsw, hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.sum_eq_one, mul_one,
    Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      ∑ z : Fin n → L, prodTypeDist (fun _ ↦ q) z * incidenceMatrix ℝ (Fin v) L x (z i) =
        blockDesignHitProb v L P_X r ε x := fun i ↦ by
    rw [sum_prodTypeDist_coord_mul hq i (fun l ↦ incidenceMatrix ℝ (Fin v) L x l),
      blockDesignHitProb_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp [q]; ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [blockDesignHitProb_eq (m := m) hk hkv hε hX x]
  dsimp [c₁, c₀]
  field_simp [hn_pos.ne', hk_pos.ne', hvk_pos.ne', hv1_pos.ne', hexp_sub.ne', hden2.ne']
  ring

/-- Convenience unbiasedness corollary for `[IsBlockDesign (Fin v) L k m]` when `2 ≤ k < v`. -/
theorem isUnbiasedNoShared_blockDesign_of_isBlockDesign {n v k m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsBlockDesign (Fin v) L k m]
    (hn : 0 < n) (hk : 2 ≤ k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedNoShared (blockDesignMech (Fin v) L (replicationNumber (Fin v) k m) ε)
      (blockDesignEstimator n v k L ε) := by
  have : IsTactical (Fin v) L (replicationNumber (Fin v) k m) k := IsBlockDesign.isTactical hk
  exact isUnbiasedNoShared_blockDesign (m := m) hn (by omega) hkv hε

/-- Exact expected squared $\ell_2$ error of the canonical block design scheme at any prior
$P_X$ in terms of the per-coordinate block hit probabilities $p_x$. -/
theorem noSharedExpectedSqError_blockDesign_eq {n v k r m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) {P_X : Fin v → ℝ} (hX : IsProbDist P_X) :
    noSharedExpectedSqError P_X (blockDesignMech (Fin v) L r ε)
        (blockDesignEstimator n v k L ε) =
      (((v : ℝ) - 1) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) ^ 2 /
          ((n : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) - k) ^ 2 * (Real.exp ε - 1) ^ 2)) *
        ∑ x : Fin v,
          blockDesignHitProb v L P_X r ε x * (1 - blockDesignHitProb v L P_X r ε x) := by
  have : Nonempty (Fin v) := ⟨⟨0, lt_trans hk hkv⟩⟩
  obtain ⟨hn_pos, _, hk_pos, hvk_pos, hv1_pos, hexp_sub, hden2⟩ :=
    blockDesign_denoms_pos hn hk hkv hε
  let q : L → ℝ := fun z ↦ ∑ x' : Fin v, P_X x' * blockDesignMech (Fin v) L r ε x' z
  have hq : IsProbDist q := isProbDist_blockDesignPushforward hε.le hX
  have hsw : ∀ z : Fin n → L,
      noSharedSampleWeight n v P_X (blockDesignMech (Fin v) L r ε) z =
        prodTypeDist (fun _ ↦ q) z := fun z ↦ by
    simp only [noSharedSampleWeight_apply, prodTypeDist_apply]; rfl
  rw [noSharedExpectedSqError_eq_sum]
  simp_rw [hsw, Finset.mul_sum]
  rw [Finset.sum_comm]
  let c₁ : ℝ := ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) /
    ((n : ℝ) * (k : ℝ) * ((v : ℝ) - k) * (Real.exp ε - 1))
  let c₀ : ℝ := (((k : ℝ) - 1) * Real.exp ε + (v : ℝ) - k) /
    (((v : ℝ) - k) * (Real.exp ε - 1))
  have hcoord : ∀ x : Fin v,
      ∑ z : Fin n → L, prodTypeDist (fun _ ↦ q) z *
          (P_X x - blockDesignEstimator n v k L ε z x) ^ 2 =
        (((v : ℝ) - 1) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) ^ 2 /
            ((n : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) - k) ^ 2 * (Real.exp ε - 1) ^ 2)) *
          (blockDesignHitProb v L P_X r ε x * (1 - blockDesignHitProb v L P_X r ε x)) := fun x ↦ by
    let p : ℝ := blockDesignHitProb v L P_X r ε x
    let f : L → ℝ := fun l ↦ incidenceMatrix ℝ (Fin v) L x l - p
    have hp : ∑ l : L, incidenceMatrix ℝ (Fin v) L x l * q l = p := by
      simp only [p, q, blockDesignHitProb_apply]
    have hf_mean : ∑ l : L, q l * f l = 0 := by
      have hterm : ∀ l : L, q l * f l = incidenceMatrix ℝ (Fin v) L x l * q l - p * q l :=
        fun l ↦ by dsimp [f]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.sum_eq_one, mul_one, hp,
        sub_self]
    have hf_sq : ∑ l : L, q l * f l ^ 2 = p * (1 - p) := by
      have hN_sq : ∀ l : L,
          incidenceMatrix ℝ (Fin v) L x l * incidenceMatrix ℝ (Fin v) L x l =
            incidenceMatrix ℝ (Fin v) L x l := fun l ↦ by by_cases h : x ∈ l <;> simp [h]
      have hterm : ∀ l : L, q l * f l ^ 2 =
          (1 - 2 * p) * (incidenceMatrix ℝ (Fin v) L x l * q l) + p ^ 2 * q l := fun l ↦ by
        dsimp [f]
        calc q l * (incidenceMatrix ℝ (Fin v) L x l - p) ^ 2
            = q l * (incidenceMatrix ℝ (Fin v) L x l * incidenceMatrix ℝ (Fin v) L x l -
                2 * p * incidenceMatrix ℝ (Fin v) L x l + p ^ 2) := by ring
          _ = (1 - 2 * p) * (incidenceMatrix ℝ (Fin v) L x l * q l) + p ^ 2 * q l := by
              rw [hN_sq l]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hq.sum_eq_one, mul_one, hp]
      ring
    have hPx : P_X x = c₁ * (n : ℝ) * p - c₀ := by
      dsimp [p, c₁, c₀]
      rw [blockDesignHitProb_eq (m := m) hk hkv hε hX x]
      field_simp [hn_pos.ne', hk_pos.ne', hvk_pos.ne', hv1_pos.ne', hexp_sub.ne', hden2.ne']
      ring
    have hdiff : ∀ z : Fin n → L,
        prodTypeDist (fun _ ↦ q) z * (P_X x - blockDesignEstimator n v k L ε z x) ^ 2 =
          c₁ ^ 2 * (prodTypeDist (fun _ ↦ q) z * (∑ i : Fin n, f (z i)) ^ 2) := fun z ↦ by
      have hl : P_X x - blockDesignEstimator n v k L ε z x = -c₁ * ∑ i : Fin n, f (z i) := by
        have hest : blockDesignEstimator n v k L ε z x =
            c₁ * (∑ i : Fin n, incidenceMatrix ℝ (Fin v) L x (z i)) - c₀ := by
          rw [blockDesignEstimator_apply, blockDesignCount_cast_eq_sum_incidenceMatrix]
        rw [hest, hPx]
        dsimp [f]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      rw [hl, mul_pow, neg_sq]; ring
    simp_rw [hdiff, ← Finset.mul_sum, sum_prodTypeDist_sum_sq hq hf_mean, hf_sq]
    dsimp [c₁, p]
    field_simp [hn_pos.ne', hk_pos.ne', hvk_pos.ne', hv1_pos.ne', hexp_sub.ne', hden2.ne']
  rw [Finset.sum_congr rfl fun x _ ↦ hcoord x, ← Finset.mul_sum]

/-- Worst-case upper bound: at every prior `P_X`, the expected squared error of the canonical block
design scheme is at most `blockDesignRisk n v k ε`. -/
theorem noSharedExpectedSqError_blockDesign_le {n v k r m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) {P_X : Fin v → ℝ} (hX : IsProbDist P_X) :
    noSharedExpectedSqError P_X (blockDesignMech (Fin v) L r ε)
        (blockDesignEstimator n v k L ε) ≤
      blockDesignRisk n v k ε := by
  obtain ⟨hn_pos, hv_pos, hk_pos, hvk_pos, _, hexp_sub, _⟩ := blockDesign_denoms_pos hn hk hkv hε
  rw [noSharedExpectedSqError_blockDesign_eq (m := m) hn hk hkv hε hX]
  have hsum_p : ∑ x : Fin v, blockDesignHitProb v L P_X r ε x = (k : ℝ) :=
    sum_blockDesignHitProb hε.le hX
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin v))
    (fun x ↦ blockDesignHitProb v L P_X r ε x) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_p] at hcs
  have hsum_sq_ge : (k : ℝ) ^ 2 / (v : ℝ) ≤
      ∑ x : Fin v, blockDesignHitProb v L P_X r ε x ^ 2 := (div_le_iff₀ hv_pos).mpr (by linarith)
  have hsum_var : ∑ x : Fin v,
      blockDesignHitProb v L P_X r ε x * (1 - blockDesignHitProb v L P_X r ε x) ≤
        (k : ℝ) * ((v : ℝ) - k) / (v : ℝ) := by
    have ht : ∀ x : Fin v,
        blockDesignHitProb v L P_X r ε x * (1 - blockDesignHitProb v L P_X r ε x) =
          blockDesignHitProb v L P_X r ε x - blockDesignHitProb v L P_X r ε x ^ 2 := fun x ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, hsum_p]
    have heq : (k : ℝ) - (k : ℝ) ^ 2 / (v : ℝ) = (k : ℝ) * ((v : ℝ) - k) / (v : ℝ) := by
      field_simp [hv_pos.ne']
    linarith
  have hC_nn : 0 ≤ ((v : ℝ) - 1) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) ^ 2 /
      ((n : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) - k) ^ 2 * (Real.exp ε - 1) ^ 2) := by positivity
  calc (((v : ℝ) - 1) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) ^ 2 /
          ((n : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) - k) ^ 2 * (Real.exp ε - 1) ^ 2)) *
        ∑ x : Fin v, blockDesignHitProb v L P_X r ε x * (1 - blockDesignHitProb v L P_X r ε x)
      ≤ (((v : ℝ) - 1) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - k) ^ 2 /
          ((n : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) - k) ^ 2 * (Real.exp ε - 1) ^ 2)) *
        ((k : ℝ) * ((v : ℝ) - k) / (v : ℝ)) := mul_le_mul_of_nonneg_left hsum_var hC_nn
    _ = blockDesignRisk n v k ε := by
        rw [blockDesignRisk_def]
        field_simp [hn_pos.ne', hv_pos.ne', hk_pos.ne', hvk_pos.ne', hexp_sub.ne']

/-- At the uniform prior $P_X \equiv 1/v$, the expected squared error of the canonical block design
scheme attains `blockDesignRisk n v k ε` with equality. -/
theorem noSharedExpectedSqError_blockDesign_uniform {n v k r m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    noSharedExpectedSqError (fun _ : Fin v ↦ 1 / (v : ℝ)) (blockDesignMech (Fin v) L r ε)
        (blockDesignEstimator n v k L ε) =
      blockDesignRisk n v k ε := by
  obtain ⟨hn_pos, hv_pos, hk_pos, hvk_pos, hv1_pos, hexp_sub, hden2⟩ :=
    blockDesign_denoms_pos hn hk hkv hε
  let P_unif : Fin v → ℝ := fun _ ↦ 1 / (v : ℝ)
  have hP_unif : IsProbDist P_unif := isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    simp [P_unif, hv_pos.ne']⟩
  rw [noSharedExpectedSqError_blockDesign_eq (m := m) hn hk hkv hε hP_unif]
  have hp_unif : ∀ x : Fin v, blockDesignHitProb v L P_unif r ε x = (k : ℝ) / (v : ℝ) := fun x ↦ by
    rw [blockDesignHitProb_eq (m := m) hk hkv hε hP_unif x]
    dsimp [P_unif]
    field_simp [hv_pos.ne', hv1_pos.ne', hden2.ne']; ring
  simp_rw [hp_unif, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [blockDesignRisk_def]
  field_simp [hn_pos.ne', hv_pos.ne', hk_pos.ne', hvk_pos.ne', hexp_sub.ne']

/-- Worst-case $\ell_2^2$ estimation loss of any $(v, b, r, k, \lambda, \varepsilon)$-block design
scheme equals `blockDesignRisk n v k ε`. -/
theorem noSharedSchemeLoss_blockDesign {n v k r m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (blockDesignMech (Fin v) L r ε) (blockDesignEstimator n v k L ε) =
      blockDesignRisk n v k ε := by
  let P_unif : Fin v → ℝ := fun _ ↦ 1 / (v : ℝ)
  have hP_unif : IsProbDist P_unif := isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    simp [P_unif, Nat.cast_ne_zero.mpr (lt_trans hk hkv).ne']⟩
  refine le_antisymm
    (noSharedSchemeLoss_le_of_forall (lt_trans hk hkv) _ _ fun P_X hX ↦
      noSharedExpectedSqError_blockDesign_le (m := m) hn hk hkv hε hX) ?_
  calc blockDesignRisk n v k ε
      = noSharedExpectedSqError P_unif (blockDesignMech (Fin v) L r ε)
          (blockDesignEstimator n v k L ε) :=
          (noSharedExpectedSqError_blockDesign_uniform (m := m) hn hk hkv hε).symm
    _ ≤ noSharedSchemeLoss (blockDesignMech (Fin v) L r ε) (blockDesignEstimator n v k L ε) :=
          noSharedExpectedSqError_le_noSharedSchemeLoss hP_unif _ _

/-- Convenience worst-case loss theorem for `[IsBlockDesign (Fin v) L k m]` with `2 ≤ k < v`. -/
theorem noSharedSchemeLoss_blockDesign_of_isBlockDesign {n v k m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsBlockDesign (Fin v) L k m]
    (hn : 0 < n) (hk : 2 ≤ k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (blockDesignMech (Fin v) L (replicationNumber (Fin v) k m) ε)
        (blockDesignEstimator n v k L ε) =
      blockDesignRisk n v k ε := by
  have : IsTactical (Fin v) L (replicationNumber (Fin v) k m) k := IsBlockDesign.isTactical hk
  exact noSharedSchemeLoss_blockDesign (m := m) hn (by omega) hkv hε

end CanonicalEstimatorAndRisk

/-! ### Parameter equality, isomorphism transport, subset selection, and PUT optimality -/

section CorollariesAndSubsetSelection

/-- Two block design schemes with the same `(v, k, ε)` achieve the exact same worst-case loss. -/
theorem noSharedSchemeLoss_blockDesign_eq_of_same_params {n v k r₁ m₁ r₂ m₂ : ℕ}
    {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂] [Membership (Fin v) L₁] [Membership (Fin v) L₂]
    [Nonempty L₁] [Nonempty L₂] [IsTactical (Fin v) L₁ r₁ k] [IsPairwiseBalanced (Fin v) L₁ m₁]
    [IsTactical (Fin v) L₂ r₂ k] [IsPairwiseBalanced (Fin v) L₂ m₂]
    (hn : 0 < n) (hk : 0 < k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (blockDesignMech (Fin v) L₁ r₁ ε) (blockDesignEstimator n v k L₁ ε) =
      noSharedSchemeLoss (blockDesignMech (Fin v) L₂ r₂ ε) (blockDesignEstimator n v k L₂ ε) := by
  rw [noSharedSchemeLoss_blockDesign (L := L₁) (m := m₁) hn hk hkv hε,
    noSharedSchemeLoss_blockDesign (L := L₂) (m := m₂) hn hk hkv hε]

/-- Incidence isomorphisms preserve `blockDesignMech` on `(e.pointEquiv x, e.lineEquiv z)`. -/
lemma blockDesignMech_iso {P₁ L₁ P₂ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    [Membership P₁ L₁] [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) (r : ℕ) (ε : ℝ)
    (x : P₁) (z : L₁) :
    blockDesignMech P₂ L₂ r ε (e.pointEquiv x) (e.lineEquiv z) =
      blockDesignMech P₁ L₁ r ε x z := by
  have hcard : Fintype.card L₂ = Fintype.card L₁ := Fintype.card_congr e.lineEquiv.symm
  by_cases h : x ∈ z
  · simp [h, e.mem_iff.mpr h, hcard]
  · have h' : e.pointEquiv x ∉ e.lineEquiv z := fun hm ↦ h (e.mem_iff.mp hm)
    simp [h, h', hcard]

/-- Incidence isomorphisms preserve `blockDesignCount`. -/
lemma blockDesignCount_iso {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {n : ℕ} (x : P₁) (z : Fin n → L₁) :
    blockDesignCount P₂ L₂ (e.pointEquiv x) (fun i ↦ e.lineEquiv (z i)) =
      blockDesignCount P₁ L₁ x z := by
  classical
  simp only [blockDesignCount_def]
  congr 1
  ext i
  simp [e.mem_iff]

/-- Incidence isomorphisms preserve `blockDesignEstimator`. -/
lemma blockDesignEstimator_iso {v : ℕ} {L₁ L₂ : Type*} [Membership (Fin v) L₁]
    [Membership (Fin v) L₂] (e : Iso (Fin v) L₁ (Fin v) L₂) (n k : ℕ) (ε : ℝ)
    (z : Fin n → L₁) (x : Fin v) :
    blockDesignEstimator n v k L₂ ε (fun i ↦ e.lineEquiv (z i)) (e.pointEquiv x) =
      blockDesignEstimator n v k L₁ ε z x := by
  simp [blockDesignEstimator_apply, blockDesignCount_iso]

/-- Invariance of `noSharedSchemeLoss` under simultaneous input and output bijections. -/
lemma noSharedSchemeLoss_comp_equiv_both {n v : ℕ} {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (eX : Fin v ≃ Fin v) (eZ : Z₁ ≃ Z₂) (tildeQ : Fin v → Z₂ → ℝ)
    (tildeP_hat : (Fin n → Z₂) → Fin v → ℝ) :
    noSharedSchemeLoss (fun x z ↦ tildeQ (eX x) (eZ z))
        (fun z x ↦ tildeP_hat (fun i ↦ eZ (z i)) (eX x)) =
      noSharedSchemeLoss tildeQ tildeP_hat := by
  have herr : ∀ P_X : Fin v → ℝ,
      noSharedExpectedSqError P_X (fun x z ↦ tildeQ (eX x) (eZ z))
          (fun z x ↦ tildeP_hat (fun i ↦ eZ (z i)) (eX x)) =
        noSharedExpectedSqError (P_X ∘ eX.symm) tildeQ tildeP_hat := by
    intro P_X
    rw [noSharedExpectedSqError_eq_sum, noSharedExpectedSqError_eq_sum]
    let ePi : (Fin n → Z₁) ≃ (Fin n → Z₂) := Equiv.piCongrRight fun _ ↦ eZ
    rw [← ePi.sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hpi : ePi z = fun i ↦ eZ (z i) := by ext i; simp [ePi]
    have hsw : noSharedSampleWeight n v P_X (fun x z ↦ tildeQ (eX x) (eZ z)) z =
        noSharedSampleWeight n v (P_X ∘ eX.symm) tildeQ (ePi z) := by
      simp only [noSharedSampleWeight_apply, hpi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← eX.sum_comp fun x ↦ (P_X ∘ eX.symm) x * tildeQ x (eZ (z i))]
      exact Finset.sum_congr rfl fun x _ ↦ by simp
    have hsq : ∑ x : Fin v, (P_X x - tildeP_hat (fun i ↦ eZ (z i)) (eX x)) ^ 2 =
        ∑ x : Fin v, ((P_X ∘ eX.symm) x - tildeP_hat (ePi z) x) ^ 2 := by
      rw [← eX.sum_comp fun x ↦ ((P_X ∘ eX.symm) x - tildeP_hat (ePi z) x) ^ 2]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [hpi]
    rw [hsw, hsq]
  simp_rw [noSharedSchemeLoss_def, herr]
  congr 1; ext e
  constructor
  · rintro ⟨P_X, hP, rfl⟩
    exact ⟨P_X ∘ eX.symm, hP.comp_equiv eX.symm, rfl⟩
  · rintro ⟨P_X, hP, rfl⟩
    refine ⟨P_X ∘ eX, hP.comp_equiv eX, ?_⟩
    have hcomp : (P_X ∘ eX) ∘ eX.symm = P_X := by ext x; simp
    rw [hcomp]

/-- Block design schemes built on isomorphic incidence structures `(Fin v, L₁)` and `(Fin v, L₂)`
achieve identical worst-case estimation loss. -/
theorem noSharedSchemeLoss_blockDesign_eq_of_iso {n v k r : ℕ} {L₁ L₂ : Type*} [Fintype L₁]
    [Fintype L₂] [Membership (Fin v) L₁] [Membership (Fin v) L₂]
    (e : Iso (Fin v) L₁ (Fin v) L₂) (ε : ℝ) :
    noSharedSchemeLoss (blockDesignMech (Fin v) L₁ r ε) (blockDesignEstimator n v k L₁ ε) =
      noSharedSchemeLoss (blockDesignMech (Fin v) L₂ r ε) (blockDesignEstimator n v k L₂ ε) := by
  have hQ : (fun x z ↦ blockDesignMech (Fin v) L₂ r ε (e.pointEquiv x) (e.lineEquiv z)) =
      blockDesignMech (Fin v) L₁ r ε := by
    ext x z; exact blockDesignMech_iso e r ε x z
  have hP : (fun z x ↦ blockDesignEstimator n v k L₂ ε (fun i ↦ e.lineEquiv (z i))
      (e.pointEquiv x)) = blockDesignEstimator n v k L₁ ε := by
    ext z x; exact blockDesignEstimator_iso e n k ε z x
  rw [← hQ, ← hP]
  exact noSharedSchemeLoss_comp_equiv_both e.pointEquiv e.lineEquiv
    (blockDesignMech (Fin v) L₂ r ε) (blockDesignEstimator n v k L₂ ε)

/-- Isomorphic block design mechanisms have identical communication cost. -/
theorem commCost_blockDesignMech_eq_of_iso {P₁ L₁ P₂ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    [Membership P₁ L₁] [Membership P₂ L₂] [Nonempty P₁] [Nonempty L₁]
    {r : ℕ} [IsPointRegular P₁ L₁ r] (e : Iso P₁ L₁ P₂ L₂) {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ blockDesignMech P₁ L₁ r ε) =
      commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ blockDesignMech P₂ L₂ r ε) := by
  have : Nonempty P₂ := ⟨e.pointEquiv (Classical.arbitrary P₁)⟩
  have : Nonempty L₂ := ⟨e.lineEquiv (Classical.arbitrary L₁)⟩
  have : IsPointRegular P₂ L₂ r := (e.isPointRegular_iff).mp inferInstance
  rw [commCost_blockDesignMech hε, commCost_blockDesignMech hε,
    Fintype.card_congr e.lineEquiv]

/-- Subset selection (`SS`) mechanism with parameters `(v, k, ε)` implemented as the block design
mechanism on the complete `(v, k)`-design `(Fin v, HammingWeightVec (Fin v) k)`. -/
noncomputable def subsetSelectionMech (v k : ℕ) (ε : ℝ) :
    Fin v → HammingWeightVec (Fin v) k → ℝ :=
  blockDesignMech (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) ε

/-- Unfolding formula for `Papers.arxiv_2307_03962.subsetSelectionMech`. -/
lemma subsetSelectionMech_def (v k : ℕ) (ε : ℝ) :
    subsetSelectionMech v k ε =
      blockDesignMech (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) ε := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.subsetSelectionMech`. -/
@[simp]
lemma subsetSelectionMech_apply (v k : ℕ) (ε : ℝ) (x : Fin v) (z : HammingWeightVec (Fin v) k) :
    subsetSelectionMech v k ε x z =
      blockDesignMech (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) ε x z := by
  rfl

/-- Canonical unbiased estimator for subset selection with parameters `(n, v, k, ε)`. -/
noncomputable def subsetSelectionEstimator (n v k : ℕ) (ε : ℝ) :
    (Fin n → HammingWeightVec (Fin v) k) → Fin v → ℝ :=
  blockDesignEstimator n v k (HammingWeightVec (Fin v) k) ε

/-- Unfolding formula for `Papers.arxiv_2307_03962.subsetSelectionEstimator`. -/
lemma subsetSelectionEstimator_def (n v k : ℕ) (ε : ℝ) :
    subsetSelectionEstimator n v k ε =
      blockDesignEstimator n v k (HammingWeightVec (Fin v) k) ε := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.subsetSelectionEstimator`. -/
@[simp]
lemma subsetSelectionEstimator_apply (n v k : ℕ) (ε : ℝ)
    (z : Fin n → HammingWeightVec (Fin v) k) (x : Fin v) :
    subsetSelectionEstimator n v k ε z x =
      blockDesignEstimator n v k (HammingWeightVec (Fin v) k) ε z x := by rfl

/-- Subset selection `(v, k, ε)` satisfies `IsNoSharedLDP` whenever `1 ≤ k ≤ v` and `ε > 0`. -/
theorem isNoSharedLDP_subsetSelection {v k : ℕ} (hk₁ : 1 ≤ k) (hkv : k ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    IsNoSharedLDP (subsetSelectionMech v k ε) ε := by
  have : Nonempty (Fin v) := Fintype.card_pos_iff.mp (by simpa using lt_of_lt_of_le hk₁ hkv)
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv
  have : IsPointRegular (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) :=
    (hammingWeightVec_isTactical v hk₁).toIsPointRegular
  exact isNoSharedLDP_blockDesignMech hε

private lemma with_hammingWeightVec_design {v k : ℕ} (hk₁ : 1 ≤ k) (hkv : k ≤ v) {P : Prop}
    (h : ∀ [Nonempty (HammingWeightVec (Fin v) k)]
      [IsTactical (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) k]
      [IsPairwiseBalanced (Fin v) (HammingWeightVec (Fin v) k)
        (if 2 ≤ k then (v - 2).choose (k - 2) else 0)], P) : P := by
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv
  have : IsTactical (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) k :=
    hammingWeightVec_isTactical v hk₁
  have : IsPairwiseBalanced (Fin v) (HammingWeightVec (Fin v) k)
      (if 2 ≤ k then (v - 2).choose (k - 2) else 0) :=
    (hammingWeightVec_isBlockDesign hk₁ hkv).toIsPairwiseBalanced
  exact h

/-- `subsetSelectionEstimator n v k ε` is unbiased for `subsetSelectionMech v k ε` whenever
`0 < n`, `1 ≤ k < v`, and `ε > 0`. -/
theorem isUnbiasedNoShared_subsetSelection {n v k : ℕ} (hn : 0 < n) (hk₁ : 1 ≤ k)
    (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedNoShared (subsetSelectionMech v k ε) (subsetSelectionEstimator n v k ε) :=
  with_hammingWeightVec_design hk₁ hkv.le
    (isUnbiasedNoShared_blockDesign
      (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hn hk₁ hkv hε)

/-- Worst-case $\ell_2^2$ estimation loss of `(v, k, ε)`-subset selection equals
`blockDesignRisk n v k ε`. -/
theorem noSharedSchemeLoss_subsetSelection {n v k : ℕ} (hn : 0 < n) (hk₁ : 1 ≤ k)
    (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (subsetSelectionMech v k ε) (subsetSelectionEstimator n v k ε) =
      blockDesignRisk n v k ε :=
  with_hammingWeightVec_design hk₁ hkv.le
    (noSharedSchemeLoss_blockDesign
      (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hn hk₁ hkv hε)

/-- Communication cost of `(v, k, ε)`-subset selection equals `Real.logb 2 (v.choose k)` bits. -/
theorem commCost_subsetSelection {v k : ℕ} (hk₁ : 1 ≤ k) (hkv : k ≤ v) {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ subsetSelectionMech v k ε) =
      Real.logb 2 (v.choose k) := by
  have : Nonempty (Fin v) := Fintype.card_pos_iff.mp (by simpa using lt_of_lt_of_le hk₁ hkv)
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv
  have : IsPointRegular (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) :=
    (hammingWeightVec_isTactical v hk₁).toIsPointRegular
  rw [subsetSelectionMech_def, commCost_blockDesignMech hε, card_hammingWeightVec_fin]

/-- Optimal subset selection mechanism with uniformity parameter `kStar v ε`. -/
noncomputable def optimalSSMech (v : ℕ) (ε : ℝ) :
    Fin v → HammingWeightVec (Fin v) (kStar v ε) → ℝ :=
  subsetSelectionMech v (kStar v ε) ε

/-- Unfolding formula for `Papers.arxiv_2307_03962.optimalSSMech`. -/
lemma optimalSSMech_def (v : ℕ) (ε : ℝ) :
    optimalSSMech v ε = subsetSelectionMech v (kStar v ε) ε := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.optimalSSMech`. -/
@[simp]
lemma optimalSSMech_apply (v : ℕ) (ε : ℝ) (x : Fin v)
    (z : HammingWeightVec (Fin v) (kStar v ε)) :
    optimalSSMech v ε x z = subsetSelectionMech v (kStar v ε) ε x z := by rfl

/-- Canonical unbiased estimator for optimal subset selection with uniformity `kStar v ε`. -/
noncomputable def optimalSSEstimator (n v : ℕ) (ε : ℝ) :
    (Fin n → HammingWeightVec (Fin v) (kStar v ε)) → Fin v → ℝ :=
  subsetSelectionEstimator n v (kStar v ε) ε

/-- Unfolding formula for `Papers.arxiv_2307_03962.optimalSSEstimator`. -/
lemma optimalSSEstimator_def (n v : ℕ) (ε : ℝ) :
    optimalSSEstimator n v ε = subsetSelectionEstimator n v (kStar v ε) ε := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.optimalSSEstimator`. -/
@[simp]
lemma optimalSSEstimator_apply (n v : ℕ) (ε : ℝ)
    (z : Fin n → HammingWeightVec (Fin v) (kStar v ε)) (x : Fin v) :
    optimalSSEstimator n v ε z x = subsetSelectionEstimator n v (kStar v ε) ε z x := by rfl

/-- Optimal subset selection `optimalSSMech v ε` satisfies `IsNoSharedLDP` for `v ≥ 2, ε > 0`. -/
theorem isNoSharedLDP_optimalSS {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    IsNoSharedLDP (optimalSSMech v ε) ε :=
  isNoSharedLDP_subsetSelection (kStar_pos hv hε) (kStar_lt hv hε).le hε

/-- `optimalSSEstimator n v ε` is unbiased for `optimalSSMech v ε` whenever
`n ≥ 1`, `v ≥ 2`, `ε > 0`. -/
theorem isUnbiasedNoShared_optimalSS {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedNoShared (optimalSSMech v ε) (optimalSSEstimator n v ε) :=
  isUnbiasedNoShared_subsetSelection hn (kStar_pos hv hε) (kStar_lt hv hε) hε

/-- Worst-case loss of optimal subset selection equals `blockDesignRisk n v (kStar v ε) ε`. -/
theorem noSharedSchemeLoss_optimalSS_eq_blockDesignRisk {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (optimalSSMech v ε) (optimalSSEstimator n v ε) =
      blockDesignRisk n v (kStar v ε) ε :=
  noSharedSchemeLoss_subsetSelection hn (kStar_pos hv hε) (kStar_lt hv hε) hε

/-- Communication cost of optimal subset selection equals `Real.logb 2 (v.choose (kStar v ε))`. -/
theorem commCost_optimalSS {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ optimalSSMech v ε) =
      Real.logb 2 (v.choose (kStar v ε)) :=
  commCost_subsetSelection (kStar_pos hv hε) (kStar_lt hv hε).le hε.le

/-- Exact non-asymptotic unbiased minimax PUT optimality for all $v \ge 2$, $n \ge 1$, and
$\varepsilon > 0$: $M_n^{\mathrm{unbiased}}(v, \varepsilon) = L_n(v, k^*, \varepsilon)$. -/
theorem unbiasedOptimalPUT_eq_blockDesignRisk_kStar {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    unbiasedOptimalPUT n v ε = blockDesignRisk n v (kStar v ε) ε := by
  apply le_antisymm
  · rw [unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT]
    refine (unbiasedNoSharedOptimalPUT_le_noSharedSchemeLoss
      (isNoSharedLDP_optimalSS hv hε) (isUnbiasedNoShared_optimalSS hn hv hε)).trans_eq ?_
    exact noSharedSchemeLoss_optimalSS_eq_blockDesignRisk hn hv hε
  · exact blockDesignRisk_kStar_le_unbiasedOptimalPUT hn hv hε

/-- Exact non-asymptotic unbiased minimax PUT without shared randomness for all $v \ge 2$,
$n \ge 1$, and $\varepsilon > 0$. -/
theorem unbiasedNoSharedOptimalPUT_eq_blockDesignRisk_kStar {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    unbiasedNoSharedOptimalPUT n v ε = blockDesignRisk n v (kStar v ε) ε := by
  rw [← unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT]
  exact unbiasedOptimalPUT_eq_blockDesignRisk_kStar hn hv hε

/-- Unconstrained minimax PUT upper bound `optimalPUT n v ε ≤ blockDesignRisk n v (kStar v ε) ε`
for all $v \ge 2$, $n \ge 1$, and $\varepsilon > 0$. -/
theorem optimalPUT_le_blockDesignRisk_kStar {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    optimalPUT n v ε ≤ blockDesignRisk n v (kStar v ε) ε :=
  (optimalPUT_le_unbiasedOptimalPUT hn (by omega) hε).trans_eq
    (unbiasedOptimalPUT_eq_blockDesignRisk_kStar hn hv hε)

/-- Unconstrained no-shared minimax PUT upper bound
`noSharedOptimalPUT n v ε ≤ blockDesignRisk n v (kStar v ε) ε`. -/
theorem noSharedOptimalPUT_le_blockDesignRisk_kStar {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    noSharedOptimalPUT n v ε ≤ blockDesignRisk n v (kStar v ε) ε := by
  rw [← optimalPUT_eq_noSharedOptimalPUT]
  exact optimalPUT_le_blockDesignRisk_kStar hn hv hε

/-- Strict finite-sample separation `optimalPUT n v ε < blockDesignRisk n v (kStar v ε) ε`. -/
theorem optimalPUT_lt_blockDesignRisk_kStar {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    optimalPUT n v ε < blockDesignRisk n v (kStar v ε) ε :=
  (optimalPUT_lt_unbiasedOptimalPUT hn hv hε).trans_eq
    (unbiasedOptimalPUT_eq_blockDesignRisk_kStar hn hv hε)

/-- A block design scheme with parameters `(v, b, r, k, m, ε)` achieves the unbiased optimal PUT
if and only if `k ∈ optKSets v ε`. -/
theorem blockDesignScheme_achieves_unbiasedOptimalPUT_iff {n v k r m : ℕ} {L : Type*} [Fintype L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (blockDesignMech (Fin v) L r ε) (blockDesignEstimator n v k L ε) =
        unbiasedOptimalPUT n v ε ↔
      k ∈ optKSets v ε := by
  have hv : 2 ≤ v := by omega
  have hkIco : k ∈ Finset.Ico 1 v := Finset.mem_Ico.mpr ⟨hk, hkv⟩
  rw [noSharedSchemeLoss_blockDesign (m := m) hn hk hkv hε,
    unbiasedOptimalPUT_eq_blockDesignRisk_kStar hn hv hε,
    mem_optKSets_iff_forall_blockDesignRisk_le hn hv hε hkIco]
  constructor
  · intro heq k' hk'
    rw [heq]
    exact blockDesignRisk_kStar_le hn hv hε hk'
  · intro hmin
    exact le_antisymm (hmin (kStar v ε) (Finset.mem_Ico.mpr ⟨kStar_pos hv hε, kStar_lt hv hε⟩))
      (blockDesignRisk_kStar_le hn hv hε hkIco)

/-- Threshold inequality form of `blockDesignScheme_achieves_unbiasedOptimalPUT_iff`
(`Proposition prop:optimal_eqcond`): equality holds iff
`optThresh v k (k + 1) ≤ ε ≤ optThresh v (k - 1) k`. -/
theorem blockDesignScheme_achieves_unbiasedOptimalPUT_iff_thresh {n v k r m : ℕ} {L : Type*}
    [Fintype L] [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (blockDesignMech (Fin v) L r ε) (blockDesignEstimator n v k L ε) =
        unbiasedOptimalPUT n v ε ↔
      optThresh v (k : ℤ) ((k : ℤ) + 1) ≤ (ε : EReal) ∧
        (ε : EReal) ≤ optThresh v ((k : ℤ) - 1) (k : ℤ) := by
  rw [blockDesignScheme_achieves_unbiasedOptimalPUT_iff (m := m) hn hk hkv hε, mem_optKSets_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hk, hkv⟩, h⟩⟩

/-- `(v, k, ε)`-subset selection achieves the unbiased optimal PUT iff `k ∈ optKSets v ε`. -/
theorem subsetSelection_achieves_unbiasedOptimalPUT_iff {n v k : ℕ} (hn : 0 < n)
    (hk₁ : 1 ≤ k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (subsetSelectionMech v k ε) (subsetSelectionEstimator n v k ε) =
        unbiasedOptimalPUT n v ε ↔
      k ∈ optKSets v ε :=
  with_hammingWeightVec_design hk₁ hkv.le
    (blockDesignScheme_achieves_unbiasedOptimalPUT_iff
      (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hn hk₁ hkv hε)

/-- General asymptotic PUT optimality over all (possibly biased) shared-randomness $\varepsilon$-LDP
schemes for all $v \ge 2$ and $\varepsilon > 0$:
$\lim_{n \to \infty} n M_n(v, \varepsilon) = L_1(v, k^*, \varepsilon)$. -/
theorem tendsto_mul_optimalPUT {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * optimalPUT n v ε) Filter.atTop
      (nhds (blockDesignRisk 1 v (kStar v ε) ε)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₁, hN₁⟩ := forall_pos_exists_le_mul_optimalPUT hv hε (half_pos hη)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := (le_max_right N₁ 1).trans hn
  have hlo : blockDesignRisk 1 v (kStar v ε) ε - η / 2 ≤ (n : ℝ) * optimalPUT n v ε :=
    hN₁ n ((le_max_left N₁ 1).trans hn)
  have hhi : (n : ℝ) * optimalPUT n v ε ≤ blockDesignRisk 1 v (kStar v ε) ε := by
    calc (n : ℝ) * optimalPUT n v ε
        ≤ (n : ℝ) * blockDesignRisk n v (kStar v ε) ε :=
          mul_le_mul_of_nonneg_left (optimalPUT_le_blockDesignRisk_kStar hn_pos hv hε)
            (Nat.cast_nonneg n)
      _ = blockDesignRisk 1 v (kStar v ε) ε :=
          mul_blockDesignRisk_eq_one hn_pos v (kStar v ε) ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- General asymptotic PUT optimality over all (possibly biased) no-shared $\varepsilon$-LDP
schemes for all $v \ge 2$ and $\varepsilon > 0$:
$\lim_{n \to \infty} n M_n^{\mathrm{no\text{-}shared}}(v, \varepsilon) =$
$L_1(v, k^*, \varepsilon)$. -/
theorem tendsto_mul_noSharedOptimalPUT {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * noSharedOptimalPUT n v ε) Filter.atTop
      (nhds (blockDesignRisk 1 v (kStar v ε) ε)) := by
  simp_rw [← optimalPUT_eq_noSharedOptimalPUT]
  exact tendsto_mul_optimalPUT hv hε

end CorollariesAndSubsetSelection

end Papers.arxiv_2307_03962
