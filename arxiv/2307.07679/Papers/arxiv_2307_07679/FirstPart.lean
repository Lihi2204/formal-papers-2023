module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.FirstPartGt
public import Papers.arxiv_2307_07679.FirstPartLt

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Worst-Case Dictionary Greedy Realization (`Proposition first-part-main-proposition`)

Combines the inductive `stepConditions` invariant (`exists_large_K`) with the strict inner-product
bounds for `k > n` (`inner_rSeq_dSeq_gt`) and `k < n` / `dTilde` (`inner_rSeq_dSeq_lt_and_dTilde`)
to prove `Proposition first-part-main-proposition` in Klusowski and Siegel (`arXiv:2307.07679v3`):
1. `first_part_greedy_realization`: certifies `IsSymmetricUnitDictionary`, `MemVariationSpace`,
   `f ≠ 0`, `0 < variationNorm`, `IsPureGreedyRealization`, `IsResidualPureGreedyRealization`,
   uniqueness of the greedy iterates via `isPureGreedyRealization_unique_of_strictGap`, and
   residual norm identity `‖f - fSeq n‖ = (N + n + 1)^{-1/2 + β}`.
2. `first_part_main_proposition`: full existence statement of Proposition
   `first-part-main-proposition` (`matching-pursuit.tex:342–359`).

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `first_part_greedy_realization`
* `first_part_main_proposition`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `basic-construction` (lines 320–341) and `first-part-main-proposition` (lines 342–359).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2307_07679

/-- Any `(K, N, ε)` satisfying `stepConditions` and the strict inner-product bounds yields a
symmetric unit dictionary `worstCaseDict`, nonzero `f = r_N` in its variation space, unique pure
greedy and residual pure greedy realizations, and residual norms `(N + n + 1)^{-1/2 + β}`. -/
theorem first_part_greedy_realization {β : ℝ} (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    {K N : ℕ} (hK2 : 2 ≤ K) (hKN : K ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : ∀ n ≥ K, stepConditions β φ K n)
    (hgt : ∀ n > N, ∀ k > n, |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n)
    (hlt : ∀ k ≥ N, ∀ n > k, |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n)
    (hdt : ∀ n > N, |⟪rSeq β φ K (n - 1), dTilde β φ K N ε⟫_ℝ| < qParam β n) :
    let D := worstCaseDict β φ K N ε
    let f := rSeq β φ K N
    let fSeq := fun n : ℕ ↦ f - rSeq β φ K (N + n)
    let dSeqPG := fun n : ℕ ↦ dSeq β φ K (N + n)
    let rIdx := fun n : ℕ ↦ rSeq β φ K (N + n)
    let dRes := fun n : ℕ ↦ -dSeq β φ K (N + n)
    InnerProductSpace.IsSymmetricUnitDictionary D ∧
      InnerProductSpace.MemVariationSpace D f ∧
      f ≠ 0 ∧
      0 < InnerProductSpace.variationNorm D f ∧
      (∀ n : ℕ, ‖f - fSeq n‖ = ((N + n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β)) ∧
      InnerProductSpace.IsPureGreedyRealization D f fSeq dSeqPG ∧
      InnerProductSpace.IsResidualPureGreedyRealization D f rIdx dRes ∧
      (∀ fSeq' dSeq', InnerProductSpace.IsPureGreedyRealization D f fSeq' dSeq' →
        (∀ n : ℕ, fSeq' n = fSeq n) ∧ ∀ n : ℕ, dSeq' (n + 1) = dSeqPG (n + 1)) := by
  intro D f fSeq dSeqPG rIdx dRes
  have hK1 : 1 ≤ K := by omega
  have hcondN : ∀ n ≥ N, stepConditions β φ K n := fun n hn ↦ hcond n (hKN.trans hn)
  have hεabs : |ε| ≤ 1 := by rw [abs_of_pos hε0]; exact hε1
  have hD : InnerProductSpace.IsSymmetricUnitDictionary D :=
    isSymmetricUnitDictionary_worstCaseDict hK1 hKN hcondN hεabs
  have hf_mem : InnerProductSpace.MemVariationSpace D f :=
    memVariationSpace_rSeq_worstCaseDict hK1 hKN hcondN hε0.ne' hεabs
  have hf_ne : f ≠ 0 := by
    have hnorm : ‖f‖ = ((N + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) := (stepConditions_iff.mp (hcond N hKN)).1
    have hpos : 0 < ‖f‖ := by rw [hnorm]; positivity
    exact norm_ne_zero_iff.mp hpos.ne'
  have hvar_pos : 0 < InnerProductSpace.variationNorm D f :=
    InnerProductSpace.variationNorm_pos_of_ne_zero hD hf_mem hf_ne
  have hnorm : ∀ n : ℕ, ‖f - fSeq n‖ = ((N + n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) := by
    intro n
    change ‖f - (f - rSeq β φ K (N + n))‖ = ((N + n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β)
    rw [sub_sub_cancel]
    exact (stepConditions_iff.mp (hcond (N + n) (by omega))).1
  have h0 : fSeq 0 = 0 := by dsimp [fSeq, f]; exact sub_self _
  have hstep : ∀ n : ℕ,
      dSeqPG (n + 1) ∈ D ∧
        (∀ d' ∈ D, d' ≠ dSeqPG (n + 1) →
          ⟪f - fSeq n, d'⟫_ℝ < ⟪f - fSeq n, dSeqPG (n + 1)⟫_ℝ) ∧
        fSeq (n + 1) = fSeq n + ⟪f - fSeq n, dSeqPG (n + 1)⟫_ℝ • dSeqPG (n + 1) := by
    intro n
    have hm_gt : N < N + n + 1 := by omega
    have hm_geK : K ≤ N + n + 1 := by omega
    have hm_ge1 : 1 ≤ N + n + 1 := by omega
    have hq_pos : 0 < qParam β (N + n + 1) := qParam_pos hβ₁ hm_ge1
    have hres_eq : f - fSeq n = rSeq β φ K (N + n) := sub_sub_cancel _ _
    have hself : ⟪f - fSeq n, dSeqPG (n + 1)⟫_ℝ = qParam β (N + n + 1) := by
      dsimp [dSeqPG]
      rw [hres_eq, show N + (n + 1) = N + n + 1 by omega]
      simpa using (stepConditions_iff.mp (hcond (N + n + 1) hm_geK)).2.1
    refine ⟨mem_worstCaseDict.mpr (Or.inr (Or.inr ⟨N + (n + 1), by omega, Or.inl rfl⟩)), ?_, ?_⟩
    · intro d' hd' hne
      rw [hself, hres_eq]
      rw [mem_worstCaseDict] at hd'
      have hdt_n : |⟪rSeq β φ K (N + n), dTilde β φ K N ε⟫_ℝ| < qParam β (N + n + 1) := by
        simpa using hdt (N + n + 1) hm_gt
      rcases hd' with rfl | rfl | ⟨k, hkN, rfl | rfl⟩
      · exact (abs_lt.mp hdt_n).2
      · rw [inner_neg_right]
        linarith [(abs_lt.mp hdt_n).1]
      · rcases lt_trichotomy k (N + n + 1) with hlt_k | rfl | hgt_k
        · exact (abs_lt.mp (by simpa using hlt k hkN (N + n + 1) hlt_k)).2
        · exact absurd rfl hne
        · exact (abs_lt.mp (by simpa using hgt (N + n + 1) hm_gt k hgt_k)).2
      · rw [inner_neg_right]
        rcases lt_trichotomy k (N + n + 1) with hlt_k | rfl | hgt_k
        · linarith [(abs_lt.mp (by simpa using hlt k hkN (N + n + 1) hlt_k)).1]
        · have hself_k :
              ⟪rSeq β φ K (N + n), dSeq β φ K (N + n + 1)⟫_ℝ = qParam β (N + n + 1) := by
            simpa using (stepConditions_iff.mp (hcond (N + n + 1) hm_geK)).2.1
          linarith
        · linarith [(abs_lt.mp (by simpa using hgt (N + n + 1) hm_gt k hgt_k)).1]
    · dsimp [fSeq, dSeqPG]
      rw [hself]
      have hstep_r := rSeq_step β φ hK1 hm_geK
      rw [show N + n + 1 - 1 = N + n by omega] at hstep_r
      rw [show N + (n + 1) = N + n + 1 by omega, hstep_r]
      abel
  have hPG : InnerProductSpace.IsPureGreedyRealization D f fSeq dSeqPG :=
    InnerProductSpace.isPureGreedyRealization_of_strictGap h0 hstep
  have hRes : InnerProductSpace.IsResidualPureGreedyRealization D f rIdx dRes := by
    rw [InnerProductSpace.isResidualPureGreedyRealization_iff_isPureGreedyRealization hD]
    have h1 : (fun n : ℕ ↦ f - rIdx n) = fSeq := rfl
    have h2 : (fun n : ℕ ↦ -dRes n) = dSeqPG := funext fun n ↦ neg_neg _
    rwa [h1, h2]
  exact ⟨hD, hf_mem, hf_ne, hvar_pos, hnorm, hPG, hRes, fun fSeq' dSeq' hPG' ↦
    InnerProductSpace.isPureGreedyRealization_unique_of_strictGap h0 hstep hPG'⟩

/-- `Proposition first-part-main-proposition` (`matching-pursuit.tex:342–359`): under the smooth
vanishing, normalization, and integral-inequality hypotheses on `φ`, for sufficiently large `K`,
sufficiently large `N > K`, and sufficiently small `ε > 0`, `stepConditions` holds for all `n ≥ K`,
the strict inner-product inequalities `\eqref{inner-prod-condition}` hold for all `n > N` and
`k ≥ N` with `k ≠ n`, and the construction yields a unique realization of matching pursuit with
residual norm `(N + n + 1)^{-1/2 + β}`. -/
theorem first_part_main_proposition {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β))
    (hφ_ineq1 : sSup ((fun a : ℝ ↦
      |∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
        (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)|) '' Icc 0 1) < 1)
    (hφ_ineq2 : sSup ((fun a : ℝ ↦
      |(∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) *
            (∫ z in (a * x)..x, φ z / z)) +
        ∫ x in a..1, φ x / x|) '' Icc 0 1) < 1) :
    ∃ K₀ ≥ 2, ∀ K ≥ K₀,
      (∀ n ≥ K, stepConditions β φ K n) ∧
      ∃ N₀ > K, ∀ N ≥ N₀,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          let D := worstCaseDict β φ K N ε
          let f := rSeq β φ K N
          let fSeq := fun n : ℕ ↦ f - rSeq β φ K (N + n)
          let dSeqPG := fun n : ℕ ↦ dSeq β φ K (N + n)
          let rIdx := fun n : ℕ ↦ rSeq β φ K (N + n)
          let dRes := fun n : ℕ ↦ -dSeq β φ K (N + n)
          (∀ n > N, ∀ k ≥ N, k ≠ n → |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n) ∧
          (∀ n > N, |⟪rSeq β φ K (n - 1), dTilde β φ K N ε⟫_ℝ| < qParam β n) ∧
          InnerProductSpace.IsSymmetricUnitDictionary D ∧
          InnerProductSpace.MemVariationSpace D f ∧
          f ≠ 0 ∧
          0 < InnerProductSpace.variationNorm D f ∧
          (∀ n : ℕ, ‖f - fSeq n‖ = ((N + n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β)) ∧
          InnerProductSpace.IsPureGreedyRealization D f fSeq dSeqPG ∧
          InnerProductSpace.IsResidualPureGreedyRealization D f rIdx dRes ∧
          (∀ fSeq' dSeq', InnerProductSpace.IsPureGreedyRealization D f fSeq' dSeq' →
            (∀ n : ℕ, fSeq' n = fSeq n) ∧ ∀ n : ℕ, dSeq' (n + 1) = dSeqPG (n + 1)) := by
  have hφ_pos : ∃ x ∈ Icc 0 1, φ x ≠ 0 :=
    (exists_phi_ne_zero_and_integral_pos hβ₀ hβ₁ hφ_smooth hφ_nonneg hφ_eq1).1
  obtain ⟨K₀, hK₀2, hK₀⟩ := exists_large_K hβ₀ hβ₁ hφ_smooth.continuousOn hφ_nonneg hφ_pos
  refine ⟨K₀, hK₀2, fun K hK ↦ ?_⟩
  have hK2 : 2 ≤ K := hK₀2.trans hK
  obtain ⟨_, _, hstepK, hξ⟩ := hK₀ K hK
  have hcond : ∀ n ≥ K, stepConditions β φ K n := fun n hn ↦ (hstepK n hn).2.2.2.2.2
  have hα_nonneg : ∀ n ≥ K, 0 ≤ alphaSeq β φ K n := fun n hn ↦ (hstepK n hn).1
  obtain ⟨N_gt, _, hgt⟩ := inner_rSeq_dSeq_gt hβ₀ hβ₁ hφ_smooth hφ_nonneg hφ_vanish
    hφ_eq1 hφ_ineq1 hK2 hcond hα_nonneg hξ
  obtain ⟨N_lt, _, hlt, hdTilde⟩ := inner_rSeq_dSeq_lt_and_dTilde hβ₀ hβ₁ hφ_smooth hφ_nonneg
    hφ_vanish hφ_eq1 hφ_ineq2 hK2 hcond hα_nonneg hξ
  refine ⟨hcond, max (K + 1) (max N_gt N_lt), by omega, fun N hN ↦ ?_⟩
  have hN_gt : N_gt ≤ N := (le_max_left N_gt N_lt).trans ((le_max_right _ _).trans hN)
  have hN_lt : N_lt ≤ N := (le_max_right N_gt N_lt).trans ((le_max_right _ _).trans hN)
  have hKN : K ≤ N := by omega
  obtain ⟨ε₀, hε₀_pos, hε₀_le1, hdt⟩ := hdTilde N hN_lt
  refine ⟨ε₀, hε₀_pos, hε₀_le1, fun ε hε ↦ ?_⟩
  have hgt' : ∀ n > N, ∀ k > n, |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n :=
    fun n hn k hk ↦ hgt n (hN_gt.trans hn.le) k hk
  have hlt' : ∀ k ≥ N, ∀ n > k, |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n :=
    fun k hk n hn ↦ hlt k (hN_lt.trans hk) n hn
  have hdt' : ∀ n > N, |⟪rSeq β φ K (n - 1), dTilde β φ K N ε⟫_ℝ| < qParam β n := hdt ε hε
  have hall : ∀ n > N, ∀ k ≥ N, k ≠ n → |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n := by
    intro n hn k hk hne
    rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
    · exact hlt' k hk n hlt_k
    · exact hgt' n hn k hgt_k
  obtain ⟨hD, hf_mem, hf_ne, hvar_pos, hnorm, hPG, hRes, huniq⟩ :=
    first_part_greedy_realization hβ₁ hK2 hKN hε.1 (hε.2.le.trans hε₀_le1) hcond hgt' hlt' hdt'
  exact ⟨hall, hdt', hD, hf_mem, hf_ne, hvar_pos, hnorm, hPG, hRes, huniq⟩

end Papers.arxiv_2307_07679

end
