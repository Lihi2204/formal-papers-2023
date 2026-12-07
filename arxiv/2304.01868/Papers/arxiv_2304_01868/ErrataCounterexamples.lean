module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v4, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01868.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2304_01868.SymmetricIET

/-!
# Genuine-Carrier Errata Counterexamples

Formalizes five genuine-carrier counterexamples to compiled statements in Przemysław Berk and
Frank Trujillo, *"On the ergodicity of infinite antisymmetric extensions of symmetric IETs"*
(`arXiv:2304.01868v4`, *J. Eur. Math. Soc.*, 2025), under standard Lean axioms:

1. **Left-endpoint odd-cocycle cancellation failure
   (`counterexample_leftEndpoint_oddCocycle_cancellation`)**:
   At the 3-interval symmetric IET `stdSymmPerm 3` with lengths `![1/4, 1/4, 1/2]`, `1/2` is the
   left endpoint of `I_2`, and both literal cancellation identities fail at `n = 1` for
   `antisymCocycle` (`0 ≠ -1` and `1 ≠ 0`).
2. **Quantifier-order failure for simplex recurrence
   (`counterexample_quantifier_order_rvSimplex_recurrence`,
   `not_exists_forall_measurable_rvProj_mem`)**:
   For any alphabet `𝒜` with `2 ≤ Fintype.card 𝒜`, any permutation `π`, and any length vector `ℓ`,
   removing the countable Rauzy–Veech projected orbit from `rvSimplex 𝒜` leaves a measurable
   subset of strictly positive `rvSimplexLebesgue` measure that the orbit never visits.
3. **Odd-`d` middle-symbol (`ᾱ = α`) Birkhoff-sum failure
   (`counterexample_oddMiddleSymbol_birkhoffSum`)**:
   At `stdSymmPerm 3` with `ℓ = ![1/3 + 1/3000, 1/3, 1/3 - 1/3000]` in `simplexSetOdd (Fin 3)`,
   `α = 1`, `n = 0`, `h_k = 2`, the midpoint `1/2` lies within `ℓ 1 / 10` of `rvCenter 0 π ℓ 1`,
   yet `S_2 f(1/2) = 1 ≠ 0`, `S_2 f(x) = -2 ≠ -1`, and `S_2 f(x) - S_2 f(1/2) ≠ f(x)` for
   `x = rvCenter 0 π ℓ 1 + 3 * ℓ 1 / 10`.
4. **Even-`d` length-difference bound failure (`counterexample_evenLengthDiff_bound`)**:
   At `stdSymmPerm 4` with `ℓ = ![1/7, 4/21, 1/3 + 1/8000, 1/3 - 1/8000] ∈ simplexSetEven π`, the
   pairwise difference `|ℓ 2 - ℓ 3| = 1/4000` strictly exceeds `ℓ 0 / (40 * 4²) = 1/4480`.
5. **Even-`d` rightmost-symbol height-sum failure and sharp repair
   (`counterexample_evenRightmostSymbol_heightSum`)**:
   At `stdSymmPerm 4` with `ℓ = ![3/35, 4/35, 1/5, 3/5] ∈ rvSimplex (Fin 4)` and `n = 3`, the
   3-step Rauzy–Veech iterate returns to `stdSymmPerm 4` with lengths `![3/35, 4/35, 1/5, 1/5]`,
   normalized projection in `simplexSetEven π`, tower heights `(2, 2, 2, 1)`, and center
   `rvCenter 3 π ℓ 3 = 1/2`. The literal height `h_k = h_0 + h_1 + 2 h_3 = 6` yields
   `S_6 f(1/2) = 1 ≠ 0` and `S_6 f(x) = 0 ≠ -1` on `(1/2 + λ_3/100, 1/2 + λ_3/50)`, whereas the
   repaired height `h_k' = h_1 + h_3 = 3` gives `S_3 f(1/2) = 0` and `S_3 f(x) = -1` on the same
   interval.

## Main declarations

- `Papers.arxiv_2304_01868.counterexample_leftEndpoint_oddCocycle_cancellation`.
- `Papers.arxiv_2304_01868.counterexample_quantifier_order_rvSimplex_recurrence`,
  `Papers.arxiv_2304_01868.not_exists_forall_measurable_rvProj_mem`.
- `Papers.arxiv_2304_01868.counterexample_oddMiddleSymbol_birkhoffSum`.
- `Papers.arxiv_2304_01868.counterexample_evenLengthDiff_bound`.
- `Papers.arxiv_2304_01868.counterexample_evenRightmostSymbol_heightSum`.

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v4`):
  - Section 5, Lemma 5.2 and Corollary 5.3: `counterexample_leftEndpoint_oddCocycle_cancellation`.
  - Section 6, Lemma 6.1:
    `counterexample_quantifier_order_rvSimplex_recurrence`,
    `not_exists_forall_measurable_rvProj_mem`.
  - Section 7, Case A, Claim A4, equation `(13)`, and equation `(15)`:
    `counterexample_oddMiddleSymbol_birkhoffSum`.
  - Section 7, Case B, Claim B1:
    `counterexample_evenLengthDiff_bound`.
  - Section 7, Case B, rightmost-symbol Birkhoff sum for `α = π_0⁻¹(d)` with
    `h_k = h_1 + h_2 + 2 h_d`: `counterexample_evenRightmostSymbol_heightSum`.

## Formalization notes

This module collects the five formal counterexamples backing `## Formalization Notes` in
`Papers/arxiv_2304_01868/README.md`.
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

/-! ### Shared Finite-Alphabet Coordinate Helpers -/

private lemma ietTopLeft_stdSymmPerm3 (ℓ : Fin 3 → ℝ) :
    ietTopLeft (stdSymmPerm 3) ℓ 0 = 0 ∧
    ietTopLeft (stdSymmPerm 3) ℓ 1 = ℓ 0 ∧
    ietTopLeft (stdSymmPerm 3) ℓ 2 = ℓ 0 + ℓ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ietTopLeft_def, Finset.sum_filter, Fin.sum_univ_three, Fin.lt_def]

private lemma ietTopLeft_stdSymmPerm4 (ℓ : Fin 4 → ℝ) :
    ietTopLeft (stdSymmPerm 4) ℓ 0 = 0 ∧
    ietTopLeft (stdSymmPerm 4) ℓ 1 = ℓ 0 ∧
    ietTopLeft (stdSymmPerm 4) ℓ 2 = ℓ 0 + ℓ 1 ∧
    ietTopLeft (stdSymmPerm 4) ℓ 3 = ℓ 0 + ℓ 1 + ℓ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ietTopLeft_def, Finset.sum_filter, Fin.sum_univ_four, Fin.lt_def]

private lemma birkhoffSum_two_apply {X G : Type*} [AddCommMonoid G] (T : X → X) (φ : X → G)
    (x : X) :
    birkhoffSum T φ 2 x = φ x + φ (T x) := by
  rw [birkhoffSum_succ_apply, birkhoffSum_one_apply, iterate_one]

private lemma birkhoffSum_three_apply {X G : Type*} [AddCommMonoid G] (T : X → X) (φ : X → G)
    (x : X) :
    birkhoffSum T φ 3 x = φ x + φ (T x) + φ (T (T x)) := by
  rw [birkhoffSum_succ_apply, birkhoffSum_two_apply, iterate_succ_apply', iterate_one]

private lemma birkhoffSum_six_apply {X G : Type*} [AddCommMonoid G] (T : X → X) (φ : X → G)
    (x : X) :
    birkhoffSum T φ 6 x =
      birkhoffSum T φ 3 x + φ (T^[3] x) + φ (T^[4] x) + φ (T^[5] x) := by
  rw [birkhoffSum_succ_apply, birkhoffSum_succ_apply, birkhoffSum_succ_apply]

/-! ### 1. Left-Endpoint Odd-Cocycle Cancellation Counterexample -/

section CounterexampleE1

/-- On the normalized 3-interval symmetric IET with `π = stdSymmPerm 3` and
`ℓ = ![1/4, 1/4, 1/2]`, the midpoint `1/2` is the left endpoint of the third top subinterval,
and both odd-cocycle Birkhoff-sum cancellation identities fail at `n = 1` for `antisymCocycle`. -/
theorem counterexample_leftEndpoint_oddCocycle_cancellation :
    let π : PermPair (Fin 3) := stdSymmPerm 3
    let ℓ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
    IsSymmetricPermPair π ∧
    IsIrreduciblePermPair π ∧
    IsOddCocycle antisymCocycle ∧
    ietTotalLength ℓ = 1 ∧
    ietTopLeft π ℓ 2 = 1 / 2 ∧
    ∃ hℓ : IsPosLengthVec ℓ,
      birkhoffSumInt (ietRealPerm π hℓ.nonneg)
        (fun x ↦ (antisymCocycle x : ℝ)) 2 (1 / 2) = 0 ∧
      birkhoffSumInt (ietRealPerm π hℓ.nonneg)
        (fun x ↦ (antisymCocycle x : ℝ)) (-1) (1 / 2) = -1 ∧
      birkhoffSumInt (ietRealPerm π hℓ.nonneg)
        (fun x ↦ (antisymCocycle x : ℝ)) 2 (1 / 2) ≠
        birkhoffSumInt (ietRealPerm π hℓ.nonneg)
          (fun x ↦ (antisymCocycle x : ℝ)) (-1) (1 / 2) ∧
      birkhoffSum (ietMap π ℓ) antisymCocycle 2
        ((ietRealPerm π hℓ.nonneg)⁻¹ (1 / 2)) = 1 ∧
      -antisymCocycle ((ietMap π ℓ)^[1] (1 / 2)) = 0 ∧
      birkhoffSum (ietMap π ℓ) antisymCocycle 2
        ((ietRealPerm π hℓ.nonneg)⁻¹ (1 / 2)) ≠
        -antisymCocycle ((ietMap π ℓ)^[1] (1 / 2)) := by
  let π : PermPair (Fin 3) := stdSymmPerm 3
  let ℓ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  have hπ : IsSymmetricPermPair π := isSymmetricPermPair_stdSymmPerm 3
  have hirr : IsIrreduciblePermPair π := hπ.isIrreduciblePermPair (by simp)
  have hℓ_pos : IsPosLengthVec ℓ := by
    intro i; fin_cases i <;> norm_num [ℓ]
  have htot : ietTotalLength ℓ = 1 := by
    rw [ietTotalLength_apply, Fin.sum_univ_three]
    norm_num [ℓ]
  obtain ⟨hl0, hl1, hl2⟩ := ietTopLeft_stdSymmPerm3 ℓ
  have hl1_val : ietTopLeft π ℓ 1 = 1 / 4 := by simpa [π, ℓ] using hl1
  have hl2_val : ietTopLeft π ℓ 2 = 1 / 2 := by
    rw [show ietTopLeft π ℓ 2 = ℓ 0 + ℓ 1 from hl2]; norm_num [ℓ]
  have hr1_val : ietTopRight π ℓ 1 = 1 / 2 := by
    rw [ietTopRight_eq_add, hl1_val]; norm_num [ℓ]
  have hr2_val : ietTopRight π ℓ 2 = 1 := by
    rw [ietTopRight_eq_add, hl2_val]; norm_num [ℓ]
  have hT_half : ietMap π ℓ (1 / 2) = 0 := by
    have hmem : (1 / 2 : ℝ) ∈ ietTopSubinterval π ℓ 2 := by
      rw [mem_ietTopSubinterval_iff, hl2_val, hr2_val]; norm_num
    rw [ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg hmem, hπ.ietTranslationVec_eq,
      htot, hl2_val, hr2_val]
    norm_num
  have hT_quarter : ietMap π ℓ (1 / 4) = 1 / 2 := by
    have hmem : (1 / 4 : ℝ) ∈ ietTopSubinterval π ℓ 1 := by
      rw [mem_ietTopSubinterval_iff, hl1_val, hr1_val]; norm_num
    rw [ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg hmem, hπ.ietTranslationVec_eq,
      htot, hl1_val, hr1_val]
    norm_num
  have hTinv_half : (ietRealPerm π hℓ_pos.nonneg)⁻¹ (1 / 2) = 1 / 4 := by
    rw [Equiv.Perm.inv_def, ietRealPerm_symm, ietRealPerm_apply]
    have hmem : (1 / 2 : ℝ) ∈ ietTopSubinterval π.swap ℓ 1 := by
      rw [mem_ietTopSubinterval_iff, hπ.ietTopLeft_swap_eq, hπ.ietTopRight_swap_eq,
        htot, hr1_val, hl1_val]
      norm_num
    rw [ietMap_of_mem_ietTopSubinterval (π := π.swap) hℓ_pos.nonneg hmem,
      ietTranslationVec_swap, Pi.neg_apply, hπ.ietTranslationVec_eq, htot, hl1_val, hr1_val]
    norm_num
  have hS2_real :
      birkhoffSumInt (ietRealPerm π hℓ_pos.nonneg)
        (fun x ↦ (antisymCocycle x : ℝ)) 2 (1 / 2) = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, birkhoffSumInt_natCast, ietRealPerm_def,
      birkhoffSum_two_apply, hT_half, antisymCocycle_half, antisymCocycle_zero]
    norm_num
  have hSm1_real :
      birkhoffSumInt (ietRealPerm π hℓ_pos.nonneg)
        (fun x ↦ (antisymCocycle x : ℝ)) (-1) (1 / 2) = -1 := by
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl, birkhoffSumInt_neg_natCast, ietRealPerm_def,
      birkhoffSum_one_apply, Nat.cast_one, zpow_neg_one, hTinv_half,
      antisymCocycle_of_mem_left (by norm_num)]
    norm_num
  have hS2_int :
      birkhoffSum (ietMap π ℓ) antisymCocycle 2
        ((ietRealPerm π hℓ_pos.nonneg)⁻¹ (1 / 2)) = 1 := by
    rw [hTinv_half, birkhoffSum_two_apply, hT_quarter,
      antisymCocycle_of_mem_left (by norm_num), antisymCocycle_half]
    norm_num
  have hrhs_int : -antisymCocycle ((ietMap π ℓ)^[1] (1 / 2)) = 0 := by
    rw [iterate_one, hT_half, antisymCocycle_zero, neg_zero]
  refine ⟨hπ, hirr, isOddCocycle_antisymCocycle, htot, hl2_val, hℓ_pos,
    hS2_real, hSm1_real, ?_, hS2_int, hrhs_int, ?_⟩
  · rw [hS2_real, hSm1_real]; norm_num
  · rw [hS2_int, hrhs_int]; decide

end CounterexampleE1

/-! ### 2. Quantifier-Order Counterexample for Simplex Recurrence -/

section CounterexampleE2

private lemma span_singleton_ne_top_of_two_le_card {𝒜 : Type*} [Fintype 𝒜]
    (hd : 2 ≤ Fintype.card 𝒜) (y : 𝒜 → ℝ) :
    Submodule.span ℝ ({y} : Set (𝒜 → ℝ)) ≠ ⊤ := by
  classical
  have hnt : Nontrivial 𝒜 := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨α₁, α₂, hne⟩ := exists_pair_ne 𝒜
  intro htop
  let e₁ : 𝒜 → ℝ := fun α ↦ if α = α₁ then 1 else 0
  let e₂ : 𝒜 → ℝ := fun α ↦ if α = α₂ then 1 else 0
  have he₁ : e₁ ∈ Submodule.span ℝ ({y} : Set (𝒜 → ℝ)) := by rw [htop]; trivial
  have he₂ : e₂ ∈ Submodule.span ℝ ({y} : Set (𝒜 → ℝ)) := by rw [htop]; trivial
  rw [Submodule.mem_span_singleton] at he₁ he₂
  obtain ⟨c₁, hc₁⟩ := he₁
  obtain ⟨c₂, hc₂⟩ := he₂
  have h1 : c₁ * y α₁ = 1 := by
    simpa [e₁] using congrFun hc₁ α₁
  have hy1 : y α₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; norm_num at h1
  have h2 : c₂ * y α₁ = 0 := by
    simpa [e₂, hne] using congrFun hc₂ α₁
  have hc2 : c₂ = 0 := (mul_eq_zero.mp h2).resolve_right hy1
  have h3 : c₂ * y α₂ = 1 := by
    simpa [e₂] using congrFun hc₂ α₂
  rw [hc2, zero_mul] at h3
  norm_num at h3

private lemma rvSimplexLebesgue_singleton_eq_zero {𝒜 : Type*} [Fintype 𝒜]
    (hd : 2 ≤ Fintype.card 𝒜) (y : 𝒜 → ℝ) :
    rvSimplexLebesgue 𝒜 {y} = 0 := by
  have hne : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
  have hsub : rvConeOver ({y} : Set (𝒜 → ℝ)) ⊆ (Submodule.span ℝ ({y} : Set (𝒜 → ℝ)) : Set _) := by
    intro x hx
    rw [mem_rvConeOver_iff, mem_singleton_iff] at hx
    have htot : 0 < ietTotalLength x := hx.2.ietTotalLength_pos
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨ietTotalLength x, ?_⟩
    rw [← hx.1, rvProj_def, smul_inv_smul₀ htot.ne']
  have hvol : volume (rvConeOver ({y} : Set (𝒜 → ℝ))) = 0 :=
    measure_mono_null hsub
      (Measure.addHaar_submodule volume _ (span_singleton_ne_top_of_two_le_card hd y))
  have hmeas : rvSimplexMeasure 𝒜 {y} = 0 :=
    (rvSimplexMeasure_eq_zero_iff_volume_cone (MeasurableSet.singleton y)).mpr hvol
  exact rvSimplexLebesgue_ac_rvSimplexMeasure hmeas

/-- For any alphabet `𝒜` with `2 ≤ Fintype.card 𝒜`, any permutation `π : PermPair 𝒜`, and any
length vector `ℓ : 𝒜 → ℝ`, removing the countable Rauzy–Veech projected orbit from `rvSimplex 𝒜`
leaves a measurable subset of `rvSimplex 𝒜` of strictly positive `rvSimplexLebesgue` measure that
no iterate `rvProj (rauzyVeechLenIter n π ℓ)` enters. -/
theorem counterexample_quantifier_order_rvSimplex_recurrence
    {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (hd : 2 ≤ Fintype.card 𝒜)
    (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    let A : Set (𝒜 → ℝ) :=
      rvSimplex 𝒜 \ Set.range (fun n : ℕ ↦ rvProj (rauzyVeechLenIter n π ℓ))
    A ⊆ rvSimplex 𝒜 ∧
    MeasurableSet A ∧
    0 < rvSimplexLebesgue 𝒜 A ∧
    ∀ n : ℕ, rvProj (rauzyVeechLenIter n π ℓ) ∉ A := by
  let S : Set (𝒜 → ℝ) := Set.range (fun n : ℕ ↦ rvProj (rauzyVeechLenIter n π ℓ))
  let A : Set (𝒜 → ℝ) := rvSimplex 𝒜 \ S
  have hS_meas : MeasurableSet S := (Set.countable_range _).measurableSet
  have hS_zero : rvSimplexLebesgue 𝒜 S = 0 := by
    have hUnion : S = ⋃ n : ℕ, ({rvProj (rauzyVeechLenIter n π ℓ)} : Set (𝒜 → ℝ)) := by
      ext y; simp [S]
    rw [hUnion]
    exact measure_iUnion_null fun n ↦ rvSimplexLebesgue_singleton_eq_zero hd _
  have hsimp_pos : 0 < rvSimplexLebesgue 𝒜 (rvSimplex 𝒜) :=
    (rvSimplexLebesgue_simplexSetOdd_pos hd).trans_le (measure_mono simplexSetOdd_subset_rvSimplex)
  refine ⟨sdiff_subset, measurableSet_rvSimplex.diff hS_meas, ?_, ?_⟩
  · rwa [measure_sdiff_null hS_zero]
  · intro n hn
    exact hn.2 ⟨n, rfl⟩

/-- Direct quantifier-order negation: for any `2 ≤ Fintype.card 𝒜`, `π : PermPair 𝒜`, and
`ℓ : 𝒜 → ℝ`, no single Rauzy–Veech orbit visits every positive-measure measurable subset of
`rvSimplex 𝒜`. -/
theorem not_exists_forall_measurable_rvProj_mem
    {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (hd : 2 ≤ Fintype.card 𝒜)
    (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ¬ ∀ A : Set (𝒜 → ℝ), A ⊆ rvSimplex 𝒜 → MeasurableSet A →
      0 < rvSimplexLebesgue 𝒜 A → ∃ n : ℕ, rvProj (rauzyVeechLenIter n π ℓ) ∈ A := by
  intro hall
  obtain ⟨hsub, hmeas, hpos, hnot⟩ :=
    counterexample_quantifier_order_rvSimplex_recurrence hd π ℓ
  obtain ⟨n, hn⟩ := hall _ hsub hmeas hpos
  exact hnot n hn

end CounterexampleE2

/-! ### 3. Odd-`d` Middle-Symbol Birkhoff-Sum Counterexample -/

section CounterexampleE3

/-- For `d = 3`, `π = stdSymmPerm 3`, `ℓ = ![1/3 + 1/3000, 1/3, 1/3 - 1/3000]`, middle symbol
`α = 1` (which satisfies `ᾱ = α`), `n = 0`, and `h_k = 2`, the length vector lies in
`simplexSetOdd (Fin 3)`, `1/2` lies within `ℓ 1 / 10` of `rvCenter 0 π ℓ 1`, and for
`x = rvCenter 0 π ℓ 1 + 3 * ℓ 1 / 10` we have `S_2 f(1/2) = 1 ≠ 0`, `S_2 f(x) = -2 ≠ -1`, and
`S_2 f(x) - S_2 f(1/2) ≠ f(x)`. -/
theorem counterexample_oddMiddleSymbol_birkhoffSum :
    let π : PermPair (Fin 3) := stdSymmPerm 3
    let ℓ : Fin 3 → ℝ := ![1 / 3 + 1 / 3000, 1 / 3, 1 / 3 - 1 / 3000]
    let x : ℝ := rvCenter 0 π ℓ 1 + 3 * ℓ 1 / 10
    IsSymmetricPermPair π ∧
    ℓ ∈ simplexSetOdd (Fin 3) ∧
    (1 / 2 : ℝ) ∈ ietTopSubinterval π ℓ 1 ∧
    |(1 / 2 : ℝ) - rvCenter 0 π ℓ 1| < ℓ 1 / 10 ∧
    x ∈ Ioo (rvCenter 0 π ℓ 1 + ℓ 1 / 5) (rvCenter 0 π ℓ 1 + 2 * ℓ 1 / 5) ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 2 (1 / 2) = 1 ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 2 (1 / 2) ≠ 0 ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 2 x = -2 ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 2 x ≠ -1 ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 2 x -
      birkhoffSum (ietMap π ℓ) antisymCocycle 2 (1 / 2) ≠ antisymCocycle x := by
  let π : PermPair (Fin 3) := stdSymmPerm 3
  let ℓ : Fin 3 → ℝ := ![1 / 3 + 1 / 3000, 1 / 3, 1 / 3 - 1 / 3000]
  have hπ : IsSymmetricPermPair π := isSymmetricPermPair_stdSymmPerm 3
  have hℓ_pos : IsPosLengthVec ℓ := by
    intro i; fin_cases i <;> norm_num [ℓ]
  have htot : ietTotalLength ℓ = 1 := by
    rw [ietTotalLength_apply, Fin.sum_univ_three]
    norm_num [ℓ]
  have hsimp : ℓ ∈ simplexSetOdd (Fin 3) := by
    rw [mem_simplexSetOdd_iff, mem_openBoxOdd_iff, mem_rvSimplex_iff]
    refine ⟨fun i ↦ ?_, hℓ_pos, htot⟩
    fin_cases i <;> simp only [Fintype.card_fin] <;> norm_num [ℓ]
  obtain ⟨_, hl1, _⟩ := ietTopLeft_stdSymmPerm3 ℓ
  have hl1_val : ietTopLeft π ℓ 1 = 1 / 3 + 1 / 3000 := by simpa [π, ℓ] using hl1
  have hr1_val : ietTopRight π ℓ 1 = 2 / 3 + 1 / 3000 := by
    rw [ietTopRight_eq_add, hl1_val]; norm_num [ℓ]
  have hc1_val : rvCenter 0 π ℓ 1 = 1 / 2 + 1 / 3000 := by
    rw [rvCenter_zero, ietCenter_def, hl1_val, hr1_val]; norm_num
  let x : ℝ := rvCenter 0 π ℓ 1 + 3 * ℓ 1 / 10
  have hx_val : x = 3 / 5 + 1 / 3000 := by
    dsimp [x]; rw [hc1_val]; norm_num [ℓ]
  have hhalf_mem : (1 / 2 : ℝ) ∈ ietTopSubinterval π ℓ 1 := by
    rw [mem_ietTopSubinterval_iff, hl1_val, hr1_val]; norm_num
  have hx_mem : x ∈ ietTopSubinterval π ℓ 1 := by
    rw [mem_ietTopSubinterval_iff, hl1_val, hr1_val, hx_val]; norm_num
  have hdist : |(1 / 2 : ℝ) - rvCenter 0 π ℓ 1| < ℓ 1 / 10 := by
    rw [hc1_val]; norm_num [ℓ]
  have hx_Ioo : x ∈ Ioo (rvCenter 0 π ℓ 1 + ℓ 1 / 5) (rvCenter 0 π ℓ 1 + 2 * ℓ 1 / 5) := by
    rw [mem_Ioo, hc1_val, hx_val]; norm_num [ℓ]
  have hT_half : ietMap π ℓ (1 / 2) = 1 / 2 - 1 / 1500 := by
    rw [ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg hhalf_mem, hπ.ietTranslationVec_eq,
      htot, hl1_val, hr1_val]
    norm_num
  have hT_x : ietMap π ℓ x = 3 / 5 - 1 / 3000 := by
    rw [ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg hx_mem, hπ.ietTranslationVec_eq,
      htot, hl1_val, hr1_val, hx_val]
    norm_num
  have hS2_half : birkhoffSum (ietMap π ℓ) antisymCocycle 2 (1 / 2) = 1 := by
    rw [birkhoffSum_two_apply, hT_half, antisymCocycle_half,
      antisymCocycle_of_mem_left (by norm_num)]
    norm_num
  have hfx : antisymCocycle x = -1 :=
    antisymCocycle_of_mem_right (by rw [hx_val]; norm_num)
  have hS2_x : birkhoffSum (ietMap π ℓ) antisymCocycle 2 x = -2 := by
    rw [birkhoffSum_two_apply, hT_x, hfx,
      antisymCocycle_of_mem_right (by norm_num)]
    norm_num
  refine ⟨hπ, hsimp, hhalf_mem, hdist, hx_Ioo, hS2_half, ?_, hS2_x, ?_, ?_⟩
  · rw [hS2_half]; decide
  · rw [hS2_x]; decide
  · rw [hS2_x, hS2_half, hfx]; decide

end CounterexampleE3

/-! ### 4. Even-`d` Length-Difference Bound Counterexample -/

section CounterexampleE4

/-- On `Fin 4` with `π = stdSymmPerm 4` and
`ℓ = ![1/7, 4/21, 1/3 + 1/8000, 1/3 - 1/8000] ∈ simplexSetEven π`, the two non-initial symbols
`β = 2` and `β' = 3` satisfy `|ℓ 2 - ℓ 3| = 1/4000 > 1/4480 = ℓ 0 / (40 * 4²)`. -/
theorem counterexample_evenLengthDiff_bound :
    let π : PermPair (Fin 4) := stdSymmPerm 4
    let ℓ : Fin 4 → ℝ := ![1 / 7, 4 / 21, 1 / 3 + 1 / 8000, 1 / 3 - 1 / 8000]
    IsSymmetricPermPair π ∧
    ℓ ∈ simplexSetEven π ∧
    ((π.top 2 : ℕ) ≠ 0 ∧ (π.top 2 : ℕ) ≠ 1) ∧
    ((π.top 3 : ℕ) ≠ 0 ∧ (π.top 3 : ℕ) ≠ 1) ∧
    ℓ 0 / (40 * (Fintype.card (Fin 4) : ℝ) ^ 2) < |ℓ 2 - ℓ 3| := by
  let π : PermPair (Fin 4) := stdSymmPerm 4
  let ℓ : Fin 4 → ℝ := ![1 / 7, 4 / 21, 1 / 3 + 1 / 8000, 1 / 3 - 1 / 8000]
  have hπ : IsSymmetricPermPair π := isSymmetricPermPair_stdSymmPerm 4
  have hℓ_pos : IsPosLengthVec ℓ := by
    intro i; fin_cases i <;> norm_num [ℓ]
  have htot : ietTotalLength ℓ = 1 := by
    rw [ietTotalLength_apply, Fin.sum_univ_four]
    norm_num [ℓ]
  have hbox : ℓ ∈ openBoxEven π := by
    rw [openBoxEven_def, mem_ofPred_eq]
    refine ⟨fun i hi0 hi1 ↦ ?_, fun i hi0 ↦ ?_, fun i hi1 ↦ ?_⟩
    · fin_cases i <;> simp [π] at hi0 hi1 ⊢ <;> norm_num [ℓ]
    · fin_cases i <;> simp [π] at hi0 ⊢; norm_num [ℓ]
    · fin_cases i <;> simp [π] at hi1 ⊢; norm_num [ℓ]
  have hsimp : ℓ ∈ simplexSetEven π := by
    rw [mem_simplexSetEven_iff, mem_rvSimplex_iff]
    exact ⟨hbox, hℓ_pos, htot⟩
  refine ⟨hπ, hsimp, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp only [Fintype.card_fin]
    norm_num [ℓ]

end CounterexampleE4

/-! ### 5. Even-`d` Rightmost-Symbol Height-Sum Counterexample and Repair -/

section CounterexampleE5

private noncomputable def e5Len0 : Fin 4 → ℝ := ![3 / 35, 4 / 35, 1 / 5, 3 / 5]
private noncomputable def e5Len1 : Fin 4 → ℝ := ![3 / 35, 4 / 35, 1 / 5, 18 / 35]
private noncomputable def e5Len2 : Fin 4 → ℝ := ![3 / 35, 4 / 35, 1 / 5, 2 / 5]
private noncomputable def e5Len3 : Fin 4 → ℝ := ![3 / 35, 4 / 35, 1 / 5, 1 / 5]

private lemma e5_rvStep0 :
    let π0 : PermPair (Fin 4) := stdSymmPerm 4
    let π1 : PermPair (Fin 4) := rvZeroPerm π0
    topRightLabel π0 = 3 ∧ botRightLabel π0 = 0 ∧
    rauzyVeechPermIter 1 π0 e5Len0 = π1 ∧
    rauzyVeechLenIter 1 π0 e5Len0 = e5Len1 ∧
    rauzyVeechStepMatrix 0 π0 e5Len0 = elemAddMat 3 0 ∧
    ((π1.bot 0 : ℕ) = 1 ∧ (π1.bot 1 : ℕ) = 3 ∧
      (π1.bot 2 : ℕ) = 2 ∧ (π1.bot 3 : ℕ) = 0) := by
  let π0 : PermPair (Fin 4) := stdSymmPerm 4
  let π1 : PermPair (Fin 4) := rvZeroPerm π0
  have htr : topRightLabel π0 = 3 :=
    (top_eq_topRightLabel_iff (π := π0)).mpr (by simp [π0]) |>.symm
  have hbr : botRightLabel π0 = 0 :=
    (bot_eq_botRightLabel_iff (π := π0)).mpr (by simp [π0]) |>.symm
  have hlt : e5Len0 (botRightLabel π0) < e5Len0 (topRightLabel π0) := by
    rw [hbr, htr]; norm_num [e5Len0]
  have hstep : rauzyVeechStep π0 e5Len0 = (π1, rvZeroLen π0 e5Len0) :=
    rauzyVeechStep_of_typeZero hlt
  have hlen1 : rvZeroLen π0 e5Len0 = e5Len1 := by
    funext i
    fin_cases i
    · rw [rvZeroLen_of_ne π0 e5Len0 (by rw [htr]; decide)]; norm_num [e5Len0, e5Len1]
    · rw [rvZeroLen_of_ne π0 e5Len0 (by rw [htr]; decide)]; norm_num [e5Len0, e5Len1]
    · rw [rvZeroLen_of_ne π0 e5Len0 (by rw [htr]; decide)]; norm_num [e5Len0, e5Len1]
    · change rvZeroLen π0 e5Len0 3 = e5Len1 3
      rw [show (3 : Fin 4) = topRightLabel π0 from htr.symm, rvZeroLen_topRightLabel, htr, hbr]
      norm_num [e5Len0, e5Len1]
  have hmat0 : rauzyVeechStepMatrix 0 π0 e5Len0 = elemAddMat 3 0 := by
    rw [rauzyVeechStepMatrix_zero, rauzyVeechMatrix_of_typeZero hlt, htr, hbr]
  have hbot_k : (π0.bot (topRightLabel π0) : ℕ) = 0 := by
    rw [htr]; simp [π0]
  have hbot0 : (π1.bot 0 : ℕ) = 1 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_last (by simp [hbot_k]) (by simp [π0]), hbot_k]
  have hbot1 : (π1.bot 1 : ℕ) = 3 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_gt_of_lt (by rw [hbot_k]; simp [π0]) (by simp [π0])]
    simp [π0]
  have hbot2 : (π1.bot 2 : ℕ) = 2 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_gt_of_lt (by rw [hbot_k]; simp [π0]) (by simp [π0])]
    simp [π0]
  have hbot3 : (π1.bot 3 : ℕ) = 0 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_le (by rw [hbot_k]; simp [π0])]
    simp [π0]
  refine ⟨htr, hbr, ?_, ?_, hmat0, hbot0, hbot1, hbot2, hbot3⟩
  · rw [rauzyVeechPermIter_succ, rauzyVeechPermIter_zero, rauzyVeechLenIter_zero, hstep]
  · rw [rauzyVeechLenIter_succ, rauzyVeechPermIter_zero, rauzyVeechLenIter_zero, hstep, hlen1]

private lemma e5_rvStep12 :
    let π0 : PermPair (Fin 4) := stdSymmPerm 4
    rauzyVeechPermIter 3 π0 e5Len0 = π0 ∧
    rauzyVeechLenIter 3 π0 e5Len0 = e5Len3 ∧
    rauzyVeechStepMatrix 0 π0 e5Len0 = elemAddMat 3 0 ∧
    rauzyVeechStepMatrix 1 π0 e5Len0 = elemAddMat 3 1 ∧
    rauzyVeechStepMatrix 2 π0 e5Len0 = elemAddMat 3 2 := by
  let π0 : PermPair (Fin 4) := stdSymmPerm 4
  let π1 : PermPair (Fin 4) := rvZeroPerm π0
  let π2 : PermPair (Fin 4) := rvZeroPerm π1
  let π3 : PermPair (Fin 4) := rvZeroPerm π2
  obtain ⟨_, _, hp1, hl1, hmat0, hb10, hb11, hb12, hb13⟩ := e5_rvStep0
  change (π1.bot 0 : ℕ) = 1 at hb10
  change (π1.bot 1 : ℕ) = 3 at hb11
  change (π1.bot 2 : ℕ) = 2 at hb12
  change (π1.bot 3 : ℕ) = 0 at hb13
  have htr1 : topRightLabel π1 = 3 :=
    (top_eq_topRightLabel_iff (π := π1)).mpr
      (by simp [π1, rvZeroPerm_top, π0]) |>.symm
  have hbr1 : botRightLabel π1 = 1 :=
    (bot_eq_botRightLabel_iff (π := π1)).mpr (by simp [hb11]) |>.symm
  have hlt1 : e5Len1 (botRightLabel π1) < e5Len1 (topRightLabel π1) := by
    rw [hbr1, htr1]; norm_num [e5Len1]
  have hstep1 : rauzyVeechStep π1 e5Len1 = (π2, rvZeroLen π1 e5Len1) :=
    rauzyVeechStep_of_typeZero hlt1
  have hlen2 : rvZeroLen π1 e5Len1 = e5Len2 := by
    funext i
    fin_cases i
    · rw [rvZeroLen_of_ne π1 e5Len1 (by rw [htr1]; decide)]; norm_num [e5Len1, e5Len2]
    · rw [rvZeroLen_of_ne π1 e5Len1 (by rw [htr1]; decide)]; norm_num [e5Len1, e5Len2]
    · rw [rvZeroLen_of_ne π1 e5Len1 (by rw [htr1]; decide)]; norm_num [e5Len1, e5Len2]
    · change rvZeroLen π1 e5Len1 3 = e5Len2 3
      rw [show (3 : Fin 4) = topRightLabel π1 from htr1.symm, rvZeroLen_topRightLabel, htr1, hbr1]
      norm_num [e5Len1, e5Len2]
  have hp2 : rauzyVeechPermIter 2 π0 e5Len0 = π2 := by
    rw [rauzyVeechPermIter_succ, hp1, hl1, hstep1]
  have hl2 : rauzyVeechLenIter 2 π0 e5Len0 = e5Len2 := by
    rw [rauzyVeechLenIter_succ, hp1, hl1, hstep1, hlen2]
  have hmat1 : rauzyVeechStepMatrix 1 π0 e5Len0 = elemAddMat 3 1 := by
    rw [rauzyVeechStepMatrix_def, hp1, hl1, rauzyVeechMatrix_of_typeZero hlt1, htr1, hbr1]
  have hbot1_k : (π1.bot (topRightLabel π1) : ℕ) = 0 := by rw [htr1]; exact hb13
  have hb20 : (π2.bot 0 : ℕ) = 2 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_gt_of_lt (by simp [hbot1_k, hb10]) (by simp [hb10]),
      hb10]
  have hb21 : (π2.bot 1 : ℕ) = 1 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_last (by simp [hbot1_k]) (by simp [hb11]), hbot1_k]
  have hb22 : (π2.bot 2 : ℕ) = 3 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_gt_of_lt (by simp [hbot1_k, hb12]) (by simp [hb12]),
      hb12]
  have hb23 : (π2.bot 3 : ℕ) = 0 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_le (by simp [hbot1_k, hb13]), hb13]
  have htr2 : topRightLabel π2 = 3 :=
    (top_eq_topRightLabel_iff (π := π2)).mpr
      (by simp [π2, π1, rvZeroPerm_top, π0]) |>.symm
  have hbr2 : botRightLabel π2 = 2 :=
    (bot_eq_botRightLabel_iff (π := π2)).mpr (by simp [hb22]) |>.symm
  have hlt2 : e5Len2 (botRightLabel π2) < e5Len2 (topRightLabel π2) := by
    rw [hbr2, htr2]; norm_num [e5Len2]
  have hstep2 : rauzyVeechStep π2 e5Len2 = (π3, rvZeroLen π2 e5Len2) :=
    rauzyVeechStep_of_typeZero hlt2
  have hlen3 : rvZeroLen π2 e5Len2 = e5Len3 := by
    funext i
    fin_cases i
    · rw [rvZeroLen_of_ne π2 e5Len2 (by rw [htr2]; decide)]; norm_num [e5Len2, e5Len3]
    · rw [rvZeroLen_of_ne π2 e5Len2 (by rw [htr2]; decide)]; norm_num [e5Len2, e5Len3]
    · rw [rvZeroLen_of_ne π2 e5Len2 (by rw [htr2]; decide)]; norm_num [e5Len2, e5Len3]
    · change rvZeroLen π2 e5Len2 3 = e5Len3 3
      rw [show (3 : Fin 4) = topRightLabel π2 from htr2.symm, rvZeroLen_topRightLabel, htr2, hbr2]
      norm_num [e5Len2, e5Len3]
  have hbot2_k : (π2.bot (topRightLabel π2) : ℕ) = 0 := by rw [htr2]; exact hb23
  have hb30 : (π3.bot 0 : ℕ) = 3 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_gt_of_lt (by simp [hbot2_k, hb20]) (by simp [hb20]),
      hb20]
  have hb31 : (π3.bot 1 : ℕ) = 2 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_gt_of_lt (by simp [hbot2_k, hb21]) (by simp [hb21]),
      hb21]
  have hb32 : (π3.bot 2 : ℕ) = 1 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_last (by simp [hbot2_k]) (by simp [hb22]), hbot2_k]
  have hb33 : (π3.bot 3 : ℕ) = 0 := by
    rw [rvZeroPerm_bot_apply, coe_rvCycle_of_le (by simp [hbot2_k, hb23]), hb23]
  have hπ3_eq : π3 = π0 := by
    have ht : π3.top = π0.top := by
      simp [π3, π2, π1, rvZeroPerm_top]
    have hb : π3.bot = π0.bot := by
      ext i
      change (π3.bot i : ℕ) = (π0.bot i : ℕ)
      fin_cases i <;> simp [hb30, hb31, hb32, hb33, π0]
    cases h3 : π3
    cases h0 : π0
    simp only [h3, h0] at ht hb
    exact congrArg₂ PermPair.mk ht hb
  have hp3 : rauzyVeechPermIter 3 π0 e5Len0 = π0 := by
    rw [rauzyVeechPermIter_succ, hp2, hl2, hstep2, hπ3_eq]
  have hl3 : rauzyVeechLenIter 3 π0 e5Len0 = e5Len3 := by
    rw [rauzyVeechLenIter_succ, hp2, hl2, hstep2, hlen3]
  have hmat2 : rauzyVeechStepMatrix 2 π0 e5Len0 = elemAddMat 3 2 := by
    rw [rauzyVeechStepMatrix_def, hp2, hl2, rauzyVeechMatrix_of_typeZero hlt2, htr2, hbr2]
  exact ⟨hp3, hl3, hmat0, hmat1, hmat2⟩

private lemma e5_heights :
    let π0 : PermPair (Fin 4) := stdSymmPerm 4
    rauzyTowerHeightIter π0 e5Len0 3 0 = 2 ∧
    rauzyTowerHeightIter π0 e5Len0 3 1 = 2 ∧
    rauzyTowerHeightIter π0 e5Len0 3 2 = 2 ∧
    rauzyTowerHeightIter π0 e5Len0 3 3 = 1 := by
  let π0 : PermPair (Fin 4) := stdSymmPerm 4
  obtain ⟨_, _, hmat0, hmat1, hmat2⟩ := e5_rvStep12
  have h1 : ∀ β : Fin 4, rauzyTowerHeightIter π0 e5Len0 1 β = if β = 0 then 2 else 1 := by
    intro β
    rw [rauzyTowerHeightIter_succ, hmat0, Fin.sum_univ_four]
    fin_cases β <;> simp [rauzyTowerHeightIter_zero, elemAddMat_apply]
  have h2 : ∀ β : Fin 4, rauzyTowerHeightIter π0 e5Len0 2 β =
      if β = 0 ∨ β = 1 then 2 else 1 := by
    intro β
    rw [rauzyTowerHeightIter_succ, hmat1, Fin.sum_univ_four]
    fin_cases β <;> simp [h1, elemAddMat_apply]
  have h3 : ∀ β : Fin 4, rauzyTowerHeightIter π0 e5Len0 3 β =
      if β = 3 then 1 else 2 := by
    intro β
    rw [rauzyTowerHeightIter_succ, hmat2, Fin.sum_univ_four]
    fin_cases β <;> simp [h2, elemAddMat_apply]
  exact ⟨by simpa using h3 0, by simpa using h3 1, by simpa using h3 2, by simpa using h3 3⟩

private lemma e5_ietMap_orbit_values {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y < 1 / 2 + 1 / 250) :
    let T := ietMap (stdSymmPerm 4) e5Len0
    T^[1] y = y - 2 / 5 ∧
    T^[2] y = y + 11 / 35 ∧
    T^[3] y = y - 3 / 35 ∧
    T^[4] y = y - 17 / 35 ∧
    T^[5] y = y + 3 / 7 := by
  let π : PermPair (Fin 4) := stdSymmPerm 4
  have hπ : IsSymmetricPermPair π := isSymmetricPermPair_stdSymmPerm 4
  have hℓ_pos : IsPosLengthVec e5Len0 := by
    intro i; fin_cases i <;> norm_num [e5Len0]
  have htot : ietTotalLength e5Len0 = 1 := by
    rw [ietTotalLength_apply, Fin.sum_univ_four]; norm_num [e5Len0]
  obtain ⟨hl0, hl1, hl2, hl3⟩ := ietTopLeft_stdSymmPerm4 e5Len0
  have hl0_v : ietTopLeft π e5Len0 0 = 0 := hl0
  have hl1_v : ietTopLeft π e5Len0 1 = 3 / 35 := by simpa [π, e5Len0] using hl1
  have hl3_v : ietTopLeft π e5Len0 3 = 2 / 5 := by
    rw [show ietTopLeft π e5Len0 3 = e5Len0 0 + e5Len0 1 + e5Len0 2 from hl3]; norm_num [e5Len0]
  have hr0_v : ietTopRight π e5Len0 0 = 3 / 35 := by
    rw [ietTopRight_eq_add, hl0_v]; norm_num [e5Len0]
  have hr1_v : ietTopRight π e5Len0 1 = 1 / 5 := by
    rw [ietTopRight_eq_add, hl1_v]; norm_num [e5Len0]
  have hr3_v : ietTopRight π e5Len0 3 = 1 := by
    rw [ietTopRight_eq_add, hl3_v]; norm_num [e5Len0]
  have hstep_I3 : ∀ z : ℝ, 2 / 5 ≤ z → z < 1 → ietMap π e5Len0 z = z - 2 / 5 := by
    intro z hz1 hz2
    have hm : z ∈ ietTopSubinterval π e5Len0 3 := by
      rw [mem_ietTopSubinterval_iff, hl3_v, hr3_v]; exact ⟨hz1, hz2⟩
    rw [ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg hm, hπ.ietTranslationVec_eq,
      htot, hl3_v, hr3_v]
    ring
  have hstep_I1 : ∀ z : ℝ, 3 / 35 ≤ z → z < 1 / 5 → ietMap π e5Len0 z = z + 5 / 7 := by
    intro z hz1 hz2
    have hm : z ∈ ietTopSubinterval π e5Len0 1 := by
      rw [mem_ietTopSubinterval_iff, hl1_v, hr1_v]; exact ⟨hz1, hz2⟩
    rw [ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg hm, hπ.ietTranslationVec_eq,
      htot, hl1_v, hr1_v]
    ring
  have hstep_I0 : ∀ z : ℝ, 0 ≤ z → z < 3 / 35 → ietMap π e5Len0 z = z + 32 / 35 := by
    intro z hz1 hz2
    have hm : z ∈ ietTopSubinterval π e5Len0 0 := by
      rw [mem_ietTopSubinterval_iff, hl0_v, hr0_v]; exact ⟨hz1, hz2⟩
    rw [ietMap_of_mem_ietTopSubinterval hℓ_pos.nonneg hm, hπ.ietTranslationVec_eq,
      htot, hl0_v, hr0_v]
    ring
  have hT1 : (ietMap π e5Len0)^[1] y = y - 2 / 5 := by
    rw [iterate_one]; exact hstep_I3 y (by linarith) (by linarith)
  have hT2 : (ietMap π e5Len0)^[2] y = y + 11 / 35 := by
    rw [iterate_succ_apply', hT1, hstep_I1 (y - 2 / 5) (by linarith) (by linarith)]; ring
  have hT3 : (ietMap π e5Len0)^[3] y = y - 3 / 35 := by
    rw [iterate_succ_apply', hT2, hstep_I3 (y + 11 / 35) (by linarith) (by linarith)]; ring
  have hT4 : (ietMap π e5Len0)^[4] y = y - 17 / 35 := by
    rw [iterate_succ_apply', hT3, hstep_I3 (y - 3 / 35) (by linarith) (by linarith)]; ring
  have hT5 : (ietMap π e5Len0)^[5] y = y + 3 / 7 := by
    rw [iterate_succ_apply', hT4, hstep_I0 (y - 17 / 35) (by linarith) (by linarith)]; ring
  exact ⟨hT1, hT2, hT3, hT4, hT5⟩

/-- For `d = 4`, `π = stdSymmPerm 4`, `ℓ = ![3/35, 4/35, 1/5, 3/5]`, `n = 3`, and rightmost symbol
`α = 3`, three Rauzy–Veech steps return to `π` with lengths `![3/35, 4/35, 1/5, 1/5]`, normalized
projection in `simplexSetEven π`, tower heights `(2, 2, 2, 1)`, and center `rvCenter 3 π ℓ 3 = 1/2`.
At the unadjusted height `h_k = 6`, `S_6 f(1/2) = 1 ≠ 0` and `S_6 f(x) = 0 ≠ -1` on
`Ioo (1/2 + λ_3/100) (1/2 + λ_3/50)`, whereas the repaired height `h_k' = 3` gives
`S_3 f(1/2) = 0` and `S_3 f(x) = -1` throughout that interval. -/
theorem counterexample_evenRightmostSymbol_heightSum :
    let π : PermPair (Fin 4) := stdSymmPerm 4
    let ℓ : Fin 4 → ℝ := ![3 / 35, 4 / 35, 1 / 5, 3 / 5]
    let B : Set ℝ :=
      Ioo (rvCenter 3 π ℓ 3 + (rauzyVeechLenIter 3 π ℓ 3) / 100)
        (rvCenter 3 π ℓ 3 + (rauzyVeechLenIter 3 π ℓ 3) / 50)
    IsSymmetricPermPair π ∧
    ℓ ∈ rvSimplex (Fin 4) ∧
    rauzyVeechPermIter 3 π ℓ = π ∧
    rauzyVeechLenIter 3 π ℓ = ![3 / 35, 4 / 35, 1 / 5, 1 / 5] ∧
    rvProj (rauzyVeechLenIter 3 π ℓ) ∈ simplexSetEven π ∧
    rauzyTowerHeightIter π ℓ 3 0 = 2 ∧
    rauzyTowerHeightIter π ℓ 3 1 = 2 ∧
    rauzyTowerHeightIter π ℓ 3 2 = 2 ∧
    rauzyTowerHeightIter π ℓ 3 3 = 1 ∧
    rvCenter 3 π ℓ 3 = 1 / 2 ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 6 (1 / 2) = 1 ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 6 (1 / 2) ≠ 0 ∧
    (∀ x ∈ B, birkhoffSum (ietMap π ℓ) antisymCocycle 6 x = 0 ∧
      birkhoffSum (ietMap π ℓ) antisymCocycle 6 x ≠ -1) ∧
    birkhoffSum (ietMap π ℓ) antisymCocycle 3 (1 / 2) = 0 ∧
    ∀ x ∈ B, birkhoffSum (ietMap π ℓ) antisymCocycle 3 x = -1 := by
  let π : PermPair (Fin 4) := stdSymmPerm 4
  have hπ : IsSymmetricPermPair π := isSymmetricPermPair_stdSymmPerm 4
  have hℓ_simp : e5Len0 ∈ rvSimplex (Fin 4) := by
    rw [mem_rvSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [e5Len0], ?_⟩
    rw [ietTotalLength_apply, Fin.sum_univ_four]; norm_num [e5Len0]
  obtain ⟨hp3, hl3, _, _, _⟩ := e5_rvStep12
  obtain ⟨hh0, hh1, hh2, hh3⟩ := e5_heights
  have htot3 : ietTotalLength e5Len3 = 3 / 5 := by
    rw [ietTotalLength_apply, Fin.sum_univ_four]; norm_num [e5Len3]
  have hproj_eq : rvProj e5Len3 = ![1 / 7, 4 / 21, 1 / 3, 1 / 3] := by
    funext i
    rw [rvProj_def, Pi.smul_apply, smul_eq_mul, htot3]
    fin_cases i <;> norm_num [e5Len3]
  have hproj_mem : rvProj (rauzyVeechLenIter 3 π e5Len0) ∈ simplexSetEven π := by
    rw [hl3, hproj_eq, mem_simplexSetEven_iff, openBoxEven_def, mem_ofPred_eq, mem_rvSimplex_iff]
    refine ⟨⟨fun i hi0 hi1 ↦ ?_, fun i hi0 ↦ ?_, fun i hi1 ↦ ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    · fin_cases i <;> simp [π] at hi0 hi1 ⊢ <;> norm_num
    · fin_cases i <;> simp [π] at hi0 ⊢; norm_num
    · fin_cases i <;> simp [π] at hi1 ⊢; norm_num
    · rw [ietTotalLength_apply, Fin.sum_univ_four]; norm_num
  have hcenter : rvCenter 3 π e5Len0 3 = 1 / 2 := by
    rw [rvCenter_def, hp3, hl3, ietCenter_eq_left_add_half]
    obtain ⟨_, _, _, hl3_left⟩ := ietTopLeft_stdSymmPerm4 e5Len3
    rw [show ietTopLeft π e5Len3 3 = e5Len3 0 + e5Len3 1 + e5Len3 2 from hl3_left]
    norm_num [e5Len3]
  have hB_bounds : ∀ x ∈ Ioo (rvCenter 3 π e5Len0 3 + (rauzyVeechLenIter 3 π e5Len0 3) / 100)
      (rvCenter 3 π e5Len0 3 + (rauzyVeechLenIter 3 π e5Len0 3) / 50),
      1 / 2 + 1 / 500 < x ∧ x < 1 / 2 + 1 / 250 := by
    intro x hx
    rw [hcenter, hl3, mem_Ioo] at hx
    exact ⟨by norm_num [e5Len3] at hx; linarith [hx.1],
      by norm_num [e5Len3] at hx; linarith [hx.2]⟩
  obtain ⟨hhT1, hhT2, hhT3, hhT4, hhT5⟩ :=
    e5_ietMap_orbit_values (y := 1 / 2) le_rfl (by norm_num)
  have hS3_half : birkhoffSum (ietMap π e5Len0) antisymCocycle 3 (1 / 2) = 0 := by
    rw [birkhoffSum_three_apply]
    have h1 : ietMap π e5Len0 (1 / 2) = 1 / 10 := by
      rw [← iterate_one (ietMap π e5Len0)]; linarith [hhT1]
    have h2 : ietMap π e5Len0 (ietMap π e5Len0 (1 / 2)) = 57 / 70 := by
      have : (ietMap π e5Len0)^[2] (1 / 2) = ietMap π e5Len0 (ietMap π e5Len0 (1 / 2)) := rfl
      linarith [hhT2]
    rw [h2, h1, antisymCocycle_half, antisymCocycle_of_mem_left (by norm_num),
      antisymCocycle_of_mem_right (by norm_num)]
    norm_num
  have hS6_half : birkhoffSum (ietMap π e5Len0) antisymCocycle 6 (1 / 2) = 1 := by
    rw [birkhoffSum_six_apply, hS3_half, hhT3, hhT4, hhT5,
      antisymCocycle_of_mem_left (by norm_num),
      antisymCocycle_of_mem_left (by norm_num),
      antisymCocycle_of_mem_right (by norm_num)]
    norm_num
  have hS3_B : ∀ x ∈ Ioo (rvCenter 3 π e5Len0 3 + (rauzyVeechLenIter 3 π e5Len0 3) / 100)
      (rvCenter 3 π e5Len0 3 + (rauzyVeechLenIter 3 π e5Len0 3) / 50),
      birkhoffSum (ietMap π e5Len0) antisymCocycle 3 x = -1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hB_bounds x hx
    obtain ⟨hT1, hT2, _, _, _⟩ := e5_ietMap_orbit_values (y := x) (by linarith) hx2
    rw [birkhoffSum_three_apply]
    have h1 : ietMap π e5Len0 x = x - 2 / 5 := by
      rw [← iterate_one (ietMap π e5Len0)]; exact hT1
    have h2 : ietMap π e5Len0 (ietMap π e5Len0 x) = x + 11 / 35 := hT2
    rw [h2, h1,
      antisymCocycle_of_mem_right ⟨by linarith, by linarith⟩,
      antisymCocycle_of_mem_left ⟨by linarith, by linarith⟩,
      antisymCocycle_of_mem_right ⟨by linarith, by linarith⟩]
    norm_num
  have hS6_B : ∀ x ∈ Ioo (rvCenter 3 π e5Len0 3 + (rauzyVeechLenIter 3 π e5Len0 3) / 100)
      (rvCenter 3 π e5Len0 3 + (rauzyVeechLenIter 3 π e5Len0 3) / 50),
      birkhoffSum (ietMap π e5Len0) antisymCocycle 6 x = 0 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hB_bounds x hx
    obtain ⟨_, _, hT3, hT4, hT5⟩ := e5_ietMap_orbit_values (y := x) (by linarith) hx2
    rw [birkhoffSum_six_apply, hS3_B x hx, hT3, hT4, hT5,
      antisymCocycle_of_mem_left ⟨by linarith, by linarith⟩,
      antisymCocycle_of_mem_left ⟨by linarith, by linarith⟩,
      antisymCocycle_of_mem_right ⟨by linarith, by linarith⟩]
    norm_num
  refine ⟨hπ, hℓ_simp, hp3, hl3, hproj_mem, hh0, hh1, hh2, hh3, hcenter,
    hS6_half, ?_, fun x hx ↦ ⟨hS6_B x hx, ?_⟩, hS3_half, hS3_B⟩
  · change birkhoffSum (ietMap π e5Len0) antisymCocycle 6 (1 / 2) ≠ 0
    rw [hS6_half]
    decide
  · change birkhoffSum (ietMap π e5Len0) antisymCocycle 6 x ≠ -1
    rw [hS6_B x hx]
    decide

end CounterexampleE5

end Papers.arxiv_2304_01868
