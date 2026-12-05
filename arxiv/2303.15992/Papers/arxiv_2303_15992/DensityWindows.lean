module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15992.Defs

/-!
# Metric Upper-Density Helpers for Ostrowski Leading-Digit Windows

This module establishes purely combinatorial prefix-counting lower bounds on intervals
`1 ≤ N ≤ M_K`, `M_K = ⌊c * A * q⌋₊`, for sets of integers `N` whose top Ostrowski digit
`N / q` falls into a prescribed window `[c' * A, c * A]` or `(c' * A, c * A)`, together with
threshold-comparison monotonicity for `birkhoffPosGeSet`, `birkhoffNegLeSet`, and
`Dynamics.upperNaturalDensity`.

## Main declarations

- `ostrowskiTopDigitOpenWindow_card_div_ge`: explicit counting lower bound
  `(c - c') / c - 3 / (c * A) ≤ |{N ∈ Icc 1 M | c' * A < N / q ∧ N / q < c * A ∧ q ≤ N}| / M`
  when `M = ⌊c * A * q⌋₊`.
- `ostrowskiTopDigitWindow_card_div_ge`: closed-window counterpart
  `c' * A ≤ N / q ∧ N / q ≤ c * A`.
- `ostrowskiTopDigitTail_card_div_ge`: `c' = 0` upper-density-`1` window bound
  `1 - δ / c - 3 / (c * A) ≤ |{N ∈ Icc 1 M | δ * A ≤ N / q ∧ N / q ≤ c * A ∧ q ≤ N}| / M`.
- `birkhoffPosGeSet_mono_threshold`, `birkhoffNegLeSet_mono_threshold`,
  `upperNaturalDensity_birkhoffPosGeSet_mono`, `upperNaturalDensity_birkhoffNegLeSet_mono`:
  threshold monotonicity for `ψ₁ ≤ᶠ ψ₂`.
- `upperNaturalDensity_ge_of_window_subseq`: clean subsequence lower bound transferring block
  conditions along a sequence `(k_j)` with `k_j → ∞` to `upperNaturalDensity`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Lines 876–887, 910–919, 1304–1335, 1367–1384, 1463–1465: density of Ostrowski leading-digit
    windows `A_j^δ` and `A_j`.
  - Lines 793, 857, 896, 1298: threshold-comparison reduction for `ψ`.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset Filter Set

namespace Papers.arxiv_2303_15992

section WindowCounting

private lemma card_filter_div_Icc_ge {q k₁ k₂ M : ℕ} (hq : 1 ≤ q) (hk₁ : 1 ≤ k₁)
    (hM_ge : k₂ * q ≤ M) :
    (k₂ - k₁) * q ≤
      ((Finset.Icc 1 M).filter fun N : ℕ ↦ k₁ ≤ N / q ∧ N / q < k₂ ∧ q ≤ N).card := by
  have hsub : Finset.Ico (k₁ * q) (k₂ * q) ⊆
      (Finset.Icc 1 M).filter fun N : ℕ ↦ k₁ ≤ N / q ∧ N / q < k₂ ∧ q ≤ N := by
    intro N hN
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
    have hqN : q ≤ N := (Nat.le_mul_of_pos_left q hk₁).trans hlo
    have h1N : 1 ≤ N := hq.trans hqN
    have hNM : N ≤ M := Nat.le_of_lt_succ (hhi.trans_le (Nat.le_succ (k₂ * q))) |>.trans hM_ge
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1N, hNM⟩, ?_, ?_, hqN⟩
    · exact (Nat.le_div_iff_mul_le hq).mpr hlo
    · exact (Nat.div_lt_iff_lt_mul hq).mpr hhi
  have hcard := Finset.card_le_card hsub
  rwa [Nat.card_Ico, ← Nat.sub_mul] at hcard

/-- Open-window Ostrowski leading-digit counting lower bound: for `0 ≤ c' < c`, `1 / c ≤ A`,
and `1 ≤ q`, putting `M = ⌊c * A * q⌋₊`, we have `1 ≤ M` and at least `(c - c') / c - 3 / (c * A)`
proportion of integers `N ∈ [1, M]` satisfy `c' * A < N / q < c * A` and `q ≤ N`. -/
theorem ostrowskiTopDigitOpenWindow_card_div_ge {c' c : ℝ} (hc' : 0 ≤ c') (hcc' : c' < c)
    {A : ℝ} (hA : 1 / c ≤ A) {q : ℕ} (hq : 1 ≤ q) :
    let M : ℕ := Nat.floor (c * A * (q : ℝ))
    1 ≤ M ∧
      (c - c') / c - 3 / (c * A) ≤
        (((Finset.Icc 1 M).filter fun N : ℕ ↦
          c' * A < ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) < c * A ∧ q ≤ N).card : ℝ) /
          (M : ℝ) := by
  intro M
  have hc_pos : 0 < c := hc'.trans_lt hcc'
  have hA_pos : 0 < A := lt_of_lt_of_le (div_pos one_pos hc_pos) hA
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcA_ge1 : 1 ≤ c * A := by
    rw [mul_comm]; exact (div_le_iff₀ hc_pos).mp hA
  have hcAq_ge1 : ((1 : ℕ) : ℝ) ≤ c * A * (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_one]
    nlinarith
  have hM_ge1 : 1 ≤ M := (Nat.le_floor_iff (by positivity)).mpr hcAq_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hM_le_prod : (M : ℝ) ≤ c * A * (q : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hM_ge1, ?_⟩
  by_cases hgap : (c - c') * A ≤ 3
  · have hcA_pos : 0 < c * A := mul_pos hc_pos hA_pos
    have hnum_le : c - c' ≤ 3 / A := (le_div_iff₀ hA_pos).mpr hgap
    have hdiv_le : (c - c') / c ≤ (3 / A) / c := div_le_div_of_nonneg_right hnum_le hc_pos.le
    rw [div_div, mul_comm A c] at hdiv_le
    have hnonpos : (c - c') / c - 3 / (c * A) ≤ 0 := sub_nonpos.mpr hdiv_le
    exact hnonpos.trans (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
  · push Not at hgap
    let k₁ : ℕ := Nat.floor (c' * A) + 1
    let k₂ : ℕ := Nat.ceil (c * A) - 1
    have hk₁_pos : 1 ≤ k₁ := Nat.succ_pos _
    have hk₁_gt_real : c' * A < (k₁ : ℝ) := by
      dsimp only [k₁]; push_cast; exact Nat.lt_floor_add_one _
    have hk₁_le_real : (k₁ : ℝ) ≤ c' * A + 1 := by
      dsimp only [k₁]; push_cast
      linarith [Nat.floor_le (mul_nonneg hc' hA_pos.le)]
    have hceil_pos : 1 ≤ Nat.ceil (c * A) := Nat.ceil_pos.mpr (by positivity)
    have hk₂_lt_real : (k₂ : ℝ) < c * A := by
      have hceil_lt : (Nat.ceil (c * A) : ℝ) < c * A + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hc_pos.le hA_pos.le)
      dsimp only [k₂]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; linarith
    have hk₂_ge_real : c * A - 1 ≤ (k₂ : ℝ) := by
      have hceil_ge : c * A ≤ (Nat.ceil (c * A) : ℝ) := Nat.le_ceil _
      dsimp only [k₂]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; linarith
    have hk₁_le_k₂ : k₁ ≤ k₂ := by
      have hlt : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
      have hlt_nat : k₁ < k₂ + 1 := by exact_mod_cast hlt
      omega
    have hM_ge : k₂ * q ≤ M := by
      rw [Nat.le_floor_iff (by positivity)]
      push_cast
      exact mul_le_mul_of_nonneg_right hk₂_lt_real.le hqR.le
    have hcard_nat := card_filter_div_Icc_ge hq hk₁_pos hM_ge
    have hsubset :
        ((Finset.Icc 1 M).filter fun N : ℕ ↦ k₁ ≤ N / q ∧ N / q < k₂ ∧ q ≤ N) ⊆
          ((Finset.Icc 1 M).filter fun N : ℕ ↦
            c' * A < ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) < c * A ∧ q ≤ N) := by
      intro N hN
      obtain ⟨hNM, hk₁_le, hlt_k₂, hqN⟩ := Finset.mem_filter.mp hN
      refine Finset.mem_filter.mpr ⟨hNM, ?_, ?_, hqN⟩
      · exact hk₁_gt_real.trans_le (by exact_mod_cast hk₁_le)
      · exact (by exact_mod_cast hlt_k₂ : ((N / q : ℕ) : ℝ) < (k₂ : ℝ)).trans hk₂_lt_real
    have hcard_ge : ((k₂ - k₁ : ℕ) : ℝ) * (q : ℝ) ≤
        (((Finset.Icc 1 M).filter fun N : ℕ ↦
          c' * A < ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) < c * A ∧ q ≤ N).card : ℝ) := by
      exact_mod_cast hcard_nat.trans (Finset.card_le_card hsubset)
    have hdiff_ge : (c - c') * A - 2 ≤ ((k₂ - k₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk₁_le_k₂]; linarith
    have hnum_ge : ((c - c') * A - 2) * (q : ℝ) ≤
        (((Finset.Icc 1 M).filter fun N : ℕ ↦
          c' * A < ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) < c * A ∧ q ≤ N).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hdiff_ge hqR.le).trans hcard_ge
    have hcA_pos : 0 < c * A := mul_pos hc_pos hA_pos
    calc (c - c') / c - 3 / (c * A)
        ≤ (c - c') / c - 2 / (c * A) := by
          have : 2 / (c * A) ≤ 3 / (c * A) := div_le_div_of_nonneg_right (by norm_num) hcA_pos.le
          linarith
      _ = ((c - c') * A - 2) * (q : ℝ) / (c * A * (q : ℝ)) := by
          field_simp [hc_pos.ne', hA_pos.ne', hqR.ne']
      _ ≤ ((c - c') * A - 2) * (q : ℝ) / (M : ℝ) := by
          refine div_le_div_of_nonneg_left ?_ hM_pos hM_le_prod
          exact mul_nonneg (by linarith) hqR.le
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hM_pos.le

/-- Closed-window Ostrowski leading-digit counting lower bound: for `0 ≤ c' < c`, `1 / c ≤ A`,
and `1 ≤ q`, putting `M = ⌊c * A * q⌋₊`, at least `(c - c') / c - 3 / (c * A)` proportion of
integers `N ∈ [1, M]` satisfy `c' * A ≤ N / q ≤ c * A` and `q ≤ N`. -/
theorem ostrowskiTopDigitWindow_card_div_ge {c' c : ℝ} (hc' : 0 ≤ c') (hcc' : c' < c)
    {A : ℝ} (hA : 1 / c ≤ A) {q : ℕ} (hq : 1 ≤ q) :
    let M : ℕ := Nat.floor (c * A * (q : ℝ))
    1 ≤ M ∧
      (c - c') / c - 3 / (c * A) ≤
        (((Finset.Icc 1 M).filter fun N : ℕ ↦
          c' * A ≤ ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) ≤ c * A ∧ q ≤ N).card : ℝ) /
          (M : ℝ) := by
  intro M
  obtain ⟨hM1, hopen⟩ := ostrowskiTopDigitOpenWindow_card_div_ge hc' hcc' hA hq
  refine ⟨hM1, hopen.trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun N hN ↦ by
    obtain ⟨hNM, h1, h2, h3⟩ := Finset.mem_filter.mp hN
    exact Finset.mem_filter.mpr ⟨hNM, h1.le, h2.le, h3⟩

/-- Tail-window Ostrowski leading-digit counting lower bound (`c' = δ`): for `0 < δ < c`,
`1 / c ≤ A`, and `1 ≤ q`, putting `M = ⌊c * A * q⌋₊`, at least `1 - δ / c - 3 / (c * A)`
proportion of integers `N ∈ [1, M]` satisfy `δ * A ≤ N / q ≤ c * A` and `q ≤ N`. -/
theorem ostrowskiTopDigitTail_card_div_ge {δ c : ℝ} (hδ : 0 < δ) (hδc : δ < c)
    {A : ℝ} (hA : 1 / c ≤ A) {q : ℕ} (hq : 1 ≤ q) :
    let M : ℕ := Nat.floor (c * A * (q : ℝ))
    1 ≤ M ∧
      1 - δ / c - 3 / (c * A) ≤
        (((Finset.Icc 1 M).filter fun N : ℕ ↦
          δ * A ≤ ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) ≤ c * A ∧ q ≤ N).card : ℝ) /
          (M : ℝ) := by
  intro M
  obtain ⟨hM1, hwin⟩ := ostrowskiTopDigitWindow_card_div_ge hδ.le hδc hA hq
  have hc_pos : 0 < c := hδ.trans hδc
  have heq : (c - δ) / c = 1 - δ / c := by field_simp [hc_pos.ne']
  rw [heq] at hwin
  exact ⟨hM1, hwin⟩

end WindowCounting

section DensityTransfers

/-- Antitonicity of `birkhoffPosGeSet` in the threshold function `Φ` up to finite modification:
if `Φ₁ N ≤ Φ₂ N` eventually, then `upperNaturalDensity (birkhoffPosGeSet f α q Φ₂) ≤
upperNaturalDensity (birkhoffPosGeSet f α q Φ₁)`. -/
theorem upperNaturalDensity_birkhoffPosGeSet_mono {f : ℝ → ℝ} {α q : ℝ}
    {Φ₁ Φ₂ : ℕ → ℝ} (hle : Φ₁ ≤ᶠ[Filter.atTop] Φ₂) :
    upperNaturalDensity (birkhoffPosGeSet f α q Φ₂) ≤
      upperNaturalDensity (birkhoffPosGeSet f α q Φ₁) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hle
  have hsub : birkhoffPosGeSet f α q Φ₂ \ {N : ℕ | N < N₀} ⊆
      birkhoffPosGeSet f α q Φ₁ := by
    intro N ⟨⟨h1, hge⟩, hnlt⟩
    exact ⟨h1, (hN₀ N (Nat.le_of_not_lt hnlt)).trans hge⟩
  rw [← upperNaturalDensity_diff_finite (birkhoffPosGeSet f α q Φ₂) (Set.finite_lt_nat N₀)]
  exact upperNaturalDensity_mono hsub

/-- Antitonicity of `birkhoffNegLeSet` in the threshold function `Φ` up to finite modification. -/
theorem upperNaturalDensity_birkhoffNegLeSet_mono {f : ℝ → ℝ} {α q : ℝ}
    {Φ₁ Φ₂ : ℕ → ℝ} (hle : Φ₁ ≤ᶠ[Filter.atTop] Φ₂) :
    upperNaturalDensity (birkhoffNegLeSet f α q Φ₂) ≤
      upperNaturalDensity (birkhoffNegLeSet f α q Φ₁) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hle
  have hsub : birkhoffNegLeSet f α q Φ₂ \ {N : ℕ | N < N₀} ⊆
      birkhoffNegLeSet f α q Φ₁ := by
    intro N ⟨⟨h1, hle'⟩, hnlt⟩
    refine ⟨h1, hle'.trans ?_⟩
    exact neg_le_neg (hN₀ N (Nat.le_of_not_lt hnlt))
  rw [← upperNaturalDensity_diff_finite (birkhoffNegLeSet f α q Φ₂) (Set.finite_lt_nat N₀)]
  exact upperNaturalDensity_mono hsub

/-- Subsequence lower bound for `Dynamics.upperNaturalDensity` via explicit finite-prefix counts:
if `M : ℕ → ℕ` tends to `atTop` and for eventually all `j` the prefix ratio
`prefixCardIcc A (M j) / M j` is bounded below by `L j → r`, then `r ≤ upperNaturalDensity A`. -/
theorem le_upperNaturalDensity_of_card_filter_subseq {A : Set ℕ} {M : ℕ → ℕ}
    (hM_top : Filter.Tendsto M Filter.atTop Filter.atTop)
    {B : ℕ → Finset ℕ} (hB_sub : ∀ᶠ j in Filter.atTop, ∀ N ∈ B j, N ∈ Set.Icc 1 (M j) ∧ N ∈ A)
    {L : ℕ → ℝ} {r : ℝ} (hL_lim : Filter.Tendsto L Filter.atTop (nhds r))
    (hB_card : ∀ᶠ j in Filter.atTop, L j ≤ ((B j).card : ℝ) / (M j : ℝ)) :
    r ≤ upperNaturalDensity A := by
  have hle : ∀ᶠ j in Filter.atTop, L j ≤ (prefixCardIcc A (M j) : ℝ) / (M j : ℝ) := by
    filter_upwards [hB_sub, hB_card, hM_top.eventually_ge_atTop 1] with j hj_sub hj_card _
    have hsub_set : ((B j : Finset ℕ) : Set ℕ) ⊆ A ∩ Set.Icc 1 (M j) := fun N hN ↦ by
      obtain ⟨hIcc, hA⟩ := hj_sub N hN
      exact ⟨hA, hIcc⟩
    have hcard_le : (B j).card ≤ prefixCardIcc A (M j) := by
      rw [prefixCardIcc_def, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub_set ((Set.finite_Icc 1 (M j)).subset Set.inter_subset_right)
    have hM_nn : (0 : ℝ) ≤ (M j : ℝ) := Nat.cast_nonneg _
    exact hj_card.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hM_nn)
  refine le_upperNaturalDensity_of_le_liminf_subseq_Icc hM_top ?_
  calc r = Filter.liminf L Filter.atTop := hL_lim.liminf_eq.symm
    _ ≤ Filter.liminf (fun j : ℕ ↦ (prefixCardIcc A (M j) : ℝ) / (M j : ℝ)) Filter.atTop :=
        Filter.liminf_le_liminf hle hL_lim.isBoundedUnder_ge
          (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun _ ↦ prefixCardIcc_div_le_one A _)

/-- If `upperNaturalDensity A ≥ 1 - ε` for every `ε > 0`, then `upperNaturalDensity A = 1`. -/
theorem upperNaturalDensity_eq_one_of_forall_one_sub_le {A : Set ℕ}
    (h : ∀ ε > (0 : ℝ), 1 - ε ≤ upperNaturalDensity A) :
    upperNaturalDensity A = 1 := by
  refine le_antisymm (upperNaturalDensity_le_one A) ?_
  by_contra hlt
  have hlt' : upperNaturalDensity A < 1 := lt_of_not_ge hlt
  have hpos : 0 < (1 - upperNaturalDensity A) / 2 := by linarith
  have hbd := h _ hpos
  linarith

end DensityTransfers

end Papers.arxiv_2303_15992
