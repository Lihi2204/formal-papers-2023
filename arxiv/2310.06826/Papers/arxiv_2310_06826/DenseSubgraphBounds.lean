module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.EntropyAndDensity
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2310_06826.CriticalEdges
import Papers.arxiv_2310_06826.DenseCalculus
import Papers.arxiv_2310_06826.LabelBounds
import Papers.arxiv_2310_06826.QueryAmplification
import Papers.arxiv_2310_06826.TupleEncoding
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dense-Subgraph Threshold Bounds and Verified Numerics (`arXiv:2310.06826`)

Main upper-bound theorem (`\label{thm:dense}`, lines 311–320), `η = 1` and `δ = 2` limit
reductions (lines 330–334), strict improvement over `2 / (1 - H(η))` for `δ ∈ [1, 2)`,
closed-form `α₂` specializations at `δ = 1, ℓ ∈ {3, 2}` (lines 981, 994), verified rational
numerical bounds at `η = 0.98226` and `η = 0.951` (lines 326–328), and joint intended-domain
non-vacuity under standard Lean axioms for Endre Csóka and András Pongrácz, *Finding cliques and
dense subgraphs using edge queries* (`ECs_AP_cliques.tex`,
`arXiv:2310.06826`, DOI: `10.1016/j.disc.2026.115226`).

## Main declarations

- `Papers.arxiv_2310_06826.alphaStarDense_le_denseAlphaZero`,
  `Papers.arxiv_2310_06826.thm_dense`,
  `Papers.arxiv_2310_06826.thm_dense_probHalf`:
  Theorem 3, giving `α_⋆(δ, ℓ, η) ≤ α₀(δ, ℓ, η)` for `δ ∈ [1, 2]`,
  `3 ≤ ℓ`, and `η ∈ (3 / 4, 1]` (together with its probability-`1 / 2` equivalence).
- `Papers.arxiv_2310_06826.thm_dense_strict_lt_two_div`:
  strict improvement `α_⋆(δ, ℓ, η) < 2 / (1 - H(η))` for all `δ ∈ [1, 2)` and `ℓ : ℕ∞`.
- `Papers.arxiv_2310_06826.denseAlphaZero_eta_one_of_three_le`,
  `Papers.arxiv_2310_06826.denseAlphaZero_delta_two_of_three_le`,
  `Papers.arxiv_2310_06826.tendsto_denseAlphaZero_delta_two`:
  explicit reductions at `η = 1` and `δ = 2` together with the limit `δ → 2⁻`.
- `Papers.arxiv_2310_06826.denseAlphaTwo_one_three`,
  `Papers.arxiv_2310_06826.denseAlphaTwo_one_two`:
  closed-form expressions for `α₂(1, 3, η)` and `α₂(1, 2, η)`.
- `Papers.arxiv_2310_06826.dense_linear_top_098226_lt_two`,
  `Papers.arxiv_2310_06826.dense_linear_top_0951_le`,
  `Papers.arxiv_2310_06826.two_div_one_sub_binEntropyTwo_0951_lt`,
  `Papers.arxiv_2310_06826.denseSubgraphBounds_nonvacuous`:
  certified numerical bounds and joint non-vacuity on the intended domain.

## Source correspondence

- Section 1, Theorem `\label{thm:dense}` (lines 311–320) and remarks
  (lines 326–334): `thm_dense`, `thm_dense_strict_lt_two_div`,
  `denseAlphaZero_eta_one_of_three_le`, `denseAlphaZero_delta_two_of_three_le`,
  `tendsto_denseAlphaZero_delta_two`, `dense_linear_top_098226_lt_two`,
  `dense_linear_top_0951_le`, `two_div_one_sub_binEntropyTwo_0951_lt`.
- Section 4, lines 981 and 994: `denseAlphaTwo_one_three`,
  `denseAlphaTwo_one_two`.
- Final Remark, lines 1013–1020: `thm_dense_probHalf`.
-/

public section

namespace Papers.arxiv_2310_06826

open Filter Topology

/-! ### Main Dense-Subgraph Upper Bound -/

/-- General upper bound `(alphaStarDense δ ℓ η : WithTop ℝ) ≤ denseAlphaZero δ ℓ η` for
`δ ∈ [1, 2]`, `1 ≤ ℓ`, and `η ∈ (3 / 4, 1]`. -/
theorem alphaStarDense_le_denseAlphaZero {δ η : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hℓ : 1 ≤ ℓ) (hη : η ∈ Set.Ioc (3 / 4) 1) :
    (alphaStarDense δ ℓ η : WithTop ℝ) ≤ denseAlphaZero δ ℓ η := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, m, hm, hm_pos⟩ := exists_denseObj_pos_of_denseAlphaZero_lt hδ hη hlt
  have hle := prop_ineqde_alphaStar hℓ hη hm
  rw [← denseObj_def] at hle
  linarith

/-- Theorem 3 (`\label{thm:dense}`, lines 311–320): for `δ ∈ [1, 2]`, `3 ≤ ℓ` (including
`ℓ = ⊤`), and `η ∈ (3 / 4, 1]`, `α_⋆(δ, ℓ, η) ≤ α₀(δ, ℓ, η)`. -/
theorem thm_dense {δ η : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2) (hℓ : 3 ≤ ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    (alphaStarDense δ ℓ η : WithTop ℝ) ≤ denseAlphaZero δ ℓ η :=
  alphaStarDense_le_denseAlphaZero hδ ((by decide : (1 : ℕ∞) ≤ 3).trans hℓ) hη

/-- Probability-`1 / 2` counterpart of Theorem 3 (`\label{thm:dense}` and Final Remark): the
supremum of coefficients achievable with probability at least `1 / 2` is bounded above by
`denseAlphaZero δ ℓ η`. -/
theorem thm_dense_probHalf {δ η : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2) (hℓ : 3 ≤ ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    ((sSup {α : ℝ | AchievesDenseProbHalf δ ℓ η α} : ℝ) : WithTop ℝ) ≤ denseAlphaZero δ ℓ η := by
  rw [sSup_achievesDenseProbHalf_eq_alphaStarDense hδ ((by decide : (1 : ℕ∞) ≤ 3).trans hℓ)
    ⟨by linarith [hη.1], hη.2⟩]
  exact thm_dense hδ hℓ hη

private theorem achievesDense_zero_rounds_empty (δ η : ℝ) :
    {α : ℝ | AchievesDense δ 0 η α} = ∅ := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, achievesDense_iff]
  rintro ⟨alg, hbud, hprob⟩
  obtain ⟨n, ⟨hr_le, _⟩, hpos⟩ :=
    (hbud.and (hprob.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  have hnonempty : ({G : SimpleGraph (Fin n) |
      (alg n).2.Uncovers G ((alg n).2.output G) ∧ 2 ≤ ((alg n).2.output G).card ∧
      η ≤ inducedEdgeDensity G ((alg n).2.output G) ∧
      α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, MeasureTheory.measureReal_empty] at hpos
    linarith
  obtain ⟨G, hunc, hcard, _, _⟩ := hnonempty
  rcases halg_n : alg n with ⟨r, a⟩
  rw [halg_n] at hr_le hunc hcard
  have hr0 : r = 0 := Nat.cast_eq_zero.mp (le_antisymm hr_le bot_le)
  subst hr0
  cases a with
  | done out =>
      rw [RoundQueryAlg.output_done] at hunc hcard
      rw [RoundQueryAlg.uncovers_iff] at hunc
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < out.card)
      have hmem := hunc u hu v hv huv
      rw [RoundQueryAlg.mem_queriedPairs] at hmem
      rcases hmem with ⟨t, _⟩
      exact Fin.elim0 t

/-- Strict improvement over the query-independent bound (line 334): for every `δ ∈ [1, 2)`,
`ℓ : ℕ∞`, and `η ∈ (3 / 4, 1]`, `α_⋆(δ, ℓ, η) < 2 / (1 - H(η))`. -/
theorem thm_dense_strict_lt_two_div {δ η : ℝ} (ℓ : ℕ∞) (hδ : δ ∈ Set.Ico 1 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    alphaStarDense δ ℓ η < 2 / (1 - binEntropyTwo η) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · rw [alphaStarDense_def, achievesDense_zero_rounds_empty, Real.sSup_empty]
    have h1H : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
    positivity
  · have hℓ1 : 1 ≤ ℓ := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hℓ0)
    exact WithTop.coe_lt_coe.mp (lt_of_le_of_lt
      (alphaStarDense_le_denseAlphaZero ⟨hδ.1, hδ.2.le⟩ hℓ1 hη)
      (denseAlphaZero_lt_two_div ℓ hδ hη))

/-! ### Reductions at `η = 1` and `δ = 2` (`\label{sec:intro}`, lines 330–333) -/

/-- At `η = 1` and `3 ≤ ℓ`, `denseAlphaZero` reduces to the explicit clique bound
`1 + √(1 - (2 - δ)² / (4 γ(ℓ)))` (lines 330–331). -/
theorem denseAlphaZero_eta_one_of_three_le {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hℓ : 3 ≤ ℓ) :
    denseAlphaZero δ ℓ 1 = ↑(1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))) :=
  denseAlphaZero_eta_one hδ (gamma_three ▸ gamma_mono hℓ)

/-- At `δ = 2` and `3 ≤ ℓ`, `denseAlphaZero` equals the query-independent bound
`2 / (1 - H(η))` (lines 332–333). -/
theorem denseAlphaZero_delta_two_of_three_le {η : ℝ} {ℓ : ℕ∞} (hℓ : 3 ≤ ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaZero 2 ℓ η = ↑(2 / (1 - binEntropyTwo η)) :=
  denseAlphaZero_delta_two (lt_of_lt_of_le (by rw [gamma_three]; norm_num) (gamma_mono hℓ)) hη

/-- Continuity from the left at `δ = 2` (lines 332–333): as `δ → 2⁻` within `[1, 2)`,
`denseAlphaZero δ ℓ η` converges to `2 / (1 - H(η))`. -/
theorem tendsto_denseAlphaZero_delta_two {η : ℝ} {ℓ : ℕ∞} (hℓ : 3 ≤ ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    Tendsto (fun δ ↦ denseAlphaZero δ ℓ η) (𝓝[Set.Ico 1 2] 2)
      (nhds ↑(2 / (1 - binEntropyTwo η))) := by
  have hγ : 0 < gamma ℓ := lt_of_lt_of_le (by rw [gamma_three]; norm_num) (gamma_mono hℓ)
  have h1H : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  set β : ℝ := 2 / (1 - binEntropyTwo η)
  have h2_le_β : 2 ≤ β :=
    (le_div_iff₀ h1H).mpr (by linarith [binEntropyTwo_nonneg (by linarith [hη.1]) hη.2])
  rw [tendsto_order]
  refine ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_⟩
  · cases a' using WithTop.recTopCoe with
    | top => exact False.elim (not_top_lt ha')
    | coe r =>
        rw [WithTop.coe_lt_coe] at ha'
        set α : ℝ := max 1 ((r + β) / 2)
        have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hr_lt_α : r < α := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hα_lt_β : α < β := max_lt (by linarith) (by linarith)
        have hanti : StrictAntiOn (denseObj 2 ℓ η α) (Set.Icc 0 (α / 2)) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc 0 (α / 2)) (continuousOn_denseObj hα_pos) ?_
          rw [interior_Icc]
          intro m hm
          rw [(hasDerivAt_denseObj hη hα_pos ⟨hm.1.le, hm.2.le⟩).deriv, denseDeriv_apply]
          have hp := half_lt_denseRatio (gamma_nonneg ℓ) (gamma_le_half ℓ) hη hα_pos
            ⟨hm.1.le, hm.2.le⟩
          have hlog : Real.logb 2 (1 / 2) < Real.logb 2 (denseRatio (gamma ℓ) η α m) :=
            Real.logb_lt_logb (by norm_num) (by norm_num) hp
          have hinv : Real.logb 2 (1 / 2 : ℝ) = -1 := by
            rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
          have h1p : 0 < 1 + Real.logb 2 (denseRatio (gamma ℓ) η α m) := by linarith
          have hm_pos : 0 < m := hm.1
          have hmul : 0 < 4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) := by
            positivity
          linarith
        have h0_neg : denseObj 2 ℓ η α 0 < 0 := by
          rw [denseObj_def, denseRatio_zero hα_pos.ne']
          have hα_mul : α * (1 - binEntropyTwo η) < 2 := (lt_div_iff₀ h1H).mp hα_lt_β
          have hprod : (α / 2) * (α * (1 - binEntropyTwo η) - 2) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hα_mul)
          linarith [show (α ^ 2 / 2 - 2 * gamma ℓ * 0 ^ 2) * (1 - binEntropyTwo η) -
            α + (2 - 2) * 0 = (α / 2) * (α * (1 - binEntropyTwo η) - 2) by ring]
        set c : ℝ := -denseObj 2 ℓ η α 0
        have hc : 0 < c := neg_pos.mpr h0_neg
        have hev_gt : ∀ᶠ δ in 𝓝[Set.Ico (1 : ℝ) 2] (2 : ℝ), 2 - 2 * c / α < δ :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by
            have hpos_div : 0 < 2 * c / α := div_pos (by linarith) hα_pos
            linarith))
        filter_upwards [eventually_mem_nhdsWithin, hev_gt] with δ hδ_ico hδ_gt
        by_contra hle
        push Not at hle
        have hlt_α : denseAlphaZero δ ℓ η < ↑α :=
          lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr hr_lt_α)
        obtain ⟨_, m, hm, hm_pos⟩ :=
          exists_denseObj_pos_of_denseAlphaZero_lt ⟨hδ_ico.1, hδ_ico.2.le⟩ hη hlt_α
        have hm_le0 : denseObj 2 ℓ η α m ≤ -c := by
          have := hanti.antitoneOn ⟨le_rfl, by linarith⟩ hm hm.1
          linarith
        have hdiff : denseObj δ ℓ η α m = denseObj 2 ℓ η α m + (2 - δ) * m := by
          simp only [denseObj_def]; ring
        have hm_bound : (2 - δ) * m ≤ (2 - δ) * (α / 2) :=
          mul_le_mul_of_nonneg_left hm.2 (sub_nonneg.mpr hδ_ico.2.le)
        have h_c_bound : (2 - δ) * (α / 2) < c := by
          have h1 : 2 - δ < 2 * c / α := by linarith
          have h2 : (2 - δ) * α < 2 * c := (lt_div_iff₀ hα_pos).mp h1
          linarith
        linarith
  · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    exact lt_trans (denseAlphaZero_lt_two_div ℓ hδ hη) hb'

/-! ### Closed Forms for `α₂` at `δ = 1` and `ℓ ∈ {3, 2}` (`ECs_AP_cliques.tex` lines 981, 994) -/

/-- Closed form `denseAlphaTwo 1 3 η = 8 / (5 * (1 - H((8 * η - 3) / 5)))`
(`ECs_AP_cliques.tex` line 981). -/
theorem denseAlphaTwo_one_three {η : ℝ} (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaTwo 1 3 η = 8 / (5 * (1 - binEntropyTwo ((8 * η - 3) / 5))) := by
  have h1H : 0 < 1 - binEntropyTwo ((8 * η - 3) / 5) :=
    sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  rw [denseAlphaTwo_eq 3 one_pos hη, gamma_three,
    show (η - 3 / 8) / (1 - 3 / 8) = (8 * η - 3) / 5 by ring]
  field_simp [h1H.ne']
  ring

/-- Closed form `denseAlphaTwo 1 2 η = 4 / (3 * (1 - H((4 * η - 1) / 3)))`
(`ECs_AP_cliques.tex` line 994). -/
theorem denseAlphaTwo_one_two {η : ℝ} (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaTwo 1 2 η = 4 / (3 * (1 - binEntropyTwo ((4 * η - 1) / 3))) := by
  have h1H : 0 < 1 - binEntropyTwo ((4 * η - 1) / 3) :=
    sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  rw [denseAlphaTwo_eq 2 one_pos hη, gamma_two,
    show (η - 1 / 4) / (1 - 1 / 4) = (4 * η - 1) / 3 by ring]
  field_simp [h1H.ne']
  ring

/-! ### Verified Numerical Bounds and Non-Vacuity (lines 326–328) -/

private theorem alphaStarDense_lt_of_denseObj_pos {δ η α m : ℝ} {ℓ : ℕ∞}
    (hδ : δ ∈ Set.Icc 1 2) (hℓ : 1 ≤ ℓ) (hγ : 0 < gamma ℓ) (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) (hobj : 0 < denseObj δ ℓ η α m) :
    alphaStarDense δ ℓ η < α ∧ ¬ AchievesDense δ ℓ η α := by
  have hlt : alphaStarDense δ ℓ η < α := by
    by_contra hle
    push Not at hle
    have hm_as : m ∈ Set.Icc 0 (alphaStarDense δ ℓ η / 2) := ⟨hm.1, by linarith [hm.2]⟩
    have hpos_as : 0 < denseObj δ ℓ η (alphaStarDense δ ℓ η) m := by
      rcases eq_or_lt_of_le hle with rfl | hlt_as
      · exact hobj
      · exact lt_trans hobj
          (strictMonoOn_denseObj_alpha_of_nonneg hδ hγ hη hα hlt_as hm hobj.le)
    have hle_as := prop_ineqde_alphaStar hℓ hη hm_as
    rw [← denseObj_def] at hle_as
    linarith
  refine ⟨hlt, fun hach ↦ ?_⟩
  have hle := le_csSup (bddAbove_achievesDense δ ℓ (by linarith [hη.1]) hη.2) hach
  rw [← alphaStarDense_def] at hle
  linarith

private theorem neg_log_le_of_dyadic {r : ℝ} {k n : ℕ} {B : ℝ}
    (hr : 0 < r) (hx : |1 - (2 : ℝ) ^ k * r| ≤ 1 / 3)
    (hB : (k : ℝ) * 0.6931471808 +
      (∑ i ∈ Finset.range n, (1 - (2 : ℝ) ^ k * r) ^ (i + 1) / ((i : ℝ) + 1)) +
      |1 - (2 : ℝ) ^ k * r| ^ (n + 1) / (1 - |1 - (2 : ℝ) ^ k * r|) ≤ B) :
    -Real.log r ≤ B := by
  set x : ℝ := 1 - (2 : ℝ) ^ k * r
  have hx_lt : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h1mx : 1 - x = (2 : ℝ) ^ k * r := by dsimp [x]; ring
  have hlog := Real.abs_log_sub_add_sum_range_le hx_lt n
  have hlog_neg : -Real.log (1 - x) ≤
      (∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
    linarith [(abs_le.mp hlog).1]
  have hr_eq : -Real.log r = (k : ℝ) * Real.log 2 - Real.log (1 - x) := by
    rw [h1mx, Real.log_mul (by positivity) hr.ne', Real.log_pow]
    ring
  have hk_log : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg k)
  linarith

private theorem binEntropyTwo_le_of_dyadic {p r₁ r₂ B₁ B₂ B : ℝ} {k₁ k₂ n : ℕ}
    (hp₁ : p ≤ 1) (hr₁ : 0 < r₁) (hpr₁ : r₁ ≤ p) (hr₂ : 0 < r₂) (hpr₂ : r₂ ≤ 1 - p)
    (hx₁ : |1 - (2 : ℝ) ^ k₁ * r₁| ≤ 1 / 3) (hx₂ : |1 - (2 : ℝ) ^ k₂ * r₂| ≤ 1 / 3)
    (hB₁ : (k₁ : ℝ) * 0.6931471808 +
      (∑ i ∈ Finset.range n, (1 - (2 : ℝ) ^ k₁ * r₁) ^ (i + 1) / ((i : ℝ) + 1)) +
      |1 - (2 : ℝ) ^ k₁ * r₁| ^ (n + 1) / (1 - |1 - (2 : ℝ) ^ k₁ * r₁|) ≤ B₁)
    (hB₂ : (k₂ : ℝ) * 0.6931471808 +
      (∑ i ∈ Finset.range n, (1 - (2 : ℝ) ^ k₂ * r₂) ^ (i + 1) / ((i : ℝ) + 1)) +
      |1 - (2 : ℝ) ^ k₂ * r₂| ^ (n + 1) / (1 - |1 - (2 : ℝ) ^ k₂ * r₂|) ≤ B₂)
    (hB : (p * B₁ + (1 - p) * B₂) / 0.6931471803 ≤ B) :
    binEntropyTwo p ≤ B := by
  have hp_pos : 0 < p := lt_of_lt_of_le hr₁ hpr₁
  have h1mp_pos : 0 < 1 - p := lt_of_lt_of_le hr₂ hpr₂
  have h1mp_le : 1 - p ≤ 1 := by linarith
  have hL₁ : -Real.log p ≤ B₁ :=
    le_trans (neg_le_neg (Real.log_le_log hr₁ hpr₁)) (neg_log_le_of_dyadic hr₁ hx₁ hB₁)
  have hL₂ : -Real.log (1 - p) ≤ B₂ :=
    le_trans (neg_le_neg (Real.log_le_log hr₂ hpr₂)) (neg_log_le_of_dyadic hr₂ hx₂ hB₂)
  have hL₁_nn : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp₁)
  have hL₂_nn : 0 ≤ -Real.log (1 - p) := neg_nonneg.mpr (Real.log_nonpos h1mp_pos.le h1mp_le)
  have hB₁_nn : 0 ≤ B₁ := hL₁_nn.trans hL₁
  have hB₂_nn : 0 ≤ B₂ := hL₂_nn.trans hL₂
  have hnum_le : p * (-Real.log p) + (1 - p) * (-Real.log (1 - p)) ≤ p * B₁ + (1 - p) * B₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hL₁ hp_pos.le)
      (mul_le_mul_of_nonneg_left hL₂ h1mp_pos.le)
  have hdiv1 : (p * (-Real.log p) + (1 - p) * (-Real.log (1 - p))) / Real.log 2 ≤
      (p * B₁ + (1 - p) * B₂) / Real.log 2 :=
    div_le_div_of_nonneg_right hnum_le (Real.log_pos (by norm_num)).le
  have hdiv2 : (p * B₁ + (1 - p) * B₂) / Real.log 2 ≤ (p * B₁ + (1 - p) * B₂) / 0.6931471803 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.log_two_gt_d9.le
  have hent_eq : binEntropyTwo p =
      (p * (-Real.log p) + (1 - p) * (-Real.log (1 - p))) / Real.log 2 := by
    rw [binEntropyTwo_eq_logb, Real.logb, Real.logb]
    ring
  rw [hent_eq]
  exact hdiv1.trans (hdiv2.trans hB)

/-- Verified numerical bound (`ECs_AP_cliques.tex` line 326): a linear, fully adaptive
algorithm (`δ = 1, ℓ = ⊤`) cannot find a subgraph of size `2 log₂ n` with edge density at least
`0.98226` with high probability (`α_⋆(1, ⊤, 0.98226) < 2`). -/
theorem dense_linear_top_098226_lt_two :
    alphaStarDense 1 ⊤ (98226 / 100000) < 2 ∧ ¬ AchievesDense 1 ⊤ (98226 / 100000) 2 := by
  have hp_eq : denseRatio (gamma ⊤) (98226 / 100000) 2 (515 / 1000) = 339859 / 346955 := by
    rw [denseRatio_def, prop_linfty_gamma]
    norm_num
  have hH_le : binEntropyTwo (339859 / 346955) ≤ 719869 / 5000000 := by
    refine binEntropyTwo_le_of_dyadic (k₁ := 0) (k₂ := 6) (n := 10) (r₁ := 979547 / 1000000)
      (r₂ := 20452 / 1000000) (B₁ := 206651 / 10000000) (B₂ := 2431049 / 625000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · norm_num [Finset.sum_range_succ]
    · norm_num [Finset.sum_range_succ]
  have hobj : 0 < denseObj 1 ⊤ (98226 / 100000) 2 (515 / 1000) := by
    rw [denseObj_def, hp_eq, prop_linfty_gamma]
    nlinarith
  exact alphaStarDense_lt_of_denseObj_pos ⟨le_rfl, by norm_num⟩ le_top
    (by rw [prop_linfty_gamma]; norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ hobj

/-- Verified numerical bound (`ECs_AP_cliques.tex` line 327):
`α_⋆(1, ⊤, 0.951) ≤ 2.48227`. -/
theorem dense_linear_top_0951_le :
    alphaStarDense 1 ⊤ (951 / 1000) ≤ (248227 / 100000 : ℝ) := by
  have hp_eq : denseRatio (gamma ⊤) (951 / 1000) (248227 / 100000) (544 / 1000) =
      52678707996079 / 55697923529000 := by
    rw [denseRatio_def, prop_linfty_gamma]
    norm_num
  have hH_le : binEntropyTwo (52678707996079 / 55697923529000) ≤ 950019 / 3125000 := by
    refine binEntropyTwo_le_of_dyadic (k₁ := 0) (k₂ := 4) (n := 10) (r₁ := 945793 / 1000000)
      (r₂ := 542069 / 10000000) (B₁ := 1114631 / 20000000) (B₂ := 72873677 / 25000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · norm_num [Finset.sum_range_succ]
    · norm_num [Finset.sum_range_succ]
  have hobj : 0 < denseObj 1 ⊤ (951 / 1000) (248227 / 100000) (544 / 1000) := by
    rw [denseObj_def, hp_eq, prop_linfty_gamma]
    nlinarith
  exact (alphaStarDense_lt_of_denseObj_pos ⟨le_rfl, by norm_num⟩ le_top
    (by rw [prop_linfty_gamma]; norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ hobj).1.le

/-- Verified numerical trivial bound (`ECs_AP_cliques.tex` line 328):
`2 / (1 - H(0.951)) < 2.7861`. -/
theorem two_div_one_sub_binEntropyTwo_0951_lt :
    2 / (1 - binEntropyTwo (951 / 1000)) < (27861 / 10000 : ℝ) := by
  have hH_le : binEntropyTwo (951 / 1000) ≤ 2821339 / 10000000 := by
    refine binEntropyTwo_le_of_dyadic (k₁ := 0) (k₂ := 4) (n := 10) (r₁ := 951 / 1000)
      (r₂ := 49 / 1000) (B₁ := 502413 / 10000000) (B₂ := 30159351 / 10000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · norm_num [Finset.sum_range_succ]
    · norm_num [Finset.sum_range_succ]
  have h1H : 0 < 1 - binEntropyTwo (951 / 1000) :=
    sub_pos.mpr (binEntropyTwo_lt_one (by norm_num))
  rw [div_lt_iff₀ h1H]
  nlinarith

/-- Joint non-vacuity and separation witness at `δ = 1`, `ℓ = ⊤`, `η = 0.951`:
`1 / 4 ≤ α_⋆(1, ⊤, 0.951) ≤ 2.48227 < 2 / (1 - H(0.951)) < 2.7861`. -/
theorem denseSubgraphBounds_nonvacuous :
    (1 / 4 : ℝ) ≤ alphaStarDense 1 ⊤ (951 / 1000) ∧
      alphaStarDense 1 ⊤ (951 / 1000) ≤ 248227 / 100000 ∧
      alphaStarDense 1 ⊤ (951 / 1000) < 2 / (1 - binEntropyTwo (951 / 1000)) ∧
      2 / (1 - binEntropyTwo (951 / 1000)) < (27861 / 10000 : ℝ) := by
  refine ⟨?_, dense_linear_top_0951_le, ?_, two_div_one_sub_binEntropyTwo_0951_lt⟩
  · simpa using delta_div_four_le_alphaStarDense (δ := 1) (ℓ := ⊤) (η := 951 / 1000)
      ⟨le_rfl, by norm_num⟩ le_top ⟨by norm_num, by norm_num⟩
  · exact thm_dense_strict_lt_two_div ⊤ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2310_06826
