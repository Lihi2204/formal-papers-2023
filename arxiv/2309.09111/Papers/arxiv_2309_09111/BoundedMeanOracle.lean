module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.BoundedMeanProjection
public import Papers.arxiv_2309_09111.BettingCS
public import Papers.arxiv_2309_09111.DetectionDelay

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Probability.Moments.SubGaussian

/-!
# Single-Test and Oracle Random-Walk Reduction for Bounded-Mean Detection

This module develops Steps 1–4 of the bounded-mean change detection delay analysis
(`\label{proof:bounded-mean}`):

- **Single-test dominance (Step 1)**: defines `ktSingleTestTime` (`N_{T+1} - T`) for the KT
  betting confidence sequence `ktBettingCS`, establishes reflection symmetry under `X ↦ 1 - X`,
  and dominates `detectionDelay` for both the partitioned detector (single-sided and union
  decompositions) and the non-partitioned detector on the `(1 - α)`-probability good pre-change
  event under the calibration `T ≥ 64 * log (64 / (Δ^2 * α)) / Δ^2`.
- **Oracle random-walk domination (Steps 2–3)**: defines `ktOracleStoppingTimeRight`,
  `ktOracleStoppingTimeLeft`, and boundary hitting times `ktBoundaryOneTime` and
  `ktBoundaryZeroTime` at `{0, 1}`, proving pathwise domination over `ktSingleTestTime` via
  the `2 √n` KT regret bound and monotonicity in `θ`.
- **Expected delay via Hoeffding, Wald, and Honda–Takemura duality (Step 4)**: establishes
  exponential tail decay via Hoeffding's inequality, finite expectation, Wald's first identity, and
  explicit non-asymptotic bounds in terms of `klInfGe` and `klInfLe`.

## Main declarations

- `Papers.arxiv_2309_09111.detectionDelay_le_of_le_add`,
  `Papers.arxiv_2309_09111.ktSingleTestTime`,
  `Papers.arxiv_2309_09111.ktSingleTestTime_le_iff`,
  `Papers.arxiv_2309_09111.ktSingleTestTime_one_sub`.
- `Papers.arxiv_2309_09111.detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime`,
  `Papers.arxiv_2309_09111.detectionDelay_repeatedFCSStoppingTime_union_le`,
  `Papers.arxiv_2309_09111.detectionDelay_nonPartitioned_le_ktSingleTestTime`.
- `Papers.arxiv_2309_09111.ktOracleStoppingTimeRight`,
  `Papers.arxiv_2309_09111.ktOracleStoppingTimeLeft`,
  `Papers.arxiv_2309_09111.ktSingleTestTime_le_ktOracleStoppingTimeRight`,
  `Papers.arxiv_2309_09111.ktSingleTestTime_le_ktOracleStoppingTimeLeft`.
- `Papers.arxiv_2309_09111.ktBoundaryOneTime`, `Papers.arxiv_2309_09111.ktBoundaryZeroTime`,
  `Papers.arxiv_2309_09111.ktSingleTestTime_singleton_one_le`,
  `Papers.arxiv_2309_09111.ktSingleTestTime_singleton_zero_le`,
  `Papers.arxiv_2309_09111.lintegral_ktBoundaryOneTime_le`,
  `Papers.arxiv_2309_09111.lintegral_ktBoundaryZeroTime_le`.
- `Papers.arxiv_2309_09111.lintegral_ktOracleStoppingTimeRight_ne_top`,
  `Papers.arxiv_2309_09111.toReal_lintegral_ktOracleStoppingTimeRight_le`,
  `Papers.arxiv_2309_09111.toReal_lintegral_ktSingleTestTime_le_klInfGe`,
  `Papers.arxiv_2309_09111.toReal_lintegral_ktSingleTestTime_le_klInfLe`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{proof:bounded-mean}` (Steps 1–4):
  `ktSingleTestTime`, `detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime`,
  `detectionDelay_nonPartitioned_le_ktSingleTestTime`, `ktOracleStoppingTimeRight`,
  `ktOracleStoppingTimeLeft`, `ktSingleTestTime_le_ktOracleStoppingTimeRight`,
  `ktSingleTestTime_le_ktOracleStoppingTimeLeft`, `toReal_lintegral_ktOracleStoppingTimeRight_le`,
  `toReal_lintegral_ktSingleTestTime_le_klInfGe`, `toReal_lintegral_ktSingleTestTime_le_klInfLe`.
-/

@[expose] public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2309_09111

/-! ### Private coercion and reflection helpers -/

section LocalHelpers

private lemma toENNReal_top_wt : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ :=
  ENat.toENNReal_top

private lemma sInf_image_natCast_le_iff_bm {S : Set ℕ} {n : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (n : WithTop ℕ) ↔ ∃ k ∈ S, k ≤ n := by
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · have hmin_mem : sInf S ∈ S := Nat.sInf_mem hne
      have hle_sInf : ((sInf S : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) := by
        refine le_sInf ?_
        rintro _ ⟨k, hk, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
      exact ⟨sInf S, hmin_mem, WithTop.coe_le_coe.mp (hle_sInf.trans h)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, sInf_empty] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top n))
  · rintro ⟨k, hk, hkn⟩
    exact (sInf_le (mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) hk)).trans
      (WithTop.coe_le_coe.mpr hkn)

/-- Reflection helper for a `[0, 1]`-supported probability measure under `x ↦ 1 - x`. -/
lemma reflectMeasure_Icc_props {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) :
    let p' := p.map (fun x : ℝ ↦ 1 - x)
    IsProbabilityMeasure p' ∧
      (∀ᵐ x ∂p', x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ x, x ∂p' = 1 - ∫ x, x ∂p := by
  intro p'
  have h1sub : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have hp'_prob : IsProbabilityMeasure p' :=
    ⟨by
      dsimp only [p']
      rw [Measure.map_apply h1sub MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hp'_Icc : ∀ᵐ x ∂p', x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [p']
    exact (ae_map_iff (p := fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1)
      h1sub.aemeasurable measurableSet_Icc).mpr
      (hp.mono fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hp_int : Integrable (fun x : ℝ ↦ x) p := Integrable.of_mem_Icc 0 1 aemeasurable_id hp
  have hmean' : ∫ x, x ∂p' = 1 - ∫ x, x ∂p := by
    dsimp only [p']
    rw [integral_map h1sub.aemeasurable
        (measurable_id' : Measurable fun x : ℝ ↦ x).aestronglyMeasurable,
      integral_sub (integrable_const 1) hp_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  exact ⟨hp'_prob, hp'_Icc, hmean'⟩

/-- Reflection helper for an i.i.d. post-change stream `(X (T + k))_{k ≥ 0}` under `x ↦ 1 - x`. -/
lemma reflectStream_iid_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    {T : ℕ} (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) :
    let X' : ℕ → Ω → ℝ := fun t ω ↦ 1 - X t ω
    let p₁' : Measure ℝ := p₁.map (fun x : ℝ ↦ 1 - x)
    (∀ k, Measurable (X' k)) ∧
      (∀ k, ∀ᵐ ω ∂P, X' k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      iIndepFun (fun k ω ↦ X' (T + k) ω) P ∧
      ∀ k, Measure.map (fun ω ↦ X' (T + k) ω) P = p₁' := by
  intro X' p₁'
  have h1sub : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  refine ⟨fun k ↦ h1sub.comp (hX_meas k),
    fun k ↦ (hX_mem k).mono fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    hindep.comp (fun _ x ↦ 1 - x) fun _ ↦ h1sub, fun k ↦ ?_⟩
  change Measure.map ((fun x : ℝ ↦ 1 - x) ∘ fun ω ↦ X (T + k) ω) P = p₁.map (fun x : ℝ ↦ 1 - x)
  rw [← Measure.map_map h1sub (hX_meas (T + k)), hlaw k]

end LocalHelpers

/-! ### Section 1: Single-test reduction and Step 1 dominance -/

section SingleTestReduction

/-- Whenever `τ ω ≤ ((T + k : ℕ) : WithTop ℕ)`, `detectionDelay τ T ω ≤ k`. -/
lemma detectionDelay_le_of_le_add {Ω : Type*} {τ : Ω → WithTop ℕ} {T k : ℕ} {ω : Ω}
    (h : τ ω ≤ ((T + k : ℕ) : WithTop ℕ)) : detectionDelay τ T ω ≤ (k : ℝ≥0∞) := by
  rw [detectionDelay_def]
  refine tsub_le_iff_left.mpr ?_
  calc ENat.toENNReal (τ ω)
      ≤ ENat.toENNReal ((T + k : ℕ) : WithTop ℕ) := ENat.toENNReal_mono h
    _ = (T : ℝ≥0∞) + (k : ℝ≥0∞) := by
        change ENat.toENNReal ((T + k : ℕ) : ℕ∞) = (T : ℝ≥0∞) + (k : ℝ≥0∞)
        rw [ENat.toENNReal_coe, Nat.cast_add]

/-- The single-test rejection time `N_{T+1} - T` (in `WithTop ℕ`) for the forward KT betting CS
initialized at time `T` against a null set `Θ₀`: the first `k ≥ 1` where
`Θ₀ ∩ ktBettingCS X α T (T + k) ω = ∅`. -/
noncomputable def ktSingleTestTime {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (T : ℕ) (Θ₀ : Set ℝ)
    (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {k : ℕ | 1 ≤ k ∧ Θ₀ ∩ ktBettingCS X α T (T + k) ω = ∅})

/-- Definitional formula for `ktSingleTestTime`. -/
lemma ktSingleTestTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (T : ℕ) (Θ₀ : Set ℝ)
    (ω : Ω) :
    ktSingleTestTime X α T Θ₀ ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {k : ℕ | 1 ≤ k ∧ Θ₀ ∩ ktBettingCS X α T (T + k) ω = ∅}) :=
  rfl

/-- Level-set characterization of `ktSingleTestTime`. -/
lemma ktSingleTestTime_le_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} {T n : ℕ} {Θ₀ : Set ℝ}
    {ω : Ω} :
    ktSingleTestTime X α T Θ₀ ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ Θ₀ ∩ ktBettingCS X α T (T + k) ω = ∅ := by
  rw [ktSingleTestTime_def, sInf_image_natCast_le_iff_bm]
  exact ⟨fun ⟨k, ⟨hk1, hk⟩, hkn⟩ ↦ ⟨k, hk1, hkn, hk⟩,
    fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hk⟩, hkn⟩⟩

/-- **Reflection symmetry of `ktSingleTestTime`** under `X ↦ 1 - X` and `θ ↦ 1 - θ`. -/
theorem ktSingleTestTime_one_sub {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} {T : ℕ} {Θ₀ : Set ℝ}
    {ω : Ω} (hX : ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1) :
    ktSingleTestTime (fun t ω' ↦ 1 - X t ω') α T ((fun θ ↦ 1 - θ) '' Θ₀) ω =
      ktSingleTestTime X α T Θ₀ ω := by
  have heq : ∀ k : ℕ,
      (((fun θ ↦ 1 - θ) '' Θ₀) ∩ ktBettingCS (fun t ω' ↦ 1 - X t ω') α T (T + k) ω = ∅) ↔
      (Θ₀ ∩ ktBettingCS X α T (T + k) ω = ∅) := by
    intro k
    have hX' : ∀ t < (T + k) - T, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 := fun t _ ↦ hX t
    simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, not_and]
    constructor
    · intro h θ hθ hmem
      exact h (1 - θ) ⟨θ, hθ, rfl⟩ ((ktBettingCS_one_sub hX').mpr hmem)
    · rintro h s ⟨θ, hθ, rfl⟩ hmem
      exact h θ hθ ((ktBettingCS_one_sub hX').mp hmem)
  simp only [ktSingleTestTime_def, heq]

/-- **Partitioned single-test dominance**: pathwise, the detection delay of
`repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)` after `T` is at most
`ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω)`. -/
theorem detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime {Ω : Type*}
    (X : ℕ → Ω → ℝ) (α : ℝ) (T : ℕ) (Θ₀ : Set ℝ) (ω : Ω) :
    detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ≤
      ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) := by
  cases hk : ktSingleTestTime X α T Θ₀ ω with
  | top =>
    rw [toENNReal_top_wt]
    exact le_top
  | coe n =>
    have hle : ktSingleTestTime X α T Θ₀ ω ≤ (n : WithTop ℕ) := hk.le
    obtain ⟨k, hk1, hkn, hemp⟩ := ktSingleTestTime_le_iff.mp hle
    have hstop :
        repeatedFCSStoppingTime Θ₀ (ktBettingCS X α) ω ≤ ((T + k : ℕ) : WithTop ℕ) := by
      rw [repeatedFCSStoppingTime_le_iff]
      refine ⟨by omega, Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
      rw [mem_repeatedFCSRunningInter_iff] at hθ
      have hmem : θ ∈ Θ₀ ∩ ktBettingCS X α T (T + k) ω :=
        ⟨hθ.1, hθ.2 T (by omega) (T + k) (by omega) le_rfl⟩
      exact (hemp ▸ hmem : θ ∈ (∅ : Set ℝ))
    exact (detectionDelay_le_of_le_add hstop).trans (by
      change (k : ℝ≥0∞) ≤ ENat.toENNReal (n : ℕ∞)
      rw [ENat.toENNReal_coe]
      exact Nat.cast_le.mpr hkn)

/-- **Two-sided single-test dominance**: for `Θ₀ = Θ₁ ∪ Θ₂`, the partitioned detection delay
after `T` is bounded pathwise by the sum of the left and right single-test times. -/
theorem detectionDelay_repeatedFCSStoppingTime_union_le {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ)
    (T : ℕ) (Θ₁ Θ₂ : Set ℝ) (ω : Ω) :
    detectionDelay (repeatedFCSStoppingTime (Θ₁ ∪ Θ₂) (ktBettingCS X α)) T ω ≤
      ENat.toENNReal (ktSingleTestTime X α T Θ₁ ω) +
        ENat.toENNReal (ktSingleTestTime X α T Θ₂ ω) := by
  cases hk1 : ktSingleTestTime X α T Θ₁ ω with
  | top =>
    rw [toENNReal_top_wt, top_add]
    exact le_top
  | coe n₁ =>
    cases hk2 : ktSingleTestTime X α T Θ₂ ω with
    | top =>
      rw [toENNReal_top_wt, add_top]
      exact le_top
    | coe n₂ =>
      obtain ⟨k₁, hk1_pos, hk1_le, hemp₁⟩ := ktSingleTestTime_le_iff.mp hk1.le
      obtain ⟨k₂, hk2_pos, hk2_le, hemp₂⟩ := ktSingleTestTime_le_iff.mp hk2.le
      let k := max k₁ k₂
      have hstop :
          repeatedFCSStoppingTime (Θ₁ ∪ Θ₂) (ktBettingCS X α) ω ≤
            ((T + k : ℕ) : WithTop ℕ) := by
        rw [repeatedFCSStoppingTime_le_iff]
        refine ⟨by omega, Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
        rw [mem_repeatedFCSRunningInter_iff] at hθ
        rcases hθ.1 with hθ₁ | hθ₂
        · have hmem : θ ∈ Θ₁ ∩ ktBettingCS X α T (T + k₁) ω :=
            ⟨hθ₁, hθ.2 T (by omega) (T + k₁) (by omega)
              (Nat.add_le_add_left (le_max_left _ _) T)⟩
          exact (hemp₁ ▸ hmem : θ ∈ (∅ : Set ℝ))
        · have hmem : θ ∈ Θ₂ ∩ ktBettingCS X α T (T + k₂) ω :=
            ⟨hθ₂, hθ.2 T (by omega) (T + k₂) (by omega)
              (Nat.add_le_add_left (le_max_right _ _) T)⟩
          exact (hemp₂ ▸ hmem : θ ∈ (∅ : Set ℝ))
      have hk_le : (k : ℝ≥0∞) ≤ (n₁ : ℝ≥0∞) + (n₂ : ℝ≥0∞) := by
        have hmax : k ≤ max n₁ n₂ := max_le (hk1_le.trans (le_max_left _ _))
          (hk2_le.trans (le_max_right _ _))
        have hnat : k ≤ n₁ + n₂ := hmax.trans (max_le (Nat.le_add_right _ _)
          (Nat.le_add_left _ _))
        exact_mod_cast hnat
      exact (detectionDelay_le_of_le_add hstop).trans (by
        change (k : ℝ≥0∞) ≤ ENat.toENNReal (n₁ : ℕ∞) + ENat.toENNReal (n₂ : ℕ∞)
        rw [ENat.toENNReal_coe, ENat.toENNReal_coe]
        exact hk_le)

/-- **Non-partitioned single-test dominance on the good event**: under the calibration
`64 * log (64 / (Δ ^ 2 * α)) / Δ ^ 2 ≤ T`, whenever `X t ω ∈ [0, 1]` for all `t < T` and
`θ₀ ∈ ktBettingCS X α 0 T ω`, the non-partitioned detection delay is dominated pathwise by
`ENat.toENNReal (ktSingleTestTime X α T (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2) ∩ Set.Icc 0 1) ω)`. -/
theorem detectionDelay_nonPartitioned_le_ktSingleTestTime {Ω : Type*} {X : ℕ → Ω → ℝ}
    {α θ₀ θ₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hΔ_pos : 0 < |θ₁ - θ₀|) {T : ℕ}
    (hT : 64 * Real.log (64 / (|θ₁ - θ₀| ^ 2 * α)) / |θ₁ - θ₀| ^ 2 ≤ (T : ℝ)) {ω : Ω}
    (hX : ∀ t < T, X t ω ∈ Set.Icc (0 : ℝ) 1) (hmem : θ₀ ∈ ktBettingCS X α 0 T ω) :
    detectionDelay (nonPartitionedFCSStoppingTime (ktBettingCS X α)) T ω ≤
      ENat.toENNReal (ktSingleTestTime X α T
        (Set.Icc (θ₀ - |θ₁ - θ₀| / 2) (θ₀ + |θ₁ - θ₀| / 2) ∩ Set.Icc (0 : ℝ) 1) ω) := by
  have hT_ge1 : 1 ≤ T := by
    by_contra hT0
    have hT_eq : T = 0 := by omega
    rw [hT_eq, Nat.cast_zero] at hT
    have hΔ_le1 : |θ₁ - θ₀| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith [hθ₀.2, hθ₁.1], by linarith [hθ₀.1, hθ₁.2]⟩
    have harg : (1 : ℝ) < 64 / (|θ₁ - θ₀| ^ 2 * α) := by
      have : |θ₁ - θ₀| ^ 2 * α ≤ 1 := by nlinarith
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hpos : 0 < 64 * Real.log (64 / (|θ₁ - θ₀| ^ 2 * α)) / |θ₁ - θ₀| ^ 2 := by
      have := Real.log_pos harg; positivity
    linarith
  have hsub := ktBettingCS_subset_ball_half_delta hα0 hα1 hθ₀ hθ₁ hΔ_pos hT hX hmem
  cases hk : ktSingleTestTime X α T
      (Set.Icc (θ₀ - |θ₁ - θ₀| / 2) (θ₀ + |θ₁ - θ₀| / 2) ∩ Set.Icc (0 : ℝ) 1) ω with
  | top =>
    rw [toENNReal_top_wt]
    exact le_top
  | coe n =>
    obtain ⟨k, hk1, hkn, hemp⟩ := ktSingleTestTime_le_iff.mp hk.le
    have hstop :
        nonPartitionedFCSStoppingTime (ktBettingCS X α) ω ≤ ((T + k : ℕ) : WithTop ℕ) := by
      rw [nonPartitionedFCSStoppingTime_apply, repeatedFCSStoppingTime_le_iff]
      refine ⟨by omega, Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
      rw [mem_repeatedFCSRunningInter_iff] at hθ
      have h0T : θ ∈ ktBettingCS X α 0 T ω := hθ.2 0 (by omega) T hT_ge1 (by omega)
      have hTk : θ ∈ ktBettingCS X α T (T + k) ω := hθ.2 T (by omega) (T + k) (by omega) le_rfl
      have hball : θ ∈ Set.Icc (θ₀ - |θ₁ - θ₀| / 2) (θ₀ + |θ₁ - θ₀| / 2) ∩ Set.Icc (0 : ℝ) 1 :=
        ⟨hsub h0T, ktBettingCS_subset_Icc X α 0 T ω h0T⟩
      have hpair : θ ∈
          (Set.Icc (θ₀ - |θ₁ - θ₀| / 2) (θ₀ + |θ₁ - θ₀| / 2) ∩ Set.Icc (0 : ℝ) 1) ∩
            ktBettingCS X α T (T + k) ω :=
        ⟨hball, hTk⟩
      exact (hemp ▸ hpair : θ ∈ (∅ : Set ℝ))
    exact (detectionDelay_le_of_le_add hstop).trans (by
      change (k : ℝ≥0∞) ≤ ENat.toENNReal (n : ℕ∞)
      rw [ENat.toENNReal_coe]
      exact Nat.cast_le.mpr hkn)

end SingleTestReduction

/-! ### Section 2: Oracle random-walk stopping times and Steps 2–3 dominance -/

section OracleDomination

/-- Right-sided oracle random-walk crossing time for mean threshold `m ∈ (0, 1)` and dual
betting parameter `lam ∈ (0, 1 / (1 - m))` starting at time `T`:
`inf {k ≥ 1 | log (2 * √k / α) ≤ ∑_{t < k} log (1 + lam * (m - X (T + t) ω))}`. -/
noncomputable def ktOracleStoppingTimeRight {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (m lam α : ℝ)
    (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {k : ℕ | 1 ≤ k ∧ Real.log (2 * Real.sqrt k / α) ≤
      ∑ t ∈ Finset.range k, Real.log (1 + lam * (m - X (T + t) ω))})

/-- Definitional formula for `ktOracleStoppingTimeRight`. -/
lemma ktOracleStoppingTimeRight_def {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (m lam α : ℝ)
    (ω : Ω) :
    ktOracleStoppingTimeRight X T m lam α ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {k : ℕ | 1 ≤ k ∧ Real.log (2 * Real.sqrt k / α) ≤
          ∑ t ∈ Finset.range k, Real.log (1 + lam * (m - X (T + t) ω))}) :=
  rfl

/-- Left-sided oracle random-walk crossing time for threshold `m ∈ (0, 1)` and dual parameter
`lam ∈ (0, 1 / m)`, defined by reflection `X ↦ 1 - X` and `m ↦ 1 - m`. -/
noncomputable def ktOracleStoppingTimeLeft {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (m lam α : ℝ)
    (ω : Ω) : WithTop ℕ :=
  ktOracleStoppingTimeRight (fun t ω' ↦ 1 - X t ω') T (1 - m) lam α ω

/-- Definitional formula for `ktOracleStoppingTimeLeft`. -/
lemma ktOracleStoppingTimeLeft_def {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (m lam α : ℝ)
    (ω : Ω) :
    ktOracleStoppingTimeLeft X T m lam α ω =
      ktOracleStoppingTimeRight (fun t ω' ↦ 1 - X t ω') T (1 - m) lam α ω :=
  rfl

/-- Every hitting index in `ktOracleStoppingTimeRight` satisfies `1 ≤ ktOracleStoppingTimeRight`. -/
lemma one_le_ktOracleStoppingTimeRight {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (m lam α : ℝ)
    (ω : Ω) : (1 : WithTop ℕ) ≤ ktOracleStoppingTimeRight X T m lam α ω := by
  rw [ktOracleStoppingTimeRight_def]
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  exact WithTop.coe_le_coe.mpr hk.1

lemma ktOracleStoppingTimeRight_le_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {T n : ℕ}
    {m lam α : ℝ} {ω : Ω} :
    ktOracleStoppingTimeRight X T m lam α ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ Real.log (2 * Real.sqrt k / α) ≤
        ∑ t ∈ Finset.range k, Real.log (1 + lam * (m - X (T + t) ω)) := by
  rw [ktOracleStoppingTimeRight_def, sInf_image_natCast_le_iff_bm]
  exact ⟨fun ⟨k, ⟨hk1, hk⟩, hkn⟩ ↦ ⟨k, hk1, hkn, hk⟩,
    fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hk⟩, hkn⟩⟩

private lemma neg_mem_coinBetDomain_of_le {m lam θ : ℝ} (hm0 : 0 < m)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m))) (hθ : θ ∈ Set.Icc m 1) :
    ((-lam : ℝ) : EReal) ∈ coinBetDomain θ (1 - θ) := by
  rw [coinBetDomain_def, Set.mem_Icc]
  have hθ0 : θ ≠ 0 := (lt_of_lt_of_le hm0 hθ.1).ne'
  constructor
  · by_cases h1 : 1 - θ = 0
    · simp [h1]
    · simp only [h1, ↓reduceIte, EReal.coe_le_coe_iff]
      have h1θ_pos : 0 < 1 - θ := lt_of_le_of_ne (sub_nonneg.mpr hθ.2) (Ne.symm h1)
      have hle : 1 / (1 - m) ≤ 1 / (1 - θ) :=
        one_div_le_one_div_of_le h1θ_pos (sub_le_sub_left hθ.1 1)
      linarith [hlam.2]
  · simp only [hθ0, ↓reduceIte, EReal.coe_le_coe_iff]
    have h0 : -lam ≤ 0 := neg_nonpos.mpr hlam.1.le
    have h1 : (0 : ℝ) ≤ 1 / θ := div_nonneg zero_le_one (hm0.le.trans hθ.1)
    exact h0.trans h1

/-- **Right-sided oracle dominance**: for `0 < α`, `m ∈ (0, 1)`, `lam ∈ (0, 1 / (1 - m))`,
`Θ₀ ⊆ [m, 1]`, and `X (T + t) ω ∈ [0, 1]` for all `t`,
`ktSingleTestTime X α T Θ₀ ω ≤ ktOracleStoppingTimeRight X T m lam α ω`. -/
theorem ktSingleTestTime_le_ktOracleStoppingTimeRight {Ω : Type*} {X : ℕ → Ω → ℝ}
    {α m lam : ℝ} (hα : 0 < α) (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m))) {T : ℕ} {Θ₀ : Set ℝ}
    (hΘ₀ : Θ₀ ⊆ Set.Icc m 1) {ω : Ω} (hX : ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1) :
    ktSingleTestTime X α T Θ₀ ω ≤ ktOracleStoppingTimeRight X T m lam α ω := by
  cases hρ : ktOracleStoppingTimeRight X T m lam α ω with
  | top => exact le_top
  | coe n =>
    obtain ⟨k, hk1, hkn, hsum⟩ := ktOracleStoppingTimeRight_le_iff.mp hρ.le
    refine ktSingleTestTime_le_iff.mpr ⟨k, hk1, hkn, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro θ ⟨hθ_mem, hcs⟩
    have hθ_sub := hΘ₀ hθ_mem
    have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hm.1.le.trans hθ_sub.1, hθ_sub.2⟩
    have hTk : T < T + k := by omega
    have hreg := ktBettingWealth_regret_bound_real hTk hθ_Icc
      (fun t _ ↦ hX t) (neg_mem_coinBetDomain_of_le hm.1 hlam hθ_sub)
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left] at hreg
    have hfac_pos (t : ℕ) : 0 < 1 + lam * (m - X (T + t) ω) := by
      have h1m : 0 < 1 - m := sub_pos.mpr hm.2
      have hlt : lam * (1 - m) < 1 := (lt_div_iff₀ h1m).mp hlam.2
      nlinarith [(hX t).2, hlam.1]
    have hfac_le (t : ℕ) :
        1 + lam * (m - X (T + t) ω) ≤ 1 + (-lam) * (X (T + t) ω - θ) := by
      nlinarith [hθ_sub.1, hlam.1]
    have hsqrt_pos : 0 < 2 * Real.sqrt k := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr hk1; positivity
    have hprod_ge : ENNReal.ofReal (2 * Real.sqrt k / α) ≤
        ∏ t ∈ Finset.range k, ENNReal.ofReal (1 + (-lam) * (X (T + t) ω - θ)) := by
      calc ENNReal.ofReal (2 * Real.sqrt k / α)
          ≤ ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range k,
              Real.log (1 + lam * (m - X (T + t) ω)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.exp_log (by positivity : 0 < 2 * Real.sqrt k / α)]
            exact Real.exp_le_exp.mpr hsum
        _ = ∏ t ∈ Finset.range k, ENNReal.ofReal (1 + lam * (m - X (T + t) ω)) := by
            rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (Real.exp_pos _).le]
            refine Finset.prod_congr rfl fun t _ ↦ ?_
            rw [Real.exp_log (hfac_pos t)]
        _ ≤ ∏ t ∈ Finset.range k, ENNReal.ofReal (1 + (-lam) * (X (T + t) ω - θ)) :=
            Finset.prod_le_prod fun t _ ↦ ENNReal.ofReal_le_ofReal (hfac_le t)
    have hmul_le : ENNReal.ofReal (2 * Real.sqrt k) * ENNReal.ofReal (1 / α) ≤
        ENNReal.ofReal (2 * Real.sqrt k) * ktBettingWealth X T θ (T + k) ω := by
      rw [← ENNReal.ofReal_mul hsqrt_pos.le, mul_one_div]
      exact hprod_ge.trans hreg
    have hw_ge : ENNReal.ofReal (1 / α) ≤ ktBettingWealth X T θ (T + k) ω := by
      have hc0 : ENNReal.ofReal (2 * Real.sqrt k) ≠ 0 := (ENNReal.ofReal_pos.mpr hsqrt_pos).ne'
      calc ENNReal.ofReal (1 / α)
          = (ENNReal.ofReal (2 * Real.sqrt k))⁻¹ *
              (ENNReal.ofReal (2 * Real.sqrt k) * ENNReal.ofReal (1 / α)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (2 * Real.sqrt k))⁻¹ *
              (ENNReal.ofReal (2 * Real.sqrt k) * ktBettingWealth X T θ (T + k) ω) :=
            mul_le_mul_right hmul_le _
        _ = ktBettingWealth X T θ (T + k) ω := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    rw [mem_ktBettingCS_iff_of_lt hTk] at hcs
    exact (not_lt_of_ge hw_ge) hcs.2

/-- **Left-sided oracle dominance**: for `0 < α`, `m ∈ (0, 1)`, `lam ∈ (0, 1 / m)`,
`Θ₀ ⊆ [0, m]`, and `X (T + t) ω ∈ [0, 1]` for all `t`,
`ktSingleTestTime X α T Θ₀ ω ≤ ktOracleStoppingTimeLeft X T m lam α ω`. -/
theorem ktSingleTestTime_le_ktOracleStoppingTimeLeft {Ω : Type*} {X : ℕ → Ω → ℝ}
    {α m lam : ℝ} (hα : 0 < α) (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / m)) {T : ℕ} {Θ₀ : Set ℝ}
    (hΘ₀ : Θ₀ ⊆ Set.Icc 0 m) {ω : Ω} (hX : ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1) :
    ktSingleTestTime X α T Θ₀ ω ≤ ktOracleStoppingTimeLeft X T m lam α ω := by
  rw [← ktSingleTestTime_one_sub hX, ktOracleStoppingTimeLeft_def]
  have hm' : 1 - m ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hm.2, by linarith [hm.1]⟩
  have hlam' : lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - (1 - m))) := by
    simpa [sub_sub_cancel] using hlam
  have hΘ₀' : (fun θ ↦ 1 - θ) '' Θ₀ ⊆ Set.Icc (1 - m) 1 := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ_mem := hΘ₀ hθ
    exact ⟨by linarith [hθ_mem.2], by linarith [hθ_mem.1]⟩
  have hX' : ∀ t, (1 - X (T + t) ω) ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨by linarith [(hX t).2], by linarith [(hX t).1]⟩
  exact ktSingleTestTime_le_ktOracleStoppingTimeRight hα hm' hlam' hΘ₀' hX'

/-- First post-change index `k ≥ 1` at which some `X (T + t) ω < 1` (`t < k`). -/
noncomputable def ktBoundaryOneTime {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ ∃ t < k, X (T + t) ω < 1})

/-- First post-change index `k ≥ 1` at which some `1 - X (T + t) ω < 1` (`0 < X (T + t) ω`). -/
noncomputable def ktBoundaryZeroTime {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    WithTop ℕ :=
  ktBoundaryOneTime (fun t ω' ↦ 1 - X t ω') T ω

/-- Definitional formula for `ktBoundaryOneTime`. -/
lemma ktBoundaryOneTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ktBoundaryOneTime X T ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ ∃ t < k, X (T + t) ω < 1}) :=
  rfl

/-- Definitional formula for `ktBoundaryZeroTime`. -/
lemma ktBoundaryZeroTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ktBoundaryZeroTime X T ω = ktBoundaryOneTime (fun t ω' ↦ 1 - X t ω') T ω :=
  rfl

lemma ktBoundaryOneTime_le_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {T n : ℕ} {ω : Ω} :
    ktBoundaryOneTime X T ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ t < k, X (T + t) ω < 1 := by
  rw [ktBoundaryOneTime_def, sInf_image_natCast_le_iff_bm]
  exact ⟨fun ⟨k, ⟨hk1, hk⟩, hkn⟩ ↦ ⟨k, hk1, hkn, hk⟩,
    fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hk⟩, hkn⟩⟩

/-- Boundary domination at `{1}`: `ktSingleTestTime X α T {1} ω ≤ ktBoundaryOneTime X T ω`. -/
theorem ktSingleTestTime_singleton_one_le {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} {T : ℕ}
    {ω : Ω} (hX : ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1) :
    ktSingleTestTime X α T {1} ω ≤ ktBoundaryOneTime X T ω := by
  cases hb : ktBoundaryOneTime X T ω with
  | top => exact le_top
  | coe n =>
    obtain ⟨k, hk1, hkn, t₀, ht₀, hlt⟩ := ktBoundaryOneTime_le_iff.mp hb.le
    refine ktSingleTestTime_le_iff.mpr ⟨k, hk1, hkn, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro θ ⟨rfl, hcs⟩
    have hTk : T < T + k := by omega
    rw [mem_ktBettingCS_iff_of_lt hTk] at hcs
    have htop : ktBettingWealth X T 1 (T + k) ω = ⊤ := by
      rw [ktBettingWealth_of_lt X hTk, Nat.add_sub_cancel_left, sub_self, ktWealth_def]
      rw [coinWealth_congr (fun t _ ↦ ktBetFraction_zero_right one_ne_zero _ t) fun _ _ ↦ rfl]
      exact coinWealth_const_bot_eq_top (fun t _ ↦ by linarith [(hX t).2])
        ⟨t₀, ht₀, by linarith⟩
    rw [htop] at hcs
    exact (not_lt_of_ge le_top) hcs.2

/-- Boundary domination at `{0}`: `ktSingleTestTime X α T {0} ω ≤ ktBoundaryZeroTime X T ω`. -/
theorem ktSingleTestTime_singleton_zero_le {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} {T : ℕ}
    {ω : Ω} (hX : ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1) :
    ktSingleTestTime X α T {0} ω ≤ ktBoundaryZeroTime X T ω := by
  have h1 : ((fun θ : ℝ ↦ 1 - θ) '' ({0} : Set ℝ)) = {1} := by ext; simp
  rw [← ktSingleTestTime_one_sub hX, h1, ktBoundaryZeroTime]
  exact ktSingleTestTime_singleton_one_le fun t ↦
    ⟨by linarith [(hX t).2], by linarith [(hX t).1]⟩

end OracleDomination

/-! ### Section 3: Expected oracle stopping time via Hoeffding, Wald, and Honda–Takemura -/

section OracleExpectation

/-- Measurability of `ktOracleStoppingTimeRight X T m lam α`. -/
theorem measurable_ktOracleStoppingTimeRight {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (T : ℕ) (m lam α : ℝ) :
    Measurable (ktOracleStoppingTimeRight X T m lam α) := by
  let V : ℕ → Ω → ℝ := fun t ω ↦ Real.log (1 + lam * (m - X (T + t) ω))
  have hV_meas (t : ℕ) : Measurable (V t) := by
    dsimp only [V]
    exact Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul (measurable_const.sub (hX_meas (T + t)))))
  let ℱ := prefixFiltration V hV_meas
  have hτ : IsStoppingTime ℱ (ktOracleStoppingTimeRight X T m lam α) := by
    intro n
    have heq : {ω | ktOracleStoppingTimeRight X T m lam α ω ≤ WithTop.some n} =
        ⋃ k ∈ Set.Icc 1 n, {ω | Real.log (2 * Real.sqrt k / α) ≤ partialSumProcess V k ω} := by
      ext ω
      change ktOracleStoppingTimeRight X T m lam α ω ≤ (n : WithTop ℕ) ↔ _
      rw [ktOracleStoppingTimeRight_le_iff]
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop,
        partialSumProcess_def, V]
      exact ⟨fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hk⟩,
        fun ⟨k, ⟨hk1, hkn⟩, hk⟩ ↦ ⟨k, hk1, hkn, hk⟩⟩
    rw [heq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun k hk ↦ ℱ.mono hk.2 _ ?_
    have hSk := stronglyAdapted_partialSumProcess (M := ℝ)
      (fun j ↦ (measurable_prefixFiltration_succ V hV_meas j).stronglyMeasurable) k
    let _ : MeasurableSpace Ω := ℱ k
    exact measurableSet_le measurable_const hSk.measurable
  exact hτ.measurable'

/-- Measurability of `ktBoundaryOneTime X T`. -/
theorem measurable_ktBoundaryOneTime {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (T : ℕ) : Measurable (ktBoundaryOneTime X T) := by
  refine measurable_of_Iic fun a ↦ ?_
  cases a with
  | top => simp
  | coe n =>
    have heq : {ω | ktBoundaryOneTime X T ω ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Set.Icc 1 n, ⋃ t ∈ Finset.range k, {ω | X (T + t) ω < 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ktBoundaryOneTime_le_iff, Set.mem_iUnion,
        Finset.mem_range, Set.mem_Icc, exists_prop]
      exact ⟨fun ⟨k, hk1, hkn, t, htk, hlt⟩ ↦ ⟨k, ⟨hk1, hkn⟩, t, htk, hlt⟩,
        fun ⟨k, ⟨hk1, hkn⟩, t, htk, hlt⟩ ↦ ⟨k, hk1, hkn, t, htk, hlt⟩⟩
    change MeasurableSet {ω | ktBoundaryOneTime X T ω ≤ (n : WithTop ℕ)}
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦
      Finset.measurableSet_biUnion (Finset.range k) fun t _ ↦
        measurableSet_lt (hX_meas (T + t)) measurable_const

/-- Measurability of `ktBoundaryZeroTime X T`. -/
theorem measurable_ktBoundaryZeroTime {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (T : ℕ) : Measurable (ktBoundaryZeroTime X T) :=
  measurable_ktBoundaryOneTime (fun k ↦ (measurable_const.sub measurable_id).comp (hX_meas k)) T

private lemma oracle_threshold_linear_bound {α μ_V : ℝ} (hα0 : 0 < α) (hμ : 0 < μ_V) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Real.log (2 * Real.sqrt n / α) ≤ n * (μ_V / 2) := by
  have h4 : 0 < 4 / μ_V := by positivity
  set C : ℝ := Real.log (2 / α) + (1 / 2) * Real.log (4 / μ_V)
  set n₀ : ℕ := max 1 (Nat.ceil (4 * max 0 C / μ_V))
  refine ⟨n₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_n : Real.log n ≤ (μ_V / 4) * n + Real.log (4 / μ_V) := by
    have hdiv := Real.log_le_sub_one_of_pos (show 0 < (μ_V / 4) * n by positivity)
    have heq : (μ_V / 4) * n = n / (4 / μ_V) := by field_simp [hμ.ne']
    rw [heq, Real.log_div hnr.ne' h4.ne'] at hdiv
    linarith
  have hlog_split : Real.log (2 * Real.sqrt n / α) =
      Real.log (2 / α) + (1 / 2 : ℝ) * Real.log n := by
    rw [show 2 * Real.sqrt n / α = (2 / α) * Real.sqrt n by ring,
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr hnr).ne',
      Real.sqrt_eq_rpow, Real.log_rpow hnr]
  have hn_ge : 4 * max 0 C / μ_V ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hC_le : C ≤ (n : ℝ) * (μ_V / 4) := by
    have h1 : max 0 C ≤ (n : ℝ) * (μ_V / 4) := by rw [div_le_iff₀ hμ] at hn_ge; linarith
    exact (le_max_right 0 C).trans h1
  have h8 : (1 / 2 : ℝ) * ((μ_V / 4) * (n : ℝ)) = (n : ℝ) * (μ_V / 8) := by ring
  have h1 : Real.log (2 * Real.sqrt n / α) ≤ C + (n : ℝ) * (μ_V / 8) := by
    dsimp only [C]
    linarith [hlog_split, hlog_n, h8]
  have h2 : C + (n : ℝ) * (μ_V / 8) ≤ (n : ℝ) * (μ_V / 2) := by
    have hmu_n : (n : ℝ) * (μ_V / 8) ≤ (n : ℝ) * (μ_V / 4) := by nlinarith
    linarith [hC_le, hmu_n]
  exact h1.trans h2

/-- **Finite expectation of `ktOracleStoppingTimeRight`** via Hoeffding's inequality. -/
theorem lintegral_ktOracleStoppingTimeRight_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {p₁ : Measure ℝ} [IsProbabilityMeasure p₁] {T : ℕ}
    (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    {m lam α : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)))
    (hα : 0 < α) (hμ_pos : 0 < klDualObj p₁ m lam) :
    ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P ≠ ⊤ := by
  let V_fn : ℝ → ℝ := fun x ↦ Real.log (1 + lam * (m - x))
  let V : ℕ → Ω → ℝ := fun t ω ↦ V_fn (X (T + t) ω)
  have hV_fn_meas : Measurable V_fn := by dsimp [V_fn]; fun_prop
  have hV_meas (t : ℕ) : Measurable (V t) := hV_fn_meas.comp (hX_meas (T + t))
  set μ_V := klDualObj p₁ m lam
  have h1m : 0 < 1 - m := sub_pos.mpr hm.2
  set c_lo := Real.log (1 - lam * (1 - m))
  set c_hi := Real.log (1 + lam * m)
  have hlo_pos : 0 < 1 - lam * (1 - m) := by
    have hlt : lam * (1 - m) < 1 := (lt_div_iff₀ h1m).mp hlam.2
    linarith
  have hc_lt : c_lo < c_hi := Real.log_lt_log hlo_pos (by nlinarith [hlam.1])
  have hV_Icc (t : ℕ) : ∀ᵐ ω ∂P, V t ω ∈ Set.Icc c_lo c_hi := by
    filter_upwards [hX_mem (T + t)] with ω hω
    have h1 : 1 - lam * (1 - m) ≤ 1 + lam * (m - X (T + t) ω) := by
      nlinarith [hlam.1, hω.2]
    have h2 : 1 + lam * (m - X (T + t) ω) ≤ 1 + lam * m := by
      nlinarith [hlam.1, hω.1]
    exact ⟨Real.log_le_log hlo_pos h1, Real.log_le_log (lt_of_lt_of_le hlo_pos h1) h2⟩
  have hV_int_eq (t : ℕ) : ∫ ω, V t ω ∂P = μ_V := by
    have hp1_Icc : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hlaw 0]
      exact (ae_map_iff (hX_meas (T + 0)).aemeasurable measurableSet_Icc).mpr (hX_mem (T + 0))
    have hV_int_p1 : Integrable V_fn p₁ := by
      refine Integrable.of_mem_Icc c_lo c_hi hV_fn_meas.aemeasurable ?_
      filter_upwards [hp1_Icc] with x hx
      have h1 : 1 - lam * (1 - m) ≤ 1 + lam * (m - x) := by nlinarith [hlam.1, hx.2]
      have h2 : 1 + lam * (m - x) ≤ 1 + lam * m := by nlinarith [hlam.1, hx.1]
      exact ⟨Real.log_le_log hlo_pos h1, Real.log_le_log (lt_of_lt_of_le hlo_pos h1) h2⟩
    have hmap_eq :
        ∫ ω, V_fn (X (T + t) ω) ∂P = ∫ x, V_fn x ∂(Measure.map (fun ω ↦ X (T + t) ω) P) :=
      (integral_map (hX_meas (T + t)).aemeasurable
        (hlaw t ▸ hV_int_p1.aestronglyMeasurable)).symm
    rw [show V t = fun ω ↦ V_fn (X (T + t) ω) from rfl, hmap_eq, hlaw t, ← klDualObj_def]
  let c_sg : ℝ≥0 := (‖(-c_lo) - (-c_hi)‖₊ / 2) ^ 2
  have hc_sg_pos : 0 < (c_sg : ℝ) := by
    have hne : (-c_lo) - (-c_hi) ≠ 0 := by linarith
    have hnorm : (0 : ℝ) < ‖(-c_lo) - (-c_hi)‖₊ := nnNorm_pos.mpr hne
    change 0 < (‖(-c_lo) - (-c_hi)‖₊ / 2 : ℝ) ^ 2
    positivity
  have hsubG (t : ℕ) : HasSubgaussianMGF (fun ω ↦ μ_V - V t ω) c_sg P := by
    have hneg_mem : ∀ᵐ ω ∂P, (-V t ω) ∈ Set.Icc (-c_hi) (-c_lo) :=
      (hV_Icc t).mono fun _ h ↦ ⟨neg_le_neg h.2, neg_le_neg h.1⟩
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ω ↦ -V t ω)
      (hV_meas t).neg.aemeasurable hneg_mem
    have hint_neg : P[fun ω ↦ -V t ω] = -μ_V := by
      change ∫ ω, -V t ω ∂P = -μ_V
      rw [integral_neg, hV_int_eq t]
    rw [hint_neg] at hsg
    exact hsg.congr (Eventually.of_forall fun ω ↦ by ring)
  have hindep_W : iIndepFun (fun t ω ↦ μ_V - V t ω) P :=
    hindep.comp (fun _ x ↦ μ_V - V_fn x) fun _ ↦ measurable_const.sub hV_fn_meas
  obtain ⟨n₀, hn₀1, hn₀_bdd⟩ := oracle_threshold_linear_bound hα hμ_pos
  set r : ℝ := Real.exp (-μ_V ^ 2 / (8 * (c_sg : ℝ)))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hμ_pos)) (by positivity)
  have htail (n : ℕ) (hn : n₀ ≤ n) :
      P {ω | (n : WithTop ℕ) < ktOracleStoppingTimeRight X T m lam α ω} ≤
        (ENNReal.ofReal r) ^ n := by
    have hn1 : 1 ≤ n := hn₀1.trans hn
    have hsub : {ω | (n : WithTop ℕ) < ktOracleStoppingTimeRight X T m lam α ω} ⊆
        {ω | n * (μ_V / 2) ≤ ∑ t ∈ Finset.range n, (μ_V - V t ω)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, ← not_le, ktOracleStoppingTimeRight_le_iff] at hω
      push Not at hω
      have hlt : ∑ t ∈ Finset.range n, V t ω < Real.log (2 * Real.sqrt n / α) := hω n hn1 le_rfl
      have hle_mu := hlt.le.trans (hn₀_bdd n hn)
      rw [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      linarith
    have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep_W (c := c_sg)
      (n := n) (fun i _ ↦ hsubG i) (by positivity : 0 ≤ (n : ℝ) * (μ_V / 2))
    have hexp_eq : Real.exp (-((n : ℝ) * (μ_V / 2)) ^ 2 / (2 * n * (c_sg : ℝ))) = r ^ n := by
      have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hc_sg_pos.ne']
      ring
    rw [hexp_eq] at hhoeff
    have hreal_le : P.real {ω | (n : WithTop ℕ) < ktOracleStoppingTimeRight X T m lam α ω} ≤
        r ^ n :=
      (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff
    calc P {ω | (n : WithTop ℕ) < ktOracleStoppingTimeRight X T m lam α ω}
        = ENNReal.ofReal
            (P.real {ω | (n : WithTop ℕ) < ktOracleStoppingTimeRight X T m lam α ω}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ ≤ ENNReal.ofReal (r ^ n) := ENNReal.ofReal_le_ofReal hreal_le
      _ = (ENNReal.ofReal r) ^ n := ENNReal.ofReal_pow hr_nonneg n
  rw [lintegral_toENNReal_eq_tsum_measure_gt P
    (measurable_ktOracleStoppingTimeRight hX_meas T m lam α)]
  let f : ℕ → ℝ≥0∞ := fun n ↦ P {ω | (n : WithTop ℕ) < ktOracleStoppingTimeRight X T m lam α ω}
  have hsplit : ∑' n : ℕ, f n = (∑ n ∈ Finset.range n₀, f n) + ∑' k : ℕ, f (k + n₀) :=
    ((CompleteLattice.summable : Summable (fun k ↦ f (k + n₀))).sum_add_tsum_nat_add').symm
  have hfin1 : ∑ n ∈ Finset.range n₀, f n < ⊤ :=
    ENNReal.sum_lt_top.mpr fun n _ ↦ measure_lt_top P _
  have htsum_geom : ∑' k : ℕ, (ENNReal.ofReal r) ^ k < ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top, tsub_pos_iff_lt, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt1
  have hfin2 : ∑' k : ℕ, f (k + n₀) < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) htsum_geom
    calc f (k + n₀)
        ≤ (ENNReal.ofReal r) ^ (k + n₀) := htail (k + n₀) (Nat.le_add_left n₀ k)
      _ = (ENNReal.ofReal r) ^ n₀ * (ENNReal.ofReal r) ^ k := by rw [add_comm, pow_add]
      _ ≤ 1 * (ENNReal.ofReal r) ^ k :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr hr_lt1.le)) bot_le
      _ = (ENNReal.ofReal r) ^ k := one_mul _
  have htot : ∑' n : ℕ, f n < ⊤ := by
    rw [hsplit]
    exact ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩
  exact htot.ne

/-- **Oracle stopping-time expectation bound at fixed `lam`**: for i.i.d. `[0, 1]`-valued
post-change observations with law `p₁` (`klDualObj p₁ m lam > 0`),
`E[ktOracleStoppingTimeRight] ≤`
`(2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m)) / μ_V`. -/
theorem toReal_lintegral_ktOracleStoppingTimeRight_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {p₁ : Measure ℝ} [IsProbabilityMeasure p₁] {T : ℕ}
    (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    {m lam α : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)))
    (hα0 : 0 < α) (hα1 : α < 1) (hμ_pos : 0 < klDualObj p₁ m lam) :
    (∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P).toReal ≤
      (2 * Real.log (2 / α) + Real.log (1 / klDualObj p₁ m lam) +
        2 * Real.log (1 + lam * m)) / klDualObj p₁ m lam := by
  let V_fn : ℝ → ℝ := fun x ↦ Real.log (1 + lam * (m - x))
  let V : ℕ → Ω → ℝ := fun t ω ↦ V_fn (X (T + t) ω)
  have hV_fn_meas : Measurable V_fn := by dsimp [V_fn]; fun_prop
  have hV_meas (t : ℕ) : Measurable (V t) := hV_fn_meas.comp (hX_meas (T + t))
  set μ_V := klDualObj p₁ m lam
  have h1m : 0 < 1 - m := sub_pos.mpr hm.2
  have hlo_pos : 0 < 1 - lam * (1 - m) := by
    have hlt : lam * (1 - m) < 1 := (lt_div_iff₀ h1m).mp hlam.2
    linarith
  set c_lo := Real.log (1 - lam * (1 - m))
  set c_hi := Real.log (1 + lam * m)
  have hV_Icc (t : ℕ) : ∀ᵐ ω ∂P, V t ω ∈ Set.Icc c_lo c_hi := by
    filter_upwards [hX_mem (T + t)] with ω hω
    have h1 : 1 - lam * (1 - m) ≤ 1 + lam * (m - X (T + t) ω) := by
      nlinarith [hlam.1, hω.2]
    have h2 : 1 + lam * (m - X (T + t) ω) ≤ 1 + lam * m := by
      nlinarith [hlam.1, hω.1]
    exact ⟨Real.log_le_log hlo_pos h1, Real.log_le_log (lt_of_lt_of_le hlo_pos h1) h2⟩
  have hV0_int : Integrable (V 0) P :=
    Integrable.of_mem_Icc c_lo c_hi (hV_meas 0).aemeasurable (hV_Icc 0)
  have hV_ident (t : ℕ) : IdentDistrib (V t) (V 0) P P :=
    { aemeasurable_fst := (hV_meas t).aemeasurable
      aemeasurable_snd := (hV_meas 0).aemeasurable
      map_eq := by
        change Measure.map (V_fn ∘ fun ω ↦ X (T + t) ω) P =
          Measure.map (V_fn ∘ fun ω ↦ X (T + 0) ω) P
        rw [← Measure.map_map hV_fn_meas (hX_meas (T + t)),
          ← Measure.map_map hV_fn_meas (hX_meas (T + 0)), hlaw t, hlaw 0] }
  have hV_indep : iIndepFun V P := hindep.comp (fun _ ↦ V_fn) fun _ ↦ hV_fn_meas
  have hV0_mean : ∫ ω, V 0 ω ∂P = μ_V := by
    have hp1_Icc : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hlaw 0]
      exact (ae_map_iff (hX_meas (T + 0)).aemeasurable measurableSet_Icc).mpr (hX_mem (T + 0))
    have hV_int_p1 : Integrable V_fn p₁ := by
      refine Integrable.of_mem_Icc c_lo c_hi hV_fn_meas.aemeasurable ?_
      filter_upwards [hp1_Icc] with x hx
      have h1 : 1 - lam * (1 - m) ≤ 1 + lam * (m - x) := by nlinarith [hlam.1, hx.2]
      have h2 : 1 + lam * (m - x) ≤ 1 + lam * m := by nlinarith [hlam.1, hx.1]
      exact ⟨Real.log_le_log hlo_pos h1, Real.log_le_log (lt_of_lt_of_le hlo_pos h1) h2⟩
    have h1 : ∫ ω, V_fn (X (T + 0) ω) ∂P =
        ∫ x, V_fn x ∂(Measure.map (fun ω ↦ X (T + 0) ω) P) :=
      (integral_map (hX_meas (T + 0)).aemeasurable (hlaw 0 ▸ hV_int_p1.aestronglyMeasurable)).symm
    rw [show V 0 = fun ω ↦ V_fn (X (T + 0) ω) from rfl, h1, hlaw 0, ← klDualObj_def]
  let ρ := ktOracleStoppingTimeRight X T m lam α
  let ℱ_V := prefixFiltration V hV_meas
  have hρ_stop : IsStoppingTime ℱ_V ρ := by
    intro n
    have heq : {ω | ρ ω ≤ WithTop.some n} =
        ⋃ k ∈ Set.Icc 1 n, {ω | Real.log (2 * Real.sqrt k / α) ≤ partialSumProcess V k ω} := by
      ext ω
      change ρ ω ≤ (n : WithTop ℕ) ↔ _
      rw [ktOracleStoppingTimeRight_le_iff]
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop,
        partialSumProcess_def, V, V_fn]
      exact ⟨fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hk⟩,
        fun ⟨k, ⟨hk1, hkn⟩, hk⟩ ↦ ⟨k, hk1, hkn, hk⟩⟩
    rw [heq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun k hk ↦ ℱ_V.mono hk.2 _ ?_
    have hSk := stronglyAdapted_partialSumProcess (M := ℝ)
      (fun j ↦ (measurable_prefixFiltration_succ V hV_meas j).stronglyMeasurable) k
    let _ : MeasurableSpace Ω := ℱ_V k
    exact measurableSet_le measurable_const hSk.measurable
  have hρ_fin : ∫⁻ ω, ENat.toENNReal (ρ ω) ∂P ≠ ⊤ :=
    lintegral_ktOracleStoppingTimeRight_ne_top hX_meas hX_mem hindep hlaw hm hlam hα0 hμ_pos
  have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hV_meas hV_indep hV_ident
    hV0_int hρ_stop hρ_fin
  rw [hV0_mean] at hwald
  set E : ℝ := (∫⁻ ω, ENat.toENNReal (ρ ω) ∂P).toReal
  have hE_ge1 : 1 ≤ E := by
    have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (ρ ω) ∂P := by
      calc (1 : ℝ≥0∞) = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by simp
        _ ≤ ∫⁻ ω, ENat.toENNReal (ρ ω) ∂P := lintegral_mono fun ω ↦ by
            have hle : ENat.toENNReal (1 : ℕ∞) ≤ ENat.toENNReal (ρ ω) :=
              ENat.toENNReal_mono (one_le_ktOracleStoppingTimeRight X T m lam α ω)
            simpa using hle
    simpa [E] using ENNReal.toReal_mono hρ_fin h1
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE_ge1
  have hae_fin : ∀ᵐ ω ∂P, ρ ω ≠ ⊤ := hρ_stop.ae_ne_top_of_lintegral_toENNReal_ne_top hρ_fin
  have hae_Icc : ∀ᵐ ω ∂P, ∀ t, V t ω ∈ Set.Icc c_lo c_hi := ae_all_iff.mpr hV_Icc
  have huntop_int : Integrable (fun ω ↦ ((ρ ω).untopA : ℝ)) P := by
    have hm_u : Measurable (fun ω ↦ ((ρ ω).untopA : ℝ)) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ (t.untopA : ℝ))).comp hρ_stop.measurable'
    refine ⟨hm_u.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    have hae_eq :
        (fun ω ↦ ENNReal.ofReal ((ρ ω).untopA : ℝ)) =ᵐ[P] fun ω ↦ ENat.toENNReal (ρ ω) := by
      filter_upwards [hae_fin] with ω hω
      lift ρ ω to ℕ using hω with k
      change ENNReal.ofReal (k : ℝ) = ENat.toENNReal (k : ℕ∞)
      rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    rw [lintegral_congr_ae hae_eq]
    exact lt_top_iff_ne_top.mpr hρ_fin
  have huntop_integral : ∫ ω, ((ρ ω).untopA : ℝ) ∂P = E := by
    have hae_eq :
        (fun ω ↦ ENNReal.ofReal ((ρ ω).untopA : ℝ)) =ᵐ[P] fun ω ↦ ENat.toENNReal (ρ ω) := by
      filter_upwards [hae_fin] with ω hω
      lift ρ ω to ℕ using hω with k
      change ENNReal.ofReal (k : ℝ) = ENat.toENNReal (k : ℕ∞)
      rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      ofReal_integral_eq_lintegral_ofReal huntop_int
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      lintegral_congr_ae hae_eq]
  have hS_int : Integrable (stoppedValue (partialSumProcess V) ρ) P :=
    integrable_stoppedValue_partialSumProcess_of_iIndepFun hV_meas hV_indep hV_ident hV0_int
      hρ_stop hρ_fin
  let B : Ω → ℝ := fun ω ↦ Real.log (2 / α) +
    (1 / 2 : ℝ) * (Real.log E + ((ρ ω).untopA : ℝ) / E - 1) + c_hi
  have hinner_int : Integrable (fun ω ↦ Real.log E + ((ρ ω).untopA : ℝ) / E - 1) P :=
    ((integrable_const _).add (huntop_int.div_const E)).sub (integrable_const _)
  have hmid_int :
      Integrable (fun ω ↦ Real.log (2 / α) + (1 / 2 : ℝ) *
        (Real.log E + ((ρ ω).untopA : ℝ) / E - 1)) P :=
    (integrable_const _).add (hinner_int.const_mul (1 / 2 : ℝ))
  have hB_int : Integrable B P := hmid_int.add (integrable_const _)
  have hover : ∀ᵐ ω ∂P, stoppedValue (partialSumProcess V) ρ ω ≤ B ω := by
    filter_upwards [hae_fin, hae_Icc] with ω hfin hVω
    lift ρ ω to ℕ using hfin with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ one_le_ktOracleStoppingTimeRight X T m lam α ω)
    have hk_eq : (ρ ω).untopA = k := by rw [← hk]; rfl
    rw [stoppedValue_of_eq hk.symm, partialSumProcess_def]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hlog_k_bound : Real.log (k : ℝ) ≤ Real.log E + (k : ℝ) / E - 1 := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hk_pos hE_pos)
      rw [Real.log_div hk_pos.ne' hE_pos.ne'] at hsub
      linarith
    have hlog_step : ∑ t ∈ Finset.range k, V t ω ≤
        Real.log (2 / α) + (1 / 2 : ℝ) * Real.log (k : ℝ) + c_hi := by
      have hlog2α : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
      rcases hk1.eq_or_lt with rfl | hk2
      · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Real.log_one, mul_zero,
          add_zero]
        linarith [(hVω 0).2]
      · set j := k - 1
        have hj1 : 1 ≤ j := by dsimp [j]; omega
        have hj_lt_nat : j < k := by dsimp [j]; omega
        have hj_lt : (j : WithTop ℕ) < ρ ω := by
          rw [← hk]; exact WithTop.coe_lt_coe.mpr hj_lt_nat
        have hj_not : ∑ t ∈ Finset.range j, V t ω < Real.log (2 * Real.sqrt j / α) := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (ktOracleStoppingTimeRight_le_iff.mpr ⟨j, hj1, le_rfl, hge⟩) hj_lt
        have hsqrt_mono : Real.log (2 * Real.sqrt j / α) ≤ Real.log (2 * Real.sqrt k / α) := by
          have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
          exact Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (Nat.cast_le.mpr hj_lt_nat.le)) zero_le_two) hα0.le)
        have hlog_split : Real.log (2 * Real.sqrt k / α) =
            Real.log (2 / α) + (1 / 2 : ℝ) * Real.log (k : ℝ) := by
          rw [show 2 * Real.sqrt k / α = (2 / α) * Real.sqrt k by ring,
            Real.log_mul (by positivity) (Real.sqrt_pos.mpr hk_pos).ne',
            Real.sqrt_eq_rpow, Real.log_rpow hk_pos]
        have hsum_split : ∑ t ∈ Finset.range k, V t ω = (∑ t ∈ Finset.range j, V t ω) + V j ω := by
          rw [show k = j + 1 by dsimp [j]; omega, Finset.sum_range_succ]
        linarith [(hVω j).2]
    dsimp only [B]
    rw [hk_eq]
    linarith
  have hint_le : μ_V * E ≤ Real.log (2 / α) + (1 / 2 : ℝ) * Real.log E + c_hi := by
    have hm_int := integral_mono_ae hS_int hB_int hover
    have hinner_val : ∫ ω, (Real.log E + ((ρ ω).untopA : ℝ) / E - 1) ∂P = Real.log E := by
      have hsum_int : Integrable (fun ω ↦ Real.log E + ((ρ ω).untopA : ℝ) / E) P :=
        (integrable_const _).add (huntop_int.div_const E)
      rw [integral_sub hsum_int (integrable_const _),
        integral_add (integrable_const _) (huntop_int.div_const E),
        integral_div, huntop_integral, div_self hE_pos.ne']
      simp
    have hB_val : ∫ ω, B ω ∂P = Real.log (2 / α) + (1 / 2 : ℝ) * Real.log E + c_hi := by
      dsimp only [B]
      rw [integral_add hmid_int (integrable_const _),
        integral_add (integrable_const _) (hinner_int.const_mul (1 / 2 : ℝ)),
        integral_const_mul, hinner_val]
      simp
    linarith
  have hlog_E : Real.log E ≤ Real.log (1 / μ_V) + μ_V * E - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hμ_pos hE_pos)
    rw [show Real.log (μ_V * E) = Real.log E - Real.log (1 / μ_V) by
      rw [Real.log_mul hμ_pos.ne' hE_pos.ne', one_div, Real.log_inv]; ring] at h1
    linarith
  have hhalf_E : (μ_V / 2) * E ≤ Real.log (2 / α) + (1 / 2 : ℝ) * Real.log (1 / μ_V) + c_hi := by
    linarith
  rw [le_div_iff₀ hμ_pos]
  linarith

/-- **Right-sided `klInfGe` bound for `ktSingleTestTime`**: for i.i.d. `[0, 1]`-valued
post-change observations with law `p₁` (`∫ x, x ∂p₁ < m < 1`) and `Θ₀ ⊆ [m, 1]`,
let `K := (klInfGe p₁ m).toReal`. Then `0 < K`, `∫⁻ ... ≠ ⊤`, and
`(∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P).toReal ≤`
`(4 * Real.log (2 / α) + 2 * Real.log (2 / K) + 4 * Real.log (1 / (1 - m))) / K`. -/
theorem toReal_lintegral_ktSingleTestTime_le_klInfGe {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {p₁ : Measure ℝ} [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    {m α : ℝ} (hμm : ∫ x, x ∂p₁ < m) (hm1 : m < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {Θ₀ : Set ℝ} (hΘ₀ : Θ₀ ⊆ Set.Icc m 1) :
    let K := (klInfGe p₁ m).toReal
    0 < K ∧
      ∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P).toReal ≤
        (4 * Real.log (2 / α) + 2 * Real.log (2 / K) + 4 * Real.log (1 / (1 - m))) / K := by
  intro K
  have hK_eq : K = klDualSup p₁ m := toReal_klInfGe_eq_klDualSup hp₁ hμm hm1
  have hK_pos : 0 < K := hK_eq ▸ klDualSup_pos_of_integral_lt hp₁ hμm hm1
  have hm0 : 0 < m := by
    have hp₁_nn : 0 ≤ ∫ x, x ∂p₁ := integral_nonneg_of_ae (hp₁.mono fun _ hx ↦ hx.1)
    linarith
  have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm0, hm1⟩
  obtain ⟨lam, hlam_Ioo, hlam_gt⟩ := exists_mem_Ioo_klDualObj_gt hp₁ hμm hm1 (half_pos hK_pos)
  set μ_V := klDualObj p₁ m lam
  have hμ_ge : K / 2 < μ_V := by linarith
  have hμ_pos : 0 < μ_V := lt_trans (half_pos hK_pos) hμ_ge
  have hae_all : ∀ᵐ ω ∂P, ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun t ↦ hX_mem (T + t)
  have hdom_ae : ∀ᵐ ω ∂P, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ≤
      ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) := by
    filter_upwards [hae_all] with ω hω
    exact ENat.toENNReal_mono
      (ktSingleTestTime_le_ktOracleStoppingTimeRight hα0 hm_Ioo hlam_Ioo hΘ₀ hω)
  have hlint_le : ∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P ≤
      ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P :=
    lintegral_mono_ae hdom_ae
  have hρ_fin := lintegral_ktOracleStoppingTimeRight_ne_top hX_meas hX_mem hindep hlaw
    hm_Ioo hlam_Ioo hα0 hμ_pos
  have hS_fin : ∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P ≠ ⊤ :=
    (hlint_le.trans_lt (lt_top_iff_ne_top.mpr hρ_fin)).ne
  have hρ_toReal := toReal_lintegral_ktOracleStoppingTimeRight_le hX_meas hX_mem hindep hlaw
    hm_Ioo hlam_Ioo hα0 hα1 hμ_pos
  have hlog_inv : Real.log (1 / μ_V) ≤ Real.log (2 / K) := by
    refine Real.log_le_log (one_div_pos.mpr hμ_pos) ?_
    rw [div_le_div_iff₀ hμ_pos hK_pos]
    linarith
  have hlog_m : Real.log (1 + lam * m) ≤ Real.log (1 / (1 - m)) := by
    have h1m : 0 < 1 - m := sub_pos.mpr hm1
    have h1 : 1 + lam * m ≤ 1 / (1 - m) := by
      have hlt : lam * (1 - m) < 1 := (lt_div_iff₀ h1m).mp hlam_Ioo.2
      rw [le_div_iff₀ h1m]
      nlinarith [hlam_Ioo.1, hm1]
    have hpos_lhs : 0 < 1 + lam * m := by nlinarith [hlam_Ioo.1, hm0]
    exact Real.log_le_log hpos_lhs h1
  have hS_ge0 : 0 ≤ (∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P).toReal :=
    ENNReal.toReal_nonneg
  have hnum_nn : 0 ≤ 2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m) := by
    have : 0 ≤ (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m)) / μ_V :=
      hS_ge0.trans hρ_toReal
    exact nonneg_of_mul_nonneg_left this (inv_pos.mpr hμ_pos)
  have hS_toReal : (∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P).toReal ≤
      (∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P).toReal :=
    ENNReal.toReal_mono hρ_fin hlint_le
  have hfinal : (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m)) / μ_V ≤
      (4 * Real.log (2 / α) + 2 * Real.log (2 / K) + 4 * Real.log (1 / (1 - m))) / K := by
    calc (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m)) / μ_V
        ≤ (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m)) / (K / 2) :=
          div_le_div_of_nonneg_left hnum_nn (half_pos hK_pos) hμ_ge.le
      _ = (4 * Real.log (2 / α) + 2 * Real.log (1 / μ_V) + 4 * Real.log (1 + lam * m)) / K := by
          ring
      _ ≤ (4 * Real.log (2 / α) + 2 * Real.log (2 / K) + 4 * Real.log (1 / (1 - m))) / K :=
          div_le_div_of_nonneg_right (by linarith) hK_pos.le
  exact ⟨hK_pos, hS_fin, hS_toReal.trans (hρ_toReal.trans hfinal)⟩

/-- **Left-sided `klInfLe` bound for `ktSingleTestTime`**: for i.i.d. `[0, 1]`-valued
post-change observations with law `p₁` (`0 < m < ∫ x, x ∂p₁`) and `Θ₀ ⊆ [0, m]`,
let `K := (klInfLe p₁ m).toReal`. Then `0 < K`, `∫⁻ ... ≠ ⊤`, and
`(∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P).toReal ≤`
`(4 * Real.log (2 / α) + 2 * Real.log (2 / K) + 4 * Real.log (1 / m)) / K`. -/
theorem toReal_lintegral_ktSingleTestTime_le_klInfLe {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {p₁ : Measure ℝ} [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    {m α : ℝ} (hm0 : 0 < m) (hmμ : m < ∫ x, x ∂p₁) (hα0 : 0 < α) (hα1 : α < 1)
    {Θ₀ : Set ℝ} (hΘ₀ : Θ₀ ⊆ Set.Icc 0 m) :
    let K := (klInfLe p₁ m).toReal
    0 < K ∧
      ∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P).toReal ≤
        (4 * Real.log (2 / α) + 2 * Real.log (2 / K) + 4 * Real.log (1 / m)) / K := by
  let X' : ℕ → Ω → ℝ := fun t ω ↦ 1 - X t ω
  let p₁' : Measure ℝ := p₁.map (fun x : ℝ ↦ 1 - x)
  obtain ⟨hp₁'_prob, hp₁'_Icc, hmean_eq⟩ := reflectMeasure_Icc_props hp₁
  obtain ⟨hX'_meas, hX'_mem, hindep', hlaw'⟩ :=
    reflectStream_iid_props hX_meas hX_mem hindep hlaw
  have hmean' : ∫ x, x ∂p₁' < 1 - m := by rw [hmean_eq]; linarith
  have hm'_lt1 : 1 - m < 1 := by linarith
  let Θ₀' : Set ℝ := (fun θ ↦ 1 - θ) '' Θ₀
  have hΘ₀' : Θ₀' ⊆ Set.Icc (1 - m) 1 := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ_mem := hΘ₀ hθ
    exact ⟨by linarith [hθ_mem.2], by linarith [hθ_mem.1]⟩
  have hres := toReal_lintegral_ktSingleTestTime_le_klInfGe hX'_meas hX'_mem hp₁'_Icc hindep' hlaw'
    hmean' hm'_lt1 hα0 hα1 hΘ₀'
  have hK_eq : klInfGe p₁' (1 - m) = klInfLe p₁ m := (klInfLe_eq_klInfGe_map_one_sub p₁ m).symm
  have hS_eq : ∫⁻ ω, ENat.toENNReal (ktSingleTestTime X' α T Θ₀' ω) ∂P =
      ∫⁻ ω, ENat.toENNReal (ktSingleTestTime X α T Θ₀ ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun t ↦ hX_mem (T + t)] with ω hω
    rw [ktSingleTestTime_one_sub hω]
  rw [hK_eq, hS_eq, show 1 - (1 - m) = m by ring] at hres
  exact hres

/-- Expected boundary hitting time `ktBoundaryOneTime` at `{1}` when `∫ x, x ∂p₁ < 1`. -/
theorem lintegral_ktBoundaryOneTime_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    [IsProbabilityMeasure p₁] {T : ℕ}
    (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) (hθ₁ : ∫ x, x ∂p₁ < 1) :
    p₁.real {1} < 1 ∧
      ∫⁻ ω, ENat.toENNReal (ktBoundaryOneTime X T ω) ∂P ≤
        ENNReal.ofReal (1 / (1 - p₁.real {1})) := by
  have hq1_lt : p₁.real {1} < 1 := by
    by_contra hge
    push Not at hge
    have heq1 : p₁ {1} = 1 := by
      have hreal1 : p₁.real {1} = 1 := le_antisymm measureReal_le_one hge
      rw [← ENNReal.ofReal_one]
      nth_rw 2 [← hreal1]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top p₁ _)]
    have hae1 : ∀ᵐ x ∂p₁, x = 1 := by
      have hc : p₁ ({1}ᶜ) = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton 1)).mpr heq1
      exact ae_iff.mpr (by simpa [Set.compl_def] using hc)
    have hmean1 : ∫ x, x ∂p₁ = 1 := by rw [integral_congr_ae hae1]; simp
    linarith
  have h1q_pos : 0 < 1 - p₁.real {1} := sub_pos.mpr hq1_lt
  have hmeas_b : Measurable (ktBoundaryOneTime X T) := measurable_ktBoundaryOneTime hX_meas T
  have htail (k : ℕ) :
      P {ω | (k : WithTop ℕ) < ktBoundaryOneTime X T ω} ≤ (p₁ {1}) ^ k := by
    cases k with
    | zero => simp [prob_le_one]
    | succ j =>
      set k := j + 1
      have hsub : {ω | (k : WithTop ℕ) < ktBoundaryOneTime X T ω} ⊆
          (⋂ t ∈ Finset.range k, (fun ω ↦ X (T + t) ω) ⁻¹' {1}) ∪
            {ω | ¬ ∀ t < k, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1} := by
        intro ω hω
        by_cases hIcc : ∀ t < k, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1
        · left
          rw [Set.mem_ofPred_eq, ← not_le, ktBoundaryOneTime_le_iff] at hω
          push Not at hω
          simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
          intro t ht
          have hge1 : 1 ≤ X (T + t) ω := hω k (Nat.succ_pos j) le_rfl t ht
          exact le_antisymm (hIcc t ht).2 hge1
        · exact Or.inr hIcc
      have hae_fin : ∀ᵐ ω ∂P, ∀ t < k, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
        (ae_all_iff.mpr fun t ↦ hX_mem (T + t)).mono fun _ h t _ ↦ h t
      have hinter_eq : P (⋂ t ∈ Finset.range k, (fun ω ↦ X (T + t) ω) ⁻¹' {1}) = (p₁ {1}) ^ k := by
        rw [hindep.measure_inter_preimage_eq_mul (Finset.range k)
          (fun _ _ ↦ measurableSet_singleton 1)]
        have hfac (t : ℕ) : P ((fun ω ↦ X (T + t) ω) ⁻¹' {1}) = p₁ {1} := by
          rw [← hlaw t, Measure.map_apply (hX_meas (T + t)) (measurableSet_singleton 1)]
        simp_rw [hfac, Finset.prod_const, Finset.card_range]
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hinter_eq, show P {ω | ¬ ∀ t < k, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1} = 0 from
        ae_iff.mp hae_fin, add_zero]
  refine ⟨hq1_lt, ?_⟩
  rw [lintegral_toENNReal_eq_tsum_measure_gt P hmeas_b]
  refine (tsum_le_tsum htail).trans ?_
  rw [ENNReal.tsum_geometric]
  have hp1_eq : p₁ {1} = ENNReal.ofReal (p₁.real {1}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top p₁ _)]
  rw [hp1_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ measureReal_nonneg,
    ← ENNReal.ofReal_inv_of_pos h1q_pos, one_div]

/-- Expected boundary hitting time `ktBoundaryZeroTime` at `{0}` when `0 < ∫ x, x ∂p₁`. -/
theorem lintegral_ktBoundaryZeroTime_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) (hθ₁ : 0 < ∫ x, x ∂p₁) :
    p₁.real {0} < 1 ∧
      ∫⁻ ω, ENat.toENNReal (ktBoundaryZeroTime X T ω) ∂P ≤
        ENNReal.ofReal (1 / (1 - p₁.real {0})) := by
  let p₁' : Measure ℝ := p₁.map (fun x : ℝ ↦ 1 - x)
  obtain ⟨hp₁'_prob, _, hmean_eq⟩ := reflectMeasure_Icc_props hp₁
  obtain ⟨hX'_meas, hX'_mem, hindep', hlaw'⟩ :=
    reflectStream_iid_props hX_meas hX_mem hindep hlaw
  have hmean' : ∫ x, x ∂p₁' < 1 := by rw [hmean_eq]; linarith
  have hres := lintegral_ktBoundaryOneTime_le hX'_meas hX'_mem hindep' hlaw' hmean'
  have hprob : p₁'.real {1} = p₁.real {0} := by
    have h1sub : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
    rw [measureReal_def, measureReal_def, Measure.map_apply h1sub (measurableSet_singleton 1)]
    congr 2; ext x; simp
  rwa [hprob] at hres

end OracleExpectation

end Papers.arxiv_2309_09111
