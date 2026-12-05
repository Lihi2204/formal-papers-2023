module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Chmara, "Generalized version of
   the Lions-type lemma", arXiv:2301.04389, https://arxiv.org/abs/2301.04389. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04389.LevelEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sharp Repaired Lions-Type Theorems and Non-Vacuity Witness

Complete proofs of the sharp repaired forms of Magdalena Chmara's generalized Lions-type lemma
(`arXiv:2301.04389`, Theorem `thm:lions`), together with a bounded-support corollary and a
non-vacuous intended-domain witness on `ℝ^1`.

## Main declarations

- `lions_lemma_of_tight`: sharp repair under `HasAnnulusBounds` and intermediate-level tightness
  `IsMidLevelTight`.
- `lions_lemma_of_continuous_tight`: specialization to continuous `\Phi_1, \Psi`.
- `lions_lemma_of_bounded_support`: specialization to sequences supported on a fixed ball.
- `lions_lemma_of_local_poincare`: sharp repair on unbounded `ℝ^N` without spatial tightness
  under `HasLocalBallInterpolation` via bounded-overlap lattice coverings.
- `lions_lemma_repaired`: unified main theorem covering both concentration regimes.
- `lions_lemma_nonvacuous_witness`: joint satisfiability witness on `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

- `GenVerLioLe.tex`, Theorem `thm:lions` (lines 243–335).
-/

public section

namespace Papers.arxiv_2301_04389

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

section MainResults

variable {N n : ℕ}

/-- Sharp repair of Theorem `thm:lions` (`GenVerLioLe.tex`, lines 243–335) under annulus bounds
`HasAnnulusBounds` and intermediate-level tightness `IsMidLevelTight`. -/
theorem lions_lemma_of_tight
    {Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hu : ∀ k, Measurable (u k))
    (hΦ₁_zero : IsVanishingOnlyAtZero Φ₁)
    (hΦ₂_zero : IsVanishingOnlyAtZero Φ₂)
    (hΨ_zero : IsVanishingOnlyAtZero Ψ)
    (hann : HasAnnulusBounds Φ₁ Ψ)
    (hsub0 : IsSubcriticalAtZero Φ₁ Ψ)
    (hsubInf : IsSubcriticalAtInfty Φ₂ Ψ)
    (hΦ₁_int : ∀ k, Integrable (fun x ↦ Φ₁ (u k x)))
    (hΦ₂_int : ∀ k, Integrable (fun x ↦ Φ₂ (u k x)))
    (hΨ_int : ∀ k, Integrable (fun x ↦ Ψ (u k x)))
    (hΦ₁_bound : ∃ M₁ : ℝ, ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁)
    (hΦ₂_bound : ∃ M₂ : ℝ, ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂)
    (hr : 0 < r)
    (hvan : IsLocallyVanishing Φ₁ u r)
    (htight : IsMidLevelTight u) :
    Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁₀, hM₁₀⟩ := hΦ₁_bound
  obtain ⟨M₂₀, hM₂₀⟩ := hΦ₂_bound
  let M₁ : ℝ := max M₁₀ 0
  let M₂ : ℝ := max M₂₀ 0
  have hM₁ : 0 ≤ M₁ := le_max_right M₁₀ 0
  have hM₂ : 0 ≤ M₂ := le_max_right M₂₀ 0
  have hΦ₁_b : ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁ := fun k ↦ (hM₁₀ k).trans (le_max_left M₁₀ 0)
  have hΦ₂_b : ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂ := fun k ↦ (hM₂₀ k).trans (le_max_left M₂₀ 0)
  obtain ⟨δ, hδ, hsmall⟩ := integral_smallLevelSet_le hu hsub0 hΦ₁_zero
    hΨ_zero.apply_zero hΨ_zero.nonneg hM₁ hΦ₁_int hΨ_int hΦ₁_b hε
  obtain ⟨T₀, hT₀, hlarge₀⟩ := integral_largeLevelSet_le hu hsubInf hΦ₂_zero
    hM₂ hΦ₂_int hΨ_int hΦ₂_b hε
  let T : ℝ := max T₀ (δ + 1)
  have hδT : δ < T := lt_of_lt_of_le (by linarith) (le_max_right T₀ (δ + 1))
  have hlarge : ∀ k : ℕ, ∫ x in largeLevelSet (u k) T, Ψ (u k x) ≤ ε / 3 := by
    intro k
    have hsub : largeLevelSet (u k) T ⊆ largeLevelSet (u k) T₀ := by
      intro x hx
      rw [mem_largeLevelSet] at hx ⊢
      exact (le_max_left T₀ (δ + 1)).trans hx
    have hmono :
        ∫ x in largeLevelSet (u k) T, Ψ (u k x) ≤
          ∫ x in largeLevelSet (u k) T₀, Ψ (u k x) :=
      setIntegral_mono_set (hΨ_int k).integrableOn
        (Eventually.of_forall fun x ↦ hΨ_zero.nonneg (u k x))
        (Eventually.of_forall hsub)
    exact hmono.trans (hlarge₀ k)
  have hann' := hann
  rw [hasAnnulusBounds_def] at hann'
  obtain ⟨⟨c, hc, hc_ann⟩, ⟨C, hC, hC_ann⟩⟩ := hann' hδ hδT.le
  let η : ℝ := ε / (6 * (C + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  rw [isMidLevelTight_def] at htight
  obtain ⟨R, hR, htail⟩ := htight hδ hδT hη
  obtain ⟨s, hs_cov⟩ := exists_finite_ball_cover_closedBall (N := N) R hr
  let η_ball : ℝ := ε / (6 * (C + 1) * ((s.card : ℝ) + 1))
  have hη_ball : 0 < η_ball := div_pos hε (by positivity)
  have hball_lim := tendsto_sup_ball_measureReal_midLevelSet hu hΦ₁_zero.nonneg
    hΦ₁_int hann hvan hδ hδT
  rw [Metric.tendsto_atTop] at hball_lim
  obtain ⟨k₀, hk₀⟩ := hball_lim η_ball hη_ball
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hsup_lt :
      (⨆ y : EuclideanSpace ℝ (Fin N),
        volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r)) < η_ball := by
    have hdist := hk₀ k hk
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hbdd_ball : BddAbove (range fun y : EuclideanSpace ℝ (Fin N) ↦
      volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r)) := by
    refine ⟨c⁻¹ * ∫ x, Φ₁ (u k x), ?_⟩
    rintro _ ⟨y, rfl⟩
    have hmeas : MeasurableSet (midLevelSet (u k) δ T ∩ Metric.ball y r) :=
      (measurableSet_midLevelSet (hu k) δ T).inter Metric.isOpen_ball.measurableSet
    have h1 := (measureReal_subset_midLevelSet_le hΦ₁_zero.nonneg (hΦ₁_int k) hc hc_ann
      hmeas inter_subset_left).2
    have h2 : ∫ x in midLevelSet (u k) δ T ∩ Metric.ball y r, Φ₁ (u k x) ≤
        ∫ x, Φ₁ (u k x) :=
      setIntegral_le_integral (hΦ₁_int k) (Eventually.of_forall fun x ↦ hΦ₁_zero.nonneg (u k x))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le))
  have hcov_sub :
      midLevelSet (u k) δ T ⊆
        (midLevelSet (u k) δ T \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) ∪
          ⋃ y ∈ s, (midLevelSet (u k) δ T ∩ Metric.ball y r) := by
    intro x hx
    by_cases hxR : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · have hx_cl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
        Metric.ball_subset_closedBall hxR
      obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs_cov hx_cl)
      exact Or.inr (mem_iUnion₂.mpr ⟨y, hys, hx, hxy⟩)
    · exact Or.inl ⟨hx, hxR⟩
  have hfin_pieces :
      ∀ y ∈ s, volume (midLevelSet (u k) δ T ∩ Metric.ball y r) < ⊤ := by
    intro y _
    have hmeas : MeasurableSet (midLevelSet (u k) δ T ∩ Metric.ball y r) :=
      (measurableSet_midLevelSet (hu k) δ T).inter Metric.isOpen_ball.measurableSet
    exact (measureReal_subset_midLevelSet_le hΦ₁_zero.nonneg (hΦ₁_int k) hc hc_ann
      hmeas inter_subset_left).1
  have hfin_union :
      volume (⋃ y ∈ s, (midLevelSet (u k) δ T ∩ Metric.ball y r)) ≠ ⊤ :=
    (measure_biUnion_lt_top s.finite_toSet hfin_pieces).ne
  have hmeas_union :
      volume.real (⋃ y ∈ s, (midLevelSet (u k) δ T ∩ Metric.ball y r)) ≤
        ∑ y ∈ s, volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r) :=
    measureReal_biUnion_finset_le s _
  have hB_meas :
      volume.real (midLevelSet (u k) δ T) ≤
        volume.real (midLevelSet (u k) δ T \ Metric.ball 0 R) +
          ∑ y ∈ s, volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r) := by
    have h1 :
        volume.real (midLevelSet (u k) δ T) ≤
          volume.real ((midLevelSet (u k) δ T \ Metric.ball 0 R) ∪
            ⋃ y ∈ s, (midLevelSet (u k) δ T ∩ Metric.ball y r)) := by
      refine measureReal_mono hcov_sub
        (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_, hfin_union⟩) (measure_union_le _ _))
      exact (measureReal_subset_midLevelSet_le hΦ₁_zero.nonneg (hΦ₁_int k) hc hc_ann
        ((measurableSet_midLevelSet (hu k) δ T).diff Metric.isOpen_ball.measurableSet)
        Set.sdiff_subset).1.ne
    have h2 :
        volume.real ((midLevelSet (u k) δ T \ Metric.ball 0 R) ∪
          ⋃ y ∈ s, (midLevelSet (u k) δ T ∩ Metric.ball y r)) ≤
          volume.real (midLevelSet (u k) δ T \ Metric.ball 0 R) +
            volume.real (⋃ y ∈ s, (midLevelSet (u k) δ T ∩ Metric.ball y r)) :=
      measureReal_union_le _ _
    linarith
  have hsum_balls :
      ∑ y ∈ s, volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r) ≤ (s.card : ℝ) * η_ball := by
    calc
      ∑ y ∈ s, volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r)
          ≤ ∑ _y ∈ s, η_ball := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact ((le_ciSup hbdd_ball y).trans hsup_lt.le)
      _ = (s.card : ℝ) * η_ball := by simp
  have hB_bound : volume.real (midLevelSet (u k) δ T) < ε / (3 * (C + 1)) := by
    have h1 : (s.card : ℝ) * η_ball ≤ ε / (6 * (C + 1)) := by
      dsimp [η_ball]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : ε / (6 * (C + 1)) + ε / (6 * (C + 1)) = ε / (3 * (C + 1)) := by
      field_simp
      ring
    calc
      volume.real (midLevelSet (u k) δ T)
          ≤ volume.real (midLevelSet (u k) δ T \ Metric.ball 0 R) +
              ∑ y ∈ s, volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r) := hB_meas
      _ < ε / (6 * (C + 1)) + (s.card : ℝ) * η_ball :=
            add_lt_add_of_lt_of_le (htail k) hsum_balls
      _ ≤ ε / (6 * (C + 1)) + ε / (6 * (C + 1)) := add_le_add_right h1 _
      _ = ε / (3 * (C + 1)) := h2
  have hmid : ∫ x in midLevelSet (u k) δ T, Ψ (u k x) < ε / 3 := by
    have h1 := integral_midLevelSet_le (hu k) hΦ₁_zero.nonneg (hΦ₁_int k) (hΨ_int k) hc
      hc_ann hC_ann
    have h2 : C * volume.real (midLevelSet (u k) δ T) < ε / 3 := by
      have hmul : C * volume.real (midLevelSet (u k) δ T) ≤
          (C + 1) * volume.real (midLevelSet (u k) δ T) :=
        mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      have hmul2 : (C + 1) * volume.real (midLevelSet (u k) δ T) <
          (C + 1) * (ε / (3 * (C + 1))) :=
        mul_lt_mul_of_pos_left hB_bound (by positivity)
      have heq : (C + 1) * (ε / (3 * (C + 1))) = ε / 3 := by
        field_simp
      linarith
    exact lt_of_le_of_lt h1 h2
  have hdecomp := integral_eq_add_midLevelSet_add_largeLevelSet (hu k) (hΨ_int k) hδT
  have hnonneg : 0 ≤ ∫ x, Ψ (u k x) := integral_nonneg fun x ↦ hΨ_zero.nonneg (u k x)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith [hsmall k, hmid, hlarge k]

/-- Specialization of `lions_lemma_of_tight` to continuous `\Phi_1, \Psi`. -/
theorem lions_lemma_of_continuous_tight
    {Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hu : ∀ k, Measurable (u k))
    (hΦ₁_cont : Continuous Φ₁) (hΨ_cont : Continuous Ψ)
    (hΦ₁_zero : IsVanishingOnlyAtZero Φ₁)
    (hΦ₂_zero : IsVanishingOnlyAtZero Φ₂)
    (hΨ_zero : IsVanishingOnlyAtZero Ψ)
    (hsub0 : IsSubcriticalAtZero Φ₁ Ψ)
    (hsubInf : IsSubcriticalAtInfty Φ₂ Ψ)
    (hΦ₁_int : ∀ k, Integrable (fun x ↦ Φ₁ (u k x)))
    (hΦ₂_int : ∀ k, Integrable (fun x ↦ Φ₂ (u k x)))
    (hΨ_int : ∀ k, Integrable (fun x ↦ Ψ (u k x)))
    (hΦ₁_bound : ∃ M₁ : ℝ, ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁)
    (hΦ₂_bound : ∃ M₂ : ℝ, ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂)
    (hr : 0 < r)
    (hvan : IsLocallyVanishing Φ₁ u r)
    (htight : IsMidLevelTight u) :
    Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) :=
  lions_lemma_of_tight hu hΦ₁_zero hΦ₂_zero hΨ_zero
    (hasAnnulusBounds_of_continuous hΦ₁_cont hΨ_cont hΦ₁_zero hΨ_zero.nonneg)
    hsub0 hsubInf hΦ₁_int hΦ₂_int hΨ_int hΦ₁_bound hΦ₂_bound hr hvan htight

/-- Corollary for sequences supported inside a fixed ball `B_R(0) \subset ℝ^N`. -/
theorem lions_lemma_of_bounded_support
    {Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {r R₀ : ℝ}
    (hu : ∀ k, Measurable (u k))
    (hΦ₁_zero : IsVanishingOnlyAtZero Φ₁)
    (hΦ₂_zero : IsVanishingOnlyAtZero Φ₂)
    (hΨ_zero : IsVanishingOnlyAtZero Ψ)
    (hann : HasAnnulusBounds Φ₁ Ψ)
    (hsub0 : IsSubcriticalAtZero Φ₁ Ψ)
    (hsubInf : IsSubcriticalAtInfty Φ₂ Ψ)
    (hΦ₁_int : ∀ k, Integrable (fun x ↦ Φ₁ (u k x)))
    (hΦ₂_int : ∀ k, Integrable (fun x ↦ Φ₂ (u k x)))
    (hΨ_int : ∀ k, Integrable (fun x ↦ Ψ (u k x)))
    (hΦ₁_bound : ∃ M₁ : ℝ, ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁)
    (hΦ₂_bound : ∃ M₂ : ℝ, ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂)
    (hr : 0 < r)
    (hvan : IsLocallyVanishing Φ₁ u r)
    (hsupp : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin N)),
      x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀ → u k x = 0) :
    Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) := by
  refine lions_lemma_of_tight hu hΦ₁_zero hΦ₂_zero hΨ_zero hann hsub0 hsubInf
    hΦ₁_int hΦ₂_int hΨ_int hΦ₁_bound hΦ₂_bound hr hvan ?_
  rw [isMidLevelTight_def]
  intro δ T hδ _hδT η hη
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), fun k ↦ ?_⟩
  have hemp :
      midLevelSet (u k) δ T \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (max R₀ 1) = ∅ := by
    ext x
    simp only [Set.mem_sdiff, mem_midLevelSet, mem_empty_iff_false, iff_false, not_and]
    intro hδx hx_not
    have hx_not0 : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀ := by
      intro hx0
      exact hx_not (Metric.ball_subset_ball (le_max_left R₀ 1) hx0)
    rw [hsupp k x hx_not0, norm_zero] at hδx
    linarith [hδx.1]
  rw [hemp, measureReal_empty]
  exact hη

/-- Sharp repair of Theorem `thm:lions` (`GenVerLioLe.tex`, lines 243–335) on unbounded `ℝ^N`
without spatial tightness under `HasLocalBallInterpolation` via the bounded-overlap lattice
covering (`integral_le_tsum_ball_gridCenter`, `tsum_ball_gridCenter_le`). -/
theorem lions_lemma_of_local_poincare
    {Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hΦ₁_zero : IsVanishingOnlyAtZero Φ₁)
    (hΦ₂_zero : IsVanishingOnlyAtZero Φ₂)
    (hΨ_zero : IsVanishingOnlyAtZero Ψ)
    (hΦ₁_int : ∀ k, Integrable (fun x ↦ Φ₁ (u k x)))
    (hΦ₂_int : ∀ k, Integrable (fun x ↦ Φ₂ (u k x)))
    (hΨ_int : ∀ k, Integrable (fun x ↦ Ψ (u k x)))
    (hΦ₁_bound : ∃ M₁ : ℝ, ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁)
    (hΦ₂_bound : ∃ M₂ : ℝ, ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂)
    (hr : 0 < r)
    (hvan : IsLocallyVanishing Φ₁ u r)
    (hinterp : HasLocalBallInterpolation Φ₁ Φ₂ Ψ u r) :
    Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) := by
  obtain ⟨M₁₀, hM₁₀⟩ := hΦ₁_bound
  obtain ⟨M₂₀, hM₂₀⟩ := hΦ₂_bound
  let M₁ : ℝ := max M₁₀ 0
  let M₂ : ℝ := max M₂₀ 0
  have hM₁ : 0 ≤ M₁ := le_max_right M₁₀ 0
  have hM₂ : 0 ≤ M₂ := le_max_right M₂₀ 0
  have hΦ₁_b : ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁ := fun k ↦ (hM₁₀ k).trans (le_max_left M₁₀ 0)
  have hΦ₂_b : ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂ := fun k ↦ (hM₂₀ k).trans (le_max_left M₂₀ 0)
  rw [hasLocalBallInterpolation_def] at hinterp
  obtain ⟨C, hC, θ, hθ, hball⟩ := hinterp
  rw [isLocallyVanishing_def] at hvan
  let S : ℕ → ℝ := fun k ↦
    ⨆ y : EuclideanSpace ℝ (Fin N), ∫ x in Metric.ball y r, Φ₁ (u k x)
  let K : ℝ := (2 * (N : ℝ) + 4) ^ N
  have hK : 0 ≤ K := by positivity
  have hS_nonneg : ∀ k : ℕ, 0 ≤ S k := by
    intro k
    have hbdd : BddAbove (range fun y : EuclideanSpace ℝ (Fin N) ↦
        ∫ x in Metric.ball y r, Φ₁ (u k x)) := by
      refine ⟨∫ x, Φ₁ (u k x), ?_⟩
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral (hΦ₁_int k)
        (Eventually.of_forall fun x ↦ hΦ₁_zero.nonneg (u k x))
    exact le_ciSup_of_le hbdd 0 (integral_nonneg fun x ↦ hΦ₁_zero.nonneg (u k x))
  have hupper : ∀ k : ℕ, ∫ x, Ψ (u k x) ≤ C * (S k) ^ θ * (K * (M₁ + M₂)) := by
    intro k
    have hbdd : BddAbove (range fun y : EuclideanSpace ℝ (Fin N) ↦
        ∫ x in Metric.ball y r, Φ₁ (u k x)) := by
      refine ⟨∫ x, Φ₁ (u k x), ?_⟩
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral (hΦ₁_int k)
        (Eventually.of_forall fun x ↦ hΦ₁_zero.nonneg (u k x))
    have hterm : ∀ z : Fin N → ℤ,
        ∫ x in Metric.ball (gridCenter N r z) r, Ψ (u k x) ≤
          C * (S k) ^ θ *
            ((∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) +
              (∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x))) := by
      intro z
      have h1 := hball k (gridCenter N r z)
      have hleS : ∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x) ≤ S k :=
        le_ciSup hbdd (gridCenter N r z)
      have hpow :
          (∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) ^ θ ≤ (S k) ^ θ :=
        pow_le_pow_left₀ (integral_nonneg fun x ↦ hΦ₁_zero.nonneg (u k x)) hleS θ
      have hsum_nn :
          0 ≤ (∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) +
            (∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x)) :=
        add_nonneg (integral_nonneg fun x ↦ hΦ₁_zero.nonneg (u k x))
          (integral_nonneg fun x ↦ hΦ₂_zero.nonneg (u k x))
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC) hsum_nn)
    have hsumm₁ :=
      summable_integral_ball_gridCenter hr (fun x ↦ hΦ₁_zero.nonneg (u k x)) (hΦ₁_int k)
    have hsumm₂ :=
      summable_integral_ball_gridCenter hr (fun x ↦ hΦ₂_zero.nonneg (u k x)) (hΦ₂_int k)
    have hsumm_rhs :
        Summable fun z : Fin N → ℤ ↦
          C * (S k) ^ θ *
            ((∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) +
              (∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x))) :=
      (hsumm₁.add hsumm₂).mul_left (C * (S k) ^ θ)
    have htsum_le :
        (∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Ψ (u k x)) ≤
          ∑' z : Fin N → ℤ,
            C * (S k) ^ θ *
              ((∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) +
                (∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x))) :=
      Summable.tsum_le_tsum hterm
        (summable_integral_ball_gridCenter hr (fun x ↦ hΨ_zero.nonneg (u k x)) (hΨ_int k))
        hsumm_rhs
    have htsum_eq :
        (∑' z : Fin N → ℤ,
          C * (S k) ^ θ *
            ((∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) +
              (∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x)))) =
          C * (S k) ^ θ *
            ((∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) +
              (∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x))) := by
      rw [tsum_mul_left, Summable.tsum_add hsumm₁ hsumm₂]
    have hK₁ :
        (∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) ≤ K * M₁ :=
      (tsum_ball_gridCenter_le hr (fun x ↦ hΦ₁_zero.nonneg (u k x)) (hΦ₁_int k)).trans
        (mul_le_mul_of_nonneg_left (hΦ₁_b k) hK)
    have hK₂ :
        (∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x)) ≤ K * M₂ :=
      (tsum_ball_gridCenter_le hr (fun x ↦ hΦ₂_zero.nonneg (u k x)) (hΦ₂_int k)).trans
        (mul_le_mul_of_nonneg_left (hΦ₂_b k) hK)
    calc
      ∫ x, Ψ (u k x)
          ≤ ∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Ψ (u k x) :=
            integral_le_tsum_ball_gridCenter hr (fun x ↦ hΨ_zero.nonneg (u k x)) (hΨ_int k)
      _ ≤ C * (S k) ^ θ *
            ((∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Φ₁ (u k x)) +
              (∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, Φ₂ (u k x))) :=
            htsum_le.trans_eq htsum_eq
      _ ≤ C * (S k) ^ θ * (K * M₁ + K * M₂) :=
            mul_le_mul_of_nonneg_left (add_le_add hK₁ hK₂)
              (mul_nonneg hC (pow_nonneg (hS_nonneg k) θ))
      _ = C * (S k) ^ θ * (K * (M₁ + M₂)) := by ring
  have hlim_pow : Tendsto (fun k ↦ (S k) ^ θ) atTop (𝓝 ((0 : ℝ) ^ θ)) :=
    hvan.pow θ
  rw [zero_pow hθ.ne'] at hlim_pow
  have hlim_rhs : Tendsto (fun k ↦ C * (S k) ^ θ * (K * (M₁ + M₂))) atTop (𝓝 0) := by
    simpa using (hlim_pow.const_mul C).mul_const (K * (M₁ + M₂))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun k ↦ integral_nonneg fun x ↦ hΨ_zero.nonneg (u k x)) hupper

/-- Unified sharp repair of Theorem `thm:lions` (`GenVerLioLe.tex`, lines 243–335) covering both
spatially tight sequences (`IsMidLevelTight`) and unbounded sequences satisfying local ball
interpolation (`HasLocalBallInterpolation`). -/
theorem lions_lemma_repaired
    {Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hu : ∀ k, Measurable (u k))
    (hΦ₁_zero : IsVanishingOnlyAtZero Φ₁)
    (hΦ₂_zero : IsVanishingOnlyAtZero Φ₂)
    (hΨ_zero : IsVanishingOnlyAtZero Ψ)
    (hann : HasAnnulusBounds Φ₁ Ψ)
    (hsub0 : IsSubcriticalAtZero Φ₁ Ψ)
    (hsubInf : IsSubcriticalAtInfty Φ₂ Ψ)
    (hΦ₁_int : ∀ k, Integrable (fun x ↦ Φ₁ (u k x)))
    (hΦ₂_int : ∀ k, Integrable (fun x ↦ Φ₂ (u k x)))
    (hΨ_int : ∀ k, Integrable (fun x ↦ Ψ (u k x)))
    (hΦ₁_bound : ∃ M₁ : ℝ, ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁)
    (hΦ₂_bound : ∃ M₂ : ℝ, ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂)
    (hr : 0 < r)
    (hvan : IsLocallyVanishing Φ₁ u r)
    (hreg : IsMidLevelTight u ∨ HasLocalBallInterpolation Φ₁ Φ₂ Ψ u r) :
    Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) := by
  rcases hreg with htight | hinterp
  · exact lions_lemma_of_tight hu hΦ₁_zero hΦ₂_zero hΨ_zero hann hsub0 hsubInf
      hΦ₁_int hΦ₂_int hΨ_int hΦ₁_bound hΦ₂_bound hr hvan htight
  · exact lions_lemma_of_local_poincare hΦ₁_zero hΦ₂_zero hΨ_zero
      hΦ₁_int hΦ₂_int hΨ_int hΦ₁_bound hΦ₂_bound hr hvan hinterp

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` with
`\Phi_1(v) = \|v\|^2`, `\Phi_2(v) = \|v\|^6`, `\Psi(v) = \|v\|^4`, and a nontrivial sequence of
step functions supported on `[0, 1)` whose mass concentrates on `[0, 1/(k + 1))`. -/
theorem lions_lemma_nonvacuous_witness :
    let Φ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ ‖v‖ ^ 2
    let Φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ ‖v‖ ^ 6
    let Ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ ‖v‖ ^ 4
    let u : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun k x ↦
        if x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ)) then
          EuclideanSpace.single (0 : Fin 1) 1
        else 0
    (∀ k, Measurable (u k)) ∧
    IsVanishingOnlyAtZero Φ₁ ∧
    IsVanishingOnlyAtZero Φ₂ ∧
    IsVanishingOnlyAtZero Ψ ∧
    HasAnnulusBounds Φ₁ Ψ ∧
    IsSubcriticalAtZero Φ₁ Ψ ∧
    IsSubcriticalAtInfty Φ₂ Ψ ∧
    (∀ k, ∫ x, Φ₁ (u k x) ≤ 1) ∧
    (∀ k, ∫ x, Φ₂ (u k x) ≤ 1) ∧
    IsLocallyVanishing Φ₁ u 1 ∧
    IsMidLevelTight u ∧
    Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) := by
  intro Φ₁ Φ₂ Ψ u
  have hΦ₁_cont : Continuous Φ₁ := continuous_norm.pow 2
  have hΨ_cont : Continuous Ψ := continuous_norm.pow 4
  have hΦ₁_zero : IsVanishingOnlyAtZero Φ₁ := by
    rw [isVanishingOnlyAtZero_def]
    refine ⟨by simp [Φ₁], fun v hv ↦ sq_pos_of_pos (norm_pos_iff.mpr hv)⟩
  have hΦ₂_zero : IsVanishingOnlyAtZero Φ₂ := by
    rw [isVanishingOnlyAtZero_def]
    refine ⟨by simp [Φ₂], fun v hv ↦ pow_pos (norm_pos_iff.mpr hv) 6⟩
  have hΨ_zero : IsVanishingOnlyAtZero Ψ := by
    rw [isVanishingOnlyAtZero_def]
    refine ⟨by simp [Ψ], fun v hv ↦ pow_pos (norm_pos_iff.mpr hv) 4⟩
  have hann : HasAnnulusBounds Φ₁ Ψ :=
    hasAnnulusBounds_of_continuous hΦ₁_cont hΨ_cont hΦ₁_zero hΨ_zero.nonneg
  have hsub0 : IsSubcriticalAtZero Φ₁ Ψ := by
    rw [isSubcriticalAtZero_def]
    have heq : EqOn (fun v : EuclideanSpace ℝ (Fin 1) ↦ Ψ v / Φ₁ v) (fun v ↦ ‖v‖ ^ 2) {0}ᶜ := by
      intro v hv
      have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      dsimp [Ψ, Φ₁]
      field_simp
    refine Tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn heq.symm) ?_
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) := continuous_norm.pow 2
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)
  have hsubInf : IsSubcriticalAtInfty Φ₂ Ψ := by
    rw [isSubcriticalAtInfty_def]
    have hev : (fun v : EuclideanSpace ℝ (Fin 1) ↦ Ψ v / Φ₂ v)
        =ᶠ[Bornology.cobounded (EuclideanSpace ℝ (Fin 1))] fun v ↦ (‖v‖ ^ 2)⁻¹ := by
      filter_upwards [Bornology.eventually_ne_cobounded (0 : EuclideanSpace ℝ (Fin 1))] with v hv
      have hnorm0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      dsimp [Ψ, Φ₂]
      have hpow : ‖v‖ ^ 6 = ‖v‖ ^ 4 * ‖v‖ ^ 2 := by ring
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero 4 hnorm0), one_div]
    have hlim : Tendsto (fun v : EuclideanSpace ℝ (Fin 1) ↦ (‖v‖ ^ 2)⁻¹)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop)
    exact hlim.congr' hev.symm
  have hmeas_set : ∀ k : ℕ,
      MeasurableSet {x : EuclideanSpace ℝ (Fin 1) |
        x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} := by
    intro k
    have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    exact hcoord measurableSet_Ico
  have hu_meas : ∀ k, Measurable (u k) := fun k ↦
    Measurable.ite (hmeas_set k) measurable_const measurable_const
  let coord0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x.ofLp 0
  have hmp : MeasurePreserving coord0 volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hvol_ico : ∀ k : ℕ,
      volume.real {x : EuclideanSpace ℝ (Fin 1) |
        x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} = 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hpre :
        coord0 ⁻¹' Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ)) =
          {x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} := rfl
    rw [← hpre, Measure.real, hmp.measure_preimage measurableSet_Ico.nullMeasurableSet,
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hvol_lt_top : ∀ k : ℕ,
      volume {x : EuclideanSpace ℝ (Fin 1) |
        x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} ≠ ⊤ := by
    intro k
    have hpre :
        coord0 ⁻¹' Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ)) =
          {x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} := rfl
    rw [← hpre, hmp.measure_preimage measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have hint_eq : ∀ (k : ℕ) (p : ℕ), p ≠ 0 →
      ∫ x, ‖u k x‖ ^ p = 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k p hp
    have hfn :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖u k x‖ ^ p) =
          ({x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))
      · have hx' : x ∈ {x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} := hx
        rw [Set.indicator_of_mem hx']
        dsimp [u]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hsingle, one_pow]
      · have hx' : x ∉ {x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} := hx
        rw [Set.indicator_of_notMem hx']
        dsimp [u]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), norm_zero, zero_pow hp]
    rw [hfn, integral_indicator (hmeas_set k), setIntegral_const, smul_eq_mul, mul_one, hvol_ico k]
  have hint_able : ∀ (k : ℕ) (p : ℕ), p ≠ 0 → Integrable (fun x ↦ ‖u k x‖ ^ p) := by
    intro k p hp
    have hfn :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖u k x‖ ^ p) =
          ({x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))
      · have hx' : x ∈ {x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} := hx
        rw [Set.indicator_of_mem hx']
        dsimp [u]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hsingle, one_pow]
      · have hx' : x ∉ {x : EuclideanSpace ℝ (Fin 1) |
            x.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))} := hx
        rw [Set.indicator_of_notMem hx']
        dsimp [u]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), norm_zero, zero_pow hp]
    rw [hfn]
    exact (integrableOn_const (hvol_lt_top k)).integrable_indicator (hmeas_set k)
  have hΦ₁_b : ∀ k, ∫ x, Φ₁ (u k x) ≤ 1 := by
    intro k
    dsimp [Φ₁]
    rw [hint_eq k 2 (by norm_num)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
  have hΦ₂_b : ∀ k, ∫ x, Φ₂ (u k x) ≤ 1 := by
    intro k
    dsimp [Φ₂]
    rw [hint_eq k 6 (by norm_num)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
  have hvan : IsLocallyVanishing Φ₁ u 1 := by
    rw [isLocallyVanishing_def]
    have hlow : ∀ k : ℕ,
        0 ≤ ⨆ y : EuclideanSpace ℝ (Fin 1), ∫ x in Metric.ball y 1, Φ₁ (u k x) := by
      intro k
      have hbdd : BddAbove (range fun y : EuclideanSpace ℝ (Fin 1) ↦
          ∫ x in Metric.ball y 1, Φ₁ (u k x)) := by
        refine ⟨∫ x, Φ₁ (u k x), ?_⟩
        rintro _ ⟨y, rfl⟩
        exact setIntegral_le_integral (hint_able k 2 (by norm_num))
          (Eventually.of_forall fun x ↦ hΦ₁_zero.nonneg (u k x))
      exact le_ciSup_of_le hbdd 0 (integral_nonneg fun x ↦ hΦ₁_zero.nonneg (u k x))
    have hhigh : ∀ k : ℕ,
        (⨆ y : EuclideanSpace ℝ (Fin 1), ∫ x in Metric.ball y 1, Φ₁ (u k x)) ≤
          1 / ((k + 1 : ℕ) : ℝ) := by
      intro k
      refine ciSup_le fun y ↦ ?_
      exact (setIntegral_le_integral (hint_able k 2 (by norm_num))
        (Eventually.of_forall fun x ↦ hΦ₁_zero.nonneg (u k x))).trans_eq
        (hint_eq k 2 (by norm_num))
    have hlim_seq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_seq hlow hhigh
  have htight : IsMidLevelTight u := by
    rw [isMidLevelTight_def]
    intro δ T hδ _hδT η hη
    refine ⟨2, by norm_num, fun k ↦ ?_⟩
    have hemp :
        midLevelSet (u k) δ T \ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_midLevelSet, mem_empty_iff_false, iff_false, not_and]
      intro hδx hx_not
      have hx_ge : 2 ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx_not
        exact hx_not
      have hx_not_ico : x.ofLp 0 ∉ Set.Ico (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ)) := by
        intro hx_ico
        have hnorm_eq : ‖x‖ = |x.ofLp 0| := by
          rw [EuclideanSpace.norm_eq]
          simp [Real.sqrt_sq_eq_abs]
        have hlt1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
        have hx_le1 : |x.ofLp 0| ≤ 1 := by
          rw [abs_of_nonneg hx_ico.1]
          linarith [hx_ico.2]
        linarith
      have hu0 : u k x = 0 := by
        dsimp [u]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not_ico)
      rw [hu0, norm_zero] at hδx
      linarith [hδx.1]
    rw [hemp, measureReal_empty]
    exact hη
  refine ⟨hu_meas, hΦ₁_zero, hΦ₂_zero, hΨ_zero, hann, hsub0, hsubInf,
    hΦ₁_b, hΦ₂_b, hvan, htight, ?_⟩
  exact lions_lemma_repaired hu_meas hΦ₁_zero hΦ₂_zero hΨ_zero hann hsub0 hsubInf
    (fun k ↦ hint_able k 2 (by norm_num)) (fun k ↦ hint_able k 6 (by norm_num))
    (fun k ↦ hint_able k 4 (by norm_num))
    ⟨1, hΦ₁_b⟩ ⟨1, hΦ₂_b⟩ zero_lt_one hvan (Or.inl htight)

end MainResults

end Papers.arxiv_2301_04389
