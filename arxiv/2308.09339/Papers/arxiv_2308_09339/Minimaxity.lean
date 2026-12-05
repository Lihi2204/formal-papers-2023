module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzo Maruyama, Takeru Matsuda, "Minimaxity
   under half-Cauchy type priors", arXiv:2308.09339, https://arxiv.org/abs/2308.09339. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09339.Defs
public import Papers.arxiv_2308_09339.PriorProperties
public import Papers.arxiv_2308_09339.GaussianMinimaxRisk

import PaperLib.Analysis.Asymptotics.LaplaceAbelian
import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Shrinkage Functionals and Stein's Unbiased Risk Estimate (SURE)

Regularity, monotonicity, and extreme-value properties of `H(\kappa) = \kappa h'(\kappa)/h(\kappa)`,
`H_1(\kappa)`, and `H_2(\kappa)`, together with Stein's Unbiased Risk Estimate `\eqref{3.4}`
and the pointwise SURE minimaxity criterion `\Delta(\|y\|^2/2) \ge 0` from Section 3 of Maruyama
and Matsuda (`arXiv:2308.09339`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09339.continuousOn_logDerivRatio`,
  `Papers.arxiv_2308_09339.runningInfH_nonpos`,
  `Papers.arxiv_2308_09339.runningInfH_antitone`,
  `Papers.arxiv_2308_09339.excessH_nonneg`,
  `Papers.arxiv_2308_09339.continuousOn_runningInfH`,
  `Papers.arxiv_2308_09339.continuousOn_excessH`,
  `Papers.arxiv_2308_09339.maxExcessH`,
  `Papers.arxiv_2308_09339.excessH_le_maxExcessH`,
  `Papers.arxiv_2308_09339.exists_maxExcessH`,
  `Papers.arxiv_2308_09339.maxExcessH_nonneg`: regularity, monotonicity, and extreme-value
  properties of `H(\kappa) = \kappa h'(\kappa)/h(\kappa)`, `H_1(\kappa)`, and `H_2(\kappa)`.
- `Papers.arxiv_2308_09339.sureDelta`,
  `Papers.arxiv_2308_09339.quadraticRisk_bayesEstimator_eq`,
  `Papers.arxiv_2308_09339.isMinimaxGaussianMean_bayesEstimator_of_sure_nonneg`: SURE
  discrepancy `\Delta(w)`, Stein's Unbiased Risk Estimate `\eqref{3.4}`, and the pointwise
  SURE minimaxity criterion.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Section 3,
  `\eqref{capital.H}`, and equations `\eqref{3.4}` and `\eqref{suffi.cond.1}`–`(3.6)` in the
  setup of Theorem 3.1.

## Formalization Notes

None for the results in this file.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2308_09339

/-! ### Properties of `H`, `H_1`, and `H_2` (`\eqref{capital.H}`) -/

private theorem continuousOn_derivWithin_h {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    ContinuousOn (derivWithin h (Set.Ioc 0 1)) (Set.Ioc 0 1) :=
  H.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) le_rfl

private theorem deriv_eq_derivWithin_Ioc_of_mem_Ioo {h : ℝ → ℝ} {κ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv h κ = derivWithin h (Set.Ioc 0 1) κ := by
  have hnhds : Set.Ioc (0 : ℝ) 1 ∈ 𝓝 κ :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hκ⟩
  exact (derivWithin_of_mem_nhds hnhds).symm

private theorem deriv_eq_derivWithin_Ioc_of_mem_Ioc {h : ℝ → ℝ}
    (hh1 : DifferentiableAt ℝ h 1) {κ : ℝ} (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    deriv h κ = derivWithin h (Set.Ioc 0 1) κ := by
  rcases eq_or_lt_of_le hκ.2 with rfl | hlt
  · exact (hh1.derivWithin (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)).symm
  · exact deriv_eq_derivWithin_Ioc_of_mem_Ioo ⟨hκ.1, hlt⟩

/-- Continuity of `H(\kappa) = \kappa h'(\kappa)/h(\kappa)` on `[0, 1]` when `(a, b, h)` satisfies
`RegularPriorAssumptions` and `h` is differentiable at `\kappa = 1`. -/
theorem continuousOn_logDerivRatio {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1) :
    ContinuousOn (logDerivRatio h) (Set.Icc 0 1) := by
  intro κ hκ
  rcases eq_or_lt_of_le hκ.1 with rfl | hκ_pos
  · rw [ContinuousWithinAt, logDerivRatio_zero]
    have hsplit : Set.Icc (0 : ℝ) 1 ⊆ {0} ∪ Set.Ioi 0 := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr hpos
    refine Tendsto.mono_left ?_ (nhdsWithin_mono 0 hsplit)
    rw [nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · rw [nhdsWithin_singleton]
      simpa using tendsto_pure_nhds (logDerivRatio h) 0
    · refine H.tendsto_logDerivRatio.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (logDerivRatio_of_ne_zero h (ne_of_gt hx)).symm
  · have hκ_ioc : κ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hκ_pos, hκ.2⟩
    let g : ℝ → ℝ := fun x ↦ x * derivWithin h (Set.Ioc 0 1) x / h x
    have hg_cont : ContinuousWithinAt g (Set.Ioc 0 1) κ :=
      (continuousWithinAt_id.mul (continuousOn_derivWithin_h H κ hκ_ioc)).div
        (H.contDiffOn.continuousOn κ hκ_ioc) (H.h_pos hκ_ioc).ne'
    have hg_nhds : ContinuousWithinAt g (Set.Icc 0 1) κ := by
      have hnhds : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin κ (Set.Icc 0 1) := by
        rw [← Set.Ioi_inter_Iic]
        exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hκ_pos))
          (nhdsWithin_mono κ Set.Icc_subset_Iic_self self_mem_nhdsWithin)
      exact hg_cont.mono_of_mem_nhdsWithin hnhds
    have heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ hx0 : x ≠ 0, logDerivRatio h x = g x := by
      intro x hx hx0
      have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 hx0.symm, hx.2⟩
      rw [logDerivRatio_of_ne_zero h hx0, deriv_eq_derivWithin_Ioc_of_mem_Ioc hh1 hx_ioc]
    have hev : logDerivRatio h =ᶠ[nhdsWithin κ (Set.Icc 0 1)] g := by
      have hpos_mem : Set.Ioi (0 : ℝ) ∈ nhdsWithin κ (Set.Icc 0 1) :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hκ_pos)
      filter_upwards [self_mem_nhdsWithin, hpos_mem] with x hx hx0
      exact heq x hx (ne_of_gt hx0)
    have hval : logDerivRatio h κ = g κ := heq κ hκ (ne_of_gt hκ_pos)
    rw [ContinuousWithinAt, hval]
    exact hg_nhds.congr' hev.symm

private theorem bddBelow_logDerivRatio_image {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (logDerivRatio h '' Set.Icc 0 κ) :=
  (isCompact_Icc.image_of_continuousOn
    ((continuousOn_logDerivRatio H hh1).mono (Set.Icc_subset_Icc_right hκ.2))).bddBelow

/-- Non-positivity of `H_1(\kappa)` on `[0, 1]`. -/
theorem runningInfH_nonpos {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    runningInfH h κ ≤ 0 := by
  rw [runningInfH_apply]
  exact (csInf_le (bddBelow_logDerivRatio_image H hh1 hκ)
    ⟨0, ⟨le_rfl, hκ.1⟩, rfl⟩).trans_eq (logDerivRatio_zero h)

/-- Monotone non-increasing property of `H_1(\kappa)` on `[0, 1]`. -/
theorem runningInfH_antitone {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1) :
    AntitoneOn (runningInfH h) (Set.Icc 0 1) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hle
  rw [runningInfH_apply, runningInfH_apply]
  refine csInf_le_csInf (bddBelow_logDerivRatio_image H hh1 hκ₂)
    ⟨logDerivRatio h 0, ⟨0, ⟨le_rfl, hκ₁.1⟩, rfl⟩⟩ ?_
  exact Set.image_mono (Set.Icc_subset_Icc_right hle)

/-- Non-negativity of `H_2(\kappa) = H(\kappa) - H_1(\kappa)` on `[0, 1]`. -/
theorem excessH_nonneg {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ excessH h κ := by
  rw [excessH_apply, sub_nonneg, runningInfH_apply]
  exact csInf_le (bddBelow_logDerivRatio_image H hh1 hκ) ⟨κ, ⟨hκ.1, le_rfl⟩, rfl⟩

/-- Continuity of `H_1(\kappa)` on `[0, 1]`. -/
theorem continuousOn_runningInfH {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1) :
    ContinuousOn (runningInfH h) (Set.Icc 0 1) := by
  have hf_ucont : UniformContinuousOn (logDerivRatio h) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_logDerivRatio H hh1)
  rw [Metric.continuousOn_iff]
  intro κ₀ hκ₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_ucont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun κ hκ hdist ↦ ?_⟩
  have hone_side : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      dist y x < δ → runningInfH h x ≤ runningInfH h y + ε / 2 := by
    intro x hx y hy hxy
    rw [runningInfH_apply, runningInfH_apply, ← sub_le_iff_le_add]
    refine le_csInf ⟨logDerivRatio h 0, ⟨0, ⟨le_rfl, hy.1⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [sub_le_iff_le_add]
    let t' : ℝ := min t x
    have ht'_mem_x : t' ∈ Set.Icc (0 : ℝ) x := ⟨le_min ht.1 hx.1, min_le_right t x⟩
    have ht'_mem_01 : t' ∈ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hx.2 ht'_mem_x
    have ht_mem_01 : t ∈ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hy.2 ht
    have hdist_tt' : dist t' t < δ := by
      rw [Real.dist_eq] at hxy ⊢
      rcases le_total t x with htx | hxt
      · simp [t', min_eq_left htx, hδ_pos]
      · have hmin : t' = x := min_eq_right hxt
        rw [hmin, abs_of_nonpos (sub_nonpos.mpr hxt), neg_sub]
        have hyx : t - x ≤ |y - x| := by
          have : t - x ≤ y - x := sub_le_sub_right ht.2 x
          exact this.trans (le_abs_self _)
        exact lt_of_le_of_lt hyx hxy
    have hft : logDerivRatio h t' ≤ logDerivRatio h t + ε / 2 := by
      have h1 := hδ t' ht'_mem_01 t ht_mem_01 hdist_tt'
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    exact (csInf_le (bddBelow_logDerivRatio_image H hh1 hx) ⟨t', ht'_mem_x, rfl⟩).trans hft
  have h1 := hone_side κ₀ hκ₀ κ hκ hdist
  have h2 := hone_side κ hκ κ₀ hκ₀ (by rwa [dist_comm])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Continuity of `H_2(\kappa) = H(\kappa) - H_1(\kappa)` on `[0, 1]`. -/
theorem continuousOn_excessH {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1) :
    ContinuousOn (excessH h) (Set.Icc 0 1) := by
  rw [excessH_def]
  exact (continuousOn_logDerivRatio H hh1).sub (continuousOn_runningInfH H hh1)

/-- Maximum value `\max_{\kappa \in [0, 1]} H_2(\kappa)` of the excess functional `H_2`. -/
@[expose] noncomputable def maxExcessH (h : ℝ → ℝ) : ℝ :=
  sSup (excessH h '' Set.Icc 0 1)

theorem maxExcessH_def (h : ℝ → ℝ) :
    maxExcessH h = sSup (excessH h '' Set.Icc 0 1) :=
  rfl

theorem excessH_le_maxExcessH {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    excessH h κ ≤ maxExcessH h := by
  have hbdd : BddAbove (excessH h '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_excessH H hh1)).bddAbove
  exact le_csSup hbdd ⟨κ, hκ, rfl⟩

theorem exists_maxExcessH {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1) :
    ∃ κ₀ ∈ Set.Icc (0 : ℝ) 1, excessH h κ₀ = maxExcessH h := by
  obtain ⟨κ₀, hκ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (continuousOn_excessH H hh1)
  refine ⟨κ₀, hκ₀, le_antisymm (excessH_le_maxExcessH H hh1 hκ₀) ?_⟩
  refine csSup_le ⟨excessH h 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_
  rintro _ ⟨κ, hκ, rfl⟩
  exact hmax hκ

theorem maxExcessH_nonneg {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1) :
    0 ≤ maxExcessH h := by
  rw [← excessH_zero h]
  exact excessH_le_maxExcessH H hh1 (left_mem_Icc.mpr zero_le_one)

/-! ### Stein's Unbiased Risk Estimate (`\eqref{3.4}`) and Pointwise Risk Criterion -/

/-- SURE discrepancy `\Delta(w)` (`w = \|y\|^2 / 2`) controlling the quadratic risk of the
(generalized) Bayes estimator `\hat{\beta}(y)`: `\Delta(w) \ge 0` implies pointwise SURE
domination over `\hat{\beta}(y) = y`. -/
@[expose] noncomputable def sureDelta (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  (p : ℝ) -
    2 * w *
      (∫ κ in (0 : ℝ)..1,
        κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) /
      (∫ κ in (0 : ℝ)..1,
        κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) +
    w *
      (∫ κ in (0 : ℝ)..1,
        κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) /
      (∫ κ in (0 : ℝ)..1,
        κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ)))

theorem sureDelta_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    sureDelta p a b h = fun w ↦
      (p : ℝ) -
        2 * w *
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) /
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) +
        w *
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) /
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) :=
  rfl

@[simp]
theorem sureDelta_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) :
    sureDelta p a b h w =
      (p : ℝ) -
        2 * w *
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) /
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) +
        w *
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) /
          (∫ κ in (0 : ℝ)..1,
            κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) :=
  rfl

private theorem intervalIntegrable_exp_rpow_sub_mul_h {p : ℕ} {a b r : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hr : (p : ℝ) / 2 + a - 1 ≤ r) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable
      (fun κ ↦ Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hα : 0 < (p : ℝ) / 2 + a ∨
      ((p : ℝ) / 2 + a = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
    rcases hfin with hgt | ⟨heq, hint⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hint⟩
  have hbase : MeasureTheory.IntegrableOn
      (fun κ ↦ κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) (Set.Ioc 0 1) :=
    (integrableOn_rpow_sub_mul_h H hα).congr_set_ae (Ioo_ae_eq_Ioc (μ := volume)).symm
  have haesm : AEStronglyMeasurable
      (fun κ ↦ Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ)
      (volume.restrict (Set.Ioc 0 1)) := by
    have haesm0 : AEStronglyMeasurable
        (fun κ ↦ Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ)
        (volume.restrict (Set.Ioo 0 1)) := by
      have h0 : ContinuousOn (fun κ : ℝ ↦ Real.exp (-κ * (s / 2))) (Set.Ioo 0 1) :=
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
      have h1 : ContinuousOn (fun κ : ℝ ↦ κ ^ r) (Set.Ioo 0 1) :=
        ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx.1)
      have h2 : ContinuousOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (Set.Ioo 0 1) :=
        ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
          Or.inl (sub_ne_zero.mpr (ne_of_gt hx.2))
      exact (((h0.mul h1).mul h2).mul
        (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self)).aestronglyMeasurable
        measurableSet_Ioo
    rwa [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at haesm0
  refine hbase.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
  rcases eq_or_lt_of_le hκ.2 with rfl | hlt
  · have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
    simp [Real.zero_rpow hb1_ne]
  · have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hlt
    have hh_pos : 0 < h κ := H.h_pos hκ
    have hexp_le : Real.exp (-κ * (s / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hκ.1]
    have hr_le : κ ^ r ≤ κ ^ ((p : ℝ) / 2 + a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hκ.1 hlt.le hr
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hκ.1.le _)) (Real.rpow_nonneg h1κ_pos.le _)) hh_pos.le)]
    have hc_nonneg : 0 ≤ (1 - κ) ^ (b - 1) * h κ :=
      mul_nonneg (Real.rpow_nonneg h1κ_pos.le _) hh_pos.le
    calc
      Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ
        = Real.exp (-κ * (s / 2)) * (κ ^ r * ((1 - κ) ^ (b - 1) * h κ)) := by ring
      _ ≤ 1 * (κ ^ ((p : ℝ) / 2 + a - 1) * ((1 - κ) ^ (b - 1) * h κ)) :=
          mul_le_mul hexp_le (mul_le_mul_of_nonneg_right hr_le hc_nonneg)
            (mul_nonneg (Real.rpow_nonneg hκ.1.le _) hc_nonneg) zero_le_one
      _ = κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ := by ring

private theorem integral_exp_rpow_sub_mul_h_mono {p : ℕ} {a b r₁ r₂ : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hr₁ : (p : ℝ) / 2 + a - 1 ≤ r₁) (hr : r₁ ≤ r₂) {s : ℝ} (hs : 0 ≤ s) :
    (∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ r₂ * (1 - κ) ^ (b - 1) * h κ) ≤
    ∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ r₁ * (1 - κ) ^ (b - 1) * h κ := by
  have hint₁ := intervalIntegrable_exp_rpow_sub_mul_h H hfin hr₁ hs
  have hint₂ := intervalIntegrable_exp_rpow_sub_mul_h H hfin (hr₁.trans hr) hs
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on hint₂.1 hint₁.1 measurableSet_Ioc fun κ hκ ↦ ?_
  rcases eq_or_lt_of_le hκ.2 with rfl | hlt
  · have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
    simp [Real.zero_rpow hb1_ne]
  · have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hlt
    have hh_pos : 0 < h κ := H.h_pos hκ
    have hr_le : κ ^ r₂ ≤ κ ^ r₁ := Real.rpow_le_rpow_of_exponent_ge hκ.1 hlt.le hr
    have hc_nonneg : 0 ≤ Real.exp (-κ * (s / 2)) * ((1 - κ) ^ (b - 1) * h κ) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg h1κ_pos.le _) hh_pos.le)
    calc
      Real.exp (-κ * (s / 2)) * κ ^ r₂ * (1 - κ) ^ (b - 1) * h κ
        = (Real.exp (-κ * (s / 2)) * ((1 - κ) ^ (b - 1) * h κ)) * κ ^ r₂ := by ring
      _ ≤ (Real.exp (-κ * (s / 2)) * ((1 - κ) ^ (b - 1) * h κ)) * κ ^ r₁ :=
          mul_le_mul_of_nonneg_left hr_le hc_nonneg
      _ = Real.exp (-κ * (s / 2)) * κ ^ r₁ * (1 - κ) ^ (b - 1) * h κ := by ring

private theorem radialMarginal_ratio_bounds {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    (0 ≤ -radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2) ∧
      -radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2) ≤ 1 / 2) ∧
    (0 ≤ radialMarginalSecondDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2) ∧
      radialMarginalSecondDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2) ≤ 1 / 4) := by
  set s := ‖y‖ ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  have hm_pos : 0 < radialMarginal p a b h s := marginalDensity_pos H hfin y
  have hm'_neg : radialMarginalDeriv p a b h s < 0 := radialMarginalDeriv_neg H hfin s
  have hm''_pos : 0 < radialMarginalSecondDeriv p a b h s :=
    radialMarginalSecondDeriv_pos H hfin s
  have hle1 := integral_exp_rpow_sub_mul_h_mono H hfin le_rfl
    (show (p : ℝ) / 2 + a - 1 ≤ (p : ℝ) / 2 + a by linarith) hs
  have hle2 := integral_exp_rpow_sub_mul_h_mono H hfin le_rfl
    (show (p : ℝ) / 2 + a - 1 ≤ (p : ℝ) / 2 + a + 1 by linarith) hs
  set c := (2 * Real.pi) ^ ((p : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hbound1 : -radialMarginalDeriv p a b h s ≤ (1 / 2) * radialMarginal p a b h s := by
    rw [radialMarginalDeriv_apply, radialMarginal_apply]
    have hmul : 0 ≤ 1 / (2 * c) := by positivity
    have h1 : -(-(1 / (2 * c)) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ) ≤
        (1 / (2 * c)) *
          ∫ κ in (0 : ℝ)..1,
            Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ := by
      rw [neg_mul, neg_neg]
      exact mul_le_mul_of_nonneg_left hle1 hmul
    refine h1.trans_eq ?_
    have hLHS : (1 / (2 * c)) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ =
        (1 / 2) * ((1 / c) *
          ∫ κ in (0 : ℝ)..1,
            Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by
      ring
    exact hLHS
  have hbound2 : radialMarginalSecondDeriv p a b h s ≤ (1 / 4) * radialMarginal p a b h s := by
    rw [radialMarginalSecondDeriv_apply, radialMarginal_apply]
    have hmul : 0 ≤ 1 / (4 * c) := by positivity
    have h2 : (1 / (4 * c)) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ ≤
        (1 / (4 * c)) *
          ∫ κ in (0 : ℝ)..1,
            Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ :=
      mul_le_mul_of_nonneg_left hle2 hmul
    refine h2.trans_eq ?_
    have hLHS : (1 / (4 * c)) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ =
        (1 / 4) * ((1 / c) *
          ∫ κ in (0 : ℝ)..1,
            Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by
      ring
    exact hLHS
  exact ⟨⟨div_nonneg (neg_nonneg.mpr hm'_neg.le) hm_pos.le,
      (div_le_iff₀ hm_pos).mpr hbound1⟩,
    ⟨div_nonneg hm''_pos.le hm_pos.le, (div_le_iff₀ hm_pos).mpr hbound2⟩⟩

private theorem shrinkageRatio_bounds {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    0 ≤ shrinkageFactor p a b h (‖y‖ ^ 2) / ‖y‖ ^ 2 ∧
      shrinkageFactor p a b h (‖y‖ ^ 2) / ‖y‖ ^ 2 ≤ 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hnorm_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [shrinkageFactor_of_pos p a b h hnorm_pos]
    have hcancel : (‖y‖ ^ 2 *
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ) /
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
            (1 - κ) ^ (b - 1) * h κ)) / ‖y‖ ^ 2 =
        -2 * (radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2)) := by
      rw [radialMarginalDeriv_apply, radialMarginal_apply]
      set c := (2 * Real.pi) ^ ((p : ℝ) / 2)
      set num := ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ
      set den := ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ
      have hc_ne : c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hden_ne : den ≠ 0 := by
        intro hzero
        have hm_pos := marginalDensity_pos H hfin y
        rw [marginalDensity_apply] at hm_pos
        change (1 / c) * den > 0 at hm_pos
        rw [hzero, mul_zero] at hm_pos
        exact lt_irrefl 0 hm_pos
      field_simp [hnorm_pos.ne', hc_ne, hden_ne]
    rw [hcancel]
    obtain ⟨⟨h0, h1⟩, _⟩ := radialMarginal_ratio_bounds H hfin y
    have hneg_eq : -(radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2)) =
        -radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2) := by ring
    constructor <;> linarith

private theorem integrable_bayesEstimator_sub_norm_sq {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (β : EuclideanSpace ℝ (Fin p)) :
    MeasureTheory.Integrable (fun y ↦ ‖bayesEstimator p a b h y - β‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  have haesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin p) ↦
      ‖bayesEstimator p a b h y - β‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    have hcont_m : Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦
        radialMarginal p a b h (‖y‖ ^ 2)) := by
      have hd : Differentiable ℝ (radialMarginal p a b h) :=
        fun s ↦ (hasDerivAt_radialMarginal H hfin s).differentiableAt
      exact hd.continuous.comp (continuous_norm.pow 2)
    have hcont_m' : Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦
        radialMarginalDeriv p a b h (‖y‖ ^ 2)) := by
      have hd : Differentiable ℝ (radialMarginalDeriv p a b h) :=
        fun s ↦ (hasDerivAt_radialMarginalDeriv H hfin s).differentiableAt
      exact hd.continuous.comp (continuous_norm.pow 2)
    have hcont_est : Continuous (bayesEstimator p a b h) := by
      have heq : bayesEstimator p a b h = fun y ↦
          y + (2 * radialMarginalDeriv p a b h (‖y‖ ^ 2) /
            radialMarginal p a b h (‖y‖ ^ 2)) • y :=
        funext fun y ↦ tweedie_bayesEstimator H hfin y
      rw [heq]
      exact continuous_id.add
        (((continuous_const.mul hcont_m').div hcont_m
          fun y ↦ (marginalDensity_pos H hfin y).ne').smul continuous_id)
    exact ((hcont_est.sub continuous_const).norm.pow 2).aestronglyMeasurable
  refine ProbabilityTheory.integrable_multivariateGaussian_of_le_one_add_norm_pow
    β (1 : Matrix (Fin p) (Fin p) ℝ) haesm (C := 8 + 2 * ‖β‖ ^ 2) (k := 2) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨h0, h1⟩ := shrinkageRatio_bounds H hfin y
  set q := shrinkageFactor p a b h (‖y‖ ^ 2) / ‖y‖ ^ 2
  have h1q : |1 - q| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hnorm_est : ‖bayesEstimator p a b h y‖ ≤ ‖y‖ := by
    rw [bayesEstimator_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg y) h1q
  have htri : ‖bayesEstimator p a b h y - β‖ ≤ ‖y‖ + ‖β‖ :=
    (norm_sub_le _ _).trans (add_le_add_left hnorm_est _)
  nlinarith [sq_nonneg (‖y‖ - ‖β‖), sq_nonneg ‖y‖, sq_nonneg ‖β‖,
    norm_nonneg (bayesEstimator p a b h y - β)]

private noncomputable def radialRatio (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  radialMarginalDeriv p a b h s / radialMarginal p a b h s

private noncomputable def radialRatioDeriv (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (radialMarginalSecondDeriv p a b h s * radialMarginal p a b h s -
    radialMarginalDeriv p a b h s ^ 2) /
    radialMarginal p a b h s ^ 2

private theorem hasDerivAt_radialRatio {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    HasDerivAt (radialRatio p a b h) (radialRatioDeriv p a b h (‖y‖ ^ 2)) (‖y‖ ^ 2) := by
  have hm_pos : 0 < radialMarginal p a b h (‖y‖ ^ 2) := marginalDensity_pos H hfin y
  have hdiv := (hasDerivAt_radialMarginalDeriv H hfin (‖y‖ ^ 2)).div
    (hasDerivAt_radialMarginal H hfin (‖y‖ ^ 2)) hm_pos.ne'
  refine hdiv.congr_deriv ?_
  dsimp [radialRatioDeriv]
  ring

private theorem hasFDerivAt_radialRatio_mul_coord {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (i : Fin p) (y : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ radialRatio p a b h (‖x‖ ^ 2) * x i)
      ((y i) • (radialRatioDeriv p a b h (‖y‖ ^ 2) • ((2 : ℝ) • innerSL ℝ y)) +
        (radialRatio p a b h (‖y‖ ^ 2)) • (EuclideanSpace.proj (𝕜 := ℝ) i)) y := by
  have hnorm_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ y) y := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin p)) y).norm_sq
    refine h1.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hr_comp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ radialRatio p a b h (‖x‖ ^ 2))
      (radialRatioDeriv p a b h (‖y‖ ^ 2) • ((2 : ℝ) • innerSL ℝ y)) y := by
    change HasFDerivAt (radialRatio p a b h ∘ fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2) _ y
    exact (hasDerivAt_radialRatio H hfin y).comp_hasFDerivAt y hnorm_sq
  have hcoord : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [add_comm]
  exact hr_comp.mul hcoord

private theorem gradient_radialRatio_mul_coord_apply {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (i j : Fin p) (y : EuclideanSpace ℝ (Fin p)) :
    gradient (fun x : EuclideanSpace ℝ (Fin p) ↦ radialRatio p a b h (‖x‖ ^ 2) * x i) y j =
      2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y j +
        if j = i then radialRatio p a b h (‖y‖ ^ 2) else 0 := by
  have hf := hasFDerivAt_radialRatio_mul_coord H hfin i y
  have hgrad_inner :
      gradient (fun x : EuclideanSpace ℝ (Fin p) ↦ radialRatio p a b h (‖x‖ ^ 2) * x i) y j =
        inner ℝ
          (gradient (fun x : EuclideanSpace ℝ (Fin p) ↦ radialRatio p a b h (‖x‖ ^ 2) * x i) y)
          (EuclideanSpace.single j (1 : ℝ)) := by
    rw [PiLp.inner_apply]
    simp [EuclideanSpace.single]
  rw [hgrad_inner, real_inner_comm, inner_gradient_right, hf.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    PiLp.inner_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, EuclideanSpace.coe_proj,
    smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  by_cases hij : j = i
  · subst hij; simp; ring
  · have hij' : i ≠ j := Ne.symm hij
    simp [hij, hij']
    ring

private theorem differentiable_radialMarginalSecondDeriv {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) :
    Differentiable ℝ (radialMarginalSecondDeriv p a b h) := by
  have h4 : radialMarginalSecondDeriv p a b h =
      fun s ↦ (1 / 4) * (2 * Real.pi) ^ (2 : ℝ) * radialMarginal (p + 4) a b h s := by
    ext s
    rw [radialMarginalSecondDeriv_apply, radialMarginal_apply]
    have hpow : (((p + 4 : ℕ) : ℝ) / 2 + a - 1) = (p : ℝ) / 2 + a + 1 := by
      push_cast; ring
    have hpi : (2 * Real.pi) ^ (((p + 4 : ℕ) : ℝ) / 2) =
        (2 * Real.pi) ^ ((p : ℝ) / 2) * (2 * Real.pi) ^ (2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    have hpi_ne : (2 * Real.pi) ^ ((p : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hpi2_ne : (2 * Real.pi) ^ (2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    simp_rw [hpow]
    rw [hpi]
    field_simp [hpi_ne, hpi2_ne]
    congr 2 with κ
    ring_nf
  have hfin4 : MarginalFiniteCond (p + 4) a h := by
    rcases hfin with hgt | ⟨heq, _⟩ <;> exact Or.inl (by push_cast; linarith)
  rw [h4]
  exact ((differentiable_const _).mul
    (fun s ↦ (hasDerivAt_radialMarginal H hfin4 s).differentiableAt))

private theorem radialRatio_bounds_and_cont {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) :
    (∀ y : EuclideanSpace ℝ (Fin p), |radialRatio p a b h (‖y‖ ^ 2)| ≤ 1 / 2) ∧
    (∀ y : EuclideanSpace ℝ (Fin p), |radialRatioDeriv p a b h (‖y‖ ^ 2)| ≤ 1 / 2) ∧
    Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ radialRatio p a b h (‖y‖ ^ 2)) ∧
    Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ radialRatioDeriv p a b h (‖y‖ ^ 2)) := by
  have hd2 := differentiable_radialMarginalSecondDeriv H hfin
  have hd1 : Differentiable ℝ (radialMarginalDeriv p a b h) :=
    fun s ↦ (hasDerivAt_radialMarginalDeriv H hfin s).differentiableAt
  have hd0 : Differentiable ℝ (radialMarginal p a b h) :=
    fun s ↦ (hasDerivAt_radialMarginal H hfin s).differentiableAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    have hm_pos : 0 < radialMarginal p a b h (‖y‖ ^ 2) := marginalDensity_pos H hfin y
    obtain ⟨⟨h0, h1⟩, _⟩ := radialMarginal_ratio_bounds H hfin y
    dsimp only [radialRatio]
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (radialMarginalDeriv_neg H hfin _).le
      hm_pos.le)]
    have hneg_eq : -(radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2)) =
        -radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2) := by ring
    linarith
  · intro y
    have hm_pos : 0 < radialMarginal p a b h (‖y‖ ^ 2) := marginalDensity_pos H hfin y
    obtain ⟨⟨h0, h1⟩, ⟨h20, h21⟩⟩ := radialMarginal_ratio_bounds H hfin y
    set q := -radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2)
    have hq_sq : q ^ 2 ≤ 1 / 4 := by nlinarith
    have hsplit : radialRatioDeriv p a b h (‖y‖ ^ 2) =
        radialMarginalSecondDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2) - q ^ 2 := by
      dsimp only [radialRatioDeriv, q]
      field_simp [hm_pos.ne']
    rw [hsplit, abs_le]
    constructor <;> linarith [sq_nonneg q]
  · exact (hd1.continuous.comp (continuous_norm.pow 2)).div
      (hd0.continuous.comp (continuous_norm.pow 2))
      fun y ↦ (marginalDensity_pos H hfin y).ne'
  · dsimp only [radialRatioDeriv]
    exact (((hd2.continuous.comp (continuous_norm.pow 2)).mul
      (hd0.continuous.comp (continuous_norm.pow 2))).sub
      ((hd1.continuous.comp (continuous_norm.pow 2)).pow 2)).div
      ((hd0.continuous.comp (continuous_norm.pow 2)).pow 2)
      fun y ↦ pow_ne_zero 2 (marginalDensity_pos H hfin y).ne'

private theorem integral_sub_mul_radialRatio_coord {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    let μ := ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)
    ∫ y, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) ∂μ =
      ∫ y, (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i +
        radialRatio p a b h (‖y‖ ^ 2)) ∂μ := by
  intro μ
  obtain ⟨hr_abs, hr'_abs, hr_cont, hr'_cont⟩ := radialRatio_bounds_and_cont (p := p) H hfin
  let f : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ radialRatio p a b h (‖y‖ ^ 2) * y i
  have hf_diff : Differentiable ℝ f :=
    fun y ↦ (hasFDerivAt_radialRatio_mul_coord H hfin i y).differentiableAt
  have hf_cont : Continuous f := hr_cont.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hxf : Integrable (fun y ↦ f y • (y - β)) μ := by
    refine ProbabilityTheory.integrable_smul_sub_multivariateGaussian_of_le_one_add_norm_pow
      β (1 : Matrix (Fin p) (Fin p) ℝ) hf_cont.aestronglyMeasurable
      (C := 1 / 2) (k := 1) fun y ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    have hyi : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
    nlinarith [hr_abs y, norm_nonneg y, abs_nonneg (y i),
      abs_nonneg (radialRatio p a b h (‖y‖ ^ 2))]
  have hgrad_coord_cont : ∀ j : Fin p, Continuous (fun y ↦ gradient f y j) := by
    intro j
    have heq : (fun y ↦ gradient f y j) =
        fun y ↦ 2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y j +
          if j = i then radialRatio p a b h (‖y‖ ^ 2) else 0 :=
      funext fun y ↦ gradient_radialRatio_mul_coord_apply H hfin i j y
    rw [heq]
    refine (((continuous_const.mul hr'_cont).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).add ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact hr_cont
    · simp only [hji, ↓reduceIte]; exact continuous_const
  have hdf : Integrable (gradient f) μ := by
    have hcont_g : Continuous (gradient f) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi_iff.mpr hgrad_coord_cont)
    refine ProbabilityTheory.integrable_multivariateGaussian_of_le_one_add_norm_pow
      β (1 : Matrix (Fin p) (Fin p) ℝ) hcont_g.aestronglyMeasurable
      (C := (p : ℝ) * 2) (k := 2) fun y ↦ ?_
    have hdecomp : gradient f y = ∑ j : Fin p, (gradient f y j) • EuclideanSpace.single j 1 := by
      ext k
      simp [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    have hsum : ‖gradient f y‖ ≤ ∑ j : Fin p, |gradient f y j| := by
      calc ‖gradient f y‖ = ‖∑ j : Fin p, (gradient f y j) • EuclideanSpace.single j 1‖ :=
            congrArg norm hdecomp
        _ ≤ ∑ j : Fin p, ‖(gradient f y j) • EuclideanSpace.single j (1 : ℝ)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin p, |gradient f y j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
              norm_one, mul_one]
    have hterm : ∀ j ∈ Finset.univ, |gradient f y j| ≤ 2 * (1 + ‖y‖ ^ 2) := by
      intro j _
      rw [gradient_radialRatio_mul_coord_apply H hfin i j y]
      have hyi : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
      have hyj : |y j| ≤ ‖y‖ := PiLp.norm_apply_le y j
      have h1 : |2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y j| ≤ ‖y‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        have : |radialRatioDeriv p a b h (‖y‖ ^ 2)| * |y i| * |y j| ≤ (1 / 2) * ‖y‖ * ‖y‖ := by
          gcongr
          exact hr'_abs y
        nlinarith [sq_nonneg ‖y‖]
      have h2 : |(if j = i then radialRatio p a b h (‖y‖ ^ 2) else 0)| ≤ 1 / 2 := by
        split_ifs
        · exact hr_abs y
        · norm_num
      exact (abs_add_le _ _).trans (by linarith [sq_nonneg ‖y‖])
    calc ‖gradient f y‖ ≤ ∑ j : Fin p, |gradient f y j| := hsum
      _ ≤ ∑ _j : Fin p, 2 * (1 + ‖y‖ ^ 2) := Finset.sum_le_sum hterm
      _ = (p : ℝ) * 2 * (1 + ‖y‖ ^ 2) := by simp [mul_assoc]
  have hs1 := ProbabilityTheory.integral_sub_mul_multivariateGaussian
    β Matrix.PosSemidef.one hf_diff hxf hdf i
  rw [Finset.sum_eq_single i] at hs1
  · simp only [Matrix.one_apply_eq, one_mul] at hs1
    rw [hs1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hg := gradient_radialRatio_mul_coord_apply H hfin i i y
    simp only [↓reduceIte] at hg
    exact hg
  · intro j _ hji
    simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem integrable_and_sum_eq_radialRatio {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (β : EuclideanSpace ℝ (Fin p)) :
    let μ := ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      ‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2) μ ∧
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i)) μ ∧
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      ∑ i : Fin p,
        (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i +
          radialRatio p a b h (‖y‖ ^ 2))) μ ∧
    (∫ y, ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) ∂μ) =
      ∫ y, ∑ i : Fin p,
        (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i +
          radialRatio p a b h (‖y‖ ^ 2)) ∂μ := by
  intro μ
  obtain ⟨hr_abs, hr'_abs, hr_cont, hr'_cont⟩ := radialRatio_bounds_and_cont (p := p) H hfin
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      ‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2) μ := by
    refine ProbabilityTheory.integrable_multivariateGaussian_of_le_one_add_norm_pow
      β (1 : Matrix (Fin p) (Fin p) ℝ)
      ((continuous_norm.pow 2).mul (hr_cont.pow 2)).aestronglyMeasurable
      (C := 1) (k := 2) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hr2 : radialRatio p a b h (‖y‖ ^ 2) ^ 2 ≤ 1 := by
      have h1 : |radialRatio p a b h (‖y‖ ^ 2)| ≤ 1 := (hr_abs y).trans (by norm_num)
      rw [← sq_abs]
      nlinarith [abs_nonneg (radialRatio p a b h (‖y‖ ^ 2))]
    nlinarith [sq_nonneg ‖y‖]
  have hint_coord : ∀ i : Fin p,
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i)) μ := by
    intro i
    refine ProbabilityTheory.integrable_multivariateGaussian_of_le_one_add_norm_pow
      β (1 : Matrix (Fin p) (Fin p) ℝ)
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
        (hr_cont.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))).aestronglyMeasurable
      (C := 1 + ‖β‖) (k := 2) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hyi : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
    have hβi : |β i| ≤ ‖β‖ := PiLp.norm_apply_le β i
    have hdiff_le : |y i - β i| ≤ ‖y‖ + ‖β‖ := (abs_sub _ _).trans (add_le_add hyi hβi)
    have hr1 : |radialRatio p a b h (‖y‖ ^ 2)| ≤ 1 := (hr_abs y).trans (by norm_num)
    have hprod1 : |radialRatio p a b h (‖y‖ ^ 2)| * |y i| ≤ ‖y‖ := by
      nlinarith [abs_nonneg (y i)]
    have hprod2 : |y i - β i| * (|radialRatio p a b h (‖y‖ ^ 2)| * |y i|) ≤
        (‖y‖ + ‖β‖) * ‖y‖ :=
      mul_le_mul hdiff_le hprod1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y, norm_nonneg β]
  have hint_diag : ∀ i : Fin p,
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i + radialRatio p a b h (‖y‖ ^ 2)) μ := by
    intro i
    refine ProbabilityTheory.integrable_multivariateGaussian_of_le_one_add_norm_pow
      β (1 : Matrix (Fin p) (Fin p) ℝ)
      ((((continuous_const.mul hr'_cont).mul
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).add hr_cont).aestronglyMeasurable
      (C := 2) (k := 2) fun y ↦ ?_
    rw [Real.norm_eq_abs]
    have hyi : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
    have h1 : |2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i| ≤ ‖y‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      have : |radialRatioDeriv p a b h (‖y‖ ^ 2)| * |y i| * |y i| ≤ (1 / 2) * ‖y‖ * ‖y‖ := by
        gcongr
        exact hr'_abs y
      nlinarith [sq_nonneg ‖y‖]
    have h2 : |radialRatio p a b h (‖y‖ ^ 2)| ≤ 1 / 2 := hr_abs y
    exact (abs_add_le _ _).trans (by linarith [sq_nonneg ‖y‖])
  have hsum_all : ∀ s : Finset (Fin p),
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        ∑ i ∈ s, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i)) μ ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        ∑ i ∈ s,
          (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i +
            radialRatio p a b h (‖y‖ ^ 2))) μ ∧
      (∫ y, ∑ i ∈ s, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) ∂μ) =
        ∫ y, ∑ i ∈ s,
          (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i +
            radialRatio p a b h (‖y‖ ^ 2)) ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hit ih =>
        obtain ⟨ih1, ih2, ih3⟩ := ih
        simp_rw [Finset.sum_insert hit]
        exact ⟨(hint_coord i).add ih1, (hint_diag i).add ih2, by
          rw [integral_add (hint_coord i) ih1, integral_add (hint_diag i) ih2,
            integral_sub_mul_radialRatio_coord H hfin β i, ih3]⟩
  obtain ⟨h1, h2, h3⟩ := hsum_all Finset.univ
  exact ⟨hint_sq, h1, h2, h3⟩

/-- Stein's Unbiased Risk Estimate (`\eqref{3.4}`) for the (generalized) Bayes estimator
`\hat{\beta}(y)`: exact quadratic risk identity under `Y \sim N_p(\beta, I_p)`. -/
theorem quadraticRisk_bayesEstimator_eq {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (β : EuclideanSpace ℝ (Fin p)) :
    quadraticRisk p (bayesEstimator p a b h) β =
      (p : ℝ) + 4 * ∫ y,
        (radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2)) *
          ((p : ℝ) -
            2 * ‖y‖ ^ 2 *
              (radialMarginalSecondDeriv p a b h (‖y‖ ^ 2) /
                (-radialMarginalDeriv p a b h (‖y‖ ^ 2))) +
            ‖y‖ ^ 2 *
              ((-radialMarginalDeriv p a b h (‖y‖ ^ 2)) /
                radialMarginal p a b h (‖y‖ ^ 2)))
        ∂(ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  let μ := ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)
  have hint_id : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y - β‖ ^ 2) μ := by
    simpa [μ] using ProbabilityTheory.integrable_multivariateGaussian_of_le_one_add_norm_pow
      β (1 : Matrix (Fin p) (Fin p) ℝ)
      (by fun_prop : Continuous fun y ↦ ‖y - β‖ ^ 2).aestronglyMeasurable
      (C := 2 + 2 * ‖β‖ ^ 2) (k := 2) fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have htri : ‖y - β‖ ≤ ‖y‖ + ‖β‖ := norm_sub_le y β
        nlinarith [sq_nonneg (‖y‖ - ‖β‖), sq_nonneg ‖y‖, sq_nonneg ‖β‖, norm_nonneg (y - β)]
  obtain ⟨hint_sq_term, hint_sum_coord, hint_sum_diag, hint_sum_eq⟩ :=
    integrable_and_sum_eq_radialRatio H hfin β
  have hpoint_expand : ∀ y : EuclideanSpace ℝ (Fin p),
      ‖bayesEstimator p a b h y - β‖ ^ 2 =
        ‖y - β‖ ^ 2 +
          (4 * (∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i)) +
            4 * (‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2)) := by
    intro y
    rw [tweedie_bayesEstimator H hfin y, marginalDensity_eq_radialMarginal]
    have hsplit : y + (2 * radialRatio p a b h (‖y‖ ^ 2)) • y - β =
        (y - β) + (2 * radialRatio p a b h (‖y‖ ^ 2)) • y := by
      dsimp only [radialRatio]
      abel
    have hlhs_eq :
        ‖y + (2 * radialMarginalDeriv p a b h (‖y‖ ^ 2) /
            radialMarginal p a b h (‖y‖ ^ 2)) • y - β‖ ^ 2 =
          ‖y + (2 * radialRatio p a b h (‖y‖ ^ 2)) • y - β‖ ^ 2 := by
      dsimp only [radialRatio]
      ring_nf
    rw [hlhs_eq, hsplit, norm_add_sq_real, real_inner_smul_right, PiLp.inner_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [PiLp.sub_apply, RCLike.inner_apply, RCLike.conj_to_real]
    have hsum_eq2 : (∑ i : Fin p, y i * (y i - β i)) * radialRatio p a b h (‖y‖ ^ 2) =
        ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [show 2 * (2 * radialRatio p a b h (‖y‖ ^ 2) * ∑ i : Fin p, y i * (y i - β i)) =
        4 * ((∑ i : Fin p, y i * (y i - β i)) * radialRatio p a b h (‖y‖ ^ 2)) by ring, hsum_eq2]
    ring
  rw [quadraticRisk_apply]
  change ∫ y, ‖bayesEstimator p a b h y - β‖ ^ 2 ∂μ = _
  have hint_4c : Integrable
      (fun y : EuclideanSpace ℝ (Fin p) ↦
        4 * ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i)) μ :=
    hint_sum_coord.const_mul 4
  have hint_4s : Integrable
      (fun y : EuclideanSpace ℝ (Fin p) ↦ 4 * (‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2)) μ :=
    hint_sq_term.const_mul 4
  have hint_4d : Integrable
      (fun y : EuclideanSpace ℝ (Fin p) ↦
        4 * ∑ i : Fin p,
          (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i +
            radialRatio p a b h (‖y‖ ^ 2))) μ :=
    hint_sum_diag.const_mul 4
  have hint_sum_eq' :
      (∫ y, 4 * ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) ∂μ) =
        ∫ y, 4 * ∑ i : Fin p,
          (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i +
            radialRatio p a b h (‖y‖ ^ 2)) ∂μ := by
    rw [integral_const_mul, hint_sum_eq, ← integral_const_mul]
  have hint_congr :
      (∫ y, ‖bayesEstimator p a b h y - β‖ ^ 2 ∂μ) =
        (∫ y, ‖y - β‖ ^ 2 ∂μ) +
          ((∫ y, 4 * ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) ∂μ) +
            (∫ y, 4 * (‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2) ∂μ)) := by
    calc
      (∫ y, ‖bayesEstimator p a b h y - β‖ ^ 2 ∂μ)
        = ∫ y, (‖y - β‖ ^ 2 +
            (4 * ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) +
              4 * (‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2))) ∂μ :=
            integral_congr_ae (ae_of_all _ hpoint_expand)
      _ = (∫ y, ‖y - β‖ ^ 2 ∂μ) +
            ∫ y, (4 * ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) +
              4 * (‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2)) ∂μ :=
            integral_add hint_id (hint_4c.add hint_4s)
      _ = (∫ y, ‖y - β‖ ^ 2 ∂μ) +
            ((∫ y, 4 * ∑ i : Fin p, (y i - β i) * (radialRatio p a b h (‖y‖ ^ 2) * y i) ∂μ) +
              ∫ y, 4 * (‖y‖ ^ 2 * radialRatio p a b h (‖y‖ ^ 2) ^ 2) ∂μ) := by
            rw [integral_add hint_4c hint_4s]
  rw [hint_congr, hint_sum_eq', ← integral_add hint_4d hint_4s]
  have hid_val : ∫ y : EuclideanSpace ℝ (Fin p), ‖y - β‖ ^ 2 ∂μ = p := by
    have hq := quadraticRisk_id p β
    rw [quadraticRisk_apply] at hq
    simpa [μ] using hq
  rw [hid_val]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hnorm_sum : (∑ i : Fin p, y i * y i) = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hdiag_eval :
      (∑ i : Fin p,
          (2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i + radialRatio p a b h (‖y‖ ^ 2))) =
        2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * ‖y‖ ^ 2 +
          (p : ℝ) * radialRatio p a b h (‖y‖ ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul_sum : (∑ i : Fin p, 2 * radialRatioDeriv p a b h (‖y‖ ^ 2) * y i * y i) =
        (2 * radialRatioDeriv p a b h (‖y‖ ^ 2)) * ∑ i : Fin p, y i * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul_sum, hnorm_sum]
  rw [hdiag_eval]
  have hm_pos : radialMarginal p a b h (‖y‖ ^ 2) ≠ 0 := (marginalDensity_pos H hfin y).ne'
  have hm'_neg : radialMarginalDeriv p a b h (‖y‖ ^ 2) ≠ 0 :=
    (radialMarginalDeriv_neg H hfin (‖y‖ ^ 2)).ne
  dsimp only [radialRatio, radialRatioDeriv]
  field_simp [hm_pos, hm'_neg]
  ring

/-- Pointwise SURE minimaxity criterion: if `\Delta(\|y\|^2 / 2) \ge 0` for all
`y \in \mathbb{R}^p`, then the (generalized) Bayes estimator `\hat{\beta}(y)` is minimax under
quadratic loss. -/
theorem isMinimaxGaussianMean_bayesEstimator_of_sure_nonneg {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hΔ : ∀ y : EuclideanSpace ℝ (Fin p), 0 ≤ sureDelta p a b h (‖y‖ ^ 2 / 2)) :
    IsMinimaxGaussianMean p (bayesEstimator p a b h) := by
  refine ⟨integrable_bayesEstimator_sub_norm_sq H hfin, fun β ↦ ?_⟩
  rw [quadraticRisk_bayesEstimator_eq H hfin β]
  have hint_nonpos : (∫ y,
      (radialMarginalDeriv p a b h (‖y‖ ^ 2) / radialMarginal p a b h (‖y‖ ^ 2)) *
        ((p : ℝ) -
          2 * ‖y‖ ^ 2 *
            (radialMarginalSecondDeriv p a b h (‖y‖ ^ 2) /
              (-radialMarginalDeriv p a b h (‖y‖ ^ 2))) +
          ‖y‖ ^ 2 *
            ((-radialMarginalDeriv p a b h (‖y‖ ^ 2)) /
              radialMarginal p a b h (‖y‖ ^ 2)))
      ∂(ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))) ≤ 0 := by
    refine integral_nonpos_of_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hm_pos : 0 < radialMarginal p a b h (‖y‖ ^ 2) := marginalDensity_pos H hfin y
    have hm'_neg : radialMarginalDeriv p a b h (‖y‖ ^ 2) < 0 :=
      radialMarginalDeriv_neg H hfin (‖y‖ ^ 2)
    have hfac_neg : radialMarginalDeriv p a b h (‖y‖ ^ 2) /
        radialMarginal p a b h (‖y‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hm'_neg.le hm_pos.le
    have hinner_eq :
        (p : ℝ) -
          2 * ‖y‖ ^ 2 *
            (radialMarginalSecondDeriv p a b h (‖y‖ ^ 2) /
              (-radialMarginalDeriv p a b h (‖y‖ ^ 2))) +
          ‖y‖ ^ 2 *
            ((-radialMarginalDeriv p a b h (‖y‖ ^ 2)) /
              radialMarginal p a b h (‖y‖ ^ 2)) =
          sureDelta p a b h (‖y‖ ^ 2 / 2) := by
      rw [sureDelta_apply, radialMarginal_apply, radialMarginalDeriv_apply,
        radialMarginalSecondDeriv_apply]
      set w := ‖y‖ ^ 2 / 2
      set c := (2 * Real.pi) ^ ((p : ℝ) / 2)
      have hc_ne : c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hexp_ne : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
      have hshift : ∀ r : ℝ,
          (∫ κ in (0 : ℝ)..1,
            κ ^ r * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) =
          Real.exp w *
            ∫ κ in (0 : ℝ)..1,
              Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ := by
        intro r
        rw [← intervalIntegral.integral_const_mul]
        congr 1 with κ
        have hexp : Real.exp (w * (1 - κ)) = Real.exp w * Real.exp (-κ * (‖y‖ ^ 2 / 2)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [w]
          ring
        rw [hexp]
        ring
      rw [hshift ((p : ℝ) / 2 + a + 1), hshift ((p : ℝ) / 2 + a),
        hshift ((p : ℝ) / 2 + a - 1)]
      set J0 := ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ
      set J1 := ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ
      set J2 := ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ
      have hJ0 : J0 ≠ 0 := by
        intro hzero
        rw [radialMarginal_apply] at hm_pos
        change (1 / c) * J0 > 0 at hm_pos
        rw [hzero, mul_zero] at hm_pos
        exact lt_irrefl 0 hm_pos
      have hJ1 : J1 ≠ 0 := by
        intro hzero
        rw [radialMarginalDeriv_apply] at hm'_neg
        change -(1 / (2 * c)) * J1 < 0 at hm'_neg
        rw [hzero, mul_zero] at hm'_neg
        exact lt_irrefl 0 hm'_neg
      have hw2 : ‖y‖ ^ 2 = 2 * w := by dsimp only [w]; ring
      rw [hw2]
      field_simp [hc_ne, hexp_ne, hJ0, hJ1]
      ring
    rw [hinner_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hfac_neg (hΔ y)
  linarith

end Papers.arxiv_2308_09339
