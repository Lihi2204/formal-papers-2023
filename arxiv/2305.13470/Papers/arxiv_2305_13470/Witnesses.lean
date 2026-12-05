module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_13470.LowDimInference
public import Papers.arxiv_2305_13470.PenalizedObjectives
public import Papers.arxiv_2305_13470.RegularizedCalculus
public import Papers.arxiv_2305_13470.SpatialPointProcesses

import PaperLib.Probability.PointProcess.ContinuumGibbs.Basic
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2305_13470.MainTheorem

/-!
# Intended-Domain Non-Vacuity Witnesses for `arxiv-2305.13470`

This module constructs genuine, non-degenerate, non-vacuity witnesses on
`ProbabilityTheory.PointConfig (EuclideanSpace ℝ (Fin 1))` satisfying all conditions
`(\mathcal{C}.1)`–`(\mathcal{C}.7)` and both oracle consistency and sparsity conclusions of
Theorem `\ref{thm}`:

1. `exists_inhomPoisson_penalizedPoissonObj_witness`: an inhomogeneous Poisson point process model
   on `ℝ^1` (`d = 1, p_n = 2, s_n = 1, \beta_0 = (0, 1)`) over expanding intervals `[0, 2(n+1)]`
   with spatially varying covariates `z_n(u) = e_0` on `[0, n+1)` and `e_1` on `[n+1, 2(n+1)]`,
   establishing joint non-vacuity of `penalizedPoissonObj_oracle_consistency_and_sparsity`.

## Main declarations

* `Papers.arxiv_2305_13470.exists_inhomPoisson_penalizedPoissonObj_witness`

## Source correspondence

Instantiates all hypotheses of Theorem `\ref{thm}` (Section 4.2, lines 354–417) of
`main.tex` (`arXiv:2305.13470v1`) on a genuine inhomogeneous
Poisson spatial point process model (see `PseudoWitness.lean` for the conditional-intensity
model).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-! ### 1. Shared 1D Euclidean Volume, Matrix Coercivity, and Asymptotic Helpers -/

section Helpers1D

private def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma isFiniteMeasure_restrict_e1 {W : Set (EuclideanSpace ℝ (Fin 1))}
    (hWb : IsBounded W) : IsFiniteMeasure (volume.restrict W) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  obtain ⟨r, hr⟩ := hWb.subset_closedBall 0
  exact (measure_mono hr).trans_lt (isCompact_closedBall 0 r).measure_lt_top

private def e1Icc (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | a ≤ u 0 ∧ u 0 ≤ b}

private def e1Ico (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | a ≤ u 0 ∧ u 0 < b}

private lemma measurableSet_e1Icc (a b : ℝ) : MeasurableSet (e1Icc a b) :=
  measurableSet_Icc.preimage finOneMeasEquiv.measurable

private lemma measurableSet_e1Ico (a b : ℝ) : MeasurableSet (e1Ico a b) :=
  measurableSet_Ico.preimage finOneMeasEquiv.measurable

private lemma isBounded_e1Icc (a b : ℝ) : IsBounded (e1Icc a b) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨max |a| |b|, fun u hu ↦ ?_⟩
  have ha : -max |a| |b| ≤ a := by
    have : -|a| ≤ a := neg_abs_le a
    linarith [le_max_left |a| |b|]
  have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
  have h1 : |u 0| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  exact h1

private lemma isBounded_e1Ico (a b : ℝ) : IsBounded (e1Ico a b) :=
  (isBounded_e1Icc a b).subset fun _ h ↦ ⟨h.1, h.2.le⟩

private lemma volume_e1Icc (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (e1Icc a b) = ENNReal.ofReal (b - a) := by
  rw [show e1Icc a b = finOneMeasEquiv ⁻¹' Icc a b from rfl,
    measurePreserving_finOneMeasEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]

private lemma volume_e1Ico (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (e1Ico a b) = ENNReal.ofReal (b - a) := by
  rw [show e1Ico a b = finOneMeasEquiv ⁻¹' Ico a b from rfl,
    measurePreserving_finOneMeasEquiv.measure_preimage measurableSet_Ico.nullMeasurableSet,
    Real.volume_Ico]

private lemma setIntegral_const_e1Icc (a b c : ℝ) (hab : a ≤ b) :
    ∫ _ in e1Icc a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real_def, volume_e1Icc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]

private lemma setIntegral_const_e1Ico (a b c : ℝ) (hab : a ≤ b) :
    ∫ _ in e1Ico a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real_def, volume_e1Ico, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]

private lemma setIntegral_e1Icc_split (a m b : ℝ) (ham : a ≤ m) (hmb : m ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 1) → E}
    (hf1 : IntegrableOn f (e1Ico a m) volume) (hf2 : IntegrableOn f (e1Icc m b) volume) :
    ∫ u in e1Icc a b, f u = (∫ u in e1Ico a m, f u) + ∫ u in e1Icc m b, f u := by
  have hunion : e1Icc a b = e1Ico a m ∪ e1Icc m b := by
    ext u
    simp only [e1Icc, e1Ico, mem_union, mem_ofPred_eq]
    constructor
    · intro ⟨ha, hb⟩
      rcases lt_or_ge (u 0) m with hm | hm
      · exact Or.inl ⟨ha, hm⟩
      · exact Or.inr ⟨hm, hb⟩
    · rintro (⟨ha, hm⟩ | ⟨hm, hb⟩)
      · exact ⟨ha, hm.le.trans hmb⟩
      · exact ⟨ham.trans hm, hb⟩
  have hdisj : Disjoint (e1Ico a m) (e1Icc m b) := by
    rw [Set.disjoint_left]
    intro u ⟨_, hm1⟩ ⟨hm2, _⟩
    linarith
  rw [hunion, setIntegral_union hdisj (measurableSet_e1Icc m b) hf1 hf2]

private lemma e1_dist_eq (u v : EuclideanSpace ℝ (Fin 1)) : dist u v = |u 0 - v 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    Real.sqrt_sq (abs_nonneg _)]
  rfl

private lemma e1_closedBall_eq_Icc (u : EuclideanSpace ℝ (Fin 1)) (R : ℝ) :
    Metric.closedBall u R = e1Icc (u 0 - R) (u 0 + R) := by
  ext v
  simp only [Metric.mem_closedBall, dist_comm, e1_dist_eq, abs_le, e1Icc, mem_ofPred_eq]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma erodedDomain_e1Icc (a b : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    erodedDomain (e1Icc a b) R = e1Icc (a + R) (b - R) := by
  ext u
  rw [mem_erodedDomain, e1_closedBall_eq_Icc u R]
  constructor
  · intro hsub
    have hlo : a ≤ (WithLp.toLp 2 (fun _ : Fin 1 ↦ u 0 - R)) 0 :=
      (hsub (show WithLp.toLp 2 (fun _ : Fin 1 ↦ u 0 - R) ∈ e1Icc (u 0 - R) (u 0 + R) from
        ⟨by simp, by simp; linarith⟩)).1
    have hhi : (WithLp.toLp 2 (fun _ : Fin 1 ↦ u 0 + R)) 0 ≤ b :=
      (hsub (show WithLp.toLp 2 (fun _ : Fin 1 ↦ u 0 + R) ∈ e1Icc (u 0 - R) (u 0 + R) from
        ⟨by simp; linarith, by simp⟩)).2
    have hlo' : a ≤ u 0 - R := by simpa using hlo
    have hhi' : u 0 + R ≤ b := by simpa using hhi
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩
    exact ⟨by linarith, by linarith⟩

private lemma nontrivial_e1 : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
  ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp at h0⟩⟩

private lemma nullSingleton_volume_e1 :
    NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have := nontrivial_e1
  exact ⟨fun x ↦ measure_singleton x⟩

private lemma nullSingleton_withDensity_e1 (g : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) :
    NullSingletonClass ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity g) := by
  have := nontrivial_e1
  refine ⟨fun x ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]

private lemma isLocallyFinite_withDensity_le {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {M : ℝ} (hρ_le : ∀ u, ρ u ≤ M) :
    IsLocallyFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
        (fun u ↦ ENNReal.ofReal (ρ u))) := by
  refine ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  refine (measure_mono Metric.ball_subset_closedBall).trans_lt ?_
  rw [withDensity_apply _ measurableSet_closedBall]
  have hle : (∫⁻ u in Metric.closedBall x 1, ENNReal.ofReal (ρ u)) ≤
      ∫⁻ _ in Metric.closedBall x 1, ENNReal.ofReal (max M 0) :=
    lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal ((hρ_le u).trans (le_max_left _ _))
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall x 1).measure_lt_top

private lemma e2_norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma le_of_matrix_two_posDef_diag (a b : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    min a b ≤ a * (v 0) ^ 2 + b * (v 1) ^ 2 := by
  have hv2 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
    rw [← e2_norm_sq_eq, hv, one_pow]
  have h1 : min a b * ((v 0) ^ 2 + (v 1) ^ 2) ≤ a * (v 0) ^ 2 + b * (v 1) ^ 2 := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  simpa [hv2] using h1

private lemma two_by_two_matrix_quadForm {a b c d : ℝ} (v : EuclideanSpace ℝ (Fin 2)) :
    v.ofLp ⬝ᵥ (!![a, b; c, d]).mulVec v.ofLp =
      a * (v 0) ^ 2 + (b + c) * (v 0) * (v 1) + d * (v 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma le_of_matrix_rank_one_plus_diag (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    (1 / 3 : ℝ) * min q (1 - q) ≤
      q * (v 0) ^ 2 + 2 * q * (v 0) * (v 1) + (v 1) ^ 2 := by
  have hv2 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
    rw [← e2_norm_sq_eq, hv, one_pow]
  have hsum : q * (v 0) ^ 2 + 2 * q * (v 0) * (v 1) + (v 1) ^ 2 =
      q * (v 0 + v 1) ^ 2 + (1 - q) * (v 1) ^ 2 := by ring
  rw [hsum]
  have hpoly : (1 / 3 : ℝ) * ((v 0) ^ 2 + (v 1) ^ 2) ≤ (v 0 + v 1) ^ 2 + (v 1) ^ 2 := by
    have hsq2 : 0 ≤ 2 * (v 0 + (3 / 2 : ℝ) * v 1) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2 := by positivity
    linarith
  rw [hv2, mul_one] at hpoly
  calc
    (1 / 3 : ℝ) * min q (1 - q) ≤ min q (1 - q) * ((v 0 + v 1) ^ 2 + (v 1) ^ 2) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hpoly (le_min hq0.le (by linarith))
    _ = min q (1 - q) * (v 0 + v 1) ^ 2 + min q (1 - q) * (v 1) ^ 2 := mul_add _ _ _
    _ ≤ q * (v 0 + v 1) ^ 2 + (1 - q) * (v 1) ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

private lemma maxActiveWeight_two_one (τ : Fin 2 → ℝ) :
    maxActiveWeight 2 1 τ = τ 1 := by
  rw [maxActiveWeight_def]
  have hs : (Finset.univ.filter fun j : Fin 2 ↦ 2 - 1 ≤ j.1) = {1} := by
    ext j; fin_cases j <;> simp
  simp_rw [hs]
  simp

private lemma minInactiveWeight_two_one (τ : Fin 2 → ℝ) :
    minInactiveWeight 2 1 τ = τ 0 := by
  rw [minInactiveWeight_def]
  have hs : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 2 - 1) = {0} := by
    ext j; fin_cases j <;> simp
  simp_rw [hs]
  simp

private lemma witness_tau_C7 {μ : ℕ → ℝ} (hμ : Tendsto μ atTop atTop)
    (τ : ℕ → Fin 2 → ℝ)
    (hτ0 : ∀ᶠ n in atTop, τ n 0 = μ n ^ (-(1 / 4 : ℝ)))
    (hτ1 : ∀ᶠ n in atTop, τ n 1 = μ n ^ (-(3 / 4 : ℝ))) :
    IsLittleOInProb (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun n _ ↦ maxActiveWeight 2 1 (τ n) * Real.sqrt (1 * μ n / 2)) (fun _ ↦ 1) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.dirac () : Measure Unit).real
        {(_ : Unit) | 1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / μ n) ≥
          ε * minInactiveWeight 2 1 (τ n)}) atTop (𝓝 0)) := by
  have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
  constructor
  · have h_ev : (fun n ↦ maxActiveWeight 2 1 (τ n) * Real.sqrt (1 * μ n / 2)) =ᶠ[atTop]
        fun n ↦ Real.sqrt (1 / 2) * μ n ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [hμ_pos, hτ1] with n hμn hn1
      rw [maxActiveWeight_two_one, hn1, Real.sqrt_eq_rpow,
        show (1 : ℝ) * μ n / 2 = (1 / 2 : ℝ) * μ n by ring,
        Real.mul_rpow (by positivity) hμn.le, Real.sqrt_eq_rpow]
      calc
        μ n ^ (-(3 / 4 : ℝ)) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * μ n ^ (1 / 2 : ℝ))
            = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (μ n ^ (-(3 / 4 : ℝ)) * μ n ^ (1 / 2 : ℝ)) := by ring
        _ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * μ n ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hμn]
            norm_num
    have hlim : Tendsto (fun n ↦ |maxActiveWeight 2 1 (τ n) * Real.sqrt (1 * μ n / 2)| / 1)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ maxActiveWeight 2 1 (τ n) * Real.sqrt (1 * μ n / 2))
          atTop (𝓝 0) := by
        refine Tendsto.congr' h_ev.symm ?_
        have ht := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp hμ
        simpa using ht.const_mul (Real.sqrt (1 / 2))
      simpa using h0.abs.div_const 1
    exact isLittleOInProb_of_tendsto_zero _ hlim (Eventually.of_forall fun _ ↦ one_pos)
  · intro ε hε
    have hlim : Tendsto (fun n ↦ Real.sqrt ((2 : ℝ) ^ 2 / μ n) / (μ n ^ (-(1 / 4 : ℝ))))
        atTop (𝓝 0) := by
      have heq : (fun n ↦ Real.sqrt ((2 : ℝ) ^ 2 / μ n) / (μ n ^ (-(1 / 4 : ℝ)))) =ᶠ[atTop]
          fun n ↦ 2 * μ n ^ (-(1 / 4 : ℝ)) := by
        filter_upwards [hμ_pos] with n hμn
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow,
          div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hμn.le, ← Real.rpow_neg hμn.le,
          neg_neg]
        calc
          2 * μ n ^ (-(1 / 2 : ℝ)) * μ n ^ (1 / 4 : ℝ) =
              2 * (μ n ^ (-(1 / 2 : ℝ)) * μ n ^ (1 / 4 : ℝ)) := by ring
          _ = 2 * μ n ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_add hμn]
              norm_num
      refine Tendsto.congr' heq.symm ?_
      have ht := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp hμ
      simpa using ht.const_mul (2 : ℝ)
    have hev : (fun n ↦ (Measure.dirac () : Measure Unit).real
        {(_ : Unit) | 1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / μ n) ≥
          ε * minInactiveWeight 2 1 (τ n)}) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [hμ_pos, hτ0, hlim.eventually (gt_mem_nhds hε)] with n hμn hn0 hlt
      have hnot : ¬ (Real.sqrt ((2 : ℝ) ^ 2 / μ n) ≥ ε * minInactiveWeight 2 1 (τ n)) := by
        rw [minInactiveWeight_two_one, hn0]
        have hpos : 0 < μ n ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hμn _
        have hmul := (div_lt_iff₀ hpos).mp hlt
        linarith
      have hemp : {(_ : Unit) | 1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / μ n) ≥
          ε * minInactiveWeight 2 1 (τ n)} = ∅ := by
        ext _; exact ⟨fun h ↦ hnot h.2, False.elim⟩
      rw [hemp, measureReal_empty]
    exact tendsto_const_nhds.congr' hev.symm

end Helpers1D

/-! ### 2. Witness 1: Inhomogeneous Poisson Point Process (`penalizedPoissonObj`) -/

section PoissonWitness

private def pCov (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  if u 0 < (n : ℝ) + 1 then
    WithLp.toLp 2 ![1, 0]
  else
    WithLp.toLp 2 ![0, 1]

private def pBeta0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private def pDom (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  e1Icc 0 (2 * ((n : ℝ) + 1))

private def pMu (n : ℕ) : ℝ :=
  (1 + Real.exp 1) * ((n : ℝ) + 1)

private def pIntens (n : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  expIntensity (pCov n) pBeta0

private def pMeas (n : ℕ) : Measure (PointConfig (EuclideanSpace ℝ (Fin 1))) :=
  poissonConfigMeasure 1
    ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
      fun u ↦ ENNReal.ofReal (pIntens n u))

private lemma isBounded_pDom (n : ℕ) : IsBounded (pDom n) :=
  isBounded_e1Icc 0 (2 * ((n : ℝ) + 1))

private lemma measurableSet_pDom (n : ℕ) : MeasurableSet (pDom n) :=
  measurableSet_e1Icc 0 (2 * ((n : ℝ) + 1))

private lemma volume_pDom_lt_top (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (pDom n) < ∞ := by
  have := isFiniteMeasure_restrict_e1 (isBounded_pDom n)
  have hlt : (volume.restrict (pDom n)) univ < ∞ := measure_lt_top _ univ
  simpa [Measure.restrict_apply_univ] using hlt

private lemma measurable_pCov (n : ℕ) : Measurable (pCov n) := by
  have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin 1) | u 0 < (n : ℝ) + 1} :=
    measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurable_const
  exact Measurable.ite hm measurable_const measurable_const

private lemma measurable_pIntens (n : ℕ) : Measurable (pIntens n) :=
  measurable_expIntensity (measurable_pCov n) pBeta0

private lemma pIntens_nonneg (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) : 0 ≤ pIntens n u :=
  expIntensity_nonneg _ _ _

private lemma norm_pCov_eq_one (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) : ‖pCov n u‖ = 1 := by
  dsimp only [pCov]
  split_ifs
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]

private lemma inner_pBeta0_pCov (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) :
    ⟪pBeta0, pCov n u⟫_ℝ = if u 0 < (n : ℝ) + 1 then 0 else 1 := by
  dsimp only [pBeta0, pCov]
  split_ifs
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num

private lemma pIntens_eq (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) :
    pIntens n u = if u 0 < (n : ℝ) + 1 then 1 else Real.exp 1 := by
  simp only [pIntens, expIntensity_apply, inner_pBeta0_pCov]
  split_ifs <;> simp

private lemma pIntens_le_exp_one (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) :
    pIntens n u ≤ Real.exp 1 := by
  rw [pIntens_eq]
  split_ifs
  · exact Real.one_le_exp zero_le_one
  · exact le_rfl

private lemma locallyIntegrable_pIntens (n : ℕ) : LocallyIntegrable (pIntens n) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have hf_m : AEStronglyMeasurable (pIntens n) (volume.restrict K) :=
    (measurable_pIntens n).aestronglyMeasurable
  have := isFiniteMeasure_restrict_e1 hK.isBounded
  refine Integrable.of_bound hf_m (Real.exp 1) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (pIntens_nonneg n u)]
  exact pIntens_le_exp_one n u

private lemma integral_pIntens_pDom (n : ℕ) :
    ∫ u in pDom n, pIntens n u = pMu n := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hn2 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hi1 : IntegrableOn (pIntens n) (e1Ico 0 ((n : ℝ) + 1)) volume := by
    have := isFiniteMeasure_restrict_e1 (isBounded_e1Ico 0 ((n : ℝ) + 1))
    exact Integrable.of_bound (measurable_pIntens n).aestronglyMeasurable
      (Real.exp 1) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (pIntens_nonneg n u)]
        exact pIntens_le_exp_one n u)
  have hi2 : IntegrableOn (pIntens n) (e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))) volume := by
    have := isFiniteMeasure_restrict_e1 (isBounded_e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))
    exact Integrable.of_bound (measurable_pIntens n).aestronglyMeasurable
      (Real.exp 1) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (pIntens_nonneg n u)]
        exact pIntens_le_exp_one n u)
  rw [show pDom n = e1Icc 0 (2 * ((n : ℝ) + 1)) from rfl,
    setIntegral_e1Icc_split 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)) hn1 hn2 hi1 hi2]
  have h_left : ∫ u in e1Ico 0 ((n : ℝ) + 1), pIntens n u =
      ∫ _ in e1Ico 0 ((n : ℝ) + 1), (1 : ℝ) :=
    setIntegral_congr_fun (measurableSet_e1Ico 0 _) fun u hu ↦ by
      rw [pIntens_eq]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hu.2).elim
  have h_right : ∫ u in e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), pIntens n u =
      ∫ _ in e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), Real.exp 1 :=
    setIntegral_congr_fun (measurableSet_e1Icc _ _) fun u hu ↦ by
      rw [pIntens_eq]
      exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hu.1 hlt).elim
  rw [h_left, h_right, setIntegral_const_e1Ico 0 _ 1 hn1, setIntegral_const_e1Icc _ _ _ hn2]
  dsimp only [pMu]
  ring

private lemma pMu_pos (n : ℕ) : 0 < pMu n := by
  dsimp only [pMu]
  positivity

private lemma tendsto_pMu : Tendsto pMu atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact h1.const_mul_atTop (by positivity : 0 < 1 + Real.exp 1)

private lemma pHessian_quad (n : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    v.ofLp ⬝ᵥ (poissonHessian (pDom n) (pCov n) pBeta0).mulVec v.ofLp =
      ((n : ℝ) + 1) * (v 0) ^ 2 + Real.exp 1 * ((n : ℝ) + 1) * (v 1) ^ 2 := by
  rw [quadForm_poissonHessian_eq (isBounded_pDom n) (measurableSet_pDom n)
    (measurable_pCov n) ⟨1, zero_le_one, fun u _ ↦ (norm_pCov_eq_one n u).le⟩ pBeta0 v]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hn2 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u ↦ ⟪v, pCov n u⟫_ℝ ^ 2 * expIntensity (pCov n) pBeta0 u
  have hf_m : Measurable f :=
    (((continuous_const.inner continuous_id).measurable.comp (measurable_pCov n)).pow_const 2).mul
      (measurable_expIntensity (measurable_pCov n) pBeta0)
  have hf_bdd : ∀ u, ‖f u‖ ≤ ‖v‖ ^ 2 * Real.exp 1 := fun u ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (expIntensity_nonneg _ _ _))]
    have h1 : ⟪v, pCov n u⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hc := (abs_real_inner_le_norm v (pCov n u)).trans_eq (by rw [norm_pCov_eq_one, mul_one])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    exact mul_le_mul h1 (pIntens_le_exp_one n u) (expIntensity_nonneg _ _ _) (sq_nonneg _)
  have hi1 : IntegrableOn f (e1Ico 0 ((n : ℝ) + 1)) volume := by
    have := isFiniteMeasure_restrict_e1 (isBounded_e1Ico 0 ((n : ℝ) + 1))
    exact Integrable.of_bound hf_m.aestronglyMeasurable _ (Eventually.of_forall hf_bdd)
  have hi2 : IntegrableOn f (e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))) volume := by
    have := isFiniteMeasure_restrict_e1 (isBounded_e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))
    exact Integrable.of_bound hf_m.aestronglyMeasurable _ (Eventually.of_forall hf_bdd)
  change ∫ u in e1Icc 0 (2 * ((n : ℝ) + 1)), f u = _
  rw [setIntegral_e1Icc_split 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)) hn1 hn2 hi1 hi2]
  have hl : ∫ u in e1Ico 0 ((n : ℝ) + 1), f u = ∫ _ in e1Ico 0 ((n : ℝ) + 1), (v 0) ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_e1Ico 0 _) fun u hu ↦ ?_
    simp only [f, pCov, hu.2, ↓reduceIte, expIntensity_apply, pBeta0,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hr : ∫ u in e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), f u =
      ∫ _ in e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), Real.exp 1 * (v 1) ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_e1Icc _ _) fun u hu ↦ ?_
    have hnot : ¬ (u 0 < (n : ℝ) + 1) := not_lt.mpr hu.1
    simp only [f, pCov, hnot, ↓reduceIte, expIntensity_apply, pBeta0,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  rw [hl, hr, setIntegral_const_e1Ico 0 _ _ hn1, setIntegral_const_e1Icc _ _ _ hn2]
  ring

private lemma poissonWitness_score_second_moment (n : ℕ) :
    Integrable (fun ω ↦ ‖poissonScore (pDom n) (pCov n) pBeta0 ω‖ ^ 2) (pMeas n) ∧
      ∫ ω, ‖poissonScore (pDom n) (pCov n) pBeta0 ω‖ ^ 2 ∂(pMeas n) = pMu n := by
  let Λ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
      fun u ↦ ENNReal.ofReal (pIntens n u)
  have : IsLocallyFiniteMeasure Λ := isLocallyFinite_withDensity_le (pIntens_le_exp_one n)
  have : NullSingletonClass Λ := nullSingleton_withDensity_e1 _
  have hprm : IsPoissonRandomMeasure (pMeas n) PointConfig.toMeasure Λ := by
    simpa [pMeas, one_smul] using isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 Λ
  have : IsProbabilityMeasure (pMeas n) := hprm.isProbabilityMeasure
  have hDb := isBounded_pDom n
  have hDm := measurableSet_pDom n
  have := isFiniteMeasure_restrict_e1 hDb
  have hvol := volume_pDom_lt_top n
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun k u ↦ (pDom n).indicator (fun x ↦ pCov n x k) u
  have hf_m (k : Fin 2) : Measurable (f k) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).measurable.comp (measurable_pCov n)).indicator
      hDm
  have hf_le (k : Fin 2) (u : EuclideanSpace ℝ (Fin 1)) : |f k u| ≤ 1 := by
    by_cases hu : u ∈ pDom n
    · simp only [f, indicator_of_mem hu]
      exact (show |pCov n u k| ≤ ‖pCov n u‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pCov n u) k).trans_eq
        (norm_pCov_eq_one n u)
    · simp [f, hu]
  have hf_int (k : Fin 2) : Integrable (f k) Λ := by
    refine ⟨(hf_m k).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_pIntens n).ennreal_ofReal (hf_m k).eNorm]
    have hpt (u : EuclideanSpace ℝ (Fin 1)) :
        ENNReal.ofReal (pIntens n u) * ‖f k u‖ₑ ≤
          (pDom n).indicator (fun _ ↦ ENNReal.ofReal (Real.exp 1)) u := by
      by_cases hu : u ∈ pDom n
      · simp only [indicator_of_mem hu, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul (pIntens_nonneg n u)]
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_of_le_one_right (pIntens_nonneg n u) (hf_le k u)).trans
            (pIntens_le_exp_one n u))
      · simp [f, hu]
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_indicator hDm, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  have hf2_int (k : Fin 2) : Integrable (fun u ↦ f k u ^ 2) Λ := by
    refine ⟨((hf_m k).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_pIntens n).ennreal_ofReal
        ((hf_m k).pow_const 2).eNorm]
    have hpt (u : EuclideanSpace ℝ (Fin 1)) :
        ENNReal.ofReal (pIntens n u) * ‖f k u ^ 2‖ₑ ≤
          (pDom n).indicator (fun _ ↦ ENNReal.ofReal (Real.exp 1)) u := by
      by_cases hu : u ∈ pDom n
      · rw [indicator_of_mem hu, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (f k u)),
          ← ENNReal.ofReal_mul (pIntens_nonneg n u)]
        have hsq : f k u ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hf_le k u)
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_of_le_one_right (pIntens_nonneg n u) hsq).trans (pIntens_le_exp_one n u))
      · simp [f, hu]
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_indicator hDm, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  have hscore_k (k : Fin 2) (ω : PointConfig (EuclideanSpace ℝ (Fin 1))) :
      poissonScore (pDom n) (pCov n) pBeta0 ω k =
        (∫ x, f k x ∂ω.toMeasure) - ∫ x, f k x ∂Λ := by
    have hω_fin : ω.toMeasure (pDom n) < ∞ := by
      rw [ω.toMeasure_apply hDm]
      exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hDb))
    have hω_int : Integrable (f k) ω.toMeasure := by
      refine ⟨(hf_m k).aestronglyMeasurable, ?_⟩
      have hpt (u : EuclideanSpace ℝ (Fin 1)) :
          ‖f k u‖ₑ ≤ (pDom n).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
        by_cases hu : u ∈ pDom n
        · simp only [indicator_of_mem hu, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.mpr (hf_le k u)
        · simp [f, hu]
      refine (lintegral_mono hpt).trans_lt ?_
      rw [lintegral_indicator hDm, setLIntegral_const, one_mul]
      exact hω_fin
    have hto := ω.integral_toMeasure (hf_m k) hω_int
    have htsum_eq : ∑' x : ω.pts, f k x.1 = ∑' u : ↑(ω.pts ∩ pDom n), pCov n u.1 k := by
      have heq_f : (fun x : ω.pts ↦ f k x.1) =
          {x : ω.pts | x.1 ∈ pDom n}.indicator (fun x : ω.pts ↦ pCov n x.1 k) := by
        ext x; by_cases hx : x.1 ∈ pDom n <;> simp [f, hx]
      rw [heq_f, ← tsum_subtype {x : ω.pts | x.1 ∈ pDom n} (fun x : ω.pts ↦ pCov n x.1 k)]
      let e : {x : ω.pts | x.1 ∈ pDom n} ≃ ↑(ω.pts ∩ pDom n) :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.tsum_eq (fun u : ↑(ω.pts ∩ pDom n) ↦ pCov n u.1 k)
    have hΛ_eq : ∫ x, f k x ∂Λ = ∫ u in pDom n, Real.exp ⟪pBeta0, pCov n u⟫_ℝ * pCov n u k := by
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_pIntens n).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have heq : (fun u ↦ (ENNReal.ofReal (pIntens n u)).toReal • f k u) =
          (pDom n).indicator (fun u ↦ Real.exp ⟪pBeta0, pCov n u⟫_ℝ * pCov n u k) := by
        ext u
        by_cases hu : u ∈ pDom n
        · simp [f, hu, pIntens, expIntensity_apply,
            ENNReal.toReal_ofReal (Real.exp_pos _).le]
        · simp [f, hu]
      rw [heq, integral_indicator hDm]
    have hsum_k : (∑' u : ↑(ω.pts ∩ pDom n), pCov n u.1) k =
        ∑' u : ↑(ω.pts ∩ pDom n), pCov n u.1 k := by
      have := (ω.finite_inter hDb).fintype
      let pk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) k
      rw [tsum_fintype, tsum_fintype]
      simpa only [pk, PiLp.proj_apply] using
        map_sum pk (fun b : ↑(ω.pts ∩ pDom n) ↦ pCov n b.1) Finset.univ
    have hsmul_k : (∫ u in pDom n, Real.exp ⟪pBeta0, pCov n u⟫_ℝ • pCov n u) k =
        ∫ u in pDom n, Real.exp ⟪pBeta0, pCov n u⟫_ℝ * pCov n u k := by
      have hint_smul : Integrable (fun u ↦ Real.exp ⟪pBeta0, pCov n u⟫_ℝ • pCov n u)
          (volume.restrict (pDom n)) := by
        refine Integrable.of_bound
          ((Real.continuous_exp.measurable.comp
            ((continuous_const.inner continuous_id).measurable.comp
              (measurable_pCov n))).aestronglyMeasurable.smul
            (measurable_pCov n).aestronglyMeasurable)
          (Real.exp 1) (Eventually.of_forall fun u ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pCov_eq_one, mul_one]
        exact pIntens_le_exp_one n u
      let pk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) k
      have hpk := pk.integral_comp_comm hint_smul
      simp only [pk, PiLp.proj_apply] at hpk
      rw [← hpk]
      exact setIntegral_congr_fun hDm fun u _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
    rw [poissonScore_apply, PiLp.sub_apply, hsum_k, hsmul_k, hto, htsum_eq, hΛ_eq]
  have hi (k : Fin 2) :
      Integrable (fun ω ↦ (poissonScore (pDom n) (pCov n) pBeta0 ω k) ^ 2) (pMeas n) := by
    simpa only [hscore_k k, sq] using
      hprm.integrable_sub_mul_sub (hf_m k) (hf_m k) (hf_int k) (hf_int k) (hf2_int k) (hf2_int k)
  have hnorm_eq : (fun ω ↦ ‖poissonScore (pDom n) (pCov n) pBeta0 ω‖ ^ 2) =
      fun ω ↦ (poissonScore (pDom n) (pCov n) pBeta0 ω 0) ^ 2 +
        (poissonScore (pDom n) (pCov n) pBeta0 ω 1) ^ 2 :=
    funext fun ω ↦ e2_norm_sq_eq _
  refine ⟨by rw [hnorm_eq]; exact (hi 0).add (hi 1), ?_⟩
  rw [hnorm_eq, integral_add (hi 0) (hi 1)]
  have hvar (k : Fin 2) :
      ∫ ω, (poissonScore (pDom n) (pCov n) pBeta0 ω k) ^ 2 ∂(pMeas n) =
        ∫ x, f k x ^ 2 ∂Λ := by
    simpa only [hscore_k k, sq] using
      hprm.integral_sub_mul_sub (hf_m k) (hf_m k) (hf_int k) (hf_int k) (hf2_int k) (hf2_int k)
  rw [hvar 0, hvar 1, ← integral_add (hf2_int 0) (hf2_int 1)]
  have hsum_sq : (fun u ↦ f 0 u ^ 2 + f 1 u ^ 2) = (pDom n).indicator (fun _ ↦ 1) := by
    ext u
    by_cases hu : u ∈ pDom n
    · simp only [f, indicator_of_mem hu]
      rw [← e2_norm_sq_eq (pCov n u), norm_pCov_eq_one, one_pow]
    · simp [f, hu]
  rw [hsum_sq, integral_withDensity_eq_integral_toReal_smul (measurable_pIntens n).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq :
      (fun u ↦ (ENNReal.ofReal (pIntens n u)).toReal • (pDom n).indicator (fun _ ↦ (1 : ℝ)) u) =
      (pDom n).indicator (pIntens n) := by
    ext u
    by_cases hu : u ∈ pDom n
    · simp [hu, ENNReal.toReal_ofReal (pIntens_nonneg n u)]
    · simp [hu]
  rw [heq, integral_indicator hDm, integral_pIntens_pDom]

/-- **Intended-domain non-vacuity witness for
`penalizedPoissonObj_oracle_consistency_and_sparsity`**: on
`PointConfig (EuclideanSpace ℝ (Fin 1))` with `p_n = 2`, `s_n = 1`, `\beta_0 = (0, 1)`,
expanding domains `D_n = [0, 2(n+1)]`, spatially varying covariates `z_n(u) = e_0` on `[0, n+1)` and
`e_1` on `[n+1, 2(n+1)]`, inhomogeneous Poisson point process `P_n`,
`\mu_n = (1 + e)(n+1)`, and tuning weights `\tau_n = (\mu_n^{-1/4}, \mu_n^{-3/4})`, every condition
of Theorem `\ref{thm}` (including `\mu_n = \mathbb{E}[N(D_n)]`, `HasIntensityFun`,
`IsInhomPoissonPointProcess`, `(\mathcal{C}.2)`–`(\mathcal{C}.7)`) holds jointly with
`O_P(\sqrt{p_n / \mu_n})` consistency and `P(\hat\beta_{n,0} = 0) → 1` oracle sparsity. -/
theorem exists_inhomPoisson_penalizedPoissonObj_witness :
    ∃ (P : (n : ℕ) → Measure (PointConfig (EuclideanSpace ℝ (Fin 1))))
      (_ : ∀ n, IsProbabilityMeasure (P n))
      (D : ℕ → Set (EuclideanSpace ℝ (Fin 1))) (p s : ℕ → ℕ)
      (z : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (p n)))
      (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n)))
      (μ : ℕ → ℝ) (τ : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → Fin (p n) → ℝ)
      (β_hat : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin (p n))),
      (∀ n, IsInhomPoissonPointProcess (P n) univ (expIntensity (z n) (β₀ n)) ∧
        HasIntensityFun (P n) 1 (fun v ↦ ENNReal.ofReal (expIntensity (z n) (β₀ n) (v 0))) ∧
        μ n = ∫ ω, (windowCount (D n) ω : ℝ) ∂(P n)) ∧
      (∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0) ∧
      (∀ n ω, IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β ω) univ
        (β_hat n ω)) ∧
      (IsBigOInProb P (fun n ω ↦ β_hat n ω - β₀ n) (fun n ↦ Real.sqrt ((p n : ℝ) / μ n)) ∧
        Tendsto (fun n ↦ (P n).real
          {ω | ∀ j : Fin (p n), j.1 < p n - s n → β_hat n ω j = 0}) atTop (𝓝 1)) := by
  classical
  let τseq : ℕ → Fin 2 → ℝ := fun n j ↦
    if j = 0 then (pMu n) ^ (-(1 / 4 : ℝ)) else (pMu n) ^ (-(3 / 4 : ℝ))
  let Q : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ω β ↦ penalizedPoissonObj (pDom n) (pCov n) (pMu n) (τseq n) β ω
  let β_hat : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ if h : ∃ β, IsMaxOn (Q n ω) univ β then Classical.choose h else 0
  have hProb : ∀ n, IsProbabilityMeasure (pMeas n) := fun n ↦ by
    have : IsLocallyFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
        fun u ↦ ENNReal.ofReal (pIntens n u)) :=
      isLocallyFinite_withDensity_le (pIntens_le_exp_one n)
    have : NullSingletonClass ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
        fun u ↦ ENNReal.ofReal (pIntens n u)) := nullSingleton_withDensity_e1 _
    change IsProbabilityMeasure (poissonConfigMeasure 1 _)
    infer_instance
  refine ⟨pMeas, hProb, pDom, fun _ ↦ 2, fun _ ↦ 1, pCov, fun _ ↦ pBeta0, pMu,
    fun n _ ↦ τseq n, β_hat, ?_, ?_, ?_⟩
  · intro n
    have hloc := locallyIntegrable_pIntens n
    have hnn : ∀ u ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), 0 ≤ pIntens n u :=
      fun u _ ↦ pIntens_nonneg n u
    have hpois : IsInhomPoissonPointProcess (pMeas n) univ (pIntens n) := by
      simpa only [pMeas, Measure.restrict_univ] using
        isInhomPoissonPointProcess_poissonConfigMeasure hloc hnn
    have hint : HasIntensityFun (pMeas n) 1
        (fun v ↦ ENNReal.ofReal (pIntens n (v 0))) := by
      have h0 := hasIntensityFun_poissonConfigMeasure hloc (measurable_pIntens n) 1
      simpa only [Fin.prod_univ_one, pMeas, pIntens] using h0
    have hmu : pMu n = ∫ ω, (windowCount (pDom n) ω : ℝ) ∂(pMeas n) := by
      rw [expectedWindowCount_eq_integral_expIntensity (isBounded_pDom n)
        (measurableSet_pDom n) (measurable_pCov n)
        ⟨1, zero_le_one, fun u _ ↦ (norm_pCov_eq_one n u).le⟩ hint]
      exact (integral_pIntens_pDom n).symm
    exact ⟨hpois, hint, hmu⟩
  · refine Eventually.of_forall fun n (j : Fin 2) hj ↦ ?_
    fin_cases j
    · simp [pBeta0]
    · simp at hj
  · have hDb : ∀ᶠ n : ℕ in atTop, IsBounded (pDom n) := Eventually.of_forall isBounded_pDom
    have hDm : ∀ᶠ n : ℕ in atTop, MeasurableSet (pDom n) := Eventually.of_forall measurableSet_pDom
    have hz_m : ∀ᶠ n : ℕ in atTop, Measurable (pCov n) := Eventually.of_forall measurable_pCov
    have hz_b : ∀ᶠ n : ℕ in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ pDom n, ‖pCov n u‖ ≤ B :=
      Eventually.of_forall fun n ↦ ⟨1, zero_le_one, fun u _ ↦ (norm_pCov_eq_one n u).le⟩
    have hs_le : ∀ᶠ n : ℕ in atTop, (1 : ℕ) ≤ 2 := Eventually.of_forall fun _ ↦ by norm_num
    have hzero : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 2, j.1 < 2 - 1 → pBeta0 j = 0 := by
      refine Eventually.of_forall fun n (j : Fin 2) hj ↦ ?_
      fin_cases j
      · simp [pBeta0]
      · simp at hj
    have hτ_nn : ∀ᶠ n : ℕ in atTop, ∀ (_ : PointConfig (EuclideanSpace ℝ (Fin 1))) j,
        0 ≤ τseq n j :=
      Eventually.of_forall fun n _ j ↦ by
        dsimp only [τseq]
        split_ifs <;> exact Real.rpow_nonneg (pMu_pos n).le _
    have hC3 : IsBigOInProb pMeas (fun n ω ↦ poissonScore (pDom n) (pCov n) pBeta0 ω)
        (fun n ↦ Real.sqrt (((2 : ℕ) : ℝ) * pMu n)) := by
      refine isBigOInProb_of_integral_norm_sq_le
        (Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (mul_pos (by norm_num) (pMu_pos n)))
        (Eventually.of_forall fun n ↦ (poissonWitness_score_second_moment n).1)
        ⟨1, zero_le_one, Eventually.of_forall fun n ↦ ?_⟩
      rw [(poissonWitness_score_second_moment n).2,
        Real.sq_sqrt (mul_nonneg (by norm_num) (pMu_pos n).le)]
      have hm := pMu_pos n
      norm_num
      linarith
    have hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, ∀ ϕ : EuclideanSpace ℝ (Fin 2), ‖ϕ‖ = 1 →
        α ≤ (pMu n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (pDom n) (pCov n) pBeta0).mulVec ϕ.ofLp) := by
      refine ⟨(1 + Real.exp 1)⁻¹, by positivity, Eventually.of_forall fun n ϕ hϕ ↦ ?_⟩
      rw [pHessian_quad n ϕ]
      have hmin : (1 : ℝ) ≤ min 1 (Real.exp 1) := le_min le_rfl (Real.one_le_exp zero_le_one)
      have hdiag := le_of_matrix_two_posDef_diag 1 (Real.exp 1) ϕ hϕ
      have heq : (pMu n)⁻¹ * (((n : ℝ) + 1) * (ϕ 0) ^ 2 + Real.exp 1 * ((n : ℝ) + 1) * (ϕ 1) ^ 2) =
          (1 + Real.exp 1)⁻¹ * (1 * (ϕ 0) ^ 2 + Real.exp 1 * (ϕ 1) ^ 2) := by
        dsimp only [pMu]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have he : 1 + Real.exp 1 ≠ 0 := by positivity
        field_simp
      rw [heq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmin.trans hdiag) (by
        have hpos : 0 ≤ 1 + Real.exp 1 := add_nonneg zero_le_one (Real.exp_pos 1).le
        exact inv_nonneg.mpr hpos)
    have hC5 : Tendsto (fun n ↦ ((2 : ℕ) : ℝ) ^ 4 / pMu n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_pMu
    have hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        cubicIntSup (pDom n) (pCov n) pBeta0 (K * Real.sqrt ((2 : ℕ) / pMu n)) ≤
          C * ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * pMu n := by
      intro K hK
      have h_rad_ev : ∀ᶠ n in atTop, K * Real.sqrt ((2 : ℝ) / pMu n) ≤ 1 := by
        have ht : Tendsto (fun n ↦ K * Real.sqrt ((2 : ℝ) / pMu n)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n ↦ (2 : ℝ) / pMu n) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_pMu
          have hs := (Real.continuous_sqrt.tendsto 0).comp h0
          rw [Real.sqrt_zero] at hs
          simpa using hs.const_mul K
        exact ht.eventually (Iic_mem_nhds zero_lt_one)
      refine ⟨Real.exp 1, (Real.exp_pos 1).le, ?_⟩
      filter_upwards [h_rad_ev] with n hn
      have hr0 : 0 ≤ K * Real.sqrt ((2 : ℕ) / pMu n) :=
        mul_nonneg hK.le (Real.sqrt_nonneg _)
      have h_sup : cubicIntSup (pDom n) (pCov n) pBeta0 (K * Real.sqrt ((2 : ℕ) / pMu n)) ≤
          Real.exp 1 * pMu n := by
        refine csSup_le ⟨_, ⟨pBeta0, Metric.mem_closedBall_self hr0, rfl⟩⟩ ?_
        rintro _ ⟨β, hβ, rfl⟩
        have hdist : ‖β - pBeta0‖ ≤ 1 :=
          (Metric.mem_closedBall.mp hβ).trans (by norm_num at hn ⊢; exact hn)
        have hle_exp (u : EuclideanSpace ℝ (Fin 1)) :
            ‖pCov n u‖ ^ 3 * expIntensity (pCov n) β u ≤ Real.exp 1 * pIntens n u := by
          rw [norm_pCov_eq_one, one_pow, one_mul, expIntensity_apply, pIntens, expIntensity_apply]
          have hdiff : ⟪β, pCov n u⟫_ℝ - ⟪pBeta0, pCov n u⟫_ℝ ≤ 1 := by
            rw [← inner_sub_left]
            exact (real_inner_le_norm _ _).trans
              (by rw [norm_pCov_eq_one, mul_one]; exact hdist)
          calc
            Real.exp ⟪β, pCov n u⟫_ℝ
                = Real.exp (⟪β, pCov n u⟫_ℝ - ⟪pBeta0, pCov n u⟫_ℝ + ⟪pBeta0, pCov n u⟫_ℝ) := by
                  ring_nf
            _ = Real.exp (⟪β, pCov n u⟫_ℝ - ⟪pBeta0, pCov n u⟫_ℝ) *
                  Real.exp ⟪pBeta0, pCov n u⟫_ℝ := Real.exp_add _ _
            _ ≤ Real.exp 1 * Real.exp ⟪pBeta0, pCov n u⟫_ℝ :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff) (Real.exp_pos _).le
        have hint_pt : IntegrableOn (pIntens n) (pDom n) volume := by
          have := isFiniteMeasure_restrict_e1 (isBounded_pDom n)
          exact Integrable.of_bound (measurable_pIntens n).aestronglyMeasurable
            (Real.exp 1) (Eventually.of_forall fun u ↦ by
              rw [Real.norm_of_nonneg (pIntens_nonneg n u)]; exact pIntens_le_exp_one n u)
        have hint_β : IntegrableOn (fun u ↦ ‖pCov n u‖ ^ 3 * expIntensity (pCov n) β u)
            (pDom n) volume := by
          have := isFiniteMeasure_restrict_e1 (isBounded_pDom n)
          refine Integrable.of_bound
            ((((continuous_norm.measurable.comp (measurable_pCov n)).pow_const 3).mul
              (measurable_expIntensity (measurable_pCov n) β)).aestronglyMeasurable)
            (Real.exp 1 * Real.exp 1) (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 3)
            (expIntensity_nonneg _ _ _))]
          exact (hle_exp u).trans (mul_le_mul_of_nonneg_left (pIntens_le_exp_one n u)
            (Real.exp_pos _).le)
        calc
          ∫ u in pDom n, ‖pCov n u‖ ^ 3 * expIntensity (pCov n) β u
              ≤ ∫ u in pDom n, Real.exp 1 * pIntens n u :=
                setIntegral_mono_on hint_β (hint_pt.const_mul _) (measurableSet_pDom n)
                  fun u _ ↦ hle_exp u
          _ = Real.exp 1 * ∫ u in pDom n, pIntens n u := integral_const_mul _ _
          _ = Real.exp 1 * pMu n := by rw [integral_pIntens_pDom]
      have hsqrt2 : (1 : ℝ) ≤ (2 : ℝ) * Real.sqrt 2 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num))
        nlinarith
      have hμ_pos := (pMu_pos n).le
      calc
        cubicIntSup (pDom n) (pCov n) pBeta0 (K * Real.sqrt ((2 : ℕ) / pMu n))
            ≤ Real.exp 1 * pMu n := h_sup
        _ ≤ Real.exp 1 * ((2 : ℝ) * Real.sqrt 2) * pMu n := by
            have h1 : Real.exp 1 ≤ Real.exp 1 * ((2 : ℝ) * Real.sqrt 2) :=
              le_mul_of_one_le_right (Real.exp_pos 1).le hsqrt2
            exact mul_le_mul_of_nonneg_right h1 hμ_pos
        _ = Real.exp 1 * ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * pMu n := by
            rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) from rfl]
            ring
    have hC6_cross : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        crossIntSup (pDom n) (pCov n) pBeta0 (K * Real.sqrt ((2 : ℕ) / pMu n)) 1 ≤
          C * Real.sqrt (2 : ℕ) * pMu n := by
      intro K hK
      have h_rad_ev : ∀ᶠ n in atTop, K * Real.sqrt ((2 : ℝ) / pMu n) ≤ 1 := by
        have ht : Tendsto (fun n ↦ K * Real.sqrt ((2 : ℝ) / pMu n)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n ↦ (2 : ℝ) / pMu n) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_pMu
          have hs := (Real.continuous_sqrt.tendsto 0).comp h0
          rw [Real.sqrt_zero] at hs
          simpa using hs.const_mul K
        exact ht.eventually (Iic_mem_nhds zero_lt_one)
      refine ⟨Real.exp 1, (Real.exp_pos 1).le, ?_⟩
      filter_upwards [h_rad_ev] with n hn
      have hr0 : 0 ≤ K * Real.sqrt ((2 : ℕ) / pMu n) :=
        mul_nonneg hK.le (Real.sqrt_nonneg _)
      have h_sup : crossIntSup (pDom n) (pCov n) pBeta0 (K * Real.sqrt ((2 : ℕ) / pMu n)) 1 ≤
          Real.exp 1 * pMu n := by
        refine csSup_le
          ⟨_, ⟨(⟨0, by norm_num⟩, pBeta0), ⟨mem_univ _, Metric.mem_closedBall_self hr0⟩, rfl⟩⟩ ?_
        rintro _ ⟨⟨j, β⟩, ⟨_, hβ⟩, rfl⟩
        have hdist : ‖β - pBeta0‖ ≤ 1 :=
          (Metric.mem_closedBall.mp hβ).trans (by norm_num at hn ⊢; exact hn)
        have hle_exp (u : EuclideanSpace ℝ (Fin 1)) :
            |pCov n u j.1| * ‖pCov n u‖ * expIntensity (pCov n) β u ≤ Real.exp 1 * pIntens n u := by
          have hj1 : |pCov n u j.1| ≤ 1 :=
            (show |pCov n u j.1| ≤ ‖pCov n u‖ by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pCov n u) j.1).trans_eq
              (norm_pCov_eq_one n u)
          rw [norm_pCov_eq_one, mul_one, expIntensity_apply, pIntens, expIntensity_apply]
          have hdiff : ⟪β, pCov n u⟫_ℝ - ⟪pBeta0, pCov n u⟫_ℝ ≤ 1 := by
            rw [← inner_sub_left]
            exact (real_inner_le_norm _ _).trans
              (by rw [norm_pCov_eq_one, mul_one]; exact hdist)
          have hexp : Real.exp ⟪β, pCov n u⟫_ℝ ≤ Real.exp 1 * Real.exp ⟪pBeta0, pCov n u⟫_ℝ := by
            calc
              Real.exp ⟪β, pCov n u⟫_ℝ
                  = Real.exp (⟪β, pCov n u⟫_ℝ - ⟪pBeta0, pCov n u⟫_ℝ + ⟪pBeta0, pCov n u⟫_ℝ) := by
                    ring_nf
              _ = Real.exp (⟪β, pCov n u⟫_ℝ - ⟪pBeta0, pCov n u⟫_ℝ) *
                    Real.exp ⟪pBeta0, pCov n u⟫_ℝ := Real.exp_add _ _
              _ ≤ Real.exp 1 * Real.exp ⟪pBeta0, pCov n u⟫_ℝ :=
                  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff) (Real.exp_pos _).le
          exact (mul_le_mul_of_nonneg_right hj1 (Real.exp_pos _).le).trans (by
            simpa using hexp)
        have hint_pt : IntegrableOn (pIntens n) (pDom n) volume := by
          have := isFiniteMeasure_restrict_e1 (isBounded_pDom n)
          exact Integrable.of_bound (measurable_pIntens n).aestronglyMeasurable
            (Real.exp 1) (Eventually.of_forall fun u ↦ by
              rw [Real.norm_of_nonneg (pIntens_nonneg n u)]; exact pIntens_le_exp_one n u)
        have hint_β : IntegrableOn (fun u ↦ |pCov n u j.1| * ‖pCov n u‖ * expIntensity (pCov n) β u)
            (pDom n) volume := by
          have := isFiniteMeasure_restrict_e1 (isBounded_pDom n)
          refine Integrable.of_bound
            ((((continuous_abs.measurable.comp
              ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j.1).measurable.comp
                (measurable_pCov n))).mul
              (continuous_norm.measurable.comp (measurable_pCov n))).mul
              (measurable_expIntensity (measurable_pCov n) β)).aestronglyMeasurable)
            (Real.exp 1 * Real.exp 1) (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
            (expIntensity_nonneg _ _ _))]
          exact (hle_exp u).trans (mul_le_mul_of_nonneg_left (pIntens_le_exp_one n u)
            (Real.exp_pos _).le)
        calc
          ∫ u in pDom n, |pCov n u j.1| * ‖pCov n u‖ * expIntensity (pCov n) β u
              ≤ ∫ u in pDom n, Real.exp 1 * pIntens n u :=
                setIntegral_mono_on hint_β (hint_pt.const_mul _) (measurableSet_pDom n)
                  fun u _ ↦ hle_exp u
          _ = Real.exp 1 * ∫ u in pDom n, pIntens n u := integral_const_mul _ _
          _ = Real.exp 1 * pMu n := by rw [integral_pIntens_pDom]
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
        Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num)
      have hμ_pos := (pMu_pos n).le
      calc
        crossIntSup (pDom n) (pCov n) pBeta0 (K * Real.sqrt ((2 : ℕ) / pMu n)) 1
            ≤ Real.exp 1 * pMu n := h_sup
        _ ≤ Real.exp 1 * Real.sqrt 2 * pMu n := by
            have h1 : Real.exp 1 ≤ Real.exp 1 * Real.sqrt 2 :=
              le_mul_of_one_le_right (Real.exp_pos 1).le hsqrt2
            exact mul_le_mul_of_nonneg_right h1 hμ_pos
        _ = Real.exp 1 * Real.sqrt (2 : ℕ) * pMu n := by norm_num
    have hC7 := witness_tau_C7 tendsto_pMu τseq
      (Eventually.of_forall fun n ↦ by simp [τseq])
      (Eventually.of_forall fun n ↦ by simp [τseq])
    have hC7_1 : IsLittleOInProb pMeas
        (fun n (_ : PointConfig (EuclideanSpace ℝ (Fin 1))) ↦
          maxActiveWeight 2 1 (τseq n) * Real.sqrt ((1 : ℕ) * pMu n / (2 : ℕ)))
        (fun _ ↦ 1) := by
      rw [isLittleOInProb_iff]
      intro c hc
      have hdir := (isLittleOInProb_iff.mp hC7.1) c hc
      refine hdir.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      by_cases hc_le : c * 1 ≤ ‖maxActiveWeight 2 1 (τseq n) * Real.sqrt (1 * pMu n / 2)‖
      · have h1 : {(_ : Unit) | c * 1 ≤ ‖maxActiveWeight 2 1 (τseq n) *
            Real.sqrt (1 * pMu n / 2)‖} = univ := by
          ext _; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact hc_le
        have h2 : {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) | c * 1 ≤
            ‖maxActiveWeight 2 1 (τseq n) * Real.sqrt ((1 : ℕ) * pMu n / (2 : ℕ))‖} =
            univ := by ext _; norm_num at hc_le ⊢; exact hc_le
        rw [h1, h2, probReal_univ, probReal_univ]
      · have h1 : {(_ : Unit) | c * 1 ≤ ‖maxActiveWeight 2 1 (τseq n) *
            Real.sqrt (1 * pMu n / 2)‖} = ∅ := by
          ext _; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact hc_le
        have h2 : {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) | c * 1 ≤
            ‖maxActiveWeight 2 1 (τseq n) * Real.sqrt ((1 : ℕ) * pMu n / (2 : ℕ))‖} =
            ∅ := by ext _; norm_num at hc_le ⊢; exact hc_le
        rw [h1, h2, measureReal_empty, measureReal_empty]
    have hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (pMeas n).real
        {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) |
          1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / pMu n) ≥
            ε * minInactiveWeight 2 1 (τseq n)}) atTop (𝓝 0) := by
      intro ε hε
      have hdir := hC7.2 ε hε
      refine hdir.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      by_cases hge : ε * minInactiveWeight 2 1 (τseq n) ≤ Real.sqrt ((2 : ℝ) ^ 2 / pMu n)
      · have h1 : {(_ : Unit) | 1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / pMu n) ≥
            ε * minInactiveWeight 2 1 (τseq n)} = univ := by
          ext _; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact ⟨by norm_num, hge⟩
        have h2 : {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) | 1 < 2 ∧
            Real.sqrt ((2 : ℝ) ^ 2 / pMu n) ≥ ε * minInactiveWeight 2 1 (τseq n)} = univ := by
          ext _; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact ⟨by norm_num, hge⟩
        rw [h1, h2, probReal_univ, probReal_univ]
      · have h1 : {(_ : Unit) | 1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / pMu n) ≥
            ε * minInactiveWeight 2 1 (τseq n)} = ∅ := by
          ext _; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _; exact hge
        have h2 : {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) | 1 < 2 ∧
            Real.sqrt ((2 : ℝ) ^ 2 / pMu n) ≥ ε * minInactiveWeight 2 1 (τseq n)} = ∅ := by
          ext _; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _; exact hge
        rw [h1, h2, measureReal_empty, measureReal_empty]
    have hall_max : ∀ n ω, IsMaxOn (Q n ω) univ (β_hat n ω) := fun n ω ↦ by
      have hex : ∃ β, IsMaxOn (Q n ω) univ β := by
          have hDb_n := isBounded_pDom n
          have hDm_n := measurableSet_pDom n
          have hQ_cont : Continuous (Q n ω) :=
            continuous_penalizedPoissonObj hDb_n hDm_n (measurable_pCov n)
              ⟨1, zero_le_one, fun u _ ↦ (norm_pCov_eq_one n u).le⟩ (pMu n) (τseq n) ω
          have hQ_conc : ConcaveOn ℝ univ (Q n ω) :=
            concaveOn_penalizedPoissonObj hDb_n hDm_n (measurable_pCov n)
              ⟨1, zero_le_one, fun u _ ↦ (norm_pCov_eq_one n u).le⟩ (pMu_pos n).le
              (fun j ↦ by dsimp only [τseq]; split_ifs <;> exact Real.rpow_nonneg (pMu_pos n).le _)
              ω
          let N0 : ℝ := ((ω.pts ∩ e1Ico 0 ((n : ℝ) + 1)).ncard : ℝ)
          let N1 : ℝ := ((ω.pts ∩ e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))).ncard : ℝ)
          let mτ : ℝ := min (τseq n 0) (τseq n 1)
          have hmτ_pos : 0 < mτ :=
            lt_min (Real.rpow_pos_of_pos (pMu_pos n) _) (Real.rpow_pos_of_pos (pMu_pos n) _)
          let C₀ : ℝ := max (N0 + N1) 1
          have hC0_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          let R : ℝ := Real.sqrt 2 *
            ((2 * (pMu n)⁻¹ * (C₀ * max (Real.log C₀) 0 + ((n : ℝ) + 1)) + 1) / mτ + 1)
          have hR_pos : 0 < R := by
            have hlog_nn : 0 ≤ C₀ * max (Real.log C₀) 0 := mul_nonneg hC0_pos.le (le_max_right _ _)
            have hn_nn : 0 ≤ (n : ℝ) + 1 := by positivity
            have hmu_inv : 0 ≤ (pMu n)⁻¹ := inv_nonneg.mpr (pMu_pos n).le
            positivity
          refine (exists_and_forall_isMaxOn_lt_of_concaveOn_sphere hR_pos hQ_cont hQ_conc
            (β₀ := 0) fun β hβ ↦ ?_).1
          rw [sub_zero] at hβ
          have hmax_abs : R / Real.sqrt 2 ≤ |β 0| ∨ R / Real.sqrt 2 ≤ |β 1| := by
            by_contra hlt
            rw [not_or, not_le, not_le] at hlt
            have hsq : ‖β‖ ^ 2 < R ^ 2 := by
              rw [e2_norm_sq_eq, ← sq_abs (β 0), ← sq_abs (β 1)]
              have h0 : |β 0| ^ 2 < (R / Real.sqrt 2) ^ 2 :=
                sq_lt_sq' (by linarith [abs_nonneg (β 0), hlt.1]) hlt.1
              have h1 : |β 1| ^ 2 < (R / Real.sqrt 2) ^ 2 :=
                sq_lt_sq' (by linarith [abs_nonneg (β 1), hlt.2]) hlt.2
              have hr2 : (R / Real.sqrt 2) ^ 2 + (R / Real.sqrt 2) ^ 2 = R ^ 2 := by
                rw [div_pow, Real.sq_sqrt (by norm_num)]
                ring
              linarith
            rw [hβ] at hsq
            exact hsq.false
          have hR_div : R / Real.sqrt 2 =
              (2 * (pMu n)⁻¹ * (C₀ * max (Real.log C₀) 0 + ((n : ℝ) + 1)) + 1) / mτ + 1 := by
            dsimp only [R]
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          have hQ0 : Q n ω 0 = -(pMu n)⁻¹ * (2 * ((n : ℝ) + 1)) := by
            simp only [Q, penalizedPoissonObj_apply, poissonLogLik_apply, weightedL1Penalty_apply]
            have hz0 : ∀ u, ⟪(0 : EuclideanSpace ℝ (Fin 2)), pCov n u⟫_ℝ = 0 := fun u ↦
              inner_zero_left _
            have hsum0 : (∑' u : ↑(ω.pts ∩ pDom n),
                ⟪(0 : EuclideanSpace ℝ (Fin 2)), pCov n u.1⟫_ℝ) = 0 := by
              simp_rw [hz0, tsum_zero]
            have hint0 : intExp (volume.restrict (pDom n)) (pCov n)
                (0 : EuclideanSpace ℝ (Fin 2)) = 2 * ((n : ℝ) + 1) := by
              rw [intExp_def]
              have he1 : ∀ u, Real.exp ⟪(0 : EuclideanSpace ℝ (Fin 2)), pCov n u⟫_ℝ = 1 :=
                fun u ↦ by simp
              simp_rw [he1]
              rw [show pDom n = e1Icc 0 (2 * ((n : ℝ) + 1)) from rfl,
                setIntegral_const_e1Icc 0 (2 * ((n : ℝ) + 1)) 1 (by positivity)]
              ring
            rw [hsum0, hint0, zero_sub]
            simp
          have hint_lb : ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1)) =
              ∫ u in pDom n, expIntensity (pCov n) β u := by
            have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
            have hn2 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
            have hi1 : IntegrableOn (expIntensity (pCov n) β) (e1Ico 0 ((n : ℝ) + 1)) volume := by
              have := isFiniteMeasure_restrict_e1 (isBounded_e1Ico 0 ((n : ℝ) + 1))
              refine Integrable.of_bound
                (measurable_expIntensity (measurable_pCov n) β).aestronglyMeasurable
                (Real.exp ‖β‖) (Eventually.of_forall fun u ↦ ?_)
              rw [Real.norm_of_nonneg (expIntensity_nonneg _ _ _), expIntensity_apply]
              exact Real.exp_le_exp.mpr ((real_inner_le_norm β (pCov n u)).trans_eq
                (by rw [norm_pCov_eq_one, mul_one]))
            have hi2 : IntegrableOn (expIntensity (pCov n) β)
                (e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))) volume := by
              have := isFiniteMeasure_restrict_e1
                (isBounded_e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))
              refine Integrable.of_bound
                (measurable_expIntensity (measurable_pCov n) β).aestronglyMeasurable
                (Real.exp ‖β‖) (Eventually.of_forall fun u ↦ ?_)
              rw [Real.norm_of_nonneg (expIntensity_nonneg _ _ _), expIntensity_apply]
              exact Real.exp_le_exp.mpr ((real_inner_le_norm β (pCov n u)).trans_eq
                (by rw [norm_pCov_eq_one, mul_one]))
            rw [show pDom n = e1Icc 0 (2 * ((n : ℝ) + 1)) from rfl,
              setIntegral_e1Icc_split 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)) hn1 hn2 hi1 hi2]
            have hl : ∫ u in e1Ico 0 ((n : ℝ) + 1), expIntensity (pCov n) β u =
                ∫ _ in e1Ico 0 ((n : ℝ) + 1), Real.exp (β 0) :=
              setIntegral_congr_fun (measurableSet_e1Ico 0 _) fun u hu ↦ by
                simp [expIntensity_apply, pCov, hu.2, EuclideanSpace.inner_eq_star_dotProduct,
                  dotProduct, Fin.sum_univ_two]
            have hr : ∫ u in e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), expIntensity (pCov n) β u =
                ∫ _ in e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), Real.exp (β 1) :=
              setIntegral_congr_fun (measurableSet_e1Icc _ _) fun u hu ↦ by
                have hnot : ¬ (u 0 < (n : ℝ) + 1) := not_lt.mpr hu.1
                simp [expIntensity_apply, pCov, hnot, EuclideanSpace.inner_eq_star_dotProduct,
                  dotProduct, Fin.sum_univ_two]
            rw [hl, hr, setIntegral_const_e1Ico 0 _ _ hn1, setIntegral_const_e1Icc _ _ _ hn2]
            ring
          have hsum_ub : (∑' u : ↑(ω.pts ∩ pDom n), ⟪β, pCov n u.1⟫_ℝ) ≤
              N0 * max (β 0) 0 + N1 * max (β 1) 0 := by
            have := (ω.finite_inter hDb_n).fintype
            rw [tsum_fintype]
            have hpt : ∀ u : ↑(ω.pts ∩ pDom n), ⟪β, pCov n u.1⟫_ℝ ≤
                (if u.1 0 < (n : ℝ) + 1 then max (β 0) 0 else max (β 1) 0) := fun u ↦ by
              dsimp only [pCov]
              split_ifs
              · have hin : ⟪β, WithLp.toLp 2 ![1, 0]⟫_ℝ = β 0 := by
                  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
                rw [hin]
                exact le_max_left _ _
              · have hin : ⟪β, WithLp.toLp 2 ![0, 1]⟫_ℝ = β 1 := by
                  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
                rw [hin]
                exact le_max_left _ _
            have h1 := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hpt u
            have hf0 := (ω.finite_inter (isBounded_e1Ico 0 ((n : ℝ) + 1))).fintype
            have hf1 := (ω.finite_inter (isBounded_e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))).fintype
            have hs0 : (ω.pts ∩ e1Ico 0 ((n : ℝ) + 1)).ncard =
                Finset.card (Finset.univ.filter fun u : ↑(ω.pts ∩ pDom n) ↦
                  u.1 0 < (n : ℝ) + 1) := by
              rw [Set.ncard_def, ← Set.coe_fintypeCard, ENat.toNat_natCast]
              refine Finset.card_bij
                (fun x _ ↦ ⟨x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.le.trans (by linarith)⟩⟩) ?_ ?_ ?_
              · intro x _; simp [x.2.2.2]
              · intro x₁ _ x₂ _ h
                exact Subtype.ext (congrArg (Subtype.val : ↑(ω.pts ∩ pDom n) → _) h)
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact ⟨⟨u.1, u.2.1, u.2.2.1, hu⟩, Finset.mem_univ _, rfl⟩
            have hs1 : (ω.pts ∩ e1Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))).ncard =
                Finset.card (Finset.univ.filter fun u : ↑(ω.pts ∩ pDom n) ↦
                  ¬ u.1 0 < (n : ℝ) + 1) := by
              rw [Set.ncard_def, ← Set.coe_fintypeCard, ENat.toNat_natCast]
              refine Finset.card_bij
                (fun x _ ↦ ⟨x.1, ⟨x.2.1, by linarith [x.2.2.1], x.2.2.2⟩⟩) ?_ ?_ ?_
              · intro x _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
                exact x.2.2.1
              · intro x₁ _ x₂ _ h
                exact Subtype.ext (congrArg (Subtype.val : ↑(ω.pts ∩ pDom n) → _) h)
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
                exact ⟨⟨u.1, u.2.1, hu, u.2.2.2⟩, Finset.mem_univ _, rfl⟩
            have hsplit : (∑ u : ↑(ω.pts ∩ pDom n),
                if u.1 0 < (n : ℝ) + 1 then max (β 0) 0 else max (β 1) 0) =
                N0 * max (β 0) 0 + N1 * max (β 1) 0 := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
              dsimp only [N0, N1]
              rw [hs0, hs1]
            exact h1.trans_eq hsplit
          have hpiece (c : ℝ) (hcC : c ≤ C₀) (x : ℝ) :
              (pMu n)⁻¹ * (c * max x 0 - ((n : ℝ) + 1) * Real.exp x) ≤
                (pMu n)⁻¹ * (C₀ * max x 0 - 1 * Real.exp x) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have h1 : c * max x 0 ≤ C₀ * max x 0 :=
              mul_le_mul_of_nonneg_right hcC (le_max_right _ _)
            have h2 : 1 * Real.exp x ≤ ((n : ℝ) + 1) * Real.exp x :=
              mul_le_mul_of_nonneg_right hn1 (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (pMu_pos n).le)
          have hQβ : Q n ω β ≤ (pMu n)⁻¹ * (C₀ * max (β 0) 0 - Real.exp (β 0)) +
              (pMu n)⁻¹ * (C₀ * max (β 1) 0 - Real.exp (β 1)) -
              mτ * (|β 0| + |β 1|) := by
            have hQeq : Q n ω β = (pMu n)⁻¹ * ((∑' u : ↑(ω.pts ∩ pDom n), ⟪β, pCov n u.1⟫_ℝ) -
                ∫ u in pDom n, expIntensity (pCov n) β u) - weightedL1Penalty (τseq n) β := by
              simp [Q, penalizedPoissonObj_apply, poissonLogLik_apply, intExp_def]
            rw [hQeq, ← hint_lb]
            have hpen_lb : mτ * (|β 0| + |β 1|) ≤ weightedL1Penalty (τseq n) β := by
              rw [weightedL1Penalty_apply, Fin.sum_univ_two, mul_add]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
            have h1 := hpiece N0 (le_trans (le_add_of_nonneg_right
              (Nat.cast_nonneg _)) (le_max_left _ _)) (β 0)
            have h2 := hpiece N1 (le_trans (le_add_of_nonneg_left
              (Nat.cast_nonneg _)) (le_max_left _ _)) (β 1)
            have hsum' : (pMu n)⁻¹ * ((∑' u : ↑(ω.pts ∩ pDom n), ⟪β, pCov n u.1⟫_ℝ) -
                ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1))) ≤
                (pMu n)⁻¹ * (N0 * max (β 0) 0 - ((n : ℝ) + 1) * Real.exp (β 0)) +
                (pMu n)⁻¹ * (N1 * max (β 1) 0 - ((n : ℝ) + 1) * Real.exp (β 1)) := by
              have hle : (∑' u : ↑(ω.pts ∩ pDom n), ⟪β, pCov n u.1⟫_ℝ) -
                  ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1)) ≤
                  (N0 * max (β 0) 0 - ((n : ℝ) + 1) * Real.exp (β 0)) +
                  (N1 * max (β 1) 0 - ((n : ℝ) + 1) * Real.exp (β 1)) := by linarith
              calc
                (pMu n)⁻¹ * ((∑' u : ↑(ω.pts ∩ pDom n), ⟪β, pCov n u.1⟫_ℝ) -
                    ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1)))
                    ≤ (pMu n)⁻¹ * ((N0 * max (β 0) 0 - ((n : ℝ) + 1) * Real.exp (β 0)) +
                        (N1 * max (β 1) 0 - ((n : ℝ) + 1) * Real.exp (β 1))) :=
                      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pMu_pos n).le)
                _ = _ := mul_add _ _ _
            simpa only [one_mul] using
              (sub_le_sub (hsum'.trans (add_le_add h1 h2)) hpen_lb)
          have h_global_ub (x : ℝ) : C₀ * max x 0 - Real.exp x ≤ C₀ * max (Real.log C₀) 0 := by
            by_cases hx : x ≤ 0
            · rw [max_eq_right hx, mul_zero, zero_sub]
              exact (neg_nonpos.mpr (Real.exp_pos x).le).trans
                (mul_nonneg hC0_pos.le (le_max_right _ _))
            · push Not at hx
              rw [max_eq_left hx.le]
              have hexp : Real.exp (x - Real.log C₀) ≥ x - Real.log C₀ + 1 := by
                linarith [Real.add_one_le_exp (x - Real.log C₀)]
              have hexp2 : Real.exp x ≥ C₀ * (x - Real.log C₀ + 1) := by
                have heq : Real.exp x = C₀ * Real.exp (x - Real.log C₀) := by
                  rw [Real.exp_sub, Real.exp_log hC0_pos, mul_div_cancel₀ _ hC0_pos.ne']
                rw [heq]
                exact mul_le_mul_of_nonneg_left hexp hC0_pos.le
              have hlog : Real.log C₀ ≤ max (Real.log C₀) 0 := le_max_left _ _
              nlinarith
          have hQ0_bound : Q n ω β ≤ 2 * (pMu n)⁻¹ * (C₀ * max (Real.log C₀) 0) -
              mτ * (|β 0| + |β 1|) := by
            have h0 := mul_le_mul_of_nonneg_left (h_global_ub (β 0)) (inv_nonneg.mpr (pMu_pos n).le)
            have h1 := mul_le_mul_of_nonneg_left (h_global_ub (β 1)) (inv_nonneg.mpr (pMu_pos n).le)
            linarith
          have hsum_abs_ge : R / Real.sqrt 2 ≤ |β 0| + |β 1| := by
            rcases hmax_abs with h0 | h1
            · linarith [abs_nonneg (β 1)]
            · linarith [abs_nonneg (β 0)]
          have hmτ_mul : mτ * (R / Real.sqrt 2) >
              2 * (pMu n)⁻¹ * (C₀ * max (Real.log C₀) 0 + ((n : ℝ) + 1)) := by
            rw [hR_div, mul_add, mul_div_cancel₀ _ hmτ_pos.ne']
            linarith
          have hmτ_le : mτ * (R / Real.sqrt 2) ≤ mτ * (|β 0| + |β 1|) :=
            mul_le_mul_of_nonneg_left hsum_abs_ge hmτ_pos.le
          have hQlt : Q n ω β < -(pMu n)⁻¹ * (2 * ((n : ℝ) + 1)) := by linarith
          linarith [hQ0]
      dsimp only [β_hat]
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have hmax : Tendsto (fun n ↦ (pMeas n).real
        {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}) atTop (𝓝 0) := by
      have hzero_fn : (fun n ↦ (pMeas n).real {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}) =
          fun _ ↦ 0 := funext fun n ↦ by
        have hemp : {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)} = ∅ := by
          ext ω; simp [hall_max n ω]
        rw [hemp, measureReal_empty]
      rw [hzero_fn]
      exact tendsto_const_nhds
    exact ⟨hall_max, penalizedPoissonObj_oracle_consistency_and_sparsity (X := fun _ ω ↦ ω)
      hDb hDm hz_m hz_b hs_le hzero hτ_nn tendsto_pMu hC3 hC4 hC5 hC6_cubic hC6_cross
      hC7_1 hC7_2 hmax⟩

end PoissonWitness

end Papers.arxiv_2305_13470

end
