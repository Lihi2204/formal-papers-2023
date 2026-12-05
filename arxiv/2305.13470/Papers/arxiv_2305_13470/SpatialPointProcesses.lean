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

public import PaperLib.Probability.PointProcess.ContinuumGibbs.Basic
public import PaperLib.Probability.PointProcess.ContinuumGibbs.GNZ
public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.PointProcess.ContinuumGibbs.Existence
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Spatial Point Processes: Campbell/GNZ Equations, Poisson Processes, and Exponential Models

This module formalizes the spatial point process foundations from Section 2
of Coeurjolly, Ba, and Choiruddin (2023) on
`ProbabilityTheory.PointConfig (EuclideanSpace ℝ (Fin d))`:

1. **Campbell and Georgii–Nguyen–Zessin (GNZ) characterizations** (`\eqref{eq:Campbell}`,
   `\eqref{eq:GNZ}`): $k$-th order intensity functions (`HasIntensityFun`), $k$-th order Papangelou
   conditional intensities (`HasPapangelouIntensity`), signed Bochner extensions, equivalence with
   `SatisfiesGNZ`, and the marginal identity
   $\rho^{(k)}(u) = \mathbb{E}[\lambda^{(k)}(u, \mathbf{X})]$
   (`HasIntensityFun.ae_eq_lintegral_papangelou`).
2. **Inhomogeneous Poisson point processes**: independence of window
   counts on disjoint bounded measurable subsets, Poisson count laws
   (`IsInhomPoissonPointProcess`), canonical realization via `poissonConfigMeasure`, and
   verification of the product intensity and Papangelou formulas
   $\rho^{(k)}(u) = \lambda^{(k)}(u, \mathbf{X}) = \prod_i \rho(u_i)$.
3. **Inhomogeneous exponential-family models and LSFR** (`\eqref{eq:model}`, `\eqref{eq:model2}`,
   `\eqref{eq:lsfr}`): parametric intensity `expIntensity`, conditional intensity
   `expCondIntensity`, split covariate-interaction model `expSplitCondIntensity`, finite range
   (`HasFiniteRange`) and local stability (`IsLocallyStable`, `SatisfiesLSFR`), finite-range
   Gibbs existence bridge, and the inhomogeneous Strauss interaction statistic (`straussStat`).

## Main declarations

* `Papers.arxiv_2305_13470.HasIntensityFun`, `Papers.arxiv_2305_13470.hasIntensityFun_def`,
  `Papers.arxiv_2305_13470.hasIntensityFun_iff`,
  `Papers.arxiv_2305_13470.HasIntensityFun.lintegral_tsum_eq`,
  `Papers.arxiv_2305_13470.HasIntensityFun.lintegral_tsum_one_eq`,
  `Papers.arxiv_2305_13470.HasIntensityFun.integral_tsum_one_eq`
* `Papers.arxiv_2305_13470.HasPapangelouIntensity`,
  `Papers.arxiv_2305_13470.hasPapangelouIntensity_def`,
  `Papers.arxiv_2305_13470.hasPapangelouIntensity_iff`,
  `Papers.arxiv_2305_13470.HasPapangelouIntensity.lintegral_tsum_eq`,
  `Papers.arxiv_2305_13470.HasPapangelouIntensity.lintegral_tsum_one_eq`,
  `Papers.arxiv_2305_13470.HasPapangelouIntensity.integral_tsum_one_eq`,
  `Papers.arxiv_2305_13470.satisfiesGNZ_iff_hasPapangelouIntensity_one`,
  `Papers.arxiv_2305_13470.HasIntensityFun.ae_eq_lintegral_papangelou`,
  `Papers.arxiv_2305_13470.HasIntensityFun.ae_eq_lintegral_papangelou_one`,
  `Papers.arxiv_2305_13470.HasIntensityFun.ae_eq_integral_papangelou_one`
* `Papers.arxiv_2305_13470.IsInhomPoissonPointProcess`,
  `Papers.arxiv_2305_13470.isInhomPoissonPointProcess_def`,
  `Papers.arxiv_2305_13470.isInhomPoissonPointProcess_iff`,
  `Papers.arxiv_2305_13470.isInhomPoissonPointProcess_of_isPoissonRandomMeasure`,
  `Papers.arxiv_2305_13470.isInhomPoissonPointProcess_poissonConfigMeasure`,
  `Papers.arxiv_2305_13470.exists_isInhomPoissonPointProcess`,
  `Papers.arxiv_2305_13470.hasIntensityFun_poissonConfigMeasure`,
  `Papers.arxiv_2305_13470.hasPapangelouIntensity_poissonConfigMeasure`
* `Papers.arxiv_2305_13470.expIntensity`, `Papers.arxiv_2305_13470.expIntensity_def`,
  `Papers.arxiv_2305_13470.expIntensity_apply`, `Papers.arxiv_2305_13470.expCondIntensity`,
  `Papers.arxiv_2305_13470.expCondIntensity_def`,
  `Papers.arxiv_2305_13470.expCondIntensity_apply`,
  `Papers.arxiv_2305_13470.expSplitCondIntensity`,
  `Papers.arxiv_2305_13470.expSplitCondIntensity_def`,
  `Papers.arxiv_2305_13470.expSplitCondIntensity_apply`,
  `Papers.arxiv_2305_13470.expSplitCondIntensity_eq_expCondIntensity`
* `Papers.arxiv_2305_13470.HasFiniteRange`, `Papers.arxiv_2305_13470.hasFiniteRange_def`,
  `Papers.arxiv_2305_13470.hasFiniteRange_iff`, `Papers.arxiv_2305_13470.IsLocallyStable`,
  `Papers.arxiv_2305_13470.isLocallyStable_def`, `Papers.arxiv_2305_13470.isLocallyStable_iff`,
  `Papers.arxiv_2305_13470.SatisfiesLSFR`, `Papers.arxiv_2305_13470.satisfiesLSFR_def`,
  `Papers.arxiv_2305_13470.satisfiesLSFR_iff`,
  `Papers.arxiv_2305_13470.exists_gibbsMeasure_of_finiteRangePairPotential`,
  `Papers.arxiv_2305_13470.straussStat`, `Papers.arxiv_2305_13470.straussStat_def`,
  `Papers.arxiv_2305_13470.straussStat_apply`, `Papers.arxiv_2305_13470.straussStat_eq_window`,
  `Papers.arxiv_2305_13470.strauss_satisfiesLSFR_of_nonpos`

## Source correspondence

Formalizes Section 2, Theorem 1 (`\eqref{eq:Campbell}`, `\eqref{eq:GNZ}`),
line 179 ($\rho(u) = \mathbb{E}\{\lambda(u, \mathbf{X})\}$), Definition 1,
and Section 2.3 (`\eqref{eq:model}`, `\eqref{eq:model2}`, `\eqref{eq:lsfr}`) of
`main.tex` (`arXiv:2305.13470v1`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2305_13470/Counterexamples.lean`
regarding the sign convention $\psi \le 0$ for local stability of the Strauss model (Section 2.3).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-! ### 1. Campbell Theorem and Georgii–Nguyen–Zessin (GNZ) Characterizations -/

section CampbellAndGNZ

variable {d : ℕ}

/-- A probability measure `P` on `PointConfig (EuclideanSpace ℝ (Fin d))` has `k`-th order
intensity function `ρ : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞` if Campbell's formula
`\eqref{eq:Campbell}` holds for all nonnegative measurable test functions `h`. -/
def HasIntensityFun (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (ρ : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ ⦃h : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞⦄, Measurable h →
      ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h u.1) ∂P =
        ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h u * ρ u ∂(Measure.pi fun _ ↦ volume)

theorem hasIntensityFun_def (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (ρ : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    HasIntensityFun P k ρ ↔
      IsProbabilityMeasure P ∧
        ∀ ⦃h : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞⦄, Measurable h →
          ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h u.1) ∂P =
            ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h u * ρ u ∂(Measure.pi fun _ ↦ volume) :=
  Iff.rfl

@[simp, grind =]
theorem hasIntensityFun_iff {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} {k : ℕ}
    {ρ : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} :
    HasIntensityFun P k ρ ↔
      IsProbabilityMeasure P ∧
        ∀ ⦃h : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞⦄, Measurable h →
          ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h u.1) ∂P =
            ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h u * ρ u
              ∂(Measure.pi fun _ ↦ volume) :=
  Iff.rfl

theorem HasIntensityFun.isProbabilityMeasure
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} {k : ℕ}
    {ρ : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hP : HasIntensityFun P k ρ) :
    IsProbabilityMeasure P :=
  hP.1

/-- Campbell's `k`-th order intensity formula for nonnegative measurable functions. -/
theorem HasIntensityFun.lintegral_tsum_eq
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} {k : ℕ}
    {ρ : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hP : HasIntensityFun P k ρ)
    {h : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h u.1) ∂P =
      ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h u * ρ u ∂(Measure.pi fun _ ↦ volume) :=
  hP.2 hh

private lemma lintegral_pi_finOne_eq_volume
    (f : (Fin 1 → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    (∫⁻ u : Fin 1 → EuclideanSpace ℝ (Fin d), f u ∂(Measure.pi fun _ ↦ volume)) =
      ∫⁻ u : EuclideanSpace ℝ (Fin d), f (fun _ ↦ u) := by
  let e : (Fin 1 → EuclideanSpace ℝ (Fin d)) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin d))
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ volume) volume :=
    volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin d))
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding f]
  refine lintegral_congr fun u ↦ ?_
  congr 1

private lemma tsum_distinctTuplesOne_eq_tsum_pts
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    (∑' u : distinctTuples 1 ω.pts, g (u.1 0)) = ∑' u : ω.pts, g u.1 := by
  simp_rw [← coe_distinctTuplesOneEquiv_apply ω.pts]
  exact (distinctTuplesOneEquiv ω.pts).tsum_eq (fun u : ω.pts ↦ g u.1)

private lemma tsum_window_nonneg_toReal
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑' u : ↑(ω.pts ∩ D), max (g u.1) 0) =
      (∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (g u.1) 0)).toReal := by
  have := (ω.finite_inter hDb).fintype
  rw [tsum_fintype, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (ENNReal.toReal_ofReal (le_max_right _ _)).symm

private lemma tsum_window_eq_toReal_sub
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑' u : ↑(ω.pts ∩ D), g u.1) =
      (∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (g u.1) 0)).toReal -
        (∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (-g u.1) 0)).toReal := by
  have := (ω.finite_inter hDb).fintype
  rw [← tsum_window_nonneg_toReal hDb g,
    ← tsum_window_nonneg_toReal hDb (fun u ↦ -g u),
    tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (max_zero_sub_max_neg_zero_eq_self (g u.1)).symm

/-- First-order (`k = 1`) nonnegative Campbell identity on `PointConfig`. -/
theorem HasIntensityFun.lintegral_tsum_one_eq
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {ρ : (Fin 1 → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hP : HasIntensityFun P 1 ρ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∑' u : ω.pts, h u.1) ∂P =
      ∫⁻ u : EuclideanSpace ℝ (Fin d), h u * ρ (fun _ ↦ u) := by
  have hm : Measurable fun v : Fin 1 → EuclideanSpace ℝ (Fin d) ↦ h (v 0) :=
    hh.comp (measurable_pi_apply 0)
  have hcamp := hP.lintegral_tsum_eq hm
  simp_rw [tsum_distinctTuplesOne_eq_tsum_pts] at hcamp
  rw [hcamp, lintegral_pi_finOne_eq_volume]

/-- First-order (`k = 1`) signed Bochner Campbell identity on bounded measurable windows `D`. -/
theorem HasIntensityFun.integral_tsum_one_eq
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : HasIntensityFun P 1 (fun v ↦ ENNReal.ofReal (ρ (v 0))))
    (hρ_nonneg : ∀ u, 0 ≤ ρ u) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDb : IsBounded D) (hDm : MeasurableSet D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun u ↦ f u * ρ u) (volume.restrict D)) :
    Integrable (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        ∑' u : ↑(ω.pts ∩ D), f u.1) P ∧
      ∫ ω : PointConfig (EuclideanSpace ℝ (Fin d)), (∑' u : ↑(ω.pts ∩ D), f u.1) ∂P =
        ∫ u in D, f u * ρ u := by
  have := hP.isProbabilityMeasure
  let fPos : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ D.indicator (fun x ↦ max (f x) 0) u
  let fNeg : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ D.indicator (fun x ↦ max (-f x) 0) u
  have hfPos_m : Measurable fPos := (hf_meas.max measurable_const).indicator hDm
  have hfNeg_m : Measurable fNeg := (hf_meas.neg.max measurable_const).indicator hDm
  let FPos : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ ∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (f u.1) 0)
  let FNeg : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ ∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (-f u.1) 0)
  have hFPos_m : Measurable FPos :=
    (measurable_tsum_window_prod hDb hDm (X := Unit)
      ((hf_meas.max measurable_const).ennreal_ofReal.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hFNeg_m : Measurable FNeg :=
    (measurable_tsum_window_prod hDb hDm (X := Unit)
      ((hf_meas.neg.max measurable_const).ennreal_ofReal.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hFPos_eq (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      FPos ω = ∑' u : ω.pts, ENNReal.ofReal (fPos u.1) := by
    dsimp only [FPos]
    rw [tsum_subtype ω.pts (fun u ↦ ENNReal.ofReal (fPos u)),
      tsum_subtype (ω.pts ∩ D) (fun u ↦ ENNReal.ofReal (max (f u) 0))]
    refine tsum_congr fun u ↦ ?_
    by_cases huω : u ∈ ω.pts <;> by_cases huD : u ∈ D <;> simp [fPos, huω, huD]
  have hFNeg_eq (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      FNeg ω = ∑' u : ω.pts, ENNReal.ofReal (fNeg u.1) := by
    dsimp only [FNeg]
    rw [tsum_subtype ω.pts (fun u ↦ ENNReal.ofReal (fNeg u)),
      tsum_subtype (ω.pts ∩ D) (fun u ↦ ENNReal.ofReal (max (-f u) 0))]
    refine tsum_congr fun u ↦ ?_
    by_cases huω : u ∈ ω.pts <;> by_cases huD : u ∈ D <;> simp [fNeg, huω, huD]
  have hLPos : ∫⁻ ω, FPos ω ∂P = ∫⁻ u in D, ENNReal.ofReal (f u * ρ u) := by
    simp_rw [hFPos_eq]
    rw [hP.lintegral_tsum_one_eq hfPos_m.ennreal_ofReal, ← lintegral_indicator hDm]
    refine lintegral_congr fun u ↦ ?_
    by_cases huD : u ∈ D
    · dsimp only [fPos]
      rw [indicator_of_mem huD, indicator_of_mem huD,
        ← ENNReal.ofReal_mul (le_max_right _ _)]
      by_cases hfu : 0 ≤ f u
      · rw [max_eq_left hfu]
      · have hle : f u ≤ 0 := le_of_not_ge hfu
        rw [max_eq_right hle, zero_mul, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle (hρ_nonneg u))]
    · rw [indicator_of_notMem huD]; simp [fPos, huD]
  have hLNeg : ∫⁻ ω, FNeg ω ∂P = ∫⁻ u in D, ENNReal.ofReal (-(f u * ρ u)) := by
    simp_rw [hFNeg_eq]
    rw [hP.lintegral_tsum_one_eq hfNeg_m.ennreal_ofReal, ← lintegral_indicator hDm]
    refine lintegral_congr fun u ↦ ?_
    by_cases huD : u ∈ D
    · dsimp only [fNeg]
      rw [indicator_of_mem huD, indicator_of_mem huD,
        ← ENNReal.ofReal_mul (le_max_right _ _)]
      by_cases hfu : 0 ≤ -f u
      · rw [max_eq_left hfu, neg_mul]
      · have hle : -f u ≤ 0 := le_of_not_ge hfu
        rw [max_eq_right hle, zero_mul, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (neg_mul (f u) (ρ u) ▸
            mul_nonpos_of_nonpos_of_nonneg hle (hρ_nonneg u))]
    · rw [indicator_of_notMem huD]; simp [fNeg, huD]
  have hPos_lt : ∫⁻ ω, FPos ω ∂P < ∞ := by
    rw [hLPos]
    refine (lintegral_mono fun u ↦ ?_).trans_lt hf_int.2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans_eq (Real.norm_eq_abs (f u * ρ u)).symm)
  have hNeg_lt : ∫⁻ ω, FNeg ω ∂P < ∞ := by
    rw [hLNeg]
    refine (lintegral_mono fun u ↦ ?_).trans_lt hf_int.2
    rw [← ofReal_norm, ← norm_neg]
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans_eq (Real.norm_eq_abs (-(f u * ρ u))).symm)
  have hPos_int : Integrable (fun ω ↦ (FPos ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hFPos_m.aemeasurable hPos_lt.ne
  have hNeg_int : Integrable (fun ω ↦ (FNeg ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hFNeg_m.aemeasurable hNeg_lt.ne
  have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ ∑' u : ↑(ω.pts ∩ D), f u.1) =
      fun ω ↦ (FPos ω).toReal - (FNeg ω).toReal := funext fun ω ↦ tsum_window_eq_toReal_sub hDb f
  rw [heq]
  refine ⟨hPos_int.sub hNeg_int, ?_⟩
  rw [integral_sub hPos_int hNeg_int,
    integral_toReal hFPos_m.aemeasurable (ae_lt_top hFPos_m hPos_lt.ne),
    integral_toReal hFNeg_m.aemeasurable (ae_lt_top hFNeg_m hNeg_lt.ne),
    hLPos, hLNeg, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int]

/-- A probability measure `P` on `PointConfig (EuclideanSpace ℝ (Fin d))` has `k`-th order
Papangelou conditional intensity `lam : (Fin k → EuclideanSpace ℝ (Fin d)) → PointConfig _ → ℝ≥0∞`
if the Georgii–Nguyen–Zessin (GNZ) equation `\eqref{eq:GNZ}` holds for all nonnegative jointly
measurable test functions `h`. -/
def HasPapangelouIntensity (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (lam : (Fin k → EuclideanSpace ℝ (Fin d)) →
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ ⦃h : (Fin k → EuclideanSpace ℝ (Fin d)) ×
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞⦄, Measurable h →
      ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h (u.1, ω.eraseSet (range u.1))) ∂P =
        ∫⁻ ω, ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h (u, ω) * lam u ω
          ∂(Measure.pi fun _ ↦ volume) ∂P

theorem hasPapangelouIntensity_def (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (lam : (Fin k → EuclideanSpace ℝ (Fin d)) →
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    HasPapangelouIntensity P k lam ↔
      IsProbabilityMeasure P ∧
        ∀ ⦃h : (Fin k → EuclideanSpace ℝ (Fin d)) ×
          PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞⦄, Measurable h →
          ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h (u.1, ω.eraseSet (range u.1))) ∂P =
            ∫⁻ ω, ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h (u, ω) * lam u ω
              ∂(Measure.pi fun _ ↦ volume) ∂P :=
  Iff.rfl

@[simp, grind =]
theorem hasPapangelouIntensity_iff {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} {k : ℕ}
    {lam : (Fin k → EuclideanSpace ℝ (Fin d)) →
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} :
    HasPapangelouIntensity P k lam ↔
      IsProbabilityMeasure P ∧
        ∀ ⦃h : (Fin k → EuclideanSpace ℝ (Fin d)) ×
          PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞⦄, Measurable h →
          ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h (u.1, ω.eraseSet (range u.1))) ∂P =
            ∫⁻ ω, ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h (u, ω) * lam u ω
              ∂(Measure.pi fun _ ↦ volume) ∂P :=
  Iff.rfl

theorem HasPapangelouIntensity.isProbabilityMeasure
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} {k : ℕ}
    {lam : (Fin k → EuclideanSpace ℝ (Fin d)) →
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hP : HasPapangelouIntensity P k lam) :
    IsProbabilityMeasure P :=
  hP.1

/-- GNZ `k`-th order conditional intensity formula for nonnegative measurable functions. -/
theorem HasPapangelouIntensity.lintegral_tsum_eq
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} {k : ℕ}
    {lam : (Fin k → EuclideanSpace ℝ (Fin d)) →
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hP : HasPapangelouIntensity P k lam)
    {h : (Fin k → EuclideanSpace ℝ (Fin d)) ×
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∑' u : distinctTuples k ω.pts, h (u.1, ω.eraseSet (range u.1))) ∂P =
      ∫⁻ ω, ∫⁻ u : Fin k → EuclideanSpace ℝ (Fin d), h (u, ω) * lam u ω
        ∂(Measure.pi fun _ ↦ volume) ∂P :=
  hP.2 hh

private lemma eraseSet_range_finOne
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (u : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    ω.eraseSet (range u) = ω.erasePt (u 0) := by
  ext x
  simp only [PointConfig.pts_eraseSet, PointConfig.pts_erasePt, Set.mem_sdiff]
  constructor
  · rintro ⟨hx, hne⟩
    exact ⟨hx, fun h0 ↦ hne ⟨0, h0.symm⟩⟩
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    rintro ⟨i, rfl⟩
    exact hne (by simp [Fin.fin_one_eq_zero i])

/-- First-order (`k = 1`) nonnegative GNZ identity on `PointConfig`. -/
theorem HasPapangelouIntensity.lintegral_tsum_one_eq
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {lam : (Fin 1 → EuclideanSpace ℝ (Fin d)) →
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hP : HasPapangelouIntensity P 1 lam)
    {h : EuclideanSpace ℝ (Fin d) × PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ ω, (∑' u : ω.pts, h (u.1, ω.erasePt u.1)) ∂P =
      ∫⁻ ω, ∫⁻ u : EuclideanSpace ℝ (Fin d), h (u, ω) * lam (fun _ ↦ u) ω ∂volume ∂P := by
  let h' : (Fin 1 → EuclideanSpace ℝ (Fin d)) ×
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun p ↦ h (p.1 0, p.2)
  have hh' : Measurable h' := hh.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
    measurable_snd)
  have hgnz := hP.lintegral_tsum_eq hh'
  have hlhs : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∑' u : distinctTuples 1 ω.pts, h' (u.1, ω.eraseSet (range u.1))) =
      fun ω ↦ ∑' u : ω.pts, h (u.1, ω.erasePt u.1) := funext fun ω ↦ by
    have heq : (fun u : distinctTuples 1 ω.pts ↦ h' (u.1, ω.eraseSet (range u.1))) =
        fun u ↦ h ((distinctTuplesOneEquiv ω.pts u : EuclideanSpace ℝ (Fin d)),
          ω.erasePt (distinctTuplesOneEquiv ω.pts u : EuclideanSpace ℝ (Fin d))) :=
      funext fun u ↦ by
        simp [h', eraseSet_range_finOne, coe_distinctTuplesOneEquiv_apply]
    rw [heq]
    exact (distinctTuplesOneEquiv ω.pts).tsum_eq (fun u : ω.pts ↦ h (u.1, ω.erasePt u.1))
  rw [hlhs] at hgnz
  rw [hgnz]
  refine lintegral_congr fun ω ↦ ?_
  exact lintegral_pi_finOne_eq_volume
    (fun u : Fin 1 → EuclideanSpace ℝ (Fin d) ↦ h' (u, ω) * lam u ω)

private lemma tsum_window_erasePt_nonneg_toReal
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D)
    (g : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ) :
    (∑' u : ↑(ω.pts ∩ D), max (g u.1 (ω.erasePt u.1)) 0) =
      (∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (g u.1 (ω.erasePt u.1)) 0)).toReal := by
  have := (ω.finite_inter hDb).fintype
  rw [tsum_fintype, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (ENNReal.toReal_ofReal (le_max_right _ _)).symm

private lemma tsum_window_erasePt_eq_toReal_sub
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D)
    (g : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ) :
    (∑' u : ↑(ω.pts ∩ D), g u.1 (ω.erasePt u.1)) =
      (∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (g u.1 (ω.erasePt u.1)) 0)).toReal -
        (∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (-g u.1 (ω.erasePt u.1)) 0)).toReal := by
  have := (ω.finite_inter hDb).fintype
  rw [← tsum_window_erasePt_nonneg_toReal hDb g,
    ← tsum_window_erasePt_nonneg_toReal hDb (fun u η ↦ -g u η),
    tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (max_zero_sub_max_neg_zero_eq_self (g u.1 (ω.erasePt u.1))).symm

/-- First-order (`k = 1`) signed Bochner GNZ identity on bounded measurable windows `D`. -/
theorem HasPapangelouIntensity.integral_tsum_one_eq
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hP : HasPapangelouIntensity P 1 (fun v ω ↦ ENNReal.ofReal (lam (v 0) ω)))
    (hlam_meas : Measurable (Function.uncurry lam))
    (hlam_nonneg : ∀ u ω, 0 ≤ lam u ω) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDb : IsBounded D) (hDm : MeasurableSet D)
    {f : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_int : Integrable
      (fun p : PointConfig (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        f p.2 p.1 * lam p.2 p.1)
      (P.prod (volume.restrict D))) :
    Integrable (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        ∑' u : ↑(ω.pts ∩ D), f u.1 (ω.erasePt u.1)) P ∧
      ∫ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
          (∑' u : ↑(ω.pts ∩ D), f u.1 (ω.erasePt u.1)) ∂P =
        ∫ p : PointConfig (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d),
          f p.2 p.1 * lam p.2 p.1 ∂(P.prod (volume.restrict D)) := by
  have := hP.isProbabilityMeasure
  let fPos : EuclideanSpace ℝ (Fin d) × PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ (D ×ˢ univ).indicator (fun q ↦ max (f q.1 q.2) 0) p
  let fNeg : EuclideanSpace ℝ (Fin d) × PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ (D ×ˢ univ).indicator (fun q ↦ max (-f q.1 q.2) 0) p
  have hfPos_m : Measurable fPos :=
    (hf_meas.max measurable_const).indicator (hDm.prod MeasurableSet.univ)
  have hfNeg_m : Measurable fNeg :=
    (hf_meas.neg.max measurable_const).indicator (hDm.prod MeasurableSet.univ)
  let FPos : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ ∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (f u.1 (ω.erasePt u.1)) 0)
  let FNeg : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ ∑' u : ↑(ω.pts ∩ D), ENNReal.ofReal (max (-f u.1 (ω.erasePt u.1)) 0)
  have hFPos_m : Measurable FPos := by
    have hm : Measurable fun p : PointConfig (EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (max (f p.2 (p.1.erasePt p.2)) 0) :=
      ((hf_meas.comp (measurable_snd.prodMk
        (measurable_erasePt_pair.comp measurable_swap))).max measurable_const).ennreal_ofReal
    exact (measurable_tsum_window_prod hDb hDm hm).comp (measurable_id.prodMk measurable_id)
  have hFNeg_m : Measurable FNeg := by
    have hm : Measurable fun p : PointConfig (EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (max (-f p.2 (p.1.erasePt p.2)) 0) :=
      (((hf_meas.comp (measurable_snd.prodMk
        (measurable_erasePt_pair.comp measurable_swap))).neg).max
          measurable_const).ennreal_ofReal
    exact (measurable_tsum_window_prod hDb hDm hm).comp (measurable_id.prodMk measurable_id)
  have hFPos_eq (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      FPos ω = ∑' u : ω.pts, ENNReal.ofReal (fPos (u.1, ω.erasePt u.1)) := by
    dsimp only [FPos]
    rw [tsum_subtype ω.pts (fun u ↦ ENNReal.ofReal (fPos (u, ω.erasePt u))),
      tsum_subtype (ω.pts ∩ D) (fun u ↦ ENNReal.ofReal (max (f u (ω.erasePt u)) 0))]
    refine tsum_congr fun u ↦ ?_
    by_cases huω : u ∈ ω.pts <;> by_cases huD : u ∈ D <;> simp [fPos, huω, huD]
  have hFNeg_eq (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      FNeg ω = ∑' u : ω.pts, ENNReal.ofReal (fNeg (u.1, ω.erasePt u.1)) := by
    dsimp only [FNeg]
    rw [tsum_subtype ω.pts (fun u ↦ ENNReal.ofReal (fNeg (u, ω.erasePt u))),
      tsum_subtype (ω.pts ∩ D) (fun u ↦ ENNReal.ofReal (max (-f u (ω.erasePt u)) 0))]
    refine tsum_congr fun u ↦ ?_
    by_cases huω : u ∈ ω.pts <;> by_cases huD : u ∈ D <;> simp [fNeg, huω, huD]
  let gPos : PointConfig (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (f p.2 p.1 * lam p.2 p.1)
  let gNeg : PointConfig (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (-(f p.2 p.1 * lam p.2 p.1))
  have hgPos_m : Measurable gPos :=
    ((hf_meas.comp measurable_swap).mul (hlam_meas.comp measurable_swap)).ennreal_ofReal
  have hgNeg_m : Measurable gNeg :=
    (((hf_meas.comp measurable_swap).mul (hlam_meas.comp measurable_swap)).neg).ennreal_ofReal
  have hLPos : ∫⁻ ω, FPos ω ∂P = ∫⁻ p, gPos p ∂(P.prod (volume.restrict D)) := by
    simp_rw [hFPos_eq]
    rw [hP.lintegral_tsum_one_eq hfPos_m.ennreal_ofReal, lintegral_prod _ hgPos_m.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_indicator hDm]
    refine lintegral_congr fun u ↦ ?_
    by_cases huD : u ∈ D
    · rw [indicator_of_mem huD]
      simp only [fPos, gPos, indicator_of_mem (mk_mem_prod huD (mem_univ ω)),
        ← ENNReal.ofReal_mul (le_max_right _ _)]
      by_cases hfu : 0 ≤ f u ω
      · rw [max_eq_left hfu]
      · have hle : f u ω ≤ 0 := le_of_not_ge hfu
        rw [max_eq_right hle, zero_mul, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle (hlam_nonneg u ω))]
    · rw [indicator_of_notMem huD]; simp [fPos, huD]
  have hLNeg : ∫⁻ ω, FNeg ω ∂P = ∫⁻ p, gNeg p ∂(P.prod (volume.restrict D)) := by
    simp_rw [hFNeg_eq]
    rw [hP.lintegral_tsum_one_eq hfNeg_m.ennreal_ofReal, lintegral_prod _ hgNeg_m.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_indicator hDm]
    refine lintegral_congr fun u ↦ ?_
    by_cases huD : u ∈ D
    · rw [indicator_of_mem huD]
      simp only [fNeg, gNeg, indicator_of_mem (mk_mem_prod huD (mem_univ ω)),
        ← ENNReal.ofReal_mul (le_max_right _ _)]
      by_cases hfu : 0 ≤ -f u ω
      · rw [max_eq_left hfu, neg_mul]
      · have hle : -f u ω ≤ 0 := le_of_not_ge hfu
        rw [max_eq_right hle, zero_mul, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (neg_mul (f u ω) (lam u ω) ▸
            mul_nonpos_of_nonpos_of_nonneg hle (hlam_nonneg u ω))]
    · rw [indicator_of_notMem huD]; simp [fNeg, huD]
  have hPos_lt : ∫⁻ ω, FPos ω ∂P < ∞ := by
    rw [hLPos]
    refine (lintegral_mono fun p ↦ ?_).trans_lt hf_int.2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans_eq (Real.norm_eq_abs (f p.2 p.1 * lam p.2 p.1)).symm)
  have hNeg_lt : ∫⁻ ω, FNeg ω ∂P < ∞ := by
    rw [hLNeg]
    refine (lintegral_mono fun p ↦ ?_).trans_lt hf_int.2
    rw [← ofReal_norm, ← norm_neg]
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans_eq (Real.norm_eq_abs (-(f p.2 p.1 * lam p.2 p.1))).symm)
  have hPos_int : Integrable (fun ω ↦ (FPos ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hFPos_m.aemeasurable hPos_lt.ne
  have hNeg_int : Integrable (fun ω ↦ (FNeg ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hFNeg_m.aemeasurable hNeg_lt.ne
  have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        ∑' u : ↑(ω.pts ∩ D), f u.1 (ω.erasePt u.1)) =
      fun ω ↦ (FPos ω).toReal - (FNeg ω).toReal :=
    funext fun ω ↦ tsum_window_erasePt_eq_toReal_sub hDb f
  rw [heq]
  refine ⟨hPos_int.sub hNeg_int, ?_⟩
  rw [integral_sub hPos_int hNeg_int,
    integral_toReal hFPos_m.aemeasurable (ae_lt_top hFPos_m hPos_lt.ne),
    integral_toReal hFNeg_m.aemeasurable (ae_lt_top hFNeg_m hNeg_lt.ne),
    hLPos, hLNeg, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int]

/-- Equivalence between `SatisfiesGNZ` for a jointly measurable pair potential `φ` and
`HasPapangelouIntensity P 1`. -/
theorem satisfiesGNZ_iff_hasPapangelouIntensity_one
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0)
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) :
    SatisfiesGNZ (volume : Measure (EuclideanSpace ℝ (Fin d))) φ z β P ↔
      HasPapangelouIntensity P 1
        (fun u ω ↦ (z : ℝ≥0∞) * insertionBoltzmannFactor φ β (u 0) ω) := by
  have hibf_m : Measurable
      (Function.uncurry (insertionBoltzmannFactor φ β :
        EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) :=
    measurable_insertionBoltzmannFactor hφ_meas β
  constructor
  · intro hgnz
    have := hgnz.isProbabilityMeasure
    refine hasPapangelouIntensity_iff.mpr ⟨this, fun h hh ↦ ?_⟩
    let h' : EuclideanSpace ℝ (Fin d) × PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun p ↦ h (fun _ ↦ p.1, p.2)
    have hh' : Measurable h' :=
      hh.comp ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd)
    have hlhs : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        ∑' u : distinctTuples 1 ω.pts, h (u.1, ω.eraseSet (range u.1))) =
        fun ω ↦ ∑' u : ω.pts, h' (u.1, ω.erasePt u.1) := funext fun ω ↦ by
      have heq : (fun u : distinctTuples 1 ω.pts ↦ h (u.1, ω.eraseSet (range u.1))) =
          fun u ↦ h' ((distinctTuplesOneEquiv ω.pts u : EuclideanSpace ℝ (Fin d)),
            ω.erasePt (distinctTuplesOneEquiv ω.pts u : EuclideanSpace ℝ (Fin d))) :=
        funext fun u ↦ by
          simp only [h', eraseSet_range_finOne, coe_distinctTuplesOneEquiv_apply]
          congr 2
          ext i
          rw [Fin.fin_one_eq_zero i]
      rw [heq]
      exact (distinctTuplesOneEquiv ω.pts).tsum_eq (fun u : ω.pts ↦ h' (u.1, ω.erasePt u.1))
    rw [hlhs, hgnz.lintegral_tsum_eq hh']
    have hprod_m : Measurable (Function.uncurry fun u ω ↦
        h' (u, ω) * insertionBoltzmannFactor φ β u ω) :=
      hh'.mul hibf_m
    have hm_omega : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        ∫⁻ u : EuclideanSpace ℝ (Fin d),
          h' (u, ω) * insertionBoltzmannFactor φ β u ω ∂volume :=
      ((hh'.comp measurable_swap).mul (hibf_m.comp measurable_swap)).lintegral_prod_right'
    calc
      (z : ℝ≥0∞) * ∫⁻ u, ∫⁻ ω, h' (u, ω) * insertionBoltzmannFactor φ β u ω ∂P ∂volume
          = (z : ℝ≥0∞) * ∫⁻ ω, ∫⁻ u, h' (u, ω) * insertionBoltzmannFactor φ β u ω ∂volume ∂P := by
            rw [lintegral_lintegral_swap hprod_m.aemeasurable]
      _ = ∫⁻ ω, (z : ℝ≥0∞) *
            ∫⁻ u, h' (u, ω) * insertionBoltzmannFactor φ β u ω ∂volume ∂P :=
            (lintegral_const_mul (z : ℝ≥0∞) hm_omega).symm
      _ = ∫⁻ ω, ∫⁻ u : Fin 1 → EuclideanSpace ℝ (Fin d),
            h (u, ω) * ((z : ℝ≥0∞) * insertionBoltzmannFactor φ β (u 0) ω)
              ∂(Measure.pi fun _ ↦ volume) ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            have hm_u : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
                h' (u, ω) * insertionBoltzmannFactor φ β u ω :=
              (hh'.comp (measurable_id.prodMk measurable_const)).mul
                (hibf_m.comp (measurable_id.prodMk measurable_const))
            rw [lintegral_pi_finOne_eq_volume, ← lintegral_const_mul (z : ℝ≥0∞) hm_u]
            refine lintegral_congr fun u ↦ ?_
            dsimp [h']
            ring
  · intro hpap
    have := hpap.isProbabilityMeasure
    refine satisfiesGNZ_iff.mpr ⟨this, fun F hF ↦ ?_⟩
    rw [hpap.lintegral_tsum_one_eq hF]
    have hprod_m : Measurable (Function.uncurry fun ω (u : EuclideanSpace ℝ (Fin d)) ↦
        F (u, ω) * ((z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω)) :=
      (hF.comp measurable_swap).mul (measurable_const.mul (hibf_m.comp measurable_swap))
    have hm_u : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
          F (u, ω) * insertionBoltzmannFactor φ β u ω ∂P :=
      (hF.mul hibf_m).lintegral_prod_right'
    calc
      (∫⁻ ω, ∫⁻ u, F (u, ω) * ((z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω) ∂volume ∂P)
          = ∫⁻ u, ∫⁻ ω, F (u, ω) * ((z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω) ∂P ∂volume :=
            lintegral_lintegral_swap hprod_m.aemeasurable
      _ = ∫⁻ u, (z : ℝ≥0∞) * ∫⁻ ω, F (u, ω) * insertionBoltzmannFactor φ β u ω ∂P ∂volume := by
            refine lintegral_congr fun u ↦ ?_
            have hm_ω : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
                F (u, ω) * insertionBoltzmannFactor φ β u ω :=
              (hF.comp (measurable_const.prodMk measurable_id)).mul
                (hibf_m.comp (measurable_const.prodMk measurable_id))
            symm
            rw [← lintegral_const_mul (z : ℝ≥0∞) hm_ω]
            refine lintegral_congr fun ω ↦ ?_
            ring
      _ = (z : ℝ≥0∞) * ∫⁻ u, ∫⁻ ω, F (u, ω) * insertionBoltzmannFactor φ β u ω ∂P ∂volume :=
            lintegral_const_mul (z : ℝ≥0∞) hm_u

/-- Marginal identity between the `k`-th order intensity function and the expected `k`-th order
Papangelou conditional intensity: `\rho^{(k)}(u) = \mathbb{E}\{\lambda^{(k)}(u, \mathbf{X})\}`
almost everywhere (line 179). -/
theorem HasIntensityFun.ae_eq_lintegral_papangelou
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} {k : ℕ}
    {ρ : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {lam : (Fin k → EuclideanSpace ℝ (Fin d)) →
      PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hρ : HasIntensityFun P k ρ) (hlam : HasPapangelouIntensity P k lam)
    (hρ_meas : Measurable ρ) (hlam_meas : Measurable (Function.uncurry lam)) :
    ρ =ᵐ[Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))]
      fun u ↦ ∫⁻ ω, lam u ω ∂P := by
  have := hρ.isProbabilityMeasure
  let μ : Measure (Fin k → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ volume
  have hRHS_meas : Measurable fun u ↦ ∫⁻ ω, lam u ω ∂P := hlam_meas.lintegral_prod_right'
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hρ_meas hRHS_meas fun s hs _ ↦ ?_
  let ind : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    s.indicator (1 : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
  have hind_m : Measurable ind := measurable_one.indicator hs
  have h1 := hρ.lintegral_tsum_eq hind_m
  have h2 := hlam.lintegral_tsum_eq (hind_m.comp measurable_fst)
  have heq_lhs : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∑' u : distinctTuples k ω.pts, ind u.1) =
      fun ω ↦ ∑' u : distinctTuples k ω.pts,
        (ind ∘ Prod.fst) (u.1, ω.eraseSet (range u.1)) := rfl
  rw [heq_lhs, h2] at h1
  dsimp only [Function.comp_apply] at h1
  have hswap :
      (∫⁻ ω, ∫⁻ u, ind u * lam u ω ∂μ ∂P) =
        ∫⁻ u, ∫⁻ ω, ind u * lam u ω ∂P ∂μ := by
    refine lintegral_lintegral_swap ?_
    exact ((hind_m.comp measurable_snd).mul (hlam_meas.comp measurable_swap)).aemeasurable
  rw [hswap] at h1
  have hset1 : ∫⁻ u, ind u * ρ u ∂μ = ∫⁻ u in s, ρ u ∂μ := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s <;> simp [ind, hu]
  have hset2 :
      (∫⁻ u, ∫⁻ ω, ind u * lam u ω ∂P ∂μ) =
        ∫⁻ u in s, (∫⁻ ω, lam u ω ∂P) ∂μ := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s <;> simp [ind, hu]
  rw [← hset1, ← hset2]
  exact h1.symm

/-- First-order (`k = 1`) Lebesgue marginal identity `\rho(u) = \mathbb{E}[\lambda(u, \mathbf{X})]`
almost everywhere (line 179). -/
theorem HasIntensityFun.ae_eq_lintegral_papangelou_one
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hρ : HasIntensityFun P 1 (fun v ↦ ρ (v 0)))
    (hlam : HasPapangelouIntensity P 1 (fun v ω ↦ lam (v 0) ω))
    (hρ_meas : Measurable ρ) (hlam_meas : Measurable (Function.uncurry lam)) :
    ρ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] fun u ↦ ∫⁻ ω, lam u ω ∂P := by
  have hρ1_m : Measurable (fun v : Fin 1 → EuclideanSpace ℝ (Fin d) ↦ ρ (v 0)) :=
    hρ_meas.comp (measurable_pi_apply 0)
  have hlam1_m : Measurable (Function.uncurry
      (fun (v : Fin 1 → EuclideanSpace ℝ (Fin d)) ω ↦ lam (v 0) ω)) := by
    have heq : Function.uncurry (fun (v : Fin 1 → EuclideanSpace ℝ (Fin d)) ω ↦ lam (v 0) ω) =
        Function.uncurry lam ∘ fun p ↦ (p.1 0, p.2) := rfl
    rw [heq]
    exact hlam_meas.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  have hae := hρ.ae_eq_lintegral_papangelou hlam hρ1_m hlam1_m
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin 1 → EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin d))).symm
  have hmp : MeasurePreserving e volume (Measure.pi fun _ : Fin 1 ↦ volume) :=
    (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin d))).symm
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with u hu
  exact hu

/-- First-order (`k = 1`) Bochner marginal identity `\rho(u) = \mathbb{E}[\lambda(u, \mathbf{X})]`
almost everywhere. -/
theorem HasIntensityFun.ae_eq_integral_papangelou_one
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hρ : HasIntensityFun P 1 (fun v ↦ ENNReal.ofReal (ρ (v 0))))
    (hlam : HasPapangelouIntensity P 1 (fun v ω ↦ ENNReal.ofReal (lam (v 0) ω)))
    (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ u, 0 ≤ ρ u)
    (hlam_meas : Measurable (Function.uncurry lam)) (hlam_nonneg : ∀ u ω, 0 ≤ lam u ω) :
    ρ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] fun u ↦ ∫ ω, lam u ω ∂P := by
  have hlam_er_m : Measurable (Function.uncurry fun u ω ↦ ENNReal.ofReal (lam u ω)) := by
    have heq : (Function.uncurry fun u ω ↦ ENNReal.ofReal (lam u ω)) =
        fun p ↦ ENNReal.ofReal (Function.uncurry lam p) := rfl
    rw [heq]
    exact hlam_meas.ennreal_ofReal
  have hae := HasIntensityFun.ae_eq_lintegral_papangelou_one
    (ρ := fun u ↦ ENNReal.ofReal (ρ u)) (lam := fun u ω ↦ ENNReal.ofReal (lam u ω))
    hρ hlam hρ_meas.ennreal_ofReal hlam_er_m
  filter_upwards [hae] with u hu
  have hl_m : Measurable (lam u) := hlam_meas.comp (measurable_const.prodMk measurable_id)
  have hi : ∫ ω, lam u ω ∂P = (∫⁻ ω, ENNReal.ofReal (lam u ω) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hlam_nonneg u))
      hl_m.aestronglyMeasurable
  rw [hi, ← hu, ENNReal.toReal_ofReal (hρ_nonneg u)]

end CampbellAndGNZ

/-! ### 2. Inhomogeneous Poisson Point Processes -/

section PoissonPointProcesses

variable {d : ℕ}

/-- Inhomogeneous Poisson point process on `S ⊆ ℝ^d` with locally integrable intensity `ρ ≥ 0`:
counts on disjoint bounded measurable subsets of `S` are independent, and
the count in every bounded measurable `B ⊆ S` follows `poissonMeasure (∫ u in B, ρ u).toNNReal`. -/
def IsInhomPoissonPointProcess (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (S : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ LocallyIntegrable ρ volume ∧ (∀ u ∈ S, 0 ≤ ρ u) ∧
    (∀ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, MeasurableSet (B i) ∧ IsBounded (B i) ∧ B i ⊆ S) →
      Pairwise (Disjoint on B) →
      iIndepFun (fun i ω ↦ windowCount (B i) ω) P) ∧
    (∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → IsBounded B → B ⊆ S →
      HasLaw (fun ω ↦ windowCount B ω) (poissonMeasure (∫ u in B, ρ u).toNNReal) P)

theorem isInhomPoissonPointProcess_def
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (S : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsInhomPoissonPointProcess P S ρ ↔
      IsProbabilityMeasure P ∧ LocallyIntegrable ρ volume ∧ (∀ u ∈ S, 0 ≤ ρ u) ∧
        (∀ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin d))),
          (∀ i, MeasurableSet (B i) ∧ IsBounded (B i) ∧ B i ⊆ S) →
          Pairwise (Disjoint on B) →
          iIndepFun (fun i ω ↦ windowCount (B i) ω) P) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → IsBounded B → B ⊆ S →
          HasLaw (fun ω ↦ windowCount B ω) (poissonMeasure (∫ u in B, ρ u).toNNReal) P) :=
  Iff.rfl

@[simp, grind =]
theorem isInhomPoissonPointProcess_iff
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {S : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsInhomPoissonPointProcess P S ρ ↔
      IsProbabilityMeasure P ∧ LocallyIntegrable ρ volume ∧ (∀ u ∈ S, 0 ≤ ρ u) ∧
        (∀ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin d))),
          (∀ i, MeasurableSet (B i) ∧ IsBounded (B i) ∧ B i ⊆ S) →
          Pairwise (Disjoint on B) →
          iIndepFun (fun i ω ↦ windowCount (B i) ω) P) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → IsBounded B → B ⊆ S →
          HasLaw (fun ω ↦ windowCount B ω) (poissonMeasure (∫ u in B, ρ u).toNNReal) P) :=
  Iff.rfl

private lemma windowCount_eq_natFloor_toMeasure
    (B : Set (EuclideanSpace ℝ (Fin d))) (hBb : IsBounded B) (hBm : MeasurableSet B)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowCount B ω = ⌊(ω.toMeasure B).toNNReal⌋₊ := by
  rw [windowCount_apply, ω.toMeasure_apply hBm, ← (ω.finite_inter hBb).cast_ncard_eq,
    ENat.toENNReal_coe, ENNReal.toNNReal_natCast, Nat.floor_natCast]

private lemma integrableOn_of_isBounded
    {B : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_loc : LocallyIntegrable ρ volume) (hBb : IsBounded B) :
    IntegrableOn ρ B volume := by
  by_cases hne : Nonempty (EuclideanSpace ℝ (Fin d))
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr⟩ := hBb.subset_closedBall x₀
    exact (hρ_loc.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set hr
  · have : IsEmpty (EuclideanSpace ℝ (Fin d)) := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty B]
    exact integrableOn_empty

private lemma withDensity_restrict_apply_eq_ofReal_integral
    {S B : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_loc : LocallyIntegrable ρ volume) (hρ_nonneg : ∀ u ∈ S, 0 ≤ ρ u)
    (hBm : MeasurableSet B) (hBb : IsBounded B) (hBS : B ⊆ S) :
    ((volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u))) B =
      ENNReal.ofReal (∫ u in B, ρ u) := by
  have hint := integrableOn_of_isBounded hρ_loc hBb
  rw [withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_eq_left.mpr hBS]
  have hnonneg : 0 ≤ᵐ[volume.restrict B] ρ :=
    (ae_restrict_mem hBm).mono fun u hu ↦ hρ_nonneg u (hBS hu)
  exact (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm

/-- Any `IsPoissonRandomMeasure` for `PointConfig.toMeasure` with intensity
`(volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u))` is an inhomogeneous Poisson point
process in the sense of `\label{def:poisson}`. -/
theorem isInhomPoissonPointProcess_of_isPoissonRandomMeasure
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {S : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_loc : LocallyIntegrable ρ volume) (hρ_nonneg : ∀ u ∈ S, 0 ≤ ρ u)
    (hP : IsPoissonRandomMeasure P PointConfig.toMeasure
      ((volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u)))) :
    IsInhomPoissonPointProcess P S ρ := by
  let Λ := (volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u))
  refine ⟨hP.isProbabilityMeasure, hρ_loc, hρ_nonneg, fun m B hB hdisj ↦ ?_,
      fun B hBm hBb hBS ↦ ?_⟩
  · have hind := (hP.iIndepFun_eval (fun i ↦ (hB i).1) hdisj).comp
      (fun _ (x : ℝ≥0∞) ↦ ⌊x.toNNReal⌋₊) (fun _ ↦ by fun_prop)
    have hfun : (fun i (ω : PointConfig (EuclideanSpace ℝ (Fin d))) ↦ windowCount (B i) ω) =
        fun i ω ↦ ⌊(ω.toMeasure (B i)).toNNReal⌋₊ := by
      ext i ω
      exact windowCount_eq_natFloor_toMeasure (B i) (hB i).2.1 (hB i).1 ω
    rwa [hfun]
  · have hΛ_eq : Λ B = ENNReal.ofReal (∫ u in B, ρ u) :=
      withDensity_restrict_apply_eq_ofReal_integral hρ_loc hρ_nonneg hBm hBb hBS
    have hfin : Λ B < ∞ := hΛ_eq ▸ ENNReal.ofReal_lt_top
    have hlaw := hP.hasLaw_natFloor hBm hfin
    have hfun : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ windowCount B ω) =
        fun ω ↦ ⌊(ω.toMeasure B).toNNReal⌋₊ :=
      funext (windowCount_eq_natFloor_toMeasure B hBb hBm)
    have hrate : (Λ B).toNNReal = (∫ u in B, ρ u).toNNReal := by
      rw [hΛ_eq]
      rfl
    rw [hfun, ← hrate]
    exact hlaw

private lemma nontrivial_euclideanSpace_neZero {d : ℕ} [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h ↦ by
    have h0 := congrArg
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) h
    simp at h0⟩⟩

private lemma nullSingletonClass_withDensity_volume {d : ℕ} [NeZero d]
    (S : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    NullSingletonClass ((volume.restrict S).withDensity g) := by
  have := nontrivial_euclideanSpace_neZero (d := d)
  refine ⟨fun x ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton x)]
  have hzero : (volume.restrict S) {x} = 0 :=
    le_antisymm ((Measure.restrict_apply_le S {x}).trans (measure_singleton x).le) bot_le
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

private lemma isLocallyFiniteMeasure_withDensity_of_locallyIntegrable
    (S : Set (EuclideanSpace ℝ (Fin d))) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_loc : LocallyIntegrable ρ volume) :
    IsLocallyFiniteMeasure ((volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u))) := by
  refine ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  refine (measure_mono Metric.ball_subset_closedBall).trans_lt ?_
  rw [withDensity_apply _ measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall]
  have hint : IntegrableOn ρ (Metric.closedBall x 1 ∩ S) volume :=
    (hρ_loc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set inter_subset_left
  have hle : (∫⁻ u in Metric.closedBall x 1 ∩ S, ENNReal.ofReal (ρ u)) ≤
      ∫⁻ u in Metric.closedBall x 1 ∩ S, ‖ρ u‖ₑ := by
    refine lintegral_mono fun u ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact hle.trans_lt hint.2

/-- Canonical realization of an inhomogeneous Poisson point process via
`poissonConfigMeasure` for locally integrable `ρ ≥ 0` on `S`. -/
theorem isInhomPoissonPointProcess_poissonConfigMeasure [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_loc : LocallyIntegrable ρ volume) (hρ_nonneg : ∀ u ∈ S, 0 ≤ ρ u) :
    IsInhomPoissonPointProcess
      (poissonConfigMeasure 1 ((volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u))))
      S ρ := by
  let Λ := (volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u))
  have := isLocallyFiniteMeasure_withDensity_of_locallyIntegrable S hρ_loc
  have := nullSingletonClass_withDensity_volume S (fun u ↦ ENNReal.ofReal (ρ u))
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (1 : ℝ≥0) Λ
  rw [one_smul] at hprm
  exact isInhomPoissonPointProcess_of_isPoissonRandomMeasure hρ_loc hρ_nonneg hprm

/-- Existence of an inhomogeneous Poisson point process for every locally
integrable intensity `ρ` nonnegative on `S ⊆ ℝ^d` (`[NeZero d]`). -/
theorem exists_isInhomPoissonPointProcess [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_loc : LocallyIntegrable ρ volume) (hρ_nonneg : ∀ u ∈ S, 0 ≤ ρ u) :
    ∃ P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))), IsInhomPoissonPointProcess P S ρ :=
  ⟨poissonConfigMeasure 1 ((volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (ρ u))),
    isInhomPoissonPointProcess_poissonConfigMeasure hρ_loc hρ_nonneg⟩

/-- Product `k`-th order intensity formula `\rho^{(k)}(u_1, \dots, u_k) = \prod_i \rho(u_i)`
for an inhomogeneous Poisson point process on `ℝ^d` (line 199). -/
theorem hasIntensityFun_poissonConfigMeasure [NeZero d]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_loc : LocallyIntegrable ρ volume)
    (hρ_meas : Measurable ρ) (k : ℕ) :
    HasIntensityFun
      (poissonConfigMeasure 1 (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ u)))) k
      (fun u ↦ ∏ i : Fin k, ENNReal.ofReal (ρ (u i))) := by
  let Λ := (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
    (fun u ↦ ENNReal.ofReal (ρ u))
  have : IsLocallyFiniteMeasure Λ := by
    simpa [Λ, Measure.restrict_univ] using
      isLocallyFiniteMeasure_withDensity_of_locallyIntegrable (d := d) univ hρ_loc
  have : NullSingletonClass Λ := by
    simpa [Λ, Measure.restrict_univ] using
      nullSingletonClass_withDensity_volume (d := d) univ (fun u ↦ ENNReal.ofReal (ρ u))
  refine hasIntensityFun_iff.mpr ⟨inferInstance, fun h hh ↦ ?_⟩
  have hsm := lintegral_tsum_distinctTuples_poissonConfigMeasure 1 Λ k
    (F := fun p ↦ h p.1) (hh.comp measurable_fst)
  simp only [ENNReal.coe_one, one_pow, one_mul, lintegral_const, measure_univ, mul_one] at hsm
  rw [hsm, MeasureTheory.pi_withDensity (fun _ : Fin k ↦ (volume : Measure _))
    (fun _ ↦ hρ_meas.ennreal_ofReal)]
  have hwd := lintegral_withDensity_eq_lintegral_mul (Measure.pi fun _ : Fin k ↦ volume)
    (Finset.measurable_prod Finset.univ fun i _ ↦
      hρ_meas.ennreal_ofReal.comp (measurable_pi_apply i)) hh
  dsimp only [Function.comp_def] at hwd
  rw [hwd]
  refine lintegral_congr fun u ↦ ?_
  simp only [Pi.mul_apply, mul_comm]

/-- Product `k`-th order Papangelou conditional intensity formula
`\lambda^{(k)}(\{u_1, \dots, u_k\}, \mathbf{X}) = \prod_i \rho(u_i)` for an inhomogeneous
Poisson point process on `ℝ^d` (line 199). -/
theorem hasPapangelouIntensity_poissonConfigMeasure [NeZero d]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_loc : LocallyIntegrable ρ volume)
    (hρ_meas : Measurable ρ) (k : ℕ) :
    HasPapangelouIntensity
      (poissonConfigMeasure 1 (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ u)))) k
      (fun u _ ↦ ∏ i : Fin k, ENNReal.ofReal (ρ (u i))) := by
  let Λ := (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
    (fun u ↦ ENNReal.ofReal (ρ u))
  have : IsLocallyFiniteMeasure Λ := by
    simpa [Λ, Measure.restrict_univ] using
      isLocallyFiniteMeasure_withDensity_of_locallyIntegrable (d := d) univ hρ_loc
  have : NullSingletonClass Λ := by
    simpa [Λ, Measure.restrict_univ] using
      nullSingletonClass_withDensity_volume (d := d) univ (fun u ↦ ENNReal.ofReal (ρ u))
  refine hasPapangelouIntensity_iff.mpr ⟨inferInstance, fun h hh ↦ ?_⟩
  have hsm := lintegral_tsum_distinctTuples_poissonConfigMeasure 1 Λ k hh
  simp only [ENNReal.coe_one, one_pow, one_mul] at hsm
  rw [hsm, MeasureTheory.pi_withDensity (fun _ : Fin k ↦ (volume : Measure _))
    (fun _ ↦ hρ_meas.ennreal_ofReal)]
  have hinter_m : Measurable fun u : Fin k → EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ ω, h (u, ω) ∂(poissonConfigMeasure 1 Λ) :=
    hh.lintegral_prod_right'
  have hwd := lintegral_withDensity_eq_lintegral_mul (Measure.pi fun _ : Fin k ↦ volume)
    (Finset.measurable_prod Finset.univ fun i _ ↦
      hρ_meas.ennreal_ofReal.comp (measurable_pi_apply i)) hinter_m
  dsimp only [Function.comp_def] at hwd
  rw [hwd]
  have heq : (fun u : Fin k → EuclideanSpace ℝ (Fin d) ↦
      ((fun a : Fin k → EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin k, ENNReal.ofReal (ρ (a i))) *
        fun v ↦ ∫⁻ ω, h (v, ω) ∂(poissonConfigMeasure 1 Λ)) u) =
      fun u ↦ ∫⁻ ω, h (u, ω) * (∏ i : Fin k, ENNReal.ofReal (ρ (u i)))
        ∂(poissonConfigMeasure 1 Λ) := funext fun u ↦ by
    simp only [Pi.mul_apply]
    have hm_ω : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ h (u, ω) :=
      hh.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul (∏ i : Fin k, ENNReal.ofReal (ρ (u i))) hm_ω]
    refine lintegral_congr fun ω ↦ ?_
    rw [mul_comm]
  rw [heq]
  have hswap_m : Measurable (Function.uncurry fun (u : Fin k → EuclideanSpace ℝ (Fin d))
      (ω : PointConfig (EuclideanSpace ℝ (Fin d))) ↦
      h (u, ω) * (∏ i : Fin k, ENNReal.ofReal (ρ (u i)))) :=
    hh.mul (Finset.measurable_prod Finset.univ fun i _ ↦
      hρ_meas.ennreal_ofReal.comp ((measurable_pi_apply i).comp measurable_fst))
  exact lintegral_lintegral_swap hswap_m.aemeasurable

end PoissonPointProcesses

/-! ### 3. Exponential-Family Models, LSFR (`\eqref{eq:lsfr}`), and Strauss Example -/

section ExponentialModelsAndLSFR

variable {d : ℕ}

/-- Exponential-family spatial intensity `\rho(u; \beta_\rho) = \exp(\beta_\rho^\top z(u))`
(`\eqref{eq:model2}`). -/
@[expose]
def expIntensity {p : ℕ} (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp ⟪β, z u⟫_ℝ

theorem expIntensity_def {p : ℕ} (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d)) :
    expIntensity z β u = Real.exp ⟪β, z u⟫_ℝ :=
  rfl

@[simp, grind =]
theorem expIntensity_apply {p : ℕ} (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d)) :
    expIntensity z β u = Real.exp ⟪β, z u⟫_ℝ :=
  rfl

theorem expIntensity_pos {p : ℕ} (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d)) :
    0 < expIntensity z β u :=
  Real.exp_pos _

theorem expIntensity_nonneg {p : ℕ} (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ expIntensity z β u :=
  (expIntensity_pos z β u).le

/-- Measurability of `u ↦ expIntensity z β u` for measurable covariates `z`. -/
@[fun_prop]
theorem measurable_expIntensity {p : ℕ}
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz : Measurable z) (β : EuclideanSpace ℝ (Fin p)) :
    Measurable (expIntensity z β) :=
  Real.continuous_exp.measurable.comp ((continuous_const.inner continuous_id).measurable.comp hz)

/-- Exponential-family Papangelou conditional intensity
`\lambda(u, \mathbf{x}; \beta_\lambda) = \exp(\beta_\lambda^\top z_\lambda(u, \mathbf{x}))`
(`\eqref{eq:model2}`). -/
@[expose]
def expCondIntensity {p : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Real.exp ⟪β, z u ω⟫_ℝ

theorem expCondIntensity_def {p : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    expCondIntensity z β u ω = Real.exp ⟪β, z u ω⟫_ℝ :=
  rfl

@[simp, grind =]
theorem expCondIntensity_apply {p : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    expCondIntensity z β u ω = Real.exp ⟪β, z u ω⟫_ℝ :=
  rfl

theorem expCondIntensity_pos {p : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    0 < expCondIntensity z β u ω :=
  Real.exp_pos _

theorem expCondIntensity_nonneg {p : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    0 ≤ expCondIntensity z β u ω :=
  (expCondIntensity_pos z β u ω).le

/-- Joint measurability of `(u, ω) ↦ expCondIntensity z β u ω` for jointly measurable `z`. -/
@[fun_prop]
theorem measurable_expCondIntensity {p : ℕ}
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (hz : Measurable (Function.uncurry z)) (β : EuclideanSpace ℝ (Fin p)) :
    Measurable (Function.uncurry (expCondIntensity z β)) :=
  Real.continuous_exp.measurable.comp ((continuous_const.inner continuous_id).measurable.comp hz)

/-- Split covariate-interaction exponential conditional intensity
`\lambda(u, \mathbf{x}) = \exp(\beta^\top z(u) + \psi^\top s(u, \mathbf{x}))`
(`\eqref{eq:model}`). -/
@[expose]
def expSplitCondIntensity {p l : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin l))
    (β : EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Real.exp (⟪β, z u⟫_ℝ + ⟪ψ, s u ω⟫_ℝ)

theorem expSplitCondIntensity_def {p l : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin l))
    (β : EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    expSplitCondIntensity z s β ψ u ω = Real.exp (⟪β, z u⟫_ℝ + ⟪ψ, s u ω⟫_ℝ) :=
  rfl

@[simp, grind =]
theorem expSplitCondIntensity_apply {p l : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin l))
    (β : EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    expSplitCondIntensity z s β ψ u ω = Real.exp (⟪β, z u⟫_ℝ + ⟪ψ, s u ω⟫_ℝ) :=
  rfl

/-- Concatenation equivalence between `\eqref{eq:model}` and `\eqref{eq:model2}`
(`\beta_\lambda = (\beta^\top, \psi^\top)^\top`,
`z_\lambda(u, \mathbf{x}) = (z(u)^\top, s(u, \mathbf{x})^\top)^\top`). -/
theorem expSplitCondIntensity_eq_expCondIntensity {p l : ℕ}
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin l))
    (β : EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    expSplitCondIntensity z s β ψ u ω =
      expCondIntensity
        (fun u' ω' ↦ WithLp.toLp 2 (Fin.append (z u').ofLp (s u' ω').ofLp))
        (WithLp.toLp 2 (Fin.append β.ofLp ψ.ofLp)) u ω := by
  simp only [expSplitCondIntensity_apply, expCondIntensity_apply]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.append_right]

/-- Finite-range interaction property (`\eqref{eq:lsfr}`, left): `\lambda(u, \mathbf{x})` depends
on `\mathbf{x}` only through `\mathbf{x} \cap \bar{B}(u, R)`. -/
def HasFiniteRange
    (lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ) (R : ℝ) :
    Prop :=
  ∀ u ω, lam u ω = lam u (ω.window (Metric.closedBall u R))

theorem hasFiniteRange_def
    (lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ) (R : ℝ) :
    HasFiniteRange lam R ↔ ∀ u ω, lam u ω = lam u (ω.window (Metric.closedBall u R)) :=
  Iff.rfl

@[simp, grind =]
theorem hasFiniteRange_iff
    {lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} :
    HasFiniteRange lam R ↔ ∀ u ω, lam u ω = lam u (ω.window (Metric.closedBall u R)) :=
  Iff.rfl

/-- Local stability property (`\eqref{eq:lsfr}`, right):
`\lambda(u, \mathbf{x}) \le \bar\lambda`. -/
def IsLocallyStable
    (lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ)
    (lamBar : ℝ) : Prop :=
  ∀ u ω, lam u ω ≤ lamBar

theorem isLocallyStable_def
    (lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ)
    (lamBar : ℝ) :
    IsLocallyStable lam lamBar ↔ ∀ u ω, lam u ω ≤ lamBar :=
  Iff.rfl

@[simp, grind =]
theorem isLocallyStable_iff
    {lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ}
    {lamBar : ℝ} :
    IsLocallyStable lam lamBar ↔ ∀ u ω, lam u ω ≤ lamBar :=
  Iff.rfl

/-- Combined finite-range and local stability condition (`\eqref{eq:lsfr}`). -/
def SatisfiesLSFR
    (lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ)
    (R lamBar : ℝ) : Prop :=
  HasFiniteRange lam R ∧ IsLocallyStable lam lamBar

theorem satisfiesLSFR_def
    (lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ)
    (R lamBar : ℝ) :
    SatisfiesLSFR lam R lamBar ↔ HasFiniteRange lam R ∧ IsLocallyStable lam lamBar :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesLSFR_iff
    {lam : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ}
    {R lamBar : ℝ} :
    SatisfiesLSFR lam R lamBar ↔ HasFiniteRange lam R ∧ IsLocallyStable lam lamBar :=
  Iff.rfl

/-- Gibbs existence bridge for nonnegative symmetric finite-range pair potentials on `ℝ^d`
(`[NeZero d]`): yields a continuum Gibbs measure with explicit Papangelou conditional intensity
satisfying `HasPapangelouIntensity P 1` and `SatisfiesLSFR`. -/
theorem exists_gibbsMeasure_of_finiteRangePairPotential [NeZero d]
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {R : ℝ} (hφ_range : IsFiniteRangePotential φ R) (z β : ℝ≥0) :
    ∃ P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))),
      IsContinuumGibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) φ z β P ∧
        HasPapangelouIntensity P 1
          (fun u ω ↦ (z : ℝ≥0∞) * insertionBoltzmannFactor φ β (u 0) ω) ∧
        SatisfiesLSFR
          (fun u ω ↦ ((z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω).toReal)
          R (z : ℝ) := by
  have := nontrivial_euclideanSpace_neZero (d := d)
  obtain ⟨P, hP⟩ := exists_isContinuumGibbsMeasure_of_isFiniteRangePotential
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hφ hφ_meas hφ_range z β
  have hgnz : SatisfiesGNZ (volume : Measure (EuclideanSpace ℝ (Fin d))) φ z β P :=
    hP.satisfiesGNZ (volume : Measure (EuclideanSpace ℝ (Fin d))) hφ hφ_meas
  have hpap : HasPapangelouIntensity P 1
      (fun u ω ↦ (z : ℝ≥0∞) * insertionBoltzmannFactor φ β (u 0) ω) :=
    (satisfiesGNZ_iff_hasPapangelouIntensity_one hφ_meas z β P).mp hgnz
  refine ⟨P, hP, hpap, ?_, ?_⟩
  · intro u ω
    have henergy :
        insertionPairEnergy φ u ω = insertionPairEnergy φ u (ω.window (Metric.closedBall u R)) := by
      rw [insertionPairEnergy_def, insertionPairEnergy_def, PointConfig.pts_window,
        tsum_subtype ω.pts (φ u), tsum_subtype (ω.pts ∩ Metric.closedBall u R) (φ u)]
      refine tsum_congr fun y ↦ ?_
      by_cases hyω : y ∈ ω.pts
      · by_cases hyB : y ∈ Metric.closedBall u R
        · simp [hyω, hyB]
        · rw [Metric.mem_closedBall, not_le, dist_comm] at hyB
          rw [indicator_of_mem hyω, indicator_of_notMem (fun h ↦ hyB.not_ge (by
            have hle := Metric.mem_closedBall.mp h.2
            rwa [dist_comm] at hle)),
            isFiniteRangePotential_iff.mp hφ_range u y hyB]
      · simp [hyω]
    simp only [insertionBoltzmannFactor_def, henergy]
  · intro u ω
    have hle : (z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω ≤ (z : ℝ≥0∞) :=
      mul_le_of_le_one_right' (insertionBoltzmannFactor_le_one φ β u ω)
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.coe_toReal z)

/-- Strauss interaction sufficient statistic
`s_1(u, \mathbf{x}) = \#(\mathbf{x} \cap \bar{B}(u, R))` (line 251). -/
@[expose]
def straussStat (R : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ((ω.pts ∩ Metric.closedBall u R).ncard : ℝ)

theorem straussStat_def (R : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussStat R u ω = ((ω.pts ∩ Metric.closedBall u R).ncard : ℝ) :=
  rfl

@[simp, grind =]
theorem straussStat_apply (R : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussStat R u ω = ((ω.pts ∩ Metric.closedBall u R).ncard : ℝ) :=
  rfl

/-- Finite-range property of the Strauss sufficient statistic `straussStat R`. -/
theorem straussStat_eq_window (R : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussStat R u ω = straussStat R u (ω.window (Metric.closedBall u R)) := by
  simp [PointConfig.pts_window]

/-- The inhomogeneous Strauss model satisfies finite range and local stability (`\eqref{eq:lsfr}`)
for every nonpositive interaction parameter `ψ ≤ 0` when the baseline linear predictor is bounded
above by `M` (compare Section 2.3, line 251, and see `Counterexamples.lean` for `ψ > 0`). -/
theorem strauss_satisfiesLSFR_of_nonpos {p : ℕ}
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    {β : EuclideanSpace ℝ (Fin p)} {M R ψ : ℝ} (hψ : ψ ≤ 0)
    (hz_bdd : ∀ u, ⟪β, z u⟫_ℝ ≤ M) :
    SatisfiesLSFR
      (fun u ω ↦ expSplitCondIntensity z (fun u' ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        straussStat R u' ω')) β (WithLp.toLp 2 (fun _ : Fin 1 ↦ ψ)) u ω)
      R (Real.exp M) := by
  refine satisfiesLSFR_iff.mpr ⟨fun u ω ↦ ?_, fun u ω ↦ ?_⟩
  · simp only [expSplitCondIntensity_apply]
    congr 2
    refine congrArg (fun x ↦ ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ ψ), x⟫_ℝ) ?_
    ext i
    simp
  · simp only [expSplitCondIntensity_apply, Real.exp_le_exp]
    have hinner : ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ ψ),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ straussStat R u ω)⟫_ℝ = ψ * straussStat R u ω := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hprod_nonpos : ψ * straussStat R u ω ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hψ (Nat.cast_nonneg _)
    linarith [hz_bdd u]

end ExponentialModelsAndLSFR

end Papers.arxiv_2305_13470

end
