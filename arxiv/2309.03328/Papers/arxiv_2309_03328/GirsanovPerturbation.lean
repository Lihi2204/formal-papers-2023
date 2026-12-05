module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.EnergyBalance
public import Papers.arxiv_2309_03328.GlobalExistence
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall

/-!
# Girsanov Change of Measure, Integration by Parts, and Law Equivalence

This module formalizes Section 2, Eqs. (21)–(25) of `arXiv:2309.03328v1`, together with the
Erratum #3 counterexamples on Eqs. (22) and (24) (the perturbative expansion in Eq. (26) is
formalized in `Papers/arxiv-2309.03328/GirsanovExpansion.lean`):

1. **Girsanov Drift & Radon–Nikodym Density (Eqs. (21)–(22))**: `rotorGirsanovDrift`,
   `rotorGirsanovRadonNikodym`, `rotorGirsanovMeasure`, uniform boundedness, strong predictability,
   `L^p` moments, true martingale property, and unit normalization.
2. **Itô Integration by Parts Formula (Eqs. (23)–(25))**: `IsMultiLocalItoProcess` bridges,
   Itô product rule, stochastic differential of `girsanovBoundaryF`, and exact exponential formula
   `rotorGirsanovRadonNikodym_eq_exp_ibp`.
3. **Erratum #3 Disproofs**: explicit `N = 2` counterexamples showing the missing minus sign in
   Eq. (22) and the missing `∑ j` summation in Eq. (24).
4. **Girsanov Law Equivalence**: identification of coupled `IsRotorLangevinSolution` trajectories
   with `ouDuhamelProcess` under `rotorGirsanovMeasure`, pushforward law, and exact expectation
   identity `⟨f(φ(t))⟩ = ⟨f(φ_OU(t)) Z(t)⟩₀`.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

/-! ### 1. Girsanov Drift & Radon–Nikodym Density (Eqs. (21)–(22)) -/

section GirsanovSetup

/-- Girsanov drift vector `u_{k+N}(φ(s))` evaluated along the uncoupled Duhamel OU process
driven by `multiWienerCoord`. -/
def rotorGirsanovDrift {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N)
    (k : Fin N) (s : ℝ≥0) (ω : MultiWienerSpace (Fin N)) : ℝ :=
  girsanovDriftVec m ζ T lam κ
    (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) k

theorem rotorGirsanovDrift_def {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N) :
    rotorGirsanovDrift m M ζ T lam κ φ₀ = fun (k : Fin N) (s : ℝ≥0) ω ↦
      girsanovDriftVec m ζ T lam κ
        (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) k := by rfl

@[simp]
theorem rotorGirsanovDrift_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N)
    (k : Fin N) (s : ℝ≥0) (ω : MultiWienerSpace (Fin N)) :
    rotorGirsanovDrift m M ζ T lam κ φ₀ k s ω =
      girsanovDriftVec m ζ T lam κ
        (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) k := by rfl

/-- Doléans–Dade Girsanov Radon–Nikodym martingale density `Z(t)` from Eq. (21). -/
def rotorGirsanovRadonNikodym {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin N)) : ℝ :=
  multiStochasticExp (rotorGirsanovDrift m M ζ T lam κ φ₀) t ω

theorem rotorGirsanovRadonNikodym_def {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N) :
    rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ = fun (t : ℝ≥0) ω ↦
      multiStochasticExp (rotorGirsanovDrift m M ζ T lam κ φ₀) t ω := by rfl

@[simp]
theorem rotorGirsanovRadonNikodym_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin N)) :
    rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ t ω =
      multiStochasticExp (rotorGirsanovDrift m M ζ T lam κ φ₀) t ω := by rfl

/-- Tilted Girsanov probability measure `Q_T` on `MultiWienerSpace (Fin N)` up to `horizon`. -/
def rotorGirsanovMeasure {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N) (horizon : ℝ≥0) :
    Measure (MultiWienerSpace (Fin N)) :=
  multiGirsanovMeasure (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon

theorem rotorGirsanovMeasure_def {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N) :
    rotorGirsanovMeasure m M ζ T lam κ φ₀ = fun (horizon : ℝ≥0) ↦
      multiGirsanovMeasure (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon := by rfl

@[simp]
theorem rotorGirsanovMeasure_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N)
    (horizon : ℝ≥0) :
    rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon =
      multiGirsanovMeasure (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon := by rfl

/-- Uniform `ω, s`-independent bound on `|rotorGirsanovDrift ... k s ω|`. -/
def rotorGirsanovDriftBound {N : ℕ} (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) : ℝ :=
  ∑ j : Fin N, (Real.sqrt (2 * m j * ζ j * T j))⁻¹ *
    ∑ l ∈ Finset.univ.erase j, |lam j l * κ|

theorem rotorGirsanovDriftBound_def {N : ℕ} :
    (@rotorGirsanovDriftBound N) = fun m ζ T lam κ ↦
      ∑ j : Fin N, (Real.sqrt (2 * m j * ζ j * T j))⁻¹ *
        ∑ l ∈ Finset.univ.erase j, |lam j l * κ| := by rfl

@[simp]
theorem rotorGirsanovDriftBound_apply {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    rotorGirsanovDriftBound m ζ T lam κ =
      ∑ j : Fin N, (Real.sqrt (2 * m j * ζ j * T j))⁻¹ *
        ∑ l ∈ Finset.univ.erase j, |lam j l * κ| := by rfl

/-- Nonnegativity of `rotorGirsanovDriftBound`. -/
theorem rotorGirsanovDriftBound_nonneg {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    0 ≤ rotorGirsanovDriftBound m ζ T lam κ := by
  rw [rotorGirsanovDriftBound_apply]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
  exact Finset.sum_nonneg fun l _ ↦ abs_nonneg _

/-- Uniform componentwise bound `|rotorGirsanovDrift ... k s ω| ≤ rotorGirsanovDriftBound`. -/
theorem abs_rotorGirsanovDrift_le {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N)
    (k : Fin N) (s : ℝ≥0) (ω : MultiWienerSpace (Fin N)) :
    |rotorGirsanovDrift m M ζ T lam κ φ₀ k s ω| ≤ rotorGirsanovDriftBound m ζ T lam κ := by
  rw [rotorGirsanovDrift_apply, rotorGirsanovDriftBound_apply]
  refine (abs_girsanovDriftVec_le m ζ T lam κ _ k).trans ?_
  refine Finset.single_le_sum (f := fun j : Fin N ↦
    (Real.sqrt (2 * m j * ζ j * T j))⁻¹ * ∑ l ∈ Finset.univ.erase j, |lam j l * κ|)
    (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun l _ ↦ abs_nonneg _)) (Finset.mem_univ k)

private lemma tendsto_leftRiemannSum_real {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) * f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne; · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k, smul_eq_mul]
  rw [Real.dist_eq, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u| ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) := by linarith [hstep k, div_nonneg t.coe_nonneg hn1.le]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)), ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr (by
          nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by field_simp]
  exact half_lt_self hε

private lemma stronglyAdapted_ouSitePath_wiener {N : ℕ} (m M ζ T : ℝ) (k : Fin N) (a : Fin 2) :
    StronglyAdapted (multiWienerFiltration (Fin N))
      (fun t (ω : MultiWienerSpace (Fin N)) ↦
        ouSitePath m M ζ T (fun s ↦ multiWienerCoord k s ω) t a) := by
  intro t
  let ℱ := multiWienerFiltration (Fin N)
  let B := multiWienerCoord (κ := Fin N) k
  let S : ℕ → MultiWienerSpace (Fin N) → ℝ := fun n ω ↦ Real.sqrt (2 * m * ζ * T) *
    ((if a = 0 then 0 else B t ω) + ∑ r ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) *
        (((-siteBlockA m M ζ * NormedSpace.exp
          (-((t : ℝ) - (r : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) • siteBlockA m M ζ)) a 1) *
          B (((r : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω))
  have hS_sm (n : ℕ) : StronglyMeasurable[ℱ t] (S n) := by
    refine StronglyMeasurable.const_mul (StronglyMeasurable.add ?_ ?_) _
    · split_ifs
      · exact stronglyMeasurable_const
      · exact ((isFilteredPreBrownianReal_multiWienerCoord k).adapted t).stronglyMeasurable
    · refine Finset.stronglyMeasurable_fun_sum (Finset.range (n + 1)) fun r hr ↦ ?_
      refine StronglyMeasurable.const_mul (StronglyMeasurable.const_mul ?_ _) _
      have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have harg_le : ((r : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]
        have h1 : (r : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hr_le.trans (Nat.le_succ n)
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [mul_comm (r : ℝ) (t : ℝ), mul_div_assoc]
        exact mul_le_of_le_one_right t.coe_nonneg ((div_le_one hpos).mpr h1)
      exact ((isFilteredPreBrownianReal_multiWienerCoord k).adapted
        _).stronglyMeasurable.mono (ℱ.mono harg_le)
  have htend (ω : MultiWienerSpace (Fin N)) :
      Tendsto (fun n ↦ S n ω) atTop
        (𝓝 (ouSitePath m M ζ T (fun s ↦ multiWienerCoord k s ω) t a)) := by
    have hcont : Continuous fun s : ℝ ↦
        ((-siteBlockA m M ζ *
          NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ)) a 1) * B s.toNNReal ω :=
      ((continuous_apply 1).comp ((continuous_apply a).comp (continuous_const.matrix_mul
        ((Matrix.continuous_exp_smul _).comp (continuous_const.sub continuous_id).neg)))).mul
        ((continuous_multiWienerCoord k ω).comp continuous_real_toNNReal)
    have hlim := ((tendsto_leftRiemannSum_real hcont t).const_add
      (if a = 0 then (0 : ℝ) else B t ω)).const_mul (Real.sqrt (2 * m * ζ * T))
    rw [ouSitePath_apply]
    refine hlim.congr fun n ↦ ?_
    dsimp only [S, B]
  exact stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr htend)

private lemma isStronglyPredictable_ouDuhamelProcess_wiener {N : ℕ}
    (m M ζ T : Fin N → ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) :
    IsStronglyPredictable (multiWienerFiltration (Fin N))
      (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀) := by
  let ℱ := multiWienerFiltration (Fin N)
  have hadp : StronglyAdapted ℱ (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀) := by
    intro t
    have h1 : StronglyMeasurable[ℱ t] (fun ω ↦
        WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp)) := by
      let Alin : PhaseSpace N →ₗ[ℝ] PhaseSpace N :=
        { toFun := fun v ↦
            WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ v.ofLp)
          map_add' := fun u v ↦ by apply WithLp.ofLp_injective 2; ext x; simp [Matrix.mulVec_add]
          map_smul' := fun c v ↦ by
            apply WithLp.ofLp_injective 2; ext x; simp [Matrix.mulVec_smul] }
      let L : PhaseSpace N →L[ℝ] PhaseSpace N := ⟨Alin, Alin.continuous_of_finiteDimensional⟩
      exact L.continuous.comp_stronglyMeasurable (hφ₀_meas.mono (ℱ.mono bot_le))
    have h2 : StronglyMeasurable[ℱ t] (fun ω ↦ ofPosMom
        (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ multiWienerCoord j s ω) t 0)
        (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ multiWienerCoord j s ω) t 1)) := by
      rw [stronglyMeasurable_euclidean_iff]
      intro x
      simp only [ofPosMom_ofLp]
      cases x with
      | inl j => simpa using stronglyAdapted_ouSitePath_wiener (m j) (M j) (ζ j) (T j) j 0 t
      | inr j => simpa using stronglyAdapted_ouSitePath_wiener (m j) (M j) (ζ j) (T j) j 1 t
    have heq : ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ t =
        (fun ω ↦ WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp)) +
          fun ω ↦ ofPosMom
            (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ multiWienerCoord j s ω) t 0)
            (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j)
              (fun s ↦ multiWienerCoord j s ω) t 1) := by
      ext ω x; simp [ouDuhamelProcess_apply]
    rw [heq]
    exact h1.add h2
  exact hadp.isStronglyPredictable_of_continuous fun ω ↦
    continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ continuous_multiWienerCoord j ω

private lemma continuous_girsanovDriftVec {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (k : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ girsanovDriftVec m ζ T lam κ v k) := by
  simp_rw [girsanovDriftVec_apply, pairForce_apply, posCoord_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun l _ ↦ continuous_const.mul ?_)
  exact Real.continuous_sin.comp (continuous_const.mul
    (((continuous_apply (Sum.inl k)).comp (PiLp.continuous_ofLp 2 _)).sub
      ((continuous_apply (Sum.inl l)).comp (PiLp.continuous_ofLp 2 _))))

/-- Strong predictability of `rotorGirsanovDrift ... k` on `multiWienerFiltration (Fin N)`. -/
theorem isStronglyPredictable_rotorGirsanovDrift {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (k : Fin N) :
    IsStronglyPredictable (multiWienerFiltration (Fin N))
      (rotorGirsanovDrift m M ζ T lam κ φ₀ k) :=
  (continuous_girsanovDriftVec m ζ T lam κ k).comp_stronglyMeasurable
    (isStronglyPredictable_ouDuhamelProcess_wiener m M ζ T hφ₀_meas)

/-- Global Brownian integrability of `rotorGirsanovDrift ... k`. -/
theorem brownianIntegrable_rotorGirsanovDrift {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (k : Fin N) :
    BrownianIntegrable (multiWienerFiltration (Fin N)) (multiWienerMeasure (Fin N))
      (rotorGirsanovDrift m M ζ T lam κ φ₀ k) :=
  brownianIntegrable_of_bound
    (isStronglyPredictable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas k)
    (abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k)

/-- Local Brownian integrability of `rotorGirsanovDrift ... k`. -/
theorem locallyBrownianIntegrable_rotorGirsanovDrift {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (k : Fin N) :
    LocallyBrownianIntegrable (multiWienerFiltration (Fin N)) (multiWienerMeasure (Fin N))
      (rotorGirsanovDrift m M ζ T lam κ φ₀ k) :=
  (brownianIntegrable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas k).locallyBrownianIntegrable

/-- `L^p` integrability of `rotorGirsanovRadonNikodym ... t` for all finite `p : ℝ≥0`. -/
theorem memLp_rotorGirsanovRadonNikodym {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀)
    (t p : ℝ≥0) :
    MemLp (rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ t) p (multiWienerMeasure (Fin N)) :=
  memLp_multiStochasticExp_of_bdd
    (locallyBrownianIntegrable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas)
    (fun k _ _ ω ↦ abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k _ ω) p

/-- True martingale property and unit terminal expectation of `rotorGirsanovRadonNikodym`. -/
theorem martingale_rotorGirsanovRadonNikodym {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (t : ℝ≥0) :
    Martingale (fun s ↦ rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ (min s t))
        (multiWienerFiltration (Fin N)) (multiWienerMeasure (Fin N)) ∧
      ∫ ω, rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ t ω ∂(multiWienerMeasure (Fin N)) = 1 :=
  martingale_multiStochasticExp_of_bdd_on_Ioc
    (locallyBrownianIntegrable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas) t
    (fun k _ _ ω ↦ abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k _ ω)

/-- `rotorGirsanovMeasure ... horizon` is a probability measure on `MultiWienerSpace (Fin N)`. -/
theorem isProbabilityMeasure_rotorGirsanovMeasure {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (horizon : ℝ≥0) :
    IsProbabilityMeasure (rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon) :=
  isProbabilityMeasure_multiGirsanovMeasure
    (locallyBrownianIntegrable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas)
    (fun k _ _ ω ↦ abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k _ ω)

/-- Unit expectation of the Girsanov Radon–Nikodym density `rotorGirsanovRadonNikodym`. -/
theorem integral_rotorGirsanovRadonNikodym_eq_one {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (t : ℝ≥0) :
    ∫ ω, rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ t ω ∂(multiWienerMeasure (Fin N)) = 1 :=
  (martingale_rotorGirsanovRadonNikodym m M ζ T lam κ hφ₀_meas t).2

end GirsanovSetup

/-! ### 2. Itô Integration by Parts Formula (Eqs. (23)–(25)) -/

section ItoIBP

private lemma continuous_integrableOn_Ioc_nnvolume {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) : IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ≥0) t) hf.continuousOn
  exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    hf.measurable.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s ⟨zero_le, hs.2⟩)

private lemma isMultiLocalItoProcess_of_isMultiItoProcess {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiItoProcess (multiWienerFiltration κ) multiWienerCoord
      (multiWienerMeasure κ) isFilteredPreBrownianReal_multiWienerCoord X X₀ a b) :
    IsMultiLocalItoProcess X X₀ a b := by
  have ha_int : ∀ᵐ ω ∂(multiWienerMeasure κ),
      ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 T) nnvolume :=
    (ae_integrableOn_and_continuous_integral_Ioc hX.brownianIntegrable_drift).mono fun _ h ↦ h.1
  have hb_loc (k : κ) :
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k) :=
    (hX.brownianIntegrable_diff k).locallyBrownianIntegrable
  refine ⟨hX.isStronglyPredictable_X, hX.ae_continuous_X,
    hX.brownianIntegrable_drift.isStronglyPredictable, ha_int, hb_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hX.ae_continuous_X (by
    filter_upwards [(ae_integrableOn_and_continuous_integral_Ioc
        hX.brownianIntegrable_drift).mono fun _ h ↦ h.2,
      ae_continuous_multiWienerLocalItoIntegral hb_loc] with _ hi hcI
    exact (continuous_const.add hi).add hcI)]
  intro t
  filter_upwards [hX.ae_eq t,
    (multiWienerLocalItoIntegral_eq_multiItoIntegral hX.brownianIntegrable_diff).ae_eq_eval t]
    with ω h1 h2
  rw [h1, ← multiItoIntegral_apply, h2]

private lemma isMultiLocalItoProcess_mul {κ : Type*} [Fintype κ]
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ} {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (hY : IsMultiLocalItoProcess Y Y₀ c d) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + a t ω * Y t ω + ∑ k : κ, b k t ω * d k t ω)
      (fun k t ω ↦ X t ω * d k t ω + b k t ω * Y t ω) := by
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (fun x : ℝ ↦ 2 * x) = fun _ : ℝ ↦ (2 : ℝ) := by
    ext x; simp
  have hpol := (((hX.add hY).comp_contDiff hcd).sub ((hX.sub hY).comp_contDiff hcd)).smul
    (1 / 4 : ℝ)
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, b k t ω * d k t ω) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, b k t ω * d k t ω) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ b k t ω * d k t ω) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable
  refine hpol.congr_ae (hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_X)
    (((hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_drift).add
      (hX.isStronglyPredictable_drift.mul hY.isStronglyPredictable_X)).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.mul
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable).add
      ((hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
        hY.isStronglyPredictable_X))
    (.of_forall fun ω t ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    (.of_forall fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hd1, hd2]
      have hq : (∑ k : κ, (b k s ω + d k s ω) ^ 2) - ∑ k : κ, (b k s ω - d k s ω) ^ 2 =
          4 * ∑ k : κ, b k s ω * d k s ω := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linear_combination (1 / 4 : ℝ) * hq)
    (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hd1]; ring)

private lemma isMultiLocalItoProcess_finset_sum {κ ι : Type*} [Fintype κ]
    (s : Finset ι) (X : ι → ℝ≥0 → MultiWienerSpace κ → ℝ) (X₀ : ι → MultiWienerSpace κ → ℝ)
    (a : ι → ℝ≥0 → MultiWienerSpace κ → ℝ) (b : ι → κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (hX : ∀ i ∈ s, IsMultiLocalItoProcess (X i) (X₀ i) (a i) (b i)) :
    IsMultiLocalItoProcess (fun t ω ↦ ∑ i ∈ s, X i t ω) (fun ω ↦ ∑ i ∈ s, X₀ i ω)
      (fun t ω ↦ ∑ i ∈ s, a i t ω) (fun k t ω ↦ ∑ i ∈ s, b i k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (IsMultiLocalItoProcess.const (κ := κ) (ξ := fun _ ↦ (0 : ℝ))
      stronglyMeasurable_const).congr_ae stronglyMeasurable_const stronglyMeasurable_const
      (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ _ ↦ by simp)
      (.of_forall fun _ ↦ by simp) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  | @insert i s hi ih =>
    have hadd := (hX i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))
    have hsp_sum (f : ι → ℝ≥0 → MultiWienerSpace κ → ℝ)
        (hf : ∀ j ∈ insert i s, IsStronglyPredictable (multiWienerFiltration κ) (f j)) :
        IsStronglyPredictable (multiWienerFiltration κ)
          (fun t ω ↦ ∑ j ∈ insert i s, f j t ω) := by
      change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ j ∈ insert i s, f j t ω) =
          ∑ j ∈ insert i s, Function.uncurry (f j) by ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum _ fun j hj ↦ hf j hj
    refine hadd.congr_ae (hsp_sum X fun j hj ↦ (hX j hj).isStronglyPredictable_X)
      (hsp_sum a fun j hj ↦ (hX j hj).isStronglyPredictable_drift)
      (fun k ↦ hsp_sum (fun j ↦ b j k) fun j hj ↦
        ((hX j hj).locallyBrownianIntegrable_diff k).isStronglyPredictable)
      (.of_forall fun ω t ↦ by simp [Pi.add_apply, Finset.sum_insert hi])
      (.of_forall fun ω ↦ by simp [Pi.add_apply, Finset.sum_insert hi])
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by simp [Pi.add_apply, Finset.sum_insert hi])
      (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by simp [Finset.sum_insert hi])

private lemma continuous_posCoord {N : ℕ} (j : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ posCoord v j) := by
  rw [posCoord_def]
  exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_momCoord {N : ℕ} (j : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ momCoord v j) := by
  rw [momCoord_def]
  exact (continuous_apply (Sum.inr j)).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_girsanovW1 {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovW1 m M ζ T lam κ) := by
  simp_rw [girsanovW1_def]
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_const.mul (continuous_posCoord j)).div_const _).mul
      (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_posCoord j).sub (continuous_posCoord l))))

private lemma continuous_girsanovW2 {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovW2 m ζ T lam κ) := by
  simp_rw [girsanovW2_def]
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_const.mul (continuous_momCoord j)).div_const _).mul
      (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_posCoord j).sub (continuous_posCoord l))))

private lemma continuous_girsanovW3 {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovW3 m ζ T lam κ) := by
  simp_rw [girsanovW3_def]
  refine (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    (((continuous_const.mul (continuous_momCoord j)).div_const _).mul
      (Real.continuous_cos.comp (continuous_const.mul
        ((continuous_posCoord j).sub (continuous_posCoord l))))).mul
      (((continuous_momCoord j).div_const _).sub ((continuous_momCoord l).div_const _))).neg

private lemma continuous_girsanovW4 {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovW4 m ζ T lam κ) := by
  simp_rw [girsanovW4_def]
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    continuous_finsetSum _ fun l' _ ↦
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_posCoord j).sub (continuous_posCoord l))))).mul
        (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l'))))

private lemma continuous_girsanovBoundaryF {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovBoundaryF m ζ T lam κ) := by
  simp_rw [girsanovBoundaryF_def, pairForce_apply]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (continuous_finsetSum _ fun l _ ↦
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      ((continuous_posCoord j).sub (continuous_posCoord l)))))).mul (continuous_momCoord j)

/-- **Itô integration-by-parts differential of `girsanovBoundaryF` (Eqs. (24)–(25))**:
along the uncoupled Duhamel OU process `φ`, `t ↦ girsanovBoundaryF ... (φ t)` is a localized
multi-Brownian Itô process with drift `-(W₁ + W₂ + W₃)` and `k`-diffusion
`-rotorGirsanovDrift ... k`. -/
theorem isMultiLocalItoProcess_girsanovBoundaryF {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 (multiWienerMeasure (Fin N))) :
    IsMultiLocalItoProcess
      (fun t ω ↦ girsanovBoundaryF m ζ T lam κ
        (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ t ω))
      (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ₀ ω))
      (fun s ω ↦ -(girsanovW1 m M ζ T lam κ
          (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) +
        girsanovW2 m ζ T lam κ
          (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) +
        girsanovW3 m ζ T lam κ
          (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω)))
      (fun k s ω ↦ -rotorGirsanovDrift m M ζ T lam κ φ₀ k s ω) := by
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀
  have hOU := isUncoupledOUSolution_ouDuhamelProcess isFilteredPreBrownianReal_multiWienerCoord
    (fun j ω ↦ continuous_multiWienerCoord j ω) m M ζ T hφ₀_meas hφ₀_lp
  have hsol := (isRotorLangevinSolution_zero_lam_iff_isUncoupledOUSolution (κ := 0)).mpr hOU
  have hq (j : Fin N) : IsMultiLocalItoProcess
      (fun t ω ↦ posCoord (φ t ω) j) (fun ω ↦ posCoord (φ₀ ω) j)
      (fun s ω ↦ momCoord (φ s ω) j / m j) (fun _ _ _ ↦ 0) :=
    isMultiLocalItoProcess_of_isMultiItoProcess (hsol.isMultiItoProcess_posCoord j)
  have hp_raw (j : Fin N) := isMultiLocalItoProcess_of_isMultiItoProcess
    (hsol.isMultiItoProcess_momCoord j)
  have hp (j : Fin N) : IsMultiLocalItoProcess
      (fun t ω ↦ momCoord (φ t ω) j) (fun ω ↦ momCoord (φ₀ ω) j)
      (fun s ω ↦ -M j * posCoord (φ s ω) j - ζ j * momCoord (φ s ω) j)
      (fun k _ _ ↦ if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0) := by
    refine (hp_raw j).congr_ae (hp_raw j).isStronglyPredictable_X
      ((((hq j).isStronglyPredictable_X.const_mul (-M j))).sub
        ((hp_raw j).isStronglyPredictable_X.const_mul (ζ j)))
      (fun k ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
        simp only [pairForce_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
        rfl)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
  have hsin (j l : Fin N) : IsMultiLocalItoProcess
      (fun t ω ↦ Real.sin (κ * (posCoord (φ t ω) j - posCoord (φ t ω) l)))
      (fun ω ↦ Real.sin (κ * (posCoord (φ₀ ω) j - posCoord (φ₀ ω) l)))
      (fun s ω ↦ κ * Real.cos (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l)) *
        (momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l))
      (fun _ _ _ ↦ 0) := by
    have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ Real.sin (κ * x)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
    have hd1 : deriv (fun x : ℝ ↦ Real.sin (κ * x)) = fun x : ℝ ↦ κ * Real.cos (κ * x) := by
      ext x
      have hd : HasDerivAt (fun z : ℝ ↦ Real.sin (κ * z)) (Real.cos (κ * x) * (κ * 1)) x :=
        (Real.hasDerivAt_sin (κ * x)).comp x ((hasDerivAt_id' x).const_mul κ)
      simpa [mul_comm] using hd.deriv
    have hsub := ((hq j).sub (hq l)).comp_contDiff hcd
    have hX_pred : IsStronglyPredictable (multiWienerFiltration (Fin N))
        (fun t ω ↦ Real.sin (κ * (posCoord (φ t ω) j - posCoord (φ t ω) l))) :=
      (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_posCoord j).sub (continuous_posCoord l)))).comp_stronglyMeasurable
        (isStronglyPredictable_ouDuhamelProcess_wiener m M ζ T hφ₀_meas)
    have hcos_pred : IsStronglyPredictable (multiWienerFiltration (Fin N))
        (fun s ω ↦ κ * Real.cos (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l))) :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
        ((continuous_posCoord j).sub (continuous_posCoord l))))).comp_stronglyMeasurable
        (isStronglyPredictable_ouDuhamelProcess_wiener m M ζ T hφ₀_meas)
    have hpdiv : IsStronglyPredictable (multiWienerFiltration (Fin N))
        (fun s ω ↦ momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l) := by
      change StronglyMeasurable[(multiWienerFiltration (Fin N)).predictable] _
      rw [show Function.uncurry (fun s ω ↦ momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l) =
          (fun x ↦ Function.uncurry (fun s ω ↦ momCoord (φ s ω) j) x * (m j)⁻¹ -
            Function.uncurry (fun s ω ↦ momCoord (φ s ω) l) x * (m l)⁻¹) by
        ext ⟨s, ω⟩; simp [div_eq_mul_inv]]
      exact ((hp j).isStronglyPredictable_X.mul_const (m j)⁻¹).sub
        ((hp l).isStronglyPredictable_X.mul_const (m l)⁻¹)
    refine hsub.congr_ae hX_pred (hcos_pred.mul hpdiv) (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
        simp only [hd1, Pi.sub_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero, mul_zero, add_zero])
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [hd1])
  let term (j l : Fin N) (t : ℝ≥0) (ω : MultiWienerSpace (Fin N)) : ℝ :=
    (lam j l * κ / (2 * ζ j * m j * T j)) *
      (Real.sin (κ * (posCoord (φ t ω) j - posCoord (φ t ω) l)) * momCoord (φ t ω) j)
  let term₀ (j l : Fin N) (ω : MultiWienerSpace (Fin N)) : ℝ :=
    (lam j l * κ / (2 * ζ j * m j * T j)) *
      (Real.sin (κ * (posCoord (φ₀ ω) j - posCoord (φ₀ ω) l)) * momCoord (φ₀ ω) j)
  let termA (j l : Fin N) (s : ℝ≥0) (ω : MultiWienerSpace (Fin N)) : ℝ :=
    (lam j l * κ / (2 * ζ j * m j * T j)) *
      (Real.sin (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l)) *
          (-M j * posCoord (φ s ω) j - ζ j * momCoord (φ s ω) j) +
        κ * Real.cos (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l)) *
          (momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l) * momCoord (φ s ω) j)
  let termB (j l k : Fin N) (s : ℝ≥0) (ω : MultiWienerSpace (Fin N)) : ℝ :=
    (lam j l * κ / (2 * ζ j * m j * T j)) *
      (Real.sin (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l)) *
        if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0)
  have hterm (j l : Fin N) :
      IsMultiLocalItoProcess (term j l) (term₀ j l) (termA j l) (termB j l) := by
    have hmul := (isMultiLocalItoProcess_mul (hsin j l) (hp j)).smul
      (lam j l * κ / (2 * ζ j * m j * T j))
    simpa only [term, term₀, termA, termB, zero_mul, Finset.sum_const_zero, add_zero] using hmul
  have hinner (j : Fin N) : IsMultiLocalItoProcess
      (fun t ω ↦ ∑ l ∈ Finset.univ.erase j, term j l t ω)
      (fun ω ↦ ∑ l ∈ Finset.univ.erase j, term₀ j l ω)
      (fun s ω ↦ ∑ l ∈ Finset.univ.erase j, termA j l s ω)
      (fun k s ω ↦ ∑ l ∈ Finset.univ.erase j, termB j l k s ω) :=
    isMultiLocalItoProcess_finset_sum (Finset.univ.erase j) (term j) (term₀ j) (termA j)
      (termB j) fun l _ ↦ hterm j l
  have houter := isMultiLocalItoProcess_finset_sum (Finset.univ : Finset (Fin N))
    (fun j t ω ↦ ∑ l ∈ Finset.univ.erase j, term j l t ω)
    (fun j ω ↦ ∑ l ∈ Finset.univ.erase j, term₀ j l ω)
    (fun j s ω ↦ ∑ l ∈ Finset.univ.erase j, termA j l s ω)
    (fun j k s ω ↦ ∑ l ∈ Finset.univ.erase j, termB j l k s ω)
    fun j _ ↦ hinner j
  have hφ_pred := isStronglyPredictable_ouDuhamelProcess_wiener m M ζ T hφ₀_meas
  have hF_pred : IsStronglyPredictable (multiWienerFiltration (Fin N))
      (fun t ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω)) :=
    (continuous_girsanovBoundaryF m ζ T lam κ).comp_stronglyMeasurable hφ_pred
  have hW_pred : IsStronglyPredictable (multiWienerFiltration (Fin N))
      (fun s ω ↦ -(girsanovW1 m M ζ T lam κ (φ s ω) +
        girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω))) :=
    (((continuous_girsanovW1 m M ζ T lam κ).add
      (continuous_girsanovW2 m ζ T lam κ)).add
      (continuous_girsanovW3 m ζ T lam κ)).neg.comp_stronglyMeasurable hφ_pred
  have hb_pred (k : Fin N) : IsStronglyPredictable (multiWienerFiltration (Fin N))
      (fun s ω ↦ -rotorGirsanovDrift m M ζ T lam κ φ₀ k s ω) :=
    (isStronglyPredictable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas k).neg
  refine houter.congr_ae hF_pred hW_pred hb_pred
    (.of_forall fun ω t ↦ by
      simp only [girsanovBoundaryF_apply, pairForce_apply, term]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring)
    (.of_forall fun ω ↦ by
      simp only [girsanovBoundaryF_apply, pairForce_apply, term₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      simp only [girsanovW1_apply, girsanovW2_apply, girsanovW3_apply, termA, neg_add_rev, neg_neg]
      have hsplit : ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
          (lam j l * κ / (2 * ζ j * m j * T j)) *
            (Real.sin (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l)) *
                (-M j * posCoord (φ s ω) j - ζ j * momCoord (φ s ω) j) +
              κ * Real.cos (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l)) *
                (momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l) *
                momCoord (φ s ω) j) =
          (-∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
              (lam j l * κ * M j * posCoord (φ s ω) j / (2 * ζ j * m j * T j)) *
                Real.sin (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l))) +
            (-∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
              (lam j l * κ * ζ j * momCoord (φ s ω) j / (2 * ζ j * m j * T j)) *
                Real.sin (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l))) +
            (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
              (lam j l * κ ^ 2 * momCoord (φ s ω) j / (2 * ζ j * m j * T j)) *
                Real.cos (κ * (posCoord (φ s ω) j - posCoord (φ s ω) l)) *
                (momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l)) := by
        simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
      rw [hsplit]; ring)
    (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      simp only [termB, rotorGirsanovDrift_apply, girsanovDriftVec_apply,
        pairForce_apply, neg_mul, neg_neg, φ]
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hjk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [↓reduceIte]
      have hsq : Real.sqrt (2 * m k * ζ k * T k) ^ 2 = 2 * m k * ζ k * T k :=
        Real.sq_sqrt (hpos k).le
      have hne : Real.sqrt (2 * m k * ζ k * T k) ≠ 0 := Real.sqrt_ne_zero'.mpr (hpos k)
      have hcoeff : lam k l * κ / (2 * ζ k * m k * T k) * Real.sqrt (2 * m k * ζ k * T k) =
          (Real.sqrt (2 * m k * ζ k * T k))⁻¹ * (lam k l * κ) := by
        have h2 : 2 * ζ k * m k * T k = Real.sqrt (2 * m k * ζ k * T k) ^ 2 := by rw [hsq]; ring
        rw [h2]; field_simp [hne]
      rw [← mul_assoc, mul_right_comm _ (Real.sin _), hcoeff]; ring)

/-- **Exact exponential Itô-IBP representation of the Girsanov Radon–Nikodym density (Eq. (23))**:
`P`-almost surely, for every `t : ℝ≥0`,
`rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ t ω = exp (-ΔF(φ(t)) - ∫_0^t W_total(φ(s)) ds)`. -/
theorem rotorGirsanovRadonNikodym_eq_exp_ibp {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 (multiWienerMeasure (Fin N))) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin N)), ∀ t : ℝ≥0,
      rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ t ω =
        Real.exp (-(girsanovBoundaryF m ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ t ω) -
          girsanovBoundaryF m ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ 0 ω)) -
          ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) ∂nnvolume) := by
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀
  let u := rotorGirsanovDrift m M ζ T lam κ φ₀
  have hF := isMultiLocalItoProcess_girsanovBoundaryF (M := M) hpos lam κ hφ₀_meas hφ₀_lp
  have hneg := multiWienerLocalItoIntegral_const_mul_indist (-1)
    (locallyBrownianIntegrable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas)
  filter_upwards [hF.eq_indist, hneg] with ω hF_eq hneg_eq t
  have hneg_val : multiWienerLocalItoIntegral (fun k s ω' ↦ -u k s ω') t ω =
      -multiWienerLocalItoIntegral u t ω := by
    have heq : (fun k s ω' ↦ (-1 : ℝ) * u k s ω') = fun k s ω' ↦ -u k s ω' := by ext k s ω'; ring
    have h1 := hneg_eq t; rw [heq] at h1; simpa only [neg_one_mul] using h1
  have hφ_cont : Continuous (fun s ↦ φ s ω) :=
    continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ continuous_multiWienerCoord j ω
  have hu_sq_int (k : Fin N) : IntegrableOn (fun s ↦ (u k s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
    continuous_integrableOn_Ioc_nnvolume
      (((continuous_girsanovDriftVec m ζ T lam κ k).comp hφ_cont).pow 2) t
  have hF_t := hF_eq t
  have hφ0 : φ 0 ω = φ₀ ω := ouDuhamelProcess_zero m M ζ T fun j ↦ multiWienerCoord_zero j ω
  rw [hneg_val, ← hφ0, integral_neg] at hF_t
  have hIto_u : multiWienerLocalItoIntegral u t ω =
      -(girsanovBoundaryF m ζ T lam κ (φ t ω) - girsanovBoundaryF m ζ T lam κ (φ 0 ω)) -
        ∫ s in Set.Ioc 0 t, (girsanovW1 m M ζ T lam κ (φ s ω) +
          girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω)) ∂nnvolume := by
    linarith [hF_t]
  have hquad_u : (1 / 2 : ℝ) * ∑ k : Fin N, itoQuadVar (u k) t ω =
      ∫ s in Set.Ioc 0 t, girsanovW4 m ζ T lam κ (φ s ω) ∂nnvolume := by
    simp_rw [itoQuadVar_apply]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hu_sq_int k, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (girsanovW4_eq_half_sum_sq_driftVec (fun j ↦ (hpos j).le) lam κ (φ s ω)).symm
  rw [rotorGirsanovRadonNikodym_apply, multiStochasticExp_apply]
  simp_rw [IsFilteredPreBrownianReal.stochasticExp_apply]
  rw [← Real.exp_sum]; congr 1
  rw [Finset.sum_sub_distrib, ← multiWienerLocalItoIntegral_apply, ← Finset.mul_sum, hIto_u,
    hquad_u]
  have ci (f : PhaseSpace N → ℝ) (hf : Continuous f) :=
    continuous_integrableOn_Ioc_nnvolume (hf.comp hφ_cont) t
  have hW_add : ∫ s in Set.Ioc 0 t, (girsanovW1 m M ζ T lam κ (φ s ω) +
        girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω)) +
        girsanovW4 m ζ T lam κ (φ s ω) ∂nnvolume =
      (∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
          girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) +
        ∫ s in Set.Ioc 0 t, girsanovW4 m ζ T lam κ (φ s ω) ∂nnvolume :=
    integral_add (((ci _ (continuous_girsanovW1 m M ζ T lam κ)).add
      (ci _ (continuous_girsanovW2 m ζ T lam κ))).add
      (ci _ (continuous_girsanovW3 m ζ T lam κ))) (ci _ (continuous_girsanovW4 m ζ T lam κ))
  simp only [girsanovTotalW_apply]
  rw [sub_sub, ← hW_add]

end ItoIBP

/-! ### 3. Erratum #3 Disproofs (Eqs. (22) and (24)) -/

section Erratum3Disproofs

private lemma intervalIntegral_phaseSpace_coord {N : ℕ} (g : ℝ → PhaseSpace N)
    (hg : Continuous g) (i : Fin N ⊕ Fin N) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, (g s).ofLp i) = (∫ s in (0 : ℝ)..t, g s).ofLp i := by
  let proj : PhaseSpace N →L[ℝ] ℝ :=
    ⟨⟨⟨fun v ↦ v.ofLp i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ⊕ Fin N ↦ ℝ)⟩
  change (∫ s in (0 : ℝ)..t, proj (g s)) = proj (∫ s in (0 : ℝ)..t, g s)
  exact proj.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) 0 t)

private lemma setIntegral_Ioc_coe_nnvolume_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have h1 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  have h2 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
    rw [h1, setIntegral_map measurableSet_Ioc
      (hf.comp continuous_real_toNNReal).aestronglyMeasurable
      NNReal.continuous_coe.aemeasurable (f := fun r : ℝ ↦ f r.toNNReal), hpre]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]
  rw [← h2, ← intervalIntegral.integral_of_le t.coe_nonneg]

-- Erratum #3 counterexample on Eq. (22) (\label{eq:u}) of arXiv:2309.03328v1.
/-- **Erratum #3 (Girsanov drift sign in Eq. (22))**: using the paper's positive Eq. (22) sign
`u_pos = + (2 m_j ζ_j T_j)^{-1/2} ∑_{l ≠ j} U'^{(2)}_{j,l}` shifts the momentum drift in the
opposite direction (`+U'` instead of `-U'`). On a concrete `N = 2` chain with unit parameters and
`q₀ = (π/2, 0)`, the uncoupled Duhamel process is NOT an `IsRotorLangevinSolution` driven by
`multiGirsanovDrift u_pos 1` under `multiGirsanovMeasure u_pos 1`. -/
theorem not_girsanov_positive_sign_eq22 :
    let m : Fin 2 → ℝ := ![1, 1]
    let M : Fin 2 → ℝ := ![1, 1]
    let ζ : Fin 2 → ℝ := ![1, 1]
    let T : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 1
    let φ₀ : MultiWienerSpace (Fin 2) → PhaseSpace 2 :=
      fun _ ↦ ofPosMom ![Real.pi / 2, 0] ![0, 0]
    let u_pos : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun k s ω ↦ -rotorGirsanovDrift m M ζ T lam κ φ₀ k s ω
    let Q_pos : Measure (MultiWienerSpace (Fin 2)) := multiGirsanovMeasure u_pos 1
    let W_pos : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := multiGirsanovDrift u_pos 1
    ∀ (hW_pos : ∀ j : Fin 2, IsFilteredPreBrownianReal (multiWienerFiltration (Fin 2))
        (W_pos j) Q_pos),
      ¬ IsRotorLangevinSolution (multiWienerFiltration (Fin 2)) W_pos Q_pos hW_pos
        m M ζ T lam κ φ₀ (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀) := by
  intro m M ζ T lam κ φ₀ u_pos Q_pos W_pos hW_pos hsol
  let ℱ := multiWienerFiltration (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀
  have hu_loc (k : Fin 2) : LocallyBrownianIntegrable ℱ P (u_pos k) :=
    (locallyBrownianIntegrable_rotorGirsanovDrift m M ζ T lam κ stronglyMeasurable_const k).neg
  have hubdd (k : Fin 2) (s : ℝ≥0) (_ : s ∈ Set.Ioc 0 1) (ω : MultiWienerSpace (Fin 2)) :
      |u_pos k s ω| ≤ rotorGirsanovDriftBound m ζ T lam κ := by
    rw [show u_pos k s ω = -rotorGirsanovDrift m M ζ T lam κ φ₀ k s ω from rfl, abs_neg]
    exact abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k s ω
  have hQ_prob : IsProbabilityMeasure Q_pos :=
    isProbabilityMeasure_multiGirsanovMeasure hu_loc hubdd
  have hW_cont (k : Fin 2) : ∀ᵐ ω ∂Q_pos, Continuous (fun t ↦ W_pos k t ω) :=
    .of_forall (continuous_multiGirsanovDrift_of_bdd_on_Ioc
      (fun j ↦ (hu_loc j).isStronglyPredictable) hubdd k)
  have hm0 := hsol.isMultiItoProcess_momCoord 0
  have hconst_ito := (hW_pos 0).itoIntegral_const_indist (hW_cont 0)
    (ξ := fun _ ↦ Real.sqrt (2 * m 0 * ζ 0 * T 0)) stronglyMeasurable_const (memLp_const _)
  have hzero_ito := (hW_pos 1).itoIntegral_zero_indist (hW_cont 1)
  let tn (n : ℕ) : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have htn_le (n : ℕ) : tn n ≤ 1 := by
    rw [← inv_one]
    exact inv_anti₀ zero_lt_one (by exact_mod_cast Nat.succ_pos n)
  have hae_n (n : ℕ) : ∀ᵐ ω ∂Q_pos,
      ∫ s in Set.Ioc 0 (tn n),
        Real.sin (posCoord (φ s ω) 0 - posCoord (φ s ω) 1) ∂nnvolume = 0 := by
    filter_upwards [hm0.ae_eq (tn n), hconst_ito.ae_eq_eval (tn n),
      hzero_ito.ae_eq_eval (tn n)] with ω hmom hc0 hz1
    have hc_eq : (hW_pos 0).itoIntegral (fun _ _ ↦
        if (0 : Fin 2) = 0 then Real.sqrt (2 * m 0 * ζ 0 * T 0) else 0) (tn n) ω =
        Real.sqrt (2 * m 0 * ζ 0 * T 0) * W_pos 0 (tn n) ω := by
      dsimp only [W_pos] at hc0 ⊢; rw [multiGirsanovDrift_zero, sub_zero] at hc0
      simpa only [↓reduceIte] using hc0
    have hz_eq : (hW_pos 1).itoIntegral (fun _ _ ↦
        if (1 : Fin 2) = 0 then Real.sqrt (2 * m 0 * ζ 0 * T 0) else 0) (tn n) ω = 0 := by
      have hfn : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2)) ↦
          if (1 : Fin 2) = 0 then Real.sqrt (2 * m 0 * ζ 0 * T 0) else 0) = 0 := by ext _ _; simp
      rw [hfn]; exact hz1
    rw [Fin.sum_univ_two, hc_eq, hz_eq, add_zero] at hmom
    have hφ_c := continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ continuous_multiWienerCoord j ω
    have hdu := congrArg (fun v : PhaseSpace 2 ↦ v.ofLp (Sum.inr 0))
      (ouDuhamelProcess_eq_integral m M ζ T φ₀ (fun j ↦ continuous_multiWienerCoord j ω) (tn n))
    have hg_cont : Continuous fun s : ℝ ↦ (-driftMatrix m M ζ) *ᵥ (φ s.toNNReal ω).ofLp :=
      (-driftMatrix m M ζ).mulVecLin.toContinuousLinearMap.continuous.comp
        ((PiLp.continuous_ofLp 2 _).comp (hφ_c.comp continuous_real_toNNReal))
    have hcomm := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)
      (Sum.inr 0)).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := volume) 0 (tn n : ℝ))).symm
    have hlin_c : Continuous fun s : ℝ≥0 ↦
        -M 0 * posCoord (φ s ω) 0 - ζ 0 * momCoord (φ s ω) 0 :=
      ((continuous_const.mul (continuous_posCoord 0)).sub
        (continuous_const.mul (continuous_momCoord 0))).comp hφ_c
    have hdrift_ou : (∫ s in (0 : ℝ)..(tn n : ℝ),
        (-driftMatrix m M ζ) *ᵥ (φ s.toNNReal ω).ofLp) (Sum.inr 0) =
        ∫ s in Set.Ioc 0 (tn n), (-M 0 * posCoord (φ s ω) 0 -
          ζ 0 * momCoord (φ s ω) 0) ∂nnvolume := by
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 0))
        (∫ s in (0 : ℝ)..(tn n : ℝ), (-driftMatrix m M ζ) *ᵥ (φ s.toNNReal ω).ofLp) = _
      rw [hcomm, setIntegral_Ioc_coe_nnvolume_eq hlin_c]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, driftMatrix_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, posCoord_apply, momCoord_apply]
      norm_num; ring
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hW_sub : Real.sqrt (2 * m 0 * ζ 0 * T 0) * W_pos 0 (tn n) ω =
        Real.sqrt (2 * m 0 * ζ 0 * T 0) * multiWienerCoord 0 (tn n) ω -
          ∫ s in Set.Ioc 0 (tn n),
            Real.sin (posCoord (φ s ω) 0 - posCoord (φ s ω) 1) ∂nnvolume := by
      dsimp only [W_pos]
      rw [multiGirsanovDrift_apply, min_eq_left (htn_le n), mul_sub, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hu_eq : u_pos 0 s ω = (Real.sqrt 2)⁻¹ *
          Real.sin (posCoord (φ s ω) 0 - posCoord (φ s ω) 1) := by
        dsimp only [u_pos]
        rw [rotorGirsanovDrift_apply, girsanovDriftVec_apply, he0, Finset.sum_singleton,
          pairForce_apply, show lam 0 1 = 1 from rfl, show κ = 1 from rfl,
          show 2 * m 0 * ζ 0 * T 0 = 2 by simp [m, ζ, T]]
        simp only [one_mul, neg_mul, neg_neg]; rfl
      have hm2 : 2 * m 0 * ζ 0 * T 0 = 2 := by simp [m, ζ, T]
      rw [hm2, hu_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp only [WithLp.ofLp_add, Pi.add_apply, ofPosMom_ofLp, Sum.elim_inr] at hdu
    change _ = (φ₀ ω).ofLp (Sum.inr 0) + (∫ s in (0 : ℝ)..(tn n : ℝ),
        (-driftMatrix m M ζ) *ᵥ (φ s.toNNReal ω).ofLp) (Sum.inr 0) + _ at hdu
    rw [hdrift_ou] at hdu
    have hforce_int : IntegrableOn (fun s ↦ Real.sin (posCoord (φ s ω) 0 - posCoord (φ s ω) 1))
        (Set.Ioc 0 (tn n)) nnvolume := continuous_integrableOn_Ioc_nnvolume
      ((Real.continuous_sin.comp ((continuous_posCoord 0).sub (continuous_posCoord 1))).comp hφ_c)
      (tn n)
    have hsplit : ∫ s in Set.Ioc 0 (tn n), (-M 0 * posCoord (φ s ω) 0 -
          ∑ l ∈ Finset.univ.erase 0, pairForce lam κ 0 l (posCoord (φ s ω) 0 - posCoord (φ s ω) l) -
          ζ 0 * momCoord (φ s ω) 0) ∂nnvolume =
        (∫ s in Set.Ioc 0 (tn n),
          (-M 0 * posCoord (φ s ω) 0 - ζ 0 * momCoord (φ s ω) 0) ∂nnvolume) -
          ∫ s in Set.Ioc 0 (tn n),
            Real.sin (posCoord (φ s ω) 0 - posCoord (φ s ω) 1) ∂nnvolume := by
      rw [← integral_sub (continuous_integrableOn_Ioc_nnvolume hlin_c (tn n)) hforce_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [he0, Finset.sum_singleton, pairForce_apply, show lam 0 1 = 1 from rfl,
        show κ = 1 from rfl]
      simp only [one_mul]; ring
    rw [momCoord_apply, momCoord_apply] at hmom; dsimp only [φ] at hmom
    rw [hsplit, hW_sub, hdu] at hmom; linarith
  obtain ⟨ω, hω⟩ := (ae_all_iff.mpr hae_n).exists
  let g : ℝ≥0 → ℝ := fun s ↦ Real.sin (posCoord (φ s ω) 0 - posCoord (φ s ω) 1)
  have hg_cont : Continuous g :=
    (Real.continuous_sin.comp ((continuous_posCoord 0).sub (continuous_posCoord 1))).comp
      (continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ continuous_multiWienerCoord j ω)
  have hg0 : g 0 = 1 := by
    have hφ0 : φ 0 ω = φ₀ ω := ouDuhamelProcess_zero m M ζ T fun j ↦ multiWienerCoord_zero j ω
    simp [g, hφ0, φ₀]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
  have htn_pos : 0 < (tn n : ℝ) := by positivity
  have htn_lt : tn n < δ := by change ((n + 1 : ℕ) : ℝ)⁻¹ < δ; simpa [one_div] using hn
  have hge (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 (tn n)) : (1 / 2 : ℝ) ≤ g s := by
    have hdist : dist s 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
      exact (NNReal.coe_le_coe.mpr hs.2).trans_lt htn_lt
    have hval := hδ hdist; rw [hg0, Real.dist_eq, abs_lt] at hval; linarith
  have hint_pos : (1 / 2 : ℝ) * (tn n : ℝ) ≤ ∫ s in Set.Ioc 0 (tn n), g s ∂nnvolume := by
    calc (1 / 2 : ℝ) * (tn n : ℝ)
        = ∫ _ in Set.Ioc 0 (tn n), (1 / 2 : ℝ) ∂nnvolume := by
          rw [setIntegral_const, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
            smul_eq_mul, mul_comm]
      _ ≤ ∫ s in Set.Ioc 0 (tn n), g s ∂nnvolume :=
          setIntegral_mono_on (continuous_integrableOn_Ioc_nnvolume continuous_const (tn n))
            (continuous_integrableOn_Ioc_nnvolume hg_cont (tn n)) measurableSet_Ioc hge
  exact lt_irrefl (0 : ℝ)
    (by linarith [hω n, hint_pos, mul_pos (by norm_num : (0 : ℝ) < 1 / 2) htn_pos])

-- Erratum #3 counterexample on Eq. (24) (\label{eq:Ftrot}) of arXiv:2309.03328v1.
/-- **Erratum #3 (missing `∑ j` summation in Eq. (24))**: the paper's Eq. (24) states `F(φ)` as a
single unsummed `j`-term without `∑ j`. On `N = 2` with unit parameters, the `j = 0` single-site
term vanishes at `(q, p) = ((π/2, 0), (0, 1))`, whereas `girsanovBoundaryF` equals `-1 / 2`. -/
theorem not_girsanovBoundaryF_missing_sum_eq24 :
    let m : Fin 2 → ℝ := ![1, 1]
    let ζ : Fin 2 → ℝ := ![1, 1]
    let T : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 1
    let singleTerm (j : Fin 2) (φ : PhaseSpace 2) : ℝ :=
      (1 / (2 * ζ j * m j * T j)) *
        (∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l)) *
        momCoord φ j
    ¬ ∀ φ : PhaseSpace 2, girsanovBoundaryF m ζ T lam κ φ = singleTerm 0 φ := by
  intro m ζ T lam κ singleTerm h_eq
  let φ : PhaseSpace 2 := ofPosMom ![Real.pi / 2, 0] ![0, 1]
  have h0 := h_eq φ
  have hsingle : singleTerm 0 φ = 0 := by simp [singleTerm, φ]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hfull : girsanovBoundaryF m ζ T lam κ φ = -1 / 2 := by
    simp only [girsanovBoundaryF_apply, Fin.sum_univ_two, he0, he1, Finset.sum_singleton,
      φ, posCoord_ofPosMom, momCoord_ofPosMom, m, ζ, T, lam, κ, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, pairForce_apply]
    norm_num
  linarith

end Erratum3Disproofs

/-! ### 4. Girsanov Law Equivalence for Coupled Rotor SDE -/

section GirsanovLawEquivalence

/-- Existence of a strong `L²` solution `ψ` to the coupled rotor-chain Langevin SDE under the
Girsanov measure `Q = rotorGirsanovMeasure ... horizon` driven by
`WQ = multiGirsanovDrift (rotorGirsanovDrift ...) horizon`. -/
theorem exists_rotorLangevinSolution_under_girsanov {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (horizon : ℝ≥0)
    {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀)
    (hφ₀_Q : MemLp φ₀ 2 (rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon)) :
    let Q := rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon
    let WQ := multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon
    ∃ (hWQ : ∀ j : Fin N, IsFilteredPreBrownianReal (multiWienerFiltration (Fin N)) (WQ j) Q)
      (ψ : ℝ≥0 → MultiWienerSpace (Fin N) → PhaseSpace N),
      IsRotorLangevinSolution (multiWienerFiltration (Fin N)) WQ Q hWQ m M ζ T lam κ φ₀ ψ := by
  intro Q WQ
  have hloc := locallyBrownianIntegrable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas
  have hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 horizon, ∀ ω,
      |rotorGirsanovDrift m M ζ T lam κ φ₀ k s ω| ≤ rotorGirsanovDriftBound m ζ T lam κ :=
    fun k _ _ ω ↦ abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k _ ω
  have hQ_prob : IsProbabilityMeasure
      (multiGirsanovMeasure (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon) := by
    rw [← rotorGirsanovMeasure_apply]
    exact isProbabilityMeasure_rotorGirsanovMeasure m M ζ T lam κ hφ₀_meas horizon
  have hWQ_pair (j : Fin N) :=
    isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hloc hbdd j
  simp_rw [Q, WQ, rotorGirsanovMeasure_def] at hφ₀_Q ⊢
  refine ⟨fun j ↦ (hWQ_pair j).1, ?_⟩
  exact exists_isRotorLangevinSolution (fun j ↦ (hWQ_pair j).1)
    (fun j ↦ (hWQ_pair j).2.cont) m M ζ T lam κ hφ₀_meas hφ₀_Q

/-- Zero-initial-condition specialization of `exists_rotorLangevinSolution_under_girsanov`. -/
theorem exists_rotorLangevinSolution_zero_under_girsanov {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (horizon : ℝ≥0) :
    let Q := rotorGirsanovMeasure m M ζ T lam κ 0 horizon
    let WQ := multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ 0) horizon
    ∃ (hWQ : ∀ j : Fin N, IsFilteredPreBrownianReal (multiWienerFiltration (Fin N)) (WQ j) Q)
      (ψ : ℝ≥0 → MultiWienerSpace (Fin N) → PhaseSpace N),
      IsRotorLangevinSolution (multiWienerFiltration (Fin N)) WQ Q hWQ m M ζ T lam κ 0 ψ :=
  exists_rotorLangevinSolution_under_girsanov m M ζ T lam κ horizon stronglyMeasurable_zero
    MemLp.zero

private lemma rotorDriftField_lipschitz_local {N : ℕ} (m M ζ : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    let F : PhaseSpace N → PhaseSpace N := fun v ↦
      WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ v.ofLp) - nonlinearForceVec lam κ v
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : PhaseSpace N, ‖F x - F y‖ ≤ L * ‖x - y‖ := by
  intro F
  let Alin : PhaseSpace N →ₗ[ℝ] PhaseSpace N :=
    { toFun := fun v ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ v.ofLp)
      map_add' := fun u v ↦ by apply WithLp.ofLp_injective 2; ext x; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by apply WithLp.ofLp_injective 2; ext x; simp [Matrix.mulVec_smul] }
  let Aclm : PhaseSpace N →L[ℝ] PhaseSpace N := ⟨Alin, Alin.continuous_of_finiteDimensional⟩
  let Cnf : ℝ := 2 * ∑ j : Fin N, ∑ l : Fin N, |lam j l * κ| * |κ|
  have hCnf : 0 ≤ Cnf := by positivity
  refine ⟨‖Aclm‖ + Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * Cnf, by positivity, fun x y ↦ ?_⟩
  have hlin : ‖Aclm x - Aclm y‖ ≤ ‖Aclm‖ * ‖x - y‖ := by
    rw [← Aclm.map_sub x y]; exact Aclm.le_opNorm (x - y)
  have hnl_coord (i : Fin N ⊕ Fin N) :
      |(nonlinearForceVec lam κ x - nonlinearForceVec lam κ y).ofLp i| ≤ Cnf * ‖x - y‖ := by
    cases i with
    | inl j =>
      simp only [WithLp.ofLp_sub, Pi.sub_apply, nonlinearForceVec_apply, ofPosMom_ofLp,
        Sum.elim_inl, Pi.zero_apply, sub_zero, abs_zero]
      positivity
    | inr j =>
      simp only [WithLp.ofLp_sub, Pi.sub_apply, nonlinearForceVec_apply, ofPosMom_ofLp,
        Sum.elim_inr, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (l : Fin N) :
          |pairForce lam κ j l (posCoord x j - posCoord x l) -
            pairForce lam κ j l (posCoord y j - posCoord y l)| ≤
            2 * (|lam j l * κ| * |κ|) * ‖x - y‖ := by
        rw [pairForce_apply, pairForce_apply, ← mul_sub, abs_mul]
        have hsin : |Real.sin (κ * (posCoord x j - posCoord x l)) -
            Real.sin (κ * (posCoord y j - posCoord y l))| ≤
            |κ| * |(posCoord x j - posCoord x l) - (posCoord y j - posCoord y l)| := by
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul] using
            Real.lipschitzWith_sin.dist_le_mul (κ * (posCoord x j - posCoord x l))
              (κ * (posCoord y j - posCoord y l))
        have hqdiff : |(posCoord x j - posCoord x l) - (posCoord y j - posCoord y l)| ≤
            2 * ‖x - y‖ := by
          rw [show (posCoord x j - posCoord x l) - (posCoord y j - posCoord y l) =
              (x - y).ofLp (Sum.inl j) - (x - y).ofLp (Sum.inl l) by
            simp only [posCoord_apply, WithLp.ofLp_sub, Pi.sub_apply]; ring]
          have hj := PiLp.norm_apply_le (x - y) (Sum.inl j)
          have hl := PiLp.norm_apply_le (x - y) (Sum.inl l)
          rw [Real.norm_eq_abs] at hj hl
          exact (abs_sub _ _).trans (by linarith)
        have h1 := mul_le_mul_of_nonneg_left
          (hsin.trans (mul_le_mul_of_nonneg_left hqdiff (abs_nonneg _))) (abs_nonneg (lam j l * κ))
        linarith [show |lam j l * κ| * (|κ| * (2 * ‖x - y‖)) =
          2 * (|lam j l * κ| * |κ|) * ‖x - y‖ by ring]
      calc ∑ l ∈ Finset.univ.erase j, |pairForce lam κ j l (posCoord x j - posCoord x l) -
            pairForce lam κ j l (posCoord y j - posCoord y l)|
          ≤ ∑ l : Fin N, 2 * (|lam j l * κ| * |κ|) * ‖x - y‖ :=
            (Finset.sum_le_sum fun l _ ↦ hterm l).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
                positivity)
        _ ≤ ∑ j' : Fin N, ∑ l : Fin N, 2 * (|lam j' l * κ| * |κ|) * ‖x - y‖ :=
            Finset.single_le_sum (f := fun j' ↦ ∑ l : Fin N, 2 * (|lam j' l * κ| * |κ|) * ‖x - y‖)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)
        _ = Cnf * ‖x - y‖ := by
            simp only [Cnf, Finset.mul_sum, Finset.sum_mul]
  have hnl : ‖nonlinearForceVec lam κ x - nonlinearForceVec lam κ y‖ ≤
      Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * (Cnf * ‖x - y‖) := by
    have hsq : ‖nonlinearForceVec lam κ x - nonlinearForceVec lam κ y‖ ^ 2 ≤
        (Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * (Cnf * ‖x - y‖)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin N ⊕ Fin N,
            ‖(nonlinearForceVec lam κ x - nonlinearForceVec lam κ y).ofLp i‖ ^ 2
          ≤ ∑ _ : Fin N ⊕ Fin N, (Cnf * ‖x - y‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hnl_coord i) 2
        _ = (Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * (Cnf * ‖x - y‖)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
              Real.sq_sqrt (Nat.cast_nonneg _)]
    by_contra! hlt
    nlinarith [norm_nonneg (nonlinearForceVec lam κ x - nonlinearForceVec lam κ y),
      mul_nonneg (Real.sqrt_nonneg (Fintype.card (Fin N ⊕ Fin N)))
        (mul_nonneg hCnf (norm_nonneg (x - y)))]
  rw [show F x - F y = (Aclm x - Aclm y) - (nonlinearForceVec lam κ x - nonlinearForceVec lam κ y)
    from by change (Aclm x - nonlinearForceVec lam κ x) - (Aclm y - nonlinearForceVec lam κ y) = _
            abel]
  exact (norm_sub_le _ _).trans ((add_le_add hlin hnl).trans_eq (by ring))

/-- **Pathwise identification on `[0, horizon]` under Girsanov measure**: any strong solution `ψ`
of the coupled rotor-chain Langevin SDE driven by `WQ` under `Q = rotorGirsanovMeasure ... horizon`
agrees `Q`-almost surely on `[0, horizon]` with the uncoupled Duhamel process
`ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀`. -/
theorem ouDuhamelProcess_ae_eq_on_Icc_girsanov {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (horizon : ℝ≥0)
    {hWQ : ∀ j : Fin N, IsFilteredPreBrownianReal (multiWienerFiltration (Fin N))
      (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon j)
      (rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon)}
    {ψ : ℝ≥0 → MultiWienerSpace (Fin N) → PhaseSpace N}
    (hψ : IsRotorLangevinSolution (multiWienerFiltration (Fin N))
      (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon)
      (rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon) hWQ m M ζ T lam κ φ₀ ψ) :
    ∀ᵐ ω ∂(rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon), ∀ s ≤ horizon,
      ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω = ψ s ω := by
  let Q := rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon
  let WQ := multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀
  let F : PhaseSpace N → PhaseSpace N := fun v ↦
    WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ v.ofLp) - nonlinearForceVec lam κ v
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_rotorGirsanovMeasure m M ζ T lam κ hφ₀_meas horizon
  have hWQ_cont (k : Fin N) : ∀ᵐ ω ∂Q, Continuous (fun t ↦ WQ k t ω) :=
    .of_forall (continuous_multiGirsanovDrift_of_bdd_on_Ioc
      (isStronglyPredictable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas)
      (fun k _ _ ω ↦ abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k _ ω) k)
  have hψ_vec := hψ.isVectorMultiItoProcess
  have hcoord (i : Fin N ⊕ Fin N) :
      ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (ψ t ω).ofLp i = (φ₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (F (ψ s ω)).ofLp i ∂nnvolume) +
        (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * WQ j t ω)).ofLp i := by
    have hXi := hψ_vec.coord i
    have hY_cont : ∀ᵐ ω ∂Q, Continuous (fun t : ℝ≥0 ↦ (φ₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (F (ψ s ω)).ofLp i ∂nnvolume) +
        (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * WQ j t ω)).ofLp i) := by
      have hbi := hXi.brownianIntegrable_drift
      have hnat (k : ℕ) : ∀ᵐ ω ∂Q, IntegrableOn
          (fun s ↦ (F (ψ s ω)).ofLp i) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
        filter_upwards [((hbi.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
          with ω hω
        simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
          Function.uncurry_apply_pair] using hω
      filter_upwards [ae_all_iff.mpr hnat, ae_all_iff.mpr hWQ_cont] with ω hω hcW
      refine (continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun U ↦ ?_)).add ?_
      · obtain ⟨k, hk⟩ := exists_nat_ge U
        exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)
      · cases i with
        | inl j => simp [continuous_const]
        | inr j => simp only [ofPosMom_ofLp, Sum.elim_inr]; exact continuous_const.mul (hcW j)
    refine (indist_iff_forall_ae_eq hXi.ae_continuous_X hY_cont).mpr fun t ↦ ?_
    have hzero (k : Fin N) := ((hWQ k).itoIntegral_zero_indist (hWQ_cont k)).ae_eq_eval t
    have hconst_ito (j : Fin N) := ((hWQ j).itoIntegral_const_indist (hWQ_cont j)
      (ξ := fun _ ↦ Real.sqrt (2 * m j * ζ j * T j)) stronglyMeasurable_const
      (memLp_const _)).ae_eq_eval t
    filter_upwards [hXi.ae_eq t, ae_all_iff.mpr hzero, ae_all_iff.mpr hconst_ito]
      with ω h1 h2 hc
    have hsum : ∑ k : Fin N, (hWQ k).itoIntegral (fun _ _ ↦
          (WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))).ofLp i) t ω =
        (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * WQ j t ω)).ofLp i := by
      cases i with
      | inl j =>
        simp only [ofPosMom_ofLp, Sum.elim_inl, Pi.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have heq : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin N)) ↦ (WithLp.toLp 2 fun x ↦
            diffusionMatrix m ζ T x (Sum.inr k)).ofLp (Sum.inl j)) = 0 := by
          ext _ _; simp [diffusionMatrix_apply]
        rw [heq]; simpa only [Pi.zero_apply] using h2 k
      | inr j =>
        simp only [ofPosMom_ofLp, Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · have heq : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin N)) ↦ (WithLp.toLp 2 fun x ↦
              diffusionMatrix m ζ T x (Sum.inr j)).ofLp (Sum.inr j)) =
              fun _ _ ↦ Real.sqrt (2 * m j * ζ j * T j) := by
            ext _ _; simp [diffusionMatrix_apply]
          have hcj := hc j
          rw [multiGirsanovDrift_zero, sub_zero] at hcj
          rw [heq]; exact hcj
        · intro k _ hkj
          have heq : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin N)) ↦ (WithLp.toLp 2 fun x ↦
              diffusionMatrix m ζ T x (Sum.inr k)).ofLp (Sum.inr j)) = 0 := by
            ext _ _; simp [diffusionMatrix_apply, hkj.symm]
          rw [heq]; simpa only [Pi.zero_apply] using h2 k
        · intro hj; exact absurd (Finset.mem_univ j) hj
    change (ψ t ω).ofLp i = (φ₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (F (ψ s ω)).ofLp i ∂nnvolume) +
      (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * WQ j t ω)).ofLp i
    rw [h1, hsum]
  obtain ⟨L, hL_nn, hL⟩ := rotorDriftField_lipschitz_local m M ζ lam κ
  have hF_cont : Continuous F := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      have h1 : L * ‖y - x‖ ≤ (L + 1) * ‖y - x‖ := by gcongr; linarith
      have h2 : (L + 1) * ‖y - x‖ < (L + 1) * (ε / (L + 1)) := by gcongr
      linarith [hL y x, mul_div_cancel₀ ε (by linarith : L + 1 ≠ 0)]⟩
  filter_upwards [hψ.ae_continuous, ae_all_iff.mpr hcoord] with ω hCψ hEq s hs_le
  have hCφ : Continuous (fun t ↦ φ t ω) :=
    continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ continuous_multiWienerCoord j ω
  have hdiff_eq (r : ℝ) (hr0 : 0 ≤ r) (hrH : r ≤ (horizon : ℝ)) :
      ψ r.toNNReal ω - φ r.toNNReal ω =
        ∫ u in (0 : ℝ)..r, (F (ψ u.toNNReal ω) - F (φ u.toNNReal ω)) := by
    let g (u : ℝ) : PhaseSpace N := F (ψ u.toNNReal ω) - F (φ u.toNNReal ω)
    have hg_cont : Continuous g :=
      (hF_cont.comp (hCψ.comp continuous_real_toNNReal)).sub
        (hF_cont.comp (hCφ.comp continuous_real_toNNReal))
    have hr_nn_le : r.toNNReal ≤ horizon := Real.toNNReal_le_iff_le_coe.mpr hrH
    apply WithLp.ofLp_injective 2
    ext i
    have hψ_eq := hEq i r.toNNReal
    have hφ_eq := congrArg (fun v : PhaseSpace N ↦ v.ofLp i)
      (ouDuhamelProcess_eq_integral m M ζ T φ₀ (fun j ↦ continuous_multiWienerCoord j ω)
        r.toNNReal)
    have hMV : Continuous ((-driftMatrix m M ζ).mulVecLin.toContinuousLinearMap) :=
      ContinuousLinearMap.continuous _
    have hlin_c : Continuous fun u : ℝ≥0 ↦ ((-driftMatrix m M ζ) *ᵥ (φ u ω).ofLp) i :=
      (continuous_apply i).comp (hMV.comp ((PiLp.continuous_ofLp 2 _).comp hCφ))
    have hint_lin_cont : Continuous fun u : ℝ ↦ (-driftMatrix m M ζ) *ᵥ (φ u.toNNReal ω).ofLp :=
      hMV.comp ((PiLp.continuous_ofLp 2 _).comp (hCφ.comp continuous_real_toNNReal))
    have hlin_nn : (∫ u in (0 : ℝ)..(r.toNNReal : ℝ),
        (-driftMatrix m M ζ) *ᵥ (φ u.toNNReal ω).ofLp) i =
        ∫ u in Set.Ioc 0 r.toNNReal, ((-driftMatrix m M ζ) *ᵥ (φ u ω).ofLp) i ∂nnvolume := by
      let pr : (Fin N ⊕ Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      have hcomm := (pr.intervalIntegral_comp_comm
        (hint_lin_cont.intervalIntegrable (μ := volume) 0 (r.toNNReal : ℝ))).symm
      change pr (∫ u in (0 : ℝ)..(r.toNNReal : ℝ),
        (-driftMatrix m M ζ) *ᵥ (φ u.toNNReal ω).ofLp) = _
      rw [hcomm, setIntegral_Ioc_coe_nnvolume_eq hlin_c]; rfl
    have hnl_c : Continuous fun u : ℝ≥0 ↦ (nonlinearForceVec lam κ (φ u ω)).ofLp i := by
      cases i with
      | inl j => simp [continuous_const]
      | inr j =>
        simp only [nonlinearForceVec_apply, ofPosMom_ofLp, Sum.elim_inr, pairForce_apply]
        exact continuous_finsetSum _ fun l _ ↦ continuous_const.mul ((Real.continuous_sin.comp
          (continuous_const.mul ((continuous_posCoord j).sub (continuous_posCoord l)))).comp hCφ)
    have hF_nn : ∫ u in Set.Ioc 0 r.toNNReal, (F (ψ u ω)).ofLp i ∂nnvolume -
          (∫ u in Set.Ioc 0 r.toNNReal, ((-driftMatrix m M ζ) *ᵥ (φ u ω).ofLp) i ∂nnvolume -
            ∫ u in Set.Ioc 0 r.toNNReal, (nonlinearForceVec lam κ (φ u ω)).ofLp i ∂nnvolume) =
        ∫ u in Set.Ioc 0 r.toNNReal, (F (ψ u ω) - F (φ u ω)).ofLp i ∂nnvolume := by
      have hi1 : IntegrableOn (fun u ↦ (F (ψ u ω)).ofLp i) (Set.Ioc 0 r.toNNReal) nnvolume :=
        continuous_integrableOn_Ioc_nnvolume
          (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (hF_cont.comp hCψ))
          r.toNNReal
      have hi_lin := continuous_integrableOn_Ioc_nnvolume hlin_c r.toNNReal
      have hi_nl := continuous_integrableOn_Ioc_nnvolume hnl_c r.toNNReal
      have hi_diff : IntegrableOn (fun u ↦ ((-driftMatrix m M ζ) *ᵥ (φ u ω).ofLp) i -
          (nonlinearForceVec lam κ (φ u ω)).ofLp i) (Set.Ioc 0 r.toNNReal) nnvolume :=
        hi_lin.sub hi_nl
      rw [← integral_sub hi_lin hi_nl, ← integral_sub hi1 hi_diff]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [F]
    have hnoise_diff : (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) *
            WQ j r.toNNReal ω)).ofLp i -
          (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) *
            multiWienerCoord j r.toNNReal ω)).ofLp i =
        ∫ u in Set.Ioc 0 r.toNNReal, (nonlinearForceVec lam κ (φ u ω)).ofLp i ∂nnvolume := by
      cases i with
      | inl j => simp [ofPosMom_ofLp, nonlinearForceVec_apply]
      | inr j =>
        simp only [ofPosMom_ofLp, Sum.elim_inr, WQ, multiGirsanovDrift_apply,
          min_eq_left hr_nn_le, mul_sub, sub_sub_cancel_left, ← integral_const_mul,
          nonlinearForceVec_apply]
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        rw [rotorGirsanovDrift_apply, girsanovDriftVec_apply]
        have hsq := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hpos j))
        rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, hsq, one_mul]
    rw [WithLp.ofLp_sub, Pi.sub_apply, hψ_eq, hφ_eq]
    simp only [WithLp.ofLp_add, Pi.add_apply]
    change _ - ((φ₀ ω).ofLp i + (∫ u in (0 : ℝ)..(r.toNNReal : ℝ),
        (-driftMatrix m M ζ) *ᵥ (φ u.toNNReal ω).ofLp) i + _) = _
    have hg_i_c : Continuous fun u : ℝ≥0 ↦ (F (ψ u ω) - F (φ u ω)).ofLp i :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        ((hF_cont.comp hCψ).sub (hF_cont.comp hCφ))
    rw [hlin_nn, ← intervalIntegral_phaseSpace_coord g hg_cont i r, ← Real.coe_toNNReal r hr0,
      ← setIntegral_Ioc_coe_nnvolume_eq hg_i_c]
    simp only [Real.toNNReal_coe]
    linarith [hF_nn, hnoise_diff]
  let u (r : ℝ) : ℝ := ‖ψ r.toNNReal ω - φ r.toNNReal ω‖
  have hu_cont : Continuous u :=
    ((hCψ.comp continuous_real_toNNReal).sub (hCφ.comp continuous_real_toNNReal)).norm
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (s : ℝ), u r ≤ 0 + L * ∫ v in (0 : ℝ)..r, u v := by
    intro r hr
    have hg_cont := (hF_cont.comp (hCψ.comp continuous_real_toNNReal)).sub
      (hF_cont.comp (hCφ.comp continuous_real_toNNReal))
    calc u r = ‖∫ v in (0 : ℝ)..r, (F (ψ v.toNNReal ω) - F (φ v.toNNReal ω))‖ := by
          dsimp only [u]; rw [hdiff_eq r hr.1 (hr.2.trans (NNReal.coe_le_coe.mpr hs_le))]
      _ ≤ ∫ v in (0 : ℝ)..r, ‖F (ψ v.toNNReal ω) - F (φ v.toNNReal ω)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ v in (0 : ℝ)..r, L * u v := intervalIntegral.integral_mono_on hr.1
          (hg_cont.norm.intervalIntegrable 0 r) ((continuous_const.mul hu_cont).intervalIntegrable
            0 r) fun v _ ↦ hL _ _
      _ = 0 + L * ∫ v in (0 : ℝ)..r, u v := by rw [zero_add, intervalIntegral.integral_const_mul]
  have hgb := TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn hL_nn hgron
    (s : ℝ) ⟨s.coe_nonneg, le_rfl⟩
  simp only [u, Real.toNNReal_coe, zero_mul] at hgb
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hgb)).symm

/-- **Pushforward of `rotorGirsanovMeasure` under the drifted path map**: pushing forward
`rotorGirsanovMeasure ... horizon` along the continuous drifted path map recovers the canonical
product Wiener measure `multiWienerMeasure (Fin N)`. -/
theorem map_rotorGirsanovDrift_eq_multiWienerMeasure {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀) (horizon : ℝ≥0)
    (hcont : ∀ k ω, Continuous (fun t ↦
      multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon k t ω) :=
      fun k ↦ continuous_multiGirsanovDrift_of_bdd_on_Ioc
        (isStronglyPredictable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas)
        (fun k _ _ ω ↦ abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k _ ω) k) :
    (rotorGirsanovMeasure m M ζ T lam κ φ₀ horizon).map
        (multiWienerOfContinuous
          (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) horizon) hcont) =
      multiWienerMeasure (Fin N) :=
  map_multiGirsanovDrift_eq_multiWienerMeasure
    (locallyBrownianIntegrable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas)
    (fun k _ _ ω ↦ abs_rotorGirsanovDrift_le m M ζ T lam κ φ₀ k _ ω) hcont

/-- **Integrability equivalence under Girsanov change of measure**: `f (ψ t ·)` is
`rotorGirsanovMeasure ... t`-integrable iff `f (φ t ·) * exp (-ΔF - ∫_0^t W_total)` is
`multiWienerMeasure (Fin N)`-integrable. -/
theorem integrable_coupled_iff_girsanov_ou {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 (multiWienerMeasure (Fin N))) (t : ℝ≥0)
    {hWQ : ∀ j : Fin N, IsFilteredPreBrownianReal (multiWienerFiltration (Fin N))
      (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) t j)
      (rotorGirsanovMeasure m M ζ T lam κ φ₀ t)}
    {ψ : ℝ≥0 → MultiWienerSpace (Fin N) → PhaseSpace N}
    (hψ : IsRotorLangevinSolution (multiWienerFiltration (Fin N))
      (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) t)
      (rotorGirsanovMeasure m M ζ T lam κ φ₀ t) hWQ m M ζ T lam κ φ₀ ψ)
    (f : PhaseSpace N → ℝ) :
    Integrable (fun ω ↦ f (ψ t ω)) (rotorGirsanovMeasure m M ζ T lam κ φ₀ t) ↔
      Integrable (fun ω ↦ f (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ t ω) *
        Real.exp (-(girsanovBoundaryF m ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ t ω) -
          girsanovBoundaryF m ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ 0 ω)) -
          ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) ∂nnvolume))
        (multiWienerMeasure (Fin N)) := by
  let P := multiWienerMeasure (Fin N)
  let Q := rotorGirsanovMeasure m M ζ T lam κ φ₀ t
  let Z := rotorGirsanovRadonNikodym m M ζ T lam κ φ₀ t
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀
  have hQ_eq : (fun ω ↦ f (ψ t ω)) =ᵐ[Q] fun ω ↦ f (φ t ω) :=
    (ouDuhamelProcess_ae_eq_on_Icc_girsanov hpos lam κ hφ₀_meas t hψ).mono
      fun ω hω ↦ by dsimp only [φ]; rw [hω t le_rfl]
  have hZ_meas : Measurable (fun ω ↦ ENNReal.ofReal (Z ω)) :=
    ENNReal.measurable_ofReal.comp (((stronglyAdapted_multiStochasticExp
      (isStronglyPredictable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas) t).mono
      ((multiWienerFiltration (Fin N)).le t)).measurable)
  have hZ_eq : (fun ω ↦ f (φ t ω) * (ENNReal.ofReal (Z ω)).toReal) =ᵐ[P]
      fun ω ↦ f (φ t ω) * Real.exp (-(girsanovBoundaryF m ζ T lam κ (φ t ω) -
        girsanovBoundaryF m ζ T lam κ (φ 0 ω)) -
        ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ (φ s ω) ∂nnvolume) := by
    filter_upwards [rotorGirsanovRadonNikodym_eq_exp_ibp (M := M) hpos lam κ hφ₀_meas hφ₀_lp]
      with ω hω
    dsimp only [Z]
    rw [ENNReal.toReal_ofReal
        (by rw [rotorGirsanovRadonNikodym_apply]; exact multiStochasticExp_nonneg _ _ _), hω t]
  rw [integrable_congr hQ_eq]
  change Integrable (fun ω ↦ f (φ t ω)) Q ↔ _
  dsimp only [Q]
  rw [rotorGirsanovMeasure_apply, multiGirsanovMeasure_def, girsanovMeasure_def]
  change Integrable (fun ω ↦ f (φ t ω)) (P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) ↔ _
  rw [integrable_withDensity_iff hZ_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr hZ_eq

/-- **Girsanov expectation equivalence (Eqs. (21) and (23))**: for any solution `ψ` of the
coupled rotor Langevin SDE under `Q = rotorGirsanovMeasure ... t` and any observable
`f : PhaseSpace N → ℝ`,
`∫ ω, f (ψ t ω) ∂Q = ∫ ω, f (φ_OU t ω) * exp (-ΔF(φ_OU t ω) - ∫_0^t W_total(φ_OU s ω) ds) ∂P`. -/
theorem integral_coupled_eq_girsanov_ou {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : MultiWienerSpace (Fin N) → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[multiWienerFiltration (Fin N) 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 (multiWienerMeasure (Fin N))) (t : ℝ≥0)
    {hWQ : ∀ j : Fin N, IsFilteredPreBrownianReal (multiWienerFiltration (Fin N))
      (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) t j)
      (rotorGirsanovMeasure m M ζ T lam κ φ₀ t)}
    {ψ : ℝ≥0 → MultiWienerSpace (Fin N) → PhaseSpace N}
    (hψ : IsRotorLangevinSolution (multiWienerFiltration (Fin N))
      (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ φ₀) t)
      (rotorGirsanovMeasure m M ζ T lam κ φ₀ t) hWQ m M ζ T lam κ φ₀ ψ)
    (f : PhaseSpace N → ℝ) :
    ∫ ω, f (ψ t ω) ∂(rotorGirsanovMeasure m M ζ T lam κ φ₀ t) =
      ∫ ω, f (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ t ω) *
        Real.exp (-(girsanovBoundaryF m ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ t ω) -
          girsanovBoundaryF m ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ 0 ω)) -
          ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ
            (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀ s ω) ∂nnvolume)
        ∂(multiWienerMeasure (Fin N)) := by
  let P := multiWienerMeasure (Fin N)
  let Q := rotorGirsanovMeasure m M ζ T lam κ φ₀ t
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) φ₀
  have hQ_eq : (fun ω ↦ f (ψ t ω)) =ᵐ[Q] fun ω ↦ f (φ t ω) :=
    (ouDuhamelProcess_ae_eq_on_Icc_girsanov hpos lam κ hφ₀_meas t hψ).mono
      fun ω hω ↦ by dsimp only [φ]; rw [hω t le_rfl]
  rw [integral_congr_ae hQ_eq, ← setIntegral_univ]
  dsimp only [Q]
  rw [rotorGirsanovMeasure_apply,
    setIntegral_multiGirsanovMeasure_eq
      (isStronglyPredictable_rotorGirsanovDrift m M ζ T lam κ hφ₀_meas) t MeasurableSet.univ,
    setIntegral_univ]
  refine integral_congr_ae ?_
  filter_upwards [rotorGirsanovRadonNikodym_eq_exp_ibp (M := M) hpos lam κ hφ₀_meas hφ₀_lp]
    with ω hω
  rw [smul_eq_mul, ← rotorGirsanovRadonNikodym_apply, hω t, mul_comm]

end GirsanovLawEquivalence

end

end

end Papers.arxiv_2309_03328
