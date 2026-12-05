/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang, "A
   Novel Stochastic Interacting Particle-Field Algorithm for 3D Parabolic-Parabolic Keller-Segel
   Chemotaxis System", arXiv:2309.13554, https://arxiv.org/abs/2309.13554, DOI:
   https://doi.org/10.1007/s10915-025-02816-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13554.KellerSegelPDE
public import Papers.arxiv_2309_13554.PlanarDichotomy
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation

/-!
# Self-Similar Blowup, 3D Radial Reduction, Lagrangian Kernels, and Total Concentration ODE

Backward self-similar scaling and Type-I blowup bounds, three-dimensional radial Keller-Segel PDE
reduction, higher-dimensional and planar Lagrangian Newtonian potential gradients, empirical
particle drift skew-symmetry, parabolic Duhamel representation with general relaxation timescale
$\varepsilon > 0$ (with compiled-source discrepancy counterexamples), and the total chemical
concentration ordinary differential equation under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.13554».selfSimilarDensity`,
  `Papers.«arxiv-2309.13554».integral_selfSimilarDensity`,
  `Papers.«arxiv-2309.13554».integral_selfSimilarDensity_three`,
  `Papers.«arxiv-2309.13554».selfSimilarDensity_tendsto_inv_norm_sq`,
  `Papers.«arxiv-2309.13554».selfSimilarDensity_sup_eq`,
  `Papers.«arxiv-2309.13554».selfSimilarDensity_typeI_bound`,
  `Papers.«arxiv-2309.13554».selfSimilarDensity_typeI_sup`: backward self-similar scaling and
  Type-I blowup bounds.
* `Papers.«arxiv-2309.13554».IsRadialKellerSegelOn`,
  `Papers.«arxiv-2309.13554».isClassicalKellerSegelOn_radial_iff`: 3D radial PDE reduction.
* `Papers.«arxiv-2309.13554».newtonianConst`,
  `Papers.«arxiv-2309.13554».newtonianKernel_eq_newtonianConst`,
  `Papers.«arxiv-2309.13554».gradient_newtonianKernel_eq`,
  `Papers.«arxiv-2309.13554».gradient_newtonianKernel_convolution`,
  `Papers.«arxiv-2309.13554».gradient_planarPotential2D`: Newtonian kernel and potential gradients.
* `Papers.«arxiv-2309.13554».ellipticParticleDrift`,
  `Papers.«arxiv-2309.13554».sum_ellipticParticleDrift_eq_zero`: particle drift conservation.
* `Papers.«arxiv-2309.13554».parabolicConcentrationDuhamel`,
  `Papers.«arxiv-2309.13554».hasDerivAt_parabolicConcentrationDuhamel`,
  `Papers.«arxiv-2309.13554».parabolic_duhamel_eps_erratum`,
  `Papers.«arxiv-2309.13554».gradient_heatKernel_sub`,
  `Papers.«arxiv-2309.13554».ips_sde_full_missing_gaussian_not_integrable`,
  `Papers.«arxiv-2309.13554».ips_sde_full_gaussian_integrable`: parabolic Duhamel solution,
  translated heat-kernel spatial gradient, and compiled-source discrepancy counterexamples.
* `Papers.«arxiv-2309.13554».totalConcentration`,
  `Papers.«arxiv-2309.13554».hasDerivAt_totalConcentration_of_kellerSegel`,
  `Papers.«arxiv-2309.13554».totalConcentration_eq_groundTruth`,
  `Papers.«arxiv-2309.13554».totalConcentration_coupled_heat_witness`: whole-space total
  concentration ODE, closed-form ground truth, and positive 3D coupled heat witness.

## Source correspondence

* `arXiv:2309.13554` (`TDKS-JSC-Final.tex`): Sec. 2.1 (lines 162-174), Sec. 2.2 (lines 185-221),
  Sec. 4.2 (`\eqref{eq:cint}`–`\eqref{eq:cint_groundtruth}`, lines 528-539), and Sec. 4.3
  (`\eqref{radial_rho}`–`\eqref{radial_c}`, lines 631-636).

## Formalization notes

* Display Eq. (13) (line 205) omits $\varepsilon$; for $\varepsilon = 2, k = 1,
  \rho = 0, c_0 \equiv 1$, the unscaled formula fails $\varepsilon \partial_t c = \Delta c - k^2 c
  + \rho$ (`parabolic_duhamel_eps_erratum`), whereas `parabolicConcentrationDuhamel` restores
  $\varepsilon > 0$.
* Display Eq. (16) (line 220) omits $\exp(-\|X^p_t - X^q_s\|^2 / (4(t - s)))$,
  leaving a non-integrable $(t - s)^{-(d/2 + 1)}$ singularity on $[0, t]$
  (`ips_sde_full_missing_gaussian_not_integrable`), whereas restoring the Gaussian factor restores
  continuity and integrability for nonzero separation (`ips_sde_full_gaussian_integrable`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13554

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti TauCeti.PDE
open scoped ContDiff Convolution Gradient NNReal RealInnerProductSpace Topology

/-! ### Backward Self-Similar Scaling and Type-I Blowup Bounds -/

section SelfSimilar

variable {E : Type*} [NormedAddCommGroup E]

section NormedSpace

variable [NormedSpace ℝ E]

/-- Backward self-similar density $\rho(t, x) = (T - t)^{-1} V((T - t)^{-1/2} x)$. -/
def selfSimilarDensity (T : ℝ) (V : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  V ((√(T - t))⁻¹ • x) / (T - t)

/-- Defining formula for `selfSimilarDensity`. -/
@[simp, grind =]
theorem selfSimilarDensity_def (T : ℝ) (V : E → ℝ) (t : ℝ) (x : E) :
    selfSimilarDensity T V t x = V ((√(T - t))⁻¹ • x) / (T - t) := by rw [selfSimilarDensity]

/-- Pointwise blowup limit: if $\lim_{\|y\| \to \infty} \|y\|^2 V(y) = L$, then for every $x \neq 0$
the self-similar density $\rho(t, x)$ converges to $L \|x\|^{-2}$ as $t \to T^-$. -/
theorem selfSimilarDensity_tendsto_inv_norm_sq {T L : ℝ} {V : E → ℝ}
    (hV : Tendsto (fun y : E ↦ ‖y‖ ^ 2 * V y) (cobounded E) (𝓝 L)) {x : E} (hx : x ≠ 0) :
    Tendsto (fun t ↦ selfSimilarDensity T V t x) (𝓝[<] T) (𝓝 (L * (‖x‖ ^ 2)⁻¹)) := by
  have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Continuous.tendsto (f := fun t : ℝ ↦ T - t)
      (continuous_const.sub continuous_id) T).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht⟩
  have hsqrt : Tendsto (fun t : ℝ ↦ √(T - t)) (𝓝[<] T) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (hsub.mono_right nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr (sub_pos.mpr ht)⟩
  have hy_cob : Tendsto (fun t : ℝ ↦ (√(T - t))⁻¹ • x) (𝓝[<] T) (cobounded E) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine ((tendsto_inv_nhdsGT_zero.comp hsqrt).atTop_mul_const (norm_pos_iff.mpr hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine ((hV.comp hy_cob).mul_const (‖x‖ ^ 2)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  dsimp only [Function.comp_def]
  rw [selfSimilarDensity_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt hτ.le]
  field_simp [hτ.ne', hnx]

/-- Supremum scaling identity: for $t < T$ and bounded $|V|$, $|\rho(t, \cdot)|$ is bounded above
and $(T - t) \sup_x |\rho(t, x)| = \sup_y |V(y)|$. -/
theorem selfSimilarDensity_sup_eq {T t : ℝ} (ht : t < T) {V : E → ℝ}
    (hbdd : BddAbove (Set.range fun y : E ↦ |V y|)) :
    BddAbove (Set.range fun x : E ↦ |selfSimilarDensity T V t x|) ∧
      (T - t) * (⨆ x : E, |selfSimilarDensity T V t x|) = ⨆ y : E, |V y| := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hs : √(T - t) ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hbdd
    refine ⟨M / (T - t), ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [selfSimilarDensity_def, abs_div, abs_of_pos hτ]
    exact div_le_div_of_nonneg_right (hM ⟨(√(T - t))⁻¹ • x, rfl⟩) hτ.le
  · let e : E ≃ E :=
      { toFun := fun x ↦ (√(T - t))⁻¹ • x, invFun := fun y ↦ √(T - t) • y
        left_inv := fun x ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
        right_inv := fun y ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hs, one_smul] }
    rw [Real.mul_iSup_of_nonneg hτ.le]
    refine Equiv.iSup_congr e fun x ↦ ?_
    change |V ((√(T - t))⁻¹ • x)| = (T - t) * |selfSimilarDensity T V t x|
    rw [selfSimilarDensity_def, abs_div, abs_of_pos hτ, mul_div_cancel₀ _ hτ.ne']

end NormedSpace

section InnerProduct

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Type-I pointwise upper bound for continuous backward self-similar profiles with
$\lim_{\|y\| \to \infty} \|y\|^2 V(y) = L$: there exists $C > 0$ such that
$|\rho(t, x)| \le C (T - t + \|x\|^2)^{-1}$ for all $t < T$ and $x \in E$. -/
theorem selfSimilarDensity_typeI_bound (T : ℝ) {L : ℝ} {V : E → ℝ} (hV_cont : Continuous V)
    (hV_lim : Tendsto (fun y : E ↦ ‖y‖ ^ 2 * V y) (cobounded E) (𝓝 L)) :
    ∃ C > 0, ∀ t < T, ∀ x : E,
      |selfSimilarDensity T V t x| ≤ C * (T - t + ‖x‖ ^ 2)⁻¹ := by
  obtain ⟨R₀, -, hR₀⟩ :=
    Filter.hasBasis_cobounded_norm.mem_iff.mp (hV_lim (Metric.ball_mem_nhds L zero_lt_one))
  set R := max R₀ 1
  have h_out : ∀ y : E, y ∉ closedBall (0 : E) R → (1 + ‖y‖ ^ 2) * |V y| ≤ 2 * (|L| + 1) := by
    intro y hy
    rw [mem_closedBall_zero_iff, not_le] at hy
    have hlt : |‖y‖ ^ 2 * V y - L| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hR₀ ((le_max_left R₀ 1).trans hy.le)
    have h1 : |‖y‖ ^ 2 * V y| ≤ |L| + 1 := by linarith [abs_sub_abs_le_abs_sub (‖y‖ ^ 2 * V y) L]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)] at h1
    have hy1 : 1 < ‖y‖ := lt_of_le_of_lt (le_max_right R₀ 1) hy
    exact (mul_le_mul_of_nonneg_right (show 1 + ‖y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 by nlinarith)
      (abs_nonneg (V y))).trans (by linarith)
  have h_cont_g : Continuous fun y : E ↦ (1 + ‖y‖ ^ 2) * |V y| :=
    (continuous_const.add (continuous_norm.pow 2)).mul hV_cont.abs
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    h_cont_g.continuousOn
  set C := max (max B (2 * (|L| + 1))) 1
  have hV_all : ∀ y : E, (1 + ‖y‖ ^ 2) * |V y| ≤ C := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : E) R
    · have hb := hB y hy
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))] at hb
      exact hb.trans ((le_max_left B _).trans (le_max_left _ 1))
    · exact (h_out y hy).trans ((le_max_right B _).trans (le_max_left _ 1))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), fun t ht x ↦ ?_⟩
  have hτ : 0 < T - t := sub_pos.mpr ht
  set y : E := (√(T - t))⁻¹ • x
  have key := hV_all y
  have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 / (T - t) := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hτ.le, div_eq_inv_mul]
  rw [hy_sq, show 1 + ‖x‖ ^ 2 / (T - t) = (T - t + ‖x‖ ^ 2) / (T - t) by
    field_simp [hτ.ne']] at key
  rw [selfSimilarDensity_def, abs_div, abs_of_pos hτ, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  exact (show (T - t + ‖x‖ ^ 2) * (|V y| / (T - t)) = (T - t + ‖x‖ ^ 2) / (T - t) * |V y| by
    ring).trans_le key

/-- Type-I supremum boundedness and positivity for non-identically-zero continuous backward
self-similar profiles satisfying $\lim_{\|y\| \to \infty} \|y\|^2 V(y) = L$: $|V|$ is bounded
above and $0 < (T - t) \sup_x |\rho(t, x)| = \sup_y |V(y)| < \infty$ for all $t < T$. -/
theorem selfSimilarDensity_typeI_sup (T : ℝ) {L : ℝ} {V : E → ℝ} (hV_cont : Continuous V)
    (hV_lim : Tendsto (fun y : E ↦ ‖y‖ ^ 2 * V y) (cobounded E) (𝓝 L))
    (hV_ne : ∃ y : E, V y ≠ 0) :
    BddAbove (Set.range fun y : E ↦ |V y|) ∧
      ∀ t < T, BddAbove (Set.range fun x : E ↦ |selfSimilarDensity T V t x|) ∧
        0 < (T - t) * (⨆ x : E, |selfSimilarDensity T V t x|) ∧
        (T - t) * (⨆ x : E, |selfSimilarDensity T V t x|) = ⨆ y : E, |V y| := by
  obtain ⟨C, hC_pos, hC⟩ := selfSimilarDensity_typeI_bound T hV_cont hV_lim
  have hbdd : BddAbove (Set.range fun y : E ↦ |V y|) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy := hC (T - 1) (by linarith) y
    rw [selfSimilarDensity_def, show T - (T - 1) = 1 by ring, Real.sqrt_one, inv_one,
      one_smul, div_one] at hy
    exact hy.trans (mul_le_of_le_one_right hC_pos.le
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖y‖])))
  obtain ⟨y₀, hy₀⟩ := hV_ne
  have hsup_pos : 0 < ⨆ y : E, |V y| :=
    lt_of_lt_of_le (abs_pos.mpr hy₀) (le_ciSup hbdd y₀)
  refine ⟨hbdd, fun t ht ↦ ?_⟩
  obtain ⟨hbdd_t, heq_t⟩ := selfSimilarDensity_sup_eq ht hbdd
  exact ⟨hbdd_t, heq_t.symm ▸ hsup_pos, heq_t⟩

/-- Concrete radially decreasing positive profile witness $V(y) = L (1 + \|y\|^2)^{-1}$ ($L > 0$)
for the backward self-similar Type-I theorems on any nontrivial finite-dimensional real inner
product space: $V$ is smooth, strictly positive, strictly radially decreasing, satisfies
$\lim_{\|y\| \to \infty} \|y\|^2 V(y) = L$, and yields $(T - t) \sup_x |\rho(t, x)| = L$ and the
pointwise Type-I bound $|\rho(t, x)| \le L (T - t + \|x\|^2)^{-1}$ for all $t < T$. -/
theorem selfSimilarDensity_radial_profile_witness [Nontrivial E] (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let V : E → ℝ := fun y ↦ L / (1 + ‖y‖ ^ 2)
    Continuous V ∧
    (∀ y : E, 0 < V y) ∧
    (∀ y₁ y₂ : E, ‖y₁‖ < ‖y₂‖ → V y₂ < V y₁) ∧
    Tendsto (fun y : E ↦ ‖y‖ ^ 2 * V y) (cobounded E) (𝓝 L) ∧
    BddAbove (Set.range fun y : E ↦ |V y|) ∧
    (∀ t < T, (T - t) * (⨆ x : E, |selfSimilarDensity T V t x|) = L ∧
      ∀ x : E, |selfSimilarDensity T V t x| ≤ L * (T - t + ‖x‖ ^ 2)⁻¹) := by
  dsimp only
  let V : E → ℝ := fun y ↦ L / (1 + ‖y‖ ^ 2)
  have h1pos : ∀ y : E, 0 < 1 + ‖y‖ ^ 2 := fun y ↦ by positivity
  have hcont : Continuous V :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 2)) fun y ↦ (h1pos y).ne'
  have hpos : ∀ y : E, 0 < V y := fun y ↦ div_pos hL (h1pos y)
  have hdec : ∀ y₁ y₂ : E, ‖y₁‖ < ‖y₂‖ → V y₂ < V y₁ := fun y₁ y₂ hlt ↦
    div_lt_div_of_pos_left hL (h1pos y₁)
      (by nlinarith [norm_nonneg y₁, norm_nonneg y₂])
  have hlim : Tendsto (fun y : E ↦ ‖y‖ ^ 2 * V y) (cobounded E) (𝓝 L) := by
    have heq : (fun y : E ↦ ‖y‖ ^ 2 * V y) = fun y ↦ L - L * (1 + ‖y‖ ^ 2)⁻¹ := funext fun y ↦ by
      dsimp only [V]; have hp := (h1pos y).ne'; field_simp [hp]; ring
    have hinv0 : Tendsto (fun y : E ↦ (1 + ‖y‖ ^ 2)⁻¹) (cobounded E) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_const_nhds.add_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop))
    rw [heq]
    simpa using tendsto_const_nhds.sub (hinv0.const_mul L)
  obtain ⟨hbdd, hsup⟩ := selfSimilarDensity_typeI_sup T hcont hlim ⟨0, (hpos 0).ne'⟩
  have hsupV : (⨆ y : E, |V y|) = L := by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun y ↦ ?_
      rw [abs_of_pos (hpos y)]
      exact div_le_self hL.le (by linarith [sq_nonneg ‖y‖])
    · have h0 : |V 0| = L := by dsimp [V]; simp [abs_of_pos hL]
      exact h0 ▸ le_ciSup hbdd 0
  refine ⟨hcont, hpos, hdec, hlim, hbdd, fun t ht ↦ ⟨(hsup t ht).2.2.trans hsupV, fun x ↦ ?_⟩⟩
  have hτ : 0 < T - t := sub_pos.mpr ht
  rw [selfSimilarDensity_def, abs_div, abs_of_pos hτ, abs_of_pos (hpos _)]
  dsimp only [V]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt hτ.le]
  have hden : 0 < T - t + ‖x‖ ^ 2 := by positivity
  exact le_of_eq (by field_simp [hτ.ne', hden.ne'])

section MassScaling

variable [MeasurableSpace E] [BorelSpace E]

/-- Spatial total mass of the backward self-similar density in dimension
$d = \mathrm{finrank}\,\mathbb{R}\,E$:
$\int_E \rho(t, x)\, dx = (T - t)^{d/2 - 1} \int_E V(y)\, dy$ for $t < T$. -/
theorem integral_selfSimilarDensity {T t : ℝ} (ht : t < T) (V : E → ℝ) :
    (∫ x : E, selfSimilarDensity T V t x) =
      (T - t) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * ∫ y : E, V y := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  simp_rw [selfSimilarDensity_def, div_eq_inv_mul]
  rw [integral_const_mul, (volume : Measure E).integral_comp_smul V (√(T - t))⁻¹, smul_eq_mul,
    ← mul_assoc]
  congr 1
  rw [inv_pow, inv_inv, abs_of_pos (pow_pos (Real.sqrt_pos.mpr hτ) _), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_neg_one (T - t), ← Real.rpow_add hτ]
  ring_nf

/-- In three spatial dimensions, the total mass of a backward self-similar solution equals
$(T - t)^{1/2} \int_{\mathbb{R}^3} V(y)\, dy$. -/
theorem integral_selfSimilarDensity_three {T t : ℝ} (ht : t < T)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 3), selfSimilarDensity T V t x) =
      (T - t) ^ (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3), V y := by
  rw [integral_selfSimilarDensity ht V, finrank_euclideanSpace_fin]; norm_num

end MassScaling

end InnerProduct

end SelfSimilar

/-! ### 3D Radial Keller-Segel PDE Reduction -/

section Radial3D

/-- Classical solution predicate for the 3D radial Keller-Segel PDE system on time set `I` and
positive radii $r \in (0, \infty)$:
$\partial_t \rho = \mu (\rho_{rr} + \frac{2}{r}\rho_r) -
  \chi (\rho_r c_r + \rho (c_{rr} + \frac{2}{r} c_r))$ and
$\varepsilon \partial_t c = c_{rr} + \frac{2}{r} c_r - k^2 c + \rho$. -/
def IsRadialKellerSegelOn (I : Set ℝ) (μ χ ε k : ℝ) (ρ_rad c_rad : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ r ∈ Ioi (0 : ℝ),
    ContDiffAt ℝ 2 (ρ_rad t) r ∧ ContDiffAt ℝ 2 (c_rad t) r ∧
    HasDerivAt (fun s ↦ ρ_rad s r)
      (μ * (deriv (deriv (ρ_rad t)) r + 2 / r * deriv (ρ_rad t) r) -
        χ * (deriv (ρ_rad t) r * deriv (c_rad t) r +
          ρ_rad t r * (deriv (deriv (c_rad t)) r + 2 / r * deriv (c_rad t) r))) t ∧
    ∃ c' : ℝ, HasDerivAt (fun s ↦ c_rad s r) c' t ∧
      ε * c' = deriv (deriv (c_rad t)) r + 2 / r * deriv (c_rad t) r -
        k ^ 2 * c_rad t r + ρ_rad t r

/-- Defining characterization of `IsRadialKellerSegelOn`. -/
theorem isRadialKellerSegelOn_def (I : Set ℝ) (μ χ ε k : ℝ) (ρ_rad c_rad : ℝ → ℝ → ℝ) :
    IsRadialKellerSegelOn I μ χ ε k ρ_rad c_rad ↔
      ∀ t ∈ I, ∀ r ∈ Ioi (0 : ℝ),
        ContDiffAt ℝ 2 (ρ_rad t) r ∧ ContDiffAt ℝ 2 (c_rad t) r ∧
        HasDerivAt (fun s ↦ ρ_rad s r)
          (μ * (deriv (deriv (ρ_rad t)) r + 2 / r * deriv (ρ_rad t) r) -
            χ * (deriv (ρ_rad t) r * deriv (c_rad t) r +
              ρ_rad t r * (deriv (deriv (c_rad t)) r + 2 / r * deriv (c_rad t) r))) t ∧
        ∃ c' : ℝ, HasDerivAt (fun s ↦ c_rad s r) c' t ∧
          ε * c' = deriv (deriv (c_rad t)) r + 2 / r * deriv (c_rad t) r -
            k ^ 2 * c_rad t r + ρ_rad t r := by rw [IsRadialKellerSegelOn]

private lemma gradient_comp_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : ℝ → ℝ} {x : E} (hF : DifferentiableAt ℝ F ‖x‖) (hx : x ≠ 0) :
    ∇ (fun y : E ↦ F ‖y‖) x = (deriv F ‖x‖ * ‖x‖⁻¹) • x := by
  have hd : HasFDerivAt (fun y : E ↦ F ‖y‖) ((deriv F ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x :=
    (hF.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv (by
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
  have hto : toDual ℝ E ((deriv F ‖x‖ * ‖x‖⁻¹) • x) = (deriv F ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x := by
    ext v; simp [toDual_apply_apply, smul_apply, innerSL_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hto ▸ hd)).gradient

private lemma laplacian_radial_three {F : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F ‖x‖) (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) x =
      deriv (deriv F) ‖x‖ + 2 / ‖x‖ * deriv F ‖x‖ := by
  rw [hF.laplacian_comp_norm hx, finrank_euclideanSpace_fin]; ring

/-- Equivalence between the 3D classical Keller-Segel system on $\mathbb{R}^3 \setminus \{0\}$
for radial fields $(t, x) \mapsto (\rho_{\mathrm{rad}}(t, \|x\|), c_{\mathrm{rad}}(t, \|x\|))$ and
the radial PDE system `IsRadialKellerSegelOn`. -/
theorem isClassicalKellerSegelOn_radial_iff (I : Set ℝ) (μ χ ε k : ℝ)
    (ρ_rad c_rad : ℝ → ℝ → ℝ) :
    IsClassicalKellerSegelOn I {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} μ χ ε k
        (fun t x ↦ ρ_rad t ‖x‖) (fun t x ↦ c_rad t ‖x‖) ↔
      IsRadialKellerSegelOn I μ χ ε k ρ_rad c_rad := by
  rw [isClassicalKellerSegelOn_def, isRadialKellerSegelOn_def]
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h_flux : ∀ (F G : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      x ≠ 0 → ContDiffAt ℝ 2 F ‖x‖ → ContDiffAt ℝ 2 G ‖x‖ →
      pointwiseDiv (ksFlux μ χ (fun y ↦ F ‖y‖) (fun y ↦ G ‖y‖)) x =
        μ * (deriv (deriv F) ‖x‖ + 2 / ‖x‖ * deriv F ‖x‖) -
          χ * (deriv F ‖x‖ * deriv G ‖x‖ +
            F ‖x‖ * (deriv (deriv G) ‖x‖ + 2 / ‖x‖ * deriv G ‖x‖)) := fun F G x hx hF hG ↦ by
    have hFx : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) x :=
      hF.comp x (contDiffAt_norm ℝ hx)
    have hGx : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ G ‖y‖) x :=
      hG.comp x (contDiffAt_norm ℝ hx)
    have hinn : ⟪∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) x,
        ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ G ‖y‖) x⟫_ℝ = deriv F ‖x‖ * deriv G ‖x‖ := by
      rw [gradient_comp_norm_eq (hF.differentiableAt two_ne_zero) hx,
        gradient_comp_norm_eq (hG.differentiableAt two_ne_zero) hx,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hx]
    rw [pointwiseDiv_ksFlux_eq hFx hGx, laplacian_radial_three hF hx,
      laplacian_radial_three hG hx, hinn]
  constructor
  · intro h t ht r hr
    have hr_pos : 0 < r := hr
    let x : EuclideanSpace ℝ (Fin 3) := r • e₀
    have hx_norm : ‖x‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx_norm.symm ▸ hr_pos.ne')
    obtain ⟨hρx, hcx, hdρ, c', hdc, heqc⟩ := h t ht x hx_ne
    let γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    have hγr : γ r = x := by simp [γ, x]
    have hev : ∀ F : ℝ → ℝ, (fun s : ℝ ↦ F ‖γ s‖) =ᶠ[𝓝 r] F := fun F ↦ by
      filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with s (hs : 0 < s)
      simp [γ, norm_smul, Real.norm_of_nonneg hs.le, he₀]
    have hρr : ContDiffAt ℝ 2 (ρ_rad t) r :=
      ((hγr ▸ hρx).comp r γ.contDiff.contDiffAt).congr_of_eventuallyEq (hev (ρ_rad t)).symm
    have hcr : ContDiffAt ℝ 2 (c_rad t) r :=
      ((hγr ▸ hcx).comp r γ.contDiff.contDiffAt).congr_of_eventuallyEq (hev (c_rad t)).symm
    rw [h_flux (ρ_rad t) (c_rad t) x hx_ne (hx_norm.symm ▸ hρr) (hx_norm.symm ▸ hcr)] at hdρ
    rw [laplacian_radial_three (hx_norm.symm ▸ hcr) hx_ne] at heqc
    simp only [hx_norm] at hdρ hdc heqc
    exact ⟨hρr, hcr, hdρ, c', hdc, heqc⟩
  · intro h t ht x hx
    obtain ⟨hρr, hcr, hdρ, c', hdc, heqc⟩ := h t ht ‖x‖ (norm_pos_iff.mpr hx)
    refine ⟨hρr.comp x (contDiffAt_norm ℝ hx), hcr.comp x (contDiffAt_norm ℝ hx), ?_, c', hdc, ?_⟩
    · rwa [h_flux (ρ_rad t) (c_rad t) x hx hρr hcr]
    · rwa [laplacian_radial_three hcr hx]

end Radial3D

/-! ### Lagrangian Formulations, Particle Drift, and Parabolic Duhamel Formula -/

section Lagrangian

/-- Dimension-dependent Newtonian potential prefactor
$C_d = \frac{\Gamma(d/2 + 1)}{d (d - 2) \pi^{d/2}}$. -/
def newtonianConst (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2 + 1) / ((d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2))

/-- Defining formula for `newtonianConst`. -/
@[simp, grind =]
theorem newtonianConst_def (d : ℕ) :
    newtonianConst d =
      Real.Gamma ((d : ℝ) / 2 + 1) / ((d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2)) := by
  rw [newtonianConst]

/-- In dimension $d = 3$, the Newtonian constant equals $(4\pi)^{-1}$. -/
theorem newtonianConst_three : newtonianConst 3 = (4 * Real.pi)⁻¹ := by
  rw [newtonianConst_def]; push_cast
  have h1 : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
    rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have h2 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [h1, h2]; field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

private lemma volume_real_unitBall_eq {d : ℕ} (hd0 : d ≠ 0) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)
  have hpos_g : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [Measure.real_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hpos_g.le),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

/-- Explicit Gamma-function representation of `TauCeti.newtonianKernel`: for $d \neq 0$ and
$d \neq 2$, $G_d(x) = C_d \|x\|^{2 - d}$. -/
theorem newtonianKernel_eq_newtonianConst {d : ℕ} (hd0 : d ≠ 0) (hd2 : d ≠ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.newtonianKernel d x = newtonianConst d * ‖x‖ ^ (2 - (d : ℝ)) := by
  have hd2' : (d : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd2)
  rw [TauCeti.newtonianKernel_def, volume_real_unitBall_eq hd0, newtonianConst_def]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr hd0, hd2', (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    (Real.Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 + 1 by positivity)).ne']

/-- Pointwise gradient of the Newtonian kernel away from the origin for $d \neq 0, 2$:
$\nabla G_d(x) = -\frac{\Gamma(d/2)}{2\pi^{d/2}} \|x\|^{-d} x$. -/
theorem gradient_newtonianKernel_eq {d : ℕ} (hd0 : d ≠ 0) (hd2 : d ≠ 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ∇ (TauCeti.newtonianKernel d) x =
      -(Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))) • (‖x‖ ^ (-(d : ℝ)) • x) := by
  have hd0' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hg : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)) zero_lt_two)).ne'
  have hcoef : -(((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹) =
      -(Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))) := by
    rw [volume_real_unitBall_eq hd0, Real.Gamma_add_one (div_ne_zero hd0' two_ne_zero)]
    field_simp [hd0', (Real.rpow_pos_of_pos Real.pi_pos _).ne', hg]
  have hfd := TauCeti.hasFDerivAt_newtonianKernel d hd2 hx
  rw [hcoef] at hfd
  set c := -(Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)))
  have hto : toDual ℝ (EuclideanSpace ℝ (Fin d)) (c • (‖x‖ ^ (-(d : ℝ)) • x)) =
      (c * ‖x‖ ^ (-(d : ℝ))) • innerSL ℝ x := by
    ext v; simp [toDual_apply_apply, smul_apply, innerSL_apply_apply, mul_assoc]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hto ▸ hfd)).gradient

private lemma ae_sub_ne_zero {F : Type*} [AddGroup F] [MeasurableSpace F]
    {μ : Measure F} [NullSingletonClass μ] (x : F) :
    ∀ᵐ y : F ∂μ, x - y ≠ 0 := by
  rw [ae_iff]
  convert measure_singleton (μ := μ) x using 2
  ext y; simp [sub_eq_zero, eq_comm]

/-- Gradient of the Newtonian potential $c = G_d \star \rho$ in dimension $d \ge 3$ for compactly
supported $C^1$ densities:
$\nabla (G_d \star \rho)(x) =
  -\frac{\Gamma(d/2)}{2\pi^{d/2}} \int_{\mathbb{R}^d} (\|x - y\|^{-d} \rho(y)) (x - y)\, dy$. -/
theorem gradient_newtonianKernel_convolution {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (TauCeti.newtonianKernel d ⋆ ρ) x =
      -(Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))) •
        ∫ y : EuclideanSpace ℝ (Fin d), (‖x - y‖ ^ (-(d : ℝ)) * ρ y) • (x - y) := by
  have hd0 : d ≠ 0 := by omega
  have hd2 : d ≠ 2 := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set κ : ℝ := Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))
  have hκ : κ ≠ 0 := div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' (by positivity)
  have hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume, x - y ≠ 0 := ae_sub_ne_zero x
  have h_fderiv_conv : ∀ v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (TauCeti.newtonianKernel d ⋆ ρ) x v =
        ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (x - y) v * ρ y := fun v ↦ by
    rw [HasCompactSupport.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ) hc
        (locallyIntegrable_newtonianKernel d) hρ x v, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ρ (x - z)
    have hg : ContDiff ℝ 1 g := hρ.comp (contDiff_const.sub contDiff_id)
    have hcg : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.subLeft x)
    have hdg : ∀ z, fderiv ℝ g z v = -fderiv ℝ ρ (x - z) v := fun z ↦ by
      have h := ((hρ.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).fderiv
      simpa only [g, Function.comp_def, zero_sub, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_id, neg_apply] using congrArg (· v) h
    have hibp := integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul hg hcg v
    simp_rw [hdg, mul_neg] at hibp
    rw [integral_neg] at hibp
    rw [neg_injective hibp]
    exact (integral_sub_left_eq_self
      (fun z ↦ fderiv ℝ (newtonianKernel d) z v * ρ (x - z)) volume x).symm.trans
      (integral_congr_ae (ae_of_all _ fun y ↦ by simp [sub_sub_cancel]))
  have hint_vec : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (‖x - y‖ ^ (-(d : ℝ)) * ρ y) • (x - y)) volume := by
    have hfd_int :=
      (locallyIntegrable_fderiv_newtonianKernel d).integrable_smul_left_of_hasCompactSupport
        (hρ.continuous.comp (continuous_const.sub continuous_id))
        (hc.comp_homeomorph (Homeomorph.subLeft x))
    let T :=
      (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hgrad_int : Integrable (fun z ↦ ρ (x - z) • ∇ (newtonianKernel d) z) volume := by
      simpa [T, gradient, map_smul] using T.integrable_comp hfd_int
    have h := hgrad_int.comp_sub_left x
    simp only [sub_sub_cancel] at h
    refine (h.smul (-κ)⁻¹).congr ?_
    filter_upwards [hae_ne] with y hy
    dsimp only [Pi.smul_apply]
    rw [gradient_newtonianKernel_eq hd0 hd2 hy]
    change (-κ)⁻¹ • (ρ y • (-κ • (‖x - y‖ ^ (-(d : ℝ)) • (x - y)))) = _
    rw [smul_smul, smul_smul, smul_smul]; congr 1; field_simp [neg_ne_zero.mpr hκ]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, h_fderiv_conv v, real_inner_smul_left, real_inner_comm v _,
    ← innerSL_apply_apply ℝ v, ← (innerSL ℝ v).integral_comp_comm hint_vec]
  simp only [innerSL_apply_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae_ne] with y hy
  rw [← inner_gradient_left, gradient_newtonianKernel_eq hd0 hd2 hy]
  change ⟪-κ • (‖x - y‖ ^ (-(d : ℝ)) • (x - y)), v⟫_ℝ * ρ y =
    -κ * ⟪v, (‖x - y‖ ^ (-(d : ℝ)) * ρ y) • (x - y)⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (x - y) v]; ring

/-- Gradient of the 2D Newtonian potential `planarPotential2D ρ` for compactly supported $C^1$
densities:
$\nabla (\mathrm{planarPotential2D}\, \rho)(x) =
  -(2\pi)^{-1} \int_{\mathbb{R}^2} (\|x - y\|^{-2} \rho(y)) (x - y)\, dy$. -/
theorem gradient_planarPotential2D {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (planarPotential2D ρ) x =
      -(2 * Real.pi)⁻¹ •
        ∫ y : EuclideanSpace ℝ (Fin 2), ((‖x - y‖ ^ 2)⁻¹ * ρ y) • (x - y) := by
  let g : ℂ → ℝ := ρ ∘ equivFin2Complex.symm
  have hg : ContDiff ℝ 1 g := hρ.comp equivFin2Complex.symm.contDiff
  have hgc : HasCompactSupport g := hc.comp_homeomorph equivFin2Complex.symm.toHomeomorph
  have hae_ne : ∀ᵐ z : ℂ ∂volume, equivFin2Complex x - z ≠ 0 := ae_sub_ne_zero (equivFin2Complex x)
  have hint_c : Integrable (fun z : ℂ ↦
      ((‖equivFin2Complex x - z‖ ^ 2)⁻¹ * g z) • (equivFin2Complex x - z)) volume := by
    have hfd_int :=
      locallyIntegrable_fderiv_planarNewtonianKernel.integrable_smul_left_of_hasCompactSupport
        (hg.continuous.comp (continuous_const.sub continuous_id))
        (hgc.comp_homeomorph (Homeomorph.subLeft (equivFin2Complex x)))
    let T := (toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hgrad_int : Integrable (fun u : ℂ ↦
        g (equivFin2Complex x - u) • ∇ planarNewtonianKernel u) volume := by
      simpa [T, gradient, map_smul] using T.integrable_comp hfd_int
    have h := hgrad_int.comp_sub_left (equivFin2Complex x)
    simp only [sub_sub_cancel] at h
    refine (h.smul (-2 * Real.pi)).congr ?_
    filter_upwards [hae_ne] with z hz
    have hto : toDual ℝ ℂ
        ((-(2 * Real.pi)⁻¹ * (‖equivFin2Complex x - z‖ ^ 2)⁻¹) • (equivFin2Complex x - z)) =
        (-(2 * Real.pi)⁻¹ * (‖equivFin2Complex x - z‖ ^ 2)⁻¹) •
          innerSL ℝ (equivFin2Complex x - z) := by
      ext w; simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]
    have hgz := (hasGradientAt_iff_hasFDerivAt.mpr
      (hto ▸ hasFDerivAt_planarNewtonianKernel hz)).gradient
    dsimp only [Pi.smul_apply]
    rw [hgz, smul_smul, smul_smul]; congr 1; field_simp [Real.pi_pos.ne']
  have hint_vec : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((‖x - y‖ ^ 2)⁻¹ * ρ y) • (x - y)) volume := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((‖x - y‖ ^ 2)⁻¹ * ρ y) • (x - y)) =
        fun y ↦ equivFin2Complex.symm (((‖equivFin2Complex x - equivFin2Complex y‖ ^ 2)⁻¹ *
          g (equivFin2Complex y)) • (equivFin2Complex x - equivFin2Complex y)) := by
      funext y; dsimp only [g, Function.comp_def]
      rw [← map_sub equivFin2Complex, equivFin2Complex.norm_map,
        equivFin2Complex.symm_apply_apply, map_smul, equivFin2Complex.symm_apply_apply]
    rw [heq]
    exact equivFin2Complex.symm.toContinuousLinearMap.integrable_comp
      ((equivFin2Complex.measurePreserving.integrable_comp_emb
        equivFin2Complex.toMeasurableEquiv.measurableEmbedding).mpr hint_c)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hpot_eq : planarPotential2D ρ = (planarNewtonianKernel ⋆ g) ∘ equivFin2Complex :=
    funext fun y ↦ planarPotential2D_def ρ y
  rw [inner_gradient_left, real_inner_smul_left, real_inner_comm v _,
    ← innerSL_apply_apply ℝ v, ← (innerSL ℝ v).integral_comp_comm hint_vec]
  simp only [innerSL_apply_apply]
  rw [← integral_const_mul]
  have hfd_comp : fderiv ℝ (planarPotential2D ρ) x v =
      fderiv ℝ (planarNewtonianKernel ⋆ g) (equivFin2Complex x) (equivFin2Complex v) := by
    rw [hpot_eq]
    exact (((contDiff_planarNewtonianKernel_convolution hg hgc).differentiable one_ne_zero
      (equivFin2Complex x)).hasFDerivAt.comp x
      equivFin2Complex.toContinuousLinearMap.hasFDerivAt).fderiv ▸ rfl
  rw [hfd_comp, hgc.fderiv_planarNewtonianKernel_convolution_apply hg,
    ← integral_sub_left_eq_self _ volume (equivFin2Complex x),
    ← equivFin2Complex.measurePreserving.integral_comp' (f := equivFin2Complex.toMeasurableEquiv)
      (fun z : ℂ ↦ fderiv ℝ planarNewtonianKernel (equivFin2Complex x - z)
        (equivFin2Complex v) * g (equivFin2Complex x - (equivFin2Complex x - z)))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hy_eq : equivFin2Complex.toMeasurableEquiv y = equivFin2Complex y := rfl
  dsimp only
  rw [hy_eq, sub_sub_cancel, fderiv_planarNewtonianKernel_apply, ← map_sub equivFin2Complex,
    equivFin2Complex.norm_map, equivFin2Complex.inner_map_map, real_inner_smul_right,
    real_inner_comm (x - y) v]
  simp only [g, Function.comp_def, equivFin2Complex.symm_apply_apply]; ring

/-! ### Empirical Particle Drift and Center-of-Mass Conservation -/

/-- Chemotactic drift of the $p$-th particle in the $P$-particle elliptic interacting SDE system:
$-\chi \frac{M}{P} \sum_{q \neq p} \frac{\Gamma(d/2)}{2\pi^{d/2}}
  \frac{X^p - X^q}{\|X^p - X^q\|^d}$. -/
def ellipticParticleDrift (d P : ℕ) (χ M : ℝ)
    (X : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) : EuclideanSpace ℝ (Fin d) :=
  -(χ * (M / (P : ℝ))) • ∑ q ∈ Finset.univ.erase p,
    (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
      ‖X p - X q‖ ^ (-(d : ℝ))) • (X p - X q)

/-- Defining formula for `ellipticParticleDrift`. -/
@[simp, grind =]
theorem ellipticParticleDrift_def (d P : ℕ) (χ M : ℝ)
    (X : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) :
    ellipticParticleDrift d P χ M X p =
      -(χ * (M / (P : ℝ))) • ∑ q ∈ Finset.univ.erase p,
        (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
          ‖X p - X q‖ ^ (-(d : ℝ))) • (X p - X q) := by rw [ellipticParticleDrift]

/-- Pairwise skew-symmetry implies zero net chemotactic drift across all $P$ particles:
$\sum_{p = 1}^P \mathrm{ellipticParticleDrift}(X)_p = 0$. -/
theorem sum_ellipticParticleDrift_eq_zero (d P : ℕ) (χ M : ℝ)
    (X : Fin P → EuclideanSpace ℝ (Fin d)) :
    ∑ p : Fin P, ellipticParticleDrift d P χ M X p = 0 := by
  simp_rw [ellipticParticleDrift_def, ← Finset.smul_sum]
  let K : Fin P → Fin P → EuclideanSpace ℝ (Fin d) := fun p q ↦
    (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
      ‖X p - X q‖ ^ (-(d : ℝ))) • (X p - X q)
  suffices h : (∑ p : Fin P, ∑ q ∈ Finset.univ.erase p, K p q) = 0 by
    dsimp only [K] at h; rw [h, smul_zero]
  have herase : ∀ p : Fin P, ∑ q ∈ Finset.univ.erase p, K p q = ∑ q : Fin P, K p q := fun p ↦ by
    have hadd := Finset.add_sum_erase Finset.univ (fun q ↦ K p q) (Finset.mem_univ p)
    rwa [show K p p = 0 by dsimp only [K]; rw [sub_self, smul_zero], zero_add] at hadd
  simp_rw [herase]
  set S : EuclideanSpace ℝ (Fin d) := ∑ p : Fin P, ∑ q : Fin P, K p q
  have hswap : S = -S := by
    calc S = ∑ p : Fin P, ∑ q : Fin P, K q p := Finset.sum_comm
      _ = ∑ p : Fin P, -∑ q : Fin P, K p q := Finset.sum_congr rfl fun p _ ↦ by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ by
            dsimp only [K]; rw [norm_sub_rev (X q) (X p), ← neg_sub (X p) (X q), smul_neg]
      _ = -S := by rw [Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hswap]; exact add_neg_cancel S
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-! ### Parabolic Duhamel Representation and Compiled-Source Discrepancies -/

section ParabolicDuhamel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Parabolic Duhamel representation of the chemical concentration solving
$\varepsilon \partial_t c = \Delta c - k^2 c + \rho$ with initial data $c_0$ and relaxation
timescale $\varepsilon > 0$. -/
def parabolicConcentrationDuhamel (ε k : ℝ) (c₀ : E → ℝ) (ρ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  Real.exp (-(k ^ 2 / ε) * t) *
    (TauCeti.heatCauchyPotential c₀ (t / ε) x +
      TauCeti.heatDuhamelPotential (fun σ y ↦ Real.exp (k ^ 2 * σ) * ρ (ε * σ) y) (t / ε) x)

/-- Defining formula for `parabolicConcentrationDuhamel`. -/
@[simp, grind =]
theorem parabolicConcentrationDuhamel_def (ε k : ℝ) (c₀ : E → ℝ) (ρ : ℝ → E → ℝ)
    (t : ℝ) (x : E) :
    parabolicConcentrationDuhamel ε k c₀ ρ t x =
      Real.exp (-(k ^ 2 / ε) * t) *
        (TauCeti.heatCauchyPotential c₀ (t / ε) x +
          TauCeti.heatDuhamelPotential (fun σ y ↦ Real.exp (k ^ 2 * σ) * ρ (ε * σ) y)
            (t / ε) x) := by rw [parabolicConcentrationDuhamel]

/-- For $\varepsilon > 0$, bounded $C^2$ initial data $c_0$ with bounded first and second
derivatives, and a jointly measurable, bounded, spatially $\alpha$-Hölder source $\rho$
($0 < \alpha < 2$), `parabolicConcentrationDuhamel ε k c₀ ρ` is spatially $C^2$ and solves
$\varepsilon \partial_t c = \Delta c - k^2 c + \rho$ on $(0, T) \times E$. -/
theorem hasDerivAt_parabolicConcentrationDuhamel {ε k T M₀ M₁ M₂ M : ℝ} {H α : ℝ≥0}
    {c₀ : E → ℝ} {ρ : ℝ → E → ℝ} (hε : 0 < ε) (hc₀ : ContDiff ℝ 2 c₀)
    (hc₀_0 : ∀ y, ‖c₀ y‖ ≤ M₀) (hc₀_1 : ∀ y, ‖fderiv ℝ c₀ y‖ ≤ M₁)
    (hc₀_2 : ∀ y, ‖fderiv ℝ (fderiv ℝ c₀) y‖ ≤ M₂)
    (hρ_meas : StronglyMeasurable (Function.uncurry ρ))
    (hρ_bdd : ∀ s ∈ Ioo 0 T, ∀ y, ‖ρ s y‖ ≤ M)
    (hρ_hol : ∀ s ∈ Ioo 0 T, HolderWith H α (ρ s)) (hα₀ : 0 < α) (hα₂ : α < 2)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x : E} (hρ_cont : ContinuousAt (fun s ↦ ρ s x) t) :
    ContDiff ℝ 2 (parabolicConcentrationDuhamel ε k c₀ ρ t) ∧
      ∃ c' : ℝ, HasDerivAt (fun s ↦ parabolicConcentrationDuhamel ε k c₀ ρ s x) c' t ∧
        ε * c' = Δ (parabolicConcentrationDuhamel ε k c₀ ρ t) x -
          k ^ 2 * parabolicConcentrationDuhamel ε k c₀ ρ t x + ρ t x := by
  set τ := t / ε
  have hτ_pos : 0 < τ := div_pos ht.1 hε
  have hτ_lt : τ < T / ε := div_lt_div_of_pos_right ht.2 hε
  let g_src : ℝ → E → ℝ := fun σ y ↦ Real.exp (k ^ 2 * σ) * ρ (ε * σ) y
  have hg_meas : StronglyMeasurable (Function.uncurry g_src) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
      (hρ_meas.comp_measurable ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  set C_exp : ℝ := Real.exp (k ^ 2 * (T / ε))
  have hC_nn : 0 ≤ C_exp := (Real.exp_pos _).le
  have hg_bdd : ∀ᵐ σ ∂volume.restrict (Ioo 0 (T / ε)), ∀ᵐ y, ‖g_src σ y‖ ≤ C_exp * max M 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have hεσ : ε * σ ∈ Ioo 0 T := ⟨mul_pos hε hσ.1, (lt_div_iff₀' hε).mp hσ.2⟩
    exact ae_of_all _ fun y ↦ by
      dsimp only [g_src]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ.2.le (sq_nonneg k)))
        ((hρ_bdd (ε * σ) hεσ y).trans (le_max_left M 0)) (norm_nonneg _) hC_nn
  set C_nn : ℝ≥0 := ⟨C_exp, hC_nn⟩
  have hg_hol : ∀ᵐ σ ∂volume.restrict (Ioo 0 (T / ε)), HolderWith (C_nn * H) α (g_src σ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ y₁ y₂
    have hεσ : ε * σ ∈ Ioo 0 T := ⟨mul_pos hε hσ.1, (lt_div_iff₀' hε).mp hσ.2⟩
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ.2.le (sq_nonneg k))
    dsimp only [g_src]
    rw [edist_dist, dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← dist_eq_norm, ENNReal.ofReal_mul (Real.exp_pos _).le, ← edist_dist, ENNReal.coe_mul,
      mul_assoc]
    refine mul_le_mul ?_ (hρ_hol (ε * σ) hεσ y₁ y₂) zero_le zero_le
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hexp
  have hu_cd : ContDiff ℝ 2 (heatCauchyPotential c₀ τ) := by
    rw [heatCauchyPotential_eq_convolution_fun c₀ hτ_pos]
    exact (contDiff_heatKernel_convolution hτ_pos (ae_of_all _ hc₀_0)).of_le (by simp)
  have hw_cd : ContDiff ℝ 2 (heatDuhamelPotential g_src τ) :=
    contDiff_heatDuhamelPotential_of_holderWith hg_meas
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ_lt.le) hg_bdd)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ_lt.le) hg_hol) hα₀ hτ_pos
  have hc_fun : parabolicConcentrationDuhamel ε k c₀ ρ t = fun y ↦ Real.exp (-(k ^ 2 / ε) * t) *
      (heatCauchyPotential c₀ τ y + heatDuhamelPotential g_src τ y) :=
    funext fun y ↦ parabolicConcentrationDuhamel_def ε k c₀ ρ t y
  have hΔc : Δ (parabolicConcentrationDuhamel ε k c₀ ρ t) x = Real.exp (-(k ^ 2 / ε) * t) *
      (Δ (heatCauchyPotential c₀ τ) x + Δ (heatDuhamelPotential g_src τ) x) := by
    rw [hc_fun]
    change Δ (Real.exp (-(k ^ 2 / ε) * t) •
      fun y ↦ heatCauchyPotential c₀ τ y + heatDuhamelPotential g_src τ y) x = _
    rw [laplacian_smul _ (hu_cd.add hw_cd).contDiffAt]
    congr 1; exact hu_cd.contDiffAt.laplacian_add hw_cd.contDiffAt
  have hd_u : HasDerivAt (fun s ↦ heatCauchyPotential c₀ (s / ε) x)
      (Δ (heatCauchyPotential c₀ τ) x * ε⁻¹) t := by
    have h1 := hasDerivAt_heatCauchyPotential hc₀ hc₀_0 hc₀_1 hc₀_2 hτ_pos x
    rw [← laplacian_heatCauchyPotential hc₀ hc₀_1 hc₀_2 τ] at h1
    simpa [Function.comp_def, div_eq_mul_inv] using h1.comp t ((hasDerivAt_id t).div_const ε)
  have hg_cont : ContinuousAt (fun σ ↦ g_src σ x) τ := by
    have heq : ε * τ = t := mul_div_cancel₀ t hε.ne'
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      (ContinuousAt.comp (heq ▸ hρ_cont) (continuous_const.mul continuous_id).continuousAt)
  have hd_w : HasDerivAt (fun s ↦ heatDuhamelPotential g_src (s / ε) x)
      ((Δ (heatDuhamelPotential g_src τ) x + g_src τ x) * ε⁻¹) t := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (hasDerivAt_heatDuhamelPotential hg_meas hg_bdd hg_hol hα₀ hα₂ ⟨hτ_pos, hτ_lt⟩
        hg_cont).comp t ((hasDerivAt_id t).div_const ε)
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (-(k ^ 2 / ε) * s))
      (-(k ^ 2 / ε) * Real.exp (-(k ^ 2 / ε) * t)) t :=
    ((hasDerivAt_id t).const_mul (-(k ^ 2 / ε))).exp.congr_deriv (by simp only [id_eq]; ring)
  have hd_total := (hd_exp.mul (hd_u.add hd_w)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (parabolicConcentrationDuhamel_def ε k c₀ ρ s x).symm)
  refine ⟨hc_fun ▸ contDiff_const.mul (hu_cd.add hw_cd), _, hd_total, ?_⟩
  have hg_val : Real.exp (-(k ^ 2 / ε) * t) * g_src τ x = ρ t x := by
    dsimp only [g_src, τ]
    rw [mul_div_cancel₀ t hε.ne', ← mul_assoc, ← Real.exp_add,
      show -(k ^ 2 / ε) * t + k ^ 2 * (t / ε) = 0 by ring, Real.exp_zero, one_mul]
  rw [hΔc, parabolicConcentrationDuhamel_def, ← hg_val]
  change ε * (-(k ^ 2 / ε) * Real.exp (-(k ^ 2 / ε) * t) *
      (heatCauchyPotential c₀ τ x + heatDuhamelPotential g_src τ x) +
    Real.exp (-(k ^ 2 / ε) * t) * (Δ (heatCauchyPotential c₀ τ) x * ε⁻¹ +
      (Δ (heatDuhamelPotential g_src τ) x + g_src τ x) * ε⁻¹)) = _
  field_simp [hε.ne']; ring

/-- Counterexample showing that omitting the timescale parameter $\varepsilon$ (setting
$\varepsilon = 1$ inside `parabolicConcentrationDuhamel`) fails the relaxed parabolic equation
$\varepsilon \partial_t c = \Delta c - k^2 c + \rho$ when $\varepsilon = 2, k = 1, \rho = 0,
c_0 \equiv 1$, whereas `parabolicConcentrationDuhamel 2 1` satisfies it. -/
theorem parabolic_duhamel_eps_erratum (t : ℝ) (x : E) :
    (¬ ∃ c' : ℝ,
      HasDerivAt (fun s ↦ parabolicConcentrationDuhamel 1 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) s x)
        c' t ∧
      (2 : ℝ) * c' =
        Δ (parabolicConcentrationDuhamel 1 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) t) x -
          (1 : ℝ) ^ 2 * parabolicConcentrationDuhamel 1 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) t x + 0) ∧
    (∃ c' : ℝ,
      HasDerivAt (fun s ↦ parabolicConcentrationDuhamel 2 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) s x)
        c' t ∧
      (2 : ℝ) * c' =
        Δ (parabolicConcentrationDuhamel 2 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) t) x -
          (1 : ℝ) ^ 2 * parabolicConcentrationDuhamel 2 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) t x +
          0) := by
  have hval : ∀ (ε s : ℝ) (y : E),
      parabolicConcentrationDuhamel ε 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) s y =
        Real.exp (-(1 / ε) * s) := fun ε s y ↦ by
    have hcauchy : heatCauchyPotential (fun _ : E ↦ (1 : ℝ)) (s / ε) y = 1 := by
      rw [heatCauchyPotential_def]; simp [integral_heatKernel zero_lt_one]
    have hduhamel : heatDuhamelPotential (fun σ (_ : E) ↦ Real.exp (1 ^ 2 * σ) * (0 : ℝ))
        (s / ε) y = 0 := by
      rw [heatDuhamelPotential_def]
      simp_rw [show ∀ σ : ℝ, (heatKernel (s / ε - σ) ⋆
          fun _ : E ↦ Real.exp (1 ^ 2 * σ) * (0 : ℝ)) y = 0 from fun σ ↦ by
        simp [MeasureTheory.convolution_def]]
      exact intervalIntegral.integral_zero
    rw [parabolicConcentrationDuhamel_def, hcauchy, hduhamel, one_pow, add_zero, mul_one]
  constructor
  · rintro ⟨c', hdc, heq⟩
    rw [show (fun s ↦ parabolicConcentrationDuhamel 1 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) s x) =
        fun s ↦ Real.exp (-s) from funext fun s ↦ by simpa using hval 1 s x] at hdc
    have hc'_eq : c' = -Real.exp (-t) :=
      hdc.unique ((hasDerivAt_id t).neg.exp.congr_deriv (by simp))
    rw [show parabolicConcentrationDuhamel 1 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) t =
        fun _ : E ↦ Real.exp (-t) from funext fun y ↦ by simpa using hval 1 t y,
      laplacian_const, Pi.zero_apply] at heq
    linarith [Real.exp_pos (-t)]
  · refine ⟨-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t), ?_, ?_⟩
    · rw [show (fun s ↦ parabolicConcentrationDuhamel 2 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) s x) =
        fun s ↦ Real.exp (-(1 / 2 : ℝ) * s) from funext fun s ↦ hval 2 s x]
      exact ((hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))).exp.congr_deriv
        (by simp only [id_eq]; ring)
    · rw [show parabolicConcentrationDuhamel 2 1 (fun _ : E ↦ 1) (fun _ _ ↦ 0) t =
        fun _ : E ↦ Real.exp (-(1 / 2 : ℝ) * t) from funext fun y ↦ hval 2 t y,
        laplacian_const, Pi.zero_apply]; ring

end ParabolicDuhamel

/-- Spatial gradient of the translated heat kernel $z \mapsto G_\tau(z - y)$ for $\tau > 0$:
$\nabla_x G_\tau(x - y) = -(2\tau)^{-1} G_\tau(x - y) (x - y)$. -/
theorem gradient_heatKernel_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    ∇ (fun z : E ↦ heatKernel τ (z - y)) x = -(2 * τ)⁻¹ • (heatKernel τ (x - y) • (x - y)) := by
  set c₀ : ℝ := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let φ : ℝ → ℝ := fun r ↦ c₀ * Real.exp (-r / (4 * τ))
  have hcomp : (fun z : E ↦ heatKernel τ (z - y)) = φ ∘ fun z : E ↦ ‖z - y‖ ^ 2 :=
    funext fun z ↦ by dsimp only [φ, c₀, Function.comp_def]; rw [heatKernel_apply]
  have hdφ : HasDerivAt φ (-(4 * τ)⁻¹ * heatKernel τ (x - y)) (‖x - y‖ ^ 2) := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -r / (4 * τ)) (-(4 * τ)⁻¹) (‖x - y‖ ^ 2) := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id (‖x - y‖ ^ 2)).neg.div_const (4 * τ)
    refine (hlin.exp.const_mul c₀).congr_deriv ?_
    rw [heatKernel_apply]; dsimp only [c₀]; ring
  have hgrad := HasDerivAt.comp_hasGradientAt (g := fun z : E ↦ ‖z - y‖ ^ 2) hdφ
    (TauCeti.hasGradientAt_norm_sq_sub y x)
  conv_lhs => rw [hcomp]
  rw [hgrad.gradient, smul_smul, neg_smul, smul_smul, ← neg_smul]
  congr 1
  field_simp [hτ.ne']
  ring

/-- Without the off-diagonal Gaussian factor $\exp(-r^2 / (4(t - s)))$, the singular memory kernel
$(4\pi (t - s))^{-d/2} (t - s)^{-1}$ is not interval-integrable on $[0, t]$ for any $d \ge 1$ and
$t > 0$. -/
theorem ips_sde_full_missing_gaussian_not_integrable {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    ¬ IntervalIntegrable (fun s ↦ (4 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) * (t - s)⁻¹)
      volume 0 t := by
  intro hint
  have hshift : IntervalIntegrable (fun u ↦ (4 * Real.pi * u) ^ (-(d : ℝ) / 2) * u⁻¹)
      volume 0 t := by simpa [sub_sub_cancel] using (hint.comp_sub_left t).symm
  have h_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hshift
  have h_pow : IntegrableOn (fun u ↦ u ^ (-(d : ℝ) / 2 - 1)) (Ioo 0 t) volume := by
    refine Integrable.congr (h_ioo.const_mul ((4 * Real.pi) ^ ((d : ℝ) / 2))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h4pi : 0 < 4 * Real.pi := by positivity
    rw [Real.mul_rpow h4pi.le hu.1.le, ← Real.rpow_neg_one u,
      show (-(d : ℝ) / 2 : ℝ) = -((d : ℝ) / 2) by ring,
      mul_assoc ((4 * Real.pi) ^ (-((d : ℝ) / 2))), ← mul_assoc ((4 * Real.pi) ^ ((d : ℝ) / 2)),
      ← Real.rpow_add h4pi, add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_add hu.1]
    ring_nf
  have hexp := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp h_pow
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- Restoring the Gaussian factor $\exp(-r^2 / (4(t - s)))$ for any nonzero separation $r \neq 0$
produces a continuous, interval-integrable memory kernel on $[0, t]$. -/
theorem ips_sde_full_gaussian_integrable (d : ℕ) {t r : ℝ} (ht : 0 < t) (hr : r ≠ 0) :
    ContinuousOn
      (fun s ↦ (4 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) * (t - s)⁻¹ *
        Real.exp (-r ^ 2 / (4 * (t - s)))) (Icc 0 t) ∧
    IntervalIntegrable
      (fun s ↦ (4 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) * (t - s)⁻¹ *
        Real.exp (-r ^ 2 / (4 * (t - s)))) volume 0 t := by
  let K : ℝ → ℝ := fun s ↦
    (4 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) * (t - s)⁻¹ * Real.exp (-r ^ 2 / (4 * (t - s)))
  have hKt : K t = 0 := by simp [K]
  have hcont : ContinuousOn K (Icc 0 t) := fun s hs ↦ by
    rcases hs.2.lt_or_eq with hlt | h_eq
    · have hpos : 0 < t - s := sub_pos.mpr hlt
      have h4pi : 4 * Real.pi * (t - s) ≠ 0 := by positivity
      have h4 : 4 * (t - s) ≠ 0 := by positivity
      exact ((((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).rpow_const
        (Or.inl h4pi)).mul ((continuousAt_const.sub continuousAt_id).inv₀ hpos.ne')).mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) h4))).continuousWithinAt
    · rw [h_eq, ContinuousWithinAt, hKt]
      set c := r ^ 2 / 4
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have h4pi_pos : 0 < 4 * Real.pi := by positivity
      have hsub : Tendsto (fun u : ℝ ↦ t - u) (𝓝[<] t) (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Continuous.tendsto (f := fun u : ℝ ↦ t - u)
          (continuous_const.sub continuous_id) t).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ hu ↦ sub_pos.mpr hu⟩
      have hdecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2 + 1) 1
        zero_lt_one).comp ((tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hc_pos)
      have hlt_lim : Tendsto K (𝓝[<] t) (𝓝 0) := by
        rw [← mul_zero ((4 * Real.pi) ^ (-(d : ℝ) / 2) * c ^ (-((d : ℝ) / 2 + 1)))]
        refine (hdecay.const_mul _).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu'
        have hu : 0 < t - u := sub_pos.mpr hu'
        dsimp only [Function.comp_def, K]
        have hexp_arg : -1 * (c * (t - u)⁻¹) = -r ^ 2 / (4 * (t - u)) := by
          dsimp only [c]; field_simp [hu.ne']
        have hrpow_u : c ^ (-((d : ℝ) / 2 + 1)) * (c * (t - u)⁻¹) ^ ((d : ℝ) / 2 + 1) =
            (t - u) ^ (-(d : ℝ) / 2) * (t - u)⁻¹ := by
          rw [Real.mul_rpow hc_pos.le (inv_nonneg.mpr hu.le), ← mul_assoc, ← Real.rpow_add hc_pos,
            neg_add_cancel, Real.rpow_zero, one_mul, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le,
            show -((d : ℝ) / 2 + 1) = -(d : ℝ) / 2 + (-1 : ℝ) by ring, Real.rpow_add hu,
            Real.rpow_neg_one]
        rw [hexp_arg, mul_assoc ((4 * Real.pi) ^ (-(d : ℝ) / 2)), ← mul_assoc (c ^ _), hrpow_u,
          Real.mul_rpow h4pi_pos.le hu.le]; ring
      have hsub_filter : 𝓝[Icc 0 t] t ≤ 𝓝[<] t ⊔ pure t := by
        rw [← nhdsWithin_singleton, ← nhdsWithin_union]
        exact nhdsWithin_mono t fun _ hu' ↦ hu'.2.lt_or_eq
      exact (hlt_lim.sup (hKt ▸ tendsto_pure_nhds K t)).mono_left hsub_filter
  exact ⟨hcont, hcont.intervalIntegrable_of_Icc ht.le⟩

end Lagrangian

/-! ### Total Chemical Concentration ODE and Closed-Form Ground Truth -/

section TotalConcentration

/-- Total chemical concentration $c_{\mathbf{0}}(t) = \int_E c(t, x)\, dx$. -/
def totalConcentration {E : Type*} [MeasureSpace E] (c : ℝ → E → ℝ) (t : ℝ) : ℝ := ∫ x : E, c t x

/-- Defining formula for `totalConcentration`. -/
@[simp, grind =]
theorem totalConcentration_def {E : Type*} [MeasureSpace E] (c : ℝ → E → ℝ) (t : ℝ) :
    totalConcentration c t = ∫ x : E, c t x := by rw [totalConcentration]

private lemma integral_laplacian_eq_zero_of_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hgrad : Integrable (∇ u) volume)
    (hΔ : Integrable (Δ u) volume) : ∫ x : E, Δ u x = 0 := by
  have heq : pointwiseDiv (∇ u) = Δ u :=
    funext fun x ↦ pointwiseDiv_gradient_eq_laplacian hu.contDiffAt
  rw [← heq]
  exact integral_pointwiseDiv_eq_zero_of_integrable (hu.gradient_right (m := 1) le_rfl) hgrad
    (heq.symm ▸ hΔ)

/-- Integrating $\varepsilon \partial_t c = \Delta c - k^2 c + \rho$ over $E$ yields the whole-space
total concentration ODE $\varepsilon \frac{d}{dt} c_{\mathbf{0}}(t) = -k^2 c_{\mathbf{0}}(t) + M_0$
for classical Keller-Segel solutions with integrable fields, gradient, and Laplacian. -/
theorem hasDerivAt_totalConcentration_of_kellerSegel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I : Set ℝ} {μ χ ε k M₀ : ℝ} {ρ c : ℝ → E → ℝ} {t₀ δ : ℝ} {bound : E → ℝ}
    (hε : ε ≠ 0) (hδ : 0 < δ) (hsub : Metric.ball t₀ δ ⊆ I)
    (hKS : IsClassicalKellerSegelOn I Set.univ μ χ ε k ρ c)
    (hC2 : ∀ t ∈ Metric.ball t₀ δ, ContDiff ℝ 2 (ρ t) ∧ ContDiff ℝ 2 (c t))
    (hρ_int : Integrable (ρ t₀) volume) (hc_int : Integrable (c t₀) volume)
    (hgrad_int : Integrable (∇ (c t₀)) volume) (hΔ_int : Integrable (Δ (c t₀)) volume)
    (hbound_int : Integrable bound volume)
    (hbound : ∀ t ∈ Metric.ball t₀ δ, ∀ x : E, ‖Δ (c t) x - k ^ 2 * c t x + ρ t x‖ ≤ bound x)
    (hM₀ : ∫ x : E, ρ t₀ x = M₀) :
    HasDerivAt (totalConcentration c) ((-k ^ 2 * totalConcentration c t₀ + M₀) / ε) t₀ ∧
      ε * deriv (totalConcentration c) t₀ = -k ^ 2 * totalConcentration c t₀ + M₀ := by
  have hmem : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
  have ht₀ : t₀ ∈ Metric.ball t₀ δ := Metric.mem_ball_self hδ
  let F' : ℝ → E → ℝ := fun t x ↦ (Δ (c t) x - k ^ 2 * c t x + ρ t x) / ε
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (c t) volume :=
    Filter.Eventually.mono hmem fun t ht ↦ (hC2 t ht).2.continuous.aestronglyMeasurable
  have hF'_cont : Continuous (F' t₀) :=
    (((hC2 t₀ ht₀).2.continuous_laplacian.sub
      (continuous_const.mul (hC2 t₀ ht₀).2.continuous)).add
      (hC2 t₀ ht₀).1.continuous).div_const ε
  have hb_eps : Integrable (fun x : E ↦ bound x / |ε|) volume := hbound_int.div_const |ε|
  have h_le : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ δ, ‖F' t x‖ ≤ bound x / |ε| :=
    ae_of_all _ fun x t ht ↦ by
      dsimp only [F']
      rw [norm_div, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (hbound t ht x) (abs_nonneg ε)
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (fun s ↦ c s x) (F' t x) t :=
    ae_of_all _ fun x t ht ↦ by
      obtain ⟨_, _, _, c', hdc, heqc⟩ :=
        (isClassicalKellerSegelOn_def _ _ _ _ _ _ _ _).mp hKS t (hsub ht) x (mem_univ x)
      have hc'_eq : c' = F' t x := eq_div_of_mul_eq hε (by linarith)
      exact hc'_eq ▸ hdc
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem hF_meas hc_int
    hF'_cont.aestronglyMeasurable h_le hb_eps h_diff).2
  have hint_eval : ∫ x : E, F' t₀ x = (-k ^ 2 * totalConcentration c t₀ + M₀) / ε := by
    have h1 : Integrable (fun x : E ↦ Δ (c t₀) x - k ^ 2 * c t₀ x) volume :=
      hΔ_int.sub (hc_int.const_mul (k ^ 2))
    dsimp only [F']; simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add h1 hρ_int, integral_sub hΔ_int (hc_int.const_mul (k ^ 2)),
      integral_laplacian_eq_zero_of_integrable (hC2 t₀ ht₀).2 hgrad_int hΔ_int,
      integral_const_mul, hM₀, totalConcentration_def]; ring
  have hd : HasDerivAt (totalConcentration c)
      ((-k ^ 2 * totalConcentration c t₀ + M₀) / ε) t₀ := by
    rw [hint_eval] at hres; simpa [funext (totalConcentration_def c)] using hres
  exact ⟨hd, by rw [hd.deriv, mul_div_cancel₀ _ hε]⟩

private lemma totalConcentration_eq_groundTruth_of_ode {E : Type*} [MeasureSpace E]
    {ε k M₀ t : ℝ} (hε : ε ≠ 0) (hk : k ≠ 0) (ht : 0 ≤ t) {c : ℝ → E → ℝ}
    (hode : ∀ s ∈ Icc 0 t, ∃ d : ℝ, HasDerivAt (totalConcentration c) d s ∧
      ε * d = -k ^ 2 * totalConcentration c s + M₀) :
    totalConcentration c t =
      (totalConcentration c 0 - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) + M₀ / k ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp ((k ^ 2 / ε) * s) * (totalConcentration c s - M₀ / k ^ 2)
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hg_deriv : ∀ s ∈ uIcc 0 t, HasDerivAt g 0 s := fun s hs ↦ by
    obtain ⟨d, hd, heq⟩ := hode s (uIcc_of_le ht ▸ hs)
    have hexp : HasDerivAt (fun u ↦ Real.exp ((k ^ 2 / ε) * u))
        ((k ^ 2 / ε) * Real.exp ((k ^ 2 / ε) * s)) s :=
      ((hasDerivAt_id s).const_mul (k ^ 2 / ε)).exp.congr_deriv (by simp only [id_eq]; ring)
    refine (hexp.mul (hd.sub_const (M₀ / k ^ 2))).congr_deriv ?_
    have hd_eq : d = (-k ^ 2 * totalConcentration c s + M₀) / ε :=
      eq_div_of_mul_eq hε (by linarith)
    rw [hd_eq]; field_simp [hε, hk2]; ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hI
  have hgt : g t = g 0 := sub_eq_zero.mp hI.symm
  dsimp only [g] at hgt; rw [mul_zero, Real.exp_zero, one_mul] at hgt
  have hmul := congrArg (· * Real.exp (-(k ^ 2 / ε) * t)) hgt
  change Real.exp ((k ^ 2 / ε) * t) * (totalConcentration c t - M₀ / k ^ 2) *
      Real.exp (-(k ^ 2 / ε) * t) =
    (totalConcentration c 0 - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) at hmul
  rw [mul_right_comm, ← Real.exp_add, show (k ^ 2 / ε) * t + -(k ^ 2 / ε) * t = 0 by ring,
    Real.exp_zero, one_mul] at hmul
  linarith

/-- End-to-end closed-form exponential ground truth for the total chemical concentration of a
whole-space classical Keller-Segel solution on `[0, t]` ($\varepsilon \neq 0, k \neq 0$):
combining whole-space mass conservation $\int_E \rho(s, x)\, dx = \int_E \rho(0, x)\, dx$ with
spatial integration of the concentration PDE yields
$c_{\mathbf{0}}(t) = (c_{\mathbf{0}}(0) - \frac{M_0}{k^2}) e^{-(k^2 / \varepsilon) t} +
\frac{M_0}{k^2}$, where $M_0 = \int_E \rho(0, x)\, dx$. -/
theorem totalConcentration_eq_groundTruth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I : Set ℝ} {μ χ ε k t : ℝ} {ρ c : ℝ → E → ℝ}
    (hε : ε ≠ 0) (hk : k ≠ 0) (ht : 0 ≤ t)
    (hKS : IsClassicalKellerSegelOn I Set.univ μ χ ε k ρ c)
    (hloc : ∀ s ∈ Icc 0 t, ∃ (δ : ℝ) (bound_ρ bound_c : E → ℝ), 0 < δ ∧ Metric.ball s δ ⊆ I ∧
      (∀ u ∈ Metric.ball s δ, ContDiff ℝ 2 (ρ u) ∧ ContDiff ℝ 2 (c u)) ∧
      Integrable (ρ s) volume ∧ Integrable (ksFlux μ χ (ρ s) (c s)) volume ∧
      Integrable (c s) volume ∧ Integrable (∇ (c s)) volume ∧ Integrable (Δ (c s)) volume ∧
      Integrable bound_ρ volume ∧ Integrable bound_c volume ∧
      (∀ u ∈ Metric.ball s δ, ∀ x : E,
        ‖pointwiseDiv (ksFlux μ χ (ρ u) (c u)) x‖ ≤ bound_ρ x) ∧
      (∀ u ∈ Metric.ball s δ, ∀ x : E,
        ‖Δ (c u) x - k ^ 2 * c u x + ρ u x‖ ≤ bound_c x)) :
    totalConcentration c t =
      (totalConcentration c 0 - (∫ x : E, ρ 0 x) / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) +
        (∫ x : E, ρ 0 x) / k ^ 2 := by
  set M₀ : ℝ := ∫ x : E, ρ 0 x
  have hmass : ∀ s ∈ Icc 0 t, ∫ x : E, ρ s x = M₀ := fun s hs ↦ by
    refine integral_density_eq_const hs.1 hKS fun u hu ↦ ?_
    obtain ⟨δ, bound_ρ, _, hδ, hsub, hC2, hρ_int, hflux_int, _, _, _, hbρ_int, _, hbρ, _⟩ :=
      hloc u ⟨hu.1, hu.2.trans hs.2⟩
    exact ⟨δ, bound_ρ, hδ, hsub, hC2, hρ_int, hflux_int, hbρ_int, hbρ⟩
  refine totalConcentration_eq_groundTruth_of_ode hε hk ht fun s hs ↦ ?_
  obtain ⟨δ, _, bound_c, hδ, hsub, hC2, hρ_int, _, hc_int, hgrad_int, hΔ_int, _, hbc_int, _,
    hbc⟩ := hloc s hs
  obtain ⟨hd, _⟩ := hasDerivAt_totalConcentration_of_kellerSegel hε hδ hsub hKS hC2 hρ_int hc_int
    hgrad_int hΔ_int hbc_int hbc (hmass s hs)
  exact ⟨_, hd, mul_div_cancel₀ _ hε⟩

/-- Non-vacuity witness on $(0, \infty) \times \mathbb{R}^3$: for any $\varepsilon > 0$,
$k \neq 0$, $M_0 > 0$, $\alpha_0 \in \mathbb{R}$, $t_0 > 0$, and $t \ge 0$, the time-shifted
strictly positive coupled Gaussian heat solution $(\rho(t_0 + \cdot), c(t_0 + \cdot))$ has
strictly positive initial mass $M_0$ and satisfies all whole-space PDE hypotheses, the total
concentration ODE on $[0, t]$, and the closed-form exponential ground-truth formula. -/
theorem totalConcentration_coupled_heat_witness {ε k M₀ α₀ t₀ t : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    (hM₀ : 0 < M₀) (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    let ρ_s : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun s ↦ coupledHeatDensity ε M₀ (t₀ + s)
    let c_s : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun s ↦ coupledHeatConc ε k M₀ α₀ (t₀ + s)
    IsClassicalKellerSegelOn (Ioi (-t₀)) Set.univ ε⁻¹ 0 ε k ρ_s c_s ∧
    (∫ x : EuclideanSpace ℝ (Fin 3), ρ_s 0 x) = M₀ ∧
    (∀ s ∈ Icc 0 t, ε * deriv (totalConcentration c_s) s =
      -k ^ 2 * totalConcentration c_s s + M₀) ∧
    totalConcentration (coupledHeatConc (E := EuclideanSpace ℝ (Fin 3)) ε k M₀ α₀) (t₀ + t) =
      (totalConcentration (coupledHeatConc (E := EuclideanSpace ℝ (Fin 3)) ε k M₀ α₀) t₀ -
        M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) + M₀ / k ^ 2 := by
  dsimp only
  let ρ_s : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s ↦ coupledHeatDensity ε M₀ (t₀ + s)
  let c_s : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s ↦ coupledHeatConc ε k M₀ α₀ (t₀ + s)
  obtain ⟨hKS_base, hpos_mass, _⟩ :=
    isClassicalKellerSegelOn_coupled_heat_positive (E := EuclideanSpace ℝ (Fin 3)) hε hk hM₀ α₀
  have hKS : IsClassicalKellerSegelOn (Ioi (-t₀)) Set.univ ε⁻¹ 0 ε k ρ_s c_s := by
    rw [isClassicalKellerSegelOn_def] at hKS_base ⊢
    intro s hs x hx
    have hs_pos : t₀ + s ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hs])
    obtain ⟨hρ_cd, hc_cd, hdρ, c', hdc, heqc⟩ := hKS_base (t₀ + s) hs_pos x hx
    have hshift : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    exact ⟨hρ_cd, hc_cd, (hdρ.comp s hshift).congr_deriv (mul_one _), c',
      (hdc.comp s hshift).congr_deriv (mul_one _), heqc⟩
  have hloc_base := coupledHeat_local_bounds (E := EuclideanSpace ℝ (Fin 3)) (k := k) (α₀ := α₀)
    hε hM₀ ht₀ (le_add_of_nonneg_right ht : t₀ ≤ t₀ + t)
  have hloc : ∀ s ∈ Icc 0 t, ∃ (δ : ℝ) (bound_ρ bound_c : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < δ ∧ Metric.ball s δ ⊆ Ioi (-t₀) ∧
      (∀ u ∈ Metric.ball s δ, ContDiff ℝ 2 (ρ_s u) ∧ ContDiff ℝ 2 (c_s u)) ∧
      Integrable (ρ_s s) volume ∧ Integrable (ksFlux ε⁻¹ 0 (ρ_s s) (c_s s)) volume ∧
      Integrable (c_s s) volume ∧ Integrable (∇ (c_s s)) volume ∧ Integrable (Δ (c_s s)) volume ∧
      Integrable bound_ρ volume ∧ Integrable bound_c volume ∧
      (∀ u ∈ Metric.ball s δ, ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖pointwiseDiv (ksFlux ε⁻¹ 0 (ρ_s u) (c_s u)) x‖ ≤ bound_ρ x) ∧
      (∀ u ∈ Metric.ball s δ, ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖Δ (c_s u) x - k ^ 2 * c_s u x + ρ_s u x‖ ≤ bound_c x) := fun s hs ↦ by
    have hts : t₀ + s ∈ Icc t₀ (t₀ + t) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨δ, bound_ρ, bound_c, hδ, hsub, hC2, hρ_i, hfl_i, hc_i, hgr_i, hΔ_i, hbρ_i, hbc_i,
      hbρ, hbc⟩ := hloc_base (t₀ + s) hts
    have hball : ∀ u ∈ Metric.ball s δ, t₀ + u ∈ Metric.ball (t₀ + s) δ := fun u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
      simpa [add_sub_add_left_eq_sub] using hu
    have hsub_s : Metric.ball s δ ⊆ Ioi (-t₀) := fun u hu ↦ by
      have hp : 0 < t₀ + u := hsub (hball u hu)
      exact mem_Ioi.mpr (by linarith)
    exact ⟨δ, bound_ρ, bound_c, hδ, hsub_s, fun u hu ↦ hC2 (t₀ + u) (hball u hu), hρ_i, hfl_i,
      hc_i, hgr_i, hΔ_i, hbρ_i, hbc_i, fun u hu x ↦ hbρ (t₀ + u) (hball u hu) x,
      fun u hu x ↦ hbc (t₀ + u) (hball u hu) x⟩
  have hM0_eq : (∫ x : EuclideanSpace ℝ (Fin 3), ρ_s 0 x) = M₀ := by
    dsimp only [ρ_s]; rw [add_zero]; exact (hpos_mass t₀ ht₀).2.2
  have hode : ∀ s ∈ Icc 0 t,
      ε * deriv (totalConcentration c_s) s = -k ^ 2 * totalConcentration c_s s + M₀ := fun s hs ↦ by
    have hms : (∫ x : EuclideanSpace ℝ (Fin 3), ρ_s s x) = M₀ :=
      (hpos_mass (t₀ + s) (by linarith [hs.1])).2.2
    obtain ⟨δ, _, bound_c, hδ, hsub, hC2, hρ_i, _, hc_i, hgr_i, hΔ_i, _, hbc_i, _, hbc⟩ :=
      hloc s hs
    exact (hasDerivAt_totalConcentration_of_kellerSegel hε.ne' hδ hsub hKS hC2 hρ_i hc_i hgr_i
      hΔ_i hbc_i hbc hms).2
  have hgt := totalConcentration_eq_groundTruth hε.ne' hk ht hKS hloc
  rw [hM0_eq] at hgt
  have htc_t : totalConcentration c_s t =
      totalConcentration (coupledHeatConc (E := EuclideanSpace ℝ (Fin 3)) ε k M₀ α₀) (t₀ + t) := by
    simp [totalConcentration_def, c_s]
  have htc_0 : totalConcentration c_s 0 =
      totalConcentration (coupledHeatConc (E := EuclideanSpace ℝ (Fin 3)) ε k M₀ α₀) t₀ := by
    simp [totalConcentration_def, c_s]
  rw [htc_t, htc_0] at hgt
  exact ⟨hKS, hM0_eq, hode, hgt⟩

end TotalConcentration

end Papers.arxiv_2309_13554
