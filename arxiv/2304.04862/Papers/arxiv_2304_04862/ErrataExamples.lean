/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazio Pinti, Assad A. Oberai, "A few-shot
   graph Laplacian-based approach for improving the accuracy of low-fidelity data",
   arXiv:2304.04862 (v1), https://arxiv.org/abs/2304.04862. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04862.Defs
public import Papers.arxiv_2304_04862.Gradient
public import Papers.arxiv_2304_04862.Hessian
public import Papers.arxiv_2304_04862.CanonicalCluster

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Appendix C Errata and Intended-Domain Witness

Explicit counterexamples refuting the three asymptotic/algebraic slips in Appendix C
(`appx_canonical`) of Pinti and Oberai (`arXiv:2304.04862v1`), together with a non-degenerate
4-vertex unit-square intended-domain witness satisfying all spectral, gradient, and Hessian
positive-definiteness hypotheses simultaneously under standard Lean axioms.

## Main declarations

- Concrete $M = 2$ cluster counterexample (`NBar = 2`, `M = 2`, `D = 1`): `twoClusterUBar`,
  `twoClusterDelta`, `twoClusterUHigh`, `twoClusterAssign`,
  `norm_clusterBias_twoClusterDelta_zero`, `norm_clusterBias_twoClusterDelta_one`,
  `canonicalResidualSumSq_twoClusterDelta`.
- Disproof 1 (eq. (37), line 686): `stationaryWeightWitness`, `stationaryWeightWitness_pos`,
  `deriv_canonicalObj_stationaryWeightWitness`, `eq37_lhs_stationaryWeightWitness_ne_zero`.
- Disproof 2 (line 693): `not_tendsto_spectralRegLoss_alphaChoice_zero`,
  `not_spectralRegLoss_alphaChoice_isBigO_sq_log_sq`.
- Disproof 3 (eq. (39), line 707): `not_gamma_alphaChoice_div_sqrt_sub_one_isBigO_id`,
  `not_biFidelityPoint_sub_alphaChoice_isLittleO_id`.
- Non-degenerate intended-domain witness (`NBar = 4`, `N = 2`, `K = 2`, `D = 2`): `squareUBar`,
  `squareUHigh`, `squareAdj`, `squareLap`, `squarePhi`, `squareLam`,
  `square_spectral_orthonormal`, `square_regLoss_eq_spectralRegLoss`,
  `square_hasFDerivAt_totalObjective`, `minResidualHessEig_square_ge`,
  `square_hessianMatrix_posDef`.

## Source correspondence (`templateArxiv.tex`, `arXiv:2304.04862v1`)

- Section 3 (lines 152--213) and Appendix B (`appx_hessian`, lines 573--615): intended-domain
  witness `squareUBar`, `squareUHigh`, `squareAdj`, `squareLap`, `squarePhi`, `squareLam`, and
  `square_hessianMatrix_posDef`.
- Appendix C (`appx_canonical`, lines 684--709):
  1. Eq. (37) (lines 685--687) omits a factor of $\gamma$: at `stationaryWeightWitness` and
     $\alpha = 1$, `deriv (canonicalObj 2 4 stationaryWeightWitness) 1 = 0` holds while the
     unfactored expression $2\gamma_2(1)((2-1)\gamma_2(1)-1)C_{\mathrm{sum}} + \omega/2$ is
     nonzero.
  2. Line 693 asserts $\mathsf{J}_{\mathrm{reg}}(\alpha(\omega)) = O(\omega^2 \ln^2 \omega) \to 0$
     as $\omega \to 0^+$; in fact $\mathsf{J}_{\mathrm{reg}}^{\mathrm{spec}}(\alpha(\omega)) =
     (\ln\omega)^2/(16M) \to +\infty$, refuting both the limit $0$ and the
     $O(\omega^2 \ln^2 \omega)$ bound.
  3. Eq. (39) (lines 706--708) writes $\|\bm{w}^i - \bm{u}^i\| = \|\bm{b}^{C(i)}\|\omega^{1/2}(1 +
     O(\omega))$; for $M \ge 2$, $\gamma_M(\alpha(\omega))/\omega^{1/2} - 1 =
     \Theta(\omega^{1/2})$ is not $O(\omega)$, and on `twoClusterUBar`/`twoClusterDelta` the
     additive remainder is $\Theta(\omega)$, not $o(\omega)$.
-/

public section

namespace Papers.arxiv_2304_04862

open Filter
open scoped Topology

private lemma norm_toLp_fin1 (a : ℝ) : ‖WithLp.toLp 2 (![a] : Fin 1 → ℝ)‖ = |a| := by
  have hsq : ‖WithLp.toLp 2 (![a] : Fin 1 → ℝ)‖ ^ 2 = |a| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg a)).mp hsq

private lemma tendsto_rpow_half_nhdsGT_zero :
    Tendsto (fun ω : ℝ ↦ ω ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [← Real.sqrt_sq (Real.rpow_nonneg hω.le (1 / 2 : ℝ)), ← Real.rpow_natCast,
    ← Real.rpow_mul hω.le]; norm_num

/-! ### 1. Concrete M = 2 Rigid-Translation Cluster Setup -/

/-- Two-cluster low-fidelity point cloud in $\mathbb{R}^1$ with points $0$ and $10$. -/
def twoClusterUBar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![10]]
/-- Definitional expansion of `twoClusterUBar`. -/
lemma twoClusterUBar_def :
    twoClusterUBar = ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![10]] := by rw [twoClusterUBar]
/-- Pointwise evaluation of `twoClusterUBar`. -/
@[simp, grind =] lemma twoClusterUBar_apply (i : Fin 2) :
    twoClusterUBar i = (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![10]] :
      Fin 2 → EuclideanSpace ℝ (Fin 1)) i := by rw [twoClusterUBar]

/-- Cluster rigid translations $\bm{\delta}^0 = (0)$ and $\bm{\delta}^1 = (2)$ in
$\mathbb{R}^1$. -/
def twoClusterDelta : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
/-- Definitional expansion of `twoClusterDelta`. -/
lemma twoClusterDelta_def :
    twoClusterDelta = ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] := by rw [twoClusterDelta]
/-- Pointwise evaluation of `twoClusterDelta`. -/
@[simp, grind =] lemma twoClusterDelta_apply (i : Fin 2) :
    twoClusterDelta i = (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] :
      Fin 2 → EuclideanSpace ℝ (Fin 1)) i := by rw [twoClusterDelta]

/-- High-fidelity anchor points $\bm{u}^0 = (0)$ and $\bm{u}^1 = (12)$ in $\mathbb{R}^1$. -/
def twoClusterUHigh : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![12]]
/-- Definitional expansion of `twoClusterUHigh`. -/
lemma twoClusterUHigh_def :
    twoClusterUHigh = ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![12]] := by rw [twoClusterUHigh]
/-- Pointwise evaluation of `twoClusterUHigh`. -/
@[simp, grind =] lemma twoClusterUHigh_apply (i : Fin 2) :
    twoClusterUHigh i = (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![12]] :
      Fin 2 → EuclideanSpace ℝ (Fin 1)) i := by rw [twoClusterUHigh]

/-- Cluster assignment $C = \mathrm{id} : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$. -/
def twoClusterAssign : Fin 2 → Fin 2 := id
/-- Definitional expansion of `twoClusterAssign`. -/
lemma twoClusterAssign_def : twoClusterAssign = id := by rw [twoClusterAssign]
/-- Pointwise evaluation of `twoClusterAssign`. -/
@[simp, grind =] lemma twoClusterAssign_apply (i : Fin 2) : twoClusterAssign i = i := by
  rw [twoClusterAssign_def, id_eq]

/-- High-fidelity points equal low-fidelity points plus cluster translations. -/
theorem twoClusterUHigh_eq_add_delta (i : Fin 2) :
    twoClusterUHigh i = twoClusterUBar (Fin.castLE le_rfl i) +
      twoClusterDelta (twoClusterAssign (Fin.castLE le_rfl i)) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp; norm_num

/-- Explicit cluster bias vector $\bm{b}^0 = (2)$ and $\bm{b}^1 = (-2)$ for clusters $0, 1$. -/
theorem clusterBias_twoClusterDelta_zero :
    clusterBias twoClusterDelta 0 = WithLp.toLp 2 ![2] := by
  ext j; fin_cases j; simp [clusterBias_apply]
/-- Explicit cluster bias vector $\bm{b}^1 = (-2)$ for cluster $1$. -/
theorem clusterBias_twoClusterDelta_one :
    clusterBias twoClusterDelta 1 = WithLp.toLp 2 ![-2] := by
  ext j; fin_cases j; simp [clusterBias_apply]; norm_num

/-- Norm $\|\bm{b}^0\|_2 = 2$. -/
theorem norm_clusterBias_twoClusterDelta_zero : ‖clusterBias twoClusterDelta 0‖ = 2 := by
  rw [clusterBias_twoClusterDelta_zero, norm_toLp_fin1]; norm_num
/-- Norm $\|\bm{b}^1\|_2 = 2$. -/
theorem norm_clusterBias_twoClusterDelta_one : ‖clusterBias twoClusterDelta 1‖ = 2 := by
  rw [clusterBias_twoClusterDelta_one, norm_toLp_fin1]; norm_num

/-- Normalized average squared bias norm $C_{\mathrm{sum}}(\bm{\delta}) = 4$. -/
theorem canonicalResidualSumSq_twoClusterDelta : canonicalResidualSumSq twoClusterDelta = 4 := by
  rw [canonicalResidualSumSq_def, Fin.sum_univ_two,
    norm_clusterBias_twoClusterDelta_zero, norm_clusterBias_twoClusterDelta_one]; norm_num

/-! ### 2. Disproof 1: Stationary-Point Equation (Eq. (37), Lines 685--687) -/

/-- Regularization weight $\omega = 16 \gamma_2(1)^2 (1 - \gamma_2(1))$ making $\alpha = 1$ an
exact stationary point of `canonicalObj 2 4 ω`. -/
noncomputable def stationaryWeightWitness : ℝ := 16 * (gamma 2 1) ^ 2 * (1 - gamma 2 1)
/-- Definitional expansion of `stationaryWeightWitness`. -/
lemma stationaryWeightWitness_def :
    stationaryWeightWitness = 16 * (gamma 2 1) ^ 2 * (1 - gamma 2 1) := by
  rw [stationaryWeightWitness]

/-- The witness weight `stationaryWeightWitness` is strictly positive. -/
theorem stationaryWeightWitness_pos : 0 < stationaryWeightWitness := by
  rw [stationaryWeightWitness_def]
  have hpos : 0 < gamma 2 1 := gamma_pos (by norm_num) 1
  have hsub : 0 < 1 - gamma 2 1 := sub_pos.mpr (gamma_lt_one (by norm_num) 1)
  positivity

/-- At `stationaryWeightWitness`, $\alpha = 1$ is an exact stationary point of
`canonicalObj 2 (canonicalResidualSumSq twoClusterDelta) stationaryWeightWitness`. -/
theorem deriv_canonicalObj_stationaryWeightWitness :
    deriv (canonicalObj 2 (canonicalResidualSumSq twoClusterDelta) stationaryWeightWitness) 1 =
      0 := by
  rw [deriv_canonicalObj_eq_zero_iff (by norm_num),
    canonicalResidualSumSq_twoClusterDelta, stationaryWeightWitness_def]; ring

/-- The unfactored equation printed in Appendix C, eq. (37) (lines 685--687), which drops one
factor of $\gamma$, fails at this exact stationary point. -/
theorem eq37_lhs_stationaryWeightWitness_ne_zero :
    2 * gamma 2 1 * (((2 : ℝ) - 1) * gamma 2 1 - 1) * canonicalResidualSumSq twoClusterDelta +
      stationaryWeightWitness * (1 / (2 : ℝ)) ≠ 0 := by
  rw [canonicalResidualSumSq_twoClusterDelta, stationaryWeightWitness_def]
  have hpos : 0 < gamma 2 1 := gamma_pos (by norm_num) 1
  have hsub : 0 < 1 - gamma 2 1 := sub_pos.mpr (gamma_lt_one (by norm_num) 1)
  have hfac : 2 * gamma 2 1 * (((2 : ℝ) - 1) * gamma 2 1 - 1) * 4 +
      16 * (gamma 2 1) ^ 2 * (1 - gamma 2 1) * (1 / (2 : ℝ)) =
    -(8 * gamma 2 1 * (1 - gamma 2 1) ^ 2) := by ring
  rw [hfac]; exact neg_ne_zero.mpr (by positivity)

/-- Compatibility alias for `eq37_lhs_stationaryWeightWitness_ne_zero` (Appendix C, eq. (37)). -/
theorem eq39_lhs_stationaryWeightWitness_ne_zero :
    2 * gamma 2 1 * (((2 : ℝ) - 1) * gamma 2 1 - 1) * canonicalResidualSumSq twoClusterDelta +
      stationaryWeightWitness * (1 / (2 : ℝ)) ≠ 0 :=
  eq37_lhs_stationaryWeightWitness_ne_zero

/-! ### 3. Disproof 2: Unweighted Regularization Asymptotics (Line 693) -/

/-- Refutation of the line 693 claim that $\mathsf{J}_{\mathrm{reg}}(\alpha(\omega)) \to 0$ as
$\omega \to 0^+$. -/
theorem not_tendsto_spectralRegLoss_alphaChoice_zero {M : ℕ} [NeZero M] (τ : ℝ) :
    ¬ Tendsto
      (fun ω ↦ spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) (alphaChoice ω)))
      (𝓝[>] 0) (𝓝 0) := fun hzero ↦
  not_tendsto_nhds_of_tendsto_atTop (tendsto_spectralRegLoss_alphaChoice_atTop (M := M) τ) 0 hzero

/-- Refutation of the line 693 claim that
$\mathsf{J}_{\mathrm{reg}}(\alpha(\omega)) = O(\omega^2 (\ln \omega)^2)$ as $\omega \to 0^+$. -/
theorem not_spectralRegLoss_alphaChoice_isBigO_sq_log_sq {M : ℕ} [NeZero M] (τ : ℝ) :
    ¬ (fun ω ↦ spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) (alphaChoice ω)))
      =O[𝓝[>] 0] (fun ω ↦ ω ^ 2 * (Real.log ω) ^ 2) := by
  intro hO
  have hlog : Tendsto (fun ω : ℝ ↦ ω ^ 2 * (Real.log ω) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (by simpa using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).pow 2 :
      Tendsto (fun ω : ℝ ↦ (Real.log ω * ω ^ (1 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0)).congr
      fun ω ↦ by rw [Real.rpow_one]; ring
  exact not_tendsto_spectralRegLoss_alphaChoice_zero (M := M) τ (hO.trans_tendsto hlog)

/-! ### 4. Disproof 3: Relative Asymptotic Rate in Eq. (39) (Lines 706--708) -/

/-- For $M \ge 2$, $\gamma_M(\alpha(\omega)) / \omega^{1/2} - 1$ is not $O(\omega)$ as
$\omega \to 0^+$ (refuting the $1 + O(\omega)$ relative error in eq. (39), lines 706--708). -/
theorem not_gamma_alphaChoice_div_sqrt_sub_one_isBigO_id {M : ℕ} (hM : 2 ≤ M) :
    ¬ (fun ω : ℝ ↦ gamma M (alphaChoice ω) / ω ^ (1 / 2 : ℝ) - 1) =O[𝓝[>] 0] id := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound
  have hMpos : (0 : ℝ) < (M : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < M))
  have hle : ∀ᶠ ω : ℝ in 𝓝[>] 0,
      ((M : ℝ) - 1) ≤ C * ω ^ (1 / 2 : ℝ) * (1 + ((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ)) := by
    filter_upwards [hC, self_mem_nhdsWithin] with ω hωC (hω : 0 < ω)
    have hrpos : 0 < ω ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hω _
    have hden : 0 < 1 + ((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ) := by positivity
    have hsub : gamma M (alphaChoice ω) / ω ^ (1 / 2 : ℝ) - 1 =
        -(((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ)) / (1 + ((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ)) := by
      rw [gamma_alphaChoice M hω]; field_simp [hrpos.ne', hden.ne']; ring
    rw [hsub, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hMpos.le hrpos.le),
      abs_of_nonneg hden.le, id_eq, Real.norm_of_nonneg hω.le] at hωC
    have hmul := (div_le_iff₀ hden).mp hωC
    have hsq : ω = ω ^ (1 / 2 : ℝ) * ω ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hω]; norm_num
    have hcw : C * ω = C * (ω ^ (1 / 2 : ℝ) * ω ^ (1 / 2 : ℝ)) := by rw [← hsq]
    exact le_of_mul_le_mul_left (by nlinarith) hrpos
  have hrhs : Tendsto (fun ω : ℝ ↦ C * ω ^ (1 / 2 : ℝ) * (1 + ((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_half_nhdsGT_zero.const_mul C).mul
      (tendsto_const_nhds.add (tendsto_rpow_half_nhdsGT_zero.const_mul ((M : ℝ) - 1)))
  obtain ⟨ω, h1, h2⟩ := (hle.and (hrhs.eventually (gt_mem_nhds hMpos))).exists; linarith

/-- On `twoClusterUBar`/`twoClusterDelta`, the additive remainder
$\|\bm{w}^0(\alpha(\omega)) - \bm{u}^0\| - \|\bm{b}^0\| \omega^{1/2}$ is not $o(\omega)$ as
$\omega \to 0^+$ (refuting eq. (39), lines 706--708). -/
theorem not_biFidelityPoint_sub_alphaChoice_isLittleO_id :
    ¬ (fun ω ↦
        ‖biFidelityPoint twoClusterUBar twoClusterUHigh le_rfl
            (clusterEigenfun twoClusterAssign) (diagonalAlpha (alphaChoice ω)) 0 -
          (twoClusterUBar 0 + twoClusterDelta 0)‖ -
        ‖clusterBias twoClusterDelta 0‖ * ω ^ (1 / 2 : ℝ)) =o[𝓝[>] 0] id := by
  intro ho; have hbound := ho.def (by norm_num : (0 : ℝ) < 1 / 2)
  have hr1 : ∀ᶠ ω : ℝ in 𝓝[>] 0, ω ^ (1 / 2 : ℝ) < 1 :=
    tendsto_rpow_half_nhdsGT_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨ω, ⟨hωC, hrlt⟩, hω : 0 < ω⟩ := ((hbound.and hr1).and self_mem_nhdsWithin).exists
  have hres0 :
      biFidelityPoint twoClusterUBar twoClusterUHigh le_rfl (clusterEigenfun twoClusterAssign)
          (diagonalAlpha (alphaChoice ω)) 0 - (twoClusterUBar 0 + twoClusterDelta 0) =
        gamma 2 (alphaChoice ω) • clusterBias twoClusterDelta 0 := by
    simpa using biFidelityPoint_sub_high_cluster le_rfl twoClusterUBar twoClusterUHigh
      twoClusterAssign twoClusterDelta twoClusterAssign_apply twoClusterUHigh_eq_add_delta
      (alphaChoice ω) 0
  rw [hres0, norm_smul] at hωC; simp only [Real.norm_eq_abs] at hωC
  rw [abs_of_nonneg (gamma_pos (by norm_num) _).le, norm_clusterBias_twoClusterDelta_zero,
    gamma_alphaChoice 2 hω] at hωC
  have hrpos : 0 < ω ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hω _
  have hden : 0 < 1 + ((2 : ℝ) - 1) * ω ^ (1 / 2 : ℝ) := by positivity
  have hsq : ω ^ (1 / 2 : ℝ) * ω ^ (1 / 2 : ℝ) = ω := by rw [← Real.rpow_add hω]; norm_num
  have hsub : ω ^ (1 / 2 : ℝ) / (1 + ((2 : ℝ) - 1) * ω ^ (1 / 2 : ℝ)) * 2 -
      2 * ω ^ (1 / 2 : ℝ) = -(2 * ω) / (1 + ((2 : ℝ) - 1) * ω ^ (1 / 2 : ℝ)) := by
    field_simp [hden.ne']; nlinarith [hsq]
  simp only [Nat.cast_ofNat] at hωC
  rw [hsub, abs_div, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg hden.le, id_eq, abs_of_nonneg hω.le] at hωC
  have hmul := (div_le_iff₀ hden).mp hωC; nlinarith

/-! ### 5. Non-Degenerate Intended-Domain Witness (`NBar = 4`, `N = 2`, `K = 2`, `D = 2`) -/

/-- Unit-square low-fidelity point cloud in $\mathbb{R}^2$:
$\bar{\bm{u}}^0 = (0,0)$, $\bar{\bm{u}}^1 = (1,0)$, $\bar{\bm{u}}^2 = (0,1)$,
$\bar{\bm{u}}^3 = (1,1)$. -/
def squareUBar : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
/-- Definitional expansion of `squareUBar`. -/
lemma squareUBar_def : squareUBar = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] := by rw [squareUBar]
/-- Pointwise evaluation of `squareUBar`. -/
@[simp, grind =] lemma squareUBar_apply (i : Fin 4) : squareUBar i = (![WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] :
    Fin 4 → EuclideanSpace ℝ (Fin 2)) i := by rw [squareUBar]

/-- Non-zero high-fidelity anchor values $\bm{u}^0 = (0, 1)$ and $\bm{u}^1 = (1, -1)$ in
$\mathbb{R}^2$. -/
def squareUHigh : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, -1]]
/-- Definitional expansion of `squareUHigh`. -/
lemma squareUHigh_def :
    squareUHigh = ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, -1]] := by rw [squareUHigh]
/-- Pointwise evaluation of `squareUHigh`. -/
@[simp, grind =] lemma squareUHigh_apply (j : Fin 2) : squareUHigh j = (![WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![1, -1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) j := by rw [squareUHigh]
/-- Gaussian adjacency matrix $\bm{W}$ ($\sigma = 1$) on `squareUBar`. -/
noncomputable def squareAdj : Matrix (Fin 4) (Fin 4) ℝ := gaussianAdjacencyMatrix 1 squareUBar
/-- Definitional expansion of `squareAdj`. -/
lemma squareAdj_def : squareAdj = gaussianAdjacencyMatrix 1 squareUBar := by rw [squareAdj]
/-- Entrywise evaluation of `squareAdj`. -/
@[simp, grind =] lemma squareAdj_apply (i j : Fin 4) :
    squareAdj i j = gaussianKernel 1 ‖squareUBar i - squareUBar j‖ := by
  rw [squareAdj_def, gaussianAdjacencyMatrix_apply]
/-- Symmetric normalized graph Laplacian $\bm{L}_{\mathrm{sym}}$ ($p = q = 1/2$) on
`squareAdj`. -/
noncomputable def squareLap : Matrix (Fin 4) (Fin 4) ℝ := symNormalizedGraphLaplacian squareAdj
/-- Definitional expansion of `squareLap`. -/
lemma squareLap_def : squareLap = symNormalizedGraphLaplacian squareAdj := by rw [squareLap]
/-- Orthonormal eigenfunctions $\bm{\phi}^{(0)}, \bm{\phi}^{(1)} \in \mathbb{R}^4$ of
`squareLap`. -/
noncomputable def squarePhi : Fin 2 → Fin 4 → ℝ :=
  ![fun _ ↦ 1 / 2, ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]]
/-- Definitional expansion of `squarePhi`. -/
lemma squarePhi_def :
    squarePhi = ![fun _ ↦ 1 / 2, ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]] := by rw [squarePhi]
/-- Pointwise evaluation of `squarePhi`. -/
@[simp, grind =] lemma squarePhi_apply (m : Fin 2) (i : Fin 4) : squarePhi m i =
    (![fun _ ↦ 1 / 2, ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]] : Fin 2 → Fin 4 → ℝ) m i := by
  rw [squarePhi]
/-- Exact eigenvalues $\lambda_0 = 0$ and
$\lambda_1 = \frac{2 e^{-1} + 2 e^{-2}}{1 + 2 e^{-1} + e^{-2}}$ of `squareLap`. -/
noncomputable def squareLam : Fin 2 → ℝ :=
  ![0, (2 * Real.exp (-1) + 2 * Real.exp (-2)) / (1 + 2 * Real.exp (-1) + Real.exp (-2))]
/-- Definitional expansion of `squareLam`. -/
lemma squareLam_def : squareLam =
    ![0, (2 * Real.exp (-1) + 2 * Real.exp (-2)) / (1 + 2 * Real.exp (-1) + Real.exp (-2))] := by
  rw [squareLam]
/-- Pointwise evaluation of `squareLam`. -/
@[simp, grind =] lemma squareLam_apply (m : Fin 2) : squareLam m =
    (![0, (2 * Real.exp (-1) + 2 * Real.exp (-2)) /
      (1 + 2 * Real.exp (-1) + Real.exp (-2))] : Fin 2 → ℝ) m := by rw [squareLam]
private lemma degreeVec_squareAdj (i : Fin 4) :
    degreeVec squareAdj i = 1 + 2 * Real.exp (-1) + Real.exp (-2) := by
  rw [degreeVec_apply, Fin.sum_univ_four]
  fin_cases i <;> simp only [squareAdj_apply, gaussianKernel_def, squareUBar_apply,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] <;>
    norm_num <;> ring

/-- Symmetry, positive degrees, and positive semidefiniteness for `squareAdj` and `squareLap`. -/
theorem square_graphLaplacian_properties :
    squareAdj.IsSymm ∧ (∀ i : Fin 4, 0 < degreeVec squareAdj i) ∧
      squareLap.IsSymm ∧ squareLap.PosSemidef := by
  have hsymm : squareAdj.IsSymm := by
    rw [squareAdj_def, gaussianAdjacencyMatrix_def]; exact adjacencyMatrix_isSymm _ _
  refine ⟨hsymm, fun i ↦ by rw [degreeVec_squareAdj]; positivity, ?_, ?_⟩
  · rw [squareLap_def, symNormalizedGraphLaplacian_def]
    exact normalizedGraphLaplacian_isSymm hsymm _
  · rw [squareLap_def]
    exact symNormalizedGraphLaplacian_posSemidef
      (fun i j ↦ by rw [squareAdj_def]; exact (gaussianAdjacencyMatrix_pos 1 squareUBar i j).le)
      hsymm

/-- Exact orthonormal eigenbasis verification for `(squareLap, squarePhi, squareLam)`. -/
theorem square_spectral_orthonormal :
    (∀ m : Fin 2, squareLap.mulVec (squarePhi m) = squareLam m • squarePhi m) ∧
      (∀ m₁ m₂ : Fin 2, m₁ ≠ m₂ → squarePhi m₁ ⬝ᵥ squarePhi m₂ = 0) ∧
      (∀ m : Fin 2, squarePhi m ⬝ᵥ squarePhi m = 1) ∧
      (∀ q : Fin 2, 0 ≤ squareLam q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    set d0 : ℝ := 1 + 2 * Real.exp (-1) + Real.exp (-2)
    have hd0 : 0 < d0 := by positivity
    have hquad : ∀ x : ℝ, d0 ^ (-(1 / 2 : ℝ)) * x * d0 ^ (-(1 / 2 : ℝ)) = d0⁻¹ * x := fun x ↦ by
      rw [mul_comm (d0 ^ (-(1 / 2 : ℝ)) * x), ← mul_assoc, ← Real.rpow_add hd0]
      norm_num [Real.rpow_neg_one]
    ext i; rw [squareLap_def, symNormalizedGraphLaplacian_def]
    simp only [Matrix.mulVec, dotProduct, normalizedGraphLaplacian_apply, degreeVec_squareAdj,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    rw [hquad, hquad, hquad, hquad]
    fin_cases m <;> fin_cases i <;> simp only [squarePhi_apply, squareLam_apply, squareAdj_apply,
      gaussianKernel_def, squareUBar_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs] <;>
      norm_num <;> simp only [d0] <;> field_simp [hd0.ne'] <;> ring
  · intro m₁ m₂ hne; fin_cases m₁ <;> fin_cases m₂ <;> simp_all [dotProduct, Fin.sum_univ_four]
  · intro m; fin_cases m <;> simp [dotProduct, Fin.sum_univ_four] <;> norm_num
  · intro q; fin_cases q <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, squareLam_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> positivity

/-- Spectral diagonalization of `regLoss` holds on the unit-square witness. -/
theorem square_regLoss_eq_spectralRegLoss (α : Fin 2 → Fin 2 → ℝ) :
    regLoss squareLap 1 squarePhi α = spectralRegLoss 1 squareLam α :=
  regLoss_eq_spectralRegLoss square_graphLaplacian_properties.2.2.1 one_ne_zero
    square_spectral_orthonormal.1 square_spectral_orthonormal.2.1
    square_spectral_orthonormal.2.2.1 α

/-- Fréchet differentiability of `totalObjective` holds on the unit-square witness at
$\alpha = 0$. -/
theorem square_hasFDerivAt_totalObjective (ω : ℝ) :
    HasFDerivAt (totalObjective squareUBar squareUHigh (by omega) squareLap 1 ω squarePhi)
      (totalObjectiveDerivCLM squareUBar squareUHigh (by omega) 1 ω squareLam squarePhi 0) 0 :=
  hasFDerivAt_totalObjective squareUBar squareUHigh (by omega)
    square_graphLaplacian_properties.2.2.1 one_ne_zero ω
    square_spectral_orthonormal.1 square_spectral_orthonormal.2.1
    square_spectral_orthonormal.2.2.1 0

private lemma abs_eigenvalue_le_sum_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    |hA.eigenvalues k| ≤ ∑ a : ι, ∑ b : ι, |A a b| := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hconj : star U * A * U = Matrix.diagonal hA.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_star_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hcol : ∑ a : ι, (U a k) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, sq] using congrFun (congrFun hstarU k) k
  have hU : ∀ a : ι, |U a k| ≤ 1 := fun a ↦ (sq_le_one_iff_abs_le_one (U a k)).mp
    (hcol ▸ Finset.single_le_sum (fun c _ ↦ sq_nonneg (U c k)) (Finset.mem_univ a))
  have heig : hA.eigenvalues k = ∑ a : ι, ∑ b : ι, U a k * A a b * U b k := by
    have hkk := congrFun (congrFun hconj k) k
    simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.star_apply, star_trivial,
      Finset.sum_mul] at hkk; rw [← hkk, Finset.sum_comm]
  rw [heig]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
  rw [abs_mul, abs_mul]
  calc |U a k| * |A a b| * |U b k| ≤ 1 * |A a b| * 1 := by gcongr <;> exact hU _
    _ = |A a b| := by ring

private lemma abs_squarePhi_le_half (v : Fin 2) (x : Fin 4) : |squarePhi v x| ≤ 1 / 2 := by
  fin_cases v <;> fin_cases x <;> simp [squarePhi_apply]
private lemma influenceFunction_square_zero (j : Fin 2) (x : Fin 4) :
    influenceFunction squarePhi 0 j x = 1 / 2 := by
  rw [influenceFunction_eq_exp_div]; simp [auxFunction_def]
private lemma abs_influenceFunctionDerivCLM_square_zero (j u v : Fin 2) (x : Fin 4) :
    |influenceFunctionDerivCLM squarePhi 0 j x (basisMatrix u v)| ≤ 1 / 8 := by
  rw [influenceFunctionDerivCLM_basisMatrix, influenceFunction_square_zero,
    influenceFunction_square_zero, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hphi := abs_squarePhi_le_half v x
  have hdiff : |(if j = u then (1 : ℝ) else 0) - 1 / 2| = 1 / 2 := by split_ifs <;> norm_num
  rw [hdiff]; linarith
private lemma abs_auxFunction_basisMatrix_square (u v k : Fin 2) (x : Fin 4) :
    |auxFunction squarePhi (basisMatrix u v) k x| ≤ 1 / 2 := by
  rw [auxFunction_def, Fin.sum_univ_two]; simp only [basisMatrix_apply]
  fin_cases u <;> fin_cases v <;> fin_cases k <;> fin_cases x <;> simp
private lemma abs_influenceFunctionHessCLM_square_zero (j p q u v : Fin 2) (x : Fin 4) :
    |influenceFunctionHessCLM squarePhi 0 j x (basisMatrix p q) (basisMatrix u v)| ≤ 1 := by
  rw [influenceFunctionHessCLM_apply]; simp only [influenceFunction_square_zero, Fin.sum_univ_two]
  set d := influenceFunctionDerivCLM squarePhi 0 j x (basisMatrix p q)
  set d0 := influenceFunctionDerivCLM squarePhi 0 0 x (basisMatrix p q)
  set d1 := influenceFunctionDerivCLM squarePhi 0 1 x (basisMatrix p q)
  set a := auxFunction squarePhi (basisMatrix u v) j x
  set a0 := auxFunction squarePhi (basisMatrix u v) 0 x
  set a1 := auxFunction squarePhi (basisMatrix u v) 1 x
  have hd : |d| ≤ 1 / 8 := abs_influenceFunctionDerivCLM_square_zero j p q x
  have hd0 : |d0| ≤ 1 / 8 := abs_influenceFunctionDerivCLM_square_zero 0 p q x
  have hd1 : |d1| ≤ 1 / 8 := abs_influenceFunctionDerivCLM_square_zero 1 p q x
  have ha : |a| ≤ 1 / 2 := abs_auxFunction_basisMatrix_square u v j x
  have ha0 : |a0| ≤ 1 / 2 := abs_auxFunction_basisMatrix_square u v 0 x
  have ha1 : |a1| ≤ 1 / 2 := abs_auxFunction_basisMatrix_square u v 1 x
  have h1 : |a - (1 / 2 * a0 + 1 / 2 * a1)| ≤ 1 := by
    have := abs_sub a (1 / 2 * a0 + 1 / 2 * a1)
    have := abs_add_le (1 / 2 * a0) (1 / 2 * a1)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this; linarith
  have h2 : |d0 * a0 + d1 * a1| ≤ 1 / 8 := by
    have := abs_add_le (d0 * a0) (d1 * a1); rw [abs_mul, abs_mul] at this
    nlinarith [abs_nonneg d0, abs_nonneg d1, abs_nonneg a0, abs_nonneg a1]
  have h3 := abs_sub (d * (a - (1 / 2 * a0 + 1 / 2 * a1))) (1 / 2 * (d0 * a0 + d1 * a1))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
  nlinarith [abs_nonneg d, abs_nonneg (a - (1 / 2 * a0 + 1 / 2 * a1)),
    abs_nonneg (d0 * a0 + d1 * a1)]
private lemma norm_squareUHigh_sub_squareUBar (j : Fin 2) :
    ‖squareUHigh j - squareUBar (Fin.castLE (by omega) j)‖ = 1 := by
  have hsq : ‖squareUHigh j - squareUBar (Fin.castLE (by omega) j)‖ ^ 2 = 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases j <;> simp only [squareUHigh_apply, squareUBar_apply, Fin.sum_univ_two,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs] <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
private lemma norm_residualUnitDir_square_zero_le_one (i : Fin 2) :
    ‖residualUnitDir squareUBar squareUHigh (by omega) squarePhi 0 i‖ ≤ 1 := by
  rw [residualUnitDir_def]; dsimp only; split_ifs with hr
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
private lemma abs_projectedPointHessMatrix_square_zero (i : Fin 2) (a b : Fin 2 × Fin 2) :
    |projectedPointHessMatrix squareUBar squareUHigh (by omega) squarePhi 0 0 i a b| ≤ 2 := by
  rw [projectedPointHessMatrix_apply, projectedPointHessCLM_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hr := norm_residualUnitDir_square_zero_le_one i
  have h0 := abs_influenceFunctionHessCLM_square_zero 0 a.1 a.2 b.1 b.2 (Fin.castLE (by omega) i)
  have h1 := abs_influenceFunctionHessCLM_square_zero 1 a.1 a.2 b.1 b.2 (Fin.castLE (by omega) i)
  have hhess : ‖biFidelityPointHessCLM squareUBar squareUHigh (by omega) squarePhi 0
      (Fin.castLE (by omega) i) (basisMatrix a.1 a.2) (basisMatrix b.1 b.2)‖ ≤ 2 := by
    rw [biFidelityPointHessCLM_apply, Fin.sum_univ_two]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_squareUHigh_sub_squareUBar 0, norm_squareUHigh_sub_squareUBar 1, mul_one, mul_one]
    linarith
  exact (mul_le_mul hr hhess (norm_nonneg _) zero_le_one).trans (by linarith)

/-- Uniform eigenvalue lower bound $\zeta \ge -32$ for the projected residual Hessians on the
unit-square witness at $\alpha = 0$. -/
theorem minResidualHessEig_square_ge :
    -32 ≤ minResidualHessEig squareUBar squareUHigh (by omega) squarePhi 0 := by
  rw [minResidualHessEig_def, Finset.le_inf'_iff]; intro p _
  have habs := abs_eigenvalue_le_sum_abs
    (projectedPointHessMatrix_isHermitian squareUBar squareUHigh (by omega) squarePhi 0 0 p.1) p.2
  have hsum : ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
      |projectedPointHessMatrix squareUBar squareUHigh (by omega) squarePhi 0 0 p.1 a b| ≤ 32 :=
    (Finset.sum_le_sum (g := fun _ : Fin 2 × Fin 2 ↦ (8 : ℝ)) fun a _ ↦
      (Finset.sum_le_sum (g := fun _ : Fin 2 × Fin 2 ↦ (2 : ℝ)) fun b _ ↦
        abs_projectedPointHessMatrix_square_zero p.1 a b).trans (by simp; norm_num)).trans
      (by simp; norm_num)
  linarith [(abs_le.mp habs).1]

private lemma sum_residual_square_zero :
    ∑ i : Fin 2, ‖biFidelityPoint squareUBar squareUHigh (by omega) squarePhi 0
      (Fin.castLE (by omega) i) - squareUHigh i‖ = 2 := by
  rw [Fin.sum_univ_two]
  have hpt : ∀ i : Fin 2,
      biFidelityPoint squareUBar squareUHigh (by omega) squarePhi 0 (Fin.castLE (by omega) i) =
        squareUBar (Fin.castLE (by omega) i) := fun i ↦ by
    rw [biFidelityPoint_def, Fin.sum_univ_two, influenceFunction_square_zero,
      influenceFunction_square_zero]
    ext k; fin_cases i <;> fin_cases k <;> simp
  rw [hpt 0, hpt 1, norm_sub_rev (squareUBar _) (squareUHigh 0),
    norm_sub_rev (squareUBar _) (squareUHigh 1),
    norm_squareUHigh_sub_squareUBar 0, norm_squareUHigh_sub_squareUBar 1]; norm_num

/-- Positive-definiteness of the total Hessian matrix on the non-degenerate unit-square witness at
$\alpha = 0$, $\tau = 1$, and $\omega_0 = 300$ (Property 2). -/
theorem square_hessianMatrix_posDef :
    (hessianMatrix squareUBar squareUHigh (by omega) 1 300 squareLam squarePhi 0).PosDef := by
  refine hessianMatrix_posDef squareUBar squareUHigh (by omega) zero_lt_one (by norm_num)
    square_spectral_orthonormal.2.2.2 squarePhi 0 fun hζ ↦ ?_
  rw [sum_residual_square_zero]
  set ζ := minResidualHessEig squareUBar squareUHigh (by omega) squarePhi 0
  have habs : |ζ| ≤ 32 := abs_le.mpr ⟨minResidualHessEig_square_ge, by linarith⟩
  have hden_pos : 0 < 2 * |ζ| * (2 : ℝ) := by
    have : 0 < |ζ| := abs_pos.mpr hζ.ne; positivity
  refine (le_div_iff₀ hden_pos).mpr ?_; nlinarith

end Papers.arxiv_2304_04862
