module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h,
"Instabilities of explicit finite difference schemes with ghost points on the diffusion equation",
arXiv:2308.04629 (v1), https://arxiv.org/abs/2308.04629v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2308_04629.GhostPointStability

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Zero-Rate Ghost-Point Asymptotics, Spectrum, and Benchmark Thresholds

This module completes Section 2 (`explicit_ghost.tex`, lines 145–150) and formalizes the spectral
and theoretical threshold results of Section 3 (`explicit_ghost.tex`, lines 153–187 and Table 1)
of Fabien Le Floc'h, *"Instabilities of explicit finite difference schemes with ghost points on
the diffusion equation"*, `arXiv:2308.04629v1`.

Building on `ghostZeroRateThreshold`, `ghostRowL1`, and `ghostModifiedMatrix` from
`Papers.arxiv_2308_04629.GhostPointStability`, this module proves:

1. **Zero-rate stability equivalence and full-matrix reduction (`lines 117, 124, 145–149`)**:
   `ghostRowL1_zero_rates_le_one_iff`,
   `one_add_ghostModifiedMatrix_zero_rates_linfty_opNorm_le_one_iff_of_le_midpoint`, and
   `one_add_ghostModifiedMatrix_zero_rates_linfty_opNorm_le_one_iff`.
2. **Asymptotic $\epsilon$ vs. $\epsilon^2$ scaling and midpoint equality (`lines 145–150`)**:
   exact rational reformulation `ghostZeroRateThreshold_eq_eps`, exact remainder
   `ghostZeroRateThreshold_sub_linear_eq`, asymptotic $\mathcal{O}(\epsilon^2)$ bound
   `ghostZeroRateThreshold_sub_linear_isBigO`, unavoidable explicit instability as
   $S_{u - 1} \to L^+$ (`exists_eps_threshold_unstable_for_all_dt`,
   `exists_eps_threshold_linfty_opNorm_gt_one`), comparison with inserting a grid point at $L^+$
   (`insertedPointThreshold`, `insertedPointThreshold_lt_ghostZeroRateThreshold`,
   `tendsto_insertedPointThreshold_div_ghostZeroRateThreshold`), and midpoint equality
   `ghostZeroRateThreshold_midpoint_eq`.
3. **Real spectrum and stiff negative eigenvalue of $I + \tilde{A}$ (`Section 3, line 187`)**:
   the symmetrized interior matrix `ghostInteriorSymMatrix`, `isHermitian_ghostInteriorSymMatrix`,
   eigenvector similarity lifting `mulVec_one_add_ghostModifiedMatrix_of_sym_eigenvector`,
   Rayleigh-quotient eigenvalue upper bound
   `exists_stiff_real_eigenvalue_one_add_ghostModifiedMatrix`, and blow-up
   `exists_eps_stiff_eigenvalue_lt_neg`.
4. **Section 3 theoretical time-step count thresholds (`lines 154–178`, Table 1)**:
   `ghostZeroRateStepCount`, `ghostZeroRateStepCount_eq`, and exact integer ceiling verification
   `section3_table1_theoretical_thresholds` for all seven grid boundaries $S_{\max}$ of Table 1.

## Main declarations

* `ghostRowL1_zero_rates_le_one_iff`,
  `one_add_ghostModifiedMatrix_zero_rates_linfty_opNorm_le_one_iff_of_le_midpoint`,
  `one_add_ghostModifiedMatrix_zero_rates_linfty_opNorm_le_one_iff`.
* `ghostZeroRateThreshold_eq_eps`, `ghostZeroRateThreshold_sub_linear_eq`,
  `ghostZeroRateThreshold_sub_linear_isBigO`,
  `exists_eps_threshold_unstable_for_all_dt`,
  `exists_eps_threshold_linfty_opNorm_gt_one`,
  `insertedPointThreshold`, `insertedPointThreshold_lt_ghostZeroRateThreshold`,
  `tendsto_insertedPointThreshold_div_ghostZeroRateThreshold`,
  `ghostZeroRateThreshold_midpoint_eq`.
* `ghostInteriorSymMatrix`, `isHermitian_ghostInteriorSymMatrix`,
  `mulVec_one_add_ghostModifiedMatrix_of_sym_eigenvector`,
  `exists_stiff_real_eigenvalue_one_add_ghostModifiedMatrix`,
  `exists_eps_stiff_eigenvalue_lt_neg`.
* `ghostZeroRateStepCount`, `ghostZeroRateStepCount_eq`,
  `section3_table1_theoretical_thresholds`.

## Source correspondence

* Section 2, Equation `\label{eqn:explicit_step_rates0}`, $\mathcal{O}(\epsilon^2)$ Taylor
  expansion, inserted-point $\epsilon^2$ comparison, and midpoint evaluation
  (`explicit_ghost.tex`, lines 145–150): `ghostRowL1_zero_rates_le_one_iff`,
  `ghostZeroRateThreshold_eq_eps`, `ghostZeroRateThreshold_sub_linear_isBigO`,
  `exists_eps_threshold_unstable_for_all_dt`, `insertedPointThreshold_lt_ghostZeroRateThreshold`,
  `ghostZeroRateThreshold_midpoint_eq`.
* Section 3, Table `\label{tbl:thresholds}` theoretical step-count thresholds
  (`explicit_ghost.tex`, lines 154–178): `ghostZeroRateStepCount`, `ghostZeroRateStepCount_eq`,
  `section3_table1_theoretical_thresholds`.
* Section 3, large negative eigenvalue of $I + \tilde{A}$ induced by the ghost-point row
  (`explicit_ghost.tex`, line 187): `exists_stiff_real_eigenvalue_one_add_ghostModifiedMatrix`,
  `exists_eps_stiff_eigenvalue_lt_neg`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Matrix Real Set
open scoped Topology Matrix.Norms.Operator

namespace Papers.arxiv_2308_04629

/-! ### 1. Zero-Rate Ghost-Point Stability Equivalence and Full-Matrix Reduction -/

/-- **Exact zero-rate ghost-point stability equivalence (`\label{eqn:explicit_step_rates0}`,
`explicit_ghost.tex`, line 145).** When $r = q = 0$, $\delta t \ge 0$, $\delta S > 0$, $\sigma > 0$,
$S_{u - 1} > 0$, and $S_{u - 1} < L^+ \le S_u$, `ghostRowL1 dt dS 0 0 σ SuPrev Su LPlus ≤ 1`
holds if and only if $\delta t \le \mathrm{ghostZeroRateThreshold}(\delta S, \sigma, S_{u - 1},
S_u, L^+)$. -/
theorem ghostRowL1_zero_rates_le_one_iff {dt dS σ SuPrev Su LPlus : ℝ}
    (hdt : 0 ≤ dt) (hdS : 0 < dS) (hσ : 0 < σ) (hSuPrev : 0 < SuPrev)
    (hgt : SuPrev < LPlus) (hle : LPlus ≤ Su) :
    ghostRowL1 dt dS 0 0 σ SuPrev Su LPlus ≤ 1 ↔
      dt ≤ ghostZeroRateThreshold dS σ SuPrev Su LPlus := by
  have hsub : 0 ≤ explicitSubDiag dt dS 0 0 σ SuPrev := by
    rw [explicitSubDiag_def]
    simp only [sub_self, zero_mul, zero_div, sub_zero]
    positivity
  rw [ghostRowL1_le_one_iff_expanded hsub, ghostZeroRateThreshold_def]
  set α := σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2)
  set γ := (Su - LPlus) / (LPlus - SuPrev)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hγ_nonneg : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hgt).le
  have h3γ_pos : 0 < 3 + γ := by linarith
  have hden_pos : 0 < σ ^ 2 * SuPrev ^ 2 * (3 + γ) := mul_pos (by positivity) h3γ_pos
  have hdt_iff : dt ≤ 4 * dS ^ 2 / (σ ^ 2 * SuPrev ^ 2 * (3 + γ)) ↔
      dt * α * (3 + γ) ≤ 2 := by
    rw [le_div_iff₀ hden_pos]
    dsimp only [α]
    have hdS2 : 0 < dS ^ 2 := sq_pos_of_pos hdS
    constructor <;> intro h
    · have h1 : dt * (σ ^ 2 * SuPrev ^ 2) * (3 + γ) ≤ 4 * dS ^ 2 := by linarith
      have h2 : dt * (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2)) * (3 + γ) =
          (dt * (σ ^ 2 * SuPrev ^ 2) * (3 + γ)) / (2 * dS ^ 2) := by ring
      rw [h2, div_le_iff₀ (by positivity)]
      linarith
    · have h2 : dt * (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2)) * (3 + γ) =
          (dt * (σ ^ 2 * SuPrev ^ 2) * (3 + γ)) / (2 * dS ^ 2) := by ring
      rw [h2, div_le_iff₀ (by positivity)] at h
      linarith
  rw [hdt_iff]
  have hsimp1 : dt * (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) - (0 - 0) * SuPrev / (2 * dS)) =
      dt * α := by dsimp only [α]; ring
  have hsimp2 : dt * (0 + σ ^ 2 * SuPrev ^ 2 / dS ^ 2 +
      (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) + (0 - 0) * SuPrev / (2 * dS)) * γ) =
      dt * α * (2 + γ) := by
    dsimp only [α]
    simp only [sub_self, zero_mul, zero_div, add_zero, zero_add]
    ring
  rw [hsimp1, hsimp2]
  constructor
  · rintro (⟨_, hle1⟩ | ⟨_, hle2⟩)
    · have hnonneg : 0 ≤ dt * α := mul_nonneg hdt hα_pos.le
      linarith
    · linarith
  · intro hbound
    by_cases hcase : dt * α * (2 + γ) ≤ 1
    · left
      refine ⟨?_, hcase⟩
      have hnonneg : 0 ≤ dt * α := mul_nonneg hdt hα_pos.le
      nlinarith
    · right
      push Not at hcase
      exact ⟨hcase, by linarith⟩

/-- **Full-matrix zero-rate $\ell^\infty$ stability when $L^+ \le (S_{u - 1} + S_u) / 2$
(`explicit_ghost.tex`, lines 117 & 145–149).** Whenever the barrier lies in the lower half of the
cell $(S_{u - 1}, S_u]$ ($L^+ \le (S_{u - 1} + S_u) / 2$, so $\gamma = (S_u - L^+)/(L^+ - S_{u-1})
\ge 1$), the ghost-point restriction `ghostZeroRateThreshold` is at most
$\delta S^2 / (\sigma^2 S_{u - 1}^2)$, which automatically dominates every interior sub-barrier row
$1 \le i \le u - 2$; hence $\lVert I + \tilde{A}\rVert_\infty \le 1$ is equivalent to Equation
`\label{eqn:explicit_step_rates0}` alone! -/
theorem one_add_ghostModifiedMatrix_zero_rates_linfty_opNorm_le_one_iff_of_le_midpoint
    {M u : ℕ} (hu2 : 2 ≤ u) (huM : u ≤ M)
    {dt dS σ LPlus : ℝ} (hdt : 0 ≤ dt) (hdS : 0 < dS) (hσ : 0 < σ)
    (hgt : uniformGridNode dS (u - 1) < LPlus)
    (hmid : LPlus ≤ (uniformGridNode dS (u - 1) + uniformGridNode dS u) / 2) :
    ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
        ghostModifiedMatrix M u dt dS 0 0 σ LPlus‖ ≤ 1 ↔
      dt ≤ ghostZeroRateThreshold dS σ (uniformGridNode dS (u - 1))
        (uniformGridNode dS u) LPlus := by
  have hSuPrev_lt_Su : uniformGridNode dS (u - 1) < uniformGridNode dS u :=
    strictMono_uniformGridNode hdS (by omega)
  have hle : LPlus ≤ uniformGridNode dS u := by linarith
  have hSuPrev_pos : 0 < uniformGridNode dS (u - 1) :=
    uniformGridNode_pos hdS (by omega)
  rw [one_add_ghostModifiedMatrix_linfty_opNorm_le_one_iff hu2 huM hdt le_rfl
    (by simp) dS 0 σ LPlus,
    ghostRowL1_zero_rates_le_one_iff hdt hdS hσ hSuPrev_pos hgt hle]
  refine ⟨And.right, fun hdt_le ↦ ⟨fun i hi1 hiu ↦ ?_, hdt_le⟩⟩
  have hsub_i : 0 ≤ explicitSubDiag dt dS 0 0 σ (uniformGridNode dS i) := by
    rw [explicitSubDiag_def]
    simp only [sub_self, zero_mul, zero_div, sub_zero]
    positivity
  have hsup_i : 0 ≤ explicitSuperDiag dt dS 0 0 σ (uniformGridNode dS i) := by
    rw [explicitSuperDiag_def]
    simp only [sub_self, zero_mul, zero_div, add_zero]
    positivity
  rw [interiorRowL1_zero_rate_le_one_iff hdt hsub_i hsup_i, zero_add]
  have hγ_ge_one : 1 ≤ (uniformGridNode dS u - LPlus) / (LPlus - uniformGridNode dS (u - 1)) := by
    rw [one_le_div (sub_pos.mpr hgt)]
    linarith
  have hdt_std : dt ≤ dS ^ 2 / (σ ^ 2 * uniformGridNode dS (u - 1) ^ 2) := by
    refine hdt_le.trans ?_
    rw [ghostZeroRateThreshold_def, div_le_div_iff₀
      (mul_pos (by positivity) (by linarith)) (by positivity)]
    set A : ℝ := dS ^ 2 * (σ ^ 2 * uniformGridNode dS (u - 1) ^ 2)
    have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
    have hA_gamma : A * 1 ≤ A * ((uniformGridNode dS u - LPlus) /
        (LPlus - uniformGridNode dS (u - 1))) :=
      mul_le_mul_of_nonneg_left hγ_ge_one hA_nonneg
    dsimp only [A] at hA_gamma
    linarith
  have hSi_le : uniformGridNode dS i ≤ uniformGridNode dS (u - 1) :=
    (strictMono_uniformGridNode hdS).monotone (by omega)
  have hSi_nonneg : 0 ≤ uniformGridNode dS i := (uniformGridNode_pos hdS hi1).le
  have hsq_le : uniformGridNode dS i ^ 2 ≤ uniformGridNode dS (u - 1) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hSi_nonneg, abs_of_pos hSuPrev_pos]; exact hSi_le)
  have h1 : dt * (σ ^ 2 * uniformGridNode dS i ^ 2) ≤
      dt * (σ ^ 2 * uniformGridNode dS (u - 1) ^ 2) := by
    gcongr
  have h2 : dt * (σ ^ 2 * uniformGridNode dS (u - 1) ^ 2) ≤ dS ^ 2 :=
    (le_div_iff₀ (by positivity)).mp hdt_std
  have heq : dt * (σ ^ 2 * uniformGridNode dS i ^ 2 / dS ^ 2) =
      (dt * (σ ^ 2 * uniformGridNode dS i ^ 2)) / dS ^ 2 := by ring
  rw [heq, div_le_one (sq_pos_of_pos hdS)]
  exact h1.trans h2

/-- **General zero-rate full-matrix $\ell^\infty$ stability characterization (`explicit_ghost.tex`,
lines 117, 124, & 145).** On any uniform grid $S_i = i \delta S$ with $2 \le u \le M$,
$\delta t \ge 0$, $\delta S > 0$, $\sigma > 0$, and $S_{u - 1} < L^+ \le S_u$:
* When $u = 2$ (no interior nodes $1 \le i \le u - 2$), $\lVert I + \tilde{A}\rVert_\infty \le 1$
  is equivalent to Equation `\label{eqn:explicit_step_rates0}` alone.
* When $3 \le u$, $\lVert I + \tilde{A}\rVert_\infty \le 1$ holds if and only if both Equation
  `\label{eqn:explicit_step_stab_condition}` holds at the top interior node $S_{u - 2}$
  ($\delta t \le \delta S^2 / (\sigma^2 S_{u - 2}^2)$) and Equation
  `\label{eqn:explicit_step_rates0}` holds at the sub-barrier ghost node $S_{u - 1}$. -/
theorem one_add_ghostModifiedMatrix_zero_rates_linfty_opNorm_le_one_iff
    {M u : ℕ} (hu2 : 2 ≤ u) (huM : u ≤ M)
    {dt dS σ LPlus : ℝ} (hdt : 0 ≤ dt) (hdS : 0 < dS) (hσ : 0 < σ)
    (hgt : uniformGridNode dS (u - 1) < LPlus) (hle : LPlus ≤ uniformGridNode dS u) :
    ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
        ghostModifiedMatrix M u dt dS 0 0 σ LPlus‖ ≤ 1 ↔
      (3 ≤ u → dt ≤ dS ^ 2 / (σ ^ 2 * uniformGridNode dS (u - 2) ^ 2)) ∧
      dt ≤ ghostZeroRateThreshold dS σ (uniformGridNode dS (u - 1))
        (uniformGridNode dS u) LPlus := by
  have hSuPrev_pos : 0 < uniformGridNode dS (u - 1) :=
    uniformGridNode_pos hdS (by omega)
  rw [one_add_ghostModifiedMatrix_linfty_opNorm_le_one_iff hu2 huM hdt le_rfl
    (by simp) dS 0 σ LPlus,
    ghostRowL1_zero_rates_le_one_iff hdt hdS hσ hSuPrev_pos hgt hle]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hint hu3
    have h := hint (u - 2) (by omega) (by omega)
    have hsub : 0 ≤ explicitSubDiag dt dS 0 0 σ (uniformGridNode dS (u - 2)) := by
      rw [explicitSubDiag_def]; simp only [sub_self, zero_mul, zero_div, sub_zero]; positivity
    have hsup : 0 ≤ explicitSuperDiag dt dS 0 0 σ (uniformGridNode dS (u - 2)) := by
      rw [explicitSuperDiag_def]; simp only [sub_self, zero_mul, zero_div, add_zero]; positivity
    rw [interiorRowL1_zero_rate_le_one_iff hdt hsub hsup, zero_add] at h
    have hSu2_pos : 0 < uniformGridNode dS (u - 2) := uniformGridNode_pos hdS (by omega)
    rw [le_div_iff₀ (by positivity)]
    have heq : dt * (σ ^ 2 * uniformGridNode dS (u - 2) ^ 2 / dS ^ 2) =
        (dt * (σ ^ 2 * uniformGridNode dS (u - 2) ^ 2)) / dS ^ 2 := by ring
    rwa [heq, div_le_one (sq_pos_of_pos hdS)] at h
  · intro htop i hi1 hiu
    have hu3 : 3 ≤ u := by omega
    have hdt_top := htop hu3
    have hsub_i : 0 ≤ explicitSubDiag dt dS 0 0 σ (uniformGridNode dS i) := by
      rw [explicitSubDiag_def]; simp only [sub_self, zero_mul, zero_div, sub_zero]; positivity
    have hsup_i : 0 ≤ explicitSuperDiag dt dS 0 0 σ (uniformGridNode dS i) := by
      rw [explicitSuperDiag_def]; simp only [sub_self, zero_mul, zero_div, add_zero]; positivity
    rw [interiorRowL1_zero_rate_le_one_iff hdt hsub_i hsup_i, zero_add]
    have hSu2_pos : 0 < uniformGridNode dS (u - 2) := uniformGridNode_pos hdS (by omega)
    have hSi_pos : 0 < uniformGridNode dS i := uniformGridNode_pos hdS hi1
    have hSi_le : uniformGridNode dS i ≤ uniformGridNode dS (u - 2) :=
      (strictMono_uniformGridNode hdS).monotone (by omega)
    have hsq_le : uniformGridNode dS i ^ 2 ≤ uniformGridNode dS (u - 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hSi_pos, abs_of_pos hSu2_pos]; exact hSi_le)
    have h1 : dt * (σ ^ 2 * uniformGridNode dS i ^ 2) ≤
        dt * (σ ^ 2 * uniformGridNode dS (u - 2) ^ 2) := by gcongr
    have h2 : dt * (σ ^ 2 * uniformGridNode dS (u - 2) ^ 2) ≤ dS ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hdt_top
    have heq : dt * (σ ^ 2 * uniformGridNode dS i ^ 2 / dS ^ 2) =
        (dt * (σ ^ 2 * uniformGridNode dS i ^ 2)) / dS ^ 2 := by ring
    rw [heq, div_le_one (sq_pos_of_pos hdS)]
    exact h1.trans h2

/-! ### 2. Asymptotic $\epsilon$ vs. $\epsilon^2$ Scaling and Midpoint Evaluation -/

/-- Exact rational form of Equation `\label{eqn:explicit_step_rates0}` in terms of
$\epsilon = L^+ - S_{u - 1}$ (`explicit_ghost.tex`, lines 145–146): when
$S_u = S_{u - 1} + \delta S$ and $\epsilon = L^+ - S_{u - 1} \ne 0$,
$$\frac{4 \delta S^2}{\sigma^2 S_{u - 1}^2 \left(3 + \frac{\delta S - \epsilon}{\epsilon}\right)}
  = \frac{4 \delta S^2 \, \epsilon}{\sigma^2 S_{u - 1}^2 (\delta S + 2 \epsilon)}.$$ -/
theorem ghostZeroRateThreshold_eq_eps {dS σ SuPrev ε : ℝ} (hε : ε ≠ 0) :
    ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) =
      4 * dS ^ 2 * ε / (σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε)) := by
  rw [ghostZeroRateThreshold_def]
  have hsub1 : SuPrev + ε - SuPrev = ε := by ring
  have hsub2 : SuPrev + dS - (SuPrev + ε) = dS - ε := by ring
  rw [hsub1, hsub2]
  by_cases hden : σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε) = 0
  · rcases mul_eq_zero.mp hden with hσS | hd2
    · simp [hσS]
    · have h3 : 3 + (dS - ε) / ε = (dS + 2 * ε) / ε := by
        field_simp
        ring
      rw [h3, hd2, zero_div, mul_zero, div_zero, div_zero]
  · have h3 : 3 + (dS - ε) / ε = (dS + 2 * ε) / ε := by
      field_simp
      ring
    rw [h3]
    field_simp

/-- Exact algebraic remainder of the first-order Taylor expansion in $\epsilon = L^+ - S_{u - 1}$
(`explicit_ghost.tex`, line 146): for $\delta S > 0$, $\sigma \ne 0$, $S_{u - 1} \ne 0$, and
$\epsilon > 0$,
$$\mathrm{ghostZeroRateThreshold}(\delta S, \sigma, S_{u-1}, S_{u-1} + \delta S, S_{u-1} + \epsilon)
  - \frac{4 \delta S}{\sigma^2 S_{u - 1}^2} \epsilon
  = -\frac{8 \delta S}{\sigma^2 S_{u - 1}^2 (\delta S + 2 \epsilon)} \epsilon^2.$$ -/
theorem ghostZeroRateThreshold_sub_linear_eq {dS σ SuPrev ε : ℝ}
    (hdS : 0 < dS) (hσ : σ ≠ 0) (hSuPrev : SuPrev ≠ 0) (hε : 0 < ε) :
    ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) -
        (4 * dS / (σ ^ 2 * SuPrev ^ 2)) * ε =
      -(8 * dS / (σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε))) * ε ^ 2 := by
  rw [ghostZeroRateThreshold_eq_eps hε.ne']
  have hdS_ne : dS ≠ 0 := hdS.ne'
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hS2_ne : SuPrev ^ 2 ≠ 0 := pow_ne_zero 2 hSuPrev
  have hd2_ne : dS + 2 * ε ≠ 0 := by linarith
  field_simp
  ring

/-- **$\mathcal{O}(\epsilon^2)$ Taylor expansion of the ghost-point time-step restriction as
$\epsilon = L^+ - S_{u - 1} \to 0^+$ (`explicit_ghost.tex`, line 146)**:
$$\mathrm{ghostZeroRateThreshold}(\delta S, \sigma, S_{u-1}, S_{u-1} + \delta S, S_{u-1} + \epsilon)
  - \frac{4 \delta S}{\sigma^2 S_{u - 1}^2} \epsilon = \mathcal{O}(\epsilon^2)$$
along `𝓝[>] 0`. -/
theorem ghostZeroRateThreshold_sub_linear_isBigO {dS σ SuPrev : ℝ}
    (hdS : 0 < dS) (hσ : 0 < σ) (hSuPrev : 0 < SuPrev) :
    (fun ε ↦ ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) -
        (4 * dS / (σ ^ 2 * SuPrev ^ 2)) * ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ 2) := by
  refine IsBigO.of_bound (8 / (σ ^ 2 * SuPrev ^ 2)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [ghostZeroRateThreshold_sub_linear_eq hdS hσ.ne' hSuPrev.ne' hε]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_sq]
  have hd2_pos : 0 < dS + 2 * ε := by linarith
  have hden_pos : 0 < σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε) := by positivity
  have hc_pos : 0 < 8 * dS / (σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε)) := div_pos (by positivity) hden_pos
  rw [abs_of_pos hc_pos]
  have hfrac : 8 * dS / (σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε)) ≤ 8 / (σ ^ 2 * SuPrev ^ 2) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith [sq_pos_of_pos hσ, sq_pos_of_pos hSuPrev]
  exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg ε)

/-- **Unavoidable explicit instability as $S_{u - 1} \to L^+$ (`explicit_ghost.tex`, line 147).**
For any positive time step $\delta t > 0$, spatial step $\delta S > 0$, volatility $\sigma > 0$, and
sub-barrier node $S_{u - 1} > 0$, there exists a threshold $\epsilon_0 \in (0, \delta S)$ such that
for every barrier placement $L^+ = S_{u - 1} + \epsilon$ with $0 < \epsilon < \epsilon_0$, the
explicit ghost-point scheme violates $\lVert I + \tilde{A}\rVert_\infty \le 1$ (`ghostRowL1 > 1` and
$\lVert I + \tilde{A}\rVert_\infty > 1$ whenever $2 \le u \le M$). -/
theorem exists_eps_threshold_unstable_for_all_dt {dt dS σ SuPrev : ℝ}
    (hdt : 0 < dt) (hdS : 0 < dS) (hσ : 0 < σ) (hSuPrev : 0 < SuPrev) :
    ∃ ε₀ > 0, ε₀ < dS ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) < dt ∧
        1 < ghostRowL1 dt dS 0 0 σ SuPrev (SuPrev + dS) (SuPrev + ε) := by
  let C := 4 * dS / (σ ^ 2 * SuPrev ^ 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let ε₀ := min (dS / 2) (dt / (2 * C))
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (div_pos hdt (by positivity))
  have hε₀_lt : ε₀ < dS := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_dS : ε < dS := hε_lt.trans hε₀_lt
  have hε_dt : ε < dt / (2 * C) := hε_lt.trans_le (min_le_right _ _)
  have hlin_lt : C * ε < dt := by
    have h1 : C * ε < C * (dt / (2 * C)) := mul_lt_mul_of_pos_left hε_dt hC_pos
    have h2 : C * (dt / (2 * C)) = dt / 2 := by field_simp
    linarith
  have hthresh_le_lin :
      ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) ≤ C * ε := by
    have hdiff := ghostZeroRateThreshold_sub_linear_eq hdS hσ.ne' hSuPrev.ne' hε_pos
    have hd2_pos : 0 < dS + 2 * ε := by linarith
    have hrhs_nonpos :
        -(8 * dS / (σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε))) * ε ^ 2 ≤ 0 := by
      have hpos : 0 ≤ 8 * dS / (σ ^ 2 * SuPrev ^ 2 * (dS + 2 * ε)) * ε ^ 2 := by positivity
      linarith
    dsimp only [C]
    linarith
  have hthresh_lt : ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) < dt :=
    hthresh_le_lin.trans_lt hlin_lt
  refine ⟨hthresh_lt, ?_⟩
  by_contra hle1
  push Not at hle1
  have hdt_le := (ghostRowL1_zero_rates_le_one_iff hdt.le hdS hσ hSuPrev
    (by linarith) (by linarith)).mp hle1
  linarith

/-- Full-matrix instability corollary (`explicit_ghost.tex`, line 147): for any $2 \le u \le M$,
$\delta t > 0$, $\delta S > 0$, and $\sigma > 0$, there exists $\epsilon_0 \in (0, \delta S)$ such
that whenever $0 < L^+ - S_{u - 1} < \epsilon_0$,
$\lVert I + \tilde{A}\rVert_\infty > 1$. -/
theorem exists_eps_threshold_linfty_opNorm_gt_one
    {M u : ℕ} (hu2 : 2 ≤ u) (huM : u ≤ M)
    {dt dS σ : ℝ} (hdt : 0 < dt) (hdS : 0 < dS) (hσ : 0 < σ) :
    ∃ ε₀ > 0, ε₀ < dS ∧
      ∀ LPlus : ℝ, uniformGridNode dS (u - 1) < LPlus →
        LPlus - uniformGridNode dS (u - 1) < ε₀ →
        1 < ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
          ghostModifiedMatrix M u dt dS 0 0 σ LPlus‖ := by
  have hSuPrev_pos : 0 < uniformGridNode dS (u - 1) := uniformGridNode_pos hdS (by omega)
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hinst⟩ :=
    exists_eps_threshold_unstable_for_all_dt hdt hdS hσ hSuPrev_pos
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun LPlus hgt hlt ↦ ?_⟩
  let ε := LPlus - uniformGridNode dS (u - 1)
  have hε_pos : 0 < ε := sub_pos.mpr hgt
  have hL_eq : LPlus = uniformGridNode dS (u - 1) + ε := by dsimp only [ε]; ring
  have hSu_eq : uniformGridNode dS u = uniformGridNode dS (u - 1) + dS := by
    have hu_eq : u = (u - 1) + 1 := by omega
    conv_lhs => rw [hu_eq, uniformGridNode_succ]
  have hgh_gt : 1 < ghostRowL1 dt dS 0 0 σ (uniformGridNode dS (u - 1))
      (uniformGridNode dS u) LPlus := by
    rw [hSu_eq, hL_eq]
    exact (hinst ε hε_pos hlt).2
  by_contra hnorm_le
  push Not at hnorm_le
  have hgh_le := ((one_add_ghostModifiedMatrix_linfty_opNorm_le_one_iff hu2 huM hdt.le le_rfl
    (by simp) dS 0 σ LPlus).mp hnorm_le).2
  linarith

/-- Standard Equation `\label{eqn:explicit_step_stab_condition}` time-step threshold
$\epsilon^2 / (\sigma^2 S_{u - 1}^2)$ incurred on the cell $[S_{u - 1}, L^+]$ of width
$\epsilon = L^+ - S_{u - 1}$ when a grid point is inserted directly at $L^+$
(`explicit_ghost.tex`, line 147). -/
noncomputable def insertedPointThreshold (σ SuPrev ε : ℝ) : ℝ :=
  ε ^ 2 / (σ ^ 2 * SuPrev ^ 2)

/-- Unfolding identity for `insertedPointThreshold`. -/
theorem insertedPointThreshold_def (σ SuPrev ε : ℝ) :
    insertedPointThreshold σ SuPrev ε = ε ^ 2 / (σ ^ 2 * SuPrev ^ 2) :=
  (rfl)

/-- **Strict superiority of the ghost-point $\mathcal{O}(\epsilon)$ threshold over inserting a grid
point at $L^+$ ($\mathcal{O}(\epsilon^2)$) (`explicit_ghost.tex`, line 147).** For every
$0 < \epsilon < \delta S$, $\sigma > 0$, and $S_{u - 1} > 0$:
1. `insertedPointThreshold` is strictly smaller than `ghostZeroRateThreshold`, and
2. Their ratio equals $\frac{\epsilon (\delta S + 2 \epsilon)}{4 \delta S^2}$ and converges to $0$
   as $\epsilon \to 0^+$. -/
theorem insertedPointThreshold_lt_ghostZeroRateThreshold {dS σ SuPrev ε : ℝ}
    (hdS : 0 < dS) (hσ : 0 < σ) (hSuPrev : 0 < SuPrev)
    (hε_pos : 0 < ε) (hε_lt : ε < dS) :
    insertedPointThreshold σ SuPrev ε <
        ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) ∧
      insertedPointThreshold σ SuPrev ε /
          ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε) =
        ε * (dS + 2 * ε) / (4 * dS ^ 2) := by
  rw [insertedPointThreshold_def, ghostZeroRateThreshold_eq_eps hε_pos.ne']
  have hd2_pos : 0 < dS + 2 * ε := by linarith
  have hσS_pos : 0 < σ ^ 2 * SuPrev ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hσS_pos (mul_pos hσS_pos hd2_pos)]
    have hquad : ε * (dS + 2 * ε) < 4 * dS ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hquad (mul_pos hε_pos hσS_pos)
    linarith
  · have hσ_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have hS_ne : SuPrev ^ 2 ≠ 0 := (sq_pos_of_pos hSuPrev).ne'
    have hdS_ne : dS ^ 2 ≠ 0 := (sq_pos_of_pos hdS).ne'
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    have hd2_ne : dS + 2 * ε ≠ 0 := hd2_pos.ne'
    field_simp

/-- Vanishing asymptotic ratio `insertedPointThreshold / ghostZeroRateThreshold → 0` as
$\epsilon \to 0^+$ (`explicit_ghost.tex`, line 147). -/
theorem tendsto_insertedPointThreshold_div_ghostZeroRateThreshold {dS σ SuPrev : ℝ}
    (hdS : 0 < dS) (hσ : 0 < σ) (hSuPrev : 0 < SuPrev) :
    Tendsto (fun ε ↦ insertedPointThreshold σ SuPrev ε /
        ghostZeroRateThreshold dS σ SuPrev (SuPrev + dS) (SuPrev + ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun ε : ℝ ↦ ε * (dS + 2 * ε) / (4 * dS ^ 2)) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦ ε * (dS + 2 * ε) / (4 * dS ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε * (dS + 2 * ε) / (4 * dS ^ 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (0 * (dS + 2 * 0) / (4 * dS ^ 2))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hdS] with ε ⟨hε_pos, hε_lt⟩
  exact (insertedPointThreshold_lt_ghostZeroRateThreshold hdS hσ hSuPrev hε_pos hε_lt).2.symm

/-- **Exact midpoint coincidence of Equations `\label{eqn:explicit_step_rates0}` and
`\label{eqn:explicit_step_stab_condition}` (`explicit_ghost.tex`, line 149).** When the barrier
falls halfway between two grid points ($L^+ = (S_{u - 1} + S_u) / 2$ with $S_{u - 1} < S_u$),
the penalty ratio is $\gamma = 1$, and `ghostZeroRateThreshold` equals the standard zero-rate
explicit threshold $\delta S^2 / (\sigma^2 S_{u - 1}^2)$ of Equation
`\label{eqn:explicit_step_stab_condition}`! -/
theorem ghostZeroRateThreshold_midpoint_eq {dS σ SuPrev Su : ℝ}
    (hSu : SuPrev < Su) :
    ghostZeroRateThreshold dS σ SuPrev Su ((SuPrev + Su) / 2) =
      dS ^ 2 / (σ ^ 2 * SuPrev ^ 2) := by
  have hdiff : Su - SuPrev ≠ 0 := (sub_pos.mpr hSu).ne'
  have hγ : (Su - (SuPrev + Su) / 2) / ((SuPrev + Su) / 2 - SuPrev) = 1 := by
    have hnum : Su - (SuPrev + Su) / 2 = (Su - SuPrev) / 2 := by ring
    have hden : (SuPrev + Su) / 2 - SuPrev = (Su - SuPrev) / 2 := by ring
    rw [hnum, hden, div_self (half_pos (sub_pos.mpr hSu)).ne']
  rw [ghostZeroRateThreshold_def, hγ]
  have h31 : (3 : ℝ) + 1 = 4 := by norm_num
  rw [h31]
  by_cases h0 : σ ^ 2 * SuPrev ^ 2 = 0
  · simp [h0]
  · field_simp

/-! ### 3. Real Spectrum and Large Negative Eigenvalue of $I + \tilde{A}$ (Section 3, line 187) -/

/-- Symmetrized $(u - 1) \times (u - 1)$ interior active submatrix of $I + \tilde{A}$ at zero rates
($r = q = 0$) on nodes $i = 1, \dots, u - 1$: conjugate via the positive diagonal scaling
$D_{k, k} = k + 1$ ($S_{k + 1} = (k + 1) \delta S$) to the active interior block of
$I + \tilde{A}$. Because it is real symmetric (`IsHermitian`), all interior eigenvalues of
$I + \tilde{A}$ are real. -/
noncomputable def ghostInteriorSymMatrix (m : ℕ) (dt σ γ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k l ↦
    if k = l then
      let idx : ℝ := (k.1 : ℝ) + 1
      if k.1 = m then
        1 - dt * σ ^ 2 * idx ^ 2 * (2 + γ) / 2
      else
        1 - dt * σ ^ 2 * idx ^ 2
    else if k.1 + 1 = l.1 ∨ l.1 + 1 = k.1 then
      dt * σ ^ 2 * ((k.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / 2
    else
      0

/-- `ghostInteriorSymMatrix` is symmetric (`IsHermitian`), so all of its eigenvalues are real. -/
theorem isHermitian_ghostInteriorSymMatrix (m : ℕ) (dt σ γ : ℝ) :
    (ghostInteriorSymMatrix m dt σ γ).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, star_trivial, ghostInteriorSymMatrix, Matrix.of_apply]
  by_cases hkl : l = k
  · subst hkl; rfl
  · have hlk : k ≠ l := Ne.symm hkl
    simp only [hkl, hlk, ↓reduceIte]
    have hor : (l.1 + 1 = k.1 ∨ k.1 + 1 = l.1) ↔ (k.1 + 1 = l.1 ∨ l.1 + 1 = k.1) := Or.comm
    by_cases hadj : k.1 + 1 = l.1 ∨ l.1 + 1 = k.1
    · rw [ite_eq_left (hor.mpr hadj), ite_eq_left hadj]
      ring
    · rw [ite_eq_right (mt hor.mp hadj), ite_eq_right hadj]

/-- **Exact similarity transformation embedding eigenvectors of `ghostInteriorSymMatrix` into full
$(M + 1)$-dimensional eigenvectors of $I + \tilde{A}$.** If $v : \mathrm{Fin}(m + 1) \to \mathbb{R}$
is an eigenvector of `ghostInteriorSymMatrix` with eigenvalue $\lambda$ ($u = m + 2 \le M$), then
the scaled extension $w_0 = 0$, $w_i = i \cdot v_{i - 1}$ ($1 \le i \le m + 1$), $w_i = 0$
($i \ge u$) is a non-zero eigenvector of $I + \tilde{A}$ with the exact same real eigenvalue
$\lambda$. -/
theorem mulVec_one_add_ghostModifiedMatrix_of_sym_eigenvector
    {M m : ℕ} (huM : m + 2 ≤ M)
    {dt dS σ LPlus μ : ℝ} (hdS : dS ≠ 0)
    {v : Fin (m + 1) → ℝ} (hv_ne : v ≠ 0)
    (heig : ghostInteriorSymMatrix m dt σ (ghostPenaltyRatio
        (uniformGridNode dS (m + 1)) (uniformGridNode dS (m + 2)) LPlus) *ᵥ v = μ • v) :
    ∃ w : Fin (M + 1) → ℝ, w ≠ 0 ∧
      ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
        ghostModifiedMatrix M (m + 2) dt dS 0 0 σ LPlus) *ᵥ w = μ • w := by
  let γ := ghostPenaltyRatio (uniformGridNode dS (m + 1)) (uniformGridNode dS (m + 2)) LPlus
  let w : Fin (M + 1) → ℝ := fun i ↦
    if h : 1 ≤ i.1 ∧ i.1 ≤ m + 1 then
      (i.1 : ℝ) * v ⟨i.1 - 1, by omega⟩
    else 0
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    ext k
    have hk_w := congr_fun hw0 ⟨k.1 + 1, by omega⟩
    have hcond : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ m + 1 := ⟨by omega, by omega⟩
    simp only [w, hcond, and_self, ↓reduceDIte, Pi.zero_apply] at hk_w
    have hk_pos : ((k.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : k.1 + 1 - 1 = k.1 := by omega
    rcases mul_eq_zero.mp hk_w with hbad | hv0
    · exact False.elim (hk_pos hbad)
    · simpa [Fin.ext_iff, hsub] using hv0
  refine ⟨w, hw_ne, ?_⟩
  have hstep := one_add_ghostModifiedMatrix_mulVec_add_source (M := M) (u := m + 2)
    (by omega) huM dt dS 0 0 σ LPlus w
  set P := (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
    ghostModifiedMatrix M (m + 2) dt dS 0 0 σ LPlus
  ext i
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have hw0 : w 0 = 0 := by simp [w]
    have h0 := hstep.1
    have hsrc0 : ghostAffineSourceVec M (m + 2) dt dS 0 0 σ LPlus 0 = 0 := by
      rw [ghostAffineSourceVec_def, ite_eq_right_iff]
      intro h
      simp at h
    simp only [Pi.add_apply, hsrc0, add_zero, hw0, mul_zero] at h0
    simp [h0, hw0]
  · by_cases hige : m + 2 ≤ i.1
    · have hw_i : w i = 0 := by
        have hnot : ¬ (1 ≤ i.1 ∧ i.1 ≤ m + 1) := by omega
        simp [w, hnot]
      have hsrc0 : ghostAffineSourceVec M (m + 2) dt dS 0 0 σ LPlus i = 0 := by
        rw [ghostAffineSourceVec_def, ite_eq_right_iff]
        intro h
        omega
      have hgi := hstep.2.2.2 i hige
      simp only [Pi.add_apply, hsrc0, add_zero] at hgi
      simp [hgi, hw_i]
    · by_cases hilast : i.1 = m + 1
      · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hilast
        rw [hi_eq]
        have hgh := hstep.2.2.1
        have hsub_u1 : m + 2 - 1 = m + 1 := by omega
        have hsub_u2 : m + 2 - 2 = m := by omega
        have hsrc : ghostAffineSourceVec M (m + 2) dt dS 0 0 σ LPlus ⟨m + 1, by omega⟩ =
            bypassedSourceTerm dt dS 0 0 σ (uniformGridNode dS (m + 1)) LPlus := by
          simp [ghostAffineSourceVec_def]
        have hP_last : (P *ᵥ w) ⟨m + 1, by omega⟩ =
            explicitSubDiag dt dS 0 0 σ (uniformGridNode dS (m + 1)) * w ⟨m, by omega⟩ +
            bypassedDiagCoeff dt dS 0 0 σ (uniformGridNode dS (m + 1))
              (uniformGridNode dS (m + 2)) LPlus * w ⟨m + 1, by omega⟩ := by
          have hgh' : (P *ᵥ w) ⟨m + 1, by omega⟩ +
              ghostAffineSourceVec M (m + 2) dt dS 0 0 σ LPlus ⟨m + 1, by omega⟩ =
              bypassedSubBarrierStep dt dS 0 0 σ (uniformGridNode dS (m + 1))
                (uniformGridNode dS (m + 2)) LPlus (w ⟨m, by omega⟩) (w ⟨m + 1, by omega⟩) := by
            simpa [hsub_u1, hsub_u2] using hgh
          rw [hsrc, bypassedSubBarrierStep_def] at hgh'
          linarith
        rw [hP_last, bypassedDiagCoeff_def,
          explicitSubDiag_uniformGridNode hdS, explicitDiag_uniformGridNode hdS,
          explicitSuperDiag_uniformGridNode hdS]
        have heig_m := congr_fun heig ⟨m, Nat.lt_succ_self m⟩
        rw [Matrix.mulVec, dotProduct] at heig_m
        by_cases hm0 : m = 0
        · subst hm0
          rw [Finset.sum_eq_single (0 : Fin (0 + 1))] at heig_m
          · simp only [Fin.isValue, Fin.zero_eta, ghostInteriorSymMatrix, Matrix.of_apply,
              ↓reduceIte, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Nat.cast_zero] at heig_m
            have hw0 : w ⟨0, by omega⟩ = 0 := by simp [w]
            have hw1 : w ⟨1, by omega⟩ = 1 * v 0 := by simp [w]
            rw [hw0, hw1]
            simp only [Pi.smul_apply, smul_eq_mul, hw1]
            linear_combination heig_m
          · intro b _ hb
            exact False.elim (hb (Fin.ext (by omega)))
          · intro h
            exact False.elim (h (Finset.mem_univ _))
        · have hm_pos : 1 ≤ m := by omega
          have hpair_sum :
              ∑ l : Fin (m + 1), ghostInteriorSymMatrix m dt σ γ ⟨m, Nat.lt_succ_self m⟩ l * v l =
                ghostInteriorSymMatrix m dt σ γ ⟨m, Nat.lt_succ_self m⟩ ⟨m - 1, by omega⟩ *
                  v ⟨m - 1, by omega⟩ +
                ghostInteriorSymMatrix m dt σ γ ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ *
                  v ⟨m, Nat.lt_succ_self m⟩ := by
            let lm1 : Fin (m + 1) := ⟨m - 1, by omega⟩
            let lm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
            have hne : lm1 ≠ lm := Fin.ne_of_lt (by simp [lm1, lm]; omega)
            rw [← Finset.sum_subset (s₁ := {lm1, lm}) (Finset.subset_univ _),
              Finset.sum_pair hne]
            intro l _ hl_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl_not
            simp only [ghostInteriorSymMatrix, Matrix.of_apply, mul_eq_zero]
            left
            split_ifs with heq hadj
            · exact False.elim (hl_not.2 heq.symm)
            · exfalso
              have hlt := l.isLt
              rcases hadj with ha | hb
              · omega
              · exact hl_not.1 (Fin.ext (by simp [lm1]; omega))
            · rfl
          rw [hpair_sum] at heig_m
          have hne_m : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨m - 1, by omega⟩ :=
            Fin.ne_of_gt (by simp; omega)
          have hadj_m : m + 1 = m - 1 ∨ m - 1 + 1 = m := Or.inr (by omega)
          simp only [ghostInteriorSymMatrix, Matrix.of_apply, hne_m, ↓reduceIte, hadj_m,
            Pi.smul_apply, smul_eq_mul] at heig_m
          have hwm : w ⟨m, by omega⟩ = (m : ℝ) * v ⟨m - 1, by omega⟩ := by
            have hc : 1 ≤ m ∧ m ≤ m + 1 := ⟨hm_pos, by omega⟩
            simp [w, hc]
          have hwm1 : w ⟨m + 1, by omega⟩ = ((m + 1 : ℕ) : ℝ) * v ⟨m, Nat.lt_succ_self m⟩ := by
            have hc : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := ⟨by omega, le_rfl⟩
            simp [w, hc]
          rw [hwm, hwm1]
          simp only [Pi.smul_apply, smul_eq_mul, hwm1]
          have hcast_m1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            exact_mod_cast (show m - 1 + 1 = m by omega)
          have hcast_succ : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
          rw [hcast_m1] at heig_m
          rw [hcast_succ]
          dsimp only [γ] at heig_m
          linear_combination ((m : ℝ) + 1) * heig_m
      · have hi1 : 1 ≤ i.1 := by omega
        have him : i.1 ≤ m := by omega
        have hsrc0 : ghostAffineSourceVec M (m + 2) dt dS 0 0 σ LPlus i = 0 := by
          rw [ghostAffineSourceVec_def, ite_eq_right_iff]
          intro h
          omega
        have hint := hstep.2.1 i hi1 (by omega)
        simp only [Pi.add_apply, hsrc0, add_zero] at hint
        rw [hint, explicitTridiagStep_def,
          explicitSubDiag_uniformGridNode hdS, explicitDiag_uniformGridNode hdS,
          explicitSuperDiag_uniformGridNode hdS]
        let k : Fin (m + 1) := ⟨i.1 - 1, by omega⟩
        have hk_ne_m : k.1 ≠ m := by simp [k]; omega
        have heig_k := congr_fun heig k
        rw [Matrix.mulVec, dotProduct] at heig_k
        have hwi : w i = (i.1 : ℝ) * v k := by
          have hc : 1 ≤ i.1 ∧ i.1 ≤ m + 1 := ⟨hi1, by omega⟩
          simp [w, hc, k]
        have hwip1 : w ⟨i.1 + 1, by omega⟩ = ((i.1 + 1 : ℕ) : ℝ) * v ⟨i.1, by omega⟩ := by
          have hc : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m + 1 := ⟨by omega, by omega⟩
          simp [w, hc]
        by_cases hi_eq1 : i.1 = 1
        · have hk0 : k = 0 := Fin.ext (by simp [k, hi_eq1])
          have hwim1 : w ⟨i.1 - 1, by omega⟩ = 0 := by simp [w, hi_eq1]
          let k1 : Fin (m + 1) := ⟨1, by omega⟩
          have h01 : (0 : Fin (m + 1)) ≠ k1 := by
            intro h
            have hv := congr_arg Fin.val h
            simp [k1] at hv
          have hpair_k : ∑ l : Fin (m + 1), ghostInteriorSymMatrix m dt σ γ 0 l * v l =
              ghostInteriorSymMatrix m dt σ γ 0 0 * v 0 +
              ghostInteriorSymMatrix m dt σ γ 0 k1 * v k1 := by
            rw [← Finset.sum_subset (s₁ := {(0 : Fin (m + 1)), k1}) (Finset.subset_univ _),
              Finset.sum_pair h01]
            intro l _ hl_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl_not
            simp only [ghostInteriorSymMatrix, Matrix.of_apply, mul_eq_zero]
            left
            split_ifs with heq h0m hadj
            · exact False.elim (hl_not.1 heq.symm)
            · exact False.elim (hl_not.1 heq.symm)
            · exfalso
              simp only [Fin.val_zero] at hadj
              rcases hadj with ha | hb
              · exact hl_not.2 (Fin.ext (by simp [k1]; omega))
              · omega
            · rfl
          rw [hk0] at heig_k hwi
          rw [hpair_k] at heig_k
          simp only [ghostInteriorSymMatrix, Matrix.of_apply, h01, ↓reduceIte,
            Pi.smul_apply, smul_eq_mul, k1, Fin.val_zero, Nat.cast_zero, Nat.cast_one] at heig_k
          have h0m : (0 : ℕ) ≠ m := by simpa [hk0] using hk_ne_m
          simp only [h0m, ↓reduceIte] at heig_k
          split_ifs at heig_k <;> try tauto
          have hv_ip1 : (⟨i.1, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
            Fin.ext hi_eq1
          rw [hwim1, hwi, hwip1, hv_ip1]
          simp only [Pi.smul_apply, smul_eq_mul, hwi, hi_eq1, Nat.cast_one]
          linear_combination heig_k
        · have hi2 : 2 ≤ i.1 := by omega
          let km1 : Fin (m + 1) := ⟨i.1 - 2, by omega⟩
          let kp1 : Fin (m + 1) := ⟨i.1, by omega⟩
          have h12 : km1 ≠ k := by
            intro h
            have hv := congr_arg Fin.val h
            simp [km1, k] at hv
            omega
          have h23 : k ≠ kp1 := by
            intro h
            have hv := congr_arg Fin.val h
            simp [k, kp1] at hv
            omega
          have h13 : km1 ≠ kp1 := by
            intro h
            have hv := congr_arg Fin.val h
            simp [km1, kp1] at hv
            omega
          have htriple_k : ∑ l : Fin (m + 1), ghostInteriorSymMatrix m dt σ γ k l * v l =
              ghostInteriorSymMatrix m dt σ γ k km1 * v km1 +
              ghostInteriorSymMatrix m dt σ γ k k * v k +
              ghostInteriorSymMatrix m dt σ γ k kp1 * v kp1 := by
            rw [← Finset.sum_subset (s₁ := {km1, k, kp1}) (Finset.subset_univ _),
              Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
            intro l _ hl_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl_not
            rcases hl_not with ⟨h_m1, h_k, h_p1⟩
            have h1 : k ≠ l := Ne.symm h_k
            have h2 : ¬ (k.1 + 1 = l.1 ∨ l.1 + 1 = k.1) := by
              rintro (ha | hb)
              · exact h_p1 (Fin.ext (by simp [k, kp1] at ha ⊢; omega))
              · exact h_m1 (Fin.ext (by simp [k, km1] at hb ⊢; omega))
            simp [ghostInteriorSymMatrix, h1, h2]
          rw [htriple_k] at heig_k
          have hadj_left : k.1 + 1 = km1.1 ∨ km1.1 + 1 = k.1 := Or.inr (by simp [km1, k]; omega)
          have hadj_right : k.1 + 1 = kp1.1 ∨ kp1.1 + 1 = k.1 := Or.inl (by simp [k, kp1]; omega)
          simp only [ghostInteriorSymMatrix, Matrix.of_apply, h12.symm, h23, ↓reduceIte, hk_ne_m,
            hadj_left, hadj_right, Pi.smul_apply, smul_eq_mul] at heig_k
          have hwim1 : w ⟨i.1 - 1, by omega⟩ = ((i.1 - 1 : ℕ) : ℝ) * v km1 := by
            have hc : 1 ≤ i.1 - 1 ∧ i.1 - 1 ≤ m + 1 := ⟨by omega, by omega⟩
            have hsub : i.1 - 1 - 1 = i.1 - 2 := by omega
            simp only [w, hc, and_self, ↓reduceDIte]
            congr 2
          rw [hwim1, hwi, hwip1]
          simp only [Pi.smul_apply, smul_eq_mul, hwi]
          have hc_k : (k.1 : ℝ) + 1 = (i.1 : ℝ) := by
            simp only [k]
            exact_mod_cast (show i.1 - 1 + 1 = i.1 by omega)
          have hc_km1 : (km1.1 : ℝ) + 1 = ((i.1 - 1 : ℕ) : ℝ) := by
            simp only [km1]
            exact_mod_cast (show i.1 - 2 + 1 = i.1 - 1 by omega)
          have hc_im1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
            rw [Nat.cast_sub hi1, Nat.cast_one]
          have hc_kp1 : (kp1.1 : ℝ) + 1 = (i.1 : ℝ) + 1 := by simp [kp1]
          have hc_ip1 : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := Nat.cast_add_one i.1
          rw [hc_k, hc_km1, hc_im1, hc_kp1] at heig_k
          rw [hc_im1, hc_ip1]
          linear_combination (i.1 : ℝ) * heig_k

/-- **Existence of a stiff negative real eigenvalue of $I + \tilde{A}$ diverging to $-\infty$ as
$L^+ \to S_{u - 1}^+$ (`explicit_ghost.tex`, line 187).** For any grid size $2 \le u \le M$
($u = m + 2$), positive $\delta t > 0$, $\delta S > 0$, $\sigma > 0$, and barrier
$S_{u - 1} < L^+ \le S_u$, the full transition matrix $I + \tilde{A}$ possesses a real eigenvalue
$\lambda_{\min}$ (with non-zero eigenvector $w \in \mathbb{R}^{M + 1}$) bounded above by the ghost
diagonal entry
$$\lambda_{\min} \le 1 - \frac{\delta t \, \sigma^2 (u - 1)^2}{2}
  \left(2 + \frac{S_u - L^+}{L^+ - S_{u - 1}}\right).$$
Consequently, for any arbitrarily large stiffness threshold $B > 0$, as $L^+$ approaches $S_{u - 1}$
from above, $I + \tilde{A}$ acquires a real eigenvalue satisfying $\lambda_{\min} < -B$ (exceeding
the explicit spectral stability bound $|\lambda| \le 1$ and triggering Crank–Nicolson sign
alternation when $\lambda_{\min} - 1 < -2$). -/
theorem exists_stiff_real_eigenvalue_one_add_ghostModifiedMatrix
    {M m : ℕ} (huM : m + 2 ≤ M)
    {dt dS σ LPlus : ℝ} (hdS : dS ≠ 0) :
    let γ := ghostPenaltyRatio
      (uniformGridNode dS (m + 1)) (uniformGridNode dS (m + 2)) LPlus
    ∃ (μ : ℝ) (w : Fin (M + 1) → ℝ), w ≠ 0 ∧
      ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
        ghostModifiedMatrix M (m + 2) dt dS 0 0 σ LPlus) *ᵥ w = μ • w ∧
      μ ≤ 1 - dt * σ ^ 2 * ((m : ℝ) + 1) ^ 2 * (2 + γ) / 2 := by
  intro γ
  let S := ghostInteriorSymMatrix m dt σ γ
  have hS : S.IsHermitian := isHermitian_ghostInteriorSymMatrix m dt σ γ
  let idx_last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ hS.eigenvalues
    ⟨idx_last, Finset.mem_univ idx_last⟩
  let μ := hS.eigenvalues k₀
  let v : Fin (m + 1) → ℝ := fun j ↦ (hS.eigenvectorBasis k₀) j
  have hv_norm : ‖hS.eigenvectorBasis k₀‖ = 1 := hS.eigenvectorBasis.orthonormal.1 k₀
  have hv_ne : v ≠ 0 := by
    intro hv0
    have heq0 : hS.eigenvectorBasis k₀ = 0 := by
      ext j
      exact congr_fun hv0 j
    rw [heq0, norm_zero] at hv_norm
    norm_num at hv_norm
  have heig : S *ᵥ v = μ • v := hS.mulVec_eigenvectorBasis k₀
  obtain ⟨w, hw_ne, hw_eig⟩ :=
    mulVec_one_add_ghostModifiedMatrix_of_sym_eigenvector huM hdS hv_ne heig
  refine ⟨μ, w, hw_ne, hw_eig, ?_⟩
  have hspec := hS.spectral_theorem
  have hU_row_sum : ∑ k : Fin (m + 1), (hS.eigenvectorUnitary idx_last k) ^ 2 = 1 := by
    have hu := congr_arg
      (fun U : unitaryGroup (Fin (m + 1)) ℝ ↦ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      (Unitary.mul_star_self hS.eigenvectorUnitary)
    have hmul : ((hS.eigenvectorUnitary : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
        star (hS.eigenvectorUnitary : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
          idx_last idx_last = 1 := by
      simp only [Submonoid.coe_mul, Unitary.coe_star, OneMemClass.coe_one] at hu
      have h1 := congr_fun (congr_fun hu idx_last) idx_last
      rwa [Matrix.one_apply_eq] at h1
    rw [Matrix.mul_apply] at hmul
    simpa [sq, Matrix.star_eq_conjTranspose] using hmul
  have hS_mm : S idx_last idx_last =
      ∑ k : Fin (m + 1), (hS.eigenvectorUnitary idx_last k) ^ 2 * hS.eigenvalues k := by
    have h1 := congr_fun (congr_fun hspec idx_last) idx_last
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.mul_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.diagonal_apply_eq, sq, mul_comm, mul_left_comm]
    · intro l _ hlk
      simp [Matrix.diagonal_apply_ne _ hlk.symm]
    · simp
  have hμ_le_Smm : μ ≤ S idx_last idx_last := by
    calc
      μ = μ * 1 := (mul_one μ).symm
      _ = μ * ∑ k : Fin (m + 1), (hS.eigenvectorUnitary idx_last k) ^ 2 := by rw [hU_row_sum]
      _ = ∑ k : Fin (m + 1), (hS.eigenvectorUnitary idx_last k) ^ 2 * μ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ ∑ k : Fin (m + 1), (hS.eigenvectorUnitary idx_last k) ^ 2 * hS.eigenvalues k :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hk₀_min k (Finset.mem_univ k)) (sq_nonneg _)
      _ = S idx_last idx_last := hS_mm.symm
  have hS_eval : S idx_last idx_last = 1 - dt * σ ^ 2 * ((m : ℝ) + 1) ^ 2 * (2 + γ) / 2 := by
    simp [S, ghostInteriorSymMatrix, idx_last]
  rwa [hS_eval] at hμ_le_Smm

/-- Quantitative blow-up corollary (`explicit_ghost.tex`, line 187): for any $2 \le m + 2 \le M$,
$\delta t > 0$, $\delta S > 0$, $\sigma > 0$, and arbitrary bound $B \in \mathbb{R}$, there exists
$\epsilon_0 \in (0, \delta S)$ such that whenever $0 < L^+ - S_{m + 1} < \epsilon_0$,
$I + \tilde{A}$ has a real eigenvalue $\mu < -B$. -/
theorem exists_eps_stiff_eigenvalue_lt_neg
    {M m : ℕ} (huM : m + 2 ≤ M)
    {dt dS σ : ℝ} (hdt : 0 < dt) (hdS : 0 < dS) (hσ : 0 < σ) (B : ℝ) :
    ∃ ε₀ > 0, ε₀ < dS ∧
      ∀ LPlus : ℝ, uniformGridNode dS (m + 1) < LPlus →
        LPlus - uniformGridNode dS (m + 1) < ε₀ →
        ∃ (μ : ℝ) (w : Fin (M + 1) → ℝ), w ≠ 0 ∧
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
            ghostModifiedMatrix M (m + 2) dt dS 0 0 σ LPlus) *ᵥ w = μ • w ∧
          μ < -B := by
  let α := dt * σ ^ 2 * ((m : ℝ) + 1) ^ 2 / 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let K := max 1 ((B + 2) / α)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε₀ := dS / (K + 2)
  have hε₀_pos : 0 < ε₀ := div_pos hdS (by linarith)
  have hε₀_lt : ε₀ < dS := div_lt_self hdS (by linarith)
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun LPlus hgt hlt ↦ ?_⟩
  obtain ⟨μ, w, hw_ne, hw_eig, hμ_le⟩ :=
    exists_stiff_real_eigenvalue_one_add_ghostModifiedMatrix (M := M) (m := m) huM
      (dt := dt) (dS := dS) (σ := σ) (LPlus := LPlus) hdS.ne'
  refine ⟨μ, w, hw_ne, hw_eig, ?_⟩
  let ε := LPlus - uniformGridNode dS (m + 1)
  have hε_pos : 0 < ε := sub_pos.mpr hgt
  have hSu_eq : uniformGridNode dS (m + 2) = uniformGridNode dS (m + 1) + dS :=
    uniformGridNode_succ dS (m + 1)
  have hγ_eq : ghostPenaltyRatio (uniformGridNode dS (m + 1)) (uniformGridNode dS (m + 2)) LPlus =
      (dS - ε) / ε := by
    rw [ghostPenaltyRatio_def, hSu_eq]
    congr 1
    dsimp only [ε]
    ring
  have hγ_gt : K < (dS - ε) / ε := by
    rw [lt_div_iff₀ hε_pos]
    have hmul : (K + 2) * ε < dS := by
      have h1 : (K + 2) * ε < (K + 2) * (dS / (K + 2)) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have h2 : (K + 2) * (dS / (K + 2)) = dS := mul_div_cancel₀ dS (by linarith)
      linarith
    linarith
  have hK_ge : (B + 2) / α ≤ K := le_max_right _ _
  have hαK : B + 2 ≤ α * K := by
    have hmul := (div_le_iff₀ hα_pos).mp hK_ge
    linarith
  have hα_gamma : α * K < α * (2 + (dS - ε) / ε) :=
    mul_lt_mul_of_pos_left (by linarith) hα_pos
  rw [hγ_eq] at hμ_le
  have hrew : dt * σ ^ 2 * ((m : ℝ) + 1) ^ 2 * (2 + (dS - ε) / ε) / 2 =
      α * (2 + (dS - ε) / ε) := by dsimp only [α]; ring
  rw [hrew] at hμ_le
  linarith

/-! ### 4. Section 3 Theoretical Step-Count Thresholds (`explicit_ghost.tex`, Table 1) -/

/-- Minimum number of uniform time steps $N_{\mathrm{th}} = T / \delta t_{\max}$ required by the
zero-rate ghost-point stability bound `\label{eqn:explicit_step_rates0}` on $[0, S_{\max}]$ with
$M$ spatial steps and barrier index $u = \lceil L^+ / \delta S \rceil$. -/
noncomputable def ghostZeroRateStepCount (T Smax : ℝ) (M : ℕ) (σ LPlus : ℝ) : ℝ :=
  let dS := uniformGridStep Smax M
  let u := barrierGridIndex dS LPlus
  T / ghostZeroRateThreshold dS σ (uniformGridNode dS (u - 1)) (uniformGridNode dS u) LPlus

/-- Unfolding identity for `ghostZeroRateStepCount`. -/
theorem ghostZeroRateStepCount_def (T Smax : ℝ) (M : ℕ) (σ LPlus : ℝ) :
    ghostZeroRateStepCount T Smax M σ LPlus =
      let dS := uniformGridStep Smax M
      let u := barrierGridIndex dS LPlus
      T / ghostZeroRateThreshold dS σ (uniformGridNode dS (u - 1))
        (uniformGridNode dS u) LPlus :=
  (rfl)

/-- Closed-form cancellation of $\delta S^2$ in `ghostZeroRateStepCount`: when $\delta S > 0$,
$u \ge 1$, and $\epsilon = L^+ - S_{u - 1} \ne 0$,
$$N_{\mathrm{th}} = \frac{T \sigma^2 (u - 1)^2 (\delta S + 2 \epsilon)}{4 \epsilon}.$$ -/
theorem ghostZeroRateStepCount_eq {T Smax σ LPlus : ℝ} {M : ℕ}
    (hdS : 0 < uniformGridStep Smax M) (hL : 0 < LPlus) :
    let dS := uniformGridStep Smax M
    let u := barrierGridIndex dS LPlus
    let ε := LPlus - uniformGridNode dS (u - 1)
    ghostZeroRateStepCount T Smax M σ LPlus =
      T * σ ^ 2 * ((u - 1 : ℕ) : ℝ) ^ 2 * (dS + 2 * ε) / (4 * ε) := by
  intro dS u ε
  have hu : 1 ≤ u := one_le_barrierGridIndex hdS hL
  have hgt : uniformGridNode dS (u - 1) < LPlus :=
    uniformGridNode_pred_barrierGridIndex_lt hdS hL
  have hε_ne : ε ≠ 0 := (sub_pos.mpr hgt).ne'
  have hdS_ne : dS ≠ 0 := hdS.ne'
  have hSu_eq : uniformGridNode dS u = uniformGridNode dS (u - 1) + dS := by
    have hu_eq : u = (u - 1) + 1 := by omega
    conv_lhs => rw [hu_eq, uniformGridNode_succ]
  have hL_eq : LPlus = uniformGridNode dS (u - 1) + ε := by dsimp only [ε]; ring
  rw [ghostZeroRateStepCount_def]
  change T / ghostZeroRateThreshold dS σ (uniformGridNode dS (u - 1))
    (uniformGridNode dS u) LPlus = _
  rw [hSu_eq, hL_eq, ghostZeroRateThreshold_eq_eps hε_ne]
  have hSuPrev_eq : uniformGridNode dS (u - 1) = ((u - 1 : ℕ) : ℝ) * dS :=
    uniformGridNode_def dS (u - 1)
  rw [hSuPrev_eq]
  by_cases h0 : σ ^ 2 * ((u - 1 : ℕ) : ℝ) ^ 2 * (dS + 2 * ε) = 0
  · rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with hσ | hu0
      · simp [hσ]
      · have hu0' : ((u - 1 : ℕ) : ℝ) = 0 := sq_eq_zero_iff.mp hu0
        simp [hu0']
    · simp [h2]
  · field_simp

/-- **Exact verification of the theoretical time-step thresholds in Table 1
(`\label{tbl:thresholds}`, `explicit_ghost.tex`, lines 166–178).** For $T = 1$, $M = 100$,
$\sigma = 0.20 = 1 / 5$, $L^+ = 7581.36$, and each of the seven grid boundaries
$S_{\max} \in \{13662, 13702, 13760, 13772, 13778, 13782, 13784\}$, the barrier grid index is
$u = 56$ and the integer ceiling $\lceil T / \delta t_{\max}\rceil$ reproduces the exact seven
theoretical thresholds $(122, 153, 373, 677, 1266, 3370, 26121)$ reported in Table 1. -/
theorem section3_table1_theoretical_thresholds :
    let T : ℝ := 1
    let M : ℕ := 100
    let σ : ℝ := 1 / 5
    let LPlus : ℝ := 758136 / 100
    ⌈ghostZeroRateStepCount T 13662 M σ LPlus⌉₊ = 122 ∧
    ⌈ghostZeroRateStepCount T 13702 M σ LPlus⌉₊ = 153 ∧
    ⌈ghostZeroRateStepCount T 13760 M σ LPlus⌉₊ = 373 ∧
    ⌈ghostZeroRateStepCount T 13772 M σ LPlus⌉₊ = 677 ∧
    ⌈ghostZeroRateStepCount T 13778 M σ LPlus⌉₊ = 1266 ∧
    ⌈ghostZeroRateStepCount T 13782 M σ LPlus⌉₊ = 3370 ∧
    ⌈ghostZeroRateStepCount T 13784 M σ LPlus⌉₊ = 26121 := by
  intro T M σ LPlus
  have hrow : ∀ (Smax : ℝ) (N : ℕ),
      0 < Smax →
      0 < N →
      uniformGridNode (uniformGridStep Smax M) 55 < LPlus →
      LPlus ≤ uniformGridNode (uniformGridStep Smax M) 56 →
      ((N - 1 : ℕ) : ℝ) <
        T * σ ^ 2 * ((55 : ℕ) : ℝ) ^ 2 *
          (uniformGridStep Smax M + 2 * (LPlus - uniformGridNode (uniformGridStep Smax M) 55)) /
          (4 * (LPlus - uniformGridNode (uniformGridStep Smax M) 55)) →
      T * σ ^ 2 * ((55 : ℕ) : ℝ) ^ 2 *
          (uniformGridStep Smax M + 2 * (LPlus - uniformGridNode (uniformGridStep Smax M) 55)) /
          (4 * (LPlus - uniformGridNode (uniformGridStep Smax M) 55)) ≤ (N : ℝ) →
      ⌈ghostZeroRateStepCount T Smax M σ LPlus⌉₊ = N := by
    intro Smax N hSmax hN hgt hle hlo hhi
    have hdS : 0 < uniformGridStep Smax M := uniformGridStep_pos hSmax (by norm_num [M])
    have hu : barrierGridIndex (uniformGridStep Smax M) LPlus = 56 :=
      (eq_barrierGridIndex_of_mem_Ioc hdS hgt hle).symm
    have heq := ghostZeroRateStepCount_eq (T := T) (Smax := Smax) (σ := σ) (LPlus := LPlus)
      (M := M) hdS (by norm_num [LPlus])
    dsimp only at heq
    rw [hu] at heq
    have hsub56 : 56 - 1 = 55 := rfl
    rw [hsub56] at heq
    rw [heq]
    apply (Nat.ceil_eq_iff (by omega)).mpr
    exact ⟨hlo, hhi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine hrow _ _ (by norm_num) (by omega) ?_ ?_ ?_ ?_ <;>
    simp only [T, M, σ, LPlus, uniformGridStep_def, uniformGridNode_def] <;>
    norm_num

end Papers.arxiv_2308_04629
