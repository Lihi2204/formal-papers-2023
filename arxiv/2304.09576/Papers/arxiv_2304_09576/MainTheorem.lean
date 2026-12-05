module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v1), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.HeavisideProjection
public import Papers.arxiv_2304_09576.TargetAndActivation
public import Papers.arxiv_2304_09576.UniformInit
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2304_09576.FastLayerTracking
import Papers.arxiv_2304_09576.GradientBounds
import Papers.arxiv_2304_09576.HessianSpectrum
import Papers.arxiv_2304_09576.SlowSystemDynamics
import Papers.arxiv_2304_09576.SlowTrajectoryEngine
import Papers.arxiv_2304_09576.StepGradientControl

/-!
# Main Recovery Theorem for Two-Timescale Gradient Flow (`arXiv:2304.09576`)

Complete formalization of Theorem 1 (`\label{thm:main}`, `main.tex:221-242`, Appendix B.6
`main.tex:1359-1528`) for Pierre Marion and Raphaël Berthier, *"Leveraging the two-timescale
regime to demonstrate convergence of neural networks"* (`arXiv:2304.09576v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Deterministic recovery from a $D$-good initialization** (`thm_main_of_isGoodInit`):
   combining Phase-1 small movement on $[0, T_0]$ (establishing `InitGood` at radius
   $\frac{3}{4} D$), `ODE.exists_globalForwardODESol_or_compact_exit` with compact trapping,
   Proposition 4 (`fastLayerTracking_bounds_of_isLocalForwardODESol`), and Phase-2 slow control
   (`slow_perturbed_trajectory_control`), the gradient flow `gfMaxSol` survives on $[0, T]$ for
   $T = \frac{6}{\varepsilon (\Delta f)^2}$ and achieves $L^2([0, 1])$ error $\le \xi$.
2. **Main theorem**:
   `thm_main_ennreal_explicit`, `thm_main_explicit` (with universal constants $C_1 = 2^{-21}$,
   $C_2 = 2^{-36}$), and `thm_main` (existential universal constants $C_1, C_2 > 0$ independent of
   all target, network, accuracy, and probability-space parameters).
3. **Joint non-vacuity witness** (`thm_main_nonvacuity`):
   concrete instantiation with `quinticSigmoid`, `counterexampleTarget`, `uniformPosMeasure 120`,
   $\xi = 1 / 10$, $\delta = 1 / 2$, $m = 120$, and $\eta = Q_1, \varepsilon = Q_2$.

## Main declarations

* `Papers.arxiv_2304_09576.thm_main_of_isGoodInit`
* `Papers.arxiv_2304_09576.thm_main_ennreal_explicit`
* `Papers.arxiv_2304_09576.thm_main_explicit`
* `Papers.arxiv_2304_09576.thm_main`
* `Papers.arxiv_2304_09576.thm_main_nonvacuity`

## Source correspondence

- `main.tex` (`arXiv:2304.09576v1`): Theorem 1
  (`\label{thm:main}`, `main.tex:221-242`) and Appendix B.6 (`main.tex:1359-1528`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

/-! ## 1. Parameter Bounds and Phase-1 / Phase-2 Algebraic Estimates -/

private lemma pos_n_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 < n :=
  Nat.pos_of_ne_zero fun h ↦ by
    subst h
    exact zero_ne_one ((targetBreakpoints_zero hf).symm.trans (targetBreakpoints_last hf))

private lemma nonneg_M_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 ≤ M :=
  (abs_nonneg _).trans (abs_targetPieceVal_le hf ⟨0, pos_n_of_mem_pcc hf⟩)

private lemma rpow_seventeen_halves_eq (m : ℕ) :
    (m + 1 : ℝ) ^ (17 / 2 : ℝ) = (m + 1 : ℝ) ^ 8 * Real.sqrt (m + 1) := by
  rw [show (17 / 2 : ℝ) = (8 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by positivity),
    show (m + 1 : ℝ) ^ (8 : ℝ) = (m + 1 : ℝ) ^ 8 by norm_cast, Real.sqrt_eq_rpow]

private lemma eta_le_of_hηQ {m : ℕ} {M δ Δf ξ η : ℝ} (hM : 0 < M)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ) :
    η ≤ (2 ^ 21 : ℝ)⁻¹ * (δ ^ 2 * Δf ^ 2 / (M ^ 2 * (m + 1 : ℝ) ^ 5)) := by
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have h1 := hηQ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  refine h1.trans_eq ?_; field_simp [hM.ne', hm_pos.ne']

private lemma eps_le_of_hεQ {m : ℕ} {M δ Δf ξ ε : ℝ} (hM : 0 < M)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ) :
    ε ≤ (2 ^ 36 : ℝ)⁻¹ * (δ ^ 3 * Δf ^ 2 /
      (M ^ 4 * (m + 1 : ℝ) ^ 9 * Real.sqrt (m + 1))) := by
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt (m + 1) := by positivity
  have h1 := hεQ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  rw [rpow_seventeen_halves_eq] at h1
  refine h1.trans_eq ?_; field_simp [hM.ne', hm_pos.ne', hsq_pos.ne']

private lemma basic_param_setup {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔf : 0 < Δf) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    Δf ≤ 2 * M ∧ 0 < M ∧ (1 : ℝ) ≤ m + 1 ∧ (0 : ℝ) < (m + 1 : ℝ) ∧
      (1 : ℝ) ≤ Real.sqrt (m + 1) ∧ 0 < Real.sqrt (m + 1) ∧
      Real.sqrt (m + 1) ^ 2 = m + 1 ∧ Δf ^ 2 ≤ 4 * M ^ 2 := by
  have h2M : Δf ≤ 2 * M := deltaF_le_two_mul hn hf
  have hM : 0 < M := by linarith
  have hm1 : (1 : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr hm1
  have hsq_pos : 0 < Real.sqrt (m + 1) := by positivity
  have hsq_sq : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
  have hΔ2 : Δf ^ 2 ≤ 4 * M ^ 2 := (pow_le_pow_left₀ hΔf.le h2M 2).trans_eq (by ring)
  exact ⟨h2M, hM, hm1, hm_pos, hsq1, hsq_pos, hsq_sq, hΔ2⟩

private lemma log_le_sixteen_mul_four_ratio {M Δf δ : ℝ} {m : ℕ}
    (hΔf : 0 < Δf) (h2M : Δf ≤ 2 * M) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2)) ≤
      16 * (4 * M * (m + 1 : ℝ) / (δ * Δf)) := by
  have hM : 0 < M := by linarith
  have hm1 : (1 : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have h1_δ : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
  have h2M_df : 1 ≤ 2 * M / Δf := (one_le_div hΔf).mpr h2M
  set X : ℝ := 4 * M * (m + 1 : ℝ) / (δ * Δf)
  have hX_pos : 0 < X := by positivity
  have hL_pos : 0 < 2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2) := by positivity
  have hpow : 2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2) ≤ X ^ 16 := by
    have h2 : (2 * M / Δf) ^ 2 ≤ (2 * M / Δf) ^ 16 :=
      pow_le_pow_right₀ h2M_df (by decide)
    have hm_pow : (m + 1 : ℝ) ^ 3 ≤ (m + 1 : ℝ) ^ 16 :=
      pow_le_pow_right₀ hm1 (by decide)
    have hδ_pow : 1 / δ ≤ (1 / δ) ^ 16 := by
      simpa using pow_le_pow_right₀ h1_δ (by decide : 1 ≤ 16)
    have h12 : (2 ^ 14 : ℝ) * (2 * M / Δf) ^ 2 ≤ 2 ^ 16 * (2 * M / Δf) ^ 16 :=
      mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
    have h123 : 2 ^ 14 * (2 * M / Δf) ^ 2 * (m + 1 : ℝ) ^ 3 ≤
        2 ^ 16 * (2 * M / Δf) ^ 16 * (m + 1 : ℝ) ^ 16 :=
      mul_le_mul h12 hm_pow (by positivity) (by positivity)
    have hmul : 2 ^ 14 * (2 * M / Δf) ^ 2 * (m + 1 : ℝ) ^ 3 * (1 / δ) ≤
        2 ^ 16 * (2 * M / Δf) ^ 16 * (m + 1 : ℝ) ^ 16 * (1 / δ) ^ 16 :=
      mul_le_mul h123 hδ_pow (by positivity) (by positivity)
    have hlhs : 2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2) =
        2 ^ 14 * (2 * M / Δf) ^ 2 * (m + 1 : ℝ) ^ 3 * (1 / δ) := by
      field_simp [hΔf.ne', hδ.ne']
    have hrhs : X ^ 16 =
        2 ^ 16 * (2 * M / Δf) ^ 16 * (m + 1 : ℝ) ^ 16 * (1 / δ) ^ 16 := by
      dsimp only [X]; field_simp [hΔf.ne', hδ.ne']; ring
    linarith
  have hlog := Real.log_le_log hL_pos hpow
  rw [Real.log_pow] at hlog
  have hlogX : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
  exact hlog.trans (mul_le_mul_of_nonneg_left hlogX (by norm_num))

private lemma m_bounds_of_hm {n m : ℕ} {Δv Δf M δ : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔv : 0 < Δv) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m) :
    (n : ℝ) ≤ m + 1 ∧ 1 / (m + 1 : ℝ) ≤ Δv / 24 := by
  have hlog_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_δ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
  have hm_ge_24dv : 24 / Δv ≤ m := by
    have h4 : (4 : ℝ) ≤ 4 + Real.log n + Real.log (1 / δ) := by linarith
    calc 24 / Δv = (6 / Δv) * 4 := by ring
      _ ≤ (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ m := hm
  have hmul : (n : ℝ) ≤ 1 / Δv := (le_div_iff₀ hΔv).mpr (mul_deltaV_le_one hf)
  have h1_le_24 : 1 / Δv ≤ 24 / Δv :=
    div_le_div_of_nonneg_right (by norm_num) hΔv.le
  have hn_le_m : (n : ℝ) ≤ m + 1 := by linarith
  have hinv : 1 / (m + 1 : ℝ) ≤ Δv / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 24 ≤ Δv * (m + 1 : ℝ) := (div_le_iff₀' hΔv).mp (hm_ge_24dv.trans (by linarith))
    linarith
  exact ⟨hn_le_m, hinv⟩

private lemma eta_eps_bounds {n m : ℕ} {Δv Δf M ξ δ η ε : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ) :
    let D := δ / (6 * (m + 1 : ℝ) ^ 2)
    (32 * η ≤ D ∧ D ≤ 1 / 6) ∧
      ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)) ∧
      (3 * η ≤ Δv ∧ 6 * M ^ 2 * η * n ≤ ξ / 2) ∧
      2 * η + 2 * (6 / Δf ^ 2) * (D * Δf ^ 2 / 120) +
        (6 / Δf ^ 2) * (2 * η ^ 2 * M ^ 2 / (D / 2) ^ 2) < 3 / 4 * D - D / 2 := by
  obtain ⟨h2M, hM, hm1, hm_pos, _, hsq_pos, _, hΔ2⟩ := basic_param_setup (m := m) hn hΔf hf
  have hη1 := eta_le_of_hηQ hM hηQ
  have hη2 : η ≤ (2 ^ 21 : ℝ)⁻¹ * (ξ / (M ^ 2 * (m + 1 : ℝ))) := by
    have h1 := hηQ.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    refine h1.trans_eq ?_; field_simp [hM.ne', hm_pos.ne']
  have hε1 := eps_le_of_hεQ hM hεQ
  let D : ℝ := δ / (6 * (m + 1 : ℝ) ^ 2)
  have hD_pos : 0 < D := by positivity
  have hD_le : D ≤ 1 / 6 :=
    div_le_div₀ (by norm_num) hδ1 (by norm_num) (by nlinarith [sq_nonneg (m + 1 : ℝ)])
  have hη_le_D : η ≤ 24 / 2 ^ 21 * D := by
    have hm_pow : (m + 1 : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ 5 := by
      have hp : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 3 := one_le_pow₀ hm1
      nlinarith [sq_nonneg (m + 1 : ℝ)]
    have hnum : δ ^ 2 * Δf ^ 2 ≤ δ * (4 * M ^ 2) :=
      mul_le_mul (by nlinarith) hΔ2 (sq_nonneg _) hδ.le
    have hden : M ^ 2 * (m + 1 : ℝ) ^ 2 ≤ M ^ 2 * (m + 1 : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hm_pow (sq_nonneg _)
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    calc η ≤ (2 ^ 21 : ℝ)⁻¹ * (δ ^ 2 * Δf ^ 2 / (M ^ 2 * (m + 1 : ℝ) ^ 5)) := hη1
      _ ≤ (2 ^ 21 : ℝ)⁻¹ * (δ * (4 * M ^ 2) / (M ^ 2 * (m + 1 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 24 / 2 ^ 21 * D := by
          dsimp only [D]; field_simp [hM.ne', hm_pos.ne']; norm_num
  have h32η : 32 * η ≤ D := by linarith
  have hε_fast : ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)) := by
    have hnum : δ ^ 3 * Δf ^ 2 ≤ δ ^ 2 * (4 * M ^ 2) :=
      mul_le_mul (by nlinarith [sq_nonneg δ]) hΔ2 (sq_nonneg _) (sq_nonneg δ)
    have hden : M ^ 4 * (m + 1 : ℝ) ^ 6 * Real.sqrt (m + 1) ≤
        M ^ 4 * (m + 1 : ℝ) ^ 9 * Real.sqrt (m + 1) := by
      have hp : (m + 1 : ℝ) ^ 6 ≤ (m + 1 : ℝ) ^ 9 := by
        have h3 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 3 := one_le_pow₀ hm1
        nlinarith [pow_nonneg hm_pos.le 6]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hsq_pos.le
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    calc ε ≤ (2 ^ 36 : ℝ)⁻¹ * (δ ^ 3 * Δf ^ 2 /
            (M ^ 4 * (m + 1 : ℝ) ^ 9 * Real.sqrt (m + 1))) := hε1
      _ ≤ (2 ^ 36 : ℝ)⁻¹ * (δ ^ 2 * (4 * M ^ 2) /
            (M ^ 4 * (m + 1 : ℝ) ^ 6 * Real.sqrt (m + 1))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          have hlhs : (2 ^ 36 : ℝ)⁻¹ * (δ ^ 2 * (4 * M ^ 2) /
              (M ^ 4 * (m + 1 : ℝ) ^ 6 * Real.sqrt (m + 1))) *
              (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)) =
              (2 ^ 18 : ℝ)⁻¹ * (δ ^ 2 / (m + 1 : ℝ) ^ 4) := by
            field_simp [hM.ne', hm_pos.ne', hsq_pos.ne']; norm_num
          have hrhs : D ^ 2 = (36 : ℝ)⁻¹ * (δ ^ 2 / (m + 1 : ℝ) ^ 4) := by
            dsimp only [D]; field_simp [hm_pos.ne']; norm_num
          rw [hlhs, hrhs]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hn_le_m, hinv⟩ := m_bounds_of_hm hn hΔv hf hδ hδ1 hm
  have h3η : 3 * η ≤ Δv := by
    have hm1_5 : (m + 1 : ℝ) ≤ (m + 1 : ℝ) ^ 5 := by
      have hp : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 4 := one_le_pow₀ hm1
      nlinarith
    have hnum : δ ^ 2 * Δf ^ 2 ≤ 1 * (4 * M ^ 2) :=
      mul_le_mul (pow_le_one₀ hδ.le hδ1) hΔ2 (sq_nonneg _) zero_le_one
    have hden : M ^ 2 * (m + 1 : ℝ) ≤ M ^ 2 * (m + 1 : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hm1_5 (sq_nonneg _)
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hstep : η ≤ 4 * (2 ^ 21 : ℝ)⁻¹ / (m + 1 : ℝ) := by
      calc η ≤ (2 ^ 21 : ℝ)⁻¹ * (δ ^ 2 * Δf ^ 2 / (M ^ 2 * (m + 1 : ℝ) ^ 5)) := hη1
        _ ≤ (2 ^ 21 : ℝ)⁻¹ * (1 * (4 * M ^ 2) / (M ^ 2 * (m + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 4 * (2 ^ 21 : ℝ)⁻¹ / (m + 1 : ℝ) := by
            field_simp [hM.ne', hm_pos.ne']
    calc 3 * η ≤ 3 * (4 * (2 ^ 21 : ℝ)⁻¹ / (m + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 12 * (2 ^ 21 : ℝ)⁻¹ / (m + 1 : ℝ) := by ring
      _ ≤ 1 / (m + 1 : ℝ) := div_le_div_of_nonneg_right (by norm_num) hm_pos.le
      _ ≤ Δv := hinv.trans (by linarith)
  have hξ_half : 6 * M ^ 2 * η * n ≤ ξ / 2 := by
    have h_m : 6 * M ^ 2 * η * (m + 1 : ℝ) ≤ 6 * (2 ^ 21 : ℝ)⁻¹ * ξ := by
      calc 6 * M ^ 2 * η * (m + 1 : ℝ)
          ≤ 6 * M ^ 2 * ((2 ^ 21 : ℝ)⁻¹ * (ξ / (M ^ 2 * (m + 1 : ℝ)))) * (m + 1 : ℝ) := by
            gcongr
        _ = 6 * (2 ^ 21 : ℝ)⁻¹ * ξ := by field_simp [hM.ne', hm_pos.ne']
    have h_n : 6 * M ^ 2 * η * n ≤ 6 * M ^ 2 * η * (m + 1 : ℝ) := by
      exact mul_le_mul_of_nonneg_left hn_le_m (by positivity)
    linarith [h_n, h_m]
  have hdrift : 2 * η + 2 * (6 / Δf ^ 2) * (D * Δf ^ 2 / 120) +
      (6 / Δf ^ 2) * (2 * η ^ 2 * M ^ 2 / (D / 2) ^ 2) < 3 / 4 * D - D / 2 := by
    have hterm2 : 2 * (6 / Δf ^ 2) * (D * Δf ^ 2 / 120) = D / 10 := by
      field_simp [hΔf.ne']; ring
    have hm1_3 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 3 := one_le_pow₀ hm1
    have hterm3 : (6 / Δf ^ 2) * (2 * η ^ 2 * M ^ 2 / (D / 2) ^ 2) ≤ η := by
      have heq : (6 / Δf ^ 2) * (2 * η ^ 2 * M ^ 2 / (D / 2) ^ 2) =
          (48 * M ^ 2 / (D ^ 2 * Δf ^ 2) * η) * η := by ring
      have hfac : 48 * M ^ 2 / (D ^ 2 * Δf ^ 2) * η ≤ 1 := by
        calc 48 * M ^ 2 / (D ^ 2 * Δf ^ 2) * η
            ≤ 48 * M ^ 2 / (D ^ 2 * Δf ^ 2) *
                ((2 ^ 21 : ℝ)⁻¹ * (δ ^ 2 * Δf ^ 2 / (M ^ 2 * (m + 1 : ℝ) ^ 5))) := by
              gcongr
          _ = 48 * 36 * (2 ^ 21 : ℝ)⁻¹ / (m + 1 : ℝ) := by
              dsimp only [D]
              field_simp [hM.ne', hΔf.ne', hδ.ne', hm_pos.ne']
              norm_num
          _ ≤ 48 * 36 * (2 ^ 21 : ℝ)⁻¹ / 1 :=
              div_le_div_of_nonneg_left (by norm_num) zero_lt_one hm1
          _ ≤ 1 := by norm_num
      calc (6 / Δf ^ 2) * (2 * η ^ 2 * M ^ 2 / (D / 2) ^ 2)
          = (48 * M ^ 2 / (D ^ 2 * Δf ^ 2) * η) * η := heq
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right hfac hη.le
        _ = η := one_mul η
    linarith [hterm2, hterm3, h32η]
  exact ⟨⟨h32η, hD_le⟩, hε_fast, ⟨h3η, hξ_half⟩, hdrift⟩

private lemma phase1_time_bounds {n m : ℕ} {Δv Δf M ξ δ ε : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ) :
    let D := δ / (6 * (m + 1 : ℝ) ^ 2)
    let T₀ := (16 / D) * Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2))
    let T := 6 / (ε * Δf ^ 2)
    0 < T₀ ∧
      T₀ * ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) ≤ D / 8 ∧
      T₀ ≤ 1 / (2 * ε * Δf ^ 2) ∧ T₀ < T ∧
      5 / Δf ^ 2 < ε * (T - T₀) ∧ ε * (T - T₀) ≤ 6 / Δf ^ 2 := by
  obtain ⟨h2M, hM, hm1, hm_pos, hsq1, hsq_pos, _, hΔ2⟩ := basic_param_setup (m := m) hn hΔf hf
  have hε1 := eps_le_of_hεQ hM hεQ
  let D : ℝ := δ / (6 * (m + 1 : ℝ) ^ 2)
  have hD_pos : 0 < D := by positivity
  have hD_le1 : D ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < 6 * (m + 1 : ℝ) ^ 2)).mpr (by nlinarith [hm1])
  let T₀ : ℝ := (16 / D) * Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2))
  let T : ℝ := 6 / (ε * Δf ^ 2)
  have hlog_arg : 2 ^ 14 ≤ 2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : δ * Δf ^ 2 ≤ 4 * M ^ 2 := by
      simpa using mul_le_mul hδ1 hΔ2 (sq_nonneg _) zero_le_one
    have hm3 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 3 := one_le_pow₀ hm1
    calc 2 ^ 14 * (δ * Δf ^ 2) ≤ 2 ^ 14 * (4 * M ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 ^ 16 * M ^ 2 * 1 := by ring
      _ ≤ 2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hm3 (by positivity)
  have hT₀_pos : 0 < T₀ := mul_pos (by positivity) (Real.log_pos (by linarith))
  have hmove_T₀ : T₀ * ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) ≤ D / 8 := by
    have hlog_ub := log_le_sixteen_mul_four_ratio (m := m) hΔf h2M hδ hδ1
    have hT₀_ub : T₀ ≤ 16 * 6 * (m + 1 : ℝ) ^ 2 / δ *
        (16 * (4 * M * (m + 1 : ℝ) / (δ * Δf))) := by
      have h16D : 16 / D = 16 * 6 * (m + 1 : ℝ) ^ 2 / δ := by
        dsimp only [D]; field_simp [hδ.ne']
      dsimp only [T₀]; rw [h16D]
      exact mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    have hden : (m + 1 : ℝ) ^ 5 ≤ (m + 1 : ℝ) ^ 9 := by
      have hp : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 4 := one_le_pow₀ hm1
      nlinarith [pow_nonneg hm_pos.le 5]
    have hm_pow : (m + 1 : ℝ) ^ 4 / (m + 1 : ℝ) ^ 9 ≤ 1 / (m + 1 : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 3 := one_le_pow₀ hm1
      calc (m + 1 : ℝ) ^ 4 * (m + 1 : ℝ) ^ 2 = (m + 1 : ℝ) ^ 6 := by ring
        _ ≤ (m + 1 : ℝ) ^ 6 * (m + 1 : ℝ) ^ 3 := le_mul_of_one_le_right (by positivity) hp
        _ = 1 * (m + 1 : ℝ) ^ 9 := by ring
    have hprod_le : T₀ * ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) ≤
        (16 * 6 * (m + 1 : ℝ) ^ 2 / δ * (16 * (4 * M * (m + 1 : ℝ) / (δ * Δf)))) *
          ((2 ^ 36 : ℝ)⁻¹ * (δ ^ 3 * Δf ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ 9 * Real.sqrt (m + 1)))) *
          (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul hT₀_ub hε1 hε.le (by positivity)) (by positivity)
    have hsimp : (16 * 6 * (m + 1 : ℝ) ^ 2 / δ * (16 * (4 * M * (m + 1 : ℝ) / (δ * Δf)))) *
        ((2 ^ 36 : ℝ)⁻¹ * (δ ^ 3 * Δf ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ 9 * Real.sqrt (m + 1)))) *
        (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) =
        (3 : ℝ) / 2 ^ 19 * (δ * (Δf / M) * ((m + 1 : ℝ) ^ 4 / (m + 1 : ℝ) ^ 9)) := by
      field_simp [hδ.ne', hΔf.ne', hM.ne', hm_pos.ne', hsq_pos.ne']; norm_num
    have hdiv_M : Δf / M ≤ 2 := (div_le_iff₀ hM).mpr h2M
    calc T₀ * ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1))
        ≤ (3 : ℝ) / 2 ^ 19 * (δ * (Δf / M) * ((m + 1 : ℝ) ^ 4 / (m + 1 : ℝ) ^ 9)) :=
          hprod_le.trans_eq hsimp
      _ ≤ (3 : ℝ) / 2 ^ 19 * (δ * 2 * (1 / (m + 1 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hdiv_M hδ.le) hm_pow (by positivity)
              (by positivity)) (by positivity)
      _ = (36 : ℝ) / 2 ^ 19 * D := by
          dsimp only [D]; field_simp [hm_pos.ne']; norm_num
      _ ≤ D / 8 := by linarith
  have hT₀_le : T₀ ≤ 1 / (2 * ε * Δf ^ 2) := by
    have h1 : 2 ^ 9 * ε * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) * T₀ ≤ D := by linarith
    have h2 : 2 * ε * Δf ^ 2 * T₀ ≤
        2 ^ 9 * ε * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) * T₀ := by
      have h_coeff : 2 * ε * Δf ^ 2 ≤ 2 ^ 9 * ε * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
        have hm_sq : (1 : ℝ) ≤ (m + 1 : ℝ) * Real.sqrt (m + 1) :=
          one_le_mul_of_one_le_of_one_le hm1 hsq1
        calc 2 * ε * Δf ^ 2 ≤ 2 * ε * (4 * M ^ 2) := mul_le_mul_of_nonneg_left hΔ2 (by positivity)
          _ = 8 * ε * M ^ 2 * 1 := by ring
          _ ≤ 2 ^ 9 * ε * M ^ 2 * ((m + 1 : ℝ) * Real.sqrt (m + 1)) := by
              refine mul_le_mul (by nlinarith [sq_nonneg M]) hm_sq zero_le_one (by positivity)
          _ = 2 ^ 9 * ε * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by ring
      exact mul_le_mul_of_nonneg_right h_coeff hT₀_pos.le
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hT₀_lt_T : T₀ < T := by
    have hlt : 1 / (2 * ε * Δf ^ 2) < 6 / (ε * Δf ^ 2) := by
      have h1 : (1 / 2 : ℝ) < 6 := by norm_num
      calc 1 / (2 * ε * Δf ^ 2) = (1 / 2 : ℝ) * (ε * Δf ^ 2)⁻¹ := by ring
        _ < 6 * (ε * Δf ^ 2)⁻¹ := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 6 / (ε * Δf ^ 2) := by ring
    exact hT₀_le.trans_lt hlt
  have hT_sub_gt : 5 / Δf ^ 2 < ε * (T - T₀) := by
    have h1 : ε * T = 6 / Δf ^ 2 := by dsimp only [T]; field_simp [hε.ne']
    have h2 : ε * T₀ ≤ 1 / (2 * Δf ^ 2) := by
      have := mul_le_mul_of_nonneg_left hT₀_le hε.le
      refine this.trans_eq ?_; field_simp [hε.ne', hΔf.ne']
    have h3 : (5 : ℝ) / Δf ^ 2 < 6 / Δf ^ 2 - 1 / (2 * Δf ^ 2) := by
      have heq : 6 / Δf ^ 2 - 1 / (2 * Δf ^ 2) = (11 / 2 : ℝ) * (Δf ^ 2)⁻¹ := by ring
      rw [heq, show 5 / Δf ^ 2 = 5 * (Δf ^ 2)⁻¹ by ring]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    linarith [show ε * (T - T₀) = ε * T - ε * T₀ by ring]
  have hT_sub_le : ε * (T - T₀) ≤ 6 / Δf ^ 2 := by
    have h1 : ε * T = 6 / Δf ^ 2 := by dsimp only [T]; field_simp [hε.ne']
    have h2 : 0 ≤ ε * T₀ := mul_nonneg hε.le hT₀_pos.le
    linarith [show ε * (T - T₀) = ε * T - ε * T₀ by ring]
  exact ⟨hT₀_pos, hmove_T₀, hT₀_le, hT₀_lt_T, hT_sub_gt, hT_sub_le⟩

private lemma phase2_error_bounds {n m : ℕ} {Δv Δf M ξ δ η ε : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ) :
    let D := δ / (6 * (m + 1 : ℝ) ^ 2)
    let T₀ := (16 / D) * Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2))
    let Δa := D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))
    3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T₀) ≤ Δa / 4 ∧
      2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε ≤ Δa / 4 ∧
      16 * M * Real.sqrt (m + 1) * η / (D / 2) ≤ Δa / 2 ∧
      2 * M * (Real.sqrt (m + 1) + 1) * Δa + Real.sqrt (m + 1) * Δa ^ 2 ≤ D * Δf ^ 2 / 120 := by
  obtain ⟨_, hM, hm1, hm_pos, hsq1, hsq_pos, hsq_sq, hΔ2⟩ := basic_param_setup (m := m) hn hΔf hf
  have hη1 := eta_le_of_hηQ hM hηQ
  have hε1 := eps_le_of_hεQ hM hεQ
  let D : ℝ := δ / (6 * (m + 1 : ℝ) ^ 2)
  have hD_pos : 0 < D := by positivity
  have hD_le1 : D ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < 6 * (m + 1 : ℝ) ^ 2)).mpr (by nlinarith [hm1])
  let T₀ : ℝ := (16 / D) * Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2))
  let Δa : ℝ := D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))
  have hexp_eq : Real.exp (-(D / 16) * T₀) = δ * Δf ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3) := by
    have harg : -(D / 16) * T₀ = -Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2)) := by
      dsimp only [T₀]; field_simp [hD_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hb1 : 3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T₀) ≤ Δa / 4 := by
    rw [hexp_eq]
    have hlhs : 3 * M * Real.sqrt (m + 1) *
        (δ * Δf ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3)) =
        (3 : ℝ) / 2 ^ 16 * (δ * Δf ^ 2 / (M * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1))) := by
      have hm3 : (m + 1 : ℝ) ^ 3 = (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1) ^ 2 := by
        rw [hsq_sq]; ring
      rw [hm3]; field_simp [hM.ne', hm_pos.ne', hsq_pos.ne']
    have hrhs : Δa / 4 =
        (1 : ℝ) / (24 * 2 ^ 9) * (δ * Δf ^ 2 / (M * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1))) := by
      dsimp only [Δa, D]; field_simp [hM.ne', hm_pos.ne', hsq_pos.ne']; norm_num
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hb2 : 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε ≤ Δa / 4 := by
    have hstep := mul_le_mul_of_nonneg_left hε1
      (by positivity : 0 ≤ 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2)
    have hlhs : 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 *
        ((2 ^ 36 : ℝ)⁻¹ * (δ ^ 3 * Δf ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ 9 * Real.sqrt (m + 1)))) =
        (36 : ℝ) / 2 ^ 19 * (δ * Δf ^ 2 / (M * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1))) := by
      dsimp only [D]; field_simp [hM.ne', hδ.ne', hm_pos.ne', hsq_pos.ne']; norm_num
    have hrhs : Δa / 4 =
        (1 : ℝ) / (24 * 2 ^ 9) * (δ * Δf ^ 2 / (M * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1))) := by
      dsimp only [Δa, D]; field_simp [hM.ne', hm_pos.ne', hsq_pos.ne']; norm_num
    refine hstep.trans (hlhs ▸ hrhs ▸ mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hb3 : 16 * M * Real.sqrt (m + 1) * η / (D / 2) ≤ Δa / 2 := by
    have hstep := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη1 (by positivity : 0 ≤ 16 * M * Real.sqrt (m + 1)))
      (by positivity : 0 ≤ D / 2)
    have hlhs : 16 * M * Real.sqrt (m + 1) *
        ((2 ^ 21 : ℝ)⁻¹ * (δ ^ 2 * Δf ^ 2 / (M ^ 2 * (m + 1 : ℝ) ^ 5))) / (D / 2) =
        (192 : ℝ) / 2 ^ 21 * (δ * Δf ^ 2 / (M * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1))) := by
      have hm5 : (m + 1 : ℝ) ^ 5 = (m + 1 : ℝ) ^ 4 * Real.sqrt (m + 1) ^ 2 := by
        rw [hsq_sq]; ring
      dsimp only [D]; rw [hm5]; field_simp [hM.ne', hδ.ne', hm_pos.ne', hsq_pos.ne']; ring
    have hrhs : Δa / 2 =
        (1 : ℝ) / (12 * 2 ^ 9) * (δ * Δf ^ 2 / (M * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1))) := by
      dsimp only [Δa, D]; field_simp [hM.ne', hm_pos.ne', hsq_pos.ne']; norm_num
    refine hstep.trans (hlhs ▸ hrhs ▸ mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hb4 : 2 * M * (Real.sqrt (m + 1) + 1) * Δa + Real.sqrt (m + 1) * Δa ^ 2 ≤
      D * Δf ^ 2 / 120 := by
    have ht1 : 2 * M * (Real.sqrt (m + 1) + 1) * Δa ≤ D * Δf ^ 2 / 128 := by
      have hs : Real.sqrt (m + 1) + 1 ≤ 2 * Real.sqrt (m + 1) := by linarith
      calc 2 * M * (Real.sqrt (m + 1) + 1) * Δa
          ≤ 2 * M * (2 * Real.sqrt (m + 1)) * Δa := by gcongr
        _ = D * Δf ^ 2 / 128 := by
            dsimp only [Δa]; field_simp [hM.ne', hsq_pos.ne']; ring
    have ht2 : Real.sqrt (m + 1) * Δa ^ 2 ≤ D * Δf ^ 2 / 2 ^ 16 := by
      have hD_sq : D ^ 2 ≤ D := by nlinarith
      have hnum : D ^ 2 * Δf ^ 2 ≤ D * (4 * M ^ 2) := mul_le_mul hD_sq hΔ2 (sq_nonneg _) hD_pos.le
      have heq : Real.sqrt (m + 1) * Δa ^ 2 =
          (D ^ 2 * Δf ^ 2) * Δf ^ 2 / (2 ^ 18 * M ^ 2 * Real.sqrt (m + 1)) := by
        dsimp only [Δa]; rw [div_pow, mul_pow, mul_pow, hsq_sq]
        field_simp [hM.ne', hsq_pos.ne']; rw [hsq_sq]
      have hdiv : (D ^ 2 * Δf ^ 2) * Δf ^ 2 / (2 ^ 18 * M ^ 2 * Real.sqrt (m + 1)) ≤
          (D * (4 * M ^ 2)) * Δf ^ 2 / (2 ^ 18 * M ^ 2 * 1) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (sq_nonneg _))
          (by positivity) (by gcongr)
      refine heq.le.trans (hdiv.trans_eq ?_)
      field_simp [hM.ne']; norm_num
    have hDΔ : 0 ≤ D * Δf ^ 2 := by positivity
    linarith
  exact ⟨hb1, hb2, hb3, hb4⟩

private lemma final_loss_diff_bound {n m : ℕ} {Δv Δf M ξ δ ε : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ) :
    let D := δ / (6 * (m + 1 : ℝ) ^ 2)
    let T := 6 / (ε * Δf ^ 2)
    2 * (Real.sqrt (m + 1) * ((6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) + M) *
      (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T) +
        2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε)) ≤ ξ / 2 := by
  obtain ⟨_, hM, hm1, hm_pos, hsq1, hsq_pos, hsq_sq, hΔ2⟩ := basic_param_setup (m := m) hn hΔf hf
  have hε2 : ε ≤ (2 ^ 36 : ℝ)⁻¹ * (δ ^ 2 * ξ /
      (M ^ 4 * (m + 1 : ℝ) ^ 8 * Real.sqrt (m + 1))) := by
    have h1 := hεQ.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [rpow_seventeen_halves_eq] at h1
    refine h1.trans_eq ?_; field_simp [hM.ne', hm_pos.ne', hsq_pos.ne']
  let D : ℝ := δ / (6 * (m + 1 : ℝ) ^ 2)
  let T : ℝ := 6 / (ε * Δf ^ 2)
  have hpref : 2 * (Real.sqrt (m + 1) * ((6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) + M)) ≤
      14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
    have h1 : (6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) + M ≤ 7 * M * (m + 1 : ℝ) := by
      rw [show (6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) =
        6 * M * Real.sqrt (m + 1) ^ 2 by ring, hsq_sq]
      nlinarith
    calc 2 * (Real.sqrt (m + 1) * ((6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) + M))
        ≤ 2 * (Real.sqrt (m + 1) * (7 * M * (m + 1 : ℝ))) := by gcongr
      _ = 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by ring
  have hexp_inv : Real.exp (-(D / 16) * T) ≤
      16 * (m + 1 : ℝ) ^ 2 * Δf ^ 2 * ε / δ := by
    let x : ℝ := (D / 16) * T
    have hx_pos : 0 < x := by dsimp only [x, D, T]; positivity
    have hx_le : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hrec : Real.exp (-x) ≤ x⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hx_pos hx_le
    have hxeq : x⁻¹ = 16 * (m + 1 : ℝ) ^ 2 * Δf ^ 2 * ε / δ := by
      dsimp only [x, D, T]; field_simp [hδ.ne', hΔf.ne', hε.ne', hm_pos.ne']
    simpa [x, neg_mul] using hrec.trans_eq hxeq
  have ht1 : 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
      (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T)) ≤ ξ / 4 := by
    have hm_pow : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 4 * Real.sqrt (m + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hsq1
    calc 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
          (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T))
        ≤ 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
            (3 * M * Real.sqrt (m + 1) * (16 * (m + 1 : ℝ) ^ 2 * Δf ^ 2 * ε / δ)) := by
          gcongr
      _ ≤ 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
            (3 * M * Real.sqrt (m + 1) * (16 * (m + 1 : ℝ) ^ 2 * Δf ^ 2 *
              ((2 ^ 36 : ℝ)⁻¹ * (δ ^ 2 * ξ /
                (M ^ 4 * (m + 1 : ℝ) ^ 8 * Real.sqrt (m + 1)))) / δ)) := by
          gcongr
      _ = 672 * (2 ^ 36 : ℝ)⁻¹ * (δ * (Δf ^ 2 / M ^ 2) *
            (1 / ((m + 1 : ℝ) ^ 4 * Real.sqrt (m + 1)))) * ξ := by
          have hm8 : (m + 1 : ℝ) ^ 8 = (m + 1 : ℝ) ^ 7 * Real.sqrt (m + 1) ^ 2 := by
            rw [hsq_sq]; ring
          rw [hm8]; field_simp [hM.ne', hδ.ne', hm_pos.ne', hsq_pos.ne']; ring
      _ ≤ 672 * (2 ^ 36 : ℝ)⁻¹ * (1 * 4 * 1) * ξ := by
          have h4 : Δf ^ 2 / M ^ 2 ≤ 4 := (div_le_iff₀ (sq_pos_of_pos hM)).mpr (by linarith)
          have h5 : 1 / ((m + 1 : ℝ) ^ 4 * Real.sqrt (m + 1)) ≤ 1 :=
            (div_le_one (by positivity)).mpr hm_pow
          have h12 : δ * (Δf ^ 2 / M ^ 2) ≤ 1 * 4 := mul_le_mul hδ1 h4 (by positivity) zero_le_one
          have h123 : δ * (Δf ^ 2 / M ^ 2) * (1 / ((m + 1 : ℝ) ^ 4 * Real.sqrt (m + 1))) ≤
              1 * 4 * 1 := mul_le_mul h12 h5 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h123 (by positivity)) hξ.le
      _ ≤ ξ / 4 := by linarith
  have ht2 : 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
      (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε) ≤ ξ / 4 := by
    calc 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
          (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε)
        ≤ 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
            (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 *
              ((2 ^ 36 : ℝ)⁻¹ * (δ ^ 2 * ξ /
                (M ^ 4 * (m + 1 : ℝ) ^ 8 * Real.sqrt (m + 1))))) := by
          gcongr
      _ = 504 * (2 ^ 19 : ℝ)⁻¹ * ξ := by
          dsimp only [D]; field_simp [hM.ne', hδ.ne', hm_pos.ne', hsq_pos.ne']; norm_num
      _ ≤ ξ / 4 := by linarith
  calc 2 * (Real.sqrt (m + 1) * ((6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) + M) *
        (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T) +
          2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε))
      = 2 * (Real.sqrt (m + 1) * ((6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) + M)) *
          (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T) +
            2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε) := by ring
    _ ≤ (14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1)) *
          (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T) +
            2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε) :=
        mul_le_mul_of_nonneg_right hpref (by positivity)
    _ = 14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
          (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T)) +
        14 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) *
          (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε) := by ring
    _ ≤ ξ / 4 + ξ / 4 := add_le_add ht1 ht2
    _ = ξ / 2 := by ring

/-! ## 2. Phase-1 to `InitGood` Bridge (`main.tex:1424-1437`) -/

private lemma no_neuron_on_breakpoint_of_isGoodInit {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η D : ℝ} (hη : 0 ≤ η) (hD : 2 * η < D)
    {u₀ : PosVec m} (hu : IsGoodInit hf η D u₀) (i : Fin (n + 1)) (j : Fin m) :
    u₀ j ≠ targetBreakpoints hf i := by
  intro heq
  obtain ⟨hu_cube, _, hu_gap, hu_sym⟩ := isGoodInit_iff.mp hu
  have hv : u₀ ∈ validPosSet η := mem_validPosSet_iff.mpr ⟨hu_cube, hD.trans_le hu_gap⟩
  have h01 := coord_mem_Ioo_of_mem_validPosSet hη hv j
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rw [show i = 0 from Fin.ext hi0, targetBreakpoints_zero hf] at heq; linarith [h01.1]
  rcases eq_or_lt_of_le (Fin.is_le i) with hin | hin
  · rw [show i = Fin.last n from Fin.ext hin, targetBreakpoints_last hf] at heq; linarith [h01.2]
  obtain ⟨_, hjL_eq, _, hjL_max⟩ := exists_eq_leftFlankPos ⟨j, heq.le⟩
  obtain ⟨_, hjR_eq, _, hjR_min⟩ := exists_eq_rightFlankPos ⟨j, heq.ge⟩
  have hL := le_antisymm (leftFlankPos_le_of_nonneg (targetBreakpoints_mem_Icc hf i).1)
    (by linarith [hjL_eq ▸ hjL_max j heq.le])
  have hR := le_antisymm (by linarith [hjR_eq ▸ hjR_min j heq.ge])
    (le_rightFlankPos_of_le_one (targetBreakpoints_mem_Icc hf i).2)
  have hsym := hu_sym i (Nat.pos_of_ne_zero hi0) hin
  rw [hL, hR, show targetBreakpoints hf i + targetBreakpoints hf i -
    2 * targetBreakpoints hf i = 0 by ring, abs_zero] at hsym; linarith

private lemma flankPos_eq_of_strictMono_adj {m : ℕ} {p : Equiv.Perm (Fin m)} {w : PosVec m}
    (hw_mono : StrictMono (fun k : Fin m ↦ w (p k))) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {k₁ k₂ : Fin m} (hk : k₁.1 + 1 = k₂.1) (h1 : w (p k₁) < v) (h2 : v < w (p k₂)) :
    leftFlankPos w v = w (p k₁) ∧ rightFlankPos w v = w (p k₂) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j', hj'_eq, _, hj'_max⟩ := exists_eq_leftFlankPos (x := v) ⟨p k₁, h1.le⟩
    rw [← hj'_eq]; refine le_antisymm ?_ (hj'_max _ h1.le)
    obtain ⟨k', hk'⟩ := p.surjective j'; rw [← hk']
    have hk'_lt := hw_mono.lt_iff_lt.mp
      ((hk' ▸ hj'_eq.symm ▸ leftFlankPos_le_of_nonneg hv0).trans_lt h2)
    exact hw_mono.monotone (Fin.le_def.mpr (by have := Fin.lt_def.mp hk'_lt; omega))
  · obtain ⟨j', hj'_eq, _, hj'_min⟩ := exists_eq_rightFlankPos (x := v) ⟨p k₂, h2.le⟩
    rw [← hj'_eq]; refine le_antisymm (hj'_min _ h2.le) ?_
    obtain ⟨k', hk'⟩ := p.surjective j'; rw [← hk']
    have hk'_gt := hw_mono.lt_iff_lt.mp
      (h1.trans_le (hk' ▸ hj'_eq.symm ▸ le_rightFlankPos_of_le_one hv1))
    exact hw_mono.monotone (Fin.le_def.mpr (by have := Fin.lt_def.mp hk'_gt; omega))

private lemma phase1_to_initGood {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η D T₀ : ℝ}
    (hη : 0 < η) (hD : 32 * η ≤ D) {u₀ : PosVec m} (hu₀ : IsGoodInit hf η D u₀)
    {u : ℝ → PosVec m} (hT₀ : 0 ≤ T₀) (hu0_eq : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T₀))
    (hu_valid : ∀ s ∈ Icc 0 T₀, u s ∈ validPosSet η)
    (hmove : ∀ j : Fin m, |u T₀ j - u₀ j| ≤ D / 8) :
    InitGood hf η (3 / 4 * D) (u T₀) := by
  classical
  have hD_pos : 0 < D := by linarith
  have h2η_D : 2 * η < D := by linarith
  have hno := no_neuron_on_breakpoint_of_isGoodInit hf hη.le h2η_D hu₀
  obtain ⟨_, hu₀_cnt, hu₀_gap, hu₀_sym⟩ := isGoodInit_iff.mp hu₀
  let u₁ := u T₀
  have hu₁_cube : u₁ ∈ unitCubePos m := (mem_validPosSet_iff.mp (hu_valid T₀ ⟨hT₀, le_rfl⟩)).1
  have hgap₁ : 3 / 4 * D ≤ neuronGap η u₁ := by
    have hdiff := abs_neuronGap_sub_le_of_coord_le η (by positivity : 0 ≤ D / 8) hmove
    linarith [(abs_sub_le_iff.mp hdiff).2]
  let p := sortedPosPerm u₀
  have hp_mono : StrictMono (fun k : Fin m ↦ u₀ (p k)) :=
    strictMono_sorted_apply (validPosSet_subset_zero hη.le (hu_valid 0 ⟨le_rfl, hT₀⟩) |>
      fun h ↦ hu0_eq ▸ h)
  have hu₁_mono : StrictMono (fun k : Fin m ↦ u₁ (p k)) := fun k₁ k₂ hk ↦ by
    simpa [p, u₁, hu0_eq] using strictMono_sorted_on_Icc hu_cont
      (fun s hs ↦ validPosSet_subset_zero hη.le (hu_valid s hs)) ⟨hT₀, le_rfl⟩ hk
  have hcnt₁ : ∀ r : Fin n, 4 ≤ (Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc < u₁ j ∧ u₁ j < targetBreakpoints hf r.succ).card := by
    intro r
    let Sr : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ
    have hSr_eq : Sr = Finset.univ.filter fun j : Fin m ↦
        targetBreakpoints hf r.castSucc ≤ u₀ j ∧ u₀ j ≤ targetBreakpoints hf r.succ := by
      ext j; simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩, fun ⟨h1, h2⟩ ↦
        ⟨lt_of_le_of_ne h1 (hno r.castSucc j).symm, lt_of_le_of_ne h2 (hno r.succ j)⟩⟩
    have hSr_card : 6 ≤ Sr.card := by
      simpa [hSr_eq, pieceNeuronCount_apply] using hu₀_cnt r
    have hSr_ne : Sr.Nonempty := Finset.card_pos.mp (by omega)
    let Kr : Finset (Fin m) := Sr.image p.symm
    have hKr_ne : Kr.Nonempty := hSr_ne.image p.symm
    let jmin := p (Kr.min' hKr_ne)
    let jmax := p (Kr.max' hKr_ne)
    let Sr' := (Sr.erase jmin).erase jmax
    have hjmin_mem : jmin ∈ Sr := by
      rcases Finset.mem_image.mp (Kr.min'_mem hKr_ne) with ⟨j, hj, hjk⟩
      simpa [jmin, ← hjk] using hj
    have hjmax_mem : jmax ∈ Sr := by
      rcases Finset.mem_image.mp (Kr.max'_mem hKr_ne) with ⟨j, hj, hjk⟩
      simpa [jmax, ← hjk] using hj
    have hSr'_card : 4 ≤ Sr'.card := by
      have h1 : Sr.card - 1 ≤ (Sr.erase jmin).card := Finset.pred_card_le_card_erase
      have h2 : (Sr.erase jmin).card - 1 ≤ ((Sr.erase jmin).erase jmax).card :=
        Finset.pred_card_le_card_erase
      dsimp only [Sr']; omega
    have hsub : Sr' ⊆ Finset.univ.filter fun j : Fin m ↦
        targetBreakpoints hf r.castSucc < u₁ j ∧ u₁ j < targetBreakpoints hf r.succ := by
      intro j hj
      have hj_ne_max : j ≠ jmax := (Finset.mem_erase.mp hj).1
      have hj_er : j ∈ Sr.erase jmin := (Finset.mem_erase.mp hj).2
      have hj_ne_min : j ≠ jmin := (Finset.mem_erase.mp hj_er).1
      have hj_mem : j ∈ Sr := (Finset.mem_erase.mp hj_er).2
      have hk_mem : p.symm j ∈ Kr := Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩
      have hk_lt_min : Kr.min' hKr_ne < p.symm j :=
        lt_of_le_of_ne (Kr.min'_le _ hk_mem) fun h ↦ hj_ne_min (by simp [jmin, h])
      have hk_lt_max : p.symm j < Kr.max' hKr_ne :=
        lt_of_le_of_ne (Kr.le_max' _ hk_mem) fun h ↦ hj_ne_max (by simp [jmax, ← h])
      have hu_lt_min : u₀ jmin < u₀ j := by simpa [jmin] using hp_mono hk_lt_min
      have hu_lt_max : u₀ j < u₀ jmax := by simpa [jmax] using hp_mono hk_lt_max
      have hg_min := le_neuronGap_iff.mp hu₀_gap j.castSucc.succ jmin.castSucc.succ
        fun h ↦ hj_ne_min (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h))
      have hg_max := le_neuronGap_iff.mp hu₀_gap jmax.castSucc.succ j.castSucc.succ
        fun h ↦ hj_ne_max (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)).symm
      simp only [extPos_castSucc_succ] at hg_min hg_max
      rw [abs_of_pos (sub_pos.mpr hu_lt_min)] at hg_min
      rw [abs_of_pos (sub_pos.mpr hu_lt_max)] at hg_max
      have hjmin_ioo := (Finset.mem_filter.mp hjmin_mem).2
      have hjmax_ioo := (Finset.mem_filter.mp hjmax_mem).2
      have hm := abs_le.mp (hmove j)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, by linarith⟩
    exact hSr'_card.trans (Finset.card_le_card hsub)
  refine initGood_iff.mpr ⟨hu₁_cube, hcnt₁, hgap₁, fun i hi0 hin ↦ ?_⟩
  let v := targetBreakpoints hf i
  by_cases hhit : ∃ j : Fin m, u₁ j = v
  · exact Or.inr hhit
  · push Not at hhit
    left
    have hv := targetBreakpoints_mem_Icc hf i
    let SL : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ u₀ (p k) < v
    let c := SL.card
    have hc_iff : ∀ k : Fin m, u₀ (p k) < v ↔ k.1 < c := fun k ↦ by
      refine ⟨fun hk ↦ ?_, fun hk ↦ by_contra fun hge ↦ ?_⟩
      · have hsub : Finset.Iic k ⊆ SL := fun k' hk' ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hp_mono.monotone (Finset.mem_Iic.mp hk')).trans_lt hk⟩
        have hle := (Finset.card_le_card hsub).trans_eq rfl
        rw [Fin.card_Iic] at hle; exact hle
      · have hsub : SL ⊆ Finset.Iio k := fun k' hk' ↦ Finset.mem_Iio.mpr
          (hp_mono.lt_iff_lt.mp ((Finset.mem_filter.mp hk').2.trans_le (not_lt.mp hge)))
        have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k)
        omega
    have hL6 : 6 ≤ c := by
      let iL : Fin n := ⟨i.1 - 1, by omega⟩
      have hiL_succ : targetBreakpoints hf iL.succ = v :=
        congrArg (targetBreakpoints hf) (Fin.ext (by simp [iL]; omega))
      have hle : pieceNeuronCount hf u₀ iL ≤ c := by
        rw [pieceNeuronCount_apply]
        refine Finset.card_le_card_of_injOn p.symm (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ p.symm.injective h)
        have hj2 := (Finset.mem_filter.mp hj).2.2
        rw [hiL_succ] at hj2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [p] using lt_of_le_of_ne hj2 (hno i j)⟩)
      exact (hu₀_cnt iL).trans hle
    have hR6 : c + 6 ≤ m := by
      let iR : Fin n := ⟨i.1, hin⟩
      have hiR_cast : targetBreakpoints hf iR.castSucc = v := rfl
      have hle : pieceNeuronCount hf u₀ iR ≤
          (Finset.univ.filter fun k : Fin m ↦ ¬ u₀ (p k) < v).card := by
        rw [pieceNeuronCount_apply]
        refine Finset.card_le_card_of_injOn p.symm (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ p.symm.injective h)
        have hj1 := (Finset.mem_filter.mp hj).2.1
        rw [hiR_cast] at hj1
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [p] using hj1⟩)
      have hsum := Finset.card_filter_add_card_filter_not (fun k : Fin m ↦ u₀ (p k) < v)
        (s := Finset.univ)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      change c + (Finset.univ.filter fun k : Fin m ↦ ¬ u₀ (p k) < v).card = m at hsum
      have := hu₀_cnt iR
      omega
    let kLL : Fin m := ⟨c - 2, by omega⟩
    let kL : Fin m := ⟨c - 1, by omega⟩
    let kR : Fin m := ⟨c, by omega⟩
    let kRR : Fin m := ⟨c + 1, by omega⟩
    have hu₀_L : u₀ (p kL) < v := (hc_iff kL).mpr (by simp [kL]; omega)
    have hu₀_R : v < u₀ (p kR) :=
      lt_of_le_of_ne (not_lt.mp ((hc_iff kR).not.mpr (by simp [kR]))) (hno i (p kR)).symm
    have hgap_LL := le_neuronGap_iff.mp hu₀_gap (p kL).castSucc.succ (p kLL).castSucc.succ
      fun h ↦ by
        have hval := congrArg Fin.val (p.injective (Fin.ext
          (by simpa [Fin.ext_iff] using congrArg Fin.val h)))
        simp [kL, kLL] at hval; omega
    have hgap_RR := le_neuronGap_iff.mp hu₀_gap (p kRR).castSucc.succ (p kR).castSucc.succ
      fun h ↦ by
        have hval := congrArg Fin.val (p.injective (Fin.ext
          (by simpa [Fin.ext_iff] using congrArg Fin.val h)))
        simp [kRR, kR] at hval
    simp only [extPos_castSucc_succ] at hgap_LL hgap_RR
    rw [abs_of_pos (sub_pos.mpr (hp_mono (Fin.lt_def.mpr (by simp [kLL, kL]; omega))))] at hgap_LL
    rw [abs_of_pos (sub_pos.mpr (hp_mono (Fin.lt_def.mpr (by simp [kR, kRR]))))] at hgap_RR
    have hm_LL := abs_le.mp (hmove (p kLL))
    have hm_L := abs_le.mp (hmove (p kL))
    have hm_R := abs_le.mp (hmove (p kR))
    have hm_RR := abs_le.mp (hmove (p kRR))
    have hu₁_LL : u₁ (p kLL) < v - 7 / 8 * D := by linarith
    have hu₁_RR : v + 7 / 8 * D < u₁ (p kRR) := by linarith
    rcases lt_or_gt_of_ne (hhit (p kL)) with hL_lt | hL_gt
    · rcases lt_or_gt_of_ne (hhit (p kR)) with hR_lt | hR_gt
      · obtain ⟨hfl, hfr⟩ := flankPos_eq_of_strictMono_adj hu₁_mono hv.1 hv.2 (k₂ := kRR)
          (by simp [kR, kRR]) hR_lt (by linarith)
        rw [hfl, hfr]
        have hpos : 3 / 4 * D < u₁ (p kRR) + u₁ (p kR) - 2 * v := by linarith
        simpa [v] using hpos.le.trans (le_abs_self _)
      · obtain ⟨hfl₀, hfr₀⟩ := flankPos_eq_of_strictMono_adj hp_mono hv.1 hv.2
          (by simp [kL, kR]; omega) hu₀_L hu₀_R
        obtain ⟨hfl₁, hfr₁⟩ := flankPos_eq_of_strictMono_adj hu₁_mono hv.1 hv.2
          (by simp [kL, kR]; omega) hL_lt hR_gt
        have hsym₀ := hu₀_sym i hi0 hin
        rw [hfl₀, hfr₀] at hsym₀
        rw [hfl₁, hfr₁]
        have hdiff : |(u₁ (p kR) + u₁ (p kL) - 2 * targetBreakpoints hf i) -
            (u₀ (p kR) + u₀ (p kL) - 2 * targetBreakpoints hf i)| ≤ D / 4 := by
          rw [show (u₁ (p kR) + u₁ (p kL) - 2 * targetBreakpoints hf i) -
              (u₀ (p kR) + u₀ (p kL) - 2 * targetBreakpoints hf i) =
              (u₁ (p kR) - u₀ (p kR)) + (u₁ (p kL) - u₀ (p kL)) by ring]
          exact (abs_add_le _ _).trans (by linarith [hmove (p kR), hmove (p kL)])
        have htri := abs_sub_abs_le_abs_sub
          (u₀ (p kR) + u₀ (p kL) - 2 * targetBreakpoints hf i)
          (u₁ (p kR) + u₁ (p kL) - 2 * targetBreakpoints hf i)
        rw [abs_sub_comm (u₀ (p kR) + u₀ (p kL) - 2 * targetBreakpoints hf i)] at htri
        linarith
    · have hR_gt : v < u₁ (p kR) :=
        hL_gt.trans (hu₁_mono (Fin.lt_def.mpr (by simp [kL, kR]; omega)))
      obtain ⟨hfl, hfr⟩ := flankPos_eq_of_strictMono_adj hu₁_mono hv.1 hv.2 (k₁ := kLL)
        (by simp [kLL, kL]; omega) (by linarith) hL_gt
      rw [hfl, hfr]
      have hneg : u₁ (p kL) + u₁ (p kLL) - 2 * v < -(3 / 4 * D) := by linarith
      simpa [v] using (by linarith : 3 / 4 * D ≤ -(u₁ (p kL) + u₁ (p kLL) - 2 * v)).trans
        (neg_le_abs _)

/-! ## 3. Local Trap Bootstrap, Time-Rescaling, and Compact-Exit Survival -/

private lemma coord_abs_sub_le_of_norm_deriv_le {m : ℕ} {σ : ℝ → ℝ} {η ε fStar_t1 C : ℝ}
    {fStar : ℝ → ℝ} {a₀ : WeightVec m} {u₀ : PosVec m} {sol : ℝ → WeightVec m × PosVec m}
    (hε : 0 ≤ ε)
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (a₀, u₀) fStar_t1 sol)
    (hgrad : ∀ r ∈ Icc 0 fStar_t1,
      ‖gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2‖ ≤ C)
    {s : ℝ} (hs : s ∈ Icc 0 fStar_t1) (j : Fin m) :
    |(sol s).2 j - u₀ j| ≤ s * (ε * C) := by
  let f : ℝ → ℝ := fun r ↦ (sol r).2 j
  have hsub : Icc 0 s ⊆ Icc 0 fStar_t1 := Icc_subset_Icc_right hs.2
  have hf_cont : ContinuousOn f (Icc 0 s) :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_continuousOn
      (continuous_snd.comp_continuousOn (hsol.continuousOn.mono hsub))
  let Lproj : WeightVec m × PosVec m →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (WeightVec m) (PosVec m))
  have hf_deriv : ∀ r ∈ Ioo 0 s, HasDerivWithinAt f
      ((-ε • gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2) j) (Icc 0 s) r :=
    fun r hr ↦ by
      have hd := (hsol.hasDerivWithinAt (hsub (Ioo_subset_Icc_self hr))).mono hsub
      rw [gfVectorField_apply] at hd
      exact (Lproj.hasFDerivAt.comp_hasDerivWithinAt r hd).congr_deriv rfl
  have hbd : ∀ r ∈ Ioo 0 s,
      |(-ε • gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2) j| ≤ ε * C :=
    fun r hr ↦ by
      have hr1 := hsub (Ioo_subset_Icc_self hr)
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg hε]
      have hcoord : |gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2 j| ≤
          ‖gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2) j
      exact mul_le_mul_of_nonneg_left (hcoord.trans (hgrad r hr1)) hε
  have h_upper : f s - f 0 ≤ (ε * C) * s := by
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦ (-ε • gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2) j -
        ε * C) (convex_Icc 0 s) (hf_cont.sub (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact ((hf_deriv r hr).sub
          (((hasDerivWithinAt_id r (Icc 0 s)).const_mul (ε * C)).congr_deriv
            (mul_one _))).mono interior_subset)
      (fun r hr ↦ by rw [interior_Icc] at hr; linarith [(abs_le.mp (hbd r hr)).2])
    have hle := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq, mul_zero, sub_zero] at hle; linarith
  have h_lower : -(f s - f 0) ≤ (ε * C) * s := by
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦ -((-ε • gradient (fun u' ↦ loss σ η fStar (sol r).1 u') (sol r).2) j) -
        ε * C) (convex_Icc 0 s) (hf_cont.neg.sub (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact ((hf_deriv r hr).neg.sub
          (((hasDerivWithinAt_id r (Icc 0 s)).const_mul (ε * C)).congr_deriv
            (mul_one _))).mono interior_subset)
      (fun r hr ↦ by rw [interior_Icc] at hr; linarith [(abs_le.mp (hbd r hr)).1])
    have hle := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, id_eq, mul_zero, sub_zero] at hle
    linarith
  have hf0 : f 0 = u₀ j := congrArg (fun p : WeightVec m × PosVec m ↦ p.2 j) hsol.apply_zero
  rw [show (sol s).2 j - u₀ j = f s - f 0 by simp only [f, hf0]]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasDerivWithinAt_rescaled_snd {m : ℕ} {σ : ℝ → ℝ} {η ε T₀ s_bar t₁ : ℝ}
    {fStar : ℝ → ℝ} {a₀ : WeightVec m} {u₀ : PosVec m} {sol : ℝ → WeightVec m × PosVec m}
    (hε : 0 < ε) (hT₀ : 0 ≤ T₀) (hs_bar : s_bar ≤ t₁)
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (a₀, u₀) t₁ sol) :
    let T_stop := ε * (s_bar - T₀)
    ∀ τ ∈ Icc 0 T_stop,
      HasDerivWithinAt (fun r ↦ (sol (T₀ + r / ε)).2)
        (-gradient (fun u' ↦ loss σ η fStar (sol (T₀ + τ / ε)).1 u') (sol (T₀ + τ / ε)).2)
        (Icc 0 T_stop) τ := by
  intro T_stop τ hτ
  have hmaps : MapsTo (fun r : ℝ ↦ T₀ + r / ε) (Icc 0 T_stop) (Icc 0 t₁) := fun r hr ↦ by
    have h1 : 0 ≤ r / ε := div_nonneg hr.1 hε.le
    have h2 : r / ε ≤ s_bar - T₀ := (div_le_iff₀ hε).mpr (by linarith [hr.2])
    exact ⟨by linarith, by linarith⟩
  have hsol_d := hsol.hasDerivWithinAt (hmaps hτ)
  rw [gfVectorField_apply] at hsol_d
  have hsnd : HasDerivWithinAt (fun r ↦ (sol r).2)
      (-ε • gradient (fun u' ↦ loss σ η fStar (sol (T₀ + τ / ε)).1 u') (sol (T₀ + τ / ε)).2)
      (Icc 0 t₁) (T₀ + τ / ε) :=
    (ContinuousLinearMap.snd ℝ (WeightVec m) (PosVec m)).hasFDerivAt.comp_hasDerivWithinAt
      (T₀ + τ / ε) hsol_d
  have haff : HasDerivAt (fun r : ℝ ↦ T₀ + r / ε) ε⁻¹ τ := by
    simpa [one_div] using ((hasDerivAt_id τ).div_const ε).const_add T₀
  refine (hsnd.scomp τ haff.hasDerivWithinAt hmaps).congr_deriv ?_
  rw [smul_smul, mul_neg, inv_mul_cancel₀ hε.ne', neg_one_smul]

private lemma phase2_pert_bound {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D : ℝ} (hη : 0 < η) (hD_pos : 0 < D)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {a : WeightVec m} {u : PosVec m} (hu : u ∈ validPosSet η) (hgap : D / 2 ≤ neuronGap η u)
    (ha_eta : ‖a - aStar σ η fStar u‖ ≤ (D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))) / 2)
    (hη_half : 16 * M * Real.sqrt (m + 1) * η / (D / 2) ≤
      (D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))) / 2)
    (hgrad_ub : let Δa := D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))
      2 * M * (Real.sqrt (m + 1) + 1) * Δa + Real.sqrt (m + 1) * Δa ^ 2 ≤ D * Δf ^ 2 / 120)
    (j : Fin m) :
    |-gradient (fun u' ↦ loss σ η fStar a u') u j +
        gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar u) u_) u j| ≤ D * Δf ^ 2 / 120 := by
  have hM := nonneg_M_of_mem_pcc hf
  let Δa : ℝ := D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))
  have h_eta_zero : ‖aStar σ η fStar u - aStar σ 0 fStar u‖ ≤ Δa / 2 := by
    have h1 := norm_aStar_sub_zero_le hσ hη.le hf hu
    have h2 : 16 * M * Real.sqrt (m + 1) * η / neuronGap η u ≤
        16 * M * Real.sqrt (m + 1) * η / (D / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hgap
    exact h1.trans (h2.trans hη_half)
  have h_a_zero : ‖a - aStar σ 0 fStar u‖ ≤ Δa := by
    have htri : ‖a - aStar σ 0 fStar u‖ ≤
        ‖a - aStar σ η fStar u‖ + ‖aStar σ η fStar u - aStar σ 0 fStar u‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (a - aStar σ η fStar u)
        (aStar σ η fStar u - aStar σ 0 fStar u)
    change ‖a - aStar σ η fStar u‖ ≤ Δa / 2 at ha_eta
    linarith
  have hsg := abs_gradient_u_sub_aStar_zero_le hσ hη hf hu a j
  rw [show -gradient (fun u' ↦ loss σ η fStar a u') u j +
      gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar u) u_) u j =
      -(gradient (fun u' ↦ loss σ η fStar a u') u j -
        gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar u) u_) u j) by ring, abs_neg]
  have hmono : 2 * M * (Real.sqrt (m + 1) + 1) * ‖a - aStar σ 0 fStar u‖ +
      Real.sqrt (m + 1) * ‖a - aStar σ 0 fStar u‖ ^ 2 ≤
      2 * M * (Real.sqrt (m + 1) + 1) * Δa + Real.sqrt (m + 1) * Δa ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left h_a_zero (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h_a_zero 2) (by positivity))
  exact hsg.trans (hmono.trans hgrad_ub)

private lemma phase2_rescaled_slow_control {n m : ℕ} {Δv Δf M η ε D T₀ s_end t₁ : ℝ}
    {fStar σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (hη : 0 < η) (hΔf : 0 < Δf) (hε : 0 < ε)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hD_pos : 0 < D) (hD1 : D ≤ 1) (h32η : 32 * η ≤ D) (hT₀ : 0 ≤ T₀) (hT₀_lt : T₀ < s_end)
    (hs_end : s_end ≤ t₁) (hT_stop_le : ε * (s_end - T₀) ≤ 6 / Δf ^ 2)
    (hdrift : 2 * η + 2 * (6 / Δf ^ 2) * (D * Δf ^ 2 / 120) +
      (6 / Δf ^ 2) * (2 * η ^ 2 * M ^ 2 / (D / 2) ^ 2) < 3 / 4 * D - D / 2)
    (hb1 : 3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T₀) ≤
      (D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))) / 4)
    (hb2 : 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε ≤
      (D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))) / 4)
    (hb3 : 16 * M * Real.sqrt (m + 1) * η / (D / 2) ≤
      (D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))) / 2)
    (hb4 : let Δa := D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))
      2 * M * (Real.sqrt (m + 1) + 1) * Δa + Real.sqrt (m + 1) * Δa ^ 2 ≤ D * Δf ^ 2 / 120)
    {u₀ : PosVec m} {sol : ℝ → WeightVec m × PosVec m}
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) t₁ sol)
    (hinit₀ : InitGood hf η (3 / 4 * D) (sol T₀).2)
    (hgap_bar : ∀ t ∈ Icc 0 s_end, D / 2 ≤ neuronGap η (sol t).2)
    (hfast : ∀ t ∈ Icc 0 s_end,
      (sol t).2 ∈ validPosSet η ∧
      ‖(sol t).1 - aStar σ η fStar (sol t).2‖ ≤
        3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * t) +
          (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε * (1 - Real.exp (-(D / 16) * t))) :
    D / 2 < neuronGap η (sol s_end).2 ∧
      (5 / Δf ^ 2 < ε * (s_end - T₀) →
        ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
          ∃ j : Fin m, |(sol s_end).2 j - targetBreakpoints hf i| < η) := by
  let T_stop := ε * (s_end - T₀)
  have hT_stop_pos : 0 < T_stop := mul_pos hε (sub_pos.mpr hT₀_lt)
  let u_slow : ℝ → PosVec m := fun τ ↦ (sol (T₀ + τ / ε)).2
  let u'_slow : ℝ → PosVec m := fun τ ↦
    -gradient (fun u' ↦ loss σ η fStar (sol (T₀ + τ / ε)).1 u') (u_slow τ)
  have hu_slow_deriv : ∀ τ ∈ Icc 0 T_stop,
      HasDerivWithinAt u_slow (u'_slow τ) (Icc 0 T_stop) τ :=
    hasDerivWithinAt_rescaled_snd hε hT₀ hs_end hsol
  have hu_slow_cont : ContinuousOn u_slow (Icc 0 T_stop) :=
    fun τ hτ ↦ (hu_slow_deriv τ hτ).continuousWithinAt
  have hu_slow_0 : u_slow 0 = (sol T₀).2 := by dsimp only [u_slow]; rw [zero_div, add_zero]
  let Δa := D * Δf ^ 2 / (2 ^ 9 * M * Real.sqrt (m + 1))
  have hpert : ∀ T_bar ∈ Icc 0 T_stop,
      WeakGoodOn hf hη (by linarith) hinit₀ (D / 2) u_slow T_bar →
      ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
        |u'_slow τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u_slow τ)) u_)
          (u_slow τ) j| ≤ D * Δf ^ 2 / 120 := fun T_bar hT_bar _ τ hτ j ↦ by
    have hτ_stop : τ ∈ Icc 0 T_stop := ⟨hτ.1, hτ.2.trans hT_bar.2⟩
    let t := T₀ + τ / ε
    have ht_ge : T₀ ≤ t := le_add_of_nonneg_right (div_nonneg hτ.1 hε.le)
    have ht_le : t ≤ s_end := by
      have : τ / ε ≤ s_end - T₀ := (div_le_iff₀ hε).mpr (by linarith [hτ_stop.2])
      dsimp only [t]; linarith
    have ht_bar : t ∈ Icc 0 s_end := ⟨hT₀.trans ht_ge, ht_le⟩
    have hf_t := hfast t ht_bar
    have hexp_anti : Real.exp (-(D / 16) * t) ≤ Real.exp (-(D / 16) * T₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1me : 1 - Real.exp (-(D / 16) * t) ≤ 1 := by linarith [Real.exp_pos (-(D / 16) * t)]
    have ha_eta : ‖(sol t).1 - aStar σ η fStar (sol t).2‖ ≤ Δa / 2 := by
      have hM := nonneg_M_of_mem_pcc hf
      have h_first : 3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * t) ≤ Δa / 4 :=
        (mul_le_mul_of_nonneg_left hexp_anti (by positivity)).trans hb1
      have h_second : (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε *
          (1 - Real.exp (-(D / 16) * t)) ≤ Δa / 4 :=
        (mul_le_of_le_one_right (by positivity) h1me).trans hb2
      change ‖(sol t).1 - aStar σ η fStar (sol t).2‖ ≤ Δa / 2
      linarith [hf_t.2]
    have h_eq : u'_slow τ j = -gradient (fun u' ↦ loss σ η fStar (sol t).1 u') (sol t).2 j := by
      simp only [u'_slow, u_slow, t, PiLp.neg_apply]
    rw [h_eq]
    exact phase2_pert_bound hσ hη hD_pos hf hf_t.1 (hgap_bar t ht_bar) ha_eta hb3 hb4 j
  have hctrl := slow_perturbed_trajectory_control hσ hη hΔf (by positivity) hf
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg Δf, hD1]) (by nlinarith [sq_nonneg Δf]) hT_stop_pos.le hT_stop_le
    hdrift hinit₀ hu_slow_0 hu_slow_cont (fun τ hτ ↦ hu_slow_deriv τ ⟨hτ.1.le, hτ.2⟩) hpert
  have hu_end : u_slow T_stop = (sol s_end).2 := by
    dsimp only [u_slow, T_stop]; rw [mul_div_cancel_left₀ _ hε.ne', add_sub_cancel]
  refine ⟨?_, fun hgt ↦ ?_⟩
  · simpa [hu_end] using (hctrl.2.1 T_stop ⟨hT_stop_pos.le, le_rfl⟩).2
  · simpa [hu_end] using hctrl.2.2 hgt

private lemma gf_local_sol_trap {n m : ℕ} {Δv Δf M ξ δ η ε : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ)
    (hε : 0 < ε)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ)
    {u₀ : PosVec m} (hu₀ : IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) u₀)
    {t₁ : ℝ} {sol : ℝ → WeightVec m × PosVec m} (ht₁ : t₁ ≤ 6 / (ε * Δf ^ 2))
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) t₁ sol) :
    let D := δ / (6 * (m + 1 : ℝ) ^ 2)
    ∀ s ∈ Icc 0 t₁, D / 2 < neuronGap η (sol s).2 ∧ (sol s).2 ∈ validPosSet η ∧
      ‖(sol s).1‖ ≤ 6 * M * Real.sqrt (m + 1) := by
  let D := δ / (6 * (m + 1 : ℝ) ^ 2)
  have hD_pos : 0 < D := by positivity
  obtain ⟨⟨h32η, hD_le⟩, hε_fast, _, hdrift⟩ :=
    eta_eps_bounds hn hΔv hΔf hf hξ hδ hδ1 hm hη hηQ hεQ
  obtain ⟨hT₀_pos, hmove_T₀, _, _, _, hT_sub_le⟩ :=
    phase1_time_bounds hn hΔf hf hδ hδ1 hε hεQ
  obtain ⟨hb1, hb2, hb3, hb4⟩ := phase2_error_bounds hn hΔf hf hδ hδ1 hηQ hεQ
  let T₀ := (16 / D) * Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2))
  have hgap_all : ∀ s ∈ Icc 0 t₁, D / 2 < neuronGap η (sol s).2 := by
    by_contra hnot; push Not at hnot
    obtain ⟨s_bad, hs_bad, hbad⟩ := hnot
    let Bad : Set ℝ := {s ∈ Icc 0 t₁ | neuronGap η (sol s).2 ≤ D / 2}
    have hu_cont : ContinuousOn (fun s ↦ (sol s).2) (Icc 0 t₁) :=
      continuous_snd.comp_continuousOn hsol.continuousOn
    have hBad_closed : IsClosed Bad :=
      ((continuous_neuronGap η).comp_continuousOn hu_cont).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hBad_ne : Bad.Nonempty := ⟨s_bad, hs_bad, hbad⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ h ↦ h.1.1⟩
    let s_bar := sInf Bad
    have hs_bar_mem : s_bar ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have hs_bar_pos : 0 < s_bar := lt_of_le_of_ne hs_bar_mem.1.1 fun h0 ↦ by
      have h0' : neuronGap η (sol 0).2 ≤ D / 2 := h0 ▸ hs_bar_mem.2
      rw [show (sol 0).2 = u₀ from congrArg Prod.snd hsol.apply_zero] at h0'
      linarith [(isGoodInit_iff.mp hu₀).2.2.1]
    have hbefore : ∀ s ∈ Ico 0 s_bar, D / 2 < neuronGap η (sol s).2 := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact absurd (csInf_le hBad_bdd ⟨⟨hs.1, hs.2.le.trans hs_bar_mem.1.2⟩, hle⟩)
        (not_le_of_gt hs.2)
    have hgap_bar : ∀ s ∈ Icc 0 s_bar, D / 2 ≤ neuronGap η (sol s).2 := fun s hs ↦ by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact (hbefore s ⟨hs.1, hlt⟩).le
      · have : (𝓝[Ioo 0 s_bar] s_bar).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hs_bar_pos]; infer_instance
        have htend : Tendsto (fun r ↦ neuronGap η (sol r).2) (𝓝[Ioo 0 s_bar] s_bar)
            (𝓝 (neuronGap η (sol s_bar).2)) :=
          ((continuous_neuronGap η).continuousAt.tendsto.comp
            ((hu_cont s_bar hs_bar_mem.1).mono_left (nhdsWithin_mono s_bar
              (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs_bar_mem.1.2)))))
        exact ge_of_tendsto htend
          (mem_of_superset self_mem_nhdsWithin fun r hr ↦ (hbefore r (Ioo_subset_Ico_self hr)).le)
    have hsol_bar := hsol.restrict_Icc hs_bar_pos.le hs_bar_mem.1.2
    have hfast := fastLayerTracking_bounds_of_isLocalForwardODESol hσ hη h32η hε.le hε_fast hf
      (isGoodInit_iff.mp hu₀).1 hsol_bar hgap_bar
    have hmove_le : ∀ {s : ℝ}, s ∈ Icc 0 s_bar → s ≤ T₀ →
        ∀ j : Fin m, |(sol s).2 j - u₀ j| ≤ D / 8 := fun {s} hs hsT₀ j ↦ by
      have hcoord := coord_abs_sub_le_of_norm_deriv_le hε.le hsol_bar
        (fun r hr ↦ (hfast r hr).2.2.2.2.2) hs j
      have hmul : s * (ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1))) ≤
          T₀ * ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) := by
        calc s * (ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)))
            ≤ T₀ * (ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1))) :=
              mul_le_mul_of_nonneg_right hsT₀ (by positivity)
          _ = T₀ * ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) := by ring
      exact hcoord.trans (hmul.trans hmove_T₀)
    by_cases hsT₀ : s_bar ≤ T₀
    · have hdiff := abs_neuronGap_sub_le_of_coord_le η (by positivity : 0 ≤ D / 8)
        (hmove_le ⟨hs_bar_pos.le, le_rfl⟩ hsT₀)
      have hgt : D / 2 < neuronGap η (sol s_bar).2 := by
        linarith [(abs_sub_le_iff.mp hdiff).2, (isGoodInit_iff.mp hu₀).2.2.1]
      linarith [hs_bar_mem.2]
    · push Not at hsT₀
      have hinit₀ : InitGood hf η (3 / 4 * D) (sol T₀).2 :=
        phase1_to_initGood hf hη h32η hu₀ hT₀_pos.le (congrArg Prod.snd hsol.apply_zero)
          (hu_cont.mono (Icc_subset_Icc_right (hsT₀.le.trans hs_bar_mem.1.2)))
          (fun s hs ↦ (hfast s ⟨hs.1, hs.2.trans hsT₀.le⟩).1)
          (hmove_le ⟨hT₀_pos.le, hsT₀.le⟩ le_rfl)
      have hT_stop_le : ε * (s_bar - T₀) ≤ 6 / Δf ^ 2 :=
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hs_bar_mem.1.2.trans ht₁) T₀) hε.le).trans
          hT_sub_le
      have hgt := (phase2_rescaled_slow_control hσ hη hΔf hε hf hD_pos (hD_le.trans (by norm_num))
        h32η hT₀_pos.le hsT₀ hs_bar_mem.1.2 hT_stop_le hdrift hb1 hb2 hb3 hb4 hsol hinit₀
        hgap_bar fun t ht ↦ ⟨(hfast t ht).1, (hfast t ht).2.2.1⟩).1
      linarith [hs_bar_mem.2]
  have hfast_all := fastLayerTracking_bounds_of_isLocalForwardODESol hσ hη h32η hε.le hε_fast hf
    (isGoodInit_iff.mp hu₀).1 hsol (fun s hs ↦ (hgap_all s hs).le)
  exact fun s hs ↦ ⟨hgap_all s hs, (hfast_all s hs).1, (hfast_all s hs).2.2.2.2.1⟩

private lemma gf_survival_and_error_of_isGoodInit {n m : ℕ} {Δv Δf M ξ δ η ε : ℝ}
    {fStar σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔv : 0 < Δv)
    (hΔf : 0 < Δf) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ)
    (hε : 0 < ε)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ)
    {u₀ : PosVec m} (hu₀ : IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) u₀) :
    let T := 6 / (ε * Δf ^ 2)
    T ∈ gfMaxInterval σ η ε fStar 0 u₀ ∧
      ∫ x in (0 : ℝ)..1,
        |fStar x - evalNet σ η
          (gfMaxSol σ η ε fStar 0 u₀ T).1
          (gfMaxSol σ η ε fStar 0 u₀ T).2 x| ^ 2 ≤ ξ := by
  let D := δ / (6 * (m + 1 : ℝ) ^ 2)
  let T := 6 / (ε * Δf ^ 2)
  let T₀ := (16 / D) * Real.log (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 3 / (δ * Δf ^ 2))
  have hD_pos : 0 < D := by positivity
  have hM := nonneg_M_of_mem_pcc hf
  have hT_pos : 0 < T := by positivity
  obtain ⟨⟨h32η, hD_le⟩, hε_fast, ⟨h3η, hξ_half⟩, hdrift⟩ :=
    eta_eps_bounds hn hΔv hΔf hf hξ hδ hδ1 hm hη hηQ hεQ
  obtain ⟨hT₀_pos, hmove_T₀, _, hT₀_lt_T, hT_sub_gt, hT_sub_le⟩ :=
    phase1_time_bounds hn hΔf hf hδ hδ1 hε hεQ
  obtain ⟨hb1, hb2, hb3, hb4⟩ := phase2_error_bounds hn hΔf hf hδ hδ1 hηQ hεQ
  have hfinal_diff := final_loss_diff_bound hn hΔf hf hξ hδ hδ1 hε hεQ
  let R_trap : ℝ := max (6 * M * Real.sqrt (m + 1)) (Real.sqrt m)
  let K : Set (WeightVec m × PosVec m) := closedBall (0 : WeightVec m × PosVec m) R_trap
  have hK_comp : IsCompact K := isCompact_closedBall 0 R_trap
  have htrap_mem : ∀ {t₁ : ℝ} {sol : ℝ → WeightVec m × PosVec m},
      t₁ ≤ T → ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) t₁ sol →
      ∀ s ∈ Icc 0 t₁, sol s ∈ K := fun {t₁ sol} ht₁ hsol s hs ↦ by
    have htr := gf_local_sol_trap hσ hn hΔv hΔf hf hξ hδ hδ1 hm hη hηQ hε hεQ hu₀ ht₁ hsol s hs
    have hu_cube : (sol s).2 ∈ unitCubePos m := (mem_validPosSet_iff.mp htr.2.1).1
    have hu_norm : ‖(sol s).2‖ ≤ Real.sqrt m := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin m, ‖(sol s).2 j‖ ^ 2
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hj := mem_unitCubePos_iff.mp hu_cube j
            rw [Real.norm_eq_abs, abs_of_nonneg hj.1, sq_le_one_iff₀ hj.1]; exact hj.2
        _ = m := by simp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (htr.2.2.trans (le_max_left _ _)) (hu_norm.trans (le_max_right _ _))
  have hv_lip : LocallyLipschitzOn (univ : Set (WeightVec m × PosVec m))
      (gfVectorField σ η ε fStar) := locallyLipschitzOn_gfVectorField hσ hη hf ε
  have hT_mem : T ∈ gfMaxInterval σ η ε fStar 0 u₀ := by
    rw [gfMaxInterval_def]
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ (0, u₀)) with
      ⟨sol, hsol, _⟩ | ⟨T_max, _, sol, hS_eq, hsol_ico, _, hexit⟩
    · exact ⟨sol, hsol.restrict_Icc hT_pos.le⟩
    · rw [hS_eq]; refine ⟨hT_pos.le, by_contra fun hle ↦ ?_⟩; push Not at hle
      obtain ⟨t₀, ht₀, hout⟩ := hexit K hK_comp (subset_univ K)
      exact hout t₀ ⟨le_rfl, ht₀.2⟩
        (htrap_mem (ht₀.2.le.trans hle) (hsol_ico.restrict_Icc ht₀.1 ht₀.2) t₀ ⟨ht₀.1, le_rfl⟩)
  have hsol_max : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) T
      (gfMaxSol σ η ε fStar 0 u₀) :=
    (isLocalForwardODESol_maximalForwardSol hv_lip
      (gfMaxInterval_def σ η ε fStar 0 u₀ ▸ hT_mem)).congr
      fun s _ ↦ gfMaxSol_apply σ η ε fStar 0 u₀ s
  have htr_all := gf_local_sol_trap hσ hn hΔv hΔf hf hξ hδ hδ1 hm hη hηQ hε hεQ hu₀ le_rfl
    hsol_max
  have hfast := fastLayerTracking_bounds_of_isLocalForwardODESol hσ hη h32η hε.le hε_fast hf
    (isGoodInit_iff.mp hu₀).1 hsol_max (fun s hs ↦ (htr_all s hs).1.le)
  have hu_cont : ContinuousOn (fun s ↦ (gfMaxSol σ η ε fStar 0 u₀ s).2) (Icc 0 T₀) :=
    continuous_snd.comp_continuousOn (hsol_max.continuousOn.mono (Icc_subset_Icc_right hT₀_lt_T.le))
  have hmove_T₀' : ∀ j : Fin m, |(gfMaxSol σ η ε fStar 0 u₀ T₀).2 j - u₀ j| ≤ D / 8 := fun j ↦ by
    have hcoord := coord_abs_sub_le_of_norm_deriv_le hε.le hsol_max
      (fun r hr ↦ (hfast r hr).2.2.2.2.2) ⟨hT₀_pos.le, hT₀_lt_T.le⟩ j
    rw [← mul_assoc] at hcoord
    exact hcoord.trans hmove_T₀
  have hinit₀ : InitGood hf η (3 / 4 * D) (gfMaxSol σ η ε fStar 0 u₀ T₀).2 :=
    phase1_to_initGood hf hη h32η hu₀ hT₀_pos.le (congrArg Prod.snd hsol_max.apply_zero) hu_cont
      (fun s hs ↦ (htr_all s ⟨hs.1, hs.2.trans hT₀_lt_T.le⟩).2.1) hmove_T₀'
  have hnear : ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      ∃ j : Fin m, |(gfMaxSol σ η ε fStar 0 u₀ T).2 j - targetBreakpoints hf i| < η :=
    (phase2_rescaled_slow_control hσ hη hΔf hε hf hD_pos (hD_le.trans (by norm_num)) h32η
      hT₀_pos.le hT₀_lt_T le_rfl hT_sub_le hdrift hb1 hb2 hb3 hb4 hsol_max hinit₀
      (fun t ht ↦ (htr_all t ht).1.le) fun t ht ↦ ⟨(hfast t ht).1, (hfast t ht).2.2.1⟩).2
      hT_sub_gt
  have hf_T := hfast T ⟨hT_pos.le, le_rfl⟩
  have hsq_aStar : ∫ x in (0 : ℝ)..1,
      (evalNet σ η (aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2)
        (gfMaxSol σ η ε fStar 0 u₀ T).2 x - fStar x) ^ 2 ≤ ξ / 2 :=
    (integral_sq_evalNet_aStar_sub_fStar_le hσ hη.le hf hf_T.1 h3η hnear).trans hξ_half
  have hloss_diff := abs_loss_sub_le hσ hη hf (gfMaxSol σ η ε fStar 0 u₀ T).1
    (aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2) (gfMaxSol σ η ε fStar 0 u₀ T).2
  have hmax_a : max ‖(gfMaxSol σ η ε fStar 0 u₀ T).1‖
      ‖aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2‖ ≤ 6 * M * Real.sqrt (m + 1) :=
    max_le hf_T.2.2.2.2.1 (hf_T.2.1.trans (by nlinarith [Real.sqrt_nonneg (m + 1 : ℝ)]))
  have h1me_T : 1 - Real.exp (-(D / 16) * T) ≤ 1 := by linarith [Real.exp_pos (-(D / 16) * T)]
  have ha_diff_T : ‖(gfMaxSol σ η ε fStar 0 u₀ T).1 -
      aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2‖ ≤
      3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T) +
        2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε := by
    have h_second : (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε *
        (1 - Real.exp (-(D / 16) * T)) ≤ 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε :=
      mul_le_of_le_one_right (by positivity) h1me_T
    linarith [hf_T.2.2.1]
  have h2loss : 2 * |loss σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).1
      (gfMaxSol σ η ε fStar 0 u₀ T).2 -
      loss σ η fStar (aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2)
      (gfMaxSol σ η ε fStar 0 u₀ T).2| ≤ ξ / 2 := by
    have hmul : Real.sqrt (m + 1) *
        (max ‖(gfMaxSol σ η ε fStar 0 u₀ T).1‖
          ‖aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2‖ * Real.sqrt (m + 1) + M) *
        ‖(gfMaxSol σ η ε fStar 0 u₀ T).1 -
          aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2‖ ≤
        Real.sqrt (m + 1) * ((6 * M * Real.sqrt (m + 1)) * Real.sqrt (m + 1) + M) *
          (3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * T) +
            2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε) := by
      gcongr
    exact (mul_le_mul_of_nonneg_left (hloss_diff.trans hmul) zero_le_two).trans hfinal_diff
  have hloss_eq : ∀ a : WeightVec m, 2 * loss σ η fStar a (gfMaxSol σ η ε fStar 0 u₀ T).2 =
      ∫ x in (0 : ℝ)..1,
        |fStar x - evalNet σ η a (gfMaxSol σ η ε fStar 0 u₀ T).2 x| ^ 2 := fun a ↦ by
    rw [loss_apply, show 2 * ((1 / 2 : ℝ) * _) = _ by ring]
    exact intervalIntegral.integral_congr fun x _ ↦ (sq_abs _).symm
  have haStar_eq : 2 * loss σ η fStar (aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2)
      (gfMaxSol σ η ε fStar 0 u₀ T).2 =
      ∫ x in (0 : ℝ)..1,
        (evalNet σ η (aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2)
          (gfMaxSol σ η ε fStar 0 u₀ T).2 x - fStar x) ^ 2 := by
    rw [loss_apply, show 2 * ((1 / 2 : ℝ) * _) = _ by ring]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hle_abs := le_abs_self (loss σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).1
    (gfMaxSol σ η ε fStar 0 u₀ T).2 -
    loss σ η fStar (aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ T).2)
      (gfMaxSol σ η ε fStar 0 u₀ T).2)
  refine ⟨hT_mem, ?_⟩
  rw [← hloss_eq (gfMaxSol σ η ε fStar 0 u₀ T).1]
  linarith [haStar_eq, hsq_aStar, h2loss, hle_abs]

/-! ## 4. Main Theorem and Joint Non-Vacuity Witness -/

/-- Deterministic recovery under a $D$-good initialization with $D = \frac{\delta}{6(m+1)^2}$
and universal constants $C_1 = 2^{-21}$, $C_2 = 2^{-36}$ (`main.tex:1367-1528`). -/
theorem thm_main_of_isGoodInit {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {ξ δ η ε : ℝ}
    (hξ : 0 < ξ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ)
    (hε : 0 < ε)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ)
    {u₀ : PosVec m} (hu₀ : IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) u₀) :
    let T := 6 / (ε * Δf ^ 2)
    T ∈ gfMaxInterval σ η ε fStar 0 u₀ ∧
      ∫ x in (0 : ℝ)..1,
        |fStar x - evalNet σ η
          (gfMaxSol σ η ε fStar 0 u₀ T).1
          (gfMaxSol σ η ε fStar 0 u₀ T).2 x| ^ 2 ≤ ξ :=
  gf_survival_and_error_of_isGoodInit hσ hn hΔv hΔf hf hξ hδ hδ1 hm hη hηQ hε hεQ hu₀

/-- Theorem 1 (`\label{thm:main}`, `main.tex:221-242`, `ENNReal` probability form) with
explicit universal constants $C_1 = 2^{-21}$ and $C_2 = 2^{-36}$. -/
theorem thm_main_ennreal_explicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {ξ δ η ε : ℝ}
    (hξ : 0 < ξ) (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ)
    (hε : 0 < ε)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ)
    {u₀ : Ω → PosVec m}
    (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u₀ ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u₀ ω j) (Icc (0 : ℝ) 1) P volume) :
    let T := 6 / (ε * Δf ^ 2)
    ENNReal.ofReal (1 - δ) ≤ P {ω | T ∈ gfMaxInterval σ η ε fStar 0 (u₀ ω) ∧
      ∫ x in (0 : ℝ)..1,
        |fStar x - evalNet σ η
          (gfMaxSol σ η ε fStar 0 (u₀ ω) T).1
          (gfMaxSol σ η ε fStar 0 (u₀ ω) T).2 x| ^ 2 ≤ ξ} := by
  by_cases hδ1 : δ ≤ 1
  · exact (prob_isGoodInit_ge hn hΔv hf hη.le hδ hm hindep hunif).trans
      (measure_mono fun ω hω ↦ thm_main_of_isGoodInit hσ hn hΔv hΔf hf hξ hδ hδ1 hm hη hηQ hε
        hεQ hω)
  · push Not at hδ1
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact bot_le

/-- Theorem 1 (`\label{thm:main}`, `main.tex:221-242`, `P.real` probability form) with
explicit universal constants $C_1 = 2^{-21}$ and $C_2 = 2^{-36}$. -/
theorem thm_main_explicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {ξ δ η ε : ℝ}
    (hξ : 0 < ξ) (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ 21 : ℝ)⁻¹ / (M ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ)
    (hε : 0 < ε)
    (hεQ : ε ≤ ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ)
    {u₀ : Ω → PosVec m}
    (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u₀ ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u₀ ω j) (Icc (0 : ℝ) 1) P volume) :
    let T := 6 / (ε * Δf ^ 2)
    1 - δ ≤ P.real {ω | T ∈ gfMaxInterval σ η ε fStar 0 (u₀ ω) ∧
      ∫ x in (0 : ℝ)..1,
        |fStar x - evalNet σ η
          (gfMaxSol σ η ε fStar 0 (u₀ ω) T).1
          (gfMaxSol σ η ε fStar 0 (u₀ ω) T).2 x| ^ 2 ≤ ξ} := by
  dsimp only
  by_cases hδ1 : δ ≤ 1
  · rw [Measure.real_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp
      (thm_main_ennreal_explicit hσ hn hΔv hΔf hf hξ hδ hm hη hηQ hε hεQ hindep hunif)
  · push Not at hδ1
    exact (by linarith : 1 - δ ≤ 0).trans (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)

/-- Theorem 1 (`\label{thm:main}`, `main.tex:221-242`): there exist universal constants
$C_1, C_2 > 0$ such that for every admissible target $f^* \in \mathcal{F}_{n, \Delta v, \Delta f,
M}$, admissible activation $\sigma$, precision $\xi > 0$, confidence parameter $\delta > 0$, width
$m \ge \frac{6}{\Delta v} (4 + \log n + \log(1/\delta))$, and thresholds $0 < \eta \le Q_1$,
$0 < \varepsilon \le Q_2$, with probability at least $1 - \delta$ the two-timescale gradient flow
from $a(0) = 0$ and i.i.d. uniform $u(0) \in [0, 1]^m$ exists at least until
$T = \frac{6}{\varepsilon (\Delta f)^2}$ and achieves $L^2([0, 1])$ error at most $\xi$. -/
theorem thm_main {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ}
        {fStar σ : ℝ → ℝ},
        IsAdmissibleActivation σ → 2 ≤ n → 0 < Δv → 0 < Δf →
        fStar ∈ piecewiseConstantClass n Δv Δf M →
        ∀ {ξ δ η ε : ℝ}, 0 < ξ → 0 < δ →
        (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m →
        0 < η →
        η ≤ (C₁ / (M ^ 2 * (m + 1 : ℝ))) *
          min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 4) ξ →
        0 < ε →
        ε ≤ (C₂ * δ ^ 2 / (M ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
          min (δ * Δf ^ 2 / (m + 1 : ℝ)) ξ →
        ∀ {u₀ : Ω → PosVec m},
        ProbabilityTheory.iIndepFun (fun j ω ↦ u₀ ω j) P →
        (∀ j : Fin m, pdf.IsUniform (fun ω ↦ u₀ ω j) (Icc (0 : ℝ) 1) P volume) →
        let T := 6 / (ε * Δf ^ 2)
        1 - δ ≤ P.real {ω | T ∈ gfMaxInterval σ η ε fStar 0 (u₀ ω) ∧
          ∫ x in (0 : ℝ)..1,
            |fStar x - evalNet σ η
              (gfMaxSol σ η ε fStar 0 (u₀ ω) T).1
              (gfMaxSol σ η ε fStar 0 (u₀ ω) T).2 x| ^ 2 ≤ ξ} :=
  ⟨(2 ^ 21 : ℝ)⁻¹, by positivity, (2 ^ 36 : ℝ)⁻¹, by positivity,
    fun {_ _ _ _ _ _ _ _ _} hσ hn hΔv hΔf hf {_ _ _ _} hξ hδ hm hη hηQ hε hεQ {_} hindep
      hunif ↦
      thm_main_explicit hσ hn hΔv hΔf hf hξ hδ hm hη hηQ hε hεQ hindep hunif⟩

/-- Joint non-vacuity witness for Theorem 1 (`thm_main_explicit` and `thm_main_of_isGoodInit`),
instantiating `quinticSigmoid`, `counterexampleTarget` ($\mathcal{F}_{3, 1/3, 1, 1}$),
`uniformPosMeasure 120`, $\xi = 1 / 10$, $\delta = 1 / 2$, $m = 120$, and $\eta = Q_1, \varepsilon =
Q_2$. -/
theorem thm_main_nonvacuity :
    let ξ : ℝ := 1 / 10
    let δ : ℝ := 1 / 2
    let m : ℕ := 120
    let η : ℝ := ((2 ^ 21 : ℝ)⁻¹ / (1 ^ 2 * (m + 1 : ℝ))) *
      min (δ ^ 2 * (1 : ℝ) ^ 2 / (m + 1 : ℝ) ^ 4) ξ
    let ε : ℝ := ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (1 ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
      min (δ * (1 : ℝ) ^ 2 / (m + 1 : ℝ)) ξ
    let T : ℝ := 6 / (ε * (1 : ℝ) ^ 2)
    (1 / 2 : ℝ) ≤ (uniformPosMeasure m).real {u₀ |
      T ∈ gfMaxInterval quinticSigmoid η ε counterexampleTarget 0 u₀ ∧
      ∫ x in (0 : ℝ)..1,
        |counterexampleTarget x - evalNet quinticSigmoid η
          (gfMaxSol quinticSigmoid η ε counterexampleTarget 0 u₀ T).1
          (gfMaxSol quinticSigmoid η ε counterexampleTarget 0 u₀ T).2 x| ^ 2 ≤ ξ} ∧
    ∃ u₀ : PosVec m,
      IsGoodInit counterexampleTarget_mem_piecewiseConstantClass η
        (δ / (6 * (m + 1 : ℝ) ^ 2)) u₀ ∧
      T ∈ gfMaxInterval quinticSigmoid η ε counterexampleTarget 0 u₀ ∧
      ∫ x in (0 : ℝ)..1,
        |counterexampleTarget x - evalNet quinticSigmoid η
          (gfMaxSol quinticSigmoid η ε counterexampleTarget 0 u₀ T).1
          (gfMaxSol quinticSigmoid η ε counterexampleTarget 0 u₀ T).2 x| ^ 2 ≤ ξ := by
  dsimp only
  let ξ : ℝ := 1 / 10
  let δ : ℝ := 1 / 2
  let m : ℕ := 120
  let η : ℝ := ((2 ^ 21 : ℝ)⁻¹ / (1 ^ 2 * (m + 1 : ℝ))) *
    min (δ ^ 2 * (1 : ℝ) ^ 2 / (m + 1 : ℝ) ^ 4) ξ
  let ε : ℝ := ((2 ^ 36 : ℝ)⁻¹ * δ ^ 2 / (1 ^ 4 * (m + 1 : ℝ) ^ (17 / 2 : ℝ))) *
    min (δ * (1 : ℝ) ^ 2 / (m + 1 : ℝ)) ξ
  have hη : 0 < η := by dsimp only [η, δ, ξ, m]; positivity
  have hε : 0 < ε := by dsimp only [ε, δ, ξ, m]; positivity
  have hm : (6 / (1 / 3 : ℝ)) * (4 + Real.log (3 : ℕ) + Real.log (1 / δ)) ≤ m := by
    have hexp : (6 : ℝ) < Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (2.7 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1.le 2
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      linarith
    have hlog6 : Real.log 6 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    have hlog_eq : Real.log (3 : ℕ) + Real.log (1 / δ) = Real.log 6 := by
      dsimp only [δ]
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [add_assoc, hlog_eq]
    have h18 : (6 / (1 / 3 : ℝ)) = 18 := by norm_num
    rw [h18]
    norm_num [m]
    linarith
  have : IsProbabilityMeasure (uniformPosMeasure m) := isProbabilityMeasure_uniformPosMeasure m
  refine ⟨?_, ?_⟩
  · have hmain := thm_main_explicit isAdmissibleActivation_quinticSigmoid (by norm_num : 2 ≤ 3)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1)
      counterexampleTarget_mem_piecewiseConstantClass
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2) hm hη le_rfl hε le_rfl
      (u₀ := id) (iIndepFun_uniformPosMeasure m) (isUniform_uniformPosMeasure m)
    rw [show (1 : ℝ) - δ = 1 / 2 by dsimp only [δ]; norm_num] at hmain
    exact hmain
  · obtain ⟨u₀, hu₀⟩ := exists_isGoodInit (by norm_num : 2 ≤ 3)
      (by norm_num : (0 : ℝ) < 1 / 3) counterexampleTarget_mem_piecewiseConstantClass hη.le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hm
    obtain ⟨hT, herr⟩ := thm_main_of_isGoodInit isAdmissibleActivation_quinticSigmoid
      (by norm_num : 2 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1)
      counterexampleTarget_mem_piecewiseConstantClass
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hm hη le_rfl hε le_rfl hu₀
    exact ⟨u₀, hu₀, hT, herr⟩

end Papers.arxiv_2304_09576
