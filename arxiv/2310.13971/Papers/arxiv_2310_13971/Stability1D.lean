module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aekta Aggarwal, Veerappa Gowda G. D., Sudarshan Kumar K, "A well-balanced second-order finite
volume approximation for a coupled system of granular flow", arXiv:2310.13971 (v2),
https://arxiv.org/abs/2310.13971. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_13971.Schemes1D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of the One-Dimensional Second-Order Finite Volume Scheme

Proves the stability properties of the one-dimensional second-order SSP-RK2 MUSCL scheme
(`rkStep1U`, `rkStep1V`, `secondOrderStepU`, `secondOrderStepV`) for the Hadeler–Kuttler
granular flow system (Aggarwal, Gowda, and Kumar, `arXiv:2310.13971v2`, Section 3, Theorem 1):

1. **Stage-1 and full-step slope bound and standing-layer monotonicity**:
   - Under `0 ≤ θ ≤ 1`, `dx > 0`, `dt ≥ 0`, `|α_i| ≤ 1`, `0 ≤ v_i`, and the CFL condition
     `(dt / dx) * v_i ≤ 1 / 2`, the monotone operator `K₁` satisfies
     `-1 ≤ α_i^{n,*} ≤ 1` (`abs_rkStep1Alpha_le_one`) and `u_{i+1/2}^{n,*} ≥ u_{i+1/2}^n`
     (`rkStep1U_ge`).
2. **Stage-1 rolling-layer nonnegativity**:
   - Under `0 ≤ θ ≤ 1`, `dx > 0`, `dt ≥ 0`, `Monotone B` (from $f \ge 0$), `|α_i| ≤ 1`, `0 ≤ v_i`,
     and the second CFL condition `dt / dx ≤ 1 / 2 - dt` (Theorem 1, Section 3), the stage-1
     update preserves nonnegativity `v_i^{n,*} ≥ 0` (`rkStep1V_nonneg`).
3. **Full SSP-RK2 second-order stability theorem (`secondOrder_stability`)**:
   - Combines both Runge–Kutta stages and the SSP-RK2 convex average (Section 2.2) to prove
     for all $i \in \mathbb{Z}$:
     - (i) `|α_i^{n+1}| ≤ 1` and `u_{i+1/2}^{n+1} ≥ u_{i+1/2}^n ≥ 0`,
     - (ii) `v_i^{n+1} ≥ 0`.
   - Also proves the corresponding stability theorem for the adaptive $\mathrm{SO}\text{-}\Theta$
     scheme (`adaptive_stability`), since $0 \le \Theta_i^n \le 1$ preserves every reconstruction
     and monotonicity estimate.

## Main declarations

- `Papers.arxiv_2310_13971`: `abs_rkStep1Alpha_le_one`, `rkStep1U_ge`, `rkStep1V_nonneg`,
  `secondOrder_stability`, `secondOrder_stability_iter`, `adaptiveStageV_nonneg`,
  `adaptive_stability`.

## Source correspondence

- `arxive.tex` (`arXiv:2310.13971v2`):
  - Section 3, Theorem 1 (lines 569–586), both CFL conditions and conclusions (i)–(ii).

## Formalization Notes

- Theorem 1 states the first CFL condition at time level $n$ (`λ max_i v_i^n ≤ 1/2`),
  while the stage-2 proof invokes the same CFL bound for the intermediate stage `v_i^{n,*}` as
  well (`λ max_i v_i^{n,*} ≤ 1/2`, lines 626–633). We document this intermediate-stage CFL
  condition in `README.md#formalization-notes` along with a compiling counterexample showing that
  the level-$n$ CFL condition alone does not bound stage-2 `λ v_i^{n,*}` when the source $f$ is
  large, and prove `secondOrder_stability` under the sharp condition holding for both `v^n` and
  `v^{n,*}`.
-/

public section

namespace Papers.arxiv_2310_13971

/-! ### 1. Stage-1 Slope Bound, Standing-Layer Monotonicity, and Rolling-Layer Positivity -/

section Stage1

/-- Core monotonicity operator `K₁` for the slope update at cell `i`:
if all four reconstructed interface slopes lie in `[-1, 1]`, the reconstructed rolling values are
nonnegative and satisfy `λ * vL ≤ 1/2` and `λ * vR ≤ 1/2`, then
`|(aL + aR) / 2 - λ * (G(aL, vL, aRp, vRp) - G(aLm, vLm, aR, vR))| ≤ 1`. -/
private lemma abs_K1_le_one {lam aLm aR aL aRp vLm vR vL vRp : ℝ}
    (hlam : 0 ≤ lam)
    (haLm : |aLm| ≤ 1) (haR : |aR| ≤ 1) (haL : |aL| ≤ 1) (haRp : |aRp| ≤ 1)
    (hvLm : 0 ≤ vLm) (hvR : 0 ≤ vR) (hvL : 0 ≤ vL) (hvRp : 0 ≤ vRp)
    (hcflL : lam * vL ≤ 1 / 2) (hcflR : lam * vR ≤ 1 / 2) :
    |(aL + aR) / 2 - lam * (fluxG aL vL aRp vRp - fluxG aLm vLm aR vR)| ≤ 1 := by
  have haLm1 := abs_le.mp haLm
  have haR1 := abs_le.mp haR
  have haL1 := abs_le.mp haL
  have haRp1 := abs_le.mp haRp
  rw [abs_le]
  constructor
  · -- Lower bound: compare with all slopes = -1, where G(-1, ·, -1, ·) = 0
    have hG1 : fluxG aL vL aRp vRp - fluxG (-1) vL (-1) vRp ≤ vL * (aL - (-1)) := by
      have hstep1 : fluxG aL vL aRp vRp ≤ fluxG aL vL (-1) vRp :=
        fluxG_antitone_right hvRp haRp1.1
      have hstep2 : fluxG aL vL (-1) vRp - fluxG (-1) vL (-1) vRp ≤ vL * (aL - (-1)) :=
        fluxG_sub_le_left hvL haL1.1
      linarith
    have hG2 : fluxG (-1) vLm (-1) vR - fluxG aLm vLm aR vR ≤ vR * (aR - (-1)) := by
      have hstep1 : fluxG (-1) vLm aR vR ≤ fluxG aLm vLm aR vR :=
        fluxG_mono_left hvLm haLm1.1
      have hstep2 : fluxG (-1) vLm (-1) vR - fluxG (-1) vLm aR vR ≤ vR * (aR - (-1)) :=
        fluxG_sub_le_right hvR haR1.1
      linarith
    have hG0L : fluxG (-1) vL (-1) vRp = 0 := fluxG_neg_one_neg_one hvL
    have hG0R : fluxG (-1) vLm (-1) vR = 0 := fluxG_neg_one_neg_one hvLm
    have hdiff : fluxG aL vL aRp vRp - fluxG aLm vLm aR vR ≤
        vL * (aL + 1) + vR * (aR + 1) := by linarith
    have hmul : lam * (fluxG aL vL aRp vRp - fluxG aLm vLm aR vR) ≤
        lam * vL * (aL + 1) + lam * vR * (aR + 1) := by
      have := mul_le_mul_of_nonneg_left hdiff hlam
      linarith
    have h1 : lam * vL * (aL + 1) ≤ (1 / 2 : ℝ) * (aL + 1) :=
      mul_le_mul_of_nonneg_right hcflL (by linarith)
    have h2 : lam * vR * (aR + 1) ≤ (1 / 2 : ℝ) * (aR + 1) :=
      mul_le_mul_of_nonneg_right hcflR (by linarith)
    linarith
  · -- Upper bound: compare with all slopes = 1, where G(1, ·, 1, ·) = 0
    have hG1 : fluxG 1 vL 1 vRp - fluxG aL vL aRp vRp ≤ vL * (1 - aL) := by
      have hstep1 : fluxG aL vL 1 vRp ≤ fluxG aL vL aRp vRp :=
        fluxG_antitone_right hvRp haRp1.2
      have hstep2 : fluxG 1 vL 1 vRp - fluxG aL vL 1 vRp ≤ vL * (1 - aL) :=
        fluxG_sub_le_left hvL haL1.2
      linarith
    have hG2 : fluxG aLm vLm aR vR - fluxG 1 vLm 1 vR ≤ vR * (1 - aR) := by
      have hstep1 : fluxG aLm vLm aR vR ≤ fluxG 1 vLm aR vR :=
        fluxG_mono_left hvLm haLm1.2
      have hstep2 : fluxG 1 vLm aR vR - fluxG 1 vLm 1 vR ≤ vR * (1 - aR) :=
        fluxG_sub_le_right hvR haR1.2
      linarith
    have hG0L : fluxG 1 vL 1 vRp = 0 := fluxG_one_one hvRp
    have hG0R : fluxG 1 vLm 1 vR = 0 := fluxG_one_one hvR
    have hdiff : -(fluxG aL vL aRp vRp - fluxG aLm vLm aR vR) ≤
        vL * (1 - aL) + vR * (1 - aR) := by linarith
    have hmul : -lam * (fluxG aL vL aRp vRp - fluxG aLm vLm aR vR) ≤
        lam * vL * (1 - aL) + lam * vR * (1 - aR) := by
      have := mul_le_mul_of_nonneg_left hdiff hlam
      linarith
    have h1 : lam * vL * (1 - aL) ≤ (1 / 2 : ℝ) * (1 - aL) :=
      mul_le_mul_of_nonneg_right hcflL (by linarith)
    have h2 : lam * vR * (1 - aR) ≤ (1 / 2 : ℝ) * (1 - aR) :=
      mul_le_mul_of_nonneg_right hcflR (by linarith)
    linarith

/-- Core positivity estimate `K₂` for the rolling-layer update at cell `i`:
given cell-centered `v_i = (vL + vR) / 2`, interface reconstructions with `|aL| ≤ 1`, `|aR| ≤ 1`,
nonnegative rolling values, cell-separated source reconstructions `bLm, bR ≤ m ≤ bL, bRp`, and
CFL condition `lam ≤ 1/2 - dt`, the stage update `v_i - lam * (Hp - Hm) + dt * vL * (|aL| - 1)`
is nonnegative. -/
private lemma K2_nonneg {lam dt aLm aR aL aRp vLm vR vL vRp bLm bR bL bRp m : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (hcfl : lam ≤ 1 / 2 - dt)
    (haR : |aR| ≤ 1) (haL : |aL| ≤ 1)
    (hvLm : 0 ≤ vLm) (hvR : 0 ≤ vR) (hvL : 0 ≤ vL) (hvRp : 0 ≤ vRp)
    (hbLm : bLm ≤ m) (hbR : bR ≤ m) (hbL : m ≤ bL) (hbRp : m ≤ bRp) :
    0 ≤ (vL + vR) / 2 - lam * (fluxH aL vL aRp vRp bL bRp - fluxH aLm vLm aR vR bLm bR) +
      dt * exchangeSource aL vL := by
  have hHp : fluxH aL vL aRp vRp bL bRp ≤ max (-aL) 0 * vL - m :=
    (fluxH_le_upper hvL hvRp).trans (sub_le_sub_left (le_min hbL hbRp) _)
  have hHm : -(max aR 0 * vR) - m ≤ fluxH aLm vLm aR vR bLm bR :=
    (sub_le_sub_left (max_le hbLm hbR) _).trans (fluxH_ge_lower hvLm hvR)
  have hHdiff : fluxH aL vL aRp vRp bL bRp - fluxH aLm vLm aR vR bLm bR ≤
      max (-aL) 0 * vL + max aR 0 * vR := by linarith
  have hlamH : lam * (fluxH aL vL aRp vRp bL bRp - fluxH aLm vLm aR vR bLm bR) ≤
      lam * max (-aL) 0 * vL + lam * max aR 0 * vR := by
    have := mul_le_mul_of_nonneg_left hHdiff hlam
    linarith
  have hmaxL : max (-aL) 0 ≤ |aL| := by
    rw [← abs_neg aL]
    exact max_le (le_abs_self (-aL)) (abs_nonneg (-aL))
  have hmaxR : max aR 0 ≤ 1 := max_le (abs_le.mp haR).2 (by norm_num)
  have hcoeffL : 0 ≤ (1 / 2 : ℝ) - lam * max (-aL) 0 + dt * (|aL| - 1) := by
    have h1 : lam * max (-aL) 0 ≤ lam * |aL| := mul_le_mul_of_nonneg_left hmaxL hlam
    have h2 : lam * |aL| ≤ (1 / 2 - dt) * |aL| := mul_le_mul_of_nonneg_right hcfl (abs_nonneg aL)
    have h3 : (1 / 2 : ℝ) - (1 / 2 - dt) * |aL| + dt * (|aL| - 1) =
        (1 / 2 - dt) * (1 - |aL|) + dt * |aL| := by ring
    have h4 : 0 ≤ (1 / 2 - dt) * (1 - |aL|) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr haL)
    have h5 : 0 ≤ dt * |aL| := mul_nonneg hdt (abs_nonneg aL)
    linarith
  have hcoeffR : 0 ≤ (1 / 2 : ℝ) - lam * max aR 0 := by
    have h1 : lam * max aR 0 ≤ lam * 1 := mul_le_mul_of_nonneg_left hmaxR hlam
    linarith
  have htermL : 0 ≤ ((1 / 2 : ℝ) - lam * max (-aL) 0 + dt * (|aL| - 1)) * vL :=
    mul_nonneg hcoeffL hvL
  have htermR : 0 ≤ ((1 / 2 : ℝ) - lam * max aR 0) * vR :=
    mul_nonneg hcoeffR hvR
  rw [exchangeSource_def]
  linarith

/-- Stage-1 slope bound `|α_i^{n,*}| ≤ 1` for the 1D second-order MUSCL scheme under the
step-level CFL condition. -/
theorem abs_rkStep1Alpha_le_one {dx dt θ : ℝ} {u v : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hα : ∀ j, |discreteSlope dx u j| ≤ 1)
    (hv : ∀ j, 0 ≤ v j)
    (hcfl : ∀ j, (dt / dx) * v j ≤ 1 / 2) (i : ℤ) :
    |rkStep1Alpha dx dt θ u v i| ≤ 1 := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  rw [rkStep1Alpha_eq hdx.ne']
  have havg : discreteSlope dx u i =
      (musclLeft θ (discreteSlope dx u) i + musclRight θ (discreteSlope dx u) i) / 2 :=
    (musclLeft_add_musclRight_div_two θ (discreteSlope dx u) i).symm
  rw [havg]
  have hcflL : (dt / dx) * musclLeft θ v i ≤ 1 / 2 := by
    have hle : musclLeft θ v i ≤ max (v i) (v (i + 1)) :=
      (muscl_mem_Icc_min_max hθ0 hθ1 v i).1.2
    calc (dt / dx) * musclLeft θ v i
      _ ≤ (dt / dx) * max (v i) (v (i + 1)) := mul_le_mul_of_nonneg_left hle hlam
      _ = max ((dt / dx) * v i) ((dt / dx) * v (i + 1)) :=
          mul_max_of_nonneg (v i) (v (i + 1)) hlam
      _ ≤ 1 / 2 := max_le (hcfl i) (hcfl (i + 1))
  have hcflR : (dt / dx) * musclRight θ v i ≤ 1 / 2 := by
    have hmem := (muscl_mem_Icc_min_max hθ0 hθ1 v (i - 1)).2.2
    rw [show i - 1 + 1 = i by ring] at hmem
    calc (dt / dx) * musclRight θ v i
      _ ≤ (dt / dx) * max (v (i - 1)) (v i) := mul_le_mul_of_nonneg_left hmem hlam
      _ = max ((dt / dx) * v (i - 1)) ((dt / dx) * v i) :=
          mul_max_of_nonneg (v (i - 1)) (v i) hlam
      _ ≤ 1 / 2 := max_le (hcfl (i - 1)) (hcfl i)
  exact abs_K1_le_one hlam
    (abs_musclLeft_le_one hθ0 hθ1 hα (i - 1))
    (abs_musclRight_le_one hθ0 hθ1 hα i)
    (abs_musclLeft_le_one hθ0 hθ1 hα i)
    (abs_musclRight_le_one hθ0 hθ1 hα (i + 1))
    (musclLeft_nonneg_of_nonneg hθ0 hθ1 hv (i - 1))
    (musclRight_nonneg_of_nonneg hθ0 hθ1 hv i)
    (musclLeft_nonneg_of_nonneg hθ0 hθ1 hv i)
    (musclRight_nonneg_of_nonneg hθ0 hθ1 hv (i + 1))
    hcflL hcflR

/-- Stage-1 monotonicity of the standing layer: `u_{i+1/2}^{n,*} ≥ u_{i+1/2}^n`. -/
theorem rkStep1U_ge {dx dt θ : ℝ} {u v : ℤ → ℝ}
    (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hα : ∀ j, |discreteSlope dx u j| ≤ 1) (hv : ∀ j, 0 ≤ v j) (i : ℤ) :
    u i ≤ rkStep1U dx dt θ u v i := by
  rw [rkStep1U_def]
  have hG : fluxG (musclLeft θ (discreteSlope dx u) i) (musclLeft θ v i)
      (musclRight θ (discreteSlope dx u) (i + 1)) (musclRight θ v (i + 1)) ≤ 0 :=
    fluxG_nonpos_of_abs_le_one
      (abs_musclLeft_le_one hθ0 hθ1 hα i)
      (abs_musclRight_le_one hθ0 hθ1 hα (i + 1))
      (musclLeft_nonneg_of_nonneg hθ0 hθ1 hv i)
      (musclRight_nonneg_of_nonneg hθ0 hθ1 hv (i + 1))
  have : dt * fluxG (musclLeft θ (discreteSlope dx u) i) (musclLeft θ v i)
      (musclRight θ (discreteSlope dx u) (i + 1)) (musclRight θ v (i + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdt hG
  linarith

/-- Stage-1 rolling-layer nonnegativity `v_i^{n,*} ≥ 0` under the CFL condition
`dt / dx ≤ 1 / 2 - dt` and nondecreasing integrated source $B$. -/
theorem rkStep1V_nonneg {dx dt θ : ℝ} {B u v : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hB : Monotone B)
    (hα : ∀ j, |discreteSlope dx u j| ≤ 1)
    (hv : ∀ j, 0 ≤ v j)
    (hcfl2 : dt / dx ≤ 1 / 2 - dt) (i : ℤ) :
    0 ≤ rkStep1V dx dt θ B u v i := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  rw [rkStep1V_def]
  have havg : v i = (musclLeft θ v i + musclRight θ v i) / 2 :=
    (musclLeft_add_musclRight_div_two θ v i).symm
  rw [havg]
  obtain ⟨hbLm, hbR, hbL, hbRp⟩ := muscl_monotone_bound hθ0 hθ1 hB i
  exact K2_nonneg hlam hdt hcfl2
    (abs_musclRight_le_one hθ0 hθ1 hα i)
    (abs_musclLeft_le_one hθ0 hθ1 hα i)
    (musclLeft_nonneg_of_nonneg hθ0 hθ1 hv (i - 1))
    (musclRight_nonneg_of_nonneg hθ0 hθ1 hv i)
    (musclLeft_nonneg_of_nonneg hθ0 hθ1 hv i)
    (musclRight_nonneg_of_nonneg hθ0 hθ1 hv (i + 1))
    hbLm hbR hbL hbRp

end Stage1

/-! ### 2. Theorem 1: Full-Step SSP-RK2 Stability -/

section Theorem1

/-- Stability of the 1D second-order SSP-RK2 MUSCL scheme: for nondecreasing integrated source $B$,
limiter parameter $\theta \in [0, 1]$, grid steps $\Delta x > 0$, $\Delta t \ge 0$, data satisfying
$|\alpha_i^n| \le 1$, $u_{i+1/2}^n \ge 0$, $v_i^n \ge 0$, both stage CFL conditions
$\lambda v_i^n \le \tfrac{1}{2}$ and $\lambda v_i^{n,*} \le \tfrac{1}{2}$, and
$\lambda \le \tfrac{1}{2} - \Delta t$, the updated state satisfies for every $i \in \mathbb{Z}$:
1. $|\alpha_i^{n+1}| \le 1$ and $u_{i+1/2}^{n+1} \ge u_{i+1/2}^n \ge 0$,
2. $v_i^{n+1} \ge 0$. -/
theorem secondOrder_stability {dx dt θ : ℝ} {B u v : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hB : Monotone B)
    (hα : ∀ j, |discreteSlope dx u j| ≤ 1)
    (hu : ∀ j, 0 ≤ u j)
    (hv : ∀ j, 0 ≤ v j)
    (hcfl1 : ∀ j, (dt / dx) * v j ≤ 1 / 2)
    (hcfl1_star : ∀ j, (dt / dx) * rkStep1V dx dt θ B u v j ≤ 1 / 2)
    (hcfl2 : dt / dx ≤ 1 / 2 - dt) :
    (∀ i, |secondOrderStepAlpha dx dt θ B u v i| ≤ 1) ∧
    (∀ i, u i ≤ secondOrderStepU dx dt θ B u v i ∧ 0 ≤ secondOrderStepU dx dt θ B u v i) ∧
    (∀ i, 0 ≤ secondOrderStepV dx dt θ B u v i) := by
  have hα_star : ∀ j, |discreteSlope dx (rkStep1U dx dt θ u v) j| ≤ 1 := fun j ↦ by
    simpa only [rkStep1Alpha_def] using abs_rkStep1Alpha_le_one hdx hdt hθ0 hθ1 hα hv hcfl1 j
  have hv_star : ∀ j, 0 ≤ rkStep1V dx dt θ B u v j :=
    fun j ↦ rkStep1V_nonneg hdx hdt hθ0 hθ1 hB hα hv hcfl2 j
  have hα_sstar : ∀ j, |discreteSlope dx (rkStep2U dx dt θ B u v) j| ≤ 1 := fun j ↦ by
    have hfun : rkStep2U dx dt θ B u v =
        rkStep1U dx dt θ (rkStep1U dx dt θ u v) (rkStep1V dx dt θ B u v) := by
      funext k; exact rkStep2U_def dx dt θ B u v k
    rw [hfun]
    simpa only [rkStep1Alpha_def] using
      abs_rkStep1Alpha_le_one hdx hdt hθ0 hθ1 hα_star hv_star hcfl1_star j
  have hu_star : ∀ j, u j ≤ rkStep1U dx dt θ u v j :=
    fun j ↦ rkStep1U_ge hdt hθ0 hθ1 hα hv j
  have hu_sstar : ∀ j, rkStep1U dx dt θ u v j ≤ rkStep2U dx dt θ B u v j := fun j ↦ by
    simpa only [rkStep2U_def] using rkStep1U_ge hdt hθ0 hθ1 hα_star hv_star j
  have hv_sstar : ∀ j, 0 ≤ rkStep2V dx dt θ B u v j := fun j ↦ by
    simpa only [rkStep2V_def] using rkStep1V_nonneg hdx hdt hθ0 hθ1 hB hα_star hv_star hcfl2 j
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [secondOrderStepAlpha_eq]
    have h1 := abs_le.mp (hα i)
    have h2 := abs_le.mp (hα_sstar i)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [secondOrderStepU_def]
    have hle : u i ≤ rkStep2U dx dt θ B u v i := (hu_star i).trans (hu_sstar i)
    exact ⟨by linarith, by linarith [hu i]⟩
  · rw [secondOrderStepV_def]
    linarith [hv i, hv_sstar i]

/-- Multi-step induction version of second-order SSP-RK2 stability: if the initial state satisfies
$|\alpha_i^0| \le 1$, $u_{i+1/2}^0 \ge 0$, $v_i^0 \ge 0$ and both stage CFL conditions hold at
every time step $k < n$, then the $n$-th iterate preserves all stability bounds and monotonicity
$u^{n} \ge u^{0} \ge 0$. -/
theorem secondOrder_stability_iter {dx dt θ : ℝ} {B u₀ v₀ : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hB : Monotone B)
    (hα₀ : ∀ j, |discreteSlope dx u₀ j| ≤ 1)
    (hu₀ : ∀ j, 0 ≤ u₀ j)
    (hv₀ : ∀ j, 0 ≤ v₀ j)
    (hcfl2 : dt / dx ≤ 1 / 2 - dt) :
    ∀ n : ℕ,
      let step : (ℤ → ℝ) × (ℤ → ℝ) → (ℤ → ℝ) × (ℤ → ℝ) :=
        fun p ↦ (secondOrderStepU dx dt θ B p.1 p.2, secondOrderStepV dx dt θ B p.1 p.2)
      (∀ k < n, ∀ j, (dt / dx) * (step^[k] (u₀, v₀)).2 j ≤ 1 / 2 ∧
        (dt / dx) * rkStep1V dx dt θ B (step^[k] (u₀, v₀)).1 (step^[k] (u₀, v₀)).2 j ≤ 1 / 2) →
      (∀ i, |discreteSlope dx (step^[n] (u₀, v₀)).1 i| ≤ 1) ∧
      (∀ i, u₀ i ≤ (step^[n] (u₀, v₀)).1 i ∧ 0 ≤ (step^[n] (u₀, v₀)).1 i) ∧
      (∀ i, 0 ≤ (step^[n] (u₀, v₀)).2 i) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨hα₀, fun i ↦ ⟨le_rfl, hu₀ i⟩, hv₀⟩
  | succ m ih =>
    intro step hcfl_all
    obtain ⟨hαm, hum, hvm⟩ := ih (fun k hk j ↦ hcfl_all k (Nat.lt_succ_of_lt hk) j)
    set pm := step^[m] (u₀, v₀)
    have hstep_eq : step^[m + 1] (u₀, v₀) =
        (secondOrderStepU dx dt θ B pm.1 pm.2, secondOrderStepV dx dt θ B pm.1 pm.2) :=
      Function.iterate_succ_apply' step m (u₀, v₀)
    rw [hstep_eq]
    obtain ⟨hα', hu', hv'⟩ := secondOrder_stability hdx hdt hθ0 hθ1 hB hαm
      (fun j ↦ (hum j).2) hvm
      (fun j ↦ (hcfl_all m (Nat.lt_succ_self m) j).1)
      (fun j ↦ (hcfl_all m (Nat.lt_succ_self m) j).2)
      hcfl2
    exact ⟨by simpa only [secondOrderStepAlpha_def] using hα',
      fun i ↦ ⟨(hum i).1.trans (hu' i).1, (hu' i).2⟩, hv'⟩

end Theorem1

/-! ### 3. Stability Extension to the Adaptive $\mathrm{SO}\text{-}\Theta$ Scheme -/

section AdaptiveStability

/-- Because $0 \le \Theta_i \le 1$, the adaptive reconstructions satisfy the same convex-combination
bounds `min (z i) (z (i+1)) ≤ z_{i+1/2, L}, z_{i+1/2, R} ≤ max (z i) (z (i+1))`. -/
private lemma adaptive_mem_Icc_min_max {θ : ℝ} {Θ : ℤ → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1) (z : ℤ → ℝ) (i : ℤ) :
    (min (z i) (z (i + 1)) ≤ adaptiveLeft θ Θ z i ∧
      adaptiveLeft θ Θ z i ≤ max (z i) (z (i + 1))) ∧
    (min (z i) (z (i + 1)) ≤ adaptiveRight θ Θ z (i + 1) ∧
      adaptiveRight θ Θ z (i + 1) ≤ max (z i) (z (i + 1))) := by
  have hL : adaptiveLeft θ Θ z i = musclLeft (θ * Θ i) z i := by
    rw [adaptiveLeft_def, musclLeft_def, musclSlope_def, musclSlope_def]; ring
  have hR : adaptiveRight θ Θ z (i + 1) = musclRight (θ * Θ (i + 1)) z (i + 1) := by
    rw [adaptiveRight_def, musclRight_def, musclSlope_def, musclSlope_def]; ring
  rw [hL, hR]
  have hprod1 : θ * Θ i ≤ 1 := by
    calc θ * Θ i ≤ 1 * Θ i := mul_le_mul_of_nonneg_right hθ1 (hΘ i).1
      _ = Θ i := one_mul _
      _ ≤ 1 := (hΘ i).2
  have hprod2 : θ * Θ (i + 1) ≤ 1 := by
    calc θ * Θ (i + 1) ≤ 1 * Θ (i + 1) := mul_le_mul_of_nonneg_right hθ1 (hΘ (i + 1)).1
      _ = Θ (i + 1) := one_mul _
      _ ≤ 1 := (hΘ (i + 1)).2
  have h1 := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ i).1) hprod1 z i).1
  have h2 := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ (i + 1)).1) hprod2 z i).2
  exact ⟨h1, h2⟩

private lemma adaptiveLeft_add_adaptiveRight_div_two (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) :
    (adaptiveLeft θ Θ z i + adaptiveRight θ Θ z i) / 2 = z i := by
  rw [adaptiveLeft_def, adaptiveRight_def]; ring

private lemma adaptiveLeft_nonneg {θ : ℝ} {Θ z : ℤ → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1)
    (hz : ∀ j, 0 ≤ z j) (i : ℤ) : 0 ≤ adaptiveLeft θ Θ z i :=
  (le_min (hz i) (hz (i + 1))).trans (adaptive_mem_Icc_min_max hθ0 hθ1 hΘ z i).1.1

private lemma adaptiveRight_nonneg {θ : ℝ} {Θ z : ℤ → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1)
    (hz : ∀ j, 0 ≤ z j) (i : ℤ) : 0 ≤ adaptiveRight θ Θ z i := by
  have h := (adaptive_mem_Icc_min_max hθ0 hθ1 hΘ z (i - 1)).2.1
  rw [show i - 1 + 1 = i by ring] at h
  exact (le_min (hz (i - 1)) (hz i)).trans h

private lemma abs_adaptiveLeft_le_one {θ : ℝ} {Θ z : ℤ → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1)
    (hz : ∀ j, |z j| ≤ 1) (i : ℤ) : |adaptiveLeft θ Θ z i| ≤ 1 := by
  have h := (adaptive_mem_Icc_min_max hθ0 hθ1 hΘ z i).1
  rw [abs_le]
  exact ⟨(le_min (abs_le.mp (hz i)).1 (abs_le.mp (hz (i + 1))).1).trans h.1,
    h.2.trans (max_le (abs_le.mp (hz i)).2 (abs_le.mp (hz (i + 1))).2)⟩

private lemma abs_adaptiveRight_le_one {θ : ℝ} {Θ z : ℤ → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1)
    (hz : ∀ j, |z j| ≤ 1) (i : ℤ) : |adaptiveRight θ Θ z i| ≤ 1 := by
  have h := (adaptive_mem_Icc_min_max hθ0 hθ1 hΘ z (i - 1)).2
  rw [show i - 1 + 1 = i by ring] at h
  rw [abs_le]
  exact ⟨(le_min (abs_le.mp (hz (i - 1))).1 (abs_le.mp (hz i)).1).trans h.1,
    h.2.trans (max_le (abs_le.mp (hz (i - 1))).2 (abs_le.mp (hz i)).2)⟩

/-- Stage-1 rolling-layer nonnegativity for any adaptive indicator field $\Theta : \mathbb{Z} \to
[0, 1]$. -/
theorem adaptiveStageV_nonneg {dx dt θ : ℝ} {Θ B u v : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1)
    (hB : Monotone B)
    (hα : ∀ j, |discreteSlope dx u j| ≤ 1)
    (hv : ∀ j, 0 ≤ v j)
    (hcfl2 : dt / dx ≤ 1 / 2 - dt) (i : ℤ) :
    0 ≤ adaptiveStageV dx dt θ Θ B u v i := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  rw [adaptiveStageV_def]
  have havg : v i = (adaptiveLeft θ Θ v i + adaptiveRight θ Θ v i) / 2 :=
    (adaptiveLeft_add_adaptiveRight_div_two θ Θ v i).symm
  rw [havg]
  have h1 := adaptive_mem_Icc_min_max hθ0 hθ1 hΘ B (i - 1)
  have h2 := adaptive_mem_Icc_min_max hθ0 hθ1 hΘ B i
  rw [show i - 1 + 1 = i by ring] at h1
  have hmono1 : B (i - 1) ≤ B i := hB (by omega)
  have hmono2 : B i ≤ B (i + 1) := hB (by omega)
  exact K2_nonneg hlam hdt hcfl2
    (abs_adaptiveRight_le_one hθ0 hθ1 hΘ hα i)
    (abs_adaptiveLeft_le_one hθ0 hθ1 hΘ hα i)
    (adaptiveLeft_nonneg hθ0 hθ1 hΘ hv (i - 1))
    (adaptiveRight_nonneg hθ0 hθ1 hΘ hv i)
    (adaptiveLeft_nonneg hθ0 hθ1 hΘ hv i)
    (adaptiveRight_nonneg hθ0 hθ1 hΘ hv (i + 1))
    (h1.1.2.trans (max_le hmono1 le_rfl))
    (h1.2.2.trans (max_le hmono1 le_rfl))
    ((le_min le_rfl hmono2).trans h2.1.1)
    ((le_min le_rfl hmono2).trans h2.2.1)

private lemma adaptiveStage_slope_and_u {dx dt θ : ℝ} {Θ u v : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1)
    (hα : ∀ j, |discreteSlope dx u j| ≤ 1)
    (hv : ∀ j, 0 ≤ v j)
    (hcfl1 : ∀ j, (dt / dx) * v j ≤ 1 / 2) (i : ℤ) :
    |discreteSlope dx (adaptiveStageU dx dt θ Θ u v) i| ≤ 1 ∧
      u i ≤ adaptiveStageU dx dt θ Θ u v i := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  constructor
  · have hslope : discreteSlope dx (adaptiveStageU dx dt θ Θ u v) i =
        (adaptiveLeft θ Θ (discreteSlope dx u) i + adaptiveRight θ Θ (discreteSlope dx u) i) / 2 -
        (dt / dx) *
          (fluxG (adaptiveLeft θ Θ (discreteSlope dx u) i) (adaptiveLeft θ Θ v i)
            (adaptiveRight θ Θ (discreteSlope dx u) (i + 1)) (adaptiveRight θ Θ v (i + 1)) -
          fluxG (adaptiveLeft θ Θ (discreteSlope dx u) (i - 1)) (adaptiveLeft θ Θ v (i - 1))
            (adaptiveRight θ Θ (discreteSlope dx u) i) (adaptiveRight θ Θ v i)) := by
      rw [adaptiveLeft_add_adaptiveRight_div_two, discreteSlope_def, adaptiveStageU_def,
        adaptiveStageU_def, discreteSlope_def, show i - 1 + 1 = i by ring]
      field_simp [hdx.ne']
      ring
    rw [hslope]
    have hcflL : (dt / dx) * adaptiveLeft θ Θ v i ≤ 1 / 2 := by
      have hle := (adaptive_mem_Icc_min_max hθ0 hθ1 hΘ v i).1.2
      calc (dt / dx) * adaptiveLeft θ Θ v i
        _ ≤ (dt / dx) * max (v i) (v (i + 1)) := mul_le_mul_of_nonneg_left hle hlam
        _ = max ((dt / dx) * v i) ((dt / dx) * v (i + 1)) :=
            mul_max_of_nonneg (v i) (v (i + 1)) hlam
        _ ≤ 1 / 2 := max_le (hcfl1 i) (hcfl1 (i + 1))
    have hcflR : (dt / dx) * adaptiveRight θ Θ v i ≤ 1 / 2 := by
      have hle := (adaptive_mem_Icc_min_max hθ0 hθ1 hΘ v (i - 1)).2.2
      rw [show i - 1 + 1 = i by ring] at hle
      calc (dt / dx) * adaptiveRight θ Θ v i
        _ ≤ (dt / dx) * max (v (i - 1)) (v i) := mul_le_mul_of_nonneg_left hle hlam
        _ = max ((dt / dx) * v (i - 1)) ((dt / dx) * v i) :=
            mul_max_of_nonneg (v (i - 1)) (v i) hlam
        _ ≤ 1 / 2 := max_le (hcfl1 (i - 1)) (hcfl1 i)
    exact abs_K1_le_one hlam
      (abs_adaptiveLeft_le_one hθ0 hθ1 hΘ hα (i - 1))
      (abs_adaptiveRight_le_one hθ0 hθ1 hΘ hα i)
      (abs_adaptiveLeft_le_one hθ0 hθ1 hΘ hα i)
      (abs_adaptiveRight_le_one hθ0 hθ1 hΘ hα (i + 1))
      (adaptiveLeft_nonneg hθ0 hθ1 hΘ hv (i - 1))
      (adaptiveRight_nonneg hθ0 hθ1 hΘ hv i)
      (adaptiveLeft_nonneg hθ0 hθ1 hΘ hv i)
      (adaptiveRight_nonneg hθ0 hθ1 hΘ hv (i + 1))
      hcflL hcflR
  · rw [adaptiveStageU_def]
    have hG : fluxG (adaptiveLeft θ Θ (discreteSlope dx u) i) (adaptiveLeft θ Θ v i)
        (adaptiveRight θ Θ (discreteSlope dx u) (i + 1)) (adaptiveRight θ Θ v (i + 1)) ≤ 0 :=
      fluxG_nonpos_of_abs_le_one
        (abs_adaptiveLeft_le_one hθ0 hθ1 hΘ hα i)
        (abs_adaptiveRight_le_one hθ0 hθ1 hΘ hα (i + 1))
        (adaptiveLeft_nonneg hθ0 hθ1 hΘ hv i)
        (adaptiveRight_nonneg hθ0 hθ1 hΘ hv (i + 1))
    linarith [mul_nonpos_of_nonneg_of_nonpos hdt hG]

/-- Full-step stability of the adaptive $\mathrm{SO}\text{-}\Theta$ scheme: since
`cellIndicator dx B u v j ∈ [0, 1]`, the adaptive scheme satisfies `|α_i^{n+1}| ≤ 1`,
`u_{i+1/2}^{n+1} ≥ u_{i+1/2}^n ≥ 0`, and `v_i^{n+1} ≥ 0` under the same hypotheses as the
non-adaptive SSP-RK2 scheme. -/
theorem adaptive_stability {dx dt θ : ℝ} {B u v : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hB : Monotone B)
    (hα : ∀ j, |discreteSlope dx u j| ≤ 1)
    (hu : ∀ j, 0 ≤ u j)
    (hv : ∀ j, 0 ≤ v j)
    (hcfl1 : ∀ j, (dt / dx) * v j ≤ 1 / 2)
    (hcfl1_star : ∀ j,
      (dt / dx) * adaptiveStageV dx dt θ (cellIndicator dx B u v) B u v j ≤ 1 / 2)
    (hcfl2 : dt / dx ≤ 1 / 2 - dt) :
    (∀ i, |discreteSlope dx (adaptiveStepU dx dt θ B u v) i| ≤ 1) ∧
    (∀ i, u i ≤ adaptiveStepU dx dt θ B u v i ∧ 0 ≤ adaptiveStepU dx dt θ B u v i) ∧
    (∀ i, 0 ≤ adaptiveStepV dx dt θ B u v i) := by
  set Θ := cellIndicator dx B u v
  have hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1 := fun j ↦ cellIndicator_mem_Icc dx B u v j
  set uStar := adaptiveStageU dx dt θ Θ u v
  set vStar := adaptiveStageV dx dt θ Θ B u v
  have hst1 : ∀ j, |discreteSlope dx uStar j| ≤ 1 ∧ u j ≤ uStar j :=
    fun j ↦ adaptiveStage_slope_and_u hdx hdt hθ0 hθ1 hΘ hα hv hcfl1 j
  have hv1 : ∀ j, 0 ≤ vStar j :=
    fun j ↦ adaptiveStageV_nonneg hdx hdt hθ0 hθ1 hΘ hB hα hv hcfl2 j
  have hst2 : ∀ j, |discreteSlope dx (adaptiveStageU dx dt θ Θ uStar vStar) j| ≤ 1 ∧
      uStar j ≤ adaptiveStageU dx dt θ Θ uStar vStar j :=
    fun j ↦ adaptiveStage_slope_and_u hdx hdt hθ0 hθ1 hΘ (fun k ↦ (hst1 k).1) hv1 hcfl1_star j
  have hv2 : ∀ j, 0 ≤ adaptiveStageV dx dt θ Θ B uStar vStar j :=
    fun j ↦ adaptiveStageV_nonneg hdx hdt hθ0 hθ1 hΘ hB (fun k ↦ (hst1 k).1) hv1 hcfl2 j
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlin : discreteSlope dx (adaptiveStepU dx dt θ B u v) i =
        (1 / 2 : ℝ) * (discreteSlope dx u i +
          discreteSlope dx (adaptiveStageU dx dt θ Θ uStar vStar) i) := by
      rw [discreteSlope_def, adaptiveStepU_def, adaptiveStepU_def, discreteSlope_def,
        discreteSlope_def]
      ring
    rw [hlin, abs_le]
    have h1 := abs_le.mp (hα i)
    have h2 := abs_le.mp (hst2 i).1
    exact ⟨by linarith, by linarith⟩
  · rw [adaptiveStepU_def]
    have hle : u i ≤ adaptiveStageU dx dt θ Θ uStar vStar i := (hst1 i).2.trans (hst2 i).2
    exact ⟨by linarith, by linarith [hu i]⟩
  · rw [adaptiveStepV_def]
    linarith [hv i, hv2 i]

end AdaptiveStability

end Papers.arxiv_2310_13971
