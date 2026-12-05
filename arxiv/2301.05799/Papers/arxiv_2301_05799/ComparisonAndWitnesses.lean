module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, "An Accelerated Lyapunov
   Function for Polyak's Heavy-Ball on Convex Quadratics", arXiv:2301.05799 (v1),
   https://arxiv.org/abs/2301.05799. Original paper copyright (c) 2023 Antonio Orvieto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_05799.ContinuousTimeLyapunov
public import Papers.arxiv_2301_05799.DiscreteTimeInvariants
public import Papers.arxiv_2301_05799.GeneralizedHeavyBall

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous-Time Limits, `AGD_r` Lyapunov Comparison, and Numerical Witnesses

Formalization of the `r = 2` reduction and `h → 0` continuous-time limits linking `HB_r`,
`HB2`, Störmer–Verlet modified energy, and the Su–Boyd–Candès functional, the cross-term-free
`AGD_r` Lyapunov monotonicity and `O(1/k^2)` convergence rates, and the Section 3.3 and half-step
numerical witnesses of Antonio Orvieto, *An Accelerated Lyapunov Function for Polyak's Heavy-Ball
on Convex Quadratics* (`arXiv:2301.05799v1`), formalized under standard Lean axioms inside
`Papers.arxiv_2301_05799`.

## Main declarations

* **`r = 2` reduction and `h → 0` continuous-time limits**:
  `hbrLyapunov_two_eq_hb2Lyapunov`, `hbrLyapunov_tendsto_suBoydLyapunov`,
  `hbrLyapunov_grid_tendsto_suBoydLyapunov`, `hb2Lyapunov_tendsto_suBoydLyapunov`,
  `stormerVerletModifiedEnergyVec_tendsto_pendulumEnergy`.
* **Cross-term-free `AGD_r` and `AGD` `O(1/k^2)` convergence rates**:
  `agdrNoCrossLyapunov_step_sub_nonpos`, `sub_le_of_isAGDrTraj`, `sub_le_of_isAGDTraj`,
  `exists_agdr_rate_witness_fin_two`.
* **Section 3.3 and Theorem 1 half-step numerical witnesses**:
  `exists_hbrLyapunov_antitone_and_noCross_not_antitone_fin_two`,
  `quadObj_sub_fStar_le_bigStep_fin_two`, `exists_hbr_half_step_rate_witness_fin_two`.

## Source correspondence

From `main.tex`:

* Störmer–Verlet continuous-time limit (`line 276`):
  `stormerVerletModifiedEnergyVec_tendsto_pendulumEnergy`.
* `HB2` continuous-time limit (`line 308`): `hb2Lyapunov_tendsto_suBoydLyapunov`.
* `HB_r` reduction to `HB2` at `r = 2` (`line 364`) and `h → 0` continuous-time limits
  (`line 368`, `line 521`): `hbrLyapunov_two_eq_hb2Lyapunov`,
  `hbrLyapunov_tendsto_suBoydLyapunov`, `hbrLyapunov_grid_tendsto_suBoydLyapunov`.
* Cross-term-free `AGD_r` Lyapunov comparison (`lines 365–367`) and Section 1 `AGD` `O(1/k^2)`
  rate (`lines 58–66`): `agdrNoCrossLyapunov_step_sub_nonpos`, `sub_le_of_isAGDrTraj`,
  `sub_le_of_isAGDTraj`, `exists_agdr_rate_witness_fin_two`.
* Section 3.3 numerical witnesses (`lines 515–547`) and Theorem 1 half-step rate
  (`\label{thm:proof_quadratic}`, `lines 356–358`):
  `exists_hbrLyapunov_antitone_and_noCross_not_antitone_fin_two`,
  `quadObj_sub_fStar_le_bigStep_fin_two`, `exists_hbr_half_step_rate_witness_fin_two`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05799

open Filter
open scoped InnerProductSpace Matrix Topology

/-! ### 1. `r = 2` Reduction and `h → 0` Continuous-Time Limits -/

section ContinuousTimeLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At `r = 2`, `hbrLyapunov` reduces identically to `hb2Lyapunov`. -/
theorem hbrLyapunov_two_eq_hb2Lyapunov (f : E → ℝ) (qStar : E) (fStar h : ℝ) (q : ℤ → E)
    (k : ℤ) :
    hbrLyapunov f qStar fStar 2 h q k = hb2Lyapunov f qStar fStar h q k := by
  rw [hbrLyapunov_apply, hb2Lyapunov_apply]
  have h1 : (k : ℝ) + 2 - 2 = (k : ℝ) := by ring
  have h2 : (2 : ℝ) - 1 = 1 := by ring
  rw [h1, h2, one_smul]
  ring

/-- **Continuous-time limit (`h → 0`)**: under `h * k(h) → t`, `q_{h, k(h)} → q_t`,
`p_{h, k(h)} → dq_t`, and continuity of `f` and `gradient f` at `q_t`, the discrete `HB_r`
Lyapunov function converges to `suBoydLyapunov`. -/
theorem hbrLyapunov_tendsto_suBoydLyapunov {F : Filter ℝ} {f : E → ℝ} {qStar : E}
    {fStar r t : ℝ} {q_t dq_t : E} {q_h : ℝ → ℤ → E} {k : ℝ → ℤ}
    (ht : Tendsto (fun h ↦ h * (k h : ℝ)) F (𝓝 t))
    (hq : Tendsto (fun h ↦ q_h h (k h)) F (𝓝 q_t))
    (hp : Tendsto (fun h ↦ velocitySeq h (q_h h) (k h)) F (𝓝 dq_t))
    (hh : Tendsto id F (𝓝 0)) (hf : ContinuousAt f q_t)
    (hg : ContinuousAt (gradient f) q_t) :
    Tendsto (fun h ↦ hbrLyapunov f qStar fStar r h (q_h h) (k h)) F
      (𝓝 (suBoydLyapunov f qStar fStar r t q_t dq_t)) := by
  have hkt : Tendsto (fun h ↦ h * ((k h : ℝ) + r - 2)) F (𝓝 t) := by
    have hr : Tendsto (fun h ↦ h * (r - 2)) F (𝓝 (0 * (r - 2))) := hh.mul tendsto_const_nhds
    have heq : (fun h ↦ h * ((k h : ℝ) + r - 2)) =
        (fun h ↦ h * (k h : ℝ) + h * (r - 2)) := funext fun h ↦ by ring
    rw [heq]
    simpa only [zero_mul, add_zero] using ht.add hr
  have hkm1 : Tendsto (fun h ↦ h * ((k h : ℝ) - 1)) F (𝓝 t) := by
    have h1 : Tendsto (fun h ↦ h * (1 : ℝ)) F (𝓝 (0 * (1 : ℝ))) := hh.mul tendsto_const_nhds
    simpa [mul_sub] using ht.sub h1
  have hpot : Tendsto (fun h ↦ 2 * ((k h : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q_h h (k h)) - fStar))
      F (𝓝 (2 * t ^ 2 * (f q_t - fStar))) := by
    have hsq : Tendsto (fun h ↦ 2 * (h * ((k h : ℝ) + r - 2)) ^ 2) F (𝓝 (2 * t ^ 2)) :=
      ((hkt.pow 2).const_mul 2)
    have hfun : Tendsto (fun h ↦ f (q_h h (k h)) - fStar) F (𝓝 (f q_t - fStar)) :=
      (hf.tendsto.comp hq).sub tendsto_const_nhds
    simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hsq.mul hfun
  have hvec : Tendsto
      (fun h ↦ (h * ((k h : ℝ) - 1)) • velocitySeq h (q_h h) (k h) +
        (r - 1) • (q_h h (k h) - qStar))
      F (𝓝 (t • dq_t + (r - 1) • (q_t - qStar))) :=
    (hkm1.smul hp).add ((hq.sub tendsto_const_nhds).const_smul (r - 1))
  have hcross : Tendsto
      (fun h ↦ h ^ 2 * ((k h : ℝ) + r - 2) *
        ⟪gradient f (q_h h (k h)),
          (h * ((k h : ℝ) - 1)) • velocitySeq h (q_h h) (k h) +
            (r - 1) • (q_h h (k h) - qStar)⟫_ℝ)
      F (𝓝 0) := by
    have hcoef : Tendsto (fun h ↦ h * (h * ((k h : ℝ) + r - 2))) F (𝓝 (0 * t)) := hh.mul hkt
    have hinn : Tendsto
        (fun h ↦ ⟪gradient f (q_h h (k h)),
          (h * ((k h : ℝ) - 1)) • velocitySeq h (q_h h) (k h) +
            (r - 1) • (q_h h (k h) - qStar)⟫_ℝ)
        F (𝓝 ⟪gradient f q_t, t • dq_t + (r - 1) • (q_t - qStar)⟫_ℝ) :=
      (hg.tendsto.comp hq).inner hvec
    simpa [sq, mul_assoc] using hcoef.mul hinn
  have htot := (hpot.add (hvec.norm.pow 2)).sub hcross
  simpa [hbrLyapunov_apply, suBoydLyapunov_apply, sub_zero] using htot

/-- Sampled-trajectory continuous-time limit (`h_N = t / (N + 1)` at `k_N = N + 1` for `t > 0`):
along any trajectory `q_smooth` differentiable at `t` with derivative `dq_t`, the sampled `HB_r`
Lyapunov function converges to `suBoydLyapunov f qStar fStar r t (q_smooth t) dq_t`. -/
theorem hbrLyapunov_grid_tendsto_suBoydLyapunov {f : E → ℝ} {qStar : E} {fStar r t : ℝ}
    (ht : 0 < t) {q_smooth : ℝ → E} {dq_t : E} (hq : HasDerivAt q_smooth dq_t t)
    (hf : ContinuousAt f (q_smooth t)) (hg : ContinuousAt (gradient f) (q_smooth t)) :
    let hSeq : ℕ → ℝ := fun N ↦ t / ((N : ℝ) + 1)
    Tendsto (fun N : ℕ ↦
        hbrLyapunov f qStar fStar r (hSeq N) (fun n ↦ q_smooth ((n : ℝ) * hSeq N)) (N + 1 : ℕ))
      atTop (𝓝 (suBoydLyapunov f qStar fStar r t (q_smooth t) dq_t)) := by
  intro hSeq
  let F : Filter ℝ := Filter.map hSeq atTop
  have hF_0 : Tendsto id F (𝓝 0) := by
    rw [tendsto_map'_iff]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let k : ℝ → ℤ := fun s ↦ ⌈t / s⌉
  have hk_ev : ∀ᶠ N : ℕ in atTop, k (hSeq N) = (N + 1 : ℕ) := by
    refine Filter.Eventually.of_forall fun N ↦ ?_
    have hdiv : t / hSeq N = (N : ℝ) + 1 := by
      dsimp only [hSeq]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht.ne']
    change ⌈t / hSeq N⌉ = ((N + 1 : ℕ) : ℤ)
    rw [hdiv]
    exact_mod_cast Int.ceil_natCast (N + 1)
  have ht_lim : Tendsto (fun h ↦ h * (k h : ℝ)) F (𝓝 t) := by
    rw [tendsto_map'_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hk_ev] with N hN
    have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_def, hSeq]
    rw [hN]; push_cast; field_simp [hN0]
  have hq_lim : Tendsto (fun h ↦ q_smooth ((k h : ℝ) * h)) F (𝓝 (q_smooth t)) := by
    rw [tendsto_map'_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hk_ev] with N hN
    have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_def, hSeq]
    rw [hN]; push_cast; congr 1; field_simp [hN0]
  have hp_lim : Tendsto (fun h ↦ velocitySeq h (fun n ↦ q_smooth ((n : ℝ) * h)) (k h)) F
      (𝓝 dq_t) := by
    rw [tendsto_map'_iff]
    have hslope := hq.tendsto_slope_zero_left
    have hneg_h : Tendsto (fun N : ℕ ↦ -hSeq N) atTop (𝓝[<] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun N ↦ ?_⟩
      · have hpos_lim : Tendsto hSeq atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hpos_lim.neg
      · dsimp only [Set.mem_Iio, hSeq]
        exact neg_lt_zero.mpr (div_pos ht (by positivity))
    refine (hslope.comp hneg_h).congr' ?_
    filter_upwards [hk_ev] with N hN
    have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hkh : ((k (hSeq N) : ℤ) : ℝ) * hSeq N = t := by
      rw [hN]; push_cast; dsimp only [hSeq]; field_simp [hN0]
    have hkm1h : (((k (hSeq N) - 1 : ℤ) : ℝ) * hSeq N) = t + (-hSeq N) := by
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, hkh]; ring
    dsimp only [Function.comp_def, slope]
    rw [velocitySeq_apply, hkh, hkm1h, smul_sub, smul_sub, inv_neg, neg_smul, neg_smul, one_div]
    abel
  have hmain := hbrLyapunov_tendsto_suBoydLyapunov (F := F) (qStar := qStar) (fStar := fStar)
    (r := r) (q_h := fun h n ↦ q_smooth ((n : ℝ) * h)) (k := k) ht_lim hq_lim hp_lim hF_0 hf hg
  rw [tendsto_map'_iff] at hmain
  refine hmain.congr' ?_
  filter_upwards [hk_ev] with N hN
  dsimp only [Function.comp_def]
  rw [hN]

/-- **Continuous-time limit (`h → 0`) for `HB2` (`r = 2`)**: under `h * k(h) → t`,
`q_{h, k(h)} → q_t`, `p_{h, k(h)} → dq_t`, and continuity of `f` and `gradient f` at `q_t`,
the discrete `HB2` Lyapunov function converges to `suBoydLyapunov f qStar fStar 2 t q_t dq_t`. -/
theorem hb2Lyapunov_tendsto_suBoydLyapunov {F : Filter ℝ} {f : E → ℝ} {qStar : E}
    {fStar t : ℝ} {q_t dq_t : E} {q_h : ℝ → ℤ → E} {k : ℝ → ℤ}
    (ht : Tendsto (fun h ↦ h * (k h : ℝ)) F (𝓝 t))
    (hq : Tendsto (fun h ↦ q_h h (k h)) F (𝓝 q_t))
    (hp : Tendsto (fun h ↦ velocitySeq h (q_h h) (k h)) F (𝓝 dq_t))
    (hh : Tendsto id F (𝓝 0)) (hf : ContinuousAt f q_t)
    (hg : ContinuousAt (gradient f) q_t) :
    Tendsto (fun h ↦ hb2Lyapunov f qStar fStar h (q_h h) (k h)) F
      (𝓝 (suBoydLyapunov f qStar fStar 2 t q_t dq_t)) := by
  simpa only [← hbrLyapunov_two_eq_hb2Lyapunov] using
    hbrLyapunov_tendsto_suBoydLyapunov ht hq hp hh hf hg

/-- **Continuous-time limit (`h → 0`) of the Störmer–Verlet modified energy**: as `h → 0`,
`stormerVerletModifiedEnergyVec A h u v` converges to the linearized pendulum energy
`pendulumEnergy A u v`. -/
theorem stormerVerletModifiedEnergyVec_tendsto_pendulumEnergy {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    Tendsto (fun h ↦ stormerVerletModifiedEnergyVec A h u v) (𝓝 0)
      (𝓝 (pendulumEnergy A u v)) := by
  simpa only [pendulumEnergy_apply] using stormerVerletModifiedEnergyVec_tendsto_zero A u v

end ContinuousTimeLimits

/-! ### 2. Cross-Term-Free `AGD_r` and `AGD` Lyapunov Bounds -/

section AGDrComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Cross-term-free `AGD_r` Lyapunov monotonicity**: for any convex `L`-smooth `f`
(`TauCeti.HasLipschitzGrad L f (gradient f)`), `3 ≤ r`, and `L * h ^ 2 ≤ 1`,
`V11 + V2` is nonincreasing along any `IsAGDrTraj f r h q` trajectory. -/
theorem agdrNoCrossLyapunov_step_sub_nonpos {L : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    {qStar : E} (hmin : IsMinOn f Set.univ qStar) {r : ℝ} (hr : 3 ≤ r) {h : ℝ}
    (hstep : L * h ^ 2 ≤ 1) {q : ℤ → E} (hq : IsAGDrTraj f r h q) (k : ℕ) :
    (hbrLyapunovV11 f (f qStar) r h q ((k : ℤ) + 1) + hbrLyapunovV2 qStar r q ((k : ℤ) + 1)) -
      (hbrLyapunovV11 f (f qStar) r h q (k : ℤ) + hbrLyapunovV2 qStar r q (k : ℤ)) ≤ 0 := by
  have hk_ne : (k : ℝ) + r - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let y : E := q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1))
  have hstep_k : q ((k : ℤ) + 1) = y - h ^ 2 • gradient f y := (isAGDrTraj_iff.mp hq) k
  let g0 : E := ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) + (r - 1) • (q (k : ℤ) - qStar)
  let g1 : E := (k : ℝ) • (q ((k : ℤ) + 1) - q (k : ℤ)) + (r - 1) • (q ((k : ℤ) + 1) - qStar)
  have hV2_0 : hbrLyapunovV2 qStar r q (k : ℤ) = ‖g0‖ ^ 2 := by
    rw [hbrLyapunovV2_apply, Int.cast_natCast]
  have hV2_1 : hbrLyapunovV2 qStar r q ((k : ℤ) + 1) = ‖g1‖ ^ 2 := by
    rw [hbrLyapunovV2_apply]
    have hk1 : (((((k : ℤ) + 1) : ℤ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    rw [hk1, add_sub_cancel_right]
  have hg_step : g1 = g0 - (((k : ℝ) + r - 1) * h ^ 2) • gradient f y := by
    have hdecomp : g1 - g0 = ((k : ℝ) + r - 1) • (q ((k : ℤ) + 1) - q (k : ℤ)) -
        ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) := by
      dsimp only [g1, g0]; module
    have hmul : ((k : ℝ) + r - 1) • (q ((k : ℤ) + 1) - q (k : ℤ)) =
        ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
          (((k : ℝ) + r - 1) * h ^ 2) • gradient f y := by
      have hdiff : q ((k : ℤ) + 1) - q (k : ℤ) =
          (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
            h ^ 2 • gradient f y := by
        rw [hstep_k]; dsimp only [y]; abel
      rw [hdiff, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hk_ne]
    rw [← sub_add_cancel g1 g0, hdecomp, hmul]; module
  have hV2_diff : ‖g1‖ ^ 2 - ‖g0‖ ^ 2 =
      -2 * ((k : ℝ) + r - 1) * h ^ 2 * ⟪gradient f y, g0⟫_ℝ +
        ((k : ℝ) + r - 1) ^ 2 * h ^ 4 * ‖gradient f y‖ ^ 2 := by
    have hk_ge0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkr_nonneg : 0 ≤ (k : ℝ) + r - 1 := by linarith
    rw [hg_step, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hkr_nonneg (sq_nonneg h)),
      mul_pow, real_inner_smul_right, real_inner_comm g0]
    ring
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq y (q ((k : ℤ) + 1))
  have hsub_y : q ((k : ℤ) + 1) - y = -(h ^ 2 • gradient f y) := by rw [hstep_k]; abel
  rw [hsub_y, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (sq_nonneg h), mul_pow] at hdesc
  have hdesc' : f (q ((k : ℤ) + 1)) - f y ≤ -(h ^ 2 / 2) * ‖gradient f y‖ ^ 2 := by
    have hL2 : L / 2 * (h ^ 2) ^ 2 * ‖gradient f y‖ ^ 2 ≤ h ^ 2 / 2 * ‖gradient f y‖ ^ 2 := by
      have h1 : L / 2 * (h ^ 2) ^ 2 ≤ h ^ 2 / 2 := by
        have : L * (h ^ 2) ^ 2 ≤ 1 * h ^ 2 := by
          nlinarith [sq_nonneg h, sq_nonneg (h ^ 2)]
        linarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith
  have hconv_k := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) (q (k : ℤ))
  have hconv_star := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) qStar
  have hy_q : q (k : ℤ) - y =
      -((((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1))) := by
    dsimp only [y]; abel
  have hy_star : qStar - y =
      -(q (k : ℤ) - qStar) -
        (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) := by
    dsimp only [y]; abel
  rw [hy_q, inner_neg_right, real_inner_smul_right] at hconv_k
  rw [hy_star, inner_sub_right, inner_neg_right, real_inner_smul_right] at hconv_star
  have hg0_eq : ⟪gradient f y, g0⟫_ℝ =
      ((k : ℝ) + r - 1) * ((((k : ℝ) - 1) / ((k : ℝ) + r - 1)) *
        ⟪gradient f y, q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ) +
        (r - 1) * ⟪gradient f y, q (k : ℤ) - qStar⟫_ℝ := by
    dsimp only [g0]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    congr 1
    rw [← mul_assoc, mul_div_cancel₀ _ hk_ne]
  have hcombine : ((k : ℝ) + r - 1) ^ 2 * (f (q ((k : ℤ) + 1)) - f qStar) -
      ((k : ℝ) + r - 2) ^ 2 * (f (q (k : ℤ)) - f qStar) ≤
      ((k : ℝ) + r - 1) * ⟪gradient f y, g0⟫_ℝ -
        ((k : ℝ) + r - 1) ^ 2 * (h ^ 2 / 2) * ‖gradient f y‖ ^ 2 := by
    have hk_ge0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkr_nonneg : 0 ≤ (k : ℝ) + r - 1 := by linarith
    have hsq_gap : 0 ≤ ((k : ℝ) + r - 2) ^ 2 - ((k : ℝ) + r - 1) * (k : ℝ) := by
      have hid : ((k : ℝ) + r - 2) ^ 2 - ((k : ℝ) + r - 1) * (k : ℝ) =
          (r - 3) * (k : ℝ) + (r - 2) ^ 2 := by ring
      rw [hid]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) hk_ge0) (sq_nonneg _)
    have hfk_ge : 0 ≤ f (q (k : ℤ)) - f qStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
    have hfk_drop : ((k : ℝ) + r - 1) * (k : ℝ) * (f (q (k : ℤ)) - f qStar) ≤
        ((k : ℝ) + r - 2) ^ 2 * (f (q (k : ℤ)) - f qStar) :=
      mul_le_mul_of_nonneg_right (sub_nonneg.mp hsq_gap) hfk_ge
    have hdesc_mul : ((k : ℝ) + r - 1) ^ 2 * (f (q ((k : ℤ) + 1)) - f y) ≤
        -((k : ℝ) + r - 1) ^ 2 * (h ^ 2 / 2) * ‖gradient f y‖ ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) + r - 1)]
    have hconv_k_mul : ((k : ℝ) + r - 1) * (k : ℝ) * (f y - f (q (k : ℤ))) ≤
        ((k : ℝ) + r - 1) * (k : ℝ) * ((((k : ℝ) - 1) / ((k : ℝ) + r - 1)) *
          ⟪gradient f y, q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ) := by
      have hle : f y - f (q (k : ℤ)) ≤
          (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) * ⟪gradient f y, q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ := by
        linarith
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg hkr_nonneg hk_ge0)
    have hconv_star_mul : ((k : ℝ) + r - 1) * (r - 1) * (f y - f qStar) ≤
        ((k : ℝ) + r - 1) * (r - 1) * (⟪gradient f y, q (k : ℤ) - qStar⟫_ℝ +
          (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) *
            ⟪gradient f y, q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ) := by
      have hle : f y - f qStar ≤ ⟪gradient f y, q (k : ℤ) - qStar⟫_ℝ +
          (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) *
            ⟪gradient f y, q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ := by
        linarith
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg hkr_nonneg (by linarith))
    have hsum_lhs : ((k : ℝ) + r - 1) ^ 2 * (f (q ((k : ℤ) + 1)) - f qStar) -
          ((k : ℝ) + r - 1) * (k : ℝ) * (f (q (k : ℤ)) - f qStar) =
        ((k : ℝ) + r - 1) ^ 2 * (f (q ((k : ℤ) + 1)) - f y) +
          ((k : ℝ) + r - 1) * (k : ℝ) * (f y - f (q (k : ℤ))) +
          ((k : ℝ) + r - 1) * (r - 1) * (f y - f qStar) := by
      ring
    have hsum_rhs : ((k : ℝ) + r - 1) * (k : ℝ) * ((((k : ℝ) - 1) / ((k : ℝ) + r - 1)) *
            ⟪gradient f y, q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ) +
          ((k : ℝ) + r - 1) * (r - 1) * (⟪gradient f y, q (k : ℤ) - qStar⟫_ℝ +
            (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) *
              ⟪gradient f y, q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ) =
        ((k : ℝ) + r - 1) * ⟪gradient f y, g0⟫_ℝ := by
      rw [hg0_eq]; ring
    linarith
  have hV11_diff : hbrLyapunovV11 f (f qStar) r h q ((k : ℤ) + 1) -
      hbrLyapunovV11 f (f qStar) r h q (k : ℤ) =
      2 * h ^ 2 * (((k : ℝ) + r - 1) ^ 2 * (f (q ((k : ℤ) + 1)) - f qStar) -
        ((k : ℝ) + r - 2) ^ 2 * (f (q (k : ℤ)) - f qStar)) := by
    rw [hbrLyapunovV11_apply, hbrLyapunovV11_apply]
    have hk1 : (((((k : ℤ) + 1 : ℤ) : ℝ) + r - 2)) = (k : ℝ) + r - 1 := by push_cast; ring
    rw [hk1]
    change 2 * ((k : ℝ) + r - 1) ^ 2 * h ^ 2 * (f (q ((k : ℤ) + 1)) - f qStar) -
        2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q (k : ℤ)) - f qStar) =
      2 * h ^ 2 * (((k : ℝ) + r - 1) ^ 2 * (f (q ((k : ℤ) + 1)) - f qStar) -
        ((k : ℝ) + r - 2) ^ 2 * (f (q (k : ℤ)) - f qStar))
    ring
  have hmul_2h2 := mul_le_mul_of_nonneg_left hcombine (mul_nonneg zero_le_two (sq_nonneg h))
  rw [show (hbrLyapunovV11 f (f qStar) r h q ((k : ℤ) + 1) +
        hbrLyapunovV2 qStar r q ((k : ℤ) + 1)) -
      (hbrLyapunovV11 f (f qStar) r h q (k : ℤ) + hbrLyapunovV2 qStar r q (k : ℤ)) =
      (hbrLyapunovV11 f (f qStar) r h q ((k : ℤ) + 1) -
        hbrLyapunovV11 f (f qStar) r h q (k : ℤ)) +
      (hbrLyapunovV2 qStar r q ((k : ℤ) + 1) - hbrLyapunovV2 qStar r q (k : ℤ)) by ring,
    hV11_diff, hV2_1, hV2_0, hV2_diff]
  linarith

/-- **`O(1/k^2)` suboptimality rate for `AGD_r` using the cross-term-free Lyapunov function**
for convex `L`-smooth `f`, `3 ≤ r`, `L * h ^ 2 ≤ 1`, and `h ≠ 0`. -/
theorem sub_le_of_isAGDrTraj {L : ℝ} {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) {qStar : E}
    (hmin : IsMinOn f Set.univ qStar) {r : ℝ} (hr : 3 ≤ r) {h : ℝ} (hh : h ≠ 0)
    (hstep : L * h ^ 2 ≤ 1) {q : ℤ → E} (hq : IsAGDrTraj f r h q) (k : ℕ) :
    f (q (k : ℤ)) - f qStar ≤
      (hbrLyapunovV11 f (f qStar) r h q 0 + hbrLyapunovV2 qStar r q 0) /
        (2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2) := by
  have hle : hbrLyapunovV11 f (f qStar) r h q (k : ℤ) + hbrLyapunovV2 qStar r q (k : ℤ) ≤
      hbrLyapunovV11 f (f qStar) r h q 0 + hbrLyapunovV2 qStar r q 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hd := agdrNoCrossLyapunov_step_sub_nonpos hconv hsmooth hmin hr hstep hq k
      rw [Nat.cast_succ]
      linarith
  have hk_pos : 0 < (k : ℝ) + r - 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hden : 0 < 2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 := by positivity
  rw [hbrLyapunovV11_apply, hbrLyapunovV2_apply] at hle
  refine (le_div_iff₀' hden).mpr ?_
  have hnorm_nn : 0 ≤
      ‖((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) + (r - 1) • (q (k : ℤ) - qStar)‖ ^ 2 :=
    sq_nonneg _
  have hle' : 2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q (k : ℤ)) - f qStar) +
      ‖((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) + (r - 1) • (q (k : ℤ) - qStar)‖ ^ 2 ≤
      hbrLyapunovV11 f (f qStar) r h q 0 + hbrLyapunovV2 qStar r q 0 := by
    simpa only [Int.cast_natCast] using hle
  linarith

/-- **`O(1/k^2)` suboptimality rate for Nesterov's `AGD`** (`r = 3` in position-velocity form)
for convex `L`-smooth `f`, `h ≠ 0`, and `L * h ^ 2 ≤ 1`. -/
theorem sub_le_of_isAGDTraj {L : ℝ} {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) {qStar : E}
    (hmin : IsMinOn f Set.univ qStar) {h : ℝ} (hh : h ≠ 0) (hstep : L * h ^ 2 ≤ 1)
    {q p : ℕ → E} (hq : IsAGDTraj f h q p) (k : ℕ) :
    f (q k) - f qStar ≤
      (2 * h ^ 2 * (f (q 0) - f qStar) + 4 * ‖q 0 - qStar‖ ^ 2) /
        (2 * ((k : ℝ) + 1) ^ 2 * h ^ 2) := by
  obtain ⟨hp0, hrec⟩ := isAGDTraj_iff.mp hq
  let qZ : ℤ → E := fun n ↦ if n < 0 then q 0 else q n.toNat
  have hqZ_nat (m : ℕ) : qZ (m : ℤ) = q m := by simp [qZ]
  have hqZ_neg1 : qZ (-1) = q 0 := by simp [qZ]
  have hqZ_traj : IsAGDrTraj f 3 h qZ := by
    rw [isAGDrTraj_iff]
    intro m
    have hm1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hm1, hqZ_nat, hqZ_nat]
    have hmom : (((m : ℝ) - 1) / ((m : ℝ) + 3 - 1)) • (q m - qZ ((m : ℤ) - 1)) =
        (agdMomentum m * h) • p m := by
      cases m with
      | zero =>
        rw [show ((0 : ℕ) : ℤ) - 1 = (-1 : ℤ) by ring, hqZ_neg1, sub_self, smul_zero, hp0,
          smul_zero]
      | succ n =>
        have hsub : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
        rw [hsub, hqZ_nat, (hrec n).2, smul_smul, mul_assoc, mul_one_div_cancel hh, mul_one,
          agdMomentum_apply, show ((n + 1 : ℕ) : ℝ) + 3 - 1 = ((n + 1 : ℕ) : ℝ) + 2 by ring]
    rw [hmom]
    exact (hrec m).1
  have hbd := sub_le_of_isAGDrTraj hconv hsmooth hmin le_rfl hh hstep hqZ_traj k
  rw [hqZ_nat] at hbd
  refine hbd.trans_eq ?_
  rw [hbrLyapunovV11_apply, hbrLyapunovV2_apply]
  have hqZ0 : qZ 0 = q 0 := by simpa using hqZ_nat 0
  have h2norm : ((0 : ℝ) - 1) • (q 0 - qZ ((0 : ℤ) - 1)) +
      ((3 : ℝ) - 1) • (q 0 - qStar) = (2 : ℝ) • (q 0 - qStar) := by
    rw [show ((0 : ℤ) - 1 : ℤ) = (-1 : ℤ) by ring, hqZ_neg1, sub_self, smul_zero, zero_add]
    norm_num
  rw [hqZ0]
  simp only [Int.cast_zero, zero_add, show (3 : ℝ) - 2 = 1 by ring, one_pow, mul_one]
  rw [h2norm, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
  congr 1 <;> ring

end AGDrComparison

/-! ### 3. Section 3.3 and Theorem 1 Half-Step Numerical Witnesses -/

section NumericalWitnesses

private lemma maxEigenvalue_diagonal_fin_two_eq_fst {a b : ℝ} (hba : b ≤ a)
    (hA : (Matrix.diagonal ![a, b]).PosSemidef) :
    hA.1.maxEigenvalue = a := by
  refine le_antisymm ?_ ?_
  · have hmem : hA.1.maxEigenvalue ∈ spectrum ℝ (Matrix.diagonal ![a, b]) :=
      (isGreatest_spectrum_maxEigenvalue hA.1).1
    rw [spectrum_diagonal] at hmem
    obtain ⟨i, hi⟩ := hmem
    fin_cases i <;> simp at hi <;> linarith
  · refine (isGreatest_spectrum_maxEigenvalue hA.1).2 ?_
    rw [spectrum_diagonal]
    exact ⟨0, by simp⟩

/-- **Non-degenerate `Fin 2` witness for `AGD_r` (`sub_le_of_isAGDrTraj`)**:
on `EuclideanSpace ℝ (Fin 2)` with `A = Matrix.diagonal ![1, 1 / 4]`, `f = quadObj A 0 0`,
`r = 3`, `h = 1`, `q₀ = single 0 1 + single 1 (1 / 4)`, and `q = agdrIterates f 3 1 q₀ q₀`,
`q` is an `AGD_r` trajectory, `(k ↦ q k, k ↦ velocitySeq 1 q k)` is a standard `AGD` trajectory,
`f` has `1`-Lipschitz gradient, `0 < f (q 0) - f 0`, and `q` satisfies the `O(1/k^2)`
suboptimality bound `sub_le_of_isAGDrTraj` for all `k : ℕ`. -/
theorem exists_agdr_rate_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
    let f := quadObj A 0 0
    let q₀ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (1 / 4)
    let q := agdrIterates f 3 1 q₀ q₀
    A.PosDef ∧
      IsAGDrTraj f 3 1 q ∧
        IsAGDTraj f 1 (fun k ↦ q k) (fun k ↦ velocitySeq 1 q k) ∧
        TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
        0 < f (q 0) - f 0 ∧
        ∀ k : ℕ,
          f (q (k : ℤ)) - f 0 ≤
            (hbrLyapunovV11 f (f 0) 3 1 q 0 + hbrLyapunovV2 0 3 q 0) /
              (2 * ((k : ℝ) + 3 - 2) ^ 2 * (1 : ℝ) ^ 2) := by
  intro A f q₀ q
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hL_eq : hA.posSemidef.1.maxEigenvalue = 1 :=
    maxEigenvalue_diagonal_fin_two_eq_fst (by norm_num) hA.posSemidef
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    have hs := hasLipschitzGrad_maxEigenvalue_quadObj hA.posSemidef 0 0
    rwa [hL_eq] at hs
  have hq : IsAGDrTraj f 3 1 q := isAGDrTraj_agdrIterates f 3 1 q₀ q₀
  have hsub0 : 0 < f (q 0) - f 0 := by
    have hq0 : q 0 = q₀ := agdrIterates_zero f 3 1 q₀ q₀
    rw [hq0]; dsimp only [f]; rw [quadObj_self, quadObj_apply]
    simp only [sub_zero, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp [A, q₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    norm_num
  have hinit : q (-1) = q 0 :=
    (agdrIterates_neg_one f 3 1 q₀ q₀).trans (agdrIterates_zero f 3 1 q₀ q₀).symm
  refine ⟨hA, hq, isAGDTraj_of_isAGDrTraj_three one_ne_zero hinit hq, hsmooth, hsub0, fun k ↦ ?_⟩
  exact sub_le_of_isAGDrTraj (convexOn_quadObj hA.posSemidef 0 0) hsmooth
    (isMinOn_quadObj_of_posSemidef hA.posSemidef 0 0) le_rfl one_ne_zero (by norm_num) hq k

/-- **Cross-term necessity witness**:
on `EuclideanSpace ℝ (Fin 2)` with `A = Matrix.diagonal ![1, 1 / 4]`, `r = 3`, `h = 1`
(`h ^ 2 = 1 / L < 4 / L`), `qStar = 0`, `fStar = 0`, and `q = hbIterates f 3 1 q₀ q₀`
(`q₀ = single 0 1 + single 1 (1 / 4)`), the full `hbrLyapunov` is nonincreasing along the
trajectory whereas the cross-term-free candidate `V11 + V2` strictly increases from `k = 3` to
`k = 4` (`35249085 / 67108864 < 66950953821 / 68719476736`). -/
theorem exists_hbrLyapunov_antitone_and_noCross_not_antitone_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (q : ℤ → EuclideanSpace ℝ (Fin 2)),
      IsHBrTraj (quadObj A 0 0) 3 1 q ∧
        (1 : ℝ) ^ 2 = 1 / hA.posSemidef.1.maxEigenvalue ∧
        (1 : ℝ) ^ 2 < 4 / hA.posSemidef.1.maxEigenvalue ∧
        (∀ k : ℕ,
          hbrLyapunov (quadObj A 0 0) 0 0 3 1 q ((k : ℤ) + 1) ≤
            hbrLyapunov (quadObj A 0 0) 0 0 3 1 q (k : ℤ)) ∧
        hbrLyapunovV11 (quadObj A 0 0) 0 3 1 q 3 + hbrLyapunovV2 0 3 q 3 <
          hbrLyapunovV11 (quadObj A 0 0) 0 3 1 q 4 + hbrLyapunovV2 0 3 q 4 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hL_eq : hA.posSemidef.1.maxEigenvalue = 1 :=
    maxEigenvalue_diagonal_fin_two_eq_fst (by norm_num) hA.posSemidef
  let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (1 / 4)
  let f := quadObj A 0 0
  let q : ℤ → EuclideanSpace ℝ (Fin 2) := hbIterates f 3 1 q₀ q₀
  have hq : IsHBrTraj f 3 1 q := isHBrTraj_hbIterates f 3 1 q₀ q₀
  have hstep_eq : (1 : ℝ) ^ 2 = 1 / hA.posSemidef.1.maxEigenvalue := by rw [hL_eq]; norm_num
  have hstep_lt : (1 : ℝ) ^ 2 < 4 / hA.posSemidef.1.maxEigenvalue := by rw [hL_eq]; norm_num
  have hstep_le : (1 : ℝ) ^ 2 * hA.posSemidef.1.maxEigenvalue ≤ 4 := by rw [hL_eq]; norm_num
  refine ⟨A, hA, q, hq, hstep_eq, hstep_lt, fun k ↦ ?_, ?_⟩
  · have hd := hbrLyapunov_quadObj_step_sub_nonpos hA.posSemidef 0 0 (by norm_num) one_ne_zero
      hstep_le hq k
    linarith
  · have hqm1 : q (-1) = q₀ := hbIterates_neg_one f 3 1 q₀ q₀
    have hq0 : q 0 = q₀ := hbIterates_zero f 3 1 q₀ q₀
    have hgrad (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
        gradient f x j = (![1, 1 / 4] j) * x j := by
      dsimp only [f]
      rw [gradient_quadObj hA.isHermitian.isSymm 0 0 x, sub_zero, ← Matrix.toEuclideanCLM_apply]
      change (A *ᵥ x.ofLp) j = ![1, 1 / 4] j * x.ofLp j
      simp [A, Matrix.mulVec_diagonal]
    have hstep (k : ℕ) (j : Fin 2) :
        q ((k : ℤ) + 1) j = q (k : ℤ) j +
          ((k : ℝ) - 1) / ((k : ℝ) + 2) * (q (k : ℤ) j - q ((k : ℤ) - 1) j) -
          ((k : ℝ) + 1 / 2) / ((k : ℝ) + 2) * ((![1, 1 / 4] j) * q (k : ℤ) j) := by
      have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) ((isHBrTraj_iff.mp hq) k)
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, one_mul,
        hgrad] at hs
      rw [hs]; ring
    have h00 : q 0 0 = 1 := by rw [hq0]; simp [q₀]
    have h01 : q 0 1 = 1 / 4 := by rw [hq0]; simp [q₀]
    have hm10 : q (-1) 0 = 1 := by rw [hqm1]; simp [q₀]
    have hm11 : q (-1) 1 = 1 / 4 := by rw [hqm1]; simp [q₀]
    have h10 : q 1 0 = 3 / 4 := by
      have hs := hstep 0 0; norm_num [h00, hm10] at hs; linarith
    have h11 : q 1 1 = 15 / 64 := by
      have hs := hstep 0 1; norm_num [h01, hm11] at hs; linarith
    have h20 : q 2 0 = 3 / 8 := by
      have hs := hstep 1 0; norm_num [h00, h10] at hs; linarith
    have h21 : q 2 1 = 105 / 512 := by
      have hs := hstep 1 1; norm_num [h01, h11] at hs; linarith
    have h30 : q 3 0 = 3 / 64 := by
      have hs := hstep 2 0; norm_num [h10, h20] at hs; linarith
    have h31 : q 3 1 = 2715 / 16384 := by
      have hs := hstep 2 1; norm_num [h11, h21] at hs; linarith
    have h40 : q 4 0 = -15 / 128 := by
      have hs := hstep 3 0; norm_num [h20, h30] at hs; linarith
    have h41 : q 4 1 = 15855 / 131072 := by
      have hs := hstep 3 1; norm_num [h21, h31] at hs; linarith
    have hVnc (k : ℤ) :
        hbrLyapunovV11 f 0 3 1 q k + hbrLyapunovV2 0 3 q k =
          ((k : ℝ) + 1) ^ 2 * (q k 0 ^ 2 + (1 / 4 : ℝ) * q k 1 ^ 2) +
            ((((k : ℝ) - 1) * (q k 0 - q (k - 1) 0) + 2 * q k 0) ^ 2 +
              (((k : ℝ) - 1) * (q k 1 - q (k - 1) 1) + 2 * q k 1) ^ 2) := by
      rw [hbrLyapunovV11_apply, hbrLyapunovV2_apply]
      dsimp only [f]
      rw [quadObj_apply, EuclideanSpace.real_norm_sq_eq]
      have hinner : ⟪q k - 0, A.toEuclideanLin (q k - 0)⟫_ℝ =
          q k 0 ^ 2 + (1 / 4 : ℝ) * q k 1 ^ 2 := by
        rw [sub_zero, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
        simp [A, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]; ring
      rw [hinner]
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        sub_zero]
      ring
    rw [hVnc 3, hVnc 4]
    norm_num [h20, h21, h30, h31, h40, h41]

/-- **Large step-size witness**:
on `EuclideanSpace ℝ (Fin 2)` with `A = Matrix.diagonal ![39 / 10, 1]`, `r = 3`, and `h = 1`
(`h ^ 2 = (39 / 10) / L < 4 / L`), `HB_r` remains stable and satisfies the `O(1/k^2)` suboptimality
rate `quadObj_sub_fStar_le_of_isHBrTraj`. -/
theorem quadObj_sub_fStar_le_bigStep_fin_two (k : ℕ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![39 / 10, 1]
    let f := quadObj A 0 0
    let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let q := hbIterates f 3 1 q₀ q₀
    ∃ hA : A.PosDef,
      (1 : ℝ) ^ 2 = (39 / 10 : ℝ) / hA.posSemidef.1.maxEigenvalue ∧
        (1 : ℝ) ^ 2 * hA.posSemidef.1.maxEigenvalue < 4 ∧
        f (q (k : ℤ)) - 0 ≤
          hbrLyapunov f 0 0 3 1 q 0 /
            (2 * (1 - (1 : ℝ) ^ 2 * hA.posSemidef.1.maxEigenvalue / 4) *
              (1 : ℝ) ^ 2 * ((k : ℝ) + 3 - 2) ^ 2) := by
  intro A f q₀ q
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hL_eq : hA.posSemidef.1.maxEigenvalue = 39 / 10 :=
    maxEigenvalue_diagonal_fin_two_eq_fst (by norm_num) hA.posSemidef
  have hstep_eq : (1 : ℝ) ^ 2 = (39 / 10 : ℝ) / hA.posSemidef.1.maxEigenvalue := by
    rw [hL_eq]; norm_num
  have hstep_lt : (1 : ℝ) ^ 2 * hA.posSemidef.1.maxEigenvalue < 4 := by
    rw [hL_eq]; norm_num
  refine ⟨hA, hstep_eq, hstep_lt, quadObj_sub_fStar_le_of_isHBrTraj hA.posSemidef 0 0
    (by norm_num) one_ne_zero hstep_lt (isHBrTraj_hbIterates f 3 1 q₀ q₀) ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **Non-degenerate `Fin 2` half-step witness for Theorem 1
(`quadObj_sub_fStar_le_of_isHBrTraj_half_step`)**:
on `EuclideanSpace ℝ (Fin 2)` with `A = Matrix.diagonal ![2, 1]` (`L = maxEigenvalue = 2 > 0`),
`r = 3`, `h = 1` (`h ^ 2 = 2 / L`, `h ^ 2 * L ≤ 4`), `qStar = 0`, `fStar = 0`, and
`q = hbIterates (quadObj A 0 0) 3 1 q₀ q₀` (`q₀ = single 0 1 + single 1 1`), every hypothesis of
`quadObj_sub_fStar_le_of_isHBrTraj_half_step` and
`hbrLyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le` holds, `0 < quadObj A 0 0 (q 0) - 0`,
`hbrLyapunov (quadObj A 0 0) 0 0 3 1 q` is nonnegative and nonincreasing for all `k : ℕ`, and
`quadObj A 0 0 (q k) - 0 ≤ maxEigenvalue * V_0 / (2 * (k + 1) ^ 2)` for all `k : ℕ`. -/
theorem exists_hbr_half_step_rate_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (qStar : EuclideanSpace ℝ (Fin 2))
      (fStar r h : ℝ) (q : ℤ → EuclideanSpace ℝ (Fin 2)),
      0 < hA.posSemidef.1.maxEigenvalue ∧
        2 ≤ r ∧
        h ≠ 0 ∧
        h ^ 2 = 2 / hA.posSemidef.1.maxEigenvalue ∧
        h ^ 2 * hA.posSemidef.1.maxEigenvalue ≤ 4 ∧
        0 < quadObj A qStar fStar (q 0) - fStar ∧
        IsHBrTraj (quadObj A qStar fStar) r h q ∧
        (∀ k : ℤ, 0 ≤ hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q k) ∧
        (∀ k : ℕ,
          hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q ((k : ℤ) + 1) ≤
            hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q (k : ℤ)) ∧
        (∀ k : ℕ,
          quadObj A qStar fStar (q (k : ℤ)) - fStar ≤
            hA.posSemidef.1.maxEigenvalue *
              hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q 0 /
                (2 * ((k : ℝ) + r - 2) ^ 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let f := quadObj A 0 0
  let q : ℤ → EuclideanSpace ℝ (Fin 2) := hbIterates f 3 1 q₀ q₀
  have hq : IsHBrTraj f 3 1 q := isHBrTraj_hbIterates f 3 1 q₀ q₀
  have hL_eq : hA.posSemidef.1.maxEigenvalue = 2 :=
    maxEigenvalue_diagonal_fin_two_eq_fst (by norm_num) hA.posSemidef
  have hL_pos : 0 < hA.posSemidef.1.maxEigenvalue := by rw [hL_eq]; norm_num
  have hsq : (1 : ℝ) ^ 2 = 2 / hA.posSemidef.1.maxEigenvalue := by rw [hL_eq]; norm_num
  have hstep : (1 : ℝ) ^ 2 * hA.posSemidef.1.maxEigenvalue ≤ 4 := by rw [hL_eq]; norm_num
  have hsub0 : 0 < f (q 0) - 0 := by
    have hq0 : q 0 = q₀ := hbIterates_zero f 3 1 q₀ q₀
    rw [hq0]; dsimp only [f]; rw [quadObj_apply]
    simp only [sub_zero, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp [A, q₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    norm_num
  refine ⟨A, hA, 0, 0, 3, 1, q, hL_pos, by norm_num, one_ne_zero, hsq, hstep, hsub0, hq,
    fun k ↦ hbrLyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le hA.posSemidef 0 0 3 one_ne_zero
      hstep q k,
    fun k ↦ ?_,
    fun k ↦ quadObj_sub_fStar_le_of_isHBrTraj_half_step hA.posSemidef hL_pos 0 0 (by norm_num) hsq
      hq (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hd := hbrLyapunov_quadObj_step_sub_nonpos hA.posSemidef 0 0 (by norm_num) one_ne_zero
    hstep hq k
  linarith

end NumericalWitnesses

end Papers.arxiv_2301_05799

end
