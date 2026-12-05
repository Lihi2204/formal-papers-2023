module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2309_12654.Cylinders
public import Papers.arxiv_2309_12654.RuelleOperator

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential $\psi$-Mixing of $\theta$-Expansion Digits (Lemma 4.3)

Formalization of Lemma 4.3 (`lema4.3`, equation `(4.1)`) of Sebe, Lascu, and Selmi
(`arXiv:2309.12654`) on top of `Papers.«arxiv-2309.12654».Cylinders` and
`Papers.«arxiv-2309.12654».RuelleOperator`:

1. **Conditional distribution function `thetaCylCondCDF0`**: for a cylinder
   $C_k = \text{thetaCylinder}\,m\,a\,k$ ($1 \le m$, $1 \le k$, $m \le a_j$), defines
   $f_{\theta, 0}(x) = \gamma_\theta(T_\theta^k < x \mid C_k)$, proves boundary values
   `f_0(0) = 0`, `f_0(θ) = 1`, `ContDiffOn ℝ 2`, exact derivative formula, and a uniform bound
   $\|g'_{\theta, 0}\|_\infty \le 28$ independent of $k$ and $a$.
2. **Pullback density integral identity**: proves by change of variables and dominated
   convergence that for all $r : \mathbb{N}$ and Borel sets $F$,
   $\gamma_\theta(T_\theta^{-(k+r)}(F) \cap C_k) = \gamma_\theta(C_k) \int_{F \cap [0,\theta]}
   ((\mathcal{L}_\theta)^r f_{\theta, 0})'(x)\,dx$.
3. **Exponential convergence of conditional densities**: combines `thetaRuelle_contraction` with
   the integral normalization on $[0, \theta]$ to prove
   $|f'_{\theta, r}(x) - \rho_\theta(x)| \le 28\,q_\theta^r\,\rho_\theta(x)$ and the cylinder
   $\psi$-mixing bound.
4. **Lemma 4.3 (`(4.1)`) and $\psi$-mixing interfaces**: lifts from cylinders and preimages to all
   $A \in \mathcal{B}_1^k = \text{thetaPastSigma}\,m\,k$ and
   $B \in \mathcal{B}_{k+n}^\infty = \text{thetaFutureSigma}\,m\,(k+n)$, yielding
   `thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le`, `isPaperPsiMixing_thetaDigit`, and
   `isPsiMixing_thetaDigit`.

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaCylCondCDF0`,
  `thetaCylCondCDF0_def`,
  `thetaGaussMeasure_real_thetaCylinder_eq`,
  `thetaGaussMeasure_real_thetaCylinder_pos`,
  `thetaGaussMeasure_real_thetaCylinder_lower_bound`,
  `thetaCylCondCDF0_zero`,
  `thetaCylCondCDF0_thetaParam`,
  `contDiffOn_thetaCylCondCDF0`,
  `derivWithin_thetaCylCondCDF0`,
  `abs_derivWithin_thetaRuelleAux_thetaCylCondCDF0_le`.
- `thetaGaussMeasure_real_preimage_iterate_inter_thetaCylinder`,
  `abs_thetaGaussMeasure_real_thetaCylinder_inter_preimage_sub_le`.
- `thetaPsiConst`,
  `thetaPsiConst_def`,
  `thetaPsiConst_pos`,
  `thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le`,
  `isPaperPsiMixing_thetaDigit`,
  `isPsiMixing_thetaDigit`.

## Source correspondence

- `main.tex` (Section 4, lines 521--605):
  - Conditional distribution $f_{\theta, 0}$ and uniform bound:
    `thetaCylCondCDF0`,
    `abs_derivWithin_thetaRuelleAux_thetaCylCondCDF0_le`.
  - Density convergence `(4.005)`--`(4.006)`:
    `abs_thetaGaussMeasure_real_thetaCylinder_inter_preimage_sub_le`.
  - Lemma 4.3 (`lema4.3`, `(4.1)`):
    `thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le`,
    `isPaperPsiMixing_thetaDigit`,
    `isPsiMixing_thetaDigit`.

## Formalization notes

The lower equivalence bound in `Papers.arxiv_2309_12654.ThetaExpansion` (`Basic.lean`) includes the
Jacobian factor `m`, giving `1 / ((m + 1) * log(1 + θ^2) * q_k * (q_k + θ q_{k-1}))` for the
cylinder lower bound while still yielding a uniform constant `28` independent of `m`, `k`, and `a`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Conditional Distribution Function $f_{\theta, 0}$ and Uniform Derivative Bound -/

section CondCDF0

/-- Conditional cumulative distribution function
$f_{\theta, 0}(x) = \gamma_\theta(T_\theta^k < x \mid C_k)$ on $[0, \theta]$ for a cylinder
$C_k = \mathrm{thetaCylinder}\,m\,a\,k$. -/
noncomputable def thetaCylCondCDF0 (m : ℕ) (a : ℕ → ℕ) (k : ℕ) (x : ℝ) : ℝ :=
  (((thetaGaussMeasure m).real (thetaCylinder m a k))⁻¹ * (-1 : ℝ) ^ k /
      Real.log (1 + (thetaParam m) ^ 2)) *
    (Real.log (1 + thetaParam m * thetaFinEvalWithTail m a k x) -
      Real.log (1 + thetaParam m * (thetaNum m a k / thetaDen m a k)))

/-- Definitional unfolding of `thetaCylCondCDF0`. -/
theorem thetaCylCondCDF0_def (m : ℕ) (a : ℕ → ℕ) (k : ℕ) (x : ℝ) :
    thetaCylCondCDF0 m a k x =
      (((thetaGaussMeasure m).real (thetaCylinder m a k))⁻¹ * (-1 : ℝ) ^ k /
          Real.log (1 + (thetaParam m) ^ 2)) *
        (Real.log (1 + thetaParam m * thetaFinEvalWithTail m a k x) -
          Real.log (1 + thetaParam m * (thetaNum m a k / thetaDen m a k))) := rfl

private lemma log_one_add_thetaParam_sq_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < Real.log (1 + (thetaParam m) ^ 2) :=
  Real.log_pos (by linarith [sq_pos_of_pos (thetaParam_pos hm)])

private lemma continuousOn_thetaGaussDensity {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (thetaGaussDensity m) (Icc 0 (thetaParam m)) := by
  have hθ := thetaParam_pos hm
  rw [show thetaGaussDensity m = fun x ↦
      (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / (1 + thetaParam m * x)) from
    funext (thetaGaussDensity_def m)]
  exact continuousOn_const.mul (continuousOn_const.div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun x hx ↦ by nlinarith [hx.1])

private lemma thetaGaussDensity_nonneg {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ thetaGaussDensity m x := by
  have hθ := thetaParam_pos hm; have hlog := log_one_add_thetaParam_sq_pos hm
  rw [thetaGaussDensity_def]; positivity

private lemma thetaGaussMeasure_real_eq_setIntegral {m : ℕ} (hm : 1 ≤ m) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (thetaGaussMeasure m).real S = ∫ x in S ∩ Icc 0 (thetaParam m), thetaGaussDensity m x := by
  have hS_inter : MeasurableSet (S ∩ Icc 0 (thetaParam m)) := hS.inter measurableSet_Icc
  have hint : Integrable (thetaGaussDensity m) (volume.restrict (S ∩ Icc 0 (thetaParam m))) :=
    ((continuousOn_thetaGaussDensity hm).integrableOn_Icc).mono_set inter_subset_right
  have hnn : 0 ≤ᵐ[volume.restrict (S ∩ Icc 0 (thetaParam m))] thetaGaussDensity m :=
    ae_restrict_of_forall_mem hS_inter fun _ hx ↦ thetaGaussDensity_nonneg hm hx.2.1
  have hmeas : thetaGaussMeasure m S =
      ENNReal.ofReal (∫ x in S ∩ Icc 0 (thetaParam m), thetaGaussDensity m x) := by
    rw [thetaGaussMeasure_def, withDensity_apply _ hS, Measure.restrict_restrict hS]
    exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg hS_inter fun _ hx ↦ thetaGaussDensity_nonneg hm hx.2.1

private lemma thetaGaussMeasure_real_interval {m : ℕ} (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ thetaParam m) :
    (thetaGaussMeasure m).real (Ico u v) =
        (Real.log (1 + thetaParam m * v) - Real.log (1 + thetaParam m * u)) /
          Real.log (1 + (thetaParam m) ^ 2) ∧
      (thetaGaussMeasure m).real (Ioc u v) =
        (Real.log (1 + thetaParam m * v) - Real.log (1 + thetaParam m * u)) /
          Real.log (1 + (thetaParam m) ^ 2) ∧
      (thetaGaussMeasure m).real (Icc u v) =
        (Real.log (1 + thetaParam m * v) - Real.log (1 + thetaParam m * u)) /
          Real.log (1 + (thetaParam m) ^ 2) := by
  have hθ := thetaParam_pos hm; have hlog := log_one_add_thetaParam_sq_pos hm
  let Φ : ℝ → ℝ := fun x ↦ Real.log (1 + thetaParam m * x) / Real.log (1 + (thetaParam m) ^ 2)
  have hΦ_d : ∀ x ∈ uIcc u v, HasDerivAt Φ (thetaGaussDensity m x) x := fun x hx ↦ by
    rw [uIcc_of_le huv] at hx
    have hpos : 0 < 1 + thetaParam m * x := by nlinarith [hx.1]
    have hlin : HasDerivAt (fun t ↦ 1 + thetaParam m * t) (thetaParam m) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (thetaParam m)).const_add 1
    refine ((hlin.log hpos.ne').div_const _).congr_deriv ?_
    rw [thetaGaussDensity_def]; field_simp [hlog.ne', hpos.ne']
  have hIcc : (thetaGaussMeasure m).real (Icc u v) = Φ v - Φ u := by
    rw [thetaGaussMeasure_real_eq_setIntegral hm measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hu hv), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le huv, intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_d
        (((continuousOn_thetaGaussDensity hm).mono
          (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable)]
  have hIco : (thetaGaussMeasure m).real (Ico u v) = (thetaGaussMeasure m).real (Icc u v) := by
    rw [thetaGaussMeasure_real_eq_setIntegral hm measurableSet_Ico,
      thetaGaussMeasure_real_eq_setIntegral hm measurableSet_Icc]
    exact setIntegral_congr_set (EventuallyEqSet.inter Ico_ae_eq_Icc .rfl)
  have hIoc : (thetaGaussMeasure m).real (Ioc u v) = (thetaGaussMeasure m).real (Icc u v) := by
    rw [thetaGaussMeasure_real_eq_setIntegral hm measurableSet_Ioc,
      thetaGaussMeasure_real_eq_setIntegral hm measurableSet_Icc]
    exact setIntegral_congr_set (EventuallyEqSet.inter Ioc_ae_eq_Icc .rfl)
  dsimp only [Φ] at hIcc; rw [← sub_div] at hIcc
  exact ⟨hIco.trans hIcc, hIoc.trans hIcc, hIcc⟩

/-- Exact logarithmic formula for `(thetaGaussMeasure m).real (thetaCylinder m a k)`. -/
theorem thetaGaussMeasure_real_thetaCylinder_eq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    (thetaGaussMeasure m).real (thetaCylinder m a k) =
      (-1 : ℝ) ^ k / Real.log (1 + (thetaParam m) ^ 2) *
        (Real.log (1 + thetaParam m * ((thetaNum m a k + thetaParam m * thetaNumPrev m a k) /
            (thetaDen m a k + thetaParam m * thetaDenPrev m a k))) -
          Real.log (1 + thetaParam m * (thetaNum m a k / thetaDen m a k))) := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hLR := (thetaCylinderLeft_lt_thetaCylinderRight hm ha1).le
  have hsub := thetaClosedCylinder_subset_Icc hm ha
  have hint := thetaGaussMeasure_real_interval hm (hsub (left_mem_Icc.mpr hLR)).1 hLR
    (hsub (right_mem_Icc.mpr hLR)).2
  rw [thetaCylinder_def]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte, pow_zero, one_div, thetaNum_zero, thetaNumPrev_zero, mul_one, zero_add,
      thetaDen_zero, thetaDenPrev_zero, mul_zero, add_zero, div_one, Real.log_one, sub_zero,
      ← sq, inv_mul_cancel₀ (log_one_add_thetaParam_sq_pos hm).ne']
    simpa only [thetaCylinderLeft_zero, thetaCylinderRight_zero, mul_zero, add_zero, Real.log_one,
      sub_zero, ← sq, div_self (log_one_add_thetaParam_sq_pos hm).ne'] using
      (thetaGaussMeasure_real_interval hm le_rfl (thetaParam_nonneg m) le_rfl).2.2
  · simp only [hk0, ↓reduceIte]
    rcases Nat.even_or_odd k with he | ho
    · simp only [he, ↓reduceIte, thetaCylinderLeft_def, thetaCylinderRight_def, he.neg_one_pow]
      have h1 := hint.1
      simp only [thetaCylinderLeft_def, thetaCylinderRight_def, he, ↓reduceIte] at h1
      rw [h1, div_eq_mul_inv, mul_comm, one_div]
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ↓reduceIte, thetaCylinderLeft_def, thetaCylinderRight_def, ho.neg_one_pow]
      have h2 := hint.2.1
      simp only [thetaCylinderLeft_def, thetaCylinderRight_def, hne, ↓reduceIte] at h2
      rw [h2]; ring

/-- Lower equivalence bound on `(thetaGaussMeasure m).real (thetaCylinder m a k)` using
`thetaLebesgueMeasure_div_le_thetaGaussMeasure`. -/
theorem thetaGaussMeasure_real_thetaCylinder_lower_bound {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    1 / (((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2) * thetaDen m a k *
        (thetaDen m a k + thetaParam m * thetaDenPrev m a k)) ≤
      (thetaGaussMeasure m).real (thetaCylinder m a k) := by
  have hP_lam := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hP_gam := isProbabilityMeasure_thetaGaussMeasure hm
  have hlog_pos := log_one_add_thetaParam_sq_pos hm
  have hc_pos : 0 < ((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2) := by positivity
  have hreal : (thetaLebesgueMeasure m).real (thetaCylinder m a k) /
      (((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2)) ≤
      (thetaGaussMeasure m).real (thetaCylinder m a k) := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hc_pos.le, ← ENNReal.toReal_div]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (thetaLebesgueMeasure_div_le_thetaGaussMeasure hm (thetaCylinder m a k))
  rw [thetaLebesgueMeasure_real_thetaCylinder hm ha, div_div] at hreal
  exact (le_of_eq (by congr 1; ring)).trans hreal

/-- Strict positivity of `(thetaGaussMeasure m).real (thetaCylinder m a k)`. -/
theorem thetaGaussMeasure_real_thetaCylinder_pos {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    0 < (thetaGaussMeasure m).real (thetaCylinder m a k) := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hq := thetaDen_pos hm ha1; have hqp := (thetaDen_nonneg m a k).2
  have hθ := thetaParam_pos hm; have hlog := log_one_add_thetaParam_sq_pos hm
  exact lt_of_lt_of_le (by positivity) (thetaGaussMeasure_real_thetaCylinder_lower_bound hm ha)

/-- Left boundary value `thetaCylCondCDF0 m a k 0 = 0`. -/
theorem thetaCylCondCDF0_zero {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    thetaCylCondCDF0 m a k 0 = 0 := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  rw [thetaCylCondCDF0_def, thetaFinEvalWithTail_eq_div hm ha1 le_rfl]; simp

/-- Right boundary value `thetaCylCondCDF0 m a k (thetaParam m) = 1`. -/
theorem thetaCylCondCDF0_thetaParam {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    thetaCylCondCDF0 m a k (thetaParam m) = 1 := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hpos := thetaGaussMeasure_real_thetaCylinder_pos hm ha
  have hlog := log_one_add_thetaParam_sq_pos hm
  have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [thetaCylCondCDF0_def, thetaFinEvalWithTail_eq_div hm ha1 (thetaParam_nonneg m),
    thetaGaussMeasure_real_thetaCylinder_eq hm ha]
  set L := Real.log (1 + thetaParam m * ((thetaNum m a k + thetaParam m * thetaNumPrev m a k) /
      (thetaDen m a k + thetaParam m * thetaDenPrev m a k))) -
    Real.log (1 + thetaParam m * (thetaNum m a k / thetaDen m a k))
  have hL : L ≠ 0 := fun h0 ↦ by
    have hgam := thetaGaussMeasure_real_thetaCylinder_eq hm ha
    change _ = (-1 : ℝ) ^ k / Real.log (1 + (thetaParam m) ^ 2) * L at hgam
    rw [h0, mul_zero] at hgam; exact hpos.ne' hgam
  calc (((-1 : ℝ) ^ k / Real.log (1 + (thetaParam m) ^ 2) * L)⁻¹ * (-1 : ℝ) ^ k /
        Real.log (1 + (thetaParam m) ^ 2)) * L
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (L / L) *
          (Real.log (1 + (thetaParam m) ^ 2) / Real.log (1 + (thetaParam m) ^ 2)) /
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
        field_simp [hlog.ne', hL, pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]
    _ = 1 := by rw [hpow2, div_self hL, div_self hlog.ne']; norm_num

private lemma thetaCylCondCDF0_eq_log_sub {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) {x : ℝ} (hx0 : 0 ≤ x) :
    let p := thetaNum m a k; let p' := thetaNumPrev m a k
    let q := thetaDen m a k; let q' := thetaDenPrev m a k
    let c := ((thetaGaussMeasure m).real (thetaCylinder m a k))⁻¹ * (-1 : ℝ) ^ k /
      Real.log (1 + (thetaParam m) ^ 2)
    thetaCylCondCDF0 m a k x =
      c * (Real.log ((q + thetaParam m * p) + x * (q' + thetaParam m * p')) -
        Real.log (q + x * q') - Real.log (1 + thetaParam m * (p / q))) := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hq := thetaDen_pos hm ha1
  have hqp := (thetaDen_nonneg m a k).2; have hp := (thetaNum_nonneg m a k).1
  have hpp := (thetaNum_nonneg m a k).2
  have hden : 0 < thetaDen m a k + x * thetaDenPrev m a k := by positivity
  have hnum : 0 < (thetaDen m a k + thetaParam m * thetaNum m a k) +
      x * (thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k) := by positivity
  have hfrac : 1 + thetaParam m * thetaFinEvalWithTail m a k x =
      ((thetaDen m a k + thetaParam m * thetaNum m a k) +
        x * (thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k)) /
        (thetaDen m a k + x * thetaDenPrev m a k) := by
    rw [thetaFinEvalWithTail_eq_div hm ha1 hx0]; field_simp [hden.ne']; ring
  rw [thetaCylCondCDF0_def, hfrac, Real.log_div hnum.ne' hden.ne']

/-- $C^2[0, \theta]$ regularity of `thetaCylCondCDF0 m a k`. -/
theorem contDiffOn_thetaCylCondCDF0 {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    ContDiffOn ℝ 2 (thetaCylCondCDF0 m a k) (Icc 0 (thetaParam m)) := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hq := thetaDen_pos hm ha1
  have hqp := (thetaDen_nonneg m a k).2; have hp := (thetaNum_nonneg m a k).1
  have hpp := (thetaNum_nonneg m a k).2
  let A := thetaDen m a k + thetaParam m * thetaNum m a k
  let B := thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k
  let c := ((thetaGaussMeasure m).real (thetaCylinder m a k))⁻¹ * (-1 : ℝ) ^ k /
    Real.log (1 + (thetaParam m) ^ 2)
  have hF_cd : ContDiffOn ℝ 2 (fun x ↦ c * (Real.log (A + x * B) -
      Real.log (thetaDen m a k + x * thetaDenPrev m a k) -
      Real.log (1 + thetaParam m * (thetaNum m a k / thetaDen m a k)))) (Icc 0 (thetaParam m)) := by
    refine contDiffOn_const.mul (((ContDiffOn.log ?_ fun x hx ↦ ?_).sub
      (ContDiffOn.log ?_ fun x hx ↦ ?_)).sub contDiffOn_const)
    · exact (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
    · exact (by have := hx.1; positivity : 0 < A + x * B).ne'
    · exact (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
    · exact (by have := hx.1; positivity : 0 < thetaDen m a k + x * thetaDenPrev m a k).ne'
  exact hF_cd.congr fun x hx ↦ thetaCylCondCDF0_eq_log_sub hm ha hx.1

/-- Explicit derivative formula for `thetaCylCondCDF0 m a k` on `[0, \theta]`. -/
theorem derivWithin_thetaCylCondCDF0 {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) {x : ℝ} (hx : x ∈ Icc 0 (thetaParam m)) :
    derivWithin (thetaCylCondCDF0 m a k) (Icc 0 (thetaParam m)) x =
      ((thetaGaussMeasure m).real (thetaCylinder m a k) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ *
        thetaParam m / ((thetaDen m a k + x * thetaDenPrev m a k) *
          ((thetaDen m a k + thetaParam m * thetaNum m a k) +
            x * (thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k))) := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hq := thetaDen_pos hm ha1
  have hqp := (thetaDen_nonneg m a k).2; have hp := (thetaNum_nonneg m a k).1
  have hpp := (thetaNum_nonneg m a k).2
  let p := thetaNum m a k; let p' := thetaNumPrev m a k
  let q := thetaDen m a k; let q' := thetaDenPrev m a k
  let A := q + thetaParam m * p; let B := q' + thetaParam m * p'
  let c := ((thetaGaussMeasure m).real (thetaCylinder m a k))⁻¹ * (-1 : ℝ) ^ k /
    Real.log (1 + (thetaParam m) ^ 2)
  have hAB : 0 < A + x * B := by dsimp only [A, B, q, p, q', p']; have := hx.1; positivity
  have hqq : 0 < q + x * q' := by dsimp only [q, q']; have := hx.1; positivity
  have hd1 : HasDerivAt (fun t ↦ A + t * B) B x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const B).const_add A
  have hd2 : HasDerivAt (fun t ↦ q + t * q') q' x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const q').const_add q
  have hdF := (((hd1.log hAB.ne').sub (hd2.log hqq.ne')).sub (hasDerivAt_const x
    (Real.log (1 + thetaParam m * (p / q))))).const_mul c
  have hcas : p' * q - p * q' = (-1 : ℝ) ^ k := thetaNumPrev_mul_thetaDen_sub m a k
  have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hnum_eq : B * (q + x * q') - (A + x * B) * q' = thetaParam m * (-1 : ℝ) ^ k := by
    dsimp only [A, B]; linear_combination thetaParam m * hcas
  have halg : c * (B / (A + x * B) - q' / (q + x * q') - 0) =
      ((thetaGaussMeasure m).real (thetaCylinder m a k) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ *
        thetaParam m / ((q + x * q') * (A + x * B)) := by
    have hgam0 := (thetaGaussMeasure_real_thetaCylinder_pos hm ha).ne'
    have hlog0 := (log_one_add_thetaParam_sq_pos hm).ne'
    rw [sub_zero, div_sub_div _ _ hAB.ne' hqq.ne', hnum_eq]; dsimp only [c]
    calc (((thetaGaussMeasure m).real (thetaCylinder m a k))⁻¹ * (-1 : ℝ) ^ k /
            Real.log (1 + (thetaParam m) ^ 2)) *
            (thetaParam m * (-1 : ℝ) ^ k / ((A + x * B) * (q + x * q')))
        = ((thetaGaussMeasure m).real (thetaCylinder m a k) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ *
            thetaParam m / ((q + x * q') * (A + x * B)) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
          field_simp [hgam0, hlog0, hAB.ne', hqq.ne']
      _ = _ := by rw [hpow2, mul_one]
  exact ((hdF.congr_deriv halg).hasDerivWithinAt.congr
    (fun _ hy ↦ thetaCylCondCDF0_eq_log_sub hm ha (mem_Icc.mp hy).1)
    (thetaCylCondCDF0_eq_log_sub hm ha hx.1)).derivWithin (uniqueDiffOn_Icc hθ x hx)

private lemma thetaRuelleAux_thetaCylCondCDF0_eq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) {x : ℝ} (hx : x ∈ Icc 0 (thetaParam m)) :
    let q := thetaDen m a k; let q' := thetaDenPrev m a k
    let A := q + thetaParam m * thetaNum m a k
    let B := q' + thetaParam m * thetaNumPrev m a k
    let P := thetaParam m / ((thetaGaussMeasure m).real (thetaCylinder m a k) *
      Real.log (1 + (thetaParam m) ^ 2) * q * A)
    thetaRuelleAux m (thetaCylCondCDF0 m a k) x =
      P * ((thetaParam m * x + 1) / ((1 + x * (q' / q)) * (1 + x * (B / A)))) := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hq := thetaDen_pos hm ha1
  have hqp := (thetaDen_nonneg m a k).2; have hp := (thetaNum_nonneg m a k).1
  have hpp := (thetaNum_nonneg m a k).2
  have hA : 0 < thetaDen m a k + thetaParam m * thetaNum m a k := by positivity
  have hgam := thetaGaussMeasure_real_thetaCylinder_pos hm ha
  have hlog := log_one_add_thetaParam_sq_pos hm
  have hd1 : 0 < thetaDen m a k + x * thetaDenPrev m a k := by have := hx.1; positivity
  have hd2 : 0 < (thetaDen m a k + thetaParam m * thetaNum m a k) +
      x * (thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k) := by have := hx.1; positivity
  have h1s : 1 + x * (thetaDenPrev m a k / thetaDen m a k) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx.1 (div_nonneg hqp hq.le))).ne'
  have h1t : 1 + x * ((thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k) /
      (thetaDen m a k + thetaParam m * thetaNum m a k)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx.1 (div_nonneg (by positivity) hA.le))).ne'
  rw [thetaRuelleAux_def, derivWithin_thetaCylCondCDF0 hm ha hx]
  dsimp only; field_simp [hgam.ne', hlog.ne', hq.ne', hA.ne', hd1.ne', hd2.ne', h1s, h1t]

private lemma thetaNumPrev_add_le_mul_thetaDen {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (hk : 1 ≤ k) (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k ≤
      2 * thetaParam m * (thetaDen m a k + thetaParam m * thetaNum m a k) := by
  have hθ := thetaParam_pos hm; have hθ1 := thetaParam_le_one hm
  have hθ2 : (thetaParam m) ^ 2 ≤ 1 := by
    rw [sq]; simpa using mul_le_mul hθ1 hθ1 hθ.le zero_le_one
  have hp := (thetaNum_nonneg m a k).1
  have ⟨_, hprev_le⟩ := one_le_thetaDen_and_prev_le_mul hm ha
  have hA : thetaDen m a k ≤ thetaDen m a k + thetaParam m * thetaNum m a k :=
    le_add_of_nonneg_right (mul_nonneg hθ.le hp)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [thetaDenPrev_succ, thetaDen_zero, thetaNumPrev_succ, thetaNum_zero, mul_zero, add_zero]
    have ham : (m : ℝ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl le_rfl
    have hmθ : (thetaParam m)⁻¹ ≤ (a 1 : ℝ) * thetaParam m := by
      rw [← natCast_mul_thetaParam_eq_inv hm]; exact mul_le_mul_of_nonneg_right ham hθ.le
    have h1 : 1 ≤ thetaParam m * thetaDen m a 1 := by
      rw [thetaDen_one]; calc 1 = thetaParam m * (thetaParam m)⁻¹ := (mul_inv_cancel₀ hθ.ne').symm
        _ ≤ thetaParam m * ((a 1 : ℝ) * thetaParam m) := mul_le_mul_of_nonneg_left hmθ hθ.le
    nlinarith [mul_le_mul_of_nonneg_left hA hθ.le]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk2
    have ha_j : ∀ i, 1 ≤ i → i ≤ j + 1 → m ≤ a i := fun i h1 h2 ↦ ha i h1 (by omega)
    have ha1_j : ∀ i, 1 ≤ i → i ≤ j + 1 → 1 ≤ a i := fun i h1 h2 ↦ hm.trans (ha_j i h1 h2)
    have hqj := thetaDen_pos hm ha1_j
    have hmem : thetaNum m a (j + 1) / thetaDen m a (j + 1) ∈ Icc 0 (thetaParam m) := by
      have heval : thetaNum m a (j + 1) / thetaDen m a (j + 1) =
          thetaFinEvalWithTail m a (j + 1) 0 := by
        simpa [thetaFinEval_def] using (thetaFinEval_eq_div hm ha1_j).symm
      rw [heval]
      exact thetaClosedCylinder_subset_Icc hm ha_j
        ((thetaClosedCylinder_eq_image hm ha1_j).symm ▸ ⟨0, ⟨le_rfl, hθ.le⟩, rfl⟩)
    have hp_le : thetaNum m a (j + 1) ≤ thetaParam m * thetaDen m a (j + 1) :=
      (div_le_iff₀ hqj).mp hmem.2
    have hsucc : k = (j + 1) + 1 := by omega
    rw [hsucc, thetaDenPrev_succ] at hprev_le; rw [hsucc, thetaDenPrev_succ, thetaNumPrev_succ]
    calc thetaDen m a (j + 1) + thetaParam m * thetaNum m a (j + 1)
        ≤ thetaDen m a (j + 1) + thetaParam m * (thetaParam m * thetaDen m a (j + 1)) := by
          linarith [mul_le_mul_of_nonneg_left hp_le hθ.le]
      _ = (1 + (thetaParam m) ^ 2) * thetaDen m a (j + 1) := by ring
      _ ≤ 2 * thetaDen m a (j + 1) := by nlinarith [hqj.le]
      _ ≤ 2 * (thetaParam m * thetaDen m a ((j + 1) + 1)) := by linarith
      _ ≤ 2 * thetaParam m * (thetaDen m a ((j + 1) + 1) +
            thetaParam m * thetaNum m a ((j + 1) + 1)) := by
          rw [← hsucc]; nlinarith [mul_le_mul_of_nonneg_left hA hθ.le]

private lemma thetaCylCondCDF0_prefactor_le {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) :
    let q := thetaDen m a k; let A := q + thetaParam m * thetaNum m a k
    thetaParam m / ((thetaGaussMeasure m).real (thetaCylinder m a k) *
        Real.log (1 + (thetaParam m) ^ 2) * q * A) ≤ 4 * (thetaParam m)⁻¹ := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hθ1 := thetaParam_le_one hm
  have hq := thetaDen_pos hm ha1; have hqp := (thetaDen_nonneg m a k).2
  have hp := (thetaNum_nonneg m a k).1; have hlog := log_one_add_thetaParam_sq_pos hm
  let q := thetaDen m a k; let q' := thetaDenPrev m a k
  let A := q + thetaParam m * thetaNum m a k
  have hA : 0 < A := by dsimp only [A, q]; positivity
  have hmθ : ((m : ℝ) + 1) * thetaParam m ≤ 2 * (thetaParam m)⁻¹ := by
    have : thetaParam m ≤ (thetaParam m)⁻¹ := hθ1.trans ((one_le_inv₀ hθ).mpr hθ1)
    rw [add_mul, one_mul, natCast_mul_thetaParam_eq_inv hm]; linarith
  have hq_ratio : (q + thetaParam m * q') / A ≤ 2 := by
    have hθ2 : (thetaParam m) ^ 2 ≤ 1 := by
      rw [sq]; simpa using mul_le_mul hθ1 hθ1 hθ.le zero_le_one
    have h1 : q + thetaParam m * q' ≤ 2 * q := by
      have hprev := (one_le_thetaDen_and_prev_le_mul hm ha).2
      calc q + thetaParam m * q' ≤ q + thetaParam m * (thetaParam m * q) := by
            linarith [mul_le_mul_of_nonneg_left hprev hθ.le]
        _ = (1 + (thetaParam m) ^ 2) * q := by ring
        _ ≤ 2 * q := by nlinarith [hq.le]
    have hqA : q ≤ A := le_add_of_nonneg_right (mul_nonneg hθ.le hp)
    exact (div_le_iff₀ hA).mpr (by linarith)
  have hden_lb : A / (((m : ℝ) + 1) * (q + thetaParam m * q')) ≤
      (thetaGaussMeasure m).real (thetaCylinder m a k) *
        Real.log (1 + (thetaParam m) ^ 2) * q * A := by
    have hmul := mul_le_mul_of_nonneg_right (thetaGaussMeasure_real_thetaCylinder_lower_bound hm ha)
      (mul_nonneg (mul_nonneg hlog.le hq.le) hA.le)
    refine le_of_eq_of_le ?_ (hmul.trans_eq (by ring))
    dsimp only [q, q']; field_simp [hlog.ne', hq.ne', show 0 < q + thetaParam m * q' by positivity]
  calc thetaParam m / ((thetaGaussMeasure m).real (thetaCylinder m a k) *
        Real.log (1 + (thetaParam m) ^ 2) * q * A)
      ≤ thetaParam m / (A / (((m : ℝ) + 1) * (q + thetaParam m * q'))) :=
        div_le_div_of_nonneg_left hθ.le (div_pos hA (by positivity)) hden_lb
    _ = ((m : ℝ) + 1) * thetaParam m * ((q + thetaParam m * q') / A) := by field_simp [hA.ne']
    _ ≤ (2 * (thetaParam m)⁻¹) * 2 := mul_le_mul hmθ hq_ratio (by positivity) (by positivity)
    _ = 4 * (thetaParam m)⁻¹ := by ring

/-- Uniform bound `‖g'_{θ, 0}‖_∞ ≤ 28` on `[0, \theta]`, independent of `k` and `a`. -/
theorem abs_derivWithin_thetaRuelleAux_thetaCylCondCDF0_le {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    {k : ℕ} (hk : 1 ≤ k) (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) {x : ℝ}
    (hx : x ∈ Icc 0 (thetaParam m)) :
    |derivWithin (thetaRuelleAux m (thetaCylCondCDF0 m a k)) (Icc 0 (thetaParam m)) x| ≤ 28 := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hx0 := hx.1
  have hq := thetaDen_pos hm ha1; have hqp := (thetaDen_nonneg m a k).2
  have hp := (thetaNum_nonneg m a k).1; have hpp := (thetaNum_nonneg m a k).2
  have hgam := thetaGaussMeasure_real_thetaCylinder_pos hm ha
  have hlog := log_one_add_thetaParam_sq_pos hm
  let q := thetaDen m a k; let q' := thetaDenPrev m a k
  let A := q + thetaParam m * thetaNum m a k; let B := q' + thetaParam m * thetaNumPrev m a k
  let s := q' / q; let t := B / A
  let P := thetaParam m / ((thetaGaussMeasure m).real (thetaCylinder m a k) *
    Real.log (1 + (thetaParam m) ^ 2) * q * A)
  have hA : 0 < A := by dsimp only [A, q]; positivity
  have hs0 : 0 ≤ s := div_nonneg hqp hq.le
  have hsθ : s ≤ thetaParam m := (div_le_iff₀ hq).mpr
    (by simpa [mul_comm] using (one_le_thetaDen_and_prev_le_mul hm ha).2)
  have ht0 : 0 ≤ t := div_nonneg (by dsimp only [B, q']; positivity) hA.le
  have ht2θ : t ≤ 2 * thetaParam m :=
    (div_le_iff₀ hA).mpr (thetaNumPrev_add_le_mul_thetaDen hm hk ha)
  have h1s : 1 ≤ 1 + x * s := by linarith [mul_nonneg hx0 hs0]
  have h1t : 1 ≤ 1 + x * t := by linarith [mul_nonneg hx0 ht0]
  have hd_G : HasDerivAt (fun y ↦ P * ((thetaParam m * y + 1) / ((1 + y * s) * (1 + y * t))))
      (P * (thetaParam m / ((1 + x * s) * (1 + x * t)) -
        (thetaParam m * x + 1) * s / ((1 + x * s) ^ 2 * (1 + x * t)) -
        (thetaParam m * x + 1) * t / ((1 + x * s) * (1 + x * t) ^ 2))) x := by
    have hnum : HasDerivAt (fun y ↦ thetaParam m * y + 1) (thetaParam m) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (thetaParam m)).add_const 1
    have hds : HasDerivAt (fun y ↦ 1 + y * s) s x := by
      simpa only [one_mul] using ((hasDerivAt_id' x).mul_const s).const_add 1
    have hdt : HasDerivAt (fun y ↦ 1 + y * t) t x := by
      simpa only [one_mul] using ((hasDerivAt_id' x).mul_const t).const_add 1
    refine ((hnum.div (hds.mul hdt) (mul_pos (by linarith) (by linarith)).ne').const_mul
      P).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp [show 1 + x * s ≠ 0 by linarith, show 1 + x * t ≠ 0 by linarith]; ring
  have hderiv_eq :
      derivWithin (thetaRuelleAux m (thetaCylCondCDF0 m a k)) (Icc 0 (thetaParam m)) x =
        P * (thetaParam m / ((1 + x * s) * (1 + x * t)) -
          (thetaParam m * x + 1) * s / ((1 + x * s) ^ 2 * (1 + x * t)) -
          (thetaParam m * x + 1) * t / ((1 + x * s) * (1 + x * t) ^ 2)) :=
    (hd_G.hasDerivWithinAt.congr
      (fun _ hy ↦ thetaRuelleAux_thetaCylCondCDF0_eq hm ha (mem_Icc.mp hy))
      (thetaRuelleAux_thetaCylCondCDF0_eq hm ha hx)).derivWithin (uniqueDiffOn_Icc hθ x hx)
  have hθx1 : 0 ≤ thetaParam m * x + 1 ∧ thetaParam m * x + 1 ≤ 2 :=
    ⟨by nlinarith [hx0], by nlinarith [thetaParam_le_one hm, hx.2,
      mul_le_mul_of_nonneg_left hx.2 hθ.le]⟩
  have ht1 : |thetaParam m / ((1 + x * s) * (1 + x * t))| ≤ thetaParam m := by
    rw [abs_of_nonneg (div_nonneg hθ.le (by positivity))]
    exact div_le_self hθ.le (one_le_mul_of_one_le_of_one_le h1s h1t)
  have ht2 : |(thetaParam m * x + 1) * s / ((1 + x * s) ^ 2 * (1 + x * t))| ≤ 2 * thetaParam m := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hθx1.1 hs0) (by positivity))]
    exact (div_le_self (mul_nonneg hθx1.1 hs0) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ h1s) h1t)).trans (mul_le_mul hθx1.2 hsθ hs0 (by norm_num))
  have ht3 : |(thetaParam m * x + 1) * t / ((1 + x * s) * (1 + x * t) ^ 2)| ≤ 4 * thetaParam m := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hθx1.1 ht0) (by positivity))]
    exact (div_le_self (mul_nonneg hθx1.1 ht0) (one_le_mul_of_one_le_of_one_le h1s
      (one_le_pow₀ h1t))).trans ((mul_le_mul hθx1.2 ht2θ ht0 (by norm_num)).trans_eq (by ring))
  have htri : |thetaParam m / ((1 + x * s) * (1 + x * t)) -
      (thetaParam m * x + 1) * s / ((1 + x * s) ^ 2 * (1 + x * t)) -
      (thetaParam m * x + 1) * t / ((1 + x * s) * (1 + x * t) ^ 2)| ≤ 7 * thetaParam m := by
    have h1 := abs_sub (thetaParam m / ((1 + x * s) * (1 + x * t)) -
      (thetaParam m * x + 1) * s / ((1 + x * s) ^ 2 * (1 + x * t)))
      ((thetaParam m * x + 1) * t / ((1 + x * s) * (1 + x * t) ^ 2))
    have h2 := abs_sub (thetaParam m / ((1 + x * s) * (1 + x * t)))
      ((thetaParam m * x + 1) * s / ((1 + x * s) ^ 2 * (1 + x * t)))
    linarith
  rw [hderiv_eq, abs_mul, abs_of_nonneg (by dsimp only [P]; positivity)]
  calc P * |_ - _ - _| ≤ (4 * (thetaParam m)⁻¹) * (7 * thetaParam m) :=
        mul_le_mul (thetaCylCondCDF0_prefactor_le hm ha) htri (abs_nonneg _) (by positivity)
    _ = 28 := by field_simp [hθ.ne']; norm_num

end CondCDF0

/-! ### 2. Pullback Density Integral Identity -/

section PullbackIntegral

private lemma hasDerivWithinAt_thetaFinEvalWithTail_Ioo {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    {k : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {x : ℝ} (hx : x ∈ Ioo 0 (thetaParam m)) :
    HasDerivWithinAt (thetaFinEvalWithTail m a k)
      ((-1 : ℝ) ^ k / (thetaDen m a k + x * thetaDenPrev m a k) ^ 2)
      (Ioo 0 (thetaParam m)) x := by
  have hq := thetaDen_pos hm ha; have hqp := (thetaDen_nonneg m a k).2
  have hden : thetaDen m a k + x * thetaDenPrev m a k ≠ 0 := by have := hx.1; positivity
  have hnum_d : HasDerivAt (fun t : ℝ ↦ thetaNum m a k + t * thetaNumPrev m a k)
      (thetaNumPrev m a k) x := by
    simpa only [one_mul] using
      ((hasDerivAt_id' x).mul_const (thetaNumPrev m a k)).const_add (thetaNum m a k)
  have hden_d : HasDerivAt (fun t : ℝ ↦ thetaDen m a k + t * thetaDenPrev m a k)
      (thetaDenPrev m a k) x := by
    simpa only [one_mul] using
      ((hasDerivAt_id' x).mul_const (thetaDenPrev m a k)).const_add (thetaDen m a k)
  have hdiv := (hnum_d.div hden_d hden).hasDerivWithinAt (s := Ioo 0 (thetaParam m))
  have hcas : thetaNumPrev m a k * (thetaDen m a k + x * thetaDenPrev m a k) -
      (thetaNum m a k + x * thetaNumPrev m a k) * thetaDenPrev m a k = (-1 : ℝ) ^ k := by
    linear_combination thetaNumPrev_mul_thetaDen_sub m a k
  have hcongr : EqOn (thetaFinEvalWithTail m a k)
      (fun t ↦ (thetaNum m a k + t * thetaNumPrev m a k) /
        (thetaDen m a k + t * thetaDenPrev m a k)) (Ioo 0 (thetaParam m)) := fun t ht ↦
    thetaFinEvalWithTail_eq_div hm ha ht.1.le
  exact (hdiv.congr_deriv (by rw [hcas])).congr (fun _ ht ↦ hcongr ht) (hcongr hx)

private lemma thetaGaussMeasure_real_preimage_iterate_inter_thetaCylinder_zero {m : ℕ} (hm : 1 ≤ m)
    {a : ℕ → ℕ} {k : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) {F : Set ℝ}
    (hF : MeasurableSet F) :
    (thetaGaussMeasure m).real ((thetaMap m)^[k] ⁻¹' F ∩ thetaCylinder m a k) =
      (thetaGaussMeasure m).real (thetaCylinder m a k) *
        ∫ x in F ∩ Icc 0 (thetaParam m),
          derivWithin (thetaCylCondCDF0 m a k) (Icc 0 (thetaParam m)) x := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hgam := thetaGaussMeasure_real_thetaCylinder_pos hm ha
  have hmeas_pre : MeasurableSet ((thetaMap m)^[k] ⁻¹' F) :=
    hF.preimage ((measurable_thetaMap m).iterate k)
  have hae_cyl : (thetaCylinder m a k : Set ℝ) =ᵐ[volume] thetaOpenCylinder m a k := by
    rw [thetaCylinder_def, thetaOpenCylinder_def]
    split_ifs with h0
    · subst h0; simp only [thetaCylinderLeft_zero, thetaCylinderRight_zero]
      exact Ioo_ae_eq_Icc.symm
    · exact Ioo_ae_eq_Ico.symm
    · exact Ioo_ae_eq_Ioc.symm
  let Φ : ℝ → ℝ := thetaFinEvalWithTail m a k
  let g : ℝ → ℝ := ((thetaMap m)^[k] ⁻¹' F).indicator (thetaGaussDensity m)
  have himg : thetaOpenCylinder m a k = Φ '' Ioo 0 (thetaParam m) :=
    thetaOpenCylinder_eq_image hm ha1
  have hinj : InjOn Φ (Ioo 0 (thetaParam m)) :=
    (injOn_thetaFinEvalWithTail hm ha1).mono fun _ hx ↦ hx.1.le
  have hderiv : ∀ x ∈ Ioo 0 (thetaParam m), HasDerivWithinAt Φ
      ((-1 : ℝ) ^ k / (thetaDen m a k + x * thetaDenPrev m a k) ^ 2) (Ioo 0 (thetaParam m)) x :=
    fun _ hx ↦ hasDerivWithinAt_thetaFinEvalWithTail_Ioo hm ha1 hx
  have hL : (thetaGaussMeasure m).real ((thetaMap m)^[k] ⁻¹' F ∩ thetaCylinder m a k) =
      ∫ y in thetaOpenCylinder m a k, g y := by
    have hmeas_cyl := measurableSet_thetaCylinder m a k
    rw [thetaGaussMeasure_real_eq_setIntegral hm (hmeas_pre.inter hmeas_cyl),
      inter_eq_left.mpr (inter_subset_right.trans (thetaCylinder_subset_Icc hm ha)),
      setIntegral_congr_set (EventuallyEqSet.inter .rfl hae_cyl),
      inter_comm ((thetaMap m)^[k] ⁻¹' F) (thetaOpenCylinder m a k),
      ← setIntegral_indicator hmeas_pre]
  rw [hL, himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  symm
  rw [← integral_const_mul,
    setIntegral_congr_set (EventuallyEqSet.inter .rfl Ioo_ae_eq_Icc.symm),
    inter_comm F (Ioo 0 (thetaParam m)), ← setIntegral_indicator hF]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hq := thetaDen_pos hm ha1; have hqp := (thetaDen_nonneg m a k).2
  have hden_pos : 0 < thetaDen m a k + x * thetaDenPrev m a k := by have := hx.1; positivity
  have hAB_pos : 0 < (thetaDen m a k + thetaParam m * thetaNum m a k) +
      x * (thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k) := by
    have := (thetaNum_nonneg m a k).1; have := (thetaNum_nonneg m a k).2; have := hx.1; positivity
  have hmap : (thetaMap m)^[k] (Φ x) = x :=
    (thetaFinEvalWithTail_admissible hm k a x hx.1.le hx.2 ha (Or.inr (Or.inl hx.1))).2.1
  have habs : |(-1 : ℝ) ^ k / (thetaDen m a k + x * thetaDenPrev m a k) ^ 2| =
      1 / (thetaDen m a k + x * thetaDenPrev m a k) ^ 2 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (sq_pos_of_pos hden_pos)]
  have h1θΦ : 1 + thetaParam m * Φ x =
      ((thetaDen m a k + thetaParam m * thetaNum m a k) +
        x * (thetaDenPrev m a k + thetaParam m * thetaNumPrev m a k)) /
        (thetaDen m a k + x * thetaDenPrev m a k) := by
    rw [show Φ x = (thetaNum m a k + x * thetaNumPrev m a k) /
        (thetaDen m a k + x * thetaDenPrev m a k) from
      thetaFinEvalWithTail_eq_div hm ha1 hx.1.le]
    field_simp [hden_pos.ne']; ring
  have hlog := log_one_add_thetaParam_sq_pos hm
  by_cases hxF : x ∈ F
  · have hpre : Φ x ∈ (thetaMap m)^[k] ⁻¹' F := by rw [mem_preimage, hmap]; exact hxF
    simp only [g, indicator_of_mem hxF, indicator_of_mem hpre, smul_eq_mul, habs]
    rw [derivWithin_thetaCylCondCDF0 hm ha (Ioo_subset_Icc_self hx), thetaGaussDensity_def, h1θΦ]
    field_simp [hgam.ne', hlog.ne', hden_pos.ne', hAB_pos.ne']
  · have hpre : Φ x ∉ (thetaMap m)^[k] ⁻¹' F := by rw [mem_preimage, hmap]; exact hxF
    simp only [g, indicator_of_notMem hxF, indicator_of_notMem hpre, smul_eq_mul, mul_zero]

private lemma summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective
  simpa only [Function.comp_def, Nat.succ_eq_add_one] using hs

private lemma bound_derivWithin_branch_le {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 (thetaParam m))) :
    ∃ B ≥ 0, ∀ x ∈ Icc 0 (thetaParam m), ∀ k : ℕ,
      |derivWithin f (Icc 0 (thetaParam m)) (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) /
        (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2| ≤
        (B / (thetaParam m) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hθ := thetaParam_pos hm
  have hf'_cont := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hθ) one_le_two
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf'_cont.abs
  refine ⟨B, (abs_nonneg _).trans (hB ⟨0, ⟨le_rfl, hθ.le⟩, rfl⟩), fun x hx k ↦ ?_⟩
  have hlow : thetaParam m * ((k + 1 : ℕ) : ℝ) ≤ x + thetaParam m * ((m + k : ℕ) : ℝ) := by
    have hmk : ((k + 1 : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m + k)
    nlinarith [hx.1, mul_le_mul_of_nonneg_left hmk hθ.le]
  have hinv := one_div_le_one_div_of_le (pow_pos (by positivity) 2)
    (pow_le_pow_left₀ (by positivity) hlow 2)
  rw [abs_div, abs_sq, div_eq_mul_one_div]
  calc |derivWithin f (Icc 0 (thetaParam m)) _| *
        (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2)
      ≤ B * (1 / (thetaParam m * ((k + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul (hB ⟨_, branchPoint_mem_Icc hm hx k, rfl⟩) hinv (by positivity)
          ((abs_nonneg _).trans (hB ⟨0, ⟨le_rfl, hθ.le⟩, rfl⟩))
    _ = (B / (thetaParam m) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring

private lemma derivWithin_thetaRuelleOp_hasSum {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 (thetaParam m))) {x : ℝ} (hx : x ∈ Icc 0 (thetaParam m)) :
    HasSum (fun k : ℕ ↦
      derivWithin f (Icc 0 (thetaParam m)) (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) /
        (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2)
      (derivWithin (thetaRuelleOp m f) (Icc 0 (thetaParam m)) x) := by
  have hθ := thetaParam_pos hm; obtain ⟨B, _, hB⟩ := bound_derivWithin_branch_le hm hf
  let w : ℕ → ℝ := fun k ↦
    derivWithin f (Icc 0 (thetaParam m)) (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) /
      (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2
  have hs_w : Summable w := Summable.of_norm_bounded
    (Summable.mul_left (B / (thetaParam m) ^ 2) summable_inv_succ_sq) fun k ↦ by
      simpa only [Real.norm_eq_abs] using hB x hx k
  have haux := thetaRuelleAux_thetaRuelleOp hm hf hx
  have hterm : ∀ k : ℕ, thetaTransferWeight m (m + k) x *
      thetaRuelleAux m f (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) =
      (thetaParam m * x + 1) * w k := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : x + thetaParam m * ((m + k : ℕ) : ℝ) ≠ 0 :=
      (by nlinarith [hx.1, mul_pos hθ hk_pos] : 0 < x + thetaParam m * ((m + k : ℕ) : ℝ)).ne'
    have hd1 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have h2 : x + thetaParam m * (((m + k : ℕ) : ℝ) + 1) ≠ 0 :=
      (by nlinarith [hx.1, mul_pos hθ (by positivity : 0 < ((m + k : ℕ) : ℝ) + 1)] :
        0 < x + thetaParam m * (((m + k : ℕ) : ℝ) + 1)).ne'
    rw [thetaTransferWeight_def, thetaRuelleAux_def, hd1]; dsimp only [w]
    field_simp [h1, h2]; ring
  simp_rw [hterm, tsum_mul_left] at haux; rw [thetaRuelleAux_def] at haux
  rw [mul_left_cancel₀ (by have := hx.1; positivity : thetaParam m * x + 1 ≠ 0) haux]
  exact hs_w.hasSum

private lemma iUnion_branchInterval_eq_Ioc {m : ℕ} (hm : 1 ≤ m) :
    (⋃ k : ℕ, Ioc (1 / (((m + k + 1 : ℕ) : ℝ) * thetaParam m))
      (1 / (((m + k : ℕ) : ℝ) * thetaParam m))) = Ioc 0 (thetaParam m) := by
  have hθ := thetaParam_pos hm
  ext y; simp only [mem_iUnion, mem_Ioc]; constructor
  · rintro ⟨k, hy1, hy2⟩
    have hm1 : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
    have hle : 1 / (((m + k : ℕ) : ℝ) * thetaParam m) ≤ thetaParam m :=
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hm1 hθ.le)).trans_eq
        (by rw [natCast_mul_thetaParam_eq_inv hm, one_div, inv_inv])
    exact ⟨lt_trans (by positivity) hy1, hy2.trans hle⟩
  · rintro ⟨hy0, hyθ⟩
    let i : ℕ := Int.toNat ⌊(y * thetaParam m)⁻¹⌋
    have him : m ≤ i := by
      have hmy : (m : ℝ) ≤ (y * thetaParam m)⁻¹ := by
        calc (m : ℝ) = (thetaParam m * thetaParam m)⁻¹ := by
              rw [← sq, thetaParam_sq m, one_div, inv_inv]
          _ ≤ (y * thetaParam m)⁻¹ :=
              inv_anti₀ (mul_pos hy0 hθ) (mul_le_mul_of_nonneg_right hyθ hθ.le)
      have hfl : (m : ℤ) ≤ ⌊(y * thetaParam m)⁻¹⌋ := Int.le_floor.mpr (by exact_mod_cast hmy)
      omega
    have hcast : ((i : ℕ) : ℝ) = (⌊(y * thetaParam m)⁻¹⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
    refine ⟨i - m, ?_, ?_⟩
    · rw [Nat.add_sub_cancel' him]
      have hlt : (y * thetaParam m)⁻¹ < ((i + 1 : ℕ) : ℝ) := by
        push_cast; rw [hcast]; exact Int.lt_floor_add_one _
      have hdiv := (inv_lt_comm₀ (mul_pos hy0 hθ) (by positivity)).mp hlt
      rw [← one_div] at hdiv
      calc 1 / (((i + 1 : ℕ) : ℝ) * thetaParam m)
          = (1 / ((i + 1 : ℕ) : ℝ)) / thetaParam m := by ring
        _ < (y * thetaParam m) / thetaParam m := div_lt_div_of_pos_right hdiv hθ
        _ = y := mul_div_cancel_right₀ y hθ.ne'
    · rw [Nat.add_sub_cancel' him]
      have hdiv := (le_inv_comm₀ (Nat.cast_pos.mpr (lt_of_lt_of_le hm him))
        (mul_pos hy0 hθ)).mp (hcast ▸ Int.floor_le _)
      rw [← one_div] at hdiv
      calc y = (y * thetaParam m) / thetaParam m := (mul_div_cancel_right₀ y hθ.ne').symm
        _ ≤ (1 / (i : ℝ)) / thetaParam m := div_le_div_of_nonneg_right hdiv hθ.le
        _ = 1 / ((i : ℝ) * thetaParam m) := by ring

private lemma pairwise_disjoint_branchInterval {m : ℕ} (hm : 1 ≤ m) :
    Pairwise (Disjoint on fun k : ℕ ↦
      Ioc (1 / (((m + k + 1 : ℕ) : ℝ) * thetaParam m))
        (1 / (((m + k : ℕ) : ℝ) * thetaParam m))) := by
  have hθ := thetaParam_pos hm
  have hsym : ∀ {j k : ℕ}, j < k → Disjoint
      (Ioc (1 / (((m + j + 1 : ℕ) : ℝ) * thetaParam m)) (1 / (((m + j : ℕ) : ℝ) * thetaParam m)))
      (Ioc (1 / (((m + k + 1 : ℕ) : ℝ) * thetaParam m)) (1 / (((m + k : ℕ) : ℝ) * thetaParam m))) :=
    fun {j k} hjk ↦ disjoint_left.mpr fun y hj hk ↦ by
      have hle : 1 / (((m + k : ℕ) : ℝ) * thetaParam m) ≤
          1 / (((m + j + 1 : ℕ) : ℝ) * thetaParam m) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m + j + 1 ≤ m + k)) hθ.le)
      linarith [hj.1, hk.2]
  exact fun j k hne ↦ (lt_or_gt_of_ne hne).elim hsym fun h ↦ (hsym h).symm

private lemma preimage_thetaMap_inter_branchInterval {m : ℕ} (hm : 1 ≤ m) (F : Set ℝ) (k : ℕ) :
    thetaMap m ⁻¹' F ∩
        Ioo (1 / (((m + k + 1 : ℕ) : ℝ) * thetaParam m))
          (1 / (((m + k : ℕ) : ℝ) * thetaParam m)) =
      (fun x : ℝ ↦ 1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) '' (F ∩ Ioo 0 (thetaParam m)) := by
  have hθ := thetaParam_pos hm
  have hmap : ∀ x ∈ Ioo 0 (thetaParam m),
      thetaMap m (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) = x := fun x hx ↦ by
    have had := thetaFinEvalWithTail_admissible hm 1 (fun _ ↦ m + k) x hx.1.le hx.2
      (fun _ _ _ ↦ by omega) (Or.inr (Or.inl hx.1))
    rw [thetaFinEvalWithTail_one, thetaBranch_def, Function.iterate_one, mul_comm ((m + k : ℕ) : ℝ),
      add_comm (thetaParam m * _)] at had
    exact had.2.1
  ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioo, mem_image]; constructor
  · rintro ⟨hyF, hy1, hy2⟩
    have hy_pos : 0 < y := lt_trans (by positivity) hy1
    rw [one_div] at hy1 hy2
    have hlt1 : thetaParam m * ((m + k : ℕ) : ℝ) < y⁻¹ := by
      have h := (lt_inv_comm₀ hy_pos (by positivity)).mp hy2; linarith
    have hlt2 : y⁻¹ < thetaParam m * ((m : ℝ) + (k : ℝ) + 1) := by
      have h := (inv_lt_comm₀ (by positivity) hy_pos).mp hy1; push_cast at h; linarith
    let x := y⁻¹ - thetaParam m * ((m + k : ℕ) : ℝ)
    have hcast : ((m + k : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) := by push_cast; ring
    have hx_mem : x ∈ Ioo 0 (thetaParam m) := by
      dsimp only [x]; rw [hcast] at hlt1 ⊢; exact ⟨by linarith, by linarith⟩
    have hy_eq : 1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) = y := by
      dsimp only [x]; rw [sub_add_cancel, one_div, inv_inv]
    exact ⟨x, ⟨by rwa [← hmap x hx_mem, hy_eq], hx_mem⟩, hy_eq⟩
  · rintro ⟨x, ⟨hxF, hx0, hxθ⟩, rfl⟩
    have hden_pos : 0 < x + thetaParam m * ((m + k : ℕ) : ℝ) := by positivity
    refine ⟨by rwa [hmap x ⟨hx0, hxθ⟩], one_div_lt_one_div_of_lt hden_pos ?_,
      one_div_lt_one_div_of_lt (by positivity) ?_⟩
    · push_cast; linarith
    · linarith

private lemma setIntegral_preimage_thetaMap_derivWithin_eq {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 (thetaParam m))) {F : Set ℝ} (hF : MeasurableSet F) :
    (∫ y in thetaMap m ⁻¹' F ∩ Icc 0 (thetaParam m), derivWithin f (Icc 0 (thetaParam m)) y) =
      ∫ x in F ∩ Icc 0 (thetaParam m),
        derivWithin (thetaRuelleOp m f) (Icc 0 (thetaParam m)) x := by
  have hθ := thetaParam_pos hm; let f' := derivWithin f (Icc 0 (thetaParam m))
  let S : ℕ → Set ℝ := fun k ↦ thetaMap m ⁻¹' F ∩
    Ioc (1 / (((m + k + 1 : ℕ) : ℝ) * thetaParam m)) (1 / (((m + k : ℕ) : ℝ) * thetaParam m))
  have hS_union : (⋃ k, S k) = thetaMap m ⁻¹' F ∩ Ioc 0 (thetaParam m) := by
    dsimp only [S]; rw [← inter_iUnion, iUnion_branchInterval_eq_Ioc hm]
  have hf'_cont := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hθ) one_le_two
  have hf'_int : IntegrableOn f' (⋃ k, S k) volume := by
    rw [hS_union]
    exact hf'_cont.integrableOn_Icc.mono_set (inter_subset_right.trans Ioc_subset_Icc_self)
  have hsum_L := hasSum_integral_iUnion
    (fun k ↦ (hF.preimage (measurable_thetaMap m)).inter measurableSet_Ioc)
    (fun j k hne ↦ (pairwise_disjoint_branchInterval hm hne).mono inter_subset_right
      inter_subset_right) hf'_int
  have h_ae_L : (thetaMap m ⁻¹' F ∩ Ioc 0 (thetaParam m) : Set ℝ) =ᵐ[volume]
      thetaMap m ⁻¹' F ∩ Icc 0 (thetaParam m) :=
    EventuallyEqSet.inter .rfl Ioc_ae_eq_Icc
  rw [hS_union, setIntegral_congr_set h_ae_L] at hsum_L
  let u : ℕ → ℝ → ℝ := fun k x ↦ 1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))
  have hterm_eq : ∀ k : ℕ, (∫ y in S k, f' y) = ∫ x in F ∩ Ioo 0 (thetaParam m),
      f' (u k x) / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2 := fun k ↦ by
    have hae : (S k : Set ℝ) =ᵐ[volume] u k '' (F ∩ Ioo 0 (thetaParam m)) := by
      rw [← preimage_thetaMap_inter_branchInterval hm F k]
      exact EventuallyEqSet.inter .rfl Ioo_ae_eq_Ioc.symm
    have hderiv : ∀ x ∈ F ∩ Ioo 0 (thetaParam m),
        HasDerivWithinAt (u k) (-(1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2))
          (F ∩ Ioo 0 (thetaParam m)) x := fun x hx ↦ by
      have hden : 0 < x + thetaParam m * ((m + k : ℕ) : ℝ) := by have := hx.2.1; positivity
      have hd : HasDerivAt (u k) (-(1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2)) x := by
        have hinv := HasDerivAt.inv
          ((hasDerivAt_id' x).add_const (thetaParam m * ((m + k : ℕ) : ℝ))) hden.ne'
        refine (hinv.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_deriv ?_
        · dsimp only [u]; rw [one_div]; rfl
        · rw [neg_div, one_div]
      exact hd.hasDerivWithinAt
    have hinj : InjOn (u k) (F ∩ Ioo 0 (thetaParam m)) := fun x hx y hy hxy ↦ by
      have hinv := congrArg (· ⁻¹) hxy
      dsimp only [u] at hinv; rw [one_div, one_div, inv_inv, inv_inv] at hinv; linarith
    rw [setIntegral_congr_set hae,
      integral_image_eq_integral_abs_deriv_smul (hF.inter measurableSet_Ioo) hderiv hinj]
    refine setIntegral_congr_fun (hF.inter measurableSet_Ioo) fun x hx ↦ ?_
    have hden : 0 < x + thetaParam m * ((m + k : ℕ) : ℝ) := by have := hx.2.1; positivity
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity)]; ring
  dsimp only [S] at hterm_eq; simp_rw [hterm_eq] at hsum_L
  obtain ⟨B, _, hB⟩ := bound_derivWithin_branch_le hm hf
  let μ₀ := volume.restrict (F ∩ Ioo 0 (thetaParam m))
  have hμ₀_fin : μ₀ univ < ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono inter_subset_right).trans_lt measure_Ioo_lt_top
  have hsum_R := hasSum_integral_of_dominated_convergence (μ := μ₀)
    (bound := fun k _ ↦ (B / (thetaParam m) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2))
    (fun k ↦ by
      have hu_cont : ContinuousOn (u k) (F ∩ Ioo 0 (thetaParam m)) :=
        continuousOn_const.div (continuousOn_id.add continuousOn_const)
          fun x hx ↦ by dsimp; have := hx.2.1; positivity
      have hf'_u := hf'_cont.comp hu_cont
        fun x hx ↦ branchPoint_mem_Icc hm (Ioo_subset_Icc_self hx.2) k
      have hden_cont : ContinuousOn (fun x ↦ (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2)
          (F ∩ Ioo 0 (thetaParam m)) := (continuousOn_id.add continuousOn_const).pow 2
      exact (hf'_u.div hden_cont fun x hx ↦ by have := hx.2.1; positivity).aestronglyMeasurable
        (hF.inter measurableSet_Ioo))
    (fun k ↦ ae_restrict_of_forall_mem (hF.inter measurableSet_Ioo) fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using hB x (Ioo_subset_Icc_self hx.2) k)
    (.of_forall fun _ ↦ Summable.mul_left _ summable_inv_succ_sq)
    (integrable_const_iff.mpr (Or.inr ⟨hμ₀_fin⟩))
    (ae_restrict_of_forall_mem (hF.inter measurableSet_Ioo) fun x hx ↦
      derivWithin_thetaRuelleOp_hasSum hm hf (Ioo_subset_Icc_self hx.2))
  have h_ae_R : (F ∩ Ioo 0 (thetaParam m) : Set ℝ) =ᵐ[volume] F ∩ Icc 0 (thetaParam m) :=
    EventuallyEqSet.inter .rfl Ioo_ae_eq_Icc
  rw [setIntegral_congr_set h_ae_R] at hsum_R
  exact hsum_L.unique hsum_R

/-- Pullback density integral identity for `(thetaRuelleOp m)^[r] (thetaCylCondCDF0 m a k)`:
for `1 ≤ m`, `1 ≤ k`, `m ≤ a j`, `r : ℕ`, and Borel `F`,
`γ_θ((T_θ^[k + r])⁻¹ F ∩ C_k) = γ_θ(C_k) * ∫ x in F ∩ [0, θ], f'_{θ, r}(x) dx`. -/
theorem thetaGaussMeasure_real_preimage_iterate_inter_thetaCylinder {m : ℕ} (hm : 1 ≤ m)
    {a : ℕ → ℕ} {k : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) (r : ℕ) {F : Set ℝ}
    (hF : MeasurableSet F) :
    (thetaGaussMeasure m).real ((thetaMap m)^[k + r] ⁻¹' F ∩ thetaCylinder m a k) =
      (thetaGaussMeasure m).real (thetaCylinder m a k) *
        ∫ x in F ∩ Icc 0 (thetaParam m),
          derivWithin ((thetaRuelleOp m)^[r] (thetaCylCondCDF0 m a k))
            (Icc 0 (thetaParam m)) x := by
  induction r generalizing F with
  | zero =>
    simpa only [Nat.add_zero, Function.iterate_zero_apply] using
      thetaGaussMeasure_real_preimage_iterate_inter_thetaCylinder_zero hm ha hF
  | succ r ih =>
    have hpre : (thetaMap m)^[k + (r + 1)] ⁻¹' F =
        (thetaMap m)^[k + r] ⁻¹' (thetaMap m ⁻¹' F) := by
      rw [show k + (r + 1) = (k + r) + 1 by omega, Function.iterate_succ']; rfl
    have hcd : ContDiffOn ℝ 2 ((thetaRuelleOp m)^[r] (thetaCylCondCDF0 m a k))
        (Icc 0 (thetaParam m)) :=
      contDiffOn_iterate_thetaRuelleOp hm (contDiffOn_thetaCylCondCDF0 hm ha) r
    rw [hpre, ih (hF.preimage (measurable_thetaMap m)),
      setIntegral_preimage_thetaMap_derivWithin_eq hm hcd hF, Function.iterate_succ_apply']

end PullbackIntegral

/-! ### 3. Exponential Convergence of Conditional Densities -/

section DensityConvergence

private lemma setIntegral_Icc_derivWithin_eq_one {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 (thetaParam m))) (h0 : f 0 = 0) (hθ : f (thetaParam m) = 1) :
    ∫ t in Icc 0 (thetaParam m), derivWithin f (Icc 0 (thetaParam m)) t = 1 := by
  have hθ_pos := thetaParam_pos hm
  obtain ⟨F, hF_cd, hF_eq, hF_deriv⟩ := exists_contDiff_two_extension hθ_pos hf
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable (by decide)
  have hF'_cont : Continuous (deriv F) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF_cd).2.2.continuous
  calc ∫ t in Icc 0 (thetaParam m), derivWithin f (Icc 0 (thetaParam m)) t
      = ∫ t in Icc 0 (thetaParam m), deriv F t :=
        setIntegral_congr_fun measurableSet_Icc fun t ht ↦ (hF_deriv t ht).symm
    _ = ∫ t in (0 : ℝ)..(thetaParam m), deriv F t := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hθ_pos.le]
    _ = F (thetaParam m) - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hF_diff t).hasDerivAt) (hF'_cont.intervalIntegrable 0 (thetaParam m))
    _ = 1 := by
        rw [hF_eq _ ⟨hθ_pos.le, le_rfl⟩, hF_eq _ ⟨le_rfl, hθ_pos.le⟩, hθ, h0, sub_zero]

private lemma setIntegral_mul_add_one_Icc {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in Icc 0 (thetaParam m), 1 / (thetaParam m * t + 1)) =
        Real.log (1 + (thetaParam m) ^ 2) / thetaParam m ∧
      (∫ t in Icc 0 (thetaParam m), t / (thetaParam m * t + 1)) =
        1 - Real.log (1 + (thetaParam m) ^ 2) / (thetaParam m) ^ 2 := by
  have hθ := thetaParam_pos hm
  have hint1 : IntegrableOn (fun t ↦ 1 / (thetaParam m * t + 1)) (Icc 0 (thetaParam m)) volume :=
    (continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun t ht ↦ by dsimp; nlinarith [ht.1]).integrableOn_Icc
  let Φ₁ : ℝ → ℝ := fun t ↦ Real.log (thetaParam m * t + 1) / thetaParam m
  have hΦ₁ : ∀ t ∈ uIcc 0 (thetaParam m), HasDerivAt Φ₁ (1 / (thetaParam m * t + 1)) t := by
    intro t ht; rw [uIcc_of_le hθ.le] at ht
    have hpos : 0 < thetaParam m * t + 1 := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ thetaParam m * s + 1) (thetaParam m) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (thetaParam m)).add_const 1
    refine ((hlin.log hpos.ne').div_const (thetaParam m)).congr_deriv ?_
    field_simp [hθ.ne', hpos.ne']
  have hI₁ : ∫ t in Icc 0 (thetaParam m), 1 / (thetaParam m * t + 1) =
      Real.log (1 + (thetaParam m) ^ 2) / thetaParam m := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hθ.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ₁
        (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hθ.le]; exact hint1)]
    simp only [Φ₁, mul_zero, zero_add, Real.log_one, zero_div, sub_zero, ← sq,
      add_comm ((thetaParam m) ^ 2)]
  have hsplit : ∫ t in Icc 0 (thetaParam m), (thetaParam m * (t / (thetaParam m * t + 1)) +
      1 / (thetaParam m * t + 1)) = thetaParam m := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ show _ = (1 : ℝ) by
      have hpos : 0 < thetaParam m * t + 1 := by nlinarith [ht.1]
      field_simp [hpos.ne']), setIntegral_const, Real.volume_real_Icc_of_le hθ.le, sub_zero,
      smul_eq_mul, mul_one]
  have hint2 : IntegrableOn (fun t ↦ t / (thetaParam m * t + 1)) (Icc 0 (thetaParam m)) volume :=
    (continuousOn_id.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun t ht ↦ by dsimp; nlinarith [ht.1]).integrableOn_Icc
  rw [integral_add (hint2.const_mul _) hint1, integral_const_mul, hI₁] at hsplit
  refine ⟨hI₁, ?_⟩
  have hI₂ : thetaParam m * ∫ t in Icc 0 (thetaParam m), t / (thetaParam m * t + 1) =
      thetaParam m - Real.log (1 + (thetaParam m) ^ 2) / thetaParam m := by linarith
  calc ∫ t in Icc 0 (thetaParam m), t / (thetaParam m * t + 1)
      = (thetaParam m * ∫ t in Icc 0 (thetaParam m), t / (thetaParam m * t + 1)) /
          thetaParam m := (mul_div_cancel_left₀ _ hθ.ne').symm
    _ = 1 - Real.log (1 + (thetaParam m) ^ 2) / (thetaParam m) ^ 2 := by
        rw [hI₂]; field_simp [hθ.ne']

private lemma abs_derivWithin_iterate_thetaCylCondCDF0_sub_thetaGaussDensity_le {m : ℕ}
    (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j)
    (r : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (thetaParam m)) :
    |derivWithin ((thetaRuelleOp m)^[r] (thetaCylCondCDF0 m a k)) (Icc 0 (thetaParam m)) x -
        thetaGaussDensity m x| ≤
      28 * thetaRuelleRate m ^ r * thetaGaussDensity m x := by
  have hθ := thetaParam_pos hm; have hθ1 := thetaParam_le_one hm
  have hlog := log_one_add_thetaParam_sq_pos hm
  let f₀ := thetaCylCondCDF0 m a k
  let f := (thetaRuelleOp m)^[r] f₀; let g := thetaRuelleAux m f
  have hbd := thetaRuelle_contraction_of_boundary hm (contDiffOn_thetaCylCondCDF0 hm ha)
    (thetaCylCondCDF0_zero hm ha) (thetaCylCondCDF0_thetaParam hm ha) r
  have hg_cd := contDiffOn_thetaRuelleAux hm hbd.1
  have hsSup_le : sSup ((fun y ↦ |derivWithin (thetaRuelleAux m f₀) (Icc 0 (thetaParam m)) y|) ''
      Icc 0 (thetaParam m)) ≤ 28 :=
    csSup_le ⟨_, 0, ⟨le_rfl, hθ.le⟩, rfl⟩ fun _ ⟨y, hy, hyeq⟩ ↦
      hyeq ▸ abs_derivWithin_thetaRuelleAux_thetaCylCondCDF0_le hm hk ha hy
  have hg'_le : ∀ y ∈ Icc 0 (thetaParam m),
      |derivWithin g (Icc 0 (thetaParam m)) y| ≤ 28 * thetaRuelleRate m ^ r := fun y hy ↦ by
    have hpt := thetaRuelle_contraction_apply hm (contDiffOn_thetaCylCondCDF0 hm ha) r hy
    dsimp only [f₀] at hsSup_le; dsimp only at hpt; simp only [Function.iterate_zero_apply] at hpt
    exact hpt.trans ((mul_le_mul_of_nonneg_left hsSup_le
      (pow_nonneg (thetaRuelleRate_nonneg m) r)).trans_eq (mul_comm _ 28))
  have hg_diff : ∀ t ∈ Icc 0 (thetaParam m),
      |g t - g 0| ≤ 28 * thetaRuelleRate m ^ r * t := fun t ht ↦ by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using
      (convex_Icc 0 (thetaParam m)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy ↦ (hg_cd.differentiableOn (by decide : (1 : WithTop ℕ∞) ≠ 0) y
          hy).hasDerivWithinAt) hg'_le ⟨le_rfl, hθ.le⟩ ht
  have hfx_eq : ∀ t ∈ Icc 0 (thetaParam m),
      derivWithin f (Icc 0 (thetaParam m)) t = g t / (thetaParam m * t + 1) := fun t ht ↦ by
    have hpos : 0 < thetaParam m * t + 1 := by nlinarith [ht.1]
    dsimp only [g]; rw [thetaRuelleAux_def]; field_simp [hpos.ne']
  have hdiv_cont : ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 (thetaParam m)) →
      IntegrableOn (fun t ↦ u t / (thetaParam m * t + 1)) (Icc 0 (thetaParam m)) volume :=
    fun u hu ↦ (hu.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun t ht ↦ by dsimp; nlinarith [ht.1]).integrableOn_Icc
  have ⟨hI₁, hI₂⟩ := setIntegral_mul_add_one_Icc hm
  have h_one : 1 = g 0 * (Real.log (1 + (thetaParam m) ^ 2) / thetaParam m) +
      ∫ t in Icc 0 (thetaParam m), (g t - g 0) / (thetaParam m * t + 1) := by
    calc (1 : ℝ) = ∫ t in Icc 0 (thetaParam m), derivWithin f (Icc 0 (thetaParam m)) t :=
          (setIntegral_Icc_derivWithin_eq_one hm hbd.1 hbd.2.1 hbd.2.2.1).symm
      _ = ∫ t in Icc 0 (thetaParam m), (g 0 / (thetaParam m * t + 1) +
            (g t - g 0) / (thetaParam m * t + 1)) :=
          setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [hfx_eq t ht]; ring
      _ = (∫ t in Icc 0 (thetaParam m), g 0 / (thetaParam m * t + 1)) +
            ∫ t in Icc 0 (thetaParam m), (g t - g 0) / (thetaParam m * t + 1) :=
          integral_add (hdiv_cont _ continuousOn_const)
            (hdiv_cont _ (hg_cd.continuousOn.sub continuousOn_const))
      _ = g 0 * (Real.log (1 + (thetaParam m) ^ 2) / thetaParam m) +
            ∫ t in Icc 0 (thetaParam m), (g t - g 0) / (thetaParam m * t + 1) := by
          rw [show (fun t ↦ g 0 / (thetaParam m * t + 1)) =
              fun t ↦ g 0 * (1 / (thetaParam m * t + 1)) from funext fun t ↦ by ring,
            integral_const_mul, hI₁]
  have hint_err : |∫ t in Icc 0 (thetaParam m), (g t - g 0) / (thetaParam m * t + 1)| ≤
      28 * thetaRuelleRate m ^ r *
        (1 - Real.log (1 + (thetaParam m) ^ 2) / (thetaParam m) ^ 2) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in Icc 0 (thetaParam m), (g t - g 0) / (thetaParam m * t + 1)‖
        ≤ ∫ t in Icc 0 (thetaParam m), ‖(g t - g 0) / (thetaParam m * t + 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Icc 0 (thetaParam m),
            28 * thetaRuelleRate m ^ r * (t / (thetaParam m * t + 1)) := by
          refine setIntegral_mono_on (hdiv_cont _ (hg_cd.continuousOn.sub continuousOn_const)).abs
            ((hdiv_cont _ continuousOn_id).const_mul (28 * thetaRuelleRate m ^ r))
            measurableSet_Icc fun t ht ↦ ?_
          have hpos : 0 < thetaParam m * t + 1 := by nlinarith [ht.1]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
          exact (div_le_div_of_nonneg_right (hg_diff t ht) hpos.le).trans_eq (by ring)
      _ = 28 * thetaRuelleRate m ^ r *
            (1 - Real.log (1 + (thetaParam m) ^ 2) / (thetaParam m) ^ 2) := by
          rw [integral_const_mul, hI₂]
  have hg0_err : |g 0 - thetaParam m / Real.log (1 + (thetaParam m) ^ 2)| ≤
      28 * thetaRuelleRate m ^ r * (thetaParam m / Real.log (1 + (thetaParam m) ^ 2) -
        (thetaParam m)⁻¹) := by
    have hmul : g 0 - thetaParam m / Real.log (1 + (thetaParam m) ^ 2) =
        -(thetaParam m / Real.log (1 + (thetaParam m) ^ 2)) *
          (∫ t in Icc 0 (thetaParam m), (g t - g 0) / (thetaParam m * t + 1)) := by
      have hsub : g 0 * (Real.log (1 + (thetaParam m) ^ 2) / thetaParam m) - 1 =
          -(∫ t in Icc 0 (thetaParam m), (g t - g 0) / (thetaParam m * t + 1)) := by linarith
      calc g 0 - thetaParam m / Real.log (1 + (thetaParam m) ^ 2)
          = (thetaParam m / Real.log (1 + (thetaParam m) ^ 2)) *
              (g 0 * (Real.log (1 + (thetaParam m) ^ 2) / thetaParam m) - 1) := by
            field_simp [hθ.ne', hlog.ne']
        _ = _ := by rw [hsub]; ring
    rw [hmul, abs_mul, abs_neg, abs_of_pos (div_pos hθ hlog)]
    refine (mul_le_mul_of_nonneg_left hint_err (div_pos hθ hlog).le).trans_eq ?_
    field_simp [hθ.ne', hlog.ne']
  have hgx_err : |g x - g 0| ≤ 28 * thetaRuelleRate m ^ r * thetaParam m :=
    (hg_diff x hx).trans (mul_le_mul_of_nonneg_left hx.2
      (mul_nonneg (by norm_num) (pow_nonneg (thetaRuelleRate_nonneg m) r)))
  have hden_pos : 0 < thetaParam m * x + 1 := by nlinarith [hx.1]
  have h1_pos : 0 < 1 + thetaParam m * x := by linarith
  have hθ_sub : thetaParam m - (thetaParam m)⁻¹ ≤ 0 := by
    linarith [hθ1.trans ((one_le_inv₀ hθ).mpr hθ1)]
  have hdens_eq : thetaGaussDensity m x =
      (thetaParam m / Real.log (1 + (thetaParam m) ^ 2)) / (thetaParam m * x + 1) := by
    rw [thetaGaussDensity_def]; field_simp [hlog.ne', hden_pos.ne', h1_pos.ne']; ring
  calc |derivWithin f (Icc 0 (thetaParam m)) x - thetaGaussDensity m x|
      = |g x - thetaParam m / Real.log (1 + (thetaParam m) ^ 2)| / (thetaParam m * x + 1) := by
        rw [hfx_eq x hx, hdens_eq, ← sub_div, abs_div, abs_of_pos hden_pos]
    _ ≤ (|g x - g 0| + |g 0 - thetaParam m / Real.log (1 + (thetaParam m) ^ 2)|) /
          (thetaParam m * x + 1) :=
        div_le_div_of_nonneg_right (abs_sub_le _ _ _) hden_pos.le
    _ ≤ (28 * thetaRuelleRate m ^ r *
          (thetaParam m / Real.log (1 + (thetaParam m) ^ 2) + (thetaParam m - (thetaParam m)⁻¹))) /
          (thetaParam m * x + 1) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ ≤ (28 * thetaRuelleRate m ^ r * (thetaParam m / Real.log (1 + (thetaParam m) ^ 2))) /
          (thetaParam m * x + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (by norm_num) (pow_nonneg (thetaRuelleRate_nonneg m) r))) hden_pos.le
    _ = 28 * thetaRuelleRate m ^ r * thetaGaussDensity m x := by rw [hdens_eq]; ring

/-- Exponential $\psi$-mixing bound for cylinders `thetaCylinder m a k` against preimages
`(thetaMap m)^[k + r] ⁻¹' F`. -/
theorem abs_thetaGaussMeasure_real_thetaCylinder_inter_preimage_sub_le {m : ℕ} (hm : 1 ≤ m)
    {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) (ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j) (r : ℕ)
    {F : Set ℝ} (hF : MeasurableSet F) :
    |(thetaGaussMeasure m).real (thetaCylinder m a k ∩ (thetaMap m)^[k + r] ⁻¹' F) -
        (thetaGaussMeasure m).real (thetaCylinder m a k) * (thetaGaussMeasure m).real F| ≤
      28 * thetaRuelleRate m ^ r *
        (thetaGaussMeasure m).real (thetaCylinder m a k) * (thetaGaussMeasure m).real F := by
  have hθ := thetaParam_pos hm; have hgam_cyl := thetaGaussMeasure_real_thetaCylinder_pos hm ha
  let fSeq : ℝ → ℝ := (thetaRuelleOp m)^[r] (thetaCylCondCDF0 m a k)
  have hf_cd := contDiffOn_iterate_thetaRuelleOp hm (contDiffOn_thetaCylCondCDF0 hm ha) r
  have hint_f : IntegrableOn (derivWithin fSeq (Icc 0 (thetaParam m)))
      (F ∩ Icc 0 (thetaParam m)) volume :=
    (hf_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hθ) one_le_two).integrableOn_Icc.mono_set
      inter_subset_right
  have hint_ρ : IntegrableOn (thetaGaussDensity m) (F ∩ Icc 0 (thetaParam m)) volume :=
    (continuousOn_thetaGaussDensity hm).integrableOn_Icc.mono_set inter_subset_right
  have h_inter : (thetaGaussMeasure m).real (thetaCylinder m a k ∩ (thetaMap m)^[k + r] ⁻¹' F) =
      (thetaGaussMeasure m).real (thetaCylinder m a k) *
        ∫ x in F ∩ Icc 0 (thetaParam m), derivWithin fSeq (Icc 0 (thetaParam m)) x := by
    rw [inter_comm]; exact thetaGaussMeasure_real_preimage_iterate_inter_thetaCylinder hm ha r hF
  rw [h_inter, thetaGaussMeasure_real_eq_setIntegral hm hF, ← mul_sub, abs_mul,
    abs_of_pos hgam_cyl, ← integral_sub hint_f hint_ρ]
  have h_int_le : |∫ x in F ∩ Icc 0 (thetaParam m),
        (derivWithin fSeq (Icc 0 (thetaParam m)) x - thetaGaussDensity m x)| ≤
      28 * thetaRuelleRate m ^ r * ∫ x in F ∩ Icc 0 (thetaParam m), thetaGaussDensity m x := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in F ∩ Icc 0 (thetaParam m),
            (derivWithin fSeq (Icc 0 (thetaParam m)) x - thetaGaussDensity m x)‖
        ≤ ∫ x in F ∩ Icc 0 (thetaParam m),
            ‖derivWithin fSeq (Icc 0 (thetaParam m)) x - thetaGaussDensity m x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in F ∩ Icc 0 (thetaParam m),
            (28 * thetaRuelleRate m ^ r * thetaGaussDensity m x) :=
          setIntegral_mono_on (hint_f.sub hint_ρ).abs (hint_ρ.const_mul _)
            (hF.inter measurableSet_Icc) fun x hx ↦
              abs_derivWithin_iterate_thetaCylCondCDF0_sub_thetaGaussDensity_le hm hk ha r hx.2
      _ = 28 * thetaRuelleRate m ^ r * ∫ x in F ∩ Icc 0 (thetaParam m), thetaGaussDensity m x :=
          integral_const_mul _ _
  exact (mul_le_mul_of_nonneg_left h_int_le hgam_cyl.le).trans_eq (by ring)

end DensityConvergence

/-! ### 4. Main Lemma 4.3 (`lema4.3`, `(4.1)`) and $\psi$-Mixing Interfaces -/

section MainLemma

/-- Uniform multiplicative $\psi$-mixing constant $K_\theta = 28 / q_\theta$ in Lemma 4.3
(`(4.1)`). -/
noncomputable def thetaPsiConst (m : ℕ) : ℝ := 28 / thetaRuelleRate m

/-- Definitional unfolding of `thetaPsiConst`. -/
theorem thetaPsiConst_def (m : ℕ) : thetaPsiConst m = 28 / thetaRuelleRate m := rfl

/-- Strict positivity of `thetaPsiConst m` for `1 ≤ m`. -/
theorem thetaPsiConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < thetaPsiConst m :=
  div_pos (by norm_num) (thetaRuelleRate_pos hm)

private def thetaDigitAtom (m k : ℕ) (w : Fin k → ℕ) : Set ℝ :=
  {x : ℝ | ∀ i : Fin k, thetaDigit m x (i.1 + 1) = w i}

private lemma measurableSet_thetaDigitAtom (m k : ℕ) (w : Fin k → ℕ) :
    MeasurableSet (thetaDigitAtom m k w) := by
  have heq : thetaDigitAtom m k w = ⋂ i : Fin k, (thetaDigit m · (i.1 + 1)) ⁻¹' {w i} := by
    ext x; simp [thetaDigitAtom]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton _).preimage
    (measurable_thetaDigit m (i.1 + 1))

private lemma pairwise_disjoint_thetaDigitAtom (m k : ℕ) :
    Pairwise (Disjoint on thetaDigitAtom m k) := fun w₁ w₂ hne ↦ by
  rw [Function.onFun, disjoint_left]
  intro x hx₁ hx₂
  exact hne (funext fun i ↦ (hx₁ i).symm.trans (hx₂ i))

private lemma thetaPastSigma_eq_comap (m k : ℕ) :
    thetaPastSigma m k =
      MeasurableSpace.comap (fun x (i : Fin k) ↦ thetaDigit m x (i.1 + 1)) ⊤ := by
  have hcast : MeasurableSpace.comap (Nat.cast : ℕ → ℝ) inferInstance = ⊤ :=
    le_antisymm le_top fun s _ ↦ ⟨Nat.cast '' s,
      ((Set.to_countable s).image Nat.cast).measurableSet,
      Set.preimage_image_eq s Nat.cast_injective⟩
  have hpi : (⊤ : MeasurableSpace (Fin k → ℕ)) =
      ⨆ i : Fin k, MeasurableSpace.comap (Function.eval i) ⊤ := by
    refine le_antisymm ?_ le_top
    intro s _
    change MeasurableSet[MeasurableSpace.pi] s
    exact MeasurableSet.of_discrete
  rw [hpi, MeasurableSpace.comap_iSup, thetaPastSigma_def]
  congr 1; ext i
  have h1 : (fun x : ℝ ↦ (thetaDigit m x (i.1 + 1) : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun x ↦ thetaDigit m x (i.1 + 1)) := rfl
  rw [h1, ← MeasurableSpace.comap_comp, hcast, MeasurableSpace.comap_comp]

private lemma measurableSet_thetaPastSigma_iff (m k : ℕ) (A : Set ℝ) :
    MeasurableSet[thetaPastSigma m k] A ↔
      ∃ T : Set (Fin k → ℕ), A = ⋃ w ∈ T, thetaDigitAtom m k w := by
  rw [thetaPastSigma_eq_comap, MeasurableSpace.measurableSet_comap]
  constructor
  · rintro ⟨T, _, rfl⟩; refine ⟨T, ?_⟩
    ext x; simp only [mem_preimage, mem_iUnion, thetaDigitAtom, mem_ofPred_eq, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩
  · rintro ⟨T, rfl⟩; refine ⟨T, trivial, ?_⟩
    ext x; simp only [mem_preimage, mem_iUnion, thetaDigitAtom, mem_ofPred_eq, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩

private lemma thetaGaussMeasure_thetaDigitAtom_eq_zero_of_lt {m k : ℕ} (hm : 1 ≤ m)
    {w : Fin k → ℕ} (hlt : ∃ i : Fin k, w i < m) :
    thetaGaussMeasure m (thetaDigitAtom m k w) = 0 := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm; obtain ⟨i, hi⟩ := hlt
  have hsub : thetaDigitAtom m k w ⊆ (thetaIrrationalSet m)ᶜ := fun x hx hirr ↦ by
    have hdig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hirr.1).mp hirr (i.1 + 1)
      (by omega)
    rw [hx i] at hdig; omega
  exact measure_mono_null hsub ((prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
    (thetaGaussMeasure_thetaIrrationalSet_eq_one hm))

private lemma thetaGaussMeasure_thetaDigitAtom_inter_eq_thetaCylinder {m k : ℕ} (hm : 1 ≤ m)
    {w : Fin k → ℕ} (hw : ∀ i : Fin k, m ≤ w i) (E : Set ℝ) :
    thetaGaussMeasure m (thetaDigitAtom m k w ∩ E) =
      thetaGaussMeasure m (thetaCylinder m (thetaWord m fun i ↦ ⟨w i, hw i⟩) k ∩ E) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  let w' : Fin k → {j : ℕ // m ≤ j} := fun i ↦ ⟨w i, hw i⟩; let a := thetaWord m w'
  have ha : ∀ j, 1 ≤ j → j ≤ k → m ≤ a j := fun j _ _ ↦ le_thetaWord m w' j
  have hinter : thetaDigitAtom m k w ∩ thetaIrrationalSet m = thetaDigitCylinder m a k := by
    ext x; simp only [mem_inter_iff, thetaDigitAtom, mem_ofPred_eq, thetaDigitCylinder_def]
    constructor
    · rintro ⟨hx_at, hx_irr⟩; refine ⟨hx_irr, fun j hj1 hjk ↦ ?_⟩
      dsimp only [a]; rw [thetaWord_apply m w' hj1 hjk]; dsimp only [w']
      rw [← hx_at ⟨j - 1, by omega⟩, show (⟨j - 1, by omega⟩ : Fin k).1 + 1 = j by simp; omega]
    · rintro ⟨hx_irr, hx_cyl⟩; refine ⟨fun i ↦ ?_, hx_irr⟩
      have heq := hx_cyl (i.1 + 1) (by omega) i.2
      dsimp only [a] at heq; rwa [thetaWord_apply m w' (by omega) i.2] at heq
  have hae_irr : (thetaDigitAtom m k w : Set ℝ) =ᵐ[thetaGaussMeasure m]
      thetaDigitAtom m k w ∩ thetaIrrationalSet m := by
    have hae : ∀ᵐ x ∂thetaGaussMeasure m, x ∈ thetaIrrationalSet m := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
        (thetaGaussMeasure_thetaIrrationalSet_eq_one hm)
    filter_upwards [hae] with x hx
    simp only [mem_inter_iff]; exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  have hae : (thetaDigitAtom m k w : Set ℝ) =ᵐ[thetaGaussMeasure m] thetaCylinder m a k :=
    hae_irr.trans (hinter ▸ thetaDigitCylinder_ae_eq_thetaCylinder_thetaGaussMeasure hm ha)
  exact measure_congr (hae.inter .rfl)

private lemma thetaFutureSigma_le_comap_iterate_thetaMap (m k n : ℕ) (hn : 1 ≤ n) :
    thetaFutureSigma m (k + n) ≤
      MeasurableSpace.comap ((thetaMap m)^[k + (n - 1)]) inferInstance := by
  rw [thetaFutureSigma_def, iSup_le_iff]; intro j
  let f : ℝ → ℝ := fun y ↦ (thetaDigit m y (j + 1) : ℝ)
  have hf : Measurable f :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_thetaDigit m (j + 1))
  have hcomp : (fun x : ℝ ↦ (thetaDigit m x (k + n + j) : ℝ)) =
      f ∘ (thetaMap m)^[k + (n - 1)] := by
    ext x; simp only [f, Function.comp_apply]
    rw [thetaDigit_iterate_thetaMap m (k + (n - 1)) x (by omega),
      show k + (n - 1) + (j + 1) = k + n + j by omega]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

private lemma hasSum_measureReal_iUnion {ι : Type*} [Countable ι] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {s : ι → Set ℝ} (hdisj : Pairwise (Disjoint on s))
    (hmeas : ∀ i, MeasurableSet (s i)) :
    HasSum (fun i ↦ μ.real (s i)) (μ.real (⋃ i, s i)) := by
  have hU : μ (⋃ i, s i) = ∑' i, μ (s i) := measure_iUnion hdisj hmeas
  have hsum : Summable (fun i ↦ (μ (s i)).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp <| by
      simpa only [ENNReal.coe_toNNReal (measure_ne_top μ (s _))] using (hU ▸ measure_ne_top μ _)
  have hreal_sum : Summable (fun i ↦ μ.real (s i)) := by
    simpa only [measureReal_def, ENNReal.toReal] using NNReal.summable_coe.mpr hsum
  rw [measureReal_def, hU, ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top μ (s i)]
  exact hreal_sum.hasSum

/-- **Lemma 4.3 (`lema4.3`, `(4.1)`)**: for `1 ≤ m`, `1 ≤ k`, `1 ≤ n`, any past event
`A ∈ thetaPastSigma m k`, and any future event `B ∈ thetaFutureSigma m (k + n)`,
`|(thetaGaussMeasure m).real (A ∩ B) - (thetaGaussMeasure m).real A * (thetaGaussMeasure m).real B|
  ≤ thetaPsiConst m * thetaRuelleRate m ^ n *
    (thetaGaussMeasure m).real A * (thetaGaussMeasure m).real B`. -/
theorem thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le {m k n : ℕ} (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hn : 1 ≤ n) {A B : Set ℝ} (hA : MeasurableSet[thetaPastSigma m k] A)
    (hB : MeasurableSet[thetaFutureSigma m (k + n)] B) :
    |(thetaGaussMeasure m).real (A ∩ B) -
        (thetaGaussMeasure m).real A * (thetaGaussMeasure m).real B| ≤
      thetaPsiConst m * thetaRuelleRate m ^ n *
        (thetaGaussMeasure m).real A * (thetaGaussMeasure m).real B := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm; have hq_pos := thetaRuelleRate_pos hm
  obtain ⟨F, hF, rfl⟩ := (MeasurableSpace.measurableSet_comap.mp
    (thetaFutureSigma_le_comap_iterate_thetaMap m k n hn B hB))
  let r := n - 1; have hr : n = r + 1 := by omega
  have h_B_eq : (thetaGaussMeasure m).real ((thetaMap m)^[k + r] ⁻¹' F) =
      (thetaGaussMeasure m).real F :=
    (measurePreserving_iterate_thetaMap hm (k + r)).measureReal_preimage hF.nullMeasurableSet
  obtain ⟨T, rfl⟩ := (measurableSet_thetaPastSigma_iff m k A).mp hA
  let E : Set ℝ := (thetaMap m)^[k + r] ⁻¹' F
  have hE : MeasurableSet E := hF.preimage ((measurable_thetaMap m).iterate (k + r))
  let term : T → ℝ := fun w ↦
    (thetaGaussMeasure m).real (thetaDigitAtom m k w.1 ∩ E) -
      (thetaGaussMeasure m).real (thetaDigitAtom m k w.1) * (thetaGaussMeasure m).real E
  have hsum_A : HasSum (fun w : T ↦ (thetaGaussMeasure m).real (thetaDigitAtom m k w.1))
      ((thetaGaussMeasure m).real (⋃ w ∈ T, thetaDigitAtom m k w)) := by
    rw [show (⋃ w ∈ T, thetaDigitAtom m k w) = ⋃ w : T, thetaDigitAtom m k w.1 from
      by ext x; simp]
    exact hasSum_measureReal_iUnion
      (fun _ _ hne ↦ pairwise_disjoint_thetaDigitAtom m k (Subtype.coe_ne_coe.mpr hne))
      (fun w ↦ measurableSet_thetaDigitAtom m k w.1)
  have hsum_AE : HasSum (fun w : T ↦ (thetaGaussMeasure m).real (thetaDigitAtom m k w.1 ∩ E))
      ((thetaGaussMeasure m).real ((⋃ w ∈ T, thetaDigitAtom m k w) ∩ E)) := by
    rw [show (⋃ w ∈ T, thetaDigitAtom m k w) ∩ E = ⋃ w : T, (thetaDigitAtom m k w.1 ∩ E) from
      by ext x; simp [and_comm]]
    exact hasSum_measureReal_iUnion
      (fun _ _ hne ↦ (pairwise_disjoint_thetaDigitAtom m k (Subtype.coe_ne_coe.mpr hne)).mono
        inter_subset_left inter_subset_left)
      (fun w ↦ (measurableSet_thetaDigitAtom m k w.1).inter hE)
  have hsum_diff := hsum_AE.sub (hsum_A.mul_right ((thetaGaussMeasure m).real E))
  have hconst_eq : 28 * thetaRuelleRate m ^ r = thetaPsiConst m * thetaRuelleRate m ^ n := by
    rw [thetaPsiConst_def, hr, pow_succ]; field_simp [hq_pos.ne']
  have hterm_le : ∀ w : T, |term w| ≤
      (thetaPsiConst m * thetaRuelleRate m ^ n * (thetaGaussMeasure m).real E) *
        (thetaGaussMeasure m).real (thetaDigitAtom m k w.1) := fun w ↦ by
    by_cases hw : ∀ i : Fin k, m ≤ w.1 i
    · let w' : Fin k → {j : ℕ // m ≤ j} := fun i ↦ ⟨w.1 i, hw i⟩
      have h1 : (thetaGaussMeasure m).real (thetaDigitAtom m k w.1 ∩ E) =
          (thetaGaussMeasure m).real (thetaCylinder m (thetaWord m w') k ∩ E) := by
        simp only [measureReal_def]; exact congrArg ENNReal.toReal
          (thetaGaussMeasure_thetaDigitAtom_inter_eq_thetaCylinder hm hw E)
      have h2 : (thetaGaussMeasure m).real (thetaDigitAtom m k w.1) =
          (thetaGaussMeasure m).real (thetaCylinder m (thetaWord m w') k) := by
        have h := thetaGaussMeasure_thetaDigitAtom_inter_eq_thetaCylinder hm hw univ
        simpa only [inter_univ, measureReal_def] using congrArg ENNReal.toReal h
      have hmix := abs_thetaGaussMeasure_real_thetaCylinder_inter_preimage_sub_le hm hk
        (fun j _ _ ↦ le_thetaWord m w' j) r hF
      rw [← h_B_eq, hconst_eq] at hmix
      rw [show term w = (thetaGaussMeasure m).real (thetaCylinder m (thetaWord m w') k ∩ E) -
          (thetaGaussMeasure m).real (thetaCylinder m (thetaWord m w') k) *
            (thetaGaussMeasure m).real E by dsimp only [term]; rw [h1, h2], h2]
      exact hmix.trans_eq (by ring)
    · push Not at hw
      have hzero := thetaGaussMeasure_thetaDigitAtom_eq_zero_of_lt hm hw
      simp [term, measureReal_def, hzero, measure_mono_null inter_subset_left hzero]
  have hsum_maj := hsum_A.mul_left
    (thetaPsiConst m * thetaRuelleRate m ^ n * (thetaGaussMeasure m).real E)
  have hsum_abs : Summable (fun w : T ↦ |term w|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_maj.summable
  calc |(thetaGaussMeasure m).real ((⋃ w ∈ T, thetaDigitAtom m k w) ∩ E) -
          (thetaGaussMeasure m).real (⋃ w ∈ T, thetaDigitAtom m k w) *
            (thetaGaussMeasure m).real E|
      = ‖∑' w : T, term w‖ := by rw [hsum_diff.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' w : T, ‖term w‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
    _ ≤ ∑' w : T, (thetaPsiConst m * thetaRuelleRate m ^ n * (thetaGaussMeasure m).real E) *
          (thetaGaussMeasure m).real (thetaDigitAtom m k w.1) := by
        simpa only [Real.norm_eq_abs] using hsum_abs.tsum_le_tsum hterm_le hsum_maj.summable
    _ = thetaPsiConst m * thetaRuelleRate m ^ n *
          (thetaGaussMeasure m).real (⋃ w ∈ T, thetaDigitAtom m k w) *
          (thetaGaussMeasure m).real E := by rw [hsum_maj.tsum_eq]; ring

/-- Exponential `IsPaperPsiMixing` of the $\theta$-expansion digit sequence
`(thetaDigit m · n)_{n ≥ 1}` under `thetaGaussMeasure m` for `1 ≤ m`. -/
theorem isPaperPsiMixing_thetaDigit {m : ℕ} (hm : 1 ≤ m) :
    IsPaperPsiMixing (thetaGaussMeasure m) (fun n x ↦ (thetaDigit m x n : ℝ))
      (fun n ↦ thetaPsiConst m * thetaRuelleRate m ^ n) := by
  refine ⟨?_, fun k n hk hn A B hA hB ↦ ?_⟩
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (thetaRuelleRate_nonneg m)
      (thetaRuelleRate_lt_one hm)
    simpa only [mul_zero] using ht.const_mul (thetaPsiConst m)
  · rw [← thetaPastSigma_def] at hA; rw [← thetaFutureSigma_def] at hB
    exact thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le hm hk hn hA hB

/-- Exponential `ProbabilityTheory.IsPsiMixing` of the $0$-indexed $\theta$-expansion digit
sequence `fun i x ↦ (thetaDigit m x (i + 1) : ℝ)` under `thetaGaussMeasure m` for `1 ≤ m`. -/
theorem isPsiMixing_thetaDigit {m : ℕ} (hm : 1 ≤ m) :
    ProbabilityTheory.IsPsiMixing (fun i x ↦ (thetaDigit m x (i + 1) : ℝ))
      (thetaGaussMeasure m) (fun n ↦ thetaPsiConst m * thetaRuelleRate m ^ n) :=
  (isPaperPsiMixing_thetaDigit hm).isPsiMixing

end MainLemma

end Papers.arxiv_2309_12654.ThetaExpansion
