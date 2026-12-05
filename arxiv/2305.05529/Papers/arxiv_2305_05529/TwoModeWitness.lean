module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v1),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05529.ContinuousDynamics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Multimodal BDEC Solutions and Source-Exponent Counterexamples

This module constructs two explicit closed-form classical solutions of the continuous-time BDEC PDE
(Eqs. (6)–(7)) on the disconnected two-mode support $\Omega = B(0, 1) \cup B(3 e_0, 1) \subseteq
\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`):

1. **`twoModeBDECSolution`** ($\tau_1 = 1$, $\tau_2 = 1$): exact analytical trajectory with mode
   imbalance $\delta(t) = \frac{1}{4} e^{-3 t / 2}$, $\chi^2$-divergence
   $D_t = \frac{1}{16} e^{-3 t}$, and proposal ratio $\gamma(t) = \frac{1}{2} + D_t$, witnessing:
   - `exists_nontrivial_bdecSolution`: joint non-vacuity of all hypotheses of
     `chiSqDivergence_local_exponential_decay` and `chiSqDivergence_asymptotic_exponential_decay`;
   - `counterexample_theorem1_factor_two_exponent`: strict violation at $t_0 = 0, t = 1$ of the
     printed $-2\kappa_1(t - t_0)$ exponent in Theorem 1 (Eq. (11), line 450
     of `BDEC.tex`).
2. **`pureBDBDECSolution`** ($\tau_1 = 1$, $\tau_2 = 0$): exact analytical trajectory for pure
   Birth–Death Langevin dynamics with mode imbalance $\delta(t) = 3 / \sqrt{9 + 7 e^{2 t}}$,
   $\chi^2$-divergence $D_t = 9 / (9 + 7 e^{2 t})$, and $G_0 = 1/4$, witnessing:
   - `counterexample_remark4_tau2_eq_zero`: strict violation at $t_0 = 0, t = 1$ of the printed
     exponent $-2 \tau_1 (t - t_0)$ (missing the initial minimum-ratio factor $G_{t_0}$) in
     Remark 1.4 (`\label{rm:tau}`, line 598 of `BDEC.tex`).

## Source correspondence

Corresponds to Section 3.1, Theorem 1 (`\label{Theorem4}`, Eq. (11) `\label{eq:The4.1}`,
lines 440–453), and Section 3.2, Remark 1.4 (`\label{rm:tau}`, lines 594–600) of
`BDEC.tex` (`arXiv:2305.05529v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05529

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

local notation:max "Euc1" => EuclideanSpace ℝ (Fin 1)

/-! ### 1. Two-Mode Support, Piecewise-Constant Calculus, and Normalization -/

section TwoModeGeometry

/-- First mode open ball $B_1 = B(0, 1) \subseteq \mathbb{R}^1$. -/
def twoModeBall1 : Set Euc1 := ball (0 : Euc1) 1

/-- Second mode center $x_2 = 3 e_0 \in \mathbb{R}^1$. -/
def twoModeCenter2 : Euc1 := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))

/-- Second mode open ball $B_2 = B(3 e_0, 1) \subseteq \mathbb{R}^1$. -/
def twoModeBall2 : Set Euc1 := ball twoModeCenter2 1

/-- Bimodal target support $\Omega = B_1 \cup B_2 \subseteq \mathbb{R}^1$. -/
def twoModeOmega : Set Euc1 := twoModeBall1 ∪ twoModeBall2

private lemma twoModeBall1_disjoint_twoModeBall2 : Disjoint twoModeBall1 twoModeBall2 := by
  rw [disjoint_left]; intro x hx1 hx2
  rw [twoModeBall1, mem_ball, dist_zero_right] at hx1
  rw [twoModeBall2, mem_ball, dist_eq_norm] at hx2
  have hnorm2_sq : ‖twoModeCenter2‖ ^ 2 = 9 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, twoModeCenter2]; simp; norm_num
  have htri : ‖twoModeCenter2‖ ≤ ‖x‖ + ‖twoModeCenter2 - x‖ := by
    have h := norm_add_le x (twoModeCenter2 - x); rwa [add_sub_cancel] at h
  rw [norm_sub_rev] at hx2
  have h0 : 0 ≤ ‖twoModeCenter2‖ := norm_nonneg _
  nlinarith

private lemma isOpen_twoModeOmega : IsOpen twoModeOmega := isOpen_ball.union isOpen_ball

private lemma measurableSet_twoModeBall1 : MeasurableSet twoModeBall1 := isOpen_ball.measurableSet

private lemma measurableSet_twoModeBall2 : MeasurableSet twoModeBall2 := isOpen_ball.measurableSet

private lemma measurableSet_twoModeOmega : MeasurableSet twoModeOmega :=
  measurableSet_twoModeBall1.union measurableSet_twoModeBall2

private lemma volume_twoModeOmega_lt_top : volume twoModeOmega < ⊤ :=
  (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,
    measure_ball_lt_top⟩)

private lemma volume_twoModeBall1_pos : 0 < (volume twoModeBall1).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

private lemma volume_twoModeBall2_pos : 0 < (volume twoModeBall2).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

/-- Normalized bimodal target density assigning probability mass $1/2$ to each mode ball $B_1$ and
$B_2$. -/
def twoModePi (x : Euc1) : ℝ :=
  have := Classical.propDecidable
  if x ∈ twoModeBall1 then 1 / (2 * (volume twoModeBall1).toReal)
  else 1 / (2 * (volume twoModeBall2).toReal)

private lemma twoModePi_pos (x : Euc1) : 0 < twoModePi x := by
  classical
  dsimp only [twoModePi]; split_ifs
  · exact one_div_pos.mpr (mul_pos zero_lt_two volume_twoModeBall1_pos)
  · exact one_div_pos.mpr (mul_pos zero_lt_two volume_twoModeBall2_pos)

private lemma twoModePi_eventuallyEq_on_omega {x : Euc1} (hx : x ∈ twoModeOmega) :
    twoModePi =ᶠ[𝓝 x] fun _ ↦ twoModePi x := by
  classical
  rcases hx with hx1 | hx2
  · refine eventuallyEq_iff_exists_mem.mpr ⟨twoModeBall1, isOpen_ball.mem_nhds hx1, fun y hy ↦ ?_⟩
    simp only [twoModePi, hx1, hy, ↓reduceIte]
  · refine eventuallyEq_iff_exists_mem.mpr ⟨twoModeBall2, isOpen_ball.mem_nhds hx2, fun y hy ↦ ?_⟩
    have hnx : x ∉ twoModeBall1 := disjoint_right.mp twoModeBall1_disjoint_twoModeBall2 hx2
    have hny : y ∉ twoModeBall1 := disjoint_right.mp twoModeBall1_disjoint_twoModeBall2 hy
    simp only [twoModePi, hnx, hny, ↓reduceIte]

private lemma twoModePi_contDiffAt {x : Euc1} (hx : x ∈ twoModeOmega) :
    ContDiffAt ℝ 2 twoModePi x :=
  contDiffAt_const.congr_of_eventuallyEq (twoModePi_eventuallyEq_on_omega hx)

private lemma eucGrad_twoModePi_eq_zero {x : Euc1} (hx : x ∈ twoModeOmega) :
    eucGrad twoModePi x = 0 := by
  apply ext_inner_right ℝ; intro v
  rw [inner_eucGrad, (twoModePi_eventuallyEq_on_omega hx).fderiv_eq,
    (hasFDerivAt_const (twoModePi x) x).fderiv]
  simp

private def twoModePiecewise (a b : ℝ) (x : Euc1) : ℝ :=
  have := Classical.propDecidable
  if x ∈ twoModeBall1 then a else b

private lemma twoModePiecewise_eventuallyEq_on_omega (a b : ℝ) {x : Euc1} (hx : x ∈ twoModeOmega) :
    twoModePiecewise a b =ᶠ[𝓝 x] fun _ ↦ twoModePiecewise a b x := by
  classical
  rcases hx with hx1 | hx2
  · refine eventuallyEq_iff_exists_mem.mpr ⟨twoModeBall1, isOpen_ball.mem_nhds hx1, fun y hy ↦ ?_⟩
    simp only [twoModePiecewise, hx1, hy, ↓reduceIte]
  · refine eventuallyEq_iff_exists_mem.mpr ⟨twoModeBall2, isOpen_ball.mem_nhds hx2, fun y hy ↦ ?_⟩
    have hnx : x ∉ twoModeBall1 := disjoint_right.mp twoModeBall1_disjoint_twoModeBall2 hx2
    have hny : y ∉ twoModeBall1 := disjoint_right.mp twoModeBall1_disjoint_twoModeBall2 hy
    simp only [twoModePiecewise, hnx, hny, ↓reduceIte]

private lemma twoModePiecewise_mul_pi_contDiffAt (a b : ℝ) {x : Euc1} (hx : x ∈ twoModeOmega) :
    ContDiffAt ℝ 2 (fun y ↦ twoModePiecewise a b y * twoModePi y) x :=
  (contDiffAt_const.congr_of_eventuallyEq (twoModePiecewise_eventuallyEq_on_omega a b hx)).mul
    (twoModePi_contDiffAt hx)

private lemma eucGrad_twoModePiecewise_eq_zero (a b : ℝ) {x : Euc1} (hx : x ∈ twoModeOmega) :
    eucGrad (twoModePiecewise a b) x = 0 := by
  apply ext_inner_right ℝ; intro v
  rw [inner_eucGrad, (twoModePiecewise_eventuallyEq_on_omega a b hx).fderiv_eq,
    (hasFDerivAt_const (twoModePiecewise a b x) x).fderiv]
  simp

private lemma eucDiv_twoMode_langevinFlux_eq_zero (a b : ℝ) {x : Euc1} (hx : x ∈ twoModeOmega) :
    eucDiv (fun y ↦ (twoModePiecewise a b y * twoModePi y) • eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) y +
      eucGrad (fun z ↦ twoModePiecewise a b z * twoModePi z) y) x = 0 := by
  have hnhds : (fun y ↦ (twoModePiecewise a b y * twoModePi y) •
      eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) y +
      eucGrad (fun z ↦ twoModePiecewise a b z * twoModePi z) y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hω : ∀ᶠ y in 𝓝 x, y ∈ twoModeOmega := isOpen_twoModeOmega.mem_nhds hx
    filter_upwards [hω] with y hy
    have hgrad0 : eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) y = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [inner_eucGrad, (hasFDerivAt_const (0 : ℝ) y).fderiv]; simp
    have hprod : (fun z ↦ twoModePiecewise a b z * twoModePi z) =ᶠ[𝓝 y]
        fun _ ↦ twoModePiecewise a b y * twoModePi y :=
      (twoModePiecewise_eventuallyEq_on_omega a b hy).mul (twoModePi_eventuallyEq_on_omega hy)
    have hgrad1 : eucGrad (fun z ↦ twoModePiecewise a b z * twoModePi z) y = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [inner_eucGrad, hprod.fderiv_eq,
        (hasFDerivAt_const (twoModePiecewise a b y * twoModePi y) y).fderiv]; simp
    simp only [hgrad0, smul_zero, hgrad1, add_zero]
  rw [eucDiv_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcomp : (fun y ↦ ((twoModePiecewise a b y * twoModePi y) •
      eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) y +
      eucGrad (fun z ↦ twoModePiecewise a b z * twoModePi z) y) i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    hnhds.mono fun _ hy ↦ by dsimp only at hy ⊢; rw [hy]; rfl
  rw [eucPartial_apply, hcomp.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp

private lemma eucDiv_twoMode_flux_eq_zero (a b : ℝ) {x : Euc1} (hx : x ∈ twoModeOmega) :
    eucDiv (fun y ↦ (twoModePi y * twoModePiecewise a b y) •
      eucGrad (twoModePiecewise a b) y) x = 0 := by
  have hnhds : (fun y ↦ (twoModePi y * twoModePiecewise a b y) •
      eucGrad (twoModePiecewise a b) y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [isOpen_twoModeOmega.mem_nhds hx] with y hy
    rw [eucGrad_twoModePiecewise_eq_zero a b hy, smul_zero]
  rw [eucDiv_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcomp : (fun y ↦ ((twoModePi y * twoModePiecewise a b y) •
      eucGrad (twoModePiecewise a b) y) i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    hnhds.mono fun _ hy ↦ by dsimp only at hy ⊢; rw [hy]; rfl
  rw [eucPartial_apply, hcomp.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp

private lemma integrableOn_twoMode_mul_pi (a₁ a₂ : ℝ) :
    IntegrableOn (fun x ↦ twoModePiecewise a₁ a₂ x * twoModePi x) twoModeOmega volume := by
  classical
  have h1 : IntegrableOn (fun _ ↦ a₁ * (1 / (2 * (volume twoModeBall1).toReal)))
      twoModeBall1 volume := integrableOn_const measure_ball_lt_top.ne
  have h2 : IntegrableOn (fun _ ↦ a₂ * (1 / (2 * (volume twoModeBall2).toReal)))
      twoModeBall2 volume := integrableOn_const measure_ball_lt_top.ne
  have h1' : IntegrableOn (fun x ↦ twoModePiecewise a₁ a₂ x * twoModePi x)
      twoModeBall1 volume :=
    h1.congr_fun (fun x hx ↦ by simp only [twoModePiecewise, twoModePi, hx, ↓reduceIte])
      measurableSet_twoModeBall1
  have h2' : IntegrableOn (fun x ↦ twoModePiecewise a₁ a₂ x * twoModePi x)
      twoModeBall2 volume :=
    h2.congr_fun (fun x hx ↦ by
      have hnot : x ∉ twoModeBall1 := disjoint_right.mp twoModeBall1_disjoint_twoModeBall2 hx
      simp only [twoModePiecewise, twoModePi, hnot, ↓reduceIte]) measurableSet_twoModeBall2
  exact h1'.union h2'

private lemma setIntegral_twoMode_mul_pi (a₁ a₂ : ℝ) :
    ∫ x in twoModeOmega, twoModePiecewise a₁ a₂ x * twoModePi x ∂volume =
      (1 / 2) * a₁ + (1 / 2) * a₂ := by
  classical
  rw [twoModeOmega, setIntegral_union twoModeBall1_disjoint_twoModeBall2
    measurableSet_twoModeBall2 ((integrableOn_twoMode_mul_pi a₁ a₂).mono_set subset_union_left)
    ((integrableOn_twoMode_mul_pi a₁ a₂).mono_set subset_union_right)]
  have h1 : ∫ x in twoModeBall1, twoModePiecewise a₁ a₂ x * twoModePi x ∂volume =
      (1 / 2) * a₁ := by
    have hcongr : ∫ x in twoModeBall1, twoModePiecewise a₁ a₂ x * twoModePi x ∂volume =
        ∫ _ in twoModeBall1, a₁ * (1 / (2 * (volume twoModeBall1).toReal)) ∂volume :=
      setIntegral_congr_fun measurableSet_twoModeBall1 fun x hx ↦ by
        simp only [twoModePiecewise, twoModePi, hx, ↓reduceIte]
    rw [hcongr, setIntegral_const, Measure.real, smul_eq_mul]
    have hv : (volume twoModeBall1).toReal ≠ 0 := volume_twoModeBall1_pos.ne'
    field_simp [hv]
  have h2 : ∫ x in twoModeBall2, twoModePiecewise a₁ a₂ x * twoModePi x ∂volume =
      (1 / 2) * a₂ := by
    have hcongr : ∫ x in twoModeBall2, twoModePiecewise a₁ a₂ x * twoModePi x ∂volume =
        ∫ _ in twoModeBall2, a₂ * (1 / (2 * (volume twoModeBall2).toReal)) ∂volume :=
      setIntegral_congr_fun measurableSet_twoModeBall2 fun x hx ↦ by
        have hnot : x ∉ twoModeBall1 := disjoint_right.mp twoModeBall1_disjoint_twoModeBall2 hx
        simp only [twoModePiecewise, twoModePi, hnot, ↓reduceIte]
    rw [hcongr, setIntegral_const, Measure.real, smul_eq_mul]
    have hv : (volume twoModeBall2).toReal ≠ 0 := volume_twoModeBall2_pos.ne'
    field_simp [hv]
  rw [h1, h2]

private lemma integrableOn_twoModePi : IntegrableOn twoModePi twoModeOmega volume := by
  simpa only [twoModePiecewise, ite_self, one_mul] using integrableOn_twoMode_mul_pi 1 1

private lemma setIntegral_twoModePi : ∫ x in twoModeOmega, twoModePi x ∂volume = 1 := by
  have h := setIntegral_twoMode_mul_pi 1 1
  simp only [twoModePiecewise, ite_self, one_mul] at h; linarith

private lemma relativeDensity_twoModePiecewise (a b : ℝ) :
    relativeDensity twoModePi (fun x ↦ twoModePiecewise a b x * twoModePi x) =
      twoModePiecewise a b := by
  ext x; rw [relativeDensity_apply]; exact mul_div_cancel_right₀ _ (twoModePi_pos x).ne'

private lemma infDensityRatio_twoModePiecewise {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    infDensityRatio twoModeOmega twoModePi (fun x ↦ twoModePiecewise a b x * twoModePi x) = a := by
  classical
  have hx0_B1 : (0 : Euc1) ∈ twoModeBall1 := mem_ball_self zero_lt_one
  have hx0_Ω : (0 : Euc1) ∈ twoModeOmega := Or.inl hx0_B1
  apply le_antisymm
  · have hle :
        infDensityRatio twoModeOmega twoModePi (fun x ↦ twoModePiecewise a b x * twoModePi x) ≤
          (twoModePiecewise a b 0 * twoModePi 0) / twoModePi 0 :=
      infDensityRatio_le_of_nonneg hx0_Ω fun y _ ↦ by
        rw [mul_div_cancel_right₀ _ (twoModePi_pos y).ne']
        dsimp only [twoModePiecewise]; split_ifs <;> linarith
    rw [mul_div_cancel_right₀ _ (twoModePi_pos 0).ne'] at hle
    simpa only [twoModePiecewise, hx0_B1, ↓reduceIte] using hle
  · refine le_infDensityRatio a ⟨0, hx0_Ω⟩ fun y _ ↦ ?_
    rw [mul_div_cancel_right₀ _ (twoModePi_pos y).ne']
    dsimp only [twoModePiecewise]; split_ifs <;> linarith

end TwoModeGeometry

/-! ### 2. Two-Mode Closed-Form BDEC Solution ($\tau_1 = 1, \tau_2 = 1$) and Theorem 1 Erratum -/

section Theorem1Witness

/-- Mode-imbalance amplitude $\delta(t) = \frac{1}{4} e^{-3 t / 2}$. -/
def twoModeDelta (t : ℝ) : ℝ := (1 / 4) * Real.exp (-(3 / 2) * t)

/-- Closed-form $\chi^2$-divergence $D(t) = \delta(t)^2 = \frac{1}{16} e^{-3 t}$. -/
def twoModeD (t : ℝ) : ℝ := (1 / 16) * Real.exp (-3 * t)

/-- Closed-form minimum density ratio $G(t) = 1 - \delta(t) = 1 - \frac{1}{4} e^{-3 t / 2}$. -/
def twoModeG (t : ℝ) : ℝ := 1 - twoModeDelta t

/-- Time-dependent proposal ratio $\gamma(t) = \frac{1}{2} + D(t) = \frac{1}{2} + \frac{1}{16}
e^{-3 t}$ on the first mode $B_1$. -/
def twoModeGamma (t : ℝ) : ℝ := 1 / 2 + twoModeD t

/-- Relative density $g_t(x) = 1 - \delta(t)$ on $B_1$ and $1 + \delta(t)$ on $B_2$. -/
def twoModeRelG (t : ℝ) (x : Euc1) : ℝ :=
  twoModePiecewise (1 - twoModeDelta t) (1 + twoModeDelta t) x

/-- Proposal relative density $\hat{g}_t(x) = \gamma(t)$ on $B_1$ and $2 - \gamma(t)$ on $B_2$. -/
def twoModeRelGHat (t : ℝ) (x : Euc1) : ℝ :=
  twoModePiecewise (twoModeGamma t) (2 - twoModeGamma t) x

/-- Sampler density $\rho_t(x) = g_t(x) \pi(x)$ of the two-mode BDEC solution. -/
def twoModeRho (t : ℝ) (x : Euc1) : ℝ := twoModeRelG t x * twoModePi x

/-- Proposal density $\hat{\rho}_t(x) = \hat{g}_t(x) \pi(x)$ of the two-mode BDEC solution. -/
def twoModeRhoHat (t : ℝ) (x : Euc1) : ℝ := twoModeRelGHat t x * twoModePi x

private lemma twoModeD_eq_sq_twoModeDelta (t : ℝ) : twoModeD t = (twoModeDelta t) ^ 2 := by
  dsimp only [twoModeD, twoModeDelta]
  rw [mul_pow, ← Real.exp_nat_mul]; congr 1 <;> norm_num; ring

private lemma twoModeDelta_pos (t : ℝ) : 0 < twoModeDelta t := by
  dsimp only [twoModeDelta]; positivity

private lemma twoModeDelta_le_quarter {t : ℝ} (ht : 0 ≤ t) : twoModeDelta t ≤ 1 / 4 := by
  dsimp only [twoModeDelta]
  have h1 : Real.exp (-(3 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma twoModeGamma_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 ≤ twoModeGamma t ∧ twoModeGamma t ≤ 1 := by
  dsimp only [twoModeGamma, twoModeD]
  have hpos : 0 < Real.exp (-3 * t) := Real.exp_pos _
  have hle : Real.exp (-3 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> linarith

private lemma relativeDensity_twoModeRho (t : ℝ) :
    relativeDensity twoModePi (twoModeRho t) = twoModeRelG t :=
  relativeDensity_twoModePiecewise (1 - twoModeDelta t) (1 + twoModeDelta t)

private lemma relativeDensity_twoModeRhoHat (t : ℝ) :
    relativeDensity twoModePi (twoModeRhoHat t) = twoModeRelGHat t :=
  relativeDensity_twoModePiecewise (twoModeGamma t) (2 - twoModeGamma t)

private lemma twoMode_mh_kernel_eq {t : ℝ} (ht : 0 ≤ t) (x y : Euc1) :
    min (twoModeRelGHat t x) (twoModeRelGHat t y) * (twoModeRelG t y - twoModeRelG t x) =
      twoModeGamma t * (twoModeRelG t y - twoModeRelG t x) := by
  classical
  have hγ := twoModeGamma_bounds ht
  dsimp only [twoModeRelGHat, twoModeRelG, twoModePiecewise]
  by_cases hx : x ∈ twoModeBall1 <;> by_cases hy : y ∈ twoModeBall1
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceIte, min_eq_left (by linarith : twoModeGamma t ≤ 2 - twoModeGamma t)]
  · simp only [hx, hy, ↓reduceIte, min_eq_right (by linarith : twoModeGamma t ≤ 2 - twoModeGamma t)]
  · simp [hx, hy]

private lemma infDensityRatio_twoModeRho {t : ℝ} (ht : 0 ≤ t) :
    infDensityRatio twoModeOmega twoModePi (twoModeRho t) = twoModeG t := by
  have hδ1 := twoModeDelta_pos t
  have hδ2 := twoModeDelta_le_quarter ht
  exact infDensityRatio_twoModePiecewise (by linarith) (by linarith)

private lemma infDensityRatio_twoModeRhoHat {t : ℝ} (ht : 0 ≤ t) :
    infDensityRatio twoModeOmega twoModePi (twoModeRhoHat t) = twoModeGamma t := by
  have hγ := twoModeGamma_bounds ht
  exact infDensityRatio_twoModePiecewise (by linarith) (by linarith)

private lemma bdecDensityRHS_twoMode_eq {t : ℝ} (ht : 0 ≤ t) {x : Euc1} (hx : x ∈ twoModeOmega) :
    bdecDensityRHS (fun _ ↦ (0 : ℝ)) twoModePi twoModeOmega twoModeOmega 1 1 (twoModeRho t)
        (twoModeRhoHat t) x =
      twoModePi x * (twoModePiecewise (3 / 2 * twoModeDelta t)
        (-(3 / 2) * twoModeDelta t) x) := by
  have hdiv : eucDiv (fun y ↦ twoModeRho t y • eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) y +
      eucGrad (twoModeRho t) y) x = 0 :=
    eucDiv_twoMode_langevinFlux_eq_zero (1 - twoModeDelta t) (1 + twoModeDelta t) hx
  have hmean : meanRelativeDensitySq twoModeOmega twoModePi (twoModeRelG t) = 1 + twoModeD t := by
    rw [meanRelativeDensitySq_def]
    have hsq : (fun y ↦ (twoModeRelG t y) ^ 2 * twoModePi y) =
        fun y ↦ twoModePiecewise ((1 - twoModeDelta t) ^ 2)
          ((1 + twoModeDelta t) ^ 2) y * twoModePi y := by
      classical ext y; dsimp only [twoModeRelG, twoModePiecewise]; split_ifs <;> rfl
    rw [hsq, setIntegral_twoMode_mul_pi, twoModeD_eq_sq_twoModeDelta]; ring
  have hbd : birthDeathRate twoModeOmega twoModePi (twoModeRho t) x =
      twoModeRelG t x - (1 + twoModeD t) := by
    rw [birthDeathRate_apply, ← relativeDensity_apply, relativeDensity_twoModeRho,
      ← meanRelativeDensitySq_relativeDensity_eq measurableSet_twoModeOmega
        (fun y _ ↦ (twoModePi_pos y).ne'),
      relativeDensity_twoModeRho, hmean]
  have hmh_integrand : ∀ y,
      mhSymmetricRate twoModePi (twoModeRhoHat t) x y *
        (twoModePi x * twoModeRho t y - twoModePi y * twoModeRho t x) =
      (twoModePi x * twoModeGamma t) *
        ((twoModeRelG t y * twoModePi y) - twoModeRelG t x * twoModePi y) := fun y ↦ by
    have h1 : twoModeRhoHat t x / twoModePi x = twoModeRelGHat t x :=
      mul_div_cancel_right₀ _ (twoModePi_pos x).ne'
    have h2 : twoModeRhoHat t y / twoModePi y = twoModeRelGHat t y :=
      mul_div_cancel_right₀ _ (twoModePi_pos y).ne'
    rw [mhSymmetricRate_apply, h1, h2]
    have hker := twoMode_mh_kernel_eq ht x y
    dsimp only [twoModeRho]
    calc min (twoModeRelGHat t x) (twoModeRelGHat t y) *
          (twoModePi x * (twoModeRelG t y * twoModePi y) -
            twoModePi y * (twoModeRelG t x * twoModePi x))
        = (min (twoModeRelGHat t x) (twoModeRelGHat t y) * (twoModeRelG t y - twoModeRelG t x)) *
            twoModePi x * twoModePi y := by ring
      _ = (twoModeGamma t * (twoModeRelG t y - twoModeRelG t x)) *
            twoModePi x * twoModePi y := by rw [hker]
      _ = (twoModePi x * twoModeGamma t) *
            ((twoModeRelG t y * twoModePi y) - twoModeRelG t x * twoModePi y) := by ring
  have hmh_int1 : IntegrableOn (fun y ↦ twoModeRelG t y * twoModePi y) twoModeOmega volume :=
    integrableOn_twoMode_mul_pi (1 - twoModeDelta t) (1 + twoModeDelta t)
  have hmh_int2 : IntegrableOn (fun y ↦ twoModeRelG t x * twoModePi y) twoModeOmega volume :=
    integrableOn_twoModePi.const_mul _
  have hmh_mass1 : ∫ y in twoModeOmega, twoModeRelG t y * twoModePi y ∂volume = 1 := by
    dsimp only [twoModeRelG]; rw [setIntegral_twoMode_mul_pi]; ring
  have hmh_val : ∫ y in twoModeOmega, mhSymmetricRate twoModePi (twoModeRhoHat t) x y *
      (twoModePi x * twoModeRho t y - twoModePi y * twoModeRho t x) ∂volume =
      twoModePi x * twoModeGamma t * (1 - twoModeRelG t x) := by
    simp_rw [hmh_integrand]
    rw [integral_const_mul, integral_sub hmh_int1 hmh_int2, integral_const_mul, hmh_mass1,
      setIntegral_twoModePi, mul_one]
  rw [bdecDensityRHS_apply, hdiv, hbd, hmh_val]
  classical
  dsimp only [twoModeRho, twoModeRelG, twoModeGamma, twoModePiecewise]
  rw [twoModeD_eq_sq_twoModeDelta]
  split_ifs <;> ring

/-- Explicit multimodal classical solution `BDECSolution 1` on `B(0, 1) ∪ B(3 e_0, 1)` with
$\tau_1 = 1$, $\tau_2 = 1$, $D_t = \frac{1}{16} e^{-3 t}$, and
$G_t = 1 - \frac{1}{4} e^{-3 t / 2}$. -/
def twoModeBDECSolution : BDECSolution 1 where
  Ω := twoModeOmega
  isOpen_Ω := isOpen_twoModeOmega
  V := fun _ ↦ 0
  π := twoModePi
  π_pos := fun x _ ↦ twoModePi_pos x
  π_contDiffAt := fun _ hx ↦ twoModePi_contDiffAt hx
  π_gibbs_grad := fun x hx ↦ by
    have h0 : eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) x = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [inner_eucGrad, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
    rw [eucGrad_twoModePi_eq_zero hx, h0, smul_zero]
  π_integrableOn := integrableOn_twoModePi
  π_mass := setIntegral_twoModePi
  τ₁ := 1
  τ₂ := 1
  τ₁_nonneg := zero_le_one
  τ₂_nonneg := zero_le_one
  Ω_t := fun _ ↦ twoModeOmega
  isOpen_Ω_t := fun _ _ ↦ isOpen_twoModeOmega
  Ω_t_subset := fun _ _ ↦ Subset.rfl
  Ω_t_mono := fun _ _ _ _ ↦ Subset.rfl
  explorationRate_pos := fun _ _ ↦ by
    rw [explorationRate_def, setIntegral_twoModePi]; exact zero_lt_one
  ρ := twoModeRho
  ρHat := twoModeRhoHat
  ρ_zero_outside := fun _ _ _ hx ↦ False.elim (hx.2 hx.1)
  ρ_nonneg := fun t ht x _ ↦ by
    classical
    dsimp only [twoModeRho, twoModeRelG, twoModePiecewise]
    have h1 := (twoModeDelta_pos t).le; have h2 := twoModeDelta_le_quarter ht
    have h3 := (twoModePi_pos x).le
    split_ifs <;> exact mul_nonneg (by linarith) h3
  ρ_integrableOn := fun t _ ↦
    integrableOn_twoMode_mul_pi (1 - twoModeDelta t) (1 + twoModeDelta t)
  ρ_mass := fun t _ ↦ by
    change ∫ x in twoModeOmega, twoModeRelG t x * twoModePi x ∂volume = 1
    dsimp only [twoModeRelG]; rw [setIntegral_twoMode_mul_pi]; ring
  ρHat_nonneg := fun t ht x _ ↦ by
    classical
    dsimp only [twoModeRhoHat, twoModeRelGHat, twoModePiecewise]
    have hγ := twoModeGamma_bounds ht; have hπ := (twoModePi_pos x).le
    split_ifs <;> exact mul_nonneg (by linarith) hπ
  ρ_contDiffAt_space := fun t _ _ hx ↦
    twoModePiecewise_mul_pi_contDiffAt (1 - twoModeDelta t) (1 + twoModeDelta t) hx
  pde_density := fun t ht x hx ↦ by
    rw [bdecDensityRHS_twoMode_eq ht hx]
    have hδ : HasDerivAt twoModeDelta
        ((1 / 4) * (Real.exp (-(3 / 2) * t) * (-(3 / 2) * 1))) t :=
      (((hasDerivAt_id t).const_mul (-(3 / 2))).exp).const_mul (1 / 4)
    classical
    dsimp only [twoModeRho, twoModeRelG, twoModePiecewise]
    split_ifs with hx1
    · have hder : HasDerivAt (fun s ↦ (1 - twoModeDelta s) * twoModePi x)
          ((0 - (1 / 4) * (Real.exp (-(3 / 2) * t) * (-(3 / 2) * 1))) * twoModePi x) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hδ).mul_const (twoModePi x)
      refine hder.hasDerivWithinAt.congr_deriv ?_
      dsimp only [twoModeDelta]; ring
    · have hder : HasDerivAt (fun s ↦ (1 + twoModeDelta s) * twoModePi x)
          ((0 + (1 / 4) * (Real.exp (-(3 / 2) * t) * (-(3 / 2) * 1))) * twoModePi x) t :=
        ((hasDerivAt_const t (1 : ℝ)).add hδ).mul_const (twoModePi x)
      refine hder.hasDerivWithinAt.congr_deriv ?_
      dsimp only [twoModeDelta]; ring
  D_dom_bound := fun _ _ ↦ by
    refine ⟨1, zero_lt_one, fun x ↦ 3 * twoModePi x, integrableOn_twoModePi.const_mul 3, ?_⟩
    intro x hx u hu
    have hu_ge : 0 ≤ u := hu.1
    rw [bdecDensityRHS_twoMode_eq hu_ge hx, relativeDensity_twoModeRho]
    have hδ0 : 0 ≤ twoModeDelta u := (twoModeDelta_pos u).le
    have hδq : twoModeDelta u ≤ 1 / 4 := twoModeDelta_le_quarter hu_ge
    have hπ : 0 ≤ twoModePi x := (twoModePi_pos x).le
    classical
    dsimp only [twoModeRelG, twoModePiecewise]
    split_ifs
    · have hnonneg : 0 ≤ 2 * (1 - twoModeDelta u) * (twoModePi x * (3 / 2 * twoModeDelta u)) :=
        mul_nonneg (mul_nonneg zero_le_two (by linarith))
          (mul_nonneg hπ (mul_nonneg (by norm_num) hδ0))
      rw [Real.norm_of_nonneg hnonneg]
      have hsub : (1 - twoModeDelta u) * twoModeDelta u ≤ 1 := by nlinarith
      nlinarith
    · have hnonpos :
          2 * (1 + twoModeDelta u) * (twoModePi x * (-(3 / 2) * twoModeDelta u)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos hπ (by linarith))
      rw [Real.norm_of_nonpos hnonpos]
      have hmul : (1 + twoModeDelta u) * twoModeDelta u ≤ 1 := by nlinarith
      nlinarith
  g_sq_integrableOn := fun t _ ↦ by
    rw [relativeDensity_twoModeRho]
    have hsq : (fun x ↦ (twoModeRelG t x) ^ 2 * twoModePi x) =
        fun x ↦ twoModePiecewise ((1 - twoModeDelta t) ^ 2)
          ((1 + twoModeDelta t) ^ 2) x * twoModePi x := by
      classical ext x; dsimp only [twoModeRelG, twoModePiecewise]; split_ifs <;> rfl
    rw [hsq]; exact integrableOn_twoMode_mul_pi _ _
  g_cube_integrableOn := fun t _ ↦ by
    rw [relativeDensity_twoModeRho]
    have hmean : meanRelativeDensitySq twoModeOmega twoModePi (twoModeRelG t) = 1 + twoModeD t := by
      rw [meanRelativeDensitySq_def]
      have hsq : (fun y ↦ (twoModeRelG t y) ^ 2 * twoModePi y) =
          fun y ↦ twoModePiecewise ((1 - twoModeDelta t) ^ 2)
            ((1 + twoModeDelta t) ^ 2) y * twoModePi y := by
        classical ext y; dsimp only [twoModeRelG, twoModePiecewise]; split_ifs <;> rfl
      rw [hsq, setIntegral_twoMode_mul_pi, twoModeD_eq_sq_twoModeDelta]; ring
    rw [hmean]
    have hcube : (fun x ↦ (twoModeRelG t x - (1 + twoModeD t)) * (twoModeRelG t x) ^ 2 *
        twoModePi x) =
        fun x ↦ twoModePiecewise
          ((1 - twoModeDelta t - (1 + twoModeD t)) * (1 - twoModeDelta t) ^ 2)
          ((1 + twoModeDelta t - (1 + twoModeD t)) * (1 + twoModeDelta t) ^ 2) x * twoModePi x := by
      classical ext x; dsimp only [twoModeRelG, twoModePiecewise]; split_ifs <;> rfl
    rw [hcube]; exact integrableOn_twoMode_mul_pi _ _
  dirichlet_integrableOn := fun t _ ↦ by
    rw [relativeDensity_twoModeRho]
    refine (integrableOn_const (C := (0 : ℝ)) volume_twoModeOmega_lt_top.ne).congr_fun
      (fun x hx ↦ ?_) measurableSet_twoModeOmega
    have hrel : twoModeRelG t =
        twoModePiecewise (1 - twoModeDelta t) (1 + twoModeDelta t) := rfl
    rw [hrel, eucGrad_twoModePiecewise_eq_zero (1 - twoModeDelta t) (1 + twoModeDelta t) hx,
      norm_zero, sq, mul_zero]; simp
  flux_div_integrableOn := fun t _ ↦ by
    rw [relativeDensity_twoModeRho]
    refine (integrableOn_const (C := (0 : ℝ)) volume_twoModeOmega_lt_top.ne).congr_fun
      (fun x hx ↦ ?_) measurableSet_twoModeOmega
    exact (eucDiv_twoMode_flux_eq_zero (1 - twoModeDelta t) (1 + twoModeDelta t) hx).symm
  gaussGreen_zeroFlux := fun t _ ↦ by
    rw [relativeDensity_twoModeRho]
    have hcongr : ∫ x in twoModeOmega, eucDiv (fun y ↦ (twoModePi y * twoModeRelG t y) •
          eucGrad (twoModeRelG t) y) x ∂volume =
        ∫ _ in twoModeOmega, (0 : ℝ) ∂volume :=
      setIntegral_congr_fun measurableSet_twoModeOmega fun x hx ↦
        eucDiv_twoMode_flux_eq_zero (1 - twoModeDelta t) (1 + twoModeDelta t) hx
    rw [hcongr, setIntegral_const, smul_zero]
  mh_integrable := fun t ht ↦ by
    rw [relativeDensity_twoModeRho, relativeDensity_twoModeRhoHat]
    have heq : (uncurry fun x y ↦ min (twoModeRelGHat t x) (twoModeRelGHat t y) *
          (twoModeRelG t y - twoModeRelG t x) * twoModeRelG t x * twoModePi x * twoModePi y) =
        fun p : Euc1 × Euc1 ↦
          (twoModeGamma t * (twoModeRelG t p.1 * twoModePi p.1)) *
            (twoModeRelG t p.2 * twoModePi p.2) -
          (twoModeGamma t * ((twoModeRelG t p.1) ^ 2 * twoModePi p.1)) * twoModePi p.2 := by
      ext ⟨x, y⟩; dsimp only [uncurry]; rw [twoMode_mh_kernel_eq ht x y]; ring
    rw [heq]
    have hg1 : Integrable (fun x ↦ twoModeRelG t x * twoModePi x) (volume.restrict twoModeOmega) :=
      integrableOn_twoMode_mul_pi (1 - twoModeDelta t) (1 + twoModeDelta t)
    have hg2 : Integrable (fun x ↦ (twoModeRelG t x) ^ 2 * twoModePi x)
        (volume.restrict twoModeOmega) := by
      have hsq : (fun x ↦ (twoModeRelG t x) ^ 2 * twoModePi x) =
          fun x ↦ twoModePiecewise ((1 - twoModeDelta t) ^ 2)
            ((1 + twoModeDelta t) ^ 2) x * twoModePi x := by
        classical ext x; dsimp only [twoModeRelG, twoModePiecewise]; split_ifs <;> rfl
      rw [hsq]; exact integrableOn_twoMode_mul_pi _ _
    have hπ : Integrable twoModePi (volume.restrict twoModeOmega) := integrableOn_twoModePi
    exact ((hg1.const_mul (twoModeGamma t)).mul_prod hg1).sub
      ((hg2.const_mul (twoModeGamma t)).mul_prod hπ)
  mh_inner_integrable := fun t ht x _ ↦ by
    rw [relativeDensity_twoModeRho, relativeDensity_twoModeRhoHat]
    have heq : (fun y ↦ min (twoModeRelGHat t x) (twoModeRelGHat t y) *
          (twoModeRelG t y - twoModeRelG t x) * twoModePi y) =
        fun y ↦ (twoModeGamma t) * (twoModeRelG t y * twoModePi y) -
          (twoModeGamma t * twoModeRelG t x) * twoModePi y := by
      ext y; rw [twoMode_mh_kernel_eq ht x y]; ring
    rw [heq]
    have hg1 : IntegrableOn (fun y ↦ twoModeRelG t y * twoModePi y) twoModeOmega volume :=
      integrableOn_twoMode_mul_pi (1 - twoModeDelta t) (1 + twoModeDelta t)
    exact (hg1.const_mul (twoModeGamma t)).sub
      (integrableOn_twoModePi.const_mul (twoModeGamma t * twoModeRelG t x))
  G_continuousWithinAt_zero := by
    have heq : EqOn (fun s ↦ infDensityRatio twoModeOmega twoModePi (twoModeRho s)) twoModeG
        (Ici 0) := fun s hs ↦ infDensityRatio_twoModeRho hs
    have hcont : Continuous twoModeG :=
      continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))
    exact (hcont.continuousWithinAt).congr (fun s hs ↦ heq hs) (heq le_rfl)
  G_differentiable_pos := fun t ht ↦ by
    have hnhds : (fun s ↦ infDensityRatio twoModeOmega twoModePi (twoModeRho s)) =ᶠ[𝓝 t]
        twoModeG := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact infDensityRatio_twoModeRho hs.le
    have hdiff : DifferentiableAt ℝ twoModeG t :=
      (differentiableAt_const 1).sub
        (((differentiableAt_id.const_mul (-(3 / 2))).exp).const_mul (1 / 4))
    exact hdiff.congr_of_eventuallyEq hnhds
  minimizer := fun _ ↦ 0
  minimizer_mem := fun _ _ ↦ Or.inl (mem_ball_self zero_lt_one)
  minimizer_eq := fun t ht ↦ by
    rw [infDensityRatio_twoModeRho ht.le, relativeDensity_twoModeRho]
    have hx0 : (0 : Euc1) ∈ twoModeBall1 := mem_ball_self zero_lt_one
    simp only [twoModeRelG, twoModePiecewise, hx0, ↓reduceIte, twoModeG]
  minimizer_nhds := fun _ _ ↦ Eventually.of_forall fun _ ↦ Or.inl (mem_ball_self zero_lt_one)
  g_global_ge := fun t ht y _ ↦ by
    rw [infDensityRatio_twoModeRho ht.le, relativeDensity_twoModeRho]
    have hδ := (twoModeDelta_pos t).le
    classical
    dsimp only [twoModeG, twoModeRelG, twoModePiecewise]
    split_ifs <;> linarith

private lemma twoModeBDECSolution_D_eq {t : ℝ} : twoModeBDECSolution.D t = twoModeD t := by
  rw [BDECSolution.D_def]
  change chiSqDivergence twoModeOmega twoModePi (twoModeRho t) = twoModeD t
  rw [chiSqDivergence_eq_meanRelativeDensitySq_sub_one measurableSet_twoModeOmega
    (fun x _ ↦ (twoModePi_pos x).ne'), relativeDensity_twoModeRho, meanRelativeDensitySq_def]
  have hsq : (fun x ↦ (twoModeRelG t x) ^ 2 * twoModePi x) =
      fun x ↦ twoModePiecewise ((1 - twoModeDelta t) ^ 2)
        ((1 + twoModeDelta t) ^ 2) x * twoModePi x := by
    classical ext x; dsimp only [twoModeRelG, twoModePiecewise]; split_ifs <;> rfl
  rw [hsq, setIntegral_twoMode_mul_pi, twoModeD_eq_sq_twoModeDelta]; ring

private lemma twoModeBDECSolution_G_eq {t : ℝ} (ht : 0 ≤ t) :
    twoModeBDECSolution.G t = twoModeG t := by
  rw [BDECSolution.G_def]
  exact infDensityRatio_twoModeRho ht

/-- Non-vacuity witness showing that all hypotheses of `chiSqDivergence_local_exponential_decay` and
`chiSqDivergence_asymptotic_exponential_decay` are jointly satisfied on the genuine non-degenerate
multimodal solution `twoModeBDECSolution : BDECSolution 1`. -/
theorem exists_nontrivial_bdecSolution :
    ∃ S : BDECSolution 1, 0 < S.τ₁ ∧ 0 < S.τ₂ ∧ 0 < S.D 0 ∧ S.Ω_t 0 = S.Ω ∧
      ∀ t ≥ 0, (1 / 2 : ℝ) ≤ infDensityRatio S.Ω S.π (S.ρHat t) := by
  refine ⟨twoModeBDECSolution, zero_lt_one, zero_lt_one, ?_, rfl, fun t ht ↦ ?_⟩
  · rw [twoModeBDECSolution_D_eq]; dsimp only [twoModeD]; positivity
  · change (1 / 2 : ℝ) ≤ infDensityRatio twoModeOmega twoModePi (twoModeRhoHat t)
    rw [infDensityRatio_twoModeRhoHat ht]; exact (twoModeGamma_bounds ht).1

/-- Counterexample refuting the extra factor of $2$ on $\kappa_1$ in Eq. (11) (`\label{eq:The4.1}`,
line 450 of `BDEC.tex`): on `twoModeBDECSolution` with $c = 1/2$, $t_0 = 0$, $t = 1$,
$D_1 + 1 - 1 / Z_0 > (D_0 + 1 - 1 / Z_0) \exp(-2 \kappa_1 (1 - 0) - \kappa_2 e^{-c \tau_2 (1 - 0)}
+ \kappa_2)$. -/
theorem counterexample_theorem1_factor_two_exponent :
    let S := twoModeBDECSolution
    let c : ℝ := 1 / 2
    let t₀ : ℝ := 0
    let t : ℝ := 1
    0 < S.τ₁ ∧ 0 < S.τ₂ ∧ c ∈ Ioo (0 : ℝ) 1 ∧
      (∀ s ≥ t₀, c ≤ infDensityRatio S.Ω S.π (S.ρHat s)) ∧
      (S.D t₀ + 1 - 1 / explorationRate (S.Ω_t t₀) S.π) *
        Real.exp (-2 * bdecKappa1 S.τ₁ S.τ₂ c * (t - t₀) -
          bdecKappa2 S.τ₁ S.τ₂ c (S.G t₀) * Real.exp (-c * S.τ₂ * (t - t₀)) +
          bdecKappa2 S.τ₁ S.τ₂ c (S.G t₀)) <
        S.D t + 1 - 1 / explorationRate (S.Ω_t t₀) S.π := by
  refine ⟨zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, fun s hs ↦ ?_, ?_⟩
  · change (1 / 2 : ℝ) ≤ infDensityRatio twoModeOmega twoModePi (twoModeRhoHat s)
    rw [infDensityRatio_twoModeRhoHat hs]; exact (twoModeGamma_bounds hs).1
  · have hZ₀ : explorationRate (twoModeBDECSolution.Ω_t 0) twoModeBDECSolution.π = 1 :=
      explorationRate_self_eq_one twoModeBDECSolution.π_mass
    rw [hZ₀, div_one, add_sub_cancel_right, add_sub_cancel_right,
      twoModeBDECSolution_D_eq, twoModeBDECSolution_D_eq, twoModeBDECSolution_G_eq le_rfl]
    have hD0 : twoModeD 0 = 1 / 16 := by
      dsimp only [twoModeD]; rw [mul_zero, Real.exp_zero, mul_one]
    have hG0 : twoModeG 0 = 3 / 4 := by
      dsimp only [twoModeG, twoModeDelta]; rw [mul_zero, Real.exp_zero]; norm_num
    have hD1 : twoModeD 1 = (1 / 16) * Real.exp (-3) := by dsimp only [twoModeD]; ring_nf
    rw [hD0, hG0, hD1]
    change (1 / 16 : ℝ) * Real.exp (-2 * bdecKappa1 1 1 (1 / 2) * (1 - 0) -
        bdecKappa2 1 1 (1 / 2) (3 / 4) * Real.exp (-(1 / 2) * 1 * (1 - 0)) +
        bdecKappa2 1 1 (1 / 2) (3 / 4)) < (1 / 16) * Real.exp (-3)
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
    rw [bdecKappa1_def, bdecKappa2_def]
    have hexp_pos : 0 < Real.exp (-(1 / 2) * 1 * (1 - 0)) := Real.exp_pos _
    linarith

end Theorem1Witness

/-! ### 3. Pure Birth–Death ($\tau_1 = 1, \tau_2 = 0$) Solution and Remark 1.4 Counterexample -/

section Remark4Witness

/-- Pure Birth–Death mode-imbalance amplitude $\delta(t) = 3 / \sqrt{9 + 7 e^{2 t}}$. -/
def pureBDDelta (t : ℝ) : ℝ := 3 / Real.sqrt (9 + 7 * Real.exp (2 * t))

/-- Pure Birth–Death $\chi^2$-divergence $D(t) = 9 / (9 + 7 e^{2 t})$. -/
def pureBDD (t : ℝ) : ℝ := 9 / (9 + 7 * Real.exp (2 * t))

/-- Pure Birth–Death minimum density ratio $G(t) = 1 - \delta(t)$. -/
def pureBDG (t : ℝ) : ℝ := 1 - pureBDDelta t

/-- Pure Birth–Death relative density $g_t(x) = 1 - \delta(t)$ on $B_1$ and $1 + \delta(t)$ on
$B_2$. -/
def pureBDRelG (t : ℝ) (x : Euc1) : ℝ :=
  twoModePiecewise (1 - pureBDDelta t) (1 + pureBDDelta t) x

/-- Pure Birth–Death sampler density $\rho_t(x) = g_t(x) \pi(x)$. -/
def pureBDRho (t : ℝ) (x : Euc1) : ℝ := pureBDRelG t x * twoModePi x

private lemma pureBD_denom_pos (t : ℝ) : 0 < 9 + 7 * Real.exp (2 * t) := by positivity

private lemma pureBD_denom_ge_sixteen {t : ℝ} (ht : 0 ≤ t) :
    16 ≤ 9 + 7 * Real.exp (2 * t) := by
  have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  linarith

private lemma pureBDDelta_pos (t : ℝ) : 0 < pureBDDelta t := by
  dsimp only [pureBDDelta]
  exact div_pos three_pos (Real.sqrt_pos.mpr (pureBD_denom_pos t))

private lemma pureBDDelta_le_three_quarters {t : ℝ} (ht : 0 ≤ t) : pureBDDelta t ≤ 3 / 4 := by
  dsimp only [pureBDDelta]
  have h4 : (4 : ℝ) ^ 2 ≤ 9 + 7 * Real.exp (2 * t) := by
    linarith [pureBD_denom_ge_sixteen ht]
  have h16 : (4 : ℝ) ≤ Real.sqrt (9 + 7 * Real.exp (2 * t)) := Real.le_sqrt_of_sq_le h4
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (pureBD_denom_pos t)) (by norm_num)]
  linarith

private lemma pureBDD_eq_sq_pureBDDelta (t : ℝ) : pureBDD t = (pureBDDelta t) ^ 2 := by
  dsimp only [pureBDD, pureBDDelta]
  rw [div_pow, Real.sq_sqrt (pureBD_denom_pos t).le]
  norm_num

private lemma hasDerivAt_pureBDDelta (t : ℝ) :
    HasDerivAt pureBDDelta
      (-pureBDDelta t * (1 - (pureBDDelta t) ^ 2)) t := by
  let u : ℝ → ℝ := fun s ↦ 9 + 7 * Real.exp (2 * s)
  have hu_pos : 0 < u t := pureBD_denom_pos t
  have h1 : HasDerivAt (fun s ↦ 7 * Real.exp (2 * s)) (7 * (Real.exp (2 * t) * 2)) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).exp).const_mul 7
  have hu_der : HasDerivAt u (14 * Real.exp (2 * t)) t := by
    have h2 := (hasDerivAt_const t (9 : ℝ)).add h1
    exact h2.congr_deriv (by ring)
  have hsqrt_der : HasDerivAt (fun s ↦ Real.sqrt (u s))
      ((14 * Real.exp (2 * t)) / (2 * Real.sqrt (u t))) t :=
    hu_der.sqrt hu_pos.ne'
  have hinv_der : HasDerivAt (fun s ↦ (Real.sqrt (u s))⁻¹)
      (-((14 * Real.exp (2 * t)) / (2 * Real.sqrt (u t))) / (Real.sqrt (u t)) ^ 2) t :=
    hsqrt_der.inv (Real.sqrt_pos.mpr hu_pos).ne'
  have hfull : HasDerivAt (fun s ↦ 3 * (Real.sqrt (u s))⁻¹)
      (3 * (-((14 * Real.exp (2 * t)) / (2 * Real.sqrt (u t))) / (Real.sqrt (u t)) ^ 2)) t :=
    hinv_der.const_mul 3
  have hder_pt :
      3 * (-((14 * Real.exp (2 * t)) / (2 * Real.sqrt (u t))) / (Real.sqrt (u t)) ^ 2) =
        -pureBDDelta t * (1 - (pureBDDelta t) ^ 2) := by
    have hsqrt_ne : Real.sqrt (u t) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hsq : (Real.sqrt (u t)) ^ 2 = u t := Real.sq_sqrt hu_pos.le
    rw [← pureBDD_eq_sq_pureBDDelta]
    dsimp only [pureBDD, pureBDDelta]
    have h1_eq : 1 - 9 / u t = (7 * Real.exp (2 * t)) / u t := by
      dsimp only [u]; field_simp [hu_pos.ne']; ring
    change 3 * (-((14 * Real.exp (2 * t)) / (2 * Real.sqrt (u t))) / (Real.sqrt (u t)) ^ 2) =
      -(3 / Real.sqrt (u t)) * (1 - 9 / u t)
    rw [hsq, h1_eq]
    field_simp [hsqrt_ne, hu_pos.ne']
    ring
  have hfun : pureBDDelta = fun s ↦ 3 * (Real.sqrt (u s))⁻¹ := by
    ext s; simp only [pureBDDelta, u, div_eq_mul_inv]
  rw [hfun]
  exact hfull.congr_deriv hder_pt

private lemma relativeDensity_pureBDRho (t : ℝ) :
    relativeDensity twoModePi (pureBDRho t) = pureBDRelG t :=
  relativeDensity_twoModePiecewise (1 - pureBDDelta t) (1 + pureBDDelta t)

private lemma infDensityRatio_pureBDRho {t : ℝ} (ht : 0 ≤ t) :
    infDensityRatio twoModeOmega twoModePi (pureBDRho t) = pureBDG t := by
  have hδ1 := pureBDDelta_pos t
  have hδ2 := pureBDDelta_le_three_quarters ht
  exact infDensityRatio_twoModePiecewise (by linarith) (by linarith)

private lemma bdecDensityRHS_pureBD_eq (t : ℝ) {x : Euc1} (hx : x ∈ twoModeOmega) :
    bdecDensityRHS (fun _ ↦ (0 : ℝ)) twoModePi twoModeOmega twoModeOmega 1 0 (pureBDRho t)
        twoModePi x =
      twoModePi x * (twoModePiecewise (pureBDDelta t * (1 - (pureBDDelta t) ^ 2))
        (-(pureBDDelta t * (1 - (pureBDDelta t) ^ 2))) x) := by
  have hdiv : eucDiv (fun y ↦ pureBDRho t y • eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) y +
      eucGrad (pureBDRho t) y) x = 0 :=
    eucDiv_twoMode_langevinFlux_eq_zero (1 - pureBDDelta t) (1 + pureBDDelta t) hx
  have hmean : meanRelativeDensitySq twoModeOmega twoModePi (pureBDRelG t) = 1 + pureBDD t := by
    rw [meanRelativeDensitySq_def]
    have hsq : (fun y ↦ (pureBDRelG t y) ^ 2 * twoModePi y) =
        fun y ↦ twoModePiecewise ((1 - pureBDDelta t) ^ 2)
          ((1 + pureBDDelta t) ^ 2) y * twoModePi y := by
      classical ext y; dsimp only [pureBDRelG, twoModePiecewise]; split_ifs <;> rfl
    rw [hsq, setIntegral_twoMode_mul_pi, pureBDD_eq_sq_pureBDDelta]; ring
  have hbd : birthDeathRate twoModeOmega twoModePi (pureBDRho t) x =
      pureBDRelG t x - (1 + pureBDD t) := by
    rw [birthDeathRate_apply, ← relativeDensity_apply, relativeDensity_pureBDRho,
      ← meanRelativeDensitySq_relativeDensity_eq measurableSet_twoModeOmega
        (fun y _ ↦ (twoModePi_pos y).ne'),
      relativeDensity_pureBDRho, hmean]
  rw [bdecDensityRHS_apply, hdiv, zero_mul, add_zero, hbd]
  classical
  dsimp only [pureBDRho, pureBDRelG, twoModePiecewise]
  rw [pureBDD_eq_sq_pureBDDelta]
  split_ifs <;> ring

/-- Explicit closed-form pure Birth–Death ($\tau_1 = 1, \tau_2 = 0$) classical solution
`BDECSolution 1` on $B(0, 1) \cup B(3 e_0, 1)$ with $\delta(t) = 3 / \sqrt{9 + 7 e^{2 t}}$,
$D_0 = 9/16$, and $G_0 = 1/4$. -/
def pureBDBDECSolution : BDECSolution 1 where
  Ω := twoModeOmega
  isOpen_Ω := isOpen_twoModeOmega
  V := fun _ ↦ 0
  π := twoModePi
  π_pos := fun x _ ↦ twoModePi_pos x
  π_contDiffAt := fun _ hx ↦ twoModePi_contDiffAt hx
  π_gibbs_grad := fun x hx ↦ by
    have h0 : eucGrad (fun _ : Euc1 ↦ (0 : ℝ)) x = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [inner_eucGrad, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
    rw [eucGrad_twoModePi_eq_zero hx, h0, smul_zero]
  π_integrableOn := integrableOn_twoModePi
  π_mass := setIntegral_twoModePi
  τ₁ := 1
  τ₂ := 0
  τ₁_nonneg := zero_le_one
  τ₂_nonneg := le_rfl
  Ω_t := fun _ ↦ twoModeOmega
  isOpen_Ω_t := fun _ _ ↦ isOpen_twoModeOmega
  Ω_t_subset := fun _ _ ↦ Subset.rfl
  Ω_t_mono := fun _ _ _ _ ↦ Subset.rfl
  explorationRate_pos := fun _ _ ↦ by
    rw [explorationRate_def, setIntegral_twoModePi]; exact zero_lt_one
  ρ := pureBDRho
  ρHat := fun _ ↦ twoModePi
  ρ_zero_outside := fun _ _ _ hx ↦ False.elim (hx.2 hx.1)
  ρ_nonneg := fun t ht x _ ↦ by
    classical
    dsimp only [pureBDRho, pureBDRelG, twoModePiecewise]
    have h1 := (pureBDDelta_pos t).le; have h2 := pureBDDelta_le_three_quarters ht
    have h3 := (twoModePi_pos x).le
    split_ifs <;> exact mul_nonneg (by linarith) h3
  ρ_integrableOn := fun t _ ↦
    integrableOn_twoMode_mul_pi (1 - pureBDDelta t) (1 + pureBDDelta t)
  ρ_mass := fun t _ ↦ by
    change ∫ x in twoModeOmega, pureBDRelG t x * twoModePi x ∂volume = 1
    dsimp only [pureBDRelG]; rw [setIntegral_twoMode_mul_pi]; ring
  ρHat_nonneg := fun _ _ x _ ↦ (twoModePi_pos x).le
  ρ_contDiffAt_space := fun t _ _ hx ↦
    twoModePiecewise_mul_pi_contDiffAt (1 - pureBDDelta t) (1 + pureBDDelta t) hx
  pde_density := fun t _ x hx ↦ by
    rw [bdecDensityRHS_pureBD_eq t hx]
    have hδ := hasDerivAt_pureBDDelta t
    classical
    dsimp only [pureBDRho, pureBDRelG, twoModePiecewise]
    split_ifs
    · have hder := ((hasDerivAt_const t (1 : ℝ)).sub hδ).mul_const (twoModePi x)
      refine hder.hasDerivWithinAt.congr_deriv ?_; ring
    · have hder := ((hasDerivAt_const t (1 : ℝ)).add hδ).mul_const (twoModePi x)
      refine hder.hasDerivWithinAt.congr_deriv ?_; ring
  D_dom_bound := fun _ _ ↦ by
    refine ⟨1, zero_lt_one, fun x ↦ 4 * twoModePi x, integrableOn_twoModePi.const_mul 4, ?_⟩
    intro x hx u hu
    have hu_ge : 0 ≤ u := hu.1
    rw [bdecDensityRHS_pureBD_eq u hx, relativeDensity_pureBDRho]
    have hδ0 : 0 ≤ pureBDDelta u := (pureBDDelta_pos u).le
    have hδq : pureBDDelta u ≤ 3 / 4 := pureBDDelta_le_three_quarters hu_ge
    have hsq_le : (pureBDDelta u) ^ 2 ≤ 1 := by nlinarith
    have hfac0 : 0 ≤ pureBDDelta u * (1 - (pureBDDelta u) ^ 2) :=
      mul_nonneg hδ0 (sub_nonneg.mpr hsq_le)
    have hfac1 : pureBDDelta u * (1 - (pureBDDelta u) ^ 2) ≤ 1 := by nlinarith
    have hπ : 0 ≤ twoModePi x := (twoModePi_pos x).le
    classical
    dsimp only [pureBDRelG, twoModePiecewise]
    split_ifs
    · have hnonneg : 0 ≤ 2 * (1 - pureBDDelta u) *
          (twoModePi x * (pureBDDelta u * (1 - (pureBDDelta u) ^ 2))) :=
        mul_nonneg (mul_nonneg zero_le_two (by linarith)) (mul_nonneg hπ hfac0)
      rw [Real.norm_of_nonneg hnonneg]
      have h1 : (1 - pureBDDelta u) * (pureBDDelta u * (1 - (pureBDDelta u) ^ 2)) ≤ 1 := by
        nlinarith
      nlinarith
    · have hnonpos : 2 * (1 + pureBDDelta u) *
          (twoModePi x * -(pureBDDelta u * (1 - (pureBDDelta u) ^ 2))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos hπ (neg_nonpos.mpr hfac0))
      rw [Real.norm_of_nonpos hnonpos]
      have h1 : (1 + pureBDDelta u) * (pureBDDelta u * (1 - (pureBDDelta u) ^ 2)) ≤ 2 := by
        nlinarith
      nlinarith
  g_sq_integrableOn := fun t _ ↦ by
    rw [relativeDensity_pureBDRho]
    have hsq : (fun x ↦ (pureBDRelG t x) ^ 2 * twoModePi x) =
        fun x ↦ twoModePiecewise ((1 - pureBDDelta t) ^ 2)
          ((1 + pureBDDelta t) ^ 2) x * twoModePi x := by
      classical ext x; dsimp only [pureBDRelG, twoModePiecewise]; split_ifs <;> rfl
    rw [hsq]; exact integrableOn_twoMode_mul_pi _ _
  g_cube_integrableOn := fun t _ ↦ by
    rw [relativeDensity_pureBDRho]
    have hmean : meanRelativeDensitySq twoModeOmega twoModePi (pureBDRelG t) = 1 + pureBDD t := by
      rw [meanRelativeDensitySq_def]
      have hsq : (fun y ↦ (pureBDRelG t y) ^ 2 * twoModePi y) =
          fun y ↦ twoModePiecewise ((1 - pureBDDelta t) ^ 2)
            ((1 + pureBDDelta t) ^ 2) y * twoModePi y := by
        classical ext y; dsimp only [pureBDRelG, twoModePiecewise]; split_ifs <;> rfl
      rw [hsq, setIntegral_twoMode_mul_pi, pureBDD_eq_sq_pureBDDelta]; ring
    rw [hmean]
    have hcube : (fun x ↦ (pureBDRelG t x - (1 + pureBDD t)) * (pureBDRelG t x) ^ 2 *
        twoModePi x) =
        fun x ↦ twoModePiecewise ((1 - pureBDDelta t - (1 + pureBDD t)) * (1 - pureBDDelta t) ^ 2)
          ((1 + pureBDDelta t - (1 + pureBDD t)) * (1 + pureBDDelta t) ^ 2) x * twoModePi x := by
      classical ext x; dsimp only [pureBDRelG, twoModePiecewise]; split_ifs <;> rfl
    rw [hcube]; exact integrableOn_twoMode_mul_pi _ _
  dirichlet_integrableOn := fun t _ ↦ by
    rw [relativeDensity_pureBDRho]
    refine (integrableOn_const (C := (0 : ℝ)) volume_twoModeOmega_lt_top.ne).congr_fun
      (fun x hx ↦ ?_) measurableSet_twoModeOmega
    have hrel : pureBDRelG t =
        twoModePiecewise (1 - pureBDDelta t) (1 + pureBDDelta t) := rfl
    rw [hrel, eucGrad_twoModePiecewise_eq_zero (1 - pureBDDelta t) (1 + pureBDDelta t) hx,
      norm_zero, sq, mul_zero]; simp
  flux_div_integrableOn := fun t _ ↦ by
    rw [relativeDensity_pureBDRho]
    refine (integrableOn_const (C := (0 : ℝ)) volume_twoModeOmega_lt_top.ne).congr_fun
      (fun x hx ↦ ?_) measurableSet_twoModeOmega
    exact (eucDiv_twoMode_flux_eq_zero (1 - pureBDDelta t) (1 + pureBDDelta t) hx).symm
  gaussGreen_zeroFlux := fun t _ ↦ by
    rw [relativeDensity_pureBDRho]
    have hcongr : ∫ x in twoModeOmega, eucDiv (fun y ↦ (twoModePi y * pureBDRelG t y) •
          eucGrad (pureBDRelG t) y) x ∂volume =
        ∫ _ in twoModeOmega, (0 : ℝ) ∂volume :=
      setIntegral_congr_fun measurableSet_twoModeOmega fun x hx ↦
        eucDiv_twoMode_flux_eq_zero (1 - pureBDDelta t) (1 + pureBDDelta t) hx
    rw [hcongr, setIntegral_const, smul_zero]
  mh_integrable := fun t _ ↦ by
    rw [relativeDensity_pureBDRho]
    have hhat : relativeDensity twoModePi twoModePi = fun _ ↦ 1 := by
      ext x; rw [relativeDensity_self (twoModePi_pos x).ne']
    rw [hhat]
    have heq : (uncurry fun x y ↦ min (1 : ℝ) 1 * (pureBDRelG t y - pureBDRelG t x) *
          pureBDRelG t x * twoModePi x * twoModePi y) =
        fun p : Euc1 × Euc1 ↦
          (pureBDRelG t p.1 * twoModePi p.1) * (pureBDRelG t p.2 * twoModePi p.2) -
          ((pureBDRelG t p.1) ^ 2 * twoModePi p.1) * twoModePi p.2 := by
      ext ⟨x, y⟩; dsimp only [uncurry]; rw [min_self]; ring
    rw [heq]
    have hg1 : Integrable (fun x ↦ pureBDRelG t x * twoModePi x) (volume.restrict twoModeOmega) :=
      integrableOn_twoMode_mul_pi (1 - pureBDDelta t) (1 + pureBDDelta t)
    have hg2 : Integrable (fun x ↦ (pureBDRelG t x) ^ 2 * twoModePi x)
        (volume.restrict twoModeOmega) := by
      have hsq : (fun x ↦ (pureBDRelG t x) ^ 2 * twoModePi x) =
          fun x ↦ twoModePiecewise ((1 - pureBDDelta t) ^ 2)
            ((1 + pureBDDelta t) ^ 2) x * twoModePi x := by
        classical ext x; dsimp only [pureBDRelG, twoModePiecewise]; split_ifs <;> rfl
      rw [hsq]; exact integrableOn_twoMode_mul_pi _ _
    have hπ : Integrable twoModePi (volume.restrict twoModeOmega) := integrableOn_twoModePi
    exact (hg1.mul_prod hg1).sub (hg2.mul_prod hπ)
  mh_inner_integrable := fun t _ x _ ↦ by
    rw [relativeDensity_pureBDRho]
    have hhat : relativeDensity twoModePi twoModePi = fun _ ↦ 1 := by
      ext y; rw [relativeDensity_self (twoModePi_pos y).ne']
    rw [hhat]
    have heq : (fun y ↦ min (1 : ℝ) 1 * (pureBDRelG t y - pureBDRelG t x) * twoModePi y) =
        fun y ↦ pureBDRelG t y * twoModePi y - pureBDRelG t x * twoModePi y := by
      ext y; rw [min_self]; ring
    rw [heq]
    have hg1 : IntegrableOn (fun y ↦ pureBDRelG t y * twoModePi y) twoModeOmega volume :=
      integrableOn_twoMode_mul_pi (1 - pureBDDelta t) (1 + pureBDDelta t)
    exact hg1.sub (integrableOn_twoModePi.const_mul (pureBDRelG t x))
  G_continuousWithinAt_zero := by
    have heq : EqOn (fun s ↦ infDensityRatio twoModeOmega twoModePi (pureBDRho s)) pureBDG
        (Ici 0) := fun s hs ↦ infDensityRatio_pureBDRho hs
    have hcont : Continuous pureBDG := by
      refine continuous_const.sub (continuous_const.div ?_ fun s ↦
        (Real.sqrt_pos.mpr (pureBD_denom_pos s)).ne')
      exact Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
    exact (hcont.continuousWithinAt).congr (fun s hs ↦ heq hs) (heq le_rfl)
  G_differentiable_pos := fun t ht ↦ by
    have hnhds : (fun s ↦ infDensityRatio twoModeOmega twoModePi (pureBDRho s)) =ᶠ[𝓝 t]
        pureBDG := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact infDensityRatio_pureBDRho hs.le
    have hdiff : DifferentiableAt ℝ pureBDG t :=
      (differentiableAt_const 1).sub (hasDerivAt_pureBDDelta t).differentiableAt
    exact hdiff.congr_of_eventuallyEq hnhds
  minimizer := fun _ ↦ 0
  minimizer_mem := fun _ _ ↦ Or.inl (mem_ball_self zero_lt_one)
  minimizer_eq := fun t ht ↦ by
    rw [infDensityRatio_pureBDRho ht.le, relativeDensity_pureBDRho]
    have hx0 : (0 : Euc1) ∈ twoModeBall1 := mem_ball_self zero_lt_one
    simp only [pureBDRelG, twoModePiecewise, hx0, ↓reduceIte, pureBDG]
  minimizer_nhds := fun _ _ ↦ Eventually.of_forall fun _ ↦ Or.inl (mem_ball_self zero_lt_one)
  g_global_ge := fun _ _ _ _ ↦ by simp only [zero_mul, le_rfl]

private lemma pureBDBDECSolution_D_eq {t : ℝ} : pureBDBDECSolution.D t = pureBDD t := by
  rw [BDECSolution.D_def]
  change chiSqDivergence twoModeOmega twoModePi (pureBDRho t) = pureBDD t
  rw [chiSqDivergence_eq_meanRelativeDensitySq_sub_one measurableSet_twoModeOmega
    (fun x _ ↦ (twoModePi_pos x).ne'), relativeDensity_pureBDRho, meanRelativeDensitySq_def]
  have hsq : (fun x ↦ (pureBDRelG t x) ^ 2 * twoModePi x) =
      fun x ↦ twoModePiecewise ((1 - pureBDDelta t) ^ 2)
        ((1 + pureBDDelta t) ^ 2) x * twoModePi x := by
    classical ext x; dsimp only [pureBDRelG, twoModePiecewise]; split_ifs <;> rfl
  rw [hsq, setIntegral_twoMode_mul_pi, pureBDD_eq_sq_pureBDDelta]; ring

/-- Counterexample refuting the printed Remark 1.4 bound
$D_t + 1 - 1 / Z_{t_0} \le (D_{t_0} + 1 - 1 / Z_{t_0}) \exp(-2 \tau_1 (t - t_0))$
(`BDEC.tex`, line 598), where the factor $G_{t_0}$ is missing from the exponent:
on `pureBDBDECSolution` ($\tau_1 = 1$, $\tau_2 = 0$, $G_0 = 1/4$, $D_0 = 9/16$, $Z_0 = 1$),
at $t_0 = 0$ and $t = 1$, $D_1 = \frac{9}{9 + 7 e^2} > \frac{9}{16} e^{-2}$. -/
theorem counterexample_remark4_tau2_eq_zero :
    let S := pureBDBDECSolution
    let t₀ : ℝ := 0
    let t : ℝ := 1
    0 < S.τ₁ ∧ S.τ₂ = 0 ∧ 0 < S.G t₀ ∧ S.G t₀ < 1 ∧
      (S.D t₀ + 1 - 1 / explorationRate (S.Ω_t t₀) S.π) *
        Real.exp (-2 * S.τ₁ * (t - t₀)) <
      S.D t + 1 - 1 / explorationRate (S.Ω_t t₀) S.π := by
  refine ⟨zero_lt_one, rfl, ?_, ?_, ?_⟩
  · rw [BDECSolution.G_def]
    change 0 < infDensityRatio twoModeOmega twoModePi (pureBDRho 0)
    rw [infDensityRatio_pureBDRho le_rfl]
    dsimp only [pureBDG, pureBDDelta]
    rw [mul_zero, Real.exp_zero, mul_one, show (9 + 7 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [BDECSolution.G_def]
    change infDensityRatio twoModeOmega twoModePi (pureBDRho 0) < 1
    rw [infDensityRatio_pureBDRho le_rfl]
    dsimp only [pureBDG, pureBDDelta]
    rw [mul_zero, Real.exp_zero, mul_one, show (9 + 7 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · have hZ₀ : explorationRate (pureBDBDECSolution.Ω_t 0) pureBDBDECSolution.π = 1 :=
      explorationRate_self_eq_one pureBDBDECSolution.π_mass
    rw [hZ₀, div_one, add_sub_cancel_right, add_sub_cancel_right,
      pureBDBDECSolution_D_eq, pureBDBDECSolution_D_eq]
    have hD0 : pureBDD 0 = 9 / 16 := by
      dsimp only [pureBDD]; rw [mul_zero, Real.exp_zero]; norm_num
    have hD1 : pureBDD 1 = 9 / (9 + 7 * Real.exp 2) := by dsimp only [pureBDD]; simp
    rw [hD0, hD1]
    change (9 / 16 : ℝ) * Real.exp (-2 * 1 * (1 - 0)) < 9 / (9 + 7 * Real.exp 2)
    have hden_pos : 0 < 9 + 7 * Real.exp 2 := by positivity
    have hexp_eq : Real.exp (-2 * 1 * (1 - 0)) = (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_eq, lt_div_iff₀ hden_pos]
    have he2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    calc (9 / 16 : ℝ) * (Real.exp 2)⁻¹ * (9 + 7 * Real.exp 2)
        = (9 / 16) * (9 * (Real.exp 2)⁻¹ + 7) := by
            rw [mul_assoc]; congr 1; field_simp [hpos.ne']
      _ < (9 / 16) * (9 * 1 + 7) := by
            have hinv : (Real.exp 2)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr he2)
            linarith
      _ = 9 := by norm_num

end Remark4Witness

end Papers.arxiv_2305_05529
