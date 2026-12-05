module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Design of the Impulsive Goodwin's Oscillator: A Case Study",
   arXiv:2305.11136 (v1), https://arxiv.org/abs/2305.11136, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.368. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2305_11136.Stability

/-!
# IGO Design Procedure, Hill Function Parameter Inversion, and Bifurcation Analysis

This module formalizes Section III-D (the 7-step design algorithm for the Impulsive Goodwin's
Oscillator), Section IV (Hill modulation functions $\Phi(z)$ and $F(z)$, range bounds, exact
derivatives, the trace stability bound $|\mathrm{tr} Q'(X)| < 1$, quadratic parameter
inversion for $(h_\Phi, h_F)$ via $(\eta_\Phi, \theta_\Phi)$ and $(\eta_F, \theta_F)$, the repaired
slope-feasibility inequality for $p_F$ together with a counterexample to the printed inequality
direction in eq. (13), and the Section IV numerical design case study), and
Section V (coupled Hill bifurcation analysis with $h_\Phi = h_F = h$, proportional slopes
$\Phi'(z) = -(k_2/k_4) F'(z)$, closed-form threshold curve $h(a_3)$, multiplier radius $r_0$,
Lyapunov exponent $\Lambda = \ln r_0$, and convergence time $\tau = 1 / |\Lambda|$) of Medvedev,
Proskurnikov, and Zhusubaliyev (`arXiv:2305.11136v1`).

## Main declarations

- `Papers.arxiv_2305_11136.designAlgorithm_soundness`:
  **Section III-D (`\label{sec.algorithm}`, Steps 1–7)**: soundness of the 7-step IGO design
  procedure.
- `Papers.arxiv_2305_11136.hillPhi`, `Papers.arxiv_2305_11136.hillF`,
  `Papers.arxiv_2305_11136.hillPhi_mem_Ioo`, `Papers.arxiv_2305_11136.hillF_mem_Ioo`,
  `Papers.arxiv_2305_11136.hasDerivAt_hillPhi`, `Papers.arxiv_2305_11136.hasDerivAt_hillF`,
  `Papers.arxiv_2305_11136.hillPhi_strictMonoOn`, `Papers.arxiv_2305_11136.hillF_strictAntiOn`:
  **Section IV (eq. (11), lines 567–581)**: Hill modulation functions, range
  bounds, derivatives, and strict monotonicity on $(0, \infty)$.
- `Papers.arxiv_2305_11136.isSchurStable_of_abs_trace_lt_one_of_det_eq_zero`:
  **Section IV (eq. (12), lines 593–600)**: trace stability reduction.
- `Papers.arxiv_2305_11136.thetaPhi`, `Papers.arxiv_2305_11136.etaPhiRoot1`,
  `Papers.arxiv_2305_11136.etaPhiRoot2`, `Papers.arxiv_2305_11136.hFromEta`,
  `Papers.arxiv_2305_11136.hillPhiDeriv_eq_iff_quadratic`,
  `Papers.arxiv_2305_11136.etaPhiRoot_pos_and_hillPhiDeriv_eq`:
  **Section IV (eq. (13), lines 617–636)**: quadratic parameter inversion for
  $h_\Phi$ under $p_\Phi > 4 z_0 \Phi'_0 / k_2 > 0$.
- `Papers.arxiv_2305_11136.thetaF`, `Papers.arxiv_2305_11136.etaFRoot1`,
  `Papers.arxiv_2305_11136.etaFRoot2`,
  `Papers.arxiv_2305_11136.hillFDeriv_eq_iff_quadratic`,
  `Papers.arxiv_2305_11136.etaFRoot_pos_and_hillFDeriv_eq_of_p_gt`,
  `Papers.arxiv_2305_11136.no_real_etaF_of_printed_eq_p_F`,
  `Papers.arxiv_2305_11136.counterexample_printed_eq_p_F_paper_parameters`:
  **Section IV (eq. (14), lines 638–661)**: quadratic parameter inversion for
  $h_F$ under repaired $p_F > -4 z_0 F'_0 / k_4 > 0$ and counterexample to printed
  $0 < p_F < -4 z_0 F'_0 / k_4$.
- `Papers.arxiv_2305_11136.hillPhiDeriv_eq_neg_div_mul_hillFDeriv`,
  `Papers.arxiv_2305_11136.coupledHill_interpolation_iff`,
  `Papers.arxiv_2305_11136.lyapunovExponent`, `Papers.arxiv_2305_11136.convergenceTime`,
  `Papers.arxiv_2305_11136.rpow_convergenceTime_eq_exp_neg_one`:
  **Section V (`\label{sec.bifur}`, lines 773–865)**: coupled Hill bifurcation equations and
  convergence time $\tau = 1 / |\ln r_0|$.
-/

@[expose] public section

namespace Papers.arxiv_2305_11136

open Matrix NormedSpace

/-! ### Section III-D: Soundness of the 7-Step IGO Design Procedure -/

/-- **Section III-D (`\label{sec.algorithm}`, Steps 1–7, lines 540–550)**:
Given desired 1-cycle characteristics $\lambda > 0$ and $T > 0$ (Step 1), pairwise distinct plant
parameters $a_1, a_2, a_3 > 0$ and gains $g_1, g_2 > 0$ (Step 2), let
$X = \mathrm{fixedPointVec}(a_1, a_2, a_3, g_1, g_2, T, \lambda)$ and $z_0 = C X$ (Step 3).
If modulation functions $\Phi, F : \mathbb{R} \to \mathbb{R}$ are differentiable at $z_0$ with
derivatives $\Phi', F'$ (Step 4), satisfy the three Schur stability inequalities of Lemma 1 for
$Q'(X)$ (Steps 5–6), and satisfy $\Phi(z_0) = T$ and $F(z_0) = \lambda$ (Step 7), then $X > 0$
entrywise, $Q(X) = X$, and $X$ is discrete-time locally asymptotically stable under $Q$. -/
theorem designAlgorithm_soundness
    {a₁ a₂ a₃ g₁ g₂ T lam Φ' F' : ℝ} {Φ F : ℝ → ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (hlam : 0 < lam)
    (hΦ_deriv : HasDerivAt Φ Φ' (outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)))
    (hF_deriv : HasDerivAt F F' (outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)))
    (hSchur1 :
      |(impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
        (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)).det| < 1)
    (hSchur2 :
      |(impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
        (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)).trace +
        (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
          (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)).det| <
        1 + principalMinorSumM
          (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
            (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)))
    (hSchur3 :
      |(impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
        (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)).trace *
        (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
          (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)).det -
        principalMinorSumM
          (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
            (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam))| <
        1 - (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F'
          (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)).det ^ 2)
    (hΦ_val : Φ (outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)) = T)
    (hF_val : F (outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam)) = lam) :
    let X := fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam
    (0 < X 0 ∧ 0 < X 1 ∧ 0 < X 2) ∧
    impulseMap a₁ a₂ a₃ g₁ g₂ Φ F X = X ∧
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (impulseMap a₁ a₂ a₃ g₁ g₂ Φ F) X := by
  intro X
  have hpos : 0 < X 0 ∧ 0 < X 1 ∧ 0 < X 2 :=
    fixedPointVec_pos h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ hT hlam
  have hfp : impulseMap a₁ a₂ a₃ g₁ g₂ Φ F X = X := by
    have hfixed := ((fixedPointVec_eq_iff lam X h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hT).2).mpr rfl
    rw [impulseMap_def, hΦ_val, hF_val]
    exact hfixed.symm
  have hSchur :
      (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ (Φ (outputCoord X)) Φ' F' X).IsSchurStable := by
    rw [hΦ_val, isSchurStable_iff_fgl]
    exact ⟨hSchur1, hSchur2, hSchur3⟩
  have hstab :
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (impulseMap a₁ a₂ a₃ g₁ g₂ Φ F) X :=
    isDiscreteLocallyAsymptoticallyStable_impulseMap_of_isSchurStable
      h₁₂ h₁₃ h₂₃ hfp hΦ_deriv hF_deriv hSchur
  exact ⟨hpos, hfp, hstab⟩

/-! ### Section IV: Hill Modulation Functions $\Phi(z)$ and $F(z)$ -/

/-- The Hill frequency-modulation function
$\Phi(z) = k_1 + k_2 \frac{(z / h_\Phi)^{p_\Phi}}{1 + (z / h_\Phi)^{p_\Phi}}$
(eq. (11), line 568). -/
noncomputable def hillPhi (k₁ k₂ h p z : ℝ) : ℝ :=
  k₁ + k₂ * ((z / h) ^ p / (1 + (z / h) ^ p))

theorem hillPhi_def (k₁ k₂ h p z : ℝ) :
    hillPhi k₁ k₂ h p z = k₁ + k₂ * ((z / h) ^ p / (1 + (z / h) ^ p)) := rfl

/-- The Hill amplitude-modulation function
$F(z) = k_3 + \frac{k_4}{1 + (z / h_F)^{p_F}}$ (eq. (11), line 569). -/
noncomputable def hillF (k₃ k₄ h p z : ℝ) : ℝ :=
  k₃ + k₄ / (1 + (z / h) ^ p)

theorem hillF_def (k₃ k₄ h p z : ℝ) :
    hillF k₃ k₄ h p z = k₃ + k₄ / (1 + (z / h) ^ p) := rfl

/-- **Range bounds for $\Phi(z)$ (Section IV, line 573)**:
for $k_2 > 0, h > 0, z > 0$, we have $k_1 < \Phi(z) < k_1 + k_2$. -/
theorem hillPhi_mem_Ioo {k₁ k₂ h p z : ℝ} (hk₂ : 0 < k₂) (hh : 0 < h) (hz : 0 < z) :
    k₁ < hillPhi k₁ k₂ h p z ∧ hillPhi k₁ k₂ h p z < k₁ + k₂ := by
  have heta : 0 < (z / h) ^ p := Real.rpow_pos_of_pos (div_pos hz hh) p
  have hden : 0 < 1 + (z / h) ^ p := by linarith
  have hfrac_pos : 0 < (z / h) ^ p / (1 + (z / h) ^ p) := div_pos heta hden
  have hfrac_lt : (z / h) ^ p / (1 + (z / h) ^ p) < 1 := (div_lt_one hden).mpr (by linarith)
  dsimp [hillPhi]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Range bounds for $F(z)$ (Section IV, line 573)**:
for $k_4 > 0, h > 0, z > 0$, we have $k_3 < F(z) < k_3 + k_4$. -/
theorem hillF_mem_Ioo {k₃ k₄ h p z : ℝ} (hk₄ : 0 < k₄) (hh : 0 < h) (hz : 0 < z) :
    k₃ < hillF k₃ k₄ h p z ∧ hillF k₃ k₄ h p z < k₃ + k₄ := by
  have heta : 0 < (z / h) ^ p := Real.rpow_pos_of_pos (div_pos hz hh) p
  have hden : 1 < 1 + (z / h) ^ p := by linarith
  have hdiv_pos : 0 < k₄ / (1 + (z / h) ^ p) := div_pos hk₄ (by linarith)
  have hdiv_lt : k₄ / (1 + (z / h) ^ p) < k₄ := div_lt_self hk₄ hden
  dsimp [hillF]
  exact ⟨by linarith, by linarith⟩

/-- The derivative formula for the Hill function $\Phi(z)$ (Section IV, line 579):
$\Phi'(z) = \frac{k_2 p_\Phi z^{p_\Phi - 1} h_\Phi^{-p_\Phi}}{(1 + (z / h_\Phi)^{p_\Phi})^2}$. -/
noncomputable def hillPhiDeriv (k₂ h p z : ℝ) : ℝ :=
  k₂ * p * z ^ (p - 1) * h ^ (-p) / (1 + (z / h) ^ p) ^ 2

theorem hillPhiDeriv_def (k₂ h p z : ℝ) :
    hillPhiDeriv k₂ h p z = k₂ * p * z ^ (p - 1) * h ^ (-p) / (1 + (z / h) ^ p) ^ 2 := rfl

/-- The derivative formula for the Hill function $F(z)$ (Section IV, line 580):
$F'(z) = -\frac{k_4 p_F z^{p_F - 1} h_F^{-p_F}}{(1 + (z / h_F)^{p_F})^2}$. -/
noncomputable def hillFDeriv (k₄ h p z : ℝ) : ℝ :=
  -(k₄ * p * z ^ (p - 1) * h ^ (-p) / (1 + (z / h) ^ p) ^ 2)

theorem hillFDeriv_def (k₄ h p z : ℝ) :
    hillFDeriv k₄ h p z = -(k₄ * p * z ^ (p - 1) * h ^ (-p) / (1 + (z / h) ^ p) ^ 2) := rfl

/-- Algebraic rewrite of $z^{p - 1} h^{-p}$ as $(z / h)^p / z$ for $z > 0, h > 0$. -/
theorem rpow_sub_one_mul_neg_rpow {z h : ℝ} (p : ℝ) (hz : 0 < z) (hh : 0 < h) :
    z ^ (p - 1) * h ^ (-p) = (z / h) ^ p / z := by
  rw [Real.div_rpow hz.le hh.le, Real.rpow_sub hz, Real.rpow_one, Real.rpow_neg hh.le]
  field_simp

/-- Equivalent expression of $\Phi'(z)$ in terms of $\eta_\Phi = (z / h_\Phi)^{p_\Phi}$:
$\Phi'(z) = \frac{k_2 p_\Phi (z / h_\Phi)^{p_\Phi}}{z (1 + (z / h_\Phi)^{p_\Phi})^2}$. -/
theorem hillPhiDeriv_eq_eta (k₂ : ℝ) {h p z : ℝ} (hh : 0 < h) (hz : 0 < z) :
    hillPhiDeriv k₂ h p z =
      k₂ * p * (z / h) ^ p / (z * (1 + (z / h) ^ p) ^ 2) := by
  dsimp [hillPhiDeriv]
  have hpow := rpow_sub_one_mul_neg_rpow p hz hh
  calc k₂ * p * z ^ (p - 1) * h ^ (-p) / (1 + (z / h) ^ p) ^ 2
      = k₂ * p * (z ^ (p - 1) * h ^ (-p)) / (1 + (z / h) ^ p) ^ 2 := by ring
    _ = k₂ * p * ((z / h) ^ p / z) / (1 + (z / h) ^ p) ^ 2 := by rw [hpow]
    _ = k₂ * p * (z / h) ^ p / (z * (1 + (z / h) ^ p) ^ 2) := by
        rw [← mul_div_assoc, div_div]

/-- Equivalent expression of $F'(z)$ in terms of $\eta_F = (z / h_F)^{p_F}$:
$$F'(z) = -\frac{k_4 p_F (z / h_F)^{p_F}}{z (1 + (z / h_F)^{p_F})^2}.$$ -/
theorem hillFDeriv_eq_eta (k₄ : ℝ) {h p z : ℝ} (hh : 0 < h) (hz : 0 < z) :
    hillFDeriv k₄ h p z =
      -(k₄ * p * (z / h) ^ p / (z * (1 + (z / h) ^ p) ^ 2)) := by
  dsimp [hillFDeriv]
  congr 1
  exact hillPhiDeriv_eq_eta k₄ hh hz

/-- Exact derivative of $z \mapsto (z / h)^p$ for $z > 0, h > 0$. -/
private lemma hasDerivAt_div_rpow {h p z : ℝ} (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ (x / h) ^ p) (p * z ^ (p - 1) * h ^ (-p)) z := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / h) (1 / h) z := by
    simpa using (hasDerivAt_id z).div_const h
  have hrpow := hdiv.rpow_const (p := p) (Or.inl (div_pos hz hh).ne')
  refine hrpow.congr_deriv ?_
  rw [Real.div_rpow hz.le hh.le, Real.rpow_neg hh.le,
    show p - 1 = p + (-1 : ℝ) by ring, Real.rpow_add hh, Real.rpow_neg_one]
  field_simp

/-- **Exact differentiation of $\Phi(z)$ (Section IV, line 579)**:
for $h > 0$ and $z > 0$, $\Phi(z) = \mathrm{hillPhi}(k_1, k_2, h, p, z)$ has derivative
$\Phi'(z) = \mathrm{hillPhiDeriv}(k_2, h, p, z)$. -/
theorem hasDerivAt_hillPhi (k₁ k₂ : ℝ) {h p z : ℝ} (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (hillPhi k₁ k₂ h p) (hillPhiDeriv k₂ h p z) z := by
  have heta : 0 < (z / h) ^ p := Real.rpow_pos_of_pos (div_pos hz hh) p
  have hden_ne : 1 + (z / h) ^ p ≠ 0 := by linarith
  have hu : HasDerivAt (fun x : ℝ ↦ (x / h) ^ p) (p * z ^ (p - 1) * h ^ (-p)) z :=
    hasDerivAt_div_rpow hh hz
  have h1u : HasDerivAt (fun x : ℝ ↦ 1 + (x / h) ^ p) (p * z ^ (p - 1) * h ^ (-p)) z := by
    simpa using hu.const_add 1
  have hquot := hu.div h1u hden_ne
  have hmul := (hquot.const_mul k₂).const_add k₁
  exact hmul.congr_deriv (by dsimp [hillPhiDeriv]; ring)

/-- **Exact differentiation of $F(z)$ (Section IV, line 580)**:
for $h > 0$ and $z > 0$, $F(z) = \mathrm{hillF}(k_3, k_4, h, p, z)$ has derivative
$F'(z) = \mathrm{hillFDeriv}(k_4, h, p, z)$. -/
theorem hasDerivAt_hillF (k₃ k₄ : ℝ) {h p z : ℝ} (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (hillF k₃ k₄ h p) (hillFDeriv k₄ h p z) z := by
  have heta : 0 < (z / h) ^ p := Real.rpow_pos_of_pos (div_pos hz hh) p
  have hden_ne : 1 + (z / h) ^ p ≠ 0 := by linarith
  have hu : HasDerivAt (fun x : ℝ ↦ (x / h) ^ p) (p * z ^ (p - 1) * h ^ (-p)) z :=
    hasDerivAt_div_rpow hh hz
  have h1u : HasDerivAt (fun x : ℝ ↦ 1 + (x / h) ^ p) (p * z ^ (p - 1) * h ^ (-p)) z := by
    simpa using hu.const_add 1
  have hquot := (hasDerivAt_const z k₄).div h1u hden_ne
  have hadd := hquot.const_add k₃
  exact hadd.congr_deriv (by dsimp [hillFDeriv]; ring)

/-- Strict positivity of $\Phi'(z)$ for $k_2, h, p, z > 0$ (Section IV, line 579). -/
theorem hillPhiDeriv_pos {k₂ h p z : ℝ}
    (hk₂ : 0 < k₂) (hh : 0 < h) (hp : 0 < p) (hz : 0 < z) :
    0 < hillPhiDeriv k₂ h p z := by
  rw [hillPhiDeriv_eq_eta k₂ hh hz]
  have heta : 0 < (z / h) ^ p := Real.rpow_pos_of_pos (div_pos hz hh) p
  positivity

/-- Strict negativity of $F'(z)$ for $k_4, h, p, z > 0$ (Section IV, line 580). -/
theorem hillFDeriv_neg {k₄ h p z : ℝ}
    (hk₄ : 0 < k₄) (hh : 0 < h) (hp : 0 < p) (hz : 0 < z) :
    hillFDeriv k₄ h p z < 0 := by
  rw [hillFDeriv_eq_eta k₄ hh hz]
  have heta : 0 < (z / h) ^ p := Real.rpow_pos_of_pos (div_pos hz hh) p
  have hpos : 0 < k₄ * p * (z / h) ^ p / (z * (1 + (z / h) ^ p) ^ 2) := by positivity
  linarith

/-- Strict increase of $\Phi(z)$ on $(0, \infty)$ for $k_2, h, p > 0$. -/
theorem hillPhi_strictMonoOn (k₁ : ℝ) {k₂ h p : ℝ}
    (hk₂ : 0 < k₂) (hh : 0 < h) (hp : 0 < p) :
    StrictMonoOn (hillPhi k₁ k₂ h p) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  have hdiv : x / h < y / h := div_lt_div_of_pos_right hxy hh
  have hrpow : (x / h) ^ p < (y / h) ^ p :=
    Real.rpow_lt_rpow (div_pos hx_pos hh).le hdiv hp
  have hu_pos : 0 < (x / h) ^ p := Real.rpow_pos_of_pos (div_pos hx_pos hh) p
  have hv_pos : 0 < (y / h) ^ p := Real.rpow_pos_of_pos (div_pos hy_pos hh) p
  have hfrac : (x / h) ^ p / (1 + (x / h) ^ p) < (y / h) ^ p / (1 + (y / h) ^ p) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  dsimp [hillPhi]
  nlinarith

/-- Strict decrease of $F(z)$ on $(0, \infty)$ for $k_4, h, p > 0$. -/
theorem hillF_strictAntiOn (k₃ : ℝ) {k₄ h p : ℝ}
    (hk₄ : 0 < k₄) (hh : 0 < h) (hp : 0 < p) :
    StrictAntiOn (hillF k₃ k₄ h p) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  have hdiv : x / h < y / h := div_lt_div_of_pos_right hxy hh
  have hrpow : (x / h) ^ p < (y / h) ^ p :=
    Real.rpow_lt_rpow (div_pos hx_pos hh).le hdiv hp
  have hu_pos : 0 < (x / h) ^ p := Real.rpow_pos_of_pos (div_pos hx_pos hh) p
  have hfrac : k₄ / (1 + (y / h) ^ p) < k₄ / (1 + (x / h) ^ p) :=
    div_lt_div_of_pos_left hk₄ (by linarith) (by linarith)
  dsimp [hillF]
  linarith

/-! ### Section IV: Sufficient Trace Bound for Schur Stability -/

/-- **Section IV, sufficient trace bound (`\label{eq:bound}`, lines 591–600)**:
when $\det A = 0$ and $0 \le M(A) < 1$, a $3 \times 3$ matrix $A$ is Schur stable if
$|\mathrm{tr} A| < 1$. -/
theorem isSchurStable_of_abs_trace_lt_one_of_det_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : A.det = 0) (hM_nonneg : 0 ≤ principalMinorSumM A)
    (hM_lt : principalMinorSumM A < 1) (htr : |A.trace| < 1) :
    A.IsSchurStable := by
  rw [isSchurStable_iff_fgl, hdet]
  simp only [abs_zero, zero_lt_one, add_zero, mul_zero, zero_sub, abs_neg, sq, sub_zero,
    true_and]
  exact ⟨lt_of_lt_of_le htr (by linarith), abs_lt.mpr ⟨by linarith, hM_lt⟩⟩

/-! ### Section IV: Quadratic Parameter Inversion for $\Phi$ -/

/-- The dimensionless slope ratio $\theta_\Phi = \frac{k_2 p_\Phi}{2 z_0 \Phi'_0}$
(Section IV, line 619). -/
noncomputable def thetaPhi (k₂ p z₀ Φ' : ℝ) : ℝ := k₂ * p / (2 * z₀ * Φ')

theorem thetaPhi_def (k₂ p z₀ Φ' : ℝ) : thetaPhi k₂ p z₀ Φ' = k₂ * p / (2 * z₀ * Φ') := rfl

/-- The larger quadratic root
$\eta_{\Phi, 1} = \theta_\Phi - 1 + \sqrt{\theta_\Phi(\theta_\Phi - 2)}$ (Section IV, line 627). -/
noncomputable def etaPhiRoot1 (θ : ℝ) : ℝ := θ - 1 + Real.sqrt (θ * (θ - 2))

/-- The smaller quadratic root
$\eta_{\Phi, 2} = \theta_\Phi - 1 - \sqrt{\theta_\Phi(\theta_\Phi - 2)}$ (Section IV, line 627). -/
noncomputable def etaPhiRoot2 (θ : ℝ) : ℝ := θ - 1 - Real.sqrt (θ * (θ - 2))

/-- Recovery of the Hill half-activation threshold $h = z_0 / \eta^{1/p}$ from $\eta = (z_0 / h)^p$
(Section IV, line 635). -/
noncomputable def hFromEta (z₀ p η : ℝ) : ℝ := z₀ / η ^ (1 / p)

theorem hFromEta_def (z₀ p η : ℝ) : hFromEta z₀ p η = z₀ / η ^ (1 / p) := rfl

/-- For $z_0 > 0, \eta > 0$, and $p \neq 0$, $h = \mathrm{hFromEta}(z_0, p, \eta) > 0$
satisfies $(z_0 / h)^p = \eta$. -/
theorem div_hFromEta_rpow {z₀ p η : ℝ} (hz₀ : 0 < z₀) (hη : 0 < η) (hp : p ≠ 0) :
    0 < hFromEta z₀ p η ∧ (z₀ / hFromEta z₀ p η) ^ p = η := by
  refine ⟨div_pos hz₀ (Real.rpow_pos_of_pos hη (1 / p)), ?_⟩
  dsimp [hFromEta]
  rw [div_div_cancel₀ hz₀.ne', ← Real.rpow_mul hη.le, one_div_mul_cancel hp, Real.rpow_one]

/-- **Quadratic equation characterization for $\Phi'(z_0)$ (Section IV, lines 619–623)**:
for $h > 0, z_0 > 0$, and $\Phi'_0 \neq 0$, with $\eta_\Phi = (z_0 / h)^p$ and
$\theta_\Phi = \frac{k_2 p}{2 z_0 \Phi'_0}$,
$\Phi'(z_0) = \Phi'_0 \iff \eta_\Phi^2 + 2(1 - \theta_\Phi) \eta_\Phi + 1 = 0$. -/
theorem hillPhiDeriv_eq_iff_quadratic {k₂ h p z₀ Φ' : ℝ}
    (hh : 0 < h) (hz₀ : 0 < z₀) (hΦ' : Φ' ≠ 0) :
    hillPhiDeriv k₂ h p z₀ = Φ' ↔
      ((z₀ / h) ^ p) ^ 2 + 2 * (1 - thetaPhi k₂ p z₀ Φ') * (z₀ / h) ^ p + 1 = 0 := by
  rw [hillPhiDeriv_eq_eta k₂ hh hz₀]
  let η := (z₀ / h) ^ p
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hz₀ hh) p
  have hden_ne : z₀ * (1 + η) ^ 2 ≠ 0 := mul_ne_zero hz₀.ne' (pow_ne_zero 2 (by linarith))
  have h2zΦ : 2 * z₀ * Φ' ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hz₀.ne') hΦ'
  rw [div_eq_iff hden_ne]
  dsimp [thetaPhi]
  constructor
  · intro h1
    apply mul_left_cancel₀ h2zΦ
    calc 2 * z₀ * Φ' * (η ^ 2 + 2 * (1 - k₂ * p / (2 * z₀ * Φ')) * η + 1)
        = 2 * (Φ' * (z₀ * (1 + η) ^ 2) - (2 * z₀ * Φ') * (k₂ * p / (2 * z₀ * Φ')) * η) := by ring
      _ = 2 * (Φ' * (z₀ * (1 + η) ^ 2) - k₂ * p * η) := by rw [mul_div_cancel₀ _ h2zΦ]
      _ = 0 := by rw [← h1]; ring
      _ = 2 * z₀ * Φ' * 0 := by ring
  · intro h2
    have h3 : 2 * z₀ * Φ' * (η ^ 2 + 2 * (1 - k₂ * p / (2 * z₀ * Φ')) * η + 1) = 0 := by
      rw [h2, mul_zero]
    have h4 : 2 * (Φ' * (z₀ * (1 + η) ^ 2) - k₂ * p * η) = 0 := by
      calc 2 * (Φ' * (z₀ * (1 + η) ^ 2) - k₂ * p * η)
          = 2 * (Φ' * (z₀ * (1 + η) ^ 2) - (2 * z₀ * Φ') * (k₂ * p / (2 * z₀ * Φ')) * η) := by
            rw [mul_div_cancel₀ _ h2zΦ]
        _ = 2 * z₀ * Φ' * (η ^ 2 + 2 * (1 - k₂ * p / (2 * z₀ * Φ')) * η + 1) := by ring
        _ = 0 := h3
    linarith

/-- **Quadratic roots and positivity for $\eta_{\Phi, 1, 2}$ under eq. (13) (`\label{eq:p_Phi}`,
lines 623–636)**:
if $k_2 > 0, z_0 > 0, \Phi'_0 > 0$, and $p_\Phi > \frac{4 z_0 \Phi'_0}{k_2}$, then
$\theta_\Phi > 2$, both roots $\eta_{\Phi, 1}$ and $\eta_{\Phi, 2}$ are strictly positive and
satisfy $\eta^2 + 2(1 - \theta_\Phi)\eta + 1 = 0$, and both thresholds
$h_{\Phi, i} = z_0 / \eta_{\Phi, i}^{1 / p_\Phi} > 0$ achieve $\Phi'(z_0) = \Phi'_0$. -/
theorem etaPhiRoot_pos_and_hillPhiDeriv_eq {k₂ p z₀ Φ' : ℝ}
    (hk₂ : 0 < k₂) (hz₀ : 0 < z₀) (hΦ' : 0 < Φ') (hp : 4 * z₀ * Φ' / k₂ < p) :
    let θ := thetaPhi k₂ p z₀ Φ'
    2 < θ ∧ 0 < etaPhiRoot1 θ ∧ 0 < etaPhiRoot2 θ ∧
    etaPhiRoot1 θ * etaPhiRoot2 θ = 1 ∧
    hillPhiDeriv k₂ (hFromEta z₀ p (etaPhiRoot1 θ)) p z₀ = Φ' ∧
    hillPhiDeriv k₂ (hFromEta z₀ p (etaPhiRoot2 θ)) p z₀ = Φ' := by
  intro θ
  have hp_pos : 0 < p := lt_trans (by positivity) hp
  have hθ_gt : 2 < θ := by
    dsimp [θ, thetaPhi]
    rw [lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hk₂).mp hp]
  have hdisc_pos : 0 < θ * (θ - 2) := mul_pos (by linarith) (by linarith)
  have hsq : Real.sqrt (θ * (θ - 2)) ^ 2 = θ * (θ - 2) := Real.sq_sqrt hdisc_pos.le
  have hprod : etaPhiRoot1 θ * etaPhiRoot2 θ = 1 := by
    dsimp [etaPhiRoot1, etaPhiRoot2]
    calc (θ - 1 + Real.sqrt (θ * (θ - 2))) * (θ - 1 - Real.sqrt (θ * (θ - 2)))
        = (θ - 1) ^ 2 - Real.sqrt (θ * (θ - 2)) ^ 2 := by ring
      _ = (θ - 1) ^ 2 - θ * (θ - 2) := by rw [hsq]
      _ = 1 := by ring
  have h1_pos : 0 < etaPhiRoot1 θ := by
    dsimp [etaPhiRoot1]; linarith [Real.sqrt_nonneg (θ * (θ - 2))]
  have h2_pos : 0 < etaPhiRoot2 θ := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos h1_pos.le hle]
  have hquad1 : (etaPhiRoot1 θ) ^ 2 + 2 * (1 - θ) * etaPhiRoot1 θ + 1 = 0 := by
    dsimp [etaPhiRoot1]
    calc (θ - 1 + Real.sqrt (θ * (θ - 2))) ^ 2 +
          2 * (1 - θ) * (θ - 1 + Real.sqrt (θ * (θ - 2))) + 1
        = Real.sqrt (θ * (θ - 2)) ^ 2 - (θ ^ 2 - 2 * θ) := by ring
      _ = θ * (θ - 2) - (θ ^ 2 - 2 * θ) := by rw [hsq]
      _ = 0 := by ring
  have hquad2 : (etaPhiRoot2 θ) ^ 2 + 2 * (1 - θ) * etaPhiRoot2 θ + 1 = 0 := by
    dsimp [etaPhiRoot2]
    calc (θ - 1 - Real.sqrt (θ * (θ - 2))) ^ 2 +
          2 * (1 - θ) * (θ - 1 - Real.sqrt (θ * (θ - 2))) + 1
        = Real.sqrt (θ * (θ - 2)) ^ 2 - (θ ^ 2 - 2 * θ) := by ring
      _ = θ * (θ - 2) - (θ ^ 2 - 2 * θ) := by rw [hsq]
      _ = 0 := by ring
  obtain ⟨hh1_pos, heta1⟩ := div_hFromEta_rpow hz₀ h1_pos hp_pos.ne'
  obtain ⟨hh2_pos, heta2⟩ := div_hFromEta_rpow hz₀ h2_pos hp_pos.ne'
  have hderiv1 : hillPhiDeriv k₂ (hFromEta z₀ p (etaPhiRoot1 θ)) p z₀ = Φ' := by
    rwa [hillPhiDeriv_eq_iff_quadratic hh1_pos hz₀ hΦ'.ne', heta1]
  have hderiv2 : hillPhiDeriv k₂ (hFromEta z₀ p (etaPhiRoot2 θ)) p z₀ = Φ' := by
    rwa [hillPhiDeriv_eq_iff_quadratic hh2_pos hz₀ hΦ'.ne', heta2]
  exact ⟨hθ_gt, h1_pos, h2_pos, hprod, hderiv1, hderiv2⟩

/-! ### Section IV: Quadratic Parameter Inversion for $F$ and Erratum on Eq. (13) -/

/-- The dimensionless slope ratio $\theta_F = \frac{k_4 p_F}{2 z_0 F'_0}$
(Section IV, line 640). -/
noncomputable def thetaF (k₄ p z₀ F' : ℝ) : ℝ := k₄ * p / (2 * z₀ * F')

theorem thetaF_def (k₄ p z₀ F' : ℝ) : thetaF k₄ p z₀ F' = k₄ * p / (2 * z₀ * F') := rfl

/-- The larger quadratic root $\eta_{F, 1} = -(\theta_F + 1) + \sqrt{\theta_F(\theta_F + 2)}$
(Section IV, line 648). -/
noncomputable def etaFRoot1 (θ : ℝ) : ℝ := -(θ + 1) + Real.sqrt (θ * (θ + 2))

/-- The smaller quadratic root $\eta_{F, 2} = -(\theta_F + 1) - \sqrt{\theta_F(\theta_F + 2)}$
(Section IV, line 648). -/
noncomputable def etaFRoot2 (θ : ℝ) : ℝ := -(θ + 1) - Real.sqrt (θ * (θ + 2))

/-- **Quadratic equation characterization for $F'(z_0)$ (Section IV, lines 640–644)**:
for $h > 0, z_0 > 0$, and $F'_0 \neq 0$, with $\eta_F = (z_0 / h)^p$ and
$\theta_F = \frac{k_4 p}{2 z_0 F'_0}$,
$F'(z_0) = F'_0 \iff \eta_F^2 + 2(1 + \theta_F) \eta_F + 1 = 0$. -/
theorem hillFDeriv_eq_iff_quadratic {k₄ h p z₀ F' : ℝ}
    (hh : 0 < h) (hz₀ : 0 < z₀) (hF' : F' ≠ 0) :
    hillFDeriv k₄ h p z₀ = F' ↔
      ((z₀ / h) ^ p) ^ 2 + 2 * (1 + thetaF k₄ p z₀ F') * (z₀ / h) ^ p + 1 = 0 := by
  rw [hillFDeriv_eq_eta k₄ hh hz₀]
  let η := (z₀ / h) ^ p
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hz₀ hh) p
  have hden_ne : z₀ * (1 + η) ^ 2 ≠ 0 := mul_ne_zero hz₀.ne' (pow_ne_zero 2 (by linarith))
  have h2zF : 2 * z₀ * F' ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hz₀.ne') hF'
  rw [neg_eq_iff_eq_neg, div_eq_iff hden_ne]
  dsimp [thetaF]
  constructor
  · intro h1
    apply mul_left_cancel₀ h2zF
    calc 2 * z₀ * F' * (η ^ 2 + 2 * (1 + k₄ * p / (2 * z₀ * F')) * η + 1)
        = 2 * (F' * (z₀ * (1 + η) ^ 2) + (2 * z₀ * F') * (k₄ * p / (2 * z₀ * F')) * η) := by ring
      _ = 2 * (F' * (z₀ * (1 + η) ^ 2) + k₄ * p * η) := by rw [mul_div_cancel₀ _ h2zF]
      _ = 0 := by linarith
      _ = 2 * z₀ * F' * 0 := by ring
  · intro h2
    have h3 : 2 * z₀ * F' * (η ^ 2 + 2 * (1 + k₄ * p / (2 * z₀ * F')) * η + 1) = 0 := by
      rw [h2, mul_zero]
    have h4 : 2 * (F' * (z₀ * (1 + η) ^ 2) + k₄ * p * η) = 0 := by
      calc 2 * (F' * (z₀ * (1 + η) ^ 2) + k₄ * p * η)
          = 2 * (F' * (z₀ * (1 + η) ^ 2) + (2 * z₀ * F') * (k₄ * p / (2 * z₀ * F')) * η) := by
            rw [mul_div_cancel₀ _ h2zF]
        _ = 2 * z₀ * F' * (η ^ 2 + 2 * (1 + k₄ * p / (2 * z₀ * F')) * η + 1) := by ring
        _ = 0 := h3
    linarith

/-- **Repaired slope-feasibility equivalences for $p_F$ (Section IV, lines 651–660; see
`README.md#formalization-notes`)**:
because $F'_0 < 0$ while $k_4, z_0 > 0$, multiplying $\theta_F < -2$ (and $\theta_F + 1 < 0$) by
$2 z_0 F'_0 / k_4 < 0$ reverses the inequality direction:
1. $\theta_F < -2 \iff p_F > -\frac{4 z_0 F'_0}{k_4}$, and
2. $\theta_F + 1 < 0 \iff p_F > -\frac{2 z_0 F'_0}{k_4}$. -/
theorem thetaF_lt_neg_two_iff_p_gt {k₄ p z₀ F' : ℝ}
    (hk₄ : 0 < k₄) (hz₀ : 0 < z₀) (hF' : F' < 0) :
    (thetaF k₄ p z₀ F' < -2 ↔ -(4 * z₀ * F') / k₄ < p) ∧
    (thetaF k₄ p z₀ F' + 1 < 0 ↔ -(2 * z₀ * F') / k₄ < p) := by
  have h2zF_neg : 2 * z₀ * F' < 0 := mul_neg_of_pos_of_neg (by positivity) hF'
  dsimp [thetaF]
  constructor
  · rw [div_lt_iff_of_neg h2zF_neg, div_lt_iff₀ hk₄]
    constructor <;> intro h <;> linarith
  · have hsub : k₄ * p / (2 * z₀ * F') + 1 < 0 ↔ k₄ * p / (2 * z₀ * F') < -1 :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hsub, div_lt_iff_of_neg h2zF_neg, div_lt_iff₀ hk₄]
    constructor <;> intro h <;> linarith

/-- **Repaired quadratic parameter inversion for $F$ (Section IV, lines 638–654; see
`README.md#formalization-notes`)**:
for $k_4 > 0, z_0 > 0, F'_0 < 0$, under the repaired inequality
$p_F > -\frac{4 z_0 F'_0}{k_4} > 0$, we have $\theta_F < -2$, both roots $\eta_{F, 1}$ and
$\eta_{F, 2}$ are strictly positive with $\eta_{F, 1} \eta_{F, 2} = 1$, and both thresholds
$h_{F, i} = z_0 / \eta_{F, i}^{1 / p_F} > 0$ satisfy $F'(z_0) = F'_0$. -/
theorem etaFRoot_pos_and_hillFDeriv_eq_of_p_gt {k₄ p z₀ F' : ℝ}
    (hk₄ : 0 < k₄) (hz₀ : 0 < z₀) (hF' : F' < 0) (hp : -(4 * z₀ * F') / k₄ < p) :
    let θ := thetaF k₄ p z₀ F'
    θ < -2 ∧ 0 < etaFRoot1 θ ∧ 0 < etaFRoot2 θ ∧
    etaFRoot1 θ * etaFRoot2 θ = 1 ∧
    hillFDeriv k₄ (hFromEta z₀ p (etaFRoot1 θ)) p z₀ = F' ∧
    hillFDeriv k₄ (hFromEta z₀ p (etaFRoot2 θ)) p z₀ = F' := by
  intro θ
  have hthresh_pos : 0 < -(4 * z₀ * F') / k₄ :=
    div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hF')) hk₄
  have hp_pos : 0 < p := lt_trans hthresh_pos hp
  have hθ_lt : θ < -2 := ((thetaF_lt_neg_two_iff_p_gt hk₄ hz₀ hF').1).mpr hp
  have hdisc_pos : 0 < θ * (θ + 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hsq : Real.sqrt (θ * (θ + 2)) ^ 2 = θ * (θ + 2) := Real.sq_sqrt hdisc_pos.le
  have hprod : etaFRoot1 θ * etaFRoot2 θ = 1 := by
    dsimp [etaFRoot1, etaFRoot2]
    calc (-(θ + 1) + Real.sqrt (θ * (θ + 2))) * (-(θ + 1) - Real.sqrt (θ * (θ + 2)))
        = (-(θ + 1)) ^ 2 - Real.sqrt (θ * (θ + 2)) ^ 2 := by ring
      _ = (-(θ + 1)) ^ 2 - θ * (θ + 2) := by rw [hsq]
      _ = 1 := by ring
  have h1_pos : 0 < etaFRoot1 θ := by
    dsimp [etaFRoot1]; linarith [Real.sqrt_nonneg (θ * (θ + 2))]
  have h2_pos : 0 < etaFRoot2 θ := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos h1_pos.le hle]
  have hquad1 : (etaFRoot1 θ) ^ 2 + 2 * (1 + θ) * etaFRoot1 θ + 1 = 0 := by
    dsimp [etaFRoot1]
    calc (-(θ + 1) + Real.sqrt (θ * (θ + 2))) ^ 2 +
          2 * (1 + θ) * (-(θ + 1) + Real.sqrt (θ * (θ + 2))) + 1
        = Real.sqrt (θ * (θ + 2)) ^ 2 - (θ ^ 2 + 2 * θ) := by ring
      _ = θ * (θ + 2) - (θ ^ 2 + 2 * θ) := by rw [hsq]
      _ = 0 := by ring
  have hquad2 : (etaFRoot2 θ) ^ 2 + 2 * (1 + θ) * etaFRoot2 θ + 1 = 0 := by
    dsimp [etaFRoot2]
    calc (-(θ + 1) - Real.sqrt (θ * (θ + 2))) ^ 2 +
          2 * (1 + θ) * (-(θ + 1) - Real.sqrt (θ * (θ + 2))) + 1
        = Real.sqrt (θ * (θ + 2)) ^ 2 - (θ ^ 2 + 2 * θ) := by ring
      _ = θ * (θ + 2) - (θ ^ 2 + 2 * θ) := by rw [hsq]
      _ = 0 := by ring
  obtain ⟨hh1_pos, heta1⟩ := div_hFromEta_rpow hz₀ h1_pos hp_pos.ne'
  obtain ⟨hh2_pos, heta2⟩ := div_hFromEta_rpow hz₀ h2_pos hp_pos.ne'
  have hderiv1 : hillFDeriv k₄ (hFromEta z₀ p (etaFRoot1 θ)) p z₀ = F' := by
    rwa [hillFDeriv_eq_iff_quadratic hh1_pos hz₀ hF'.ne, heta1]
  have hderiv2 : hillFDeriv k₄ (hFromEta z₀ p (etaFRoot2 θ)) p z₀ = F' := by
    rwa [hillFDeriv_eq_iff_quadratic hh2_pos hz₀ hF'.ne, heta2]
  exact ⟨hθ_lt, h1_pos, h2_pos, hprod, hderiv1, hderiv2⟩

/-- **Disproof / Impossibility Theorem for the printed inequality direction in eq. (13)
(`\label{eq:p_F}`, line 652 of `arXiv:2305.11136v1`; see `README.md#formalization-notes`)**:
whenever $k_4 > 0, z_0 > 0, F'_0 < 0$ and $p_F$ satisfies the printed inequality
$0 < p_F < -\frac{4 z_0 F'_0}{k_4}$, we have $-2 < \theta_F < 0$, so the quadratic discriminant
$\theta_F(\theta_F + 2) < 0$ is strictly negative, $\eta^2 + 2(1 + \theta_F)\eta + 1 > 0$ for
every $\eta \in \mathbb{R}$, and no threshold $h_F > 0$ can satisfy $F'(z_0) = F'_0$. -/
theorem no_real_etaF_of_printed_eq_p_F {k₄ p z₀ F' : ℝ}
    (hk₄ : 0 < k₄) (hz₀ : 0 < z₀) (hF' : F' < 0)
    (hp_pos : 0 < p) (hp_lt : p < -(4 * z₀ * F') / k₄) :
    let θ := thetaF k₄ p z₀ F'
    (-2 < θ ∧ θ < 0) ∧ θ * (θ + 2) < 0 ∧
    (∀ η : ℝ, 0 < η ^ 2 + 2 * (1 + θ) * η + 1) ∧
    (∀ h : ℝ, 0 < h → hillFDeriv k₄ h p z₀ ≠ F') := by
  intro θ
  have h2zF_neg : 2 * z₀ * F' < 0 := mul_neg_of_pos_of_neg (by positivity) hF'
  have hθ_neg : θ < 0 := div_neg_of_pos_of_neg (mul_pos hk₄ hp_pos) h2zF_neg
  have hθ_gt : -2 < θ := by
    dsimp [θ, thetaF]
    rw [lt_div_iff_of_neg h2zF_neg]
    linarith [(lt_div_iff₀ hk₄).mp hp_lt]
  have hdisc_neg : θ * (θ + 2) < 0 := mul_neg_of_neg_of_pos hθ_neg (by linarith)
  have hquad_pos (η : ℝ) : 0 < η ^ 2 + 2 * (1 + θ) * η + 1 := by
    have hsq : 0 ≤ (η + (1 + θ)) ^ 2 := sq_nonneg _
    have hid_eq : η ^ 2 + 2 * (1 + θ) * η + 1 = (η + (1 + θ)) ^ 2 - θ * (θ + 2) := by ring
    linarith
  have hno_h (h : ℝ) (hh : 0 < h) : hillFDeriv k₄ h p z₀ ≠ F' := by
    intro heq
    linarith [(hillFDeriv_eq_iff_quadratic hh hz₀ hF'.ne).mp heq, hquad_pos ((z₀ / h) ^ p)]
  exact ⟨⟨hθ_gt, hθ_neg⟩, hdisc_neg, hquad_pos, hno_h⟩

/-- **Concrete paper-parameter counterexample to printed eq. (13) (`\label{eq:p_F}`, lines 651–662
of `arXiv:2305.11136v1`; see `README.md#formalization-notes`)**:
For the paper's Section IV parameters $k_4 = 2.0$, $z_0 = 6.8330$, $F'_0 = -0.1143$:
1. The threshold is $-\frac{4 z_0 F'_0}{k_4} = \frac{15620238}{10000000} = 1.5620238$.
2. The exponent $p_F = 1$ satisfies the printed inequality $0 < p_F < -\frac{4 z_0 F'_0}{k_4}$,
   yet no $h_F > 0$ satisfies $\mathrm{hillFDeriv}(k_4, h_F, 1, z_0) = F'_0$.
3. The paper's own chosen exponent $p_F = 2$ (line 662) violates the printed inequality
   $p_F < -\frac{4 z_0 F'_0}{k_4}$ and instead satisfies the repaired inequality
   $p_F > -\frac{4 z_0 F'_0}{k_4} > 0$. -/
theorem counterexample_printed_eq_p_F_paper_parameters :
    let k₄ : ℝ := 2;
    let z₀ : ℝ := 6833 / 1000;
    let F' : ℝ := -1143 / 10000;
    -(4 * z₀ * F') / k₄ = 15620238 / 10000000 ∧
    (0 < (1 : ℝ) ∧ (1 : ℝ) < -(4 * z₀ * F') / k₄ ∧
      ∀ h : ℝ, 0 < h → hillFDeriv k₄ h 1 z₀ ≠ F') ∧
    (-(4 * z₀ * F') / k₄ < (2 : ℝ) ∧
      ∃ h : ℝ, 0 < h ∧ hillFDeriv k₄ h 2 z₀ = F') := by
  dsimp only
  have hk₄ : (0 : ℝ) < 2 := by norm_num
  have hz₀ : (0 : ℝ) < 6833 / 1000 := by norm_num
  have hF' : (-1143 / 10000 : ℝ) < 0 := by norm_num
  have hthresh :
      -(4 * (6833 / 1000 : ℝ) * (-1143 / 10000)) / 2 = 15620238 / 10000000 := by norm_num
  have hp1_lt : (1 : ℝ) < -(4 * (6833 / 1000 : ℝ) * (-1143 / 10000)) / 2 := by norm_num
  have hp2_gt : -(4 * (6833 / 1000 : ℝ) * (-1143 / 10000)) / 2 < (2 : ℝ) := by norm_num
  have hno1 := (no_real_etaF_of_printed_eq_p_F hk₄ hz₀ hF' zero_lt_one hp1_lt).2.2.2
  have hex2 : ∃ h : ℝ, 0 < h ∧ hillFDeriv 2 h 2 (6833 / 1000) = -1143 / 10000 := by
    obtain ⟨_, h1_pos, _, _, hderiv1, _⟩ :=
      etaFRoot_pos_and_hillFDeriv_eq_of_p_gt hk₄ hz₀ hF' hp2_gt
    refine ⟨hFromEta (6833 / 1000) 2 (etaFRoot1 (thetaF 2 2 (6833 / 1000) (-1143 / 10000))),
      (div_hFromEta_rpow hz₀ h1_pos two_ne_zero).1, hderiv1⟩
  exact ⟨hthresh, ⟨zero_lt_one, hp1_lt, hno1⟩, ⟨hp2_gt, hex2⟩⟩

/-- **Step 7 offset calibration for $\Phi$ and $F$ (Section III-D Step 7 & Section IV,
lines 549 & 662–665)**:
choosing $k_1 = T - k_2 \frac{(z_0 / h_\Phi)^{p_\Phi}}{1 + (z_0 / h_\Phi)^{p_\Phi}}$ and
$k_3 = \lambda - \frac{k_4}{1 + (z_0 / h_F)^{p_F}}$ achieves $\Phi(z_0) = T$ and
$F(z_0) = \lambda$ without altering $\Phi'(z_0)$ or $F'(z_0)$. -/
theorem hillPhi_and_hillF_offset_calibration (T lam k₂ k₄ hΦ pΦ hF pF z₀ : ℝ) :
    let k₁ := T - k₂ * ((z₀ / hΦ) ^ pΦ / (1 + (z₀ / hΦ) ^ pΦ))
    let k₃ := lam - k₄ / (1 + (z₀ / hF) ^ pF)
    hillPhi k₁ k₂ hΦ pΦ z₀ = T ∧ hillF k₃ k₄ hF pF z₀ = lam := by
  dsimp [hillPhi, hillF]
  exact ⟨by ring, by ring⟩

/-! ### Section V: Coupled Hill Bifurcation Analysis and Convergence Time $\tau$ -/

/-- **Proportional slope identity for coupled Hill functions (Section V, Fig. 4 caption
`\label{f75}`, line 861)**:
when $h_\Phi = h_F = h$ and $p_\Phi = p_F = p$ with $k_4 \neq 0$,
$\Phi'(z) = -\frac{k_2}{k_4} F'(z)$ for all $z \in \mathbb{R}$. -/
theorem hillPhiDeriv_eq_neg_div_mul_hillFDeriv (k₂ : ℝ) {k₄ : ℝ} (h p z : ℝ) (hk₄ : k₄ ≠ 0) :
    hillPhiDeriv k₂ h p z = -(k₂ / k₄) * hillFDeriv k₄ h p z := by
  dsimp [hillPhiDeriv, hillFDeriv]
  field_simp

/-- **Coupled Hill complementarity identity (Section V, lines 773–778)**:
when $h_\Phi = h_F = h$ and $p_\Phi = p_F = p$, for every $z > 0$ and $h > 0$ (with
$k_2 \neq 0, k_4 \neq 0$), $\frac{\Phi(z) - k_1}{k_2} + \frac{F(z) - k_3}{k_4} = 1$. -/
theorem coupledHill_normalized_sum_eq_one (k₁ : ℝ) {k₂ : ℝ} (k₃ : ℝ) {k₄ h p z : ℝ}
    (hk₂ : k₂ ≠ 0) (hk₄ : k₄ ≠ 0) (hh : 0 < h) (hz : 0 < z) :
    (hillPhi k₁ k₂ h p z - k₁) / k₂ + (hillF k₃ k₄ h p z - k₃) / k₄ = 1 := by
  have heta : 0 < (z / h) ^ p := Real.rpow_pos_of_pos (div_pos hz hh) p
  have hden : 1 + (z / h) ^ p ≠ 0 := by linarith
  dsimp [hillPhi, hillF]
  field_simp
  ring

/-- **Closed-form bifurcation threshold $h(a_3)$ (Section V, lines 773–793)**:
for $z_0 > 0, p \neq 0, k_2 > 0, k_4 > 0$, under the coupled Hill parameterization
$h_\Phi = h_F = h > 0$ and $p_\Phi = p_F = p$, if $k_1 < T < k_1 + k_2$ and
$\frac{T - k_1}{k_2} + \frac{\lambda - k_3}{k_4} = 1$, then setting
$\eta = \frac{T - k_1}{k_1 + k_2 - T} > 0$ and $h = \frac{z_0}{\eta^{1/p}} > 0$
simultaneously satisfies $\Phi(z_0) = T$ and $F(z_0) = \lambda$, with derivatives
$\Phi'(z_0) = \frac{(T - k_1)(k_1 + k_2 - T) p}{k_2 z_0}$ and
$F'(z_0) = -\frac{(\lambda - k_3)(k_3 + k_4 - \lambda) p}{k_4 z_0}$. -/
theorem coupledHill_interpolation_iff {k₁ k₂ k₃ k₄ T lam p z₀ : ℝ}
    (hk₂ : 0 < k₂) (hk₄ : 0 < k₄) (hz₀ : 0 < z₀) (hp : p ≠ 0)
    (hT_gt : k₁ < T) (hT_lt : T < k₁ + k₂)
    (hcompat : (T - k₁) / k₂ + (lam - k₃) / k₄ = 1) :
    let η := (T - k₁) / (k₁ + k₂ - T)
    let h := hFromEta z₀ p η
    0 < h ∧ hillPhi k₁ k₂ h p z₀ = T ∧ hillF k₃ k₄ h p z₀ = lam ∧
    hillPhiDeriv k₂ h p z₀ = (T - k₁) * (k₁ + k₂ - T) * p / (k₂ * z₀) ∧
    hillFDeriv k₄ h p z₀ = -((lam - k₃) * (k₃ + k₄ - lam) * p / (k₄ * z₀)) := by
  intro η h
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hT_gt) (sub_pos.mpr hT_lt)
  obtain ⟨hh_pos, heta_eq⟩ := div_hFromEta_rpow hz₀ hη_pos hp
  have h1η : 1 + η = k₂ / (k₁ + k₂ - T) := by dsimp [η]; field_simp; ring
  have hPhi : hillPhi k₁ k₂ h p z₀ = T := by
    dsimp [hillPhi, η] at heta_eq h1η ⊢; rw [heta_eq, h1η]; field_simp; ring
  have hlam_rel : lam - k₃ = k₄ * (k₁ + k₂ - T) / k₂ := by
    have h1 : (lam - k₃) / k₄ = 1 - (T - k₁) / k₂ := by linarith
    have h2 : (lam - k₃) / k₄ = (k₁ + k₂ - T) / k₂ := by rw [h1]; field_simp; ring
    rw [div_eq_iff hk₄.ne'] at h2; rw [h2]; ring
  have hF : hillF k₃ k₄ h p z₀ = lam := by
    dsimp [hillF]; rw [heta_eq, h1η, show lam = k₃ + k₄ * (k₁ + k₂ - T) / k₂ by linarith]
    field_simp
  have hPhi_deriv : hillPhiDeriv k₂ h p z₀ = (T - k₁) * (k₁ + k₂ - T) * p / (k₂ * z₀) := by
    rw [hillPhiDeriv_eq_eta k₂ hh_pos hz₀, heta_eq, h1η]; dsimp [η]; field_simp
  have hF_deriv : hillFDeriv k₄ h p z₀ = -((lam - k₃) * (k₃ + k₄ - lam) * p / (k₄ * z₀)) := by
    have h3 : k₃ + k₄ - lam = k₄ * (T - k₁) / k₂ := by
      rw [show k₃ + k₄ - lam = k₄ - (lam - k₃) by ring, hlam_rel]; field_simp; ring
    rw [hillFDeriv_eq_eta k₄ hh_pos hz₀, heta_eq, h1η, hlam_rel, h3]; dsimp [η]; field_simp
  exact ⟨hh_pos, hPhi, hF, hPhi_deriv, hF_deriv⟩

/-- The maximal multiplier modulus $r_0 = \max_{1 \le i \le 3} |\rho_i|$
(Section V, line 854). -/
def multiplierRadius (ρ : Fin 3 → ℝ) : ℝ := max |ρ 0| (max |ρ 1| |ρ 2|)

theorem multiplierRadius_def (ρ : Fin 3 → ℝ) :
    multiplierRadius ρ = max |ρ 0| (max |ρ 1| |ρ 2|) := rfl

/-- The discrete Lyapunov exponent $\Lambda = \ln r_0$ (Section V, line 853). -/
noncomputable def lyapunovExponent (r₀ : ℝ) : ℝ := Real.log r₀

theorem lyapunovExponent_def (r₀ : ℝ) : lyapunovExponent r₀ = Real.log r₀ := rfl

/-- The characteristic convergence time $\tau = 1 / |\Lambda| = 1 / |\ln r_0|$
(Section V, line 853). -/
noncomputable def convergenceTime (r₀ : ℝ) : ℝ := 1 / |lyapunovExponent r₀|

theorem convergenceTime_def (r₀ : ℝ) : convergenceTime r₀ = 1 / |lyapunovExponent r₀| := rfl

/-- **Properties of $\Lambda = \ln r_0$ and $\tau = 1 / |\Lambda|$ on the Schur stability interval
$0 < r_0 < 1$ (Section V, lines 851–858)**:
for $0 < r_0 < 1$, $\Lambda = \ln r_0 < 0$, $\tau = -1 / \ln r_0 > 0$, and
$r_0^{\tau} = \mathrm{e}^{-1}$ (so $\tau$ is the exact $1/\mathrm{e}$ decay time of the dominant
multiplier $r_0$). -/
theorem rpow_convergenceTime_eq_exp_neg_one {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) :
    lyapunovExponent r₀ < 0 ∧ 0 < convergenceTime r₀ ∧
    convergenceTime r₀ = -1 / Real.log r₀ ∧ r₀ ^ convergenceTime r₀ = Real.exp (-1) := by
  have hlog_neg : Real.log r₀ < 0 := Real.log_neg hr₀_pos hr₀_lt
  have hτ_eq : convergenceTime r₀ = -1 / Real.log r₀ := by
    dsimp [convergenceTime, lyapunovExponent]; rw [abs_of_neg hlog_neg]; ring
  have hτ_pos : 0 < convergenceTime r₀ := by
    rw [hτ_eq]; exact div_pos_of_neg_of_neg (by norm_num) hlog_neg
  have hrpow : r₀ ^ convergenceTime r₀ = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hr₀_pos, hτ_eq, mul_div_cancel₀ _ hlog_neg.ne]
  exact ⟨hlog_neg, hτ_pos, hτ_eq, hrpow⟩

/-- Strict monotonicity of the convergence time $\tau(r_0) = 1 / |\ln r_0|$ on $(0, 1)$. -/
theorem strictMonoOn_convergenceTime : StrictMonoOn convergenceTime (Set.Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hlog₁ : Real.log r₁ < 0 := Real.log_neg hr₁.1 hr₁.2
  have hlog₂ : Real.log r₂ < 0 := Real.log_neg hr₂.1 hr₂.2
  dsimp [convergenceTime, lyapunovExponent]
  rw [abs_of_neg hlog₁, abs_of_neg hlog₂]
  exact one_div_lt_one_div_of_lt (neg_pos.mpr hlog₂) (neg_lt_neg (Real.log_lt_log hr₁.1 hr₁₂))

end Papers.arxiv_2305_11136
