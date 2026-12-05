module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai
   Hoang, "Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications",
   arXiv:2304.10095 (v1), https://arxiv.org/abs/2304.10095v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2304_10095.StarRisChannel
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coupled Phase-Shift and Amplitude Optimization and PDD Outer Updates

This module formalizes the coupled STAR-RIS auxiliary passive beamforming subproblem and penalty
dual decomposition (PDD) outer updates of `arXiv:2304.10095v1` under standard Lean axioms:
quadratic objective reduction (with a feasible counterexample at $(N, M) = (4, 20)$ showing the
constant term is $M$ rather than $N$), globally optimal closed-form coupled phase shifts and
energy-splitting amplitudes, monotone objective convergence of alternating updates, and PDD dual,
penalty, and $\ell_\infty$ constraint-violation outer updates.

## Main declarations

* `Papers.arxiv_2304_10095.pddShiftedDual`, `Papers.arxiv_2304_10095.pddCoupledObjective`,
  `Papers.arxiv_2304_10095.coupledInnerObjective`,
  `Papers.arxiv_2304_10095.pddCoupledObjective_eq`,
  `Papers.arxiv_2304_10095.errata_eq20_constant_N_ne_M`
* `Papers.arxiv_2304_10095.coupledPhaseAux`, `Papers.arxiv_2304_10095.optCoupledPhases`,
  `Papers.arxiv_2304_10095.coupledInnerObjective_optCoupledPhases_le`,
  `Papers.arxiv_2304_10095.wrapAngleTwoPi`
* `Papers.arxiv_2304_10095.coupledAmpAux`, `Papers.arxiv_2304_10095.coupledPolarXi`,
  `Papers.arxiv_2304_10095.optAmplitudeAngle`, `Papers.arxiv_2304_10095.optCoupledAmplitudes`,
  `Papers.arxiv_2304_10095.coupledInnerObjective_optCoupledAmplitudes_le`
* `Papers.arxiv_2304_10095.alternatingCoupledStep`,
  `Papers.arxiv_2304_10095.tendsto_coupledInnerObjective_iterate`,
  `Papers.arxiv_2304_10095.pddDualUpdate`, `Papers.arxiv_2304_10095.pddPenaltyUpdate`,
  `Papers.arxiv_2304_10095.pddConstraintViolation`, `Papers.arxiv_2304_10095.pddOuterStep`

## Source correspondence

* Section III.B.3, `arxiv.tex` lines 411–482 (`arXiv:2304.10095v1`):
  `\textbf{P3.5}`–`\textbf{P3.6}`, Eq. (20), Propositions 1–2, and
  `alternatingCoupledStep`.
* Section III.C & Algorithm 1, `arxiv.tex` lines 483–497, 525–532:
  Eqs. (25)–(26) (`pddDualUpdate`, `pddPenaltyUpdate`, `tendsto_pddPenaltyUpdate_iterate`),
  `pddConstraintViolation`, and `pddOuterStep`.

## Formalization Notes

* In Eq. (20) (, `arxiv.tex` line 427 of `arXiv:2304.10095v1`), the constant
  term $\sum_{\iota \in \{r,t\}} \tilde{v}_\iota^H \tilde{v}_\iota$ is written as $N$ rather than
  $M = \sum_{m=1}^M (\tilde{\beta}_m^r + \tilde{\beta}_m^t)$. Theorem `pddCoupledObjective_eq`
  proves the identity with $(M : \mathbb{R})$, and `errata_eq20_constant_N_ne_M` refutes $(N :
  \mathbb{R})$ at $(N, M) = (4, 20)$. The reduction to `\textbf{P3.6}` is unaffected.
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace
open Complex Filter

/-! ### Coupled PDD Subproblem Reformulation and Constant-Term Counterexample -/

/-- Shifted dual vector $\varphi_\iota = \rho\lambda_\iota - v_\iota \in \mathbb{C}^M$. -/
noncomputable def pddShiftedDual {M : ℕ} (ρ : ℝ)
    (lam v : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) := ρ • lam - v
theorem pddShiftedDual_def {M : ℕ} (ρ : ℝ) (lam v : EuclideanSpace ℂ (Fin M)) :
    pddShiftedDual ρ lam v = ρ • lam - v := by rfl
@[simp, grind =] theorem pddShiftedDual_apply {M : ℕ} (ρ : ℝ)
    (lam v : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    pddShiftedDual ρ lam v m = (ρ : ℂ) * lam m - v m := by
  simp [pddShiftedDual_def, Complex.real_smul]

/-- Augmented quadratic penalty objective
$\sum_{\iota \in \{r, t\}} \lVert \tilde{v}_\iota - v_\iota + \rho\lambda_\iota\rVert^2$. -/
noncomputable def pddCoupledObjective {M : ℕ} (ρ : ℝ)
    (lamR lamT vR vT : EuclideanSpace ℂ (Fin M)) (βR βT θR θT : Fin M → ℝ) : ℝ :=
  ‖starRisCoeffVec βR θR - vR + ρ • lamR‖ ^ 2 + ‖starRisCoeffVec βT θT - vT + ρ • lamT‖ ^ 2
theorem pddCoupledObjective_def {M : ℕ} (ρ : ℝ)
    (lamR lamT vR vT : EuclideanSpace ℂ (Fin M)) (βR βT θR θT : Fin M → ℝ) :
    pddCoupledObjective ρ lamR lamT vR vT βR βT θR θT =
      ‖starRisCoeffVec βR θR - vR + ρ • lamR‖ ^ 2 +
        ‖starRisCoeffVec βT θT - vT + ρ • lamT‖ ^ 2 := by rfl

/-- Reduced real inner-product objective
$\sum_{m=1}^M (\mathrm{Re}((\varphi_m^r)^* \tilde{v}_m^r) +
\mathrm{Re}((\varphi_m^t)^* \tilde{v}_m^t))$ for coupled amplitude and phase optimization. -/
noncomputable def coupledInnerObjective {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT θR θT : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, ((star (φR m) * starRisCoeff (βR m) (θR m)).re +
    (star (φT m) * starRisCoeff (βT m) (θT m)).re)
theorem coupledInnerObjective_def {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT θR θT : Fin M → ℝ) :
    coupledInnerObjective φR φT βR βT θR θT =
      ∑ m : Fin M, ((star (φR m) * starRisCoeff (βR m) (θR m)).re +
        (star (φT m) * starRisCoeff (βT m) (θT m)).re) := by rfl

/-- `coupledInnerObjective` equals $\mathrm{Re}\langle \varphi_r, \tilde{v}_r\rangle_{\mathbb{C}}
+ \mathrm{Re}\langle \varphi_t, \tilde{v}_t\rangle_{\mathbb{C}}$. -/
theorem coupledInnerObjective_eq_inner_re {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT θR θT : Fin M → ℝ) :
    coupledInnerObjective φR φT βR βT θR θT =
      (⟪φR, starRisCoeffVec βR θR⟫_ℂ).re + (⟪φT, starRisCoeffVec βT θT⟫_ℂ).re := by
  have hinner : ∀ (φ : EuclideanSpace ℂ (Fin M)) (β θ : Fin M → ℝ),
      (⟪φ, starRisCoeffVec β θ⟫_ℂ).re =
        ∑ m : Fin M, (star (φ m) * starRisCoeff (β m) (θ m)).re := fun φ β θ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [starRisCoeffVec_apply, mul_comm]; rfl
  rw [coupledInnerObjective_def, Finset.sum_add_distrib, hinner, hinner]

/-- Under nonnegative power-splitting factors satisfying $\tilde{\beta}_m^r + \tilde{\beta}_m^t =
1$, `pddCoupledObjective` decomposes into $M$, $\lVert\varphi_r\rVert^2 +
\lVert\varphi_t\rVert^2$, and twice `coupledInnerObjective`. -/
theorem pddCoupledObjective_eq {M : ℕ} (ρ : ℝ)
    (lamR lamT vR vT : EuclideanSpace ℂ (Fin M)) {βR βT : Fin M → ℝ} (θR θT : Fin M → ℝ)
    (hβR : ∀ m, 0 ≤ βR m) (hβT : ∀ m, 0 ≤ βT m) (hES : IsEnergySplitting βR βT) :
    pddCoupledObjective ρ lamR lamT vR vT βR βT θR θT =
      (M : ℝ) + (‖pddShiftedDual ρ lamR vR‖ ^ 2 + ‖pddShiftedDual ρ lamT vT‖ ^ 2) +
        2 * coupledInnerObjective
          (pddShiftedDual ρ lamR vR) (pddShiftedDual ρ lamT vT) βR βT θR θT := by
  have hnorm := sum_norm_sq_of_isUnitModulusSum (isUnitModulusSum_starRisCoeffVec θR θT hβR hβT hES)
  have hrwR : starRisCoeffVec βR θR - vR + ρ • lamR =
      pddShiftedDual ρ lamR vR + starRisCoeffVec βR θR := by rw [pddShiftedDual_def]; abel
  have hrwT : starRisCoeffVec βT θT - vT + ρ • lamT =
      pddShiftedDual ρ lamT vT + starRisCoeffVec βT θT := by rw [pddShiftedDual_def]; abel
  rw [pddCoupledObjective_def, hrwR, hrwT, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ),
    coupledInnerObjective_eq_inner_re]
  simp only [RCLike.re_to_complex]; linarith

/-- Order equivalence between `pddCoupledObjective` and `coupledInnerObjective` across any two
nonnegative energy-splitting configurations. -/
theorem pddCoupledObjective_le_iff_coupledInnerObjective_le {M : ℕ} (ρ : ℝ)
    (lamR lamT vR vT : EuclideanSpace ℂ (Fin M))
    {βR₁ βT₁ βR₂ βT₂ : Fin M → ℝ} (θR₁ θT₁ θR₂ θT₂ : Fin M → ℝ)
    (hβR₁ : ∀ m, 0 ≤ βR₁ m) (hβT₁ : ∀ m, 0 ≤ βT₁ m) (hES₁ : IsEnergySplitting βR₁ βT₁)
    (hβR₂ : ∀ m, 0 ≤ βR₂ m) (hβT₂ : ∀ m, 0 ≤ βT₂ m) (hES₂ : IsEnergySplitting βR₂ βT₂) :
    pddCoupledObjective ρ lamR lamT vR vT βR₁ βT₁ θR₁ θT₁ ≤
        pddCoupledObjective ρ lamR lamT vR vT βR₂ βT₂ θR₂ θT₂ ↔
      coupledInnerObjective
          (pddShiftedDual ρ lamR vR) (pddShiftedDual ρ lamT vT) βR₁ βT₁ θR₁ θT₁ ≤
        coupledInnerObjective
          (pddShiftedDual ρ lamR vR) (pddShiftedDual ρ lamT vT) βR₂ βT₂ θR₂ θT₂ := by
  rw [pddCoupledObjective_eq ρ lamR lamT vR vT θR₁ θT₁ hβR₁ hβT₁ hES₁,
    pddCoupledObjective_eq ρ lamR lamT vR vT θR₂ θT₂ hβR₂ hβT₂ hES₂]
  constructor <;> intro h <;> linarith

/-- Hardware-feasible configuration at $(N, M) = (4, 20)$ showing that replacing $(M : \mathbb{R})$
by $(N : \mathbb{R})$ in the quadratic expansion disagrees with `pddCoupledObjective`. -/
theorem errata_eq20_constant_N_ne_M :
    let N : ℕ := 4; let M : ℕ := 20
    let βR : Fin M → ℝ := fun _ ↦ 1 / 2; let βT : Fin M → ℝ := fun _ ↦ 1 / 2
    let θR : Fin M → ℝ := fun _ ↦ 0; let θT : Fin M → ℝ := fun _ ↦ Real.pi / 2
    let v0 : EuclideanSpace ℂ (Fin M) := 0
    IsStarRisFeasible βR βT θR θT ∧ pddCoupledObjective 1 v0 v0 v0 v0 βR βT θR θT ≠
      (N : ℝ) + (‖pddShiftedDual 1 v0 v0‖ ^ 2 + ‖pddShiftedDual 1 v0 v0‖ ^ 2) +
        2 * coupledInnerObjective
          (pddShiftedDual 1 v0 v0) (pddShiftedDual 1 v0 v0) βR βT θR θT := by
  dsimp only; have hpi : 0 < Real.pi := Real.pi_pos
  have hES : IsEnergySplitting (fun _ : Fin 20 ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [isEnergySplitting_iff]; intro _; norm_num
  have hfeas : IsStarRisFeasible (fun _ : Fin 20 ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ Real.pi / 2) := by
    rw [isStarRisFeasible_iff, isAmplitudeBounded_iff, isPhaseInPeriod_iff, isPhaseCorrelated_iff]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨le_rfl, by linarith, by positivity, by linarith⟩,
      hES, fun _ ↦ by rw [zero_sub, Real.cos_neg, Real.cos_pi_div_two]⟩
  have hdual0 : pddShiftedDual 1 (0 : EuclideanSpace ℂ (Fin 20)) 0 = 0 := by
    rw [pddShiftedDual_def]; simp
  have hinner0 : coupledInnerObjective (0 : EuclideanSpace ℂ (Fin 20)) 0
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) = 0 := by
    simp [coupledInnerObjective_def]
  refine ⟨hfeas, ?_⟩
  rw [pddCoupledObjective_eq 1 0 0 0 0 _ _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hES,
    hdual0, hinner0]; simp

/-! ### Closed-Form Optimal Coupled Phase Shifts -/

/-- Elementwise auxiliary complex coefficient $\psi_m^\iota =
\sqrt{\beta_m^\iota}\,(\varphi_m^\iota)^*$ isolating the phase-shift dependence of element $m$. -/
noncomputable def coupledPhaseAux {M : ℕ} (β : Fin M → ℝ)
    (φ : EuclideanSpace ℂ (Fin M)) (m : Fin M) : ℂ := (Real.sqrt (β m) : ℂ) * star (φ m)
theorem coupledPhaseAux_def {M : ℕ} (β : Fin M → ℝ) (φ : EuclideanSpace ℂ (Fin M)) :
    coupledPhaseAux β φ = fun m ↦ (Real.sqrt (β m) : ℂ) * star (φ m) := by rfl
@[simp, grind =] theorem coupledPhaseAux_apply {M : ℕ} (β : Fin M → ℝ)
    (φ : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    coupledPhaseAux β φ m = (Real.sqrt (β m) : ℂ) * star (φ m) := by rfl

/-- Rotating any $z \in \mathbb{C}$ by $\pi - \arg z$ yields real part $-\lVert z\rVert$. -/
theorem re_mul_exp_pi_sub_arg (z : ℂ) :
    (z * Complex.exp (((Real.pi - Complex.arg z : ℝ) : ℂ) * I)).re = -‖z‖ := by
  have hprod : z * Complex.exp (((Real.pi - Complex.arg z : ℝ) : ℂ) * I) = -(‖z‖ : ℂ) := by
    calc z * Complex.exp (((Real.pi - Complex.arg z : ℝ) : ℂ) * I)
      _ = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I)) *
            Complex.exp (((Real.pi - Complex.arg z : ℝ) : ℂ) * I) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * Complex.exp ((Real.pi : ℂ) * I) := by
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = -(‖z‖ : ℂ) := by rw [Complex.exp_pi_mul_I, mul_neg_one]
  rw [hprod, Complex.neg_re, Complex.ofReal_re]

/-- Closed-form coupled phase-shift selector choosing elementwise between the $+\pi/2$ and $-\pi/2$
branches according to whichever yields the smaller objective value. -/
noncomputable def optCoupledPhases {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT : Fin M → ℝ) : (Fin M → ℝ) × (Fin M → ℝ) :=
  let branch := fun m ↦
    let ψR := coupledPhaseAux βR φR m; let ψT := coupledPhaseAux βT φT m
    if ‖ψR - I * ψT‖ ≤ ‖ψR + I * ψT‖ then
      (Real.pi - Complex.arg (ψR + I * ψT), Real.pi - Complex.arg (ψR + I * ψT) + Real.pi / 2)
    else (Real.pi - Complex.arg (ψR - I * ψT), Real.pi - Complex.arg (ψR - I * ψT) - Real.pi / 2)
  (fun m ↦ (branch m).1, fun m ↦ (branch m).2)
theorem optCoupledPhases_def {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT : Fin M → ℝ) :
    optCoupledPhases φR φT βR βT =
      let branch := fun m ↦
        let ψR := coupledPhaseAux βR φR m; let ψT := coupledPhaseAux βT φT m
        if ‖ψR - I * ψT‖ ≤ ‖ψR + I * ψT‖ then
          (Real.pi - Complex.arg (ψR + I * ψT), Real.pi - Complex.arg (ψR + I * ψT) + Real.pi / 2)
        else
          (Real.pi - Complex.arg (ψR - I * ψT), Real.pi - Complex.arg (ψR - I * ψT) - Real.pi / 2)
      (fun m ↦ (branch m).1, fun m ↦ (branch m).2) := by rfl

/-- The closed-form phase shifts `optCoupledPhases` satisfy $\cos(\theta_m^r - \theta_m^t) = 0$. -/
theorem isPhaseCorrelated_optCoupledPhases {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT : Fin M → ℝ) :
    IsPhaseCorrelated (optCoupledPhases φR φT βR βT).1 (optCoupledPhases φR φT βR βT).2 := by
  rw [isPhaseCorrelated_iff]; intro m; dsimp only [optCoupledPhases]; split_ifs
  · rw [sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two]
  · rw [sub_sub_cancel, Real.cos_pi_div_two]

private theorem term_coupledInnerObjective_eq_phaseAux {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT θR θT : Fin M → ℝ) (m : Fin M) :
    (star (φR m) * starRisCoeff (βR m) (θR m)).re +
        (star (φT m) * starRisCoeff (βT m) (θT m)).re =
      (coupledPhaseAux βR φR m * Complex.exp ((θR m : ℂ) * I) +
        coupledPhaseAux βT φT m * Complex.exp ((θT m : ℂ) * I)).re := by
  rw [← Complex.add_re]; congr 1
  rw [starRisCoeff_def, starRisCoeff_def, coupledPhaseAux_apply, coupledPhaseAux_apply]; ring

/-- Exact optimal value of `coupledInnerObjective` attained by `optCoupledPhases`. -/
theorem coupledInnerObjective_optCoupledPhases_eq {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT : Fin M → ℝ) :
    coupledInnerObjective φR φT βR βT
        (optCoupledPhases φR φT βR βT).1 (optCoupledPhases φR φT βR βT).2 =
      -∑ m : Fin M, max ‖coupledPhaseAux βR φR m + I * coupledPhaseAux βT φT m‖
          ‖coupledPhaseAux βR φR m - I * coupledPhaseAux βT φT m‖ := by
  rw [coupledInnerObjective_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [term_coupledInnerObjective_eq_phaseAux]; dsimp only [optCoupledPhases]
  set ψR := coupledPhaseAux βR φR m; set ψT := coupledPhaseAux βT φT m
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hnpi2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  split_ifs with hle
  · rw [show ((Real.pi - Complex.arg (ψR + I * ψT) + Real.pi / 2 : ℝ) : ℂ) * I =
        ((Real.pi / 2 : ℝ) : ℂ) * I + ((Real.pi - Complex.arg (ψR + I * ψT) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_add, hpi2,
      show ψR * Complex.exp (((Real.pi - Complex.arg (ψR + I * ψT) : ℝ) : ℂ) * I) +
          ψT * (I * Complex.exp (((Real.pi - Complex.arg (ψR + I * ψT) : ℝ) : ℂ) * I)) =
        (ψR + I * ψT) * Complex.exp (((Real.pi - Complex.arg (ψR + I * ψT) : ℝ) : ℂ) * I) by ring,
      re_mul_exp_pi_sub_arg, max_eq_left hle]
  · rw [show ((Real.pi - Complex.arg (ψR - I * ψT) - Real.pi / 2 : ℝ) : ℂ) * I =
        ((-(Real.pi / 2) : ℝ) : ℂ) * I + ((Real.pi - Complex.arg (ψR - I * ψT) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_add, hnpi2,
      show ψR * Complex.exp (((Real.pi - Complex.arg (ψR - I * ψT) : ℝ) : ℂ) * I) +
          ψT * (-I * Complex.exp (((Real.pi - Complex.arg (ψR - I * ψT) : ℝ) : ℂ) * I)) =
        (ψR - I * ψT) * Complex.exp (((Real.pi - Complex.arg (ψR - I * ψT) : ℝ) : ℂ) * I) by ring,
      re_mul_exp_pi_sub_arg, max_eq_right (le_of_not_ge hle)]

/-- Global optimality of `optCoupledPhases` for `coupledInnerObjective` over all phase-shift pairs
satisfying $\cos(\theta_m^r - \theta_m^t) = 0$. -/
theorem coupledInnerObjective_optCoupledPhases_le {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT : Fin M → ℝ)
    {θR θT : Fin M → ℝ} (hPC : IsPhaseCorrelated θR θT) :
    coupledInnerObjective φR φT βR βT
        (optCoupledPhases φR φT βR βT).1 (optCoupledPhases φR φT βR βT).2 ≤
      coupledInnerObjective φR φT βR βT θR θT := by
  rw [coupledInnerObjective_optCoupledPhases_eq, ← Finset.sum_neg_distrib,
    coupledInnerObjective_def]
  rw [isPhaseCorrelated_iff] at hPC; refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [term_coupledInnerObjective_eq_phaseAux]
  set ψR := coupledPhaseAux βR φR m; set ψT := coupledPhaseAux βT φT m
  rcases (cos_sub_eq_zero_iff_exp_eq (θR m) (θT m)).mp (hPC m) with hpos | hneg
  · rw [hpos, show ψR * Complex.exp ((θR m : ℂ) * I) + ψT * (I * Complex.exp ((θR m : ℂ) * I)) =
        (ψR + I * ψT) * Complex.exp ((θR m : ℂ) * I) by ring]
    have hre := Complex.re_le_norm (-((ψR + I * ψT) * Complex.exp ((θR m : ℂ) * I)))
    rw [Complex.neg_re, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at hre
    linarith [le_max_left ‖ψR + I * ψT‖ ‖ψR - I * ψT‖]
  · rw [hneg, show ψR * Complex.exp ((θR m : ℂ) * I) + ψT * (-I * Complex.exp ((θR m : ℂ) * I)) =
        (ψR - I * ψT) * Complex.exp ((θR m : ℂ) * I) by ring]
    have hre := Complex.re_le_norm (-((ψR - I * ψT) * Complex.exp ((θR m : ℂ) * I)))
    rw [Complex.neg_re, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at hre
    linarith [le_max_right ‖ψR + I * ψT‖ ‖ψR - I * ψT‖]

/-- Canonical $2\pi$-periodic angle reduction mapping any real angle $\theta$ into $[0, 2\pi)$. -/
noncomputable def wrapAngleTwoPi (θ : ℝ) : ℝ := θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋
theorem wrapAngleTwoPi_def (θ : ℝ) :
    wrapAngleTwoPi θ = θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋ := by rfl
theorem wrapAngleTwoPi_mem_Ico (θ : ℝ) :
    0 ≤ wrapAngleTwoPi θ ∧ wrapAngleTwoPi θ < 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 := Int.sub_floor_div_mul_nonneg θ h2pi; have h2 := Int.sub_floor_div_mul_lt θ h2pi
  rw [wrapAngleTwoPi_def]; exact ⟨by linarith, by linarith⟩

@[simp, grind =] theorem exp_wrapAngleTwoPi_mul_I (θ : ℝ) :
    Complex.exp ((wrapAngleTwoPi θ : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
  rw [show (θ : ℂ) * I =
      (wrapAngleTwoPi θ : ℂ) * I + (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * (Real.pi : ℂ) * I) by
    rw [wrapAngleTwoPi_def]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
@[simp, grind =] theorem starRisCoeff_wrapAngleTwoPi (β θ : ℝ) :
    starRisCoeff β (wrapAngleTwoPi θ) = starRisCoeff β θ := by
  rw [starRisCoeff_def, starRisCoeff_def, exp_wrapAngleTwoPi_mul_I]
@[simp, grind =] theorem starRisCoeffVec_wrapAngleTwoPi {M : ℕ} (β θ : Fin M → ℝ) :
    starRisCoeffVec β (wrapAngleTwoPi ∘ θ) = starRisCoeffVec β θ := by ext m; simp
@[simp, grind =] theorem coupledInnerObjective_wrapAngleTwoPi {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (βR βT θR θT : Fin M → ℝ) :
    coupledInnerObjective φR φT βR βT (wrapAngleTwoPi ∘ θR) (wrapAngleTwoPi ∘ θT) =
      coupledInnerObjective φR φT βR βT θR θT := by simp [coupledInnerObjective_def]
theorem isPhaseInPeriod_wrapAngleTwoPi {M : ℕ} (θR θT : Fin M → ℝ) :
    IsPhaseInPeriod (wrapAngleTwoPi ∘ θR) (wrapAngleTwoPi ∘ θT) := by
  rw [isPhaseInPeriod_iff]; exact fun m ↦ ⟨(wrapAngleTwoPi_mem_Ico (θR m)).1,
    (wrapAngleTwoPi_mem_Ico (θR m)).2, (wrapAngleTwoPi_mem_Ico (θT m)).1,
    (wrapAngleTwoPi_mem_Ico (θT m)).2⟩
theorem isPhaseCorrelated_wrapAngleTwoPi_iff {M : ℕ} (θR θT : Fin M → ℝ) :
    IsPhaseCorrelated (wrapAngleTwoPi ∘ θR) (wrapAngleTwoPi ∘ θT) ↔ IsPhaseCorrelated θR θT := by
  simp only [isPhaseCorrelated_iff, Function.comp_apply, cos_sub_eq_zero_iff_exp_eq,
    exp_wrapAngleTwoPi_mul_I]

/-! ### Closed-Form Optimal Coupled Amplitude Factors -/

/-- Elementwise auxiliary complex coefficient $\overline{\psi}_m^\iota = e^{i\theta_m^\iota}
(\varphi_m^\iota)^*$ isolating the amplitude dependence of element $m$. -/
noncomputable def coupledAmpAux {M : ℕ} (θ : Fin M → ℝ)
    (φ : EuclideanSpace ℂ (Fin M)) (m : Fin M) : ℂ := Complex.exp ((θ m : ℂ) * I) * star (φ m)
theorem coupledAmpAux_def {M : ℕ} (θ : Fin M → ℝ) (φ : EuclideanSpace ℂ (Fin M)) :
    coupledAmpAux θ φ = fun m ↦ Complex.exp ((θ m : ℂ) * I) * star (φ m) := by rfl
@[simp, grind =] theorem coupledAmpAux_apply {M : ℕ} (θ : Fin M → ℝ)
    (φ : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    coupledAmpAux θ φ m = Complex.exp ((θ m : ℂ) * I) * star (φ m) := by rfl

/-- Nonvanishing sign convention $\mathrm{polarSign}(x) \in \{1, -1\}$ taking $+1$ on $[0, \infty)$
and $-1$ on $(-\infty, 0)$. -/
noncomputable def polarSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
theorem polarSign_def (x : ℝ) : polarSign x = if 0 ≤ x then 1 else -1 := by rfl
@[simp, grind =] theorem polarSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : polarSign x = 1 := by
  rw [polarSign_def]; split_ifs; rfl
@[simp, grind =] theorem polarSign_of_neg {x : ℝ} (hx : x < 0) : polarSign x = -1 := by
  rw [polarSign_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- Signed polar angle $\xi(a_r, a_t) = \mathrm{polarSign}(a_t)\arccos(a_r / \sqrt{a_r^2 + a_t^2})
\in [-\pi, \pi]$ associated with real amplitude weights $(a_r, a_t)$. -/
noncomputable def coupledPolarXi (aR aT : ℝ) : ℝ :=
  polarSign aT * Real.arccos (aR / Real.sqrt (aR ^ 2 + aT ^ 2))
theorem coupledPolarXi_def (aR aT : ℝ) :
    coupledPolarXi aR aT = polarSign aT * Real.arccos (aR / Real.sqrt (aR ^ 2 + aT ^ 2)) := by rfl
theorem coupledPolarXi_mem_Icc (aR aT : ℝ) :
    -Real.pi ≤ coupledPolarXi aR aT ∧ coupledPolarXi aR aT ≤ Real.pi := by
  have h0 := Real.arccos_nonneg (aR / Real.sqrt (aR ^ 2 + aT ^ 2))
  have hpi := Real.arccos_le_pi (aR / Real.sqrt (aR ^ 2 + aT ^ 2))
  rw [coupledPolarXi_def, polarSign_def]; split_ifs <;> constructor <;> linarith

/-- Piecewise closed-form optimal amplitude angle $\omega(\xi) \in [0, \pi/2]$ partitioning
$[-\pi, \pi]$ into $[-\pi, -\pi/2)$, $[-\pi/2, \pi/4)$, and $[\pi/4, \pi]$. -/
noncomputable def optAmplitudeAngle (ξ : ℝ) : ℝ :=
  if -Real.pi ≤ ξ ∧ ξ < -(Real.pi / 2) then -(Real.pi / 2) - ξ
  else if -(Real.pi / 2) ≤ ξ ∧ ξ < Real.pi / 4 then 0 else Real.pi / 2
theorem optAmplitudeAngle_def (ξ : ℝ) :
    optAmplitudeAngle ξ =
      if -Real.pi ≤ ξ ∧ ξ < -(Real.pi / 2) then -(Real.pi / 2) - ξ
      else if -(Real.pi / 2) ≤ ξ ∧ ξ < Real.pi / 4 then 0 else Real.pi / 2 := by rfl
theorem optAmplitudeAngle_mem_Icc {ξ : ℝ} (hξ : -Real.pi ≤ ξ) :
    0 ≤ optAmplitudeAngle ξ ∧ optAmplitudeAngle ξ ≤ Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [optAmplitudeAngle_def]; split_ifs with h1
  · exact ⟨by linarith [h1.2], by linarith [hξ]⟩
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, le_rfl⟩

/-- Closed-form optimal energy-splitting amplitude-squared vectors
$(\sin^2 \omega_m, \cos^2 \omega_m)_{m=1}^M$ for fixed phase shifts. -/
noncomputable def optCoupledAmplitudes {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (θR θT : Fin M → ℝ) : (Fin M → ℝ) × (Fin M → ℝ) :=
  let ω := fun m ↦ optAmplitudeAngle
    (coupledPolarXi (coupledAmpAux θR φR m).re (coupledAmpAux θT φT m).re)
  (fun m ↦ Real.sin (ω m) ^ 2, fun m ↦ Real.cos (ω m) ^ 2)
theorem optCoupledAmplitudes_def {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (θR θT : Fin M → ℝ) :
    optCoupledAmplitudes φR φT θR θT =
      let ω := fun m ↦ optAmplitudeAngle
        (coupledPolarXi (coupledAmpAux θR φR m).re (coupledAmpAux θT φT m).re)
      (fun m ↦ Real.sin (ω m) ^ 2, fun m ↦ Real.cos (ω m) ^ 2) := by rfl

@[simp, grind =] theorem sqrt_optCoupledAmplitudes_fst {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (θR θT : Fin M → ℝ) (m : Fin M) :
    Real.sqrt ((optCoupledAmplitudes φR φT θR θT).1 m) =
      Real.sin (optAmplitudeAngle
        (coupledPolarXi (coupledAmpAux θR φR m).re (coupledAmpAux θT φT m).re)) := by
  have hω := optAmplitudeAngle_mem_Icc
    (coupledPolarXi_mem_Icc (coupledAmpAux θR φR m).re (coupledAmpAux θT φT m).re).1
  exact Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hω.1 (by linarith [Real.pi_pos, hω.2]))
@[simp, grind =] theorem sqrt_optCoupledAmplitudes_snd {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (θR θT : Fin M → ℝ) (m : Fin M) :
    Real.sqrt ((optCoupledAmplitudes φR φT θR θT).2 m) =
      Real.cos (optAmplitudeAngle
        (coupledPolarXi (coupledAmpAux θR φR m).re (coupledAmpAux θT φT m).re)) := by
  have hω := optAmplitudeAngle_mem_Icc
    (coupledPolarXi_mem_Icc (coupledAmpAux θR φR m).re (coupledAmpAux θT φT m).re).1
  exact Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hω.1], hω.2⟩)

theorem isAmplitudeBounded_optCoupledAmplitudes {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (θR θT : Fin M → ℝ) :
    IsAmplitudeBounded
      (optCoupledAmplitudes φR φT θR θT).1 (optCoupledAmplitudes φR φT θR θT).2 := by
  rw [isAmplitudeBounded_iff]
  exact fun _ ↦ ⟨sq_nonneg _, Real.sin_sq_le_one _, sq_nonneg _, Real.cos_sq_le_one _⟩
theorem isEnergySplitting_optCoupledAmplitudes {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (θR θT : Fin M → ℝ) :
    IsEnergySplitting
      (optCoupledAmplitudes φR φT θR θT).1 (optCoupledAmplitudes φR φT θR θT).2 := by
  rw [isEnergySplitting_iff]; exact fun _ ↦ Real.sin_sq_add_cos_sq _

private theorem optAmplitudeAngle_eq_zero {ξ : ℝ}
    (h1 : -(Real.pi / 2) ≤ ξ) (h2 : ξ < Real.pi / 4) : optAmplitudeAngle ξ = 0 := by
  rw [optAmplitudeAngle_def]; split_ifs with ha hb
  · linarith [ha.2]
  · rfl
  · exact absurd ⟨h1, h2⟩ hb

private theorem optAmplitudeAngle_scalar_le (aR aT x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = 1) :
    let ω := optAmplitudeAngle (coupledPolarXi aR aT)
    aR * Real.sin ω + aT * Real.cos ω ≤ aR * x + aT * y := by
  dsimp only; have hpi : 0 < Real.pi := Real.pi_pos
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hsum1 : 1 ≤ x + y := by nlinarith
  set R := Real.sqrt (aR ^ 2 + aT ^ 2); have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = aR ^ 2 + aT ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases haT : 0 ≤ aT
  · by_cases hlt : aT < aR
    · have haR_pos : 0 < aR := lt_of_le_of_lt haT hlt
      have hR_pos : 0 < R := by nlinarith [show 0 < R ^ 2 by nlinarith]
      have hu_pos : 0 < aR / R := div_pos haR_pos hR_pos
      have hu_le1 : aR / R ≤ 1 := (div_le_one hR_pos).mpr (by nlinarith [sq_nonneg aT])
      have hu_gt : Real.sqrt 2 / 2 < aR / R := by
        have hsq : (Real.sqrt 2 / 2) ^ 2 < (aR / R) ^ 2 := by
          rw [div_pow, div_pow, h2, hR_sq, div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg 2]
      have hξ_eq : coupledPolarXi aR aT = Real.arccos (aR / R) := by
        rw [coupledPolarXi_def, polarSign_of_nonneg haT, one_mul]
      have hξ_lt : coupledPolarXi aR aT < Real.pi / 4 := by
        rw [hξ_eq]; refine lt_of_le_of_ne (Real.arccos_le_pi_div_four.mpr hu_gt.le) fun heq ↦ ?_
        have hcos := congr_arg Real.cos heq
        rw [Real.cos_arccos (by linarith) hu_le1, Real.cos_pi_div_four] at hcos; linarith
      rw [optAmplitudeAngle_eq_zero (by rw [hξ_eq]; linarith [Real.arccos_nonneg (aR / R)]) hξ_lt,
        Real.sin_zero, Real.cos_zero]; nlinarith
    · push Not at hlt; by_cases hzero : aR = 0 ∧ aT = 0
      · rcases hzero with ⟨rfl, rfl⟩; simp
      · have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity)
          (Ne.symm fun h ↦ hzero ⟨by nlinarith, by nlinarith⟩))
        have hu_le : aR / R ≤ Real.sqrt 2 / 2 := by
          by_cases haR0 : aR ≤ 0
          · exact (div_nonpos_of_nonpos_of_nonneg haR0 hR_pos.le).trans (by positivity)
          · push Not at haR0
            have hsq : (aR / R) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
              rw [div_pow, div_pow, h2, hR_sq, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            nlinarith [div_nonneg haR0.le hR_pos.le, Real.sqrt_nonneg 2]
        have hξ_ge : Real.pi / 4 ≤ coupledPolarXi aR aT := by
          rw [coupledPolarXi_def, polarSign_of_nonneg haT, one_mul]
          rcases lt_or_eq_of_le hu_le with hstrict | heq
          · by_contra hlt4; push Not at hlt4; linarith [Real.arccos_le_pi_div_four.mp hlt4.le]
          · rw [heq, ← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith)]
        have hω : optAmplitudeAngle (coupledPolarXi aR aT) = Real.pi / 2 := by
          rw [optAmplitudeAngle_def, ite_eq_right_iff.mpr fun h1 ↦ by linarith [h1.2],
            ite_eq_right_iff.mpr fun h2 ↦ by linarith [h2.2]]
        rw [hω, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero]
        by_cases haR0 : 0 ≤ aR <;> nlinarith
  · push Not at haT; have hR_pos : 0 < R := by nlinarith [show 0 < R ^ 2 by nlinarith]
    have hξ_eq : coupledPolarXi aR aT = -Real.arccos (aR / R) := by
      rw [coupledPolarXi_def, polarSign_of_neg haT, neg_one_mul]
    by_cases haR : 0 ≤ aR
    · have harccos_le := Real.arccos_le_pi_div_two.mpr (div_nonneg haR hR_pos.le)
      have harccos_nonneg := Real.arccos_nonneg (aR / R)
      rw [optAmplitudeAngle_eq_zero (by linarith) (by linarith), Real.sin_zero, Real.cos_zero]
      nlinarith
    · push Not at haR; have hu_neg : aR / R < 0 := div_neg_of_neg_of_pos haR hR_pos
      have hu_ge : -1 ≤ aR / R := by rw [le_div_iff₀ hR_pos]; nlinarith [sq_nonneg aT]
      have harccos_gt : Real.pi / 2 < Real.arccos (aR / R) := by
        by_contra hle; push Not at hle; linarith [Real.arccos_le_pi_div_two.mp hle]
      have harccos_le_pi := Real.arccos_le_pi (aR / R)
      have hω : optAmplitudeAngle (coupledPolarXi aR aT) = Real.arccos (aR / R) - Real.pi / 2 := by
        rw [optAmplitudeAngle_def, hξ_eq, ite_eq_left_iff.mpr fun h1 ↦ absurd ⟨by linarith,
          by linarith⟩ h1]; ring
      have hsin : Real.sin (Real.arccos (aR / R) - Real.pi / 2) = -(aR / R) := by
        rw [show Real.arccos (aR / R) - Real.pi / 2 = -(Real.pi / 2 - Real.arccos (aR / R)) by ring,
          Real.sin_neg, Real.sin_pi_div_two_sub,
          Real.cos_arccos hu_ge (hu_neg.le.trans zero_le_one)]
      have hcos : Real.cos (Real.arccos (aR / R) - Real.pi / 2) = -(aT / R) := by
        rw [show Real.arccos (aR / R) - Real.pi / 2 = -(Real.pi / 2 - Real.arccos (aR / R)) by ring,
          Real.cos_neg, Real.cos_pi_div_two_sub, Real.sin_arccos,
          show 1 - (aR / R) ^ 2 = (-(aT / R)) ^ 2 by field_simp [hR_pos.ne']; linarith [hR_sq],
          Real.sqrt_sq (by linarith [div_neg_of_neg_of_pos haT hR_pos])]
      rw [hω, hsin, hcos, show aR * -(aR / R) + aT * -(aT / R) = -R by
        field_simp [hR_pos.ne']; linarith [hR_sq]]
      have hcs : (aR * x + aT * y) ^ 2 ≤ R ^ 2 := by
        have hlag : R ^ 2 - (aR * x + aT * y) ^ 2 = (aR * y - aT * x) ^ 2 := by
          rw [hR_sq, show aR ^ 2 + aT ^ 2 = (aR ^ 2 + aT ^ 2) * (x ^ 2 + y ^ 2) by
            rw [hxy, mul_one]]; ring
        nlinarith [sq_nonneg (aR * y - aT * x)]
      nlinarith

/-- Global optimality of `optCoupledAmplitudes` for `coupledInnerObjective` over all nonnegative
power-splitting vectors satisfying $\beta_m^r + \beta_m^t = 1$. -/
theorem coupledInnerObjective_optCoupledAmplitudes_le {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M)) (θR θT : Fin M → ℝ) {βR βT : Fin M → ℝ}
    (hβR : ∀ m, 0 ≤ βR m) (hβT : ∀ m, 0 ≤ βT m) (hES : IsEnergySplitting βR βT) :
    coupledInnerObjective φR φT
        (optCoupledAmplitudes φR φT θR θT).1 (optCoupledAmplitudes φR φT θR θT).2 θR θT ≤
      coupledInnerObjective φR φT βR βT θR θT := by
  have hterm : ∀ (φ : EuclideanSpace ℂ (Fin M)) (β θ : Fin M → ℝ) (m : Fin M),
      (star (φ m) * starRisCoeff (β m) (θ m)).re =
        (coupledAmpAux θ φ m).re * Real.sqrt (β m) := fun φ β θ m ↦ by
    rw [show star (φ m) * starRisCoeff (β m) (θ m) =
        (Real.sqrt (β m) : ℂ) * coupledAmpAux θ φ m by
      rw [starRisCoeff_def, coupledAmpAux_apply]; ring, Complex.re_ofReal_mul, mul_comm]
  rw [coupledInnerObjective_def, coupledInnerObjective_def]
  rw [isEnergySplitting_iff] at hES; refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [hterm, hterm, hterm, hterm, sqrt_optCoupledAmplitudes_fst, sqrt_optCoupledAmplitudes_snd]
  refine optAmplitudeAngle_scalar_le _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (hβR m), Real.sq_sqrt (hβT m), hES m]

/-! ### Alternating Coupled Update and PDD Outer-Loop Updates -/

/-- One alternating optimization step updating coupled phase shifts into $[0, 2\pi)$ followed by
closed-form energy-splitting amplitudes. -/
noncomputable def alternatingCoupledStep {M : ℕ} (φR φT : EuclideanSpace ℂ (Fin M))
    (st : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) :
    (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) :=
  let raw := optCoupledPhases φR φT st.1 st.2.1
  let θR := wrapAngleTwoPi ∘ raw.1; let θT := wrapAngleTwoPi ∘ raw.2
  let amps := optCoupledAmplitudes φR φT θR θT
  (amps.1, amps.2, θR, θT)
theorem alternatingCoupledStep_def {M : ℕ} (φR φT : EuclideanSpace ℂ (Fin M))
    (st : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) :
    alternatingCoupledStep φR φT st =
      let raw := optCoupledPhases φR φT st.1 st.2.1
      let θR := wrapAngleTwoPi ∘ raw.1; let θT := wrapAngleTwoPi ∘ raw.2
      let amps := optCoupledAmplitudes φR φT θR θT
      (amps.1, amps.2, θR, θT) := by rfl

theorem isStarRisFeasible_alternatingCoupledStep {M : ℕ} (φR φT : EuclideanSpace ℂ (Fin M))
    (st : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) :
    let st' := alternatingCoupledStep φR φT st
    IsStarRisFeasible st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 := by
  dsimp only [alternatingCoupledStep]; rw [isStarRisFeasible_iff]
  exact ⟨isAmplitudeBounded_optCoupledAmplitudes _ _ _ _, isPhaseInPeriod_wrapAngleTwoPi _ _,
    isEnergySplitting_optCoupledAmplitudes _ _ _ _,
    (isPhaseCorrelated_wrapAngleTwoPi_iff _ _).mpr (isPhaseCorrelated_optCoupledPhases _ _ _ _)⟩

theorem isStarRisFeasible_iterate_alternatingCoupledStep {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M))
    {st₀ : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)}
    (hst₀ : IsStarRisFeasible st₀.1 st₀.2.1 st₀.2.2.1 st₀.2.2.2) (n : ℕ) :
    let st := (alternatingCoupledStep φR φT)^[n] st₀
    IsStarRisFeasible st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  induction n with
  | zero => exact hst₀
  | succ _ _ =>
    rw [Function.iterate_succ_apply']
    exact isStarRisFeasible_alternatingCoupledStep _ _ _

/-- Each `alternatingCoupledStep` monotonically decreases `coupledInnerObjective` from any
nonnegative energy-splitting, phase-correlated configuration. -/
theorem coupledInnerObjective_alternatingCoupledStep_le {M : ℕ}
    (φR φT : EuclideanSpace ℂ (Fin M))
    {st : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)}
    (hβR : ∀ m, 0 ≤ st.1 m) (hβT : ∀ m, 0 ≤ st.2.1 m)
    (hES : IsEnergySplitting st.1 st.2.1) (hPC : IsPhaseCorrelated st.2.2.1 st.2.2.2) :
    let st' := alternatingCoupledStep φR φT st
    coupledInnerObjective φR φT st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 ≤
      coupledInnerObjective φR φT st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  dsimp only [alternatingCoupledStep]
  refine (coupledInnerObjective_optCoupledAmplitudes_le φR φT _ _ hβR hβT hES).trans ?_
  rw [coupledInnerObjective_wrapAngleTwoPi]
  exact coupledInnerObjective_optCoupledPhases_le φR φT st.1 st.2.1 hPC

/-- Iterating `alternatingCoupledStep` from any hardware-feasible initialization produces a
monotonically nonincreasing sequence of `coupledInnerObjective` values converging to its greatest
lower bound. -/
theorem tendsto_coupledInnerObjective_iterate {M : ℕ} (φR φT : EuclideanSpace ℂ (Fin M))
    {st₀ : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)}
    (hst₀ : IsStarRisFeasible st₀.1 st₀.2.1 st₀.2.2.1 st₀.2.2.2) :
    let f : ℕ → ℝ := fun n ↦
      let st := (alternatingCoupledStep φR φT)^[n] st₀
      coupledInnerObjective φR φT st.1 st.2.1 st.2.2.1 st.2.2.2
    Antitone f ∧ Tendsto f atTop (nhds (⨅ n, f n)) := by
  intro f
  have hanti : Antitone f := antitone_nat_of_succ_le fun n ↦ by
    have hfn := isStarRisFeasible_iterate_alternatingCoupledStep φR φT hst₀ n
    rw [isStarRisFeasible_iff, isAmplitudeBounded_iff] at hfn
    dsimp only [f]; rw [Function.iterate_succ_apply']
    exact coupledInnerObjective_alternatingCoupledStep_le φR φT
      (fun m ↦ (hfn.1 m).1) (fun m ↦ (hfn.1 m).2.2.1) hfn.2.2.1 hfn.2.2.2
  have hbdd : BddBelow (Set.range f) := ⟨-(∑ m : Fin M, (‖φR m‖ + ‖φT m‖)), by
    rintro _ ⟨n, rfl⟩; set st := (alternatingCoupledStep φR φT)^[n] st₀
    rcases (isStarRisFeasible_iff _ _ _ _).mp
      (isStarRisFeasible_iterate_alternatingCoupledStep φR φT hst₀ n) with ⟨hbdd, _, _, _⟩
    rw [isAmplitudeBounded_iff] at hbdd
    dsimp only [f]; rw [coupledInnerObjective_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hbound : ∀ (φ : EuclideanSpace ℂ (Fin M)) (β θ : ℝ),
        β ≤ 1 → -‖φ m‖ ≤ (star (φ m) * starRisCoeff β θ).re := fun φ β θ h1 ↦ by
      have hsqrt1 : Real.sqrt β ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt h1
      have hnorm : ‖star (φ m) * starRisCoeff β θ‖ ≤ ‖φ m‖ := by
        rw [starRisCoeff_def, norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg β)]
        nlinarith [norm_nonneg (φ m)]
      have hre := Complex.re_le_norm (-(star (φ m) * starRisCoeff β θ))
      rw [Complex.neg_re, norm_neg] at hre; linarith
    linarith [hbound φR (st.1 m) (st.2.2.1 m) (hbdd m).2.1,
      hbound φT (st.2.1 m) (st.2.2.2 m) (hbdd m).2.2.2]⟩
  exact ⟨hanti, tendsto_atTop_ciInf hanti hbdd⟩

/-- PDD dual multiplier update $\lambda_\iota + \frac{1}{\rho}(\tilde{v}_\iota - v_\iota)$. -/
noncomputable def pddDualUpdate {M : ℕ} (ρ : ℝ)
    (lam v vTilde : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  lam + (1 / ρ) • (vTilde - v)
theorem pddDualUpdate_def {M : ℕ} (ρ : ℝ) (lam v vTilde : EuclideanSpace ℂ (Fin M)) :
    pddDualUpdate ρ lam v vTilde = lam + (1 / ρ) • (vTilde - v) := by rfl
@[simp, grind =] theorem pddDualUpdate_self {M : ℕ} (ρ : ℝ) (lam v : EuclideanSpace ℂ (Fin M)) :
    pddDualUpdate ρ lam v v = lam := by simp [pddDualUpdate_def]
theorem pddDualUpdate_eq_self_iff {M : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (lam v vTilde : EuclideanSpace ℂ (Fin M)) :
    pddDualUpdate ρ lam v vTilde = lam ↔ vTilde = v := by
  rw [pddDualUpdate_def, add_eq_left, smul_eq_zero, sub_eq_zero]; simp [hρ]

/-- PDD geometric penalty-factor contraction $\rho \mapsto \overline{c}\,\rho$. -/
def pddPenaltyUpdate (cBar ρ : ℝ) : ℝ := cBar * ρ
theorem pddPenaltyUpdate_def (cBar ρ : ℝ) : pddPenaltyUpdate cBar ρ = cBar * ρ := by rfl
@[simp, grind =] theorem pddPenaltyUpdate_iterate (cBar : ℝ) (t : ℕ) (ρ₀ : ℝ) :
    (pddPenaltyUpdate cBar)^[t] ρ₀ = cBar ^ t * ρ₀ := by
  induction t with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply', ih, pddPenaltyUpdate_def, pow_succ']; ring

/-- Under $0 \le \overline{c} < 1$, iterated PDD penalty updates converge geometrically to $0$. -/
theorem tendsto_pddPenaltyUpdate_iterate {cBar : ℝ} (hc0 : 0 ≤ cBar) (hc1 : cBar < 1) (ρ₀ : ℝ) :
    Tendsto (fun t : ℕ ↦ (pddPenaltyUpdate cBar)^[t] ρ₀) atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ cBar ^ t * ρ₀) atTop (nhds 0) := by
  have h : Tendsto (fun t : ℕ ↦ cBar ^ t * ρ₀) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ρ₀
  exact ⟨by simp_rw [pddPenaltyUpdate_iterate]; exact h, h⟩

/-- Coupled auxiliary equality-constraint violation
$\delta = \max\{\lVert\tilde{v}_r - v_r\rVert_\infty, \lVert\tilde{v}_t - v_t\rVert_\infty\}$. -/
noncomputable def pddConstraintViolation {M : ℕ}
    (vR vT vRTilde vTTilde : EuclideanSpace ℂ (Fin M)) : ℝ :=
  max ‖(vRTilde - vR).ofLp‖ ‖(vTTilde - vT).ofLp‖
theorem pddConstraintViolation_def {M : ℕ}
    (vR vT vRTilde vTTilde : EuclideanSpace ℂ (Fin M)) :
    pddConstraintViolation vR vT vRTilde vTTilde =
      max ‖(vRTilde - vR).ofLp‖ ‖(vTTilde - vT).ofLp‖ := by rfl
theorem pddConstraintViolation_nonneg {M : ℕ}
    (vR vT vRTilde vTTilde : EuclideanSpace ℂ (Fin M)) :
    0 ≤ pddConstraintViolation vR vT vRTilde vTTilde := le_max_of_le_left (norm_nonneg _)

/-- For $M > 0$, `pddConstraintViolation` equals the elementwise maximum over $m \in \{1, \ldots,
M\}$ of $\max(\lVert\tilde{v}_m^r - v_m^r\rVert, \lVert\tilde{v}_m^t - v_m^t\rVert)$. -/
theorem pddConstraintViolation_eq_sup' {M : ℕ} [NeZero M]
    (vR vT vRTilde vTTilde : EuclideanSpace ℂ (Fin M)) :
    pddConstraintViolation vR vT vRTilde vTTilde =
      Finset.univ.sup' Finset.univ_nonempty
        (fun m : Fin M ↦ max ‖vRTilde m - vR m‖ ‖vTTilde m - vT m‖) := by
  rw [pddConstraintViolation_def]
  have hS0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun m : Fin M ↦ max ‖vRTilde m - vR m‖ ‖vTTilde m - vT m‖) :=
    (le_max_of_le_left (norm_nonneg _)).trans (Finset.le_sup'
      (f := fun m : Fin M ↦ max ‖vRTilde m - vR m‖ ‖vTTilde m - vT m‖) (Finset.mem_univ 0))
  refine le_antisymm (max_le
    ((pi_norm_le_iff_of_nonneg hS0).mpr fun m ↦ (le_max_left _ _).trans (Finset.le_sup'
      (f := fun k : Fin M ↦ max ‖vRTilde k - vR k‖ ‖vTTilde k - vT k‖) (Finset.mem_univ m)))
    ((pi_norm_le_iff_of_nonneg hS0).mpr fun m ↦ (le_max_right _ _).trans (Finset.le_sup'
      (f := fun k : Fin M ↦ max ‖vRTilde k - vR k‖ ‖vTTilde k - vT k‖) (Finset.mem_univ m)))) ?_
  rw [Finset.sup'_le_iff]; exact fun m _ ↦ max_le
    ((norm_le_pi_norm (vRTilde - vR).ofLp m).trans (le_max_left _ _))
    ((norm_le_pi_norm (vTTilde - vT).ofLp m).trans (le_max_right _ _))

@[simp, grind =] theorem pddConstraintViolation_eq_zero_iff {M : ℕ}
    (vR vT vRTilde vTTilde : EuclideanSpace ℂ (Fin M)) :
    pddConstraintViolation vR vT vRTilde vTTilde = 0 ↔ vRTilde = vR ∧ vTTilde = vT := by
  rw [pddConstraintViolation_def]; constructor
  · intro h
    have h1 := le_antisymm ((le_max_left _ _).trans h.le) (norm_nonneg _)
    have h2 := le_antisymm ((le_max_right _ _).trans h.le) (norm_nonneg _)
    exact ⟨sub_eq_zero.mp ((WithLp.ofLp_injective 2) (norm_eq_zero.mp h1)),
      sub_eq_zero.mp ((WithLp.ofLp_injective 2) (norm_eq_zero.mp h2))⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Outer PDD iteration rule updating either $(\lambda_r, \lambda_t)$ when $\delta \le \eta$ or
$\rho \mapsto \overline{c}\rho$ when $\delta > \eta$, and setting $\eta' = \frac{9}{10}\delta$. -/
noncomputable def pddOuterStep {M : ℕ} (cBar : ℝ)
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ η : ℝ) :
    EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × ℝ × ℝ :=
  let δ := pddConstraintViolation vR vT vRTilde vTTilde
  if δ ≤ η then
    (pddDualUpdate ρ lamR vR vRTilde, pddDualUpdate ρ lamT vT vTTilde, ρ, (9 / 10 : ℝ) * δ)
  else (lamR, lamT, pddPenaltyUpdate cBar ρ, (9 / 10 : ℝ) * δ)

theorem pddOuterStep_of_le {M : ℕ} (cBar : ℝ)
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ η : ℝ)
    (h : pddConstraintViolation vR vT vRTilde vTTilde ≤ η) :
    pddOuterStep cBar vR vT vRTilde vTTilde lamR lamT ρ η =
      (pddDualUpdate ρ lamR vR vRTilde, pddDualUpdate ρ lamT vT vTTilde, ρ,
        (9 / 10 : ℝ) * pddConstraintViolation vR vT vRTilde vTTilde) := by
  dsimp only [pddOuterStep]; exact ite_eq_left_iff.mpr fun hle ↦ absurd h hle

theorem pddOuterStep_of_gt {M : ℕ} (cBar : ℝ)
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ η : ℝ)
    (h : η < pddConstraintViolation vR vT vRTilde vTTilde) :
    pddOuterStep cBar vR vT vRTilde vTTilde lamR lamT ρ η =
      (lamR, lamT, pddPenaltyUpdate cBar ρ,
        (9 / 10 : ℝ) * pddConstraintViolation vR vT vRTilde vTTilde) := by
  dsimp only [pddOuterStep]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

theorem pddOuterStep_rho_pos {M : ℕ} {cBar : ℝ} (hc : 0 < cBar)
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) :
    0 < (pddOuterStep cBar vR vT vRTilde vTTilde lamR lamT ρ η).2.2.1 := by
  dsimp only [pddOuterStep]; rw [pddPenaltyUpdate_def]; split_ifs <;> positivity

end Papers.arxiv_2304_10095
