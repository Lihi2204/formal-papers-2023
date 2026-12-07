module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alissen Peterson, Jhoana P. Romero-Leiton,
   Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the Impact of Mutations and
   Horizontal Gene Transfer on the AMR Control: A Mathematical Model", arXiv:2302.02280,
   https://arxiv.org/abs/2302.02280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.CaratheodoryPontryagin
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2302_02280.StabilityRegions

import PaperLib.Optimization.Control.ClampedBootstrap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal Control Existence, Pontryagin Adjoint System, and Clamped Controls

Formalization of the optimal control problem for antimicrobial resistance (AMR) under mutation
and horizontal gene transfer controls, including Filippov–Cesari existence hypotheses, strict
convexity and quadratic coercivity of the education-cost integrand, the Pontryagin Hamiltonian
and adjoint ordinary differential equation, box-clamped optimal controls, classical $C^1$
regularity bootstrap, equilibrium initial-state specializations, errata counterexamples, and the
Southern Europe amoxicillin *E. coli* optimal control witness, under standard Lean axioms.

## Main declarations

* **Existence-assumption verification**: `amrControl_property_i_nonempty`,
  `amrControl_property_ii_affine_and_bounded`, `hasFDerivAt_amrCostIntegrand_controls`,
  `hessian_amrCostIntegrand_controls`, `strictConvexOn_amrCostIntegrand`,
  `convexOn_amrCostIntegrand`, `amrCostIntegrand_ge_quadratic_of_nonneg`,
  `amrCostIntegrand_ge_quadratic_on_simplex`.
* **Pontryagin Hamiltonian, adjoint field, and clamped controls**: `amrHamiltonian`,
  `amrHamiltonian_eq_cost_add_field`, `amrHamiltonian_eq_pontryaginHamiltonian`,
  `amrAdjointField`, `hasFDerivAt_amrHamiltonian_state`, `hasDerivAt_amrHamiltonian_fst`,
  `hasDerivAt_amrHamiltonian_snd`, `amrOptimalControl1`, `amrOptimalControl2`,
  `isUniqueMinOn_amrHamiltonian_controls`.
* **Optimal control existence, Pontryagin characterization, and classical bootstrap**:
  `pontryagin_necessary_amrOptimalControl`, `exists_optimal_amrControl`,
  `exists_optimal_amrControl_from_eqP1`, `exists_optimal_amrControl_from_eqPStar`.
* **Errata counterexamples and case-study witness**:
  `theorem4_all_t_transversality_counterexample`,
  `appendixA3_max_vs_min_hamiltonian_counterexample`,
  `witness_southEurope_amoxicillin_optimalControl`.

## Source correspondence

* `Main.tex` (`arXiv:2302.02280v2`):
  * Section 4: Properties (i)–(iii), Pontryagin
    Hamiltonian, adjoint system, clamped control formulas, and optimal control existence.
  * Appendix A.3: partial-derivative derivation of the adjoint system,
    terminal transversality $\lambda_i(T) = 0$, and Hamiltonian optimality clamping.
  * Section 5: Southern Europe amoxicillin
    *E. coli* optimal control regime.

## Formalization Notes

1. In Theorem 4 (`Main.tex`, line 632), the transversality condition is printed with a lowercase
   time argument $\lambda_i(t) = 0$ ($i = 1, 2$), whereas Appendix A.3 (`Main.tex`, lines 905–906)
   correctly writes the free-endpoint terminal condition $\lambda_1(T) = 0$, $\lambda_2(T) = 0$:
   `theorem4_all_t_transversality_counterexample` proves that for any $T > 0$ and $c > 0$, no
   function $\lambda$ can vanish on $[0, T]$ while satisfying the adjoint ODE.
2. In Appendix A.3 (`Main.tex`, line 907), $H = \max_{h_i \in \mathcal{U}} H$ writes $\max$ in
   place of $\min$ despite using the normal cost multiplier $+1$ in the Hamiltonian:
   `appendixA3_max_vs_min_hamiltonian_counterexample` proves that for
   $w_2, b_2 > 0$, the clamped pair of `\label{optimal_controls}` is the strictly unique minimizer
   of $H$ on $[0, 1]^2$ and is never a maximizer on $[0, 1]^2$.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2302_02280

/-! ## 1. Verification of Optimal-Control Existence Properties -/

section ExistenceProperties

/-- Nonemptiness of the admissible state-control pair set: for $T \ge 0$, nonnegative clearance
and mutation parameters, $K > 0$, and $X_0 \in \Delta_K$, there exist admissible controls
$h_1, h_2 \in \mathcal{U}$ and an absolutely continuous trajectory $X$ in $\Delta_K$ solving the
controlled dimensional AMR system on $[0, T]$ with $X(0) = X_0$. -/
theorem amrControl_property_i_nonempty {T betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ}
    {X₀ : ℝ × ℝ} (hT : 0 ≤ T) (halpha : 0 ≤ alphaBar) (hLambda : 0 ≤ Lambda)
    (hgamma : 0 ≤ gammaBar) (hq : 0 ≤ qBar) (hK : 0 < K) (hX₀ : X₀ ∈ dimSimplex K) :
    ∃ (h1 h2 : ℝ → ℝ) (X : ℝ → ℝ × ℝ),
      h1 ∈ admissibleControls T ∧ h2 ∈ admissibleControls T ∧
      AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧ (∀ t ∈ Icc 0 T, X t ∈ dimSimplex K) ∧
      (∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t,
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (X s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X
        (amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (X t)) t) := by
  have hh0 : (fun _ : ℝ ↦ (0 : ℝ)) ∈ admissibleControls T := zero_mem_admissibleControls T
  obtain ⟨X, hX_ac, hX0, hX_int, hX_ae, hX_mem, -⟩ := existsUnique_caratheodory_dimSimplex
    (betaS := betaS) (betaR := betaR) (a := a) hT halpha hLambda hgamma hq hK hX₀ hh0 hh0
  exact ⟨_, _, X, hh0, hh0, hX_ac, hX0, hX_mem, hX_int, hX_ae⟩

/-- Joint continuity, control-affine decomposition, and linear state-control bound of
`amrDimField` on $\Delta_K \times ([0, 1] \times [0, 1])$. -/
theorem amrControl_property_ii_affine_and_bounded
    (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K p.2.1 p.2.2 p.1) ∧
      (∀ (X : ℝ × ℝ) (h1 h2 : ℝ),
        amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X =
          amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0 X +
            h1 • (qBar * Lambda * X.1, -(qBar * Lambda * X.1)) +
            h2 • (a * X.2 * X.1, -(a * X.2 * X.1))) ∧
      ∃ C₀ > 0, ∀ X ∈ dimSimplex K, ∀ h1 ∈ Icc (0 : ℝ) 1, ∀ h2 ∈ Icc (0 : ℝ) 1,
        ‖amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X‖ ≤
          C₀ * (1 + ‖X‖ + ‖(h1, h2)‖) := by
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦
    amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K p.2.1 p.2.2 p.1
  have hcont : Continuous Φ := by
    have hf0 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0 p.1) :=
      (contDiff_amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0).continuous.comp
        continuous_fst
    have hg : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        p.2.1 • (qBar * Lambda * p.1.1, -(qBar * Lambda * p.1.1)) +
          p.2.2 • (a * p.1.2 * p.1.1, -(a * p.1.2 * p.1.1))) := by fun_prop
    have heq : Φ = fun p ↦ amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0 p.1 +
        (p.2.1 • (qBar * Lambda * p.1.1, -(qBar * Lambda * p.1.1)) +
          p.2.2 • (a * p.1.2 * p.1.1, -(a * p.1.2 * p.1.1))) :=
      funext fun p ↦ (amrDimField_controlAffine _ _ _ _ _ _ _ _ p.2.1 p.2.2 p.1).trans
        (add_assoc _ _ _)
    exact heq ▸ hf0.add hg
  obtain ⟨M, hM⟩ := ((isCompact_dimSimplex K).prod (isCompact_Icc.prod isCompact_Icc)
    ).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hcont, fun X h1 h2 ↦
    amrDimField_controlAffine betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X,
    max M 0 + 1, by positivity, fun X hX h1 hh1 h2 hh2 ↦ ?_⟩
  have hbnd : ‖Φ (X, (h1, h2))‖ ≤ max M 0 + 1 := by
    linarith [hM (X, (h1, h2)) ⟨hX, hh1, hh2⟩, le_max_left M 0]
  have hge1 : 1 ≤ 1 + ‖X‖ + ‖(h1, h2)‖ := by linarith [norm_nonneg X, norm_nonneg (h1, h2)]
  calc ‖amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X‖
      ≤ (max M 0 + 1) * 1 := by simpa only [Φ, mul_one] using hbnd
    _ ≤ (max M 0 + 1) * (1 + ‖X‖ + ‖(h1, h2)‖) :=
        mul_le_mul_of_nonneg_left hge1 (by positivity)

/-- Fréchet derivative of the running cost `amrCostIntegrand` with respect to the control pair
$u = (h_1, h_2)$. -/
theorem hasFDerivAt_amrCostIntegrand_controls (c w1 w2 b1 b2 R : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ amrCostIntegrand c w1 w2 b1 b2 R v.1 v.2)
      ((w1 + 2 * w2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (b1 + 2 * b2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := u)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
  have hid : (fun v : ℝ × ℝ ↦ amrCostIntegrand c w1 w2 b1 b2 R v.1 v.2) =
      fun v ↦ c * R + w1 * v.1 + w2 * (v.1 * v.1) + b1 * v.2 + b2 * (v.2 * v.2) := by
    ext v; rw [amrCostIntegrand_def]; ring
  rw [hid]
  refine ((((hasFDerivAt_const (c * R) u).add (hfst.const_mul w1)).add
    ((hfst.mul hfst).const_mul w2)).add (hsnd.const_mul b1) |>.add
    ((hsnd.mul hsnd).const_mul b2)).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_)
  simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Exact second Fréchet derivative and diagonal Hessian matrix representation
$\mathrm{diag}(2 w_2, 2 b_2)$ of the cost integrand `amrCostIntegrand` with respect to the control
variables $u = (h_1, h_2)$. -/
theorem hessian_amrCostIntegrand_controls (c w1 w2 b1 b2 R : ℝ) (u du dv : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ (w1 + 2 * w2 * v.1, b1 + 2 * b2 * v.2))
        (((2 * w2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((2 * b2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) u ∧
      fderiv ℝ (fderiv ℝ (fun v : ℝ × ℝ ↦ amrCostIntegrand c w1 w2 b1 b2 R v.1 v.2)) u du dv =
        2 * w2 * du.1 * dv.1 + 2 * b2 * du.2 * dv.2 ∧
      Matrix.mulVec (Matrix.diagonal ![2 * w2, 2 * b2]) ![du.1, du.2] =
        ![2 * w2 * du.1, 2 * b2 * du.2] := by
  have hg1 : HasFDerivAt (fun v : ℝ × ℝ ↦ w1 + 2 * w2 * v.1)
      ((2 * w2) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
    have h := HasFDerivAt.add (hasFDerivAt_const w1 u)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_mul (2 * w2))
    rwa [zero_add] at h
  have hg2 : HasFDerivAt (fun v : ℝ × ℝ ↦ b1 + 2 * b2 * v.2)
      ((2 * b2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have h := HasFDerivAt.add (hasFDerivAt_const b1 u)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul (2 * b2))
    rwa [zero_add] at h
  have hfderiv_eq : fderiv ℝ (fun v : ℝ × ℝ ↦ amrCostIntegrand c w1 w2 b1 b2 R v.1 v.2) =
      fun v ↦ (w1 + 2 * w2 * v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (b1 + 2 * b2 * v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun v ↦ (hasFDerivAt_amrCostIntegrand_controls c w1 w2 b1 b2 R v).fderiv
  have h2nd : HasFDerivAt (fderiv ℝ (fun v : ℝ × ℝ ↦ amrCostIntegrand c w1 w2 b1 b2 R v.1 v.2))
      (((2 * w2) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((2 * b2) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) u :=
    hfderiv_eq ▸ (hg1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hg2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  refine ⟨hg1.prodMk hg2, ?_, by ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]⟩
  rw [h2nd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- Strict convexity of `(h1, h2) ↦ amrCostIntegrand c w1 w2 b1 b2 R h1 h2` on
$[0, 1] \times [0, 1]$ when $w_2 > 0$ and $b_2 > 0$. -/
theorem strictConvexOn_amrCostIntegrand {c w1 w2 b1 b2 R : ℝ} (hw2 : 0 < w2) (hb2 : 0 < b2) :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun u : ℝ × ℝ ↦ amrCostIntegrand c w1 w2 b1 b2 R u.1 u.2) := by
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), fun u _ v _ huv p q hp hq hpq ↦ ?_⟩
  simp only [amrCostIntegrand_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hdiff : p * (c * R + (w1 + w2 * u.1) * u.1 + (b1 + b2 * u.2) * u.2) +
      q * (c * R + (w1 + w2 * v.1) * v.1 + (b1 + b2 * v.2) * v.2) -
      (c * R + (w1 + w2 * (p * u.1 + q * v.1)) * (p * u.1 + q * v.1) +
        (b1 + b2 * (p * u.2 + q * v.2)) * (p * u.2 + q * v.2)) =
      p * q * (w2 * (u.1 - v.1) ^ 2 + b2 * (u.2 - v.2) ^ 2) := by
    have hq_eq : q = 1 - p := eq_sub_of_add_eq' hpq; subst hq_eq; ring
  have hpos_quad : 0 < w2 * (u.1 - v.1) ^ 2 + b2 * (u.2 - v.2) ^ 2 := by
    by_cases h1 : u.1 = v.1
    · have h2 : 0 < (u.2 - v.2) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ huv (Prod.ext h1 h))
      nlinarith [sq_nonneg (u.1 - v.1)]
    · have h1' : 0 < (u.1 - v.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      nlinarith [sq_nonneg (u.2 - v.2)]
  linarith [mul_pos (mul_pos hp hq) hpos_quad]

/-- Convexity of `(h1, h2) ↦ amrCostIntegrand c w1 w2 b1 b2 R h1 h2` on $[0, 1] \times [0, 1]$
when $w_2 > 0$ and $b_2 > 0$. -/
theorem convexOn_amrCostIntegrand {c w1 w2 b1 b2 R : ℝ} (hw2 : 0 < w2) (hb2 : 0 < b2) :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun u : ℝ × ℝ ↦ amrCostIntegrand c w1 w2 b1 b2 R u.1 u.2) :=
  (strictConvexOn_amrCostIntegrand hw2 hb2).convexOn

/-- Quadratic coercivity of `amrCostIntegrand` ($\delta = 2 > 1$) under nonnegative linear weights
and resistant bacterial density, with $k_1 = \min\{w_2, b_2\} > 0$ and any $k_2 > 0$. -/
theorem amrCostIntegrand_ge_quadratic_of_nonneg {c w1 w2 b1 b2 R k2 h1 h2 : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hw1 : 0 ≤ w1) (hb1 : 0 ≤ b1) (hw2 : 0 < w2) (hb2 : 0 < b2)
    (hk2 : 0 < k2) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1) :
    let k1 : ℝ := min w2 b2
    0 < k1 ∧ k1 * (h1 ^ 2 + h2 ^ 2) - k2 ≤ amrCostIntegrand c w1 w2 b1 b2 R h1 h2 ∧
      k1 * ‖WithLp.toLp 2 (h1, h2)‖ ^ 2 - k2 ≤ amrCostIntegrand c w1 w2 b1 b2 R h1 h2 := by
  intro k1
  have h1_le := mul_le_mul_of_nonneg_right (min_le_left w2 b2) (sq_nonneg h1)
  have h2_le := mul_le_mul_of_nonneg_right (min_le_right w2 b2) (sq_nonneg h2)
  have hcoerc : k1 * (h1 ^ 2 + h2 ^ 2) - k2 ≤ amrCostIntegrand c w1 w2 b1 b2 R h1 h2 := by
    rw [amrCostIntegrand_def]
    nlinarith [mul_nonneg hc hR, mul_nonneg hw1 hh1.1, mul_nonneg hb1 hh2.1]
  have hnorm : ‖WithLp.toLp 2 (h1, h2)‖ ^ 2 = h1 ^ 2 + h2 ^ 2 := by
    simp [WithLp.prod_norm_sq_eq_of_L2]
  exact ⟨lt_min hw2 hb2, hcoerc, hnorm.symm ▸ hcoerc⟩

/-- General quadratic coercivity of `amrCostIntegrand` ($\delta = 2 > 1$) on $\Delta_K$ for
arbitrary real weights $c, w_1, b_1 \in \mathbb{R}$, $w_2, b_2 > 0$, and $K > 0$, with explicit
constants $k_1 = \min\{w_2, b_2\} > 0$ and $k_2 = |c| K + |w_1| + |b_1| + 1 > 0$. -/
theorem amrCostIntegrand_ge_quadratic_on_simplex (c w1 b1 : ℝ) {w2 b2 K h1 h2 : ℝ} {X : ℝ × ℝ}
    (hw2 : 0 < w2) (hb2 : 0 < b2) (hK : 0 < K) (hX : X ∈ dimSimplex K)
    (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1) :
    let k1 : ℝ := min w2 b2
    let k2 : ℝ := |c| * K + |w1| + |b1| + 1
    0 < k1 ∧ 0 < k2 ∧
      k1 * (h1 ^ 2 + h2 ^ 2) - k2 ≤ amrCostIntegrand c w1 w2 b1 b2 X.2 h1 h2 ∧
      k1 * ‖WithLp.toLp 2 (h1, h2)‖ ^ 2 - k2 ≤ amrCostIntegrand c w1 w2 b1 b2 X.2 h1 h2 := by
  intro k1 k2
  rw [mem_dimSimplex_iff] at hX
  have hcR : -(|c| * K) ≤ c * X.2 := neg_le_of_abs_le <| by
    rw [abs_mul, abs_of_nonneg hX.2.1]
    exact mul_le_mul_of_nonneg_left (by linarith [hX.1, hX.2.2]) (abs_nonneg c)
  have hw1h : -|w1| ≤ w1 * h1 := neg_le_of_abs_le <| by
    rw [abs_mul, abs_of_nonneg hh1.1]; exact mul_le_of_le_one_right (abs_nonneg w1) hh1.2
  have hb1h : -|b1| ≤ b1 * h2 := neg_le_of_abs_le <| by
    rw [abs_mul, abs_of_nonneg hh2.1]; exact mul_le_of_le_one_right (abs_nonneg b1) hh2.2
  have h1_le := mul_le_mul_of_nonneg_right (min_le_left w2 b2) (sq_nonneg h1)
  have h2_le := mul_le_mul_of_nonneg_right (min_le_right w2 b2) (sq_nonneg h2)
  have hcoerc : k1 * (h1 ^ 2 + h2 ^ 2) - k2 ≤ amrCostIntegrand c w1 w2 b1 b2 X.2 h1 h2 := by
    rw [amrCostIntegrand_def]; dsimp only [k2]; linarith
  have hnorm : ‖WithLp.toLp 2 (h1, h2)‖ ^ 2 = h1 ^ 2 + h2 ^ 2 := by
    simp [WithLp.prod_norm_sq_eq_of_L2]
  exact ⟨lt_min hw2 hb2, by positivity, hcoerc, hnorm.symm ▸ hcoerc⟩

end ExistenceProperties

/-! ## 2. Pontryagin Hamiltonian, Adjoint System, and Box-Clamped Control Laws -/

section HamiltonianAndAdjoint

/-- Pontryagin Hamiltonian for the dimensional AMR optimal control problem with state
$X = (S, R)$, controls $(h_1, h_2)$, and adjoint vector $\lambda = (\lambda_1, \lambda_2)$. -/
noncomputable def amrHamiltonian (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) : ℝ :=
  c * X.2 + (w1 + w2 * h1) * h1 + (b1 + b2 * h2) * h2 +
    (betaS * X.1 * (1 - (X.1 + X.2) / K) - (alphaBar * Lambda + gammaBar) * X.1 -
      (1 - h1) * qBar * Lambda * X.1 - (1 - h2) * a * X.2 * X.1) * lam.1 +
    (betaR * X.2 * (1 - (X.1 + X.2) / K) + (1 - h1) * qBar * Lambda * X.1 +
      (1 - h2) * a * X.2 * X.1 - gammaBar * X.2) * lam.2

/-- Defining equality for `amrHamiltonian`. -/
theorem amrHamiltonian_def (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) :
    amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K =
      fun X h1 h2 lam ↦ c * X.2 + (w1 + w2 * h1) * h1 + (b1 + b2 * h2) * h2 +
        (betaS * X.1 * (1 - (X.1 + X.2) / K) - (alphaBar * Lambda + gammaBar) * X.1 -
          (1 - h1) * qBar * Lambda * X.1 - (1 - h2) * a * X.2 * X.1) * lam.1 +
        (betaR * X.2 * (1 - (X.1 + X.2) / K) + (1 - h1) * qBar * Lambda * X.1 +
          (1 - h2) * a * X.2 * X.1 - gammaBar * X.2) * lam.2 := by rfl

@[simp, grind =]
theorem amrHamiltonian_apply (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam =
      c * X.2 + (w1 + w2 * h1) * h1 + (b1 + b2 * h2) * h2 +
        (betaS * X.1 * (1 - (X.1 + X.2) / K) - (alphaBar * Lambda + gammaBar) * X.1 -
          (1 - h1) * qBar * Lambda * X.1 - (1 - h2) * a * X.2 * X.1) * lam.1 +
        (betaR * X.2 * (1 - (X.1 + X.2) / K) + (1 - h1) * qBar * Lambda * X.1 +
          (1 - h2) * a * X.2 * X.1 - gammaBar * X.2) * lam.2 := by rfl

/-- Decomposition of `amrHamiltonian` into `amrCostIntegrand` plus the Euclidean pairing of
`amrDimField` with the adjoint vector $\lambda$. -/
theorem amrHamiltonian_eq_cost_add_field
    (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam =
      amrCostIntegrand c w1 w2 b1 b2 X.2 h1 h2 +
        (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X).1 * lam.1 +
        (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X).2 * lam.2 := by
  rw [amrHamiltonian_apply, amrCostIntegrand_def, amrDimField_fst, amrDimField_snd]

/-- Bridge between `amrHamiltonian` and `Dynamics.pontryaginHamiltonian` on `WithLp 2 (ℝ × ℝ)`. -/
theorem amrHamiltonian_eq_pontryaginHamiltonian
    (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (t : ℝ) (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam =
      Dynamics.pontryaginHamiltonian
        (fun _ (z : WithLp 2 (ℝ × ℝ)) (w : WithLp 2 (ℝ × ℝ)) ↦
          WithLp.toLp 2 (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K
            (WithLp.ofLp w).1 (WithLp.ofLp w).2 (WithLp.ofLp z)))
        (fun _ (z : WithLp 2 (ℝ × ℝ)) (w : WithLp 2 (ℝ × ℝ)) ↦
          amrCostIntegrand c w1 w2 b1 b2 (WithLp.ofLp z).2 (WithLp.ofLp w).1
            (WithLp.ofLp w).2)
        t (WithLp.toLp 2 X) (WithLp.toLp 2 lam) (WithLp.toLp 2 (h1, h2)) := by
  rw [Dynamics.pontryaginHamiltonian_apply, WithLp.prod_inner_apply,
    amrHamiltonian_eq_cost_add_field]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Adjoint vector field $(\dot{\lambda}_1, \dot{\lambda}_2) = (-\partial H / \partial S,
-\partial H / \partial R)$ for the dimensional AMR optimal control problem. -/
noncomputable def amrAdjointField (c betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) : ℝ × ℝ :=
  (-betaS * lam.1 + (betaS / K) * (2 * X.1 + X.2) * lam.1 +
      (alphaBar * Lambda + gammaBar) * lam.1 - (1 - h1) * qBar * Lambda * (lam.2 - lam.1) -
      (1 - h2) * a * X.2 * (lam.2 - lam.1) + (betaR * X.2 / K) * lam.2,
   -c - betaR * lam.2 + (betaS * X.1 / K) * lam.1 + (betaR / K) * (X.1 + 2 * X.2) * lam.2 -
      (1 - h2) * a * X.1 * (lam.2 - lam.1) + gammaBar * lam.2)

/-- Defining equality for `amrAdjointField`. -/
theorem amrAdjointField_def (c betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam =
      (-betaS * lam.1 + (betaS / K) * (2 * X.1 + X.2) * lam.1 +
          (alphaBar * Lambda + gammaBar) * lam.1 - (1 - h1) * qBar * Lambda * (lam.2 - lam.1) -
          (1 - h2) * a * X.2 * (lam.2 - lam.1) + (betaR * X.2 / K) * lam.2,
       -c - betaR * lam.2 + (betaS * X.1 / K) * lam.1 + (betaR / K) * (X.1 + 2 * X.2) * lam.2 -
          (1 - h2) * a * X.1 * (lam.2 - lam.1) + gammaBar * lam.2) := by rfl

@[simp, grind =]
theorem amrAdjointField_fst (c betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam).1 =
      -betaS * lam.1 + (betaS / K) * (2 * X.1 + X.2) * lam.1 +
        (alphaBar * Lambda + gammaBar) * lam.1 - (1 - h1) * qBar * Lambda * (lam.2 - lam.1) -
        (1 - h2) * a * X.2 * (lam.2 - lam.1) + (betaR * X.2 / K) * lam.2 := by rfl

@[simp, grind =]
theorem amrAdjointField_snd (c betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam).2 =
      -c - betaR * lam.2 + (betaS * X.1 / K) * lam.1 + (betaR / K) * (X.1 + 2 * X.2) * lam.2 -
        (1 - h2) * a * X.1 * (lam.2 - lam.1) + gammaBar * lam.2 := by rfl

/-- Planar Fréchet derivative of `amrHamiltonian` with respect to the state $X = (S, R)$, equal to
$-\dot{\lambda}_1\, dS - \dot{\lambda}_2\, dR$. -/
theorem hasFDerivAt_amrHamiltonian_state
    (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    HasFDerivAt
      (fun Y : ℝ × ℝ ↦
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K Y h1 h2 lam)
      ((-(amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam).1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam).2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) X := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := X)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := X)
  let c₀ : ℝ := (w1 + w2 * h1) * h1 + (b1 + b2 * h2) * h2
  let cS : ℝ := (betaS - (alphaBar * Lambda + gammaBar) - (1 - h1) * qBar * Lambda) * lam.1 +
    (1 - h1) * qBar * Lambda * lam.2
  let cR : ℝ := c + (betaR - gammaBar) * lam.2
  let cS2 : ℝ := -(betaS * K⁻¹ * lam.1)
  let cR2 : ℝ := -(betaR * K⁻¹ * lam.2)
  let cSR : ℝ := -((betaS * K⁻¹ + (1 - h2) * a) * lam.1) + (-(betaR * K⁻¹) + (1 - h2) * a) * lam.2
  have hid : (fun Y : ℝ × ℝ ↦
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K Y h1 h2 lam) =
      fun Y ↦ c₀ + cS * Y.1 + cR * Y.2 + cS2 * (Y.1 * Y.1) + cR2 * (Y.2 * Y.2) +
        cSR * (Y.1 * Y.2) := by
    ext Y; simp only [amrHamiltonian_apply, div_eq_mul_inv, c₀, cS, cR, cS2, cR2, cSR]; ring
  rw [hid]
  refine (((((hasFDerivAt_const c₀ X).add (hfst.const_mul cS)).add (hsnd.const_mul cR)).add
    ((hfst.mul hfst).const_mul cS2)).add ((hsnd.mul hsnd).const_mul cR2) |>.add
    ((hfst.mul hsnd).const_mul cSR)).congr_fderiv (ContinuousLinearMap.ext fun dX ↦ ?_)
  rw [amrAdjointField_fst, amrAdjointField_snd]
  simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, div_eq_mul_inv, cS, cR, cS2, cR2, cSR]; ring

/-- Partial derivative identity $\partial H / \partial S = -\dot{\lambda}_1$. -/
theorem hasDerivAt_amrHamiltonian_fst
    (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    HasDerivAt
      (fun S ↦ amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        (S, X.2) h1 h2 lam)
      (-(amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam).1) X.1 := by
  have hc := (hasFDerivAt_amrHamiltonian_state c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar
    qBar a K X h1 h2 lam).comp_hasDerivAt X.1
      ((hasDerivAt_id X.1).prodMk (hasDerivAt_const X.1 X.2))
  simpa only [Function.comp_def, id_eq, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero] using hc

/-- Partial derivative identity $\partial H / \partial R = -\dot{\lambda}_2$. -/
theorem hasDerivAt_amrHamiltonian_snd
    (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    HasDerivAt
      (fun R ↦ amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        (X.1, R) h1 h2 lam)
      (-(amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam).2) X.2 := by
  have hc := (hasFDerivAt_amrHamiltonian_state c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar
    qBar a K X h1 h2 lam).comp_hasDerivAt X.2
      ((hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2))
  simpa only [Function.comp_def, id_eq, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_add] using hc

/-- Box-clamped Pontryagin mutation-prevention control law
$h_1^* = \min\{\max\{0, (-w_1 - \bar{q}\Lambda S(\lambda_1 - \lambda_2)) / (2 w_2)\}, 1\}$. -/
noncomputable def amrOptimalControl1 (w1 w2 qBar Lambda S lam1 lam2 : ℝ) : ℝ :=
  min (max 0 ((-w1 - qBar * Lambda * S * (lam1 - lam2)) / (2 * w2))) 1

/-- Defining equality for `amrOptimalControl1`. -/
theorem amrOptimalControl1_def (w1 w2 qBar Lambda : ℝ) :
    amrOptimalControl1 w1 w2 qBar Lambda =
      fun S lam1 lam2 ↦ min (max 0 ((-w1 - qBar * Lambda * S * (lam1 - lam2)) / (2 * w2))) 1 := by
  rfl

@[simp, grind =]
theorem amrOptimalControl1_apply (w1 w2 qBar Lambda S lam1 lam2 : ℝ) :
    amrOptimalControl1 w1 w2 qBar Lambda S lam1 lam2 =
      min (max 0 ((-w1 - qBar * Lambda * S * (lam1 - lam2)) / (2 * w2))) 1 := by rfl

private lemma continuous_amrOptimalControl1 (w1 w2 qBar Lambda : ℝ) :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      amrOptimalControl1 w1 w2 qBar Lambda z.1.1 z.2.1 z.2.2) := by
  unfold amrOptimalControl1; fun_prop

/-- Box-clamped Pontryagin HGT-prevention control law
$h_2^* = \min\{\max\{0, (-b_1 - a R S(\lambda_1 - \lambda_2)) / (2 b_2)\}, 1\}$. -/
noncomputable def amrOptimalControl2 (b1 b2 a S R lam1 lam2 : ℝ) : ℝ :=
  min (max 0 ((-b1 - a * R * S * (lam1 - lam2)) / (2 * b2))) 1

/-- Defining equality for `amrOptimalControl2`. -/
theorem amrOptimalControl2_def (b1 b2 a : ℝ) :
    amrOptimalControl2 b1 b2 a =
      fun S R lam1 lam2 ↦ min (max 0 ((-b1 - a * R * S * (lam1 - lam2)) / (2 * b2))) 1 := by rfl

@[simp, grind =]
theorem amrOptimalControl2_apply (b1 b2 a S R lam1 lam2 : ℝ) :
    amrOptimalControl2 b1 b2 a S R lam1 lam2 =
      min (max 0 ((-b1 - a * R * S * (lam1 - lam2)) / (2 * b2))) 1 := by rfl

private lemma continuous_amrOptimalControl2 (b1 b2 a : ℝ) :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      amrOptimalControl2 b1 b2 a z.1.1 z.1.2 z.2.1 z.2.2) := by
  unfold amrOptimalControl2; fun_prop

/-- For $w_2 > 0$ and $b_2 > 0$, the clamped control pair
`(amrOptimalControl1 ..., amrOptimalControl2 ...)` belongs to $[0, 1] \times [0, 1]$, satisfies a
quantitative strong-convexity bound, and is the strictly unique global minimizer of
`(h1, h2) ↦ amrHamiltonian ... X h1 h2 lam` over $[0, 1] \times [0, 1]$. -/
theorem isUniqueMinOn_amrHamiltonian_controls
    (c w1 b1 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) {w2 b2 : ℝ}
    (hw2 : 0 < w2) (hb2 : 0 < b2) (X lam : ℝ × ℝ) :
    let h1_opt := amrOptimalControl1 w1 w2 qBar Lambda X.1 lam.1 lam.2
    let h2_opt := amrOptimalControl2 b1 b2 a X.1 X.2 lam.1 lam.2
    (h1_opt, h2_opt) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (∀ h1 ∈ Icc (0 : ℝ) 1, ∀ h2 ∈ Icc (0 : ℝ) 1,
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
            X h1_opt h2_opt lam + w2 * (h1 - h1_opt) ^ 2 + b2 * (h2 - h2_opt) ^ 2 ≤
          amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
            X h1 h2 lam) ∧
      IsMinOn (fun u : ℝ × ℝ ↦
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X u.1 u.2 lam)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h1_opt, h2_opt) ∧
      ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X u.1 u.2 lam ≤
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          X h1_opt h2_opt lam → u = (h1_opt, h2_opt) := by
  intro h1_opt h2_opt
  let B1 : ℝ := w1 + qBar * Lambda * X.1 * (lam.1 - lam.2)
  let B2 : ℝ := b1 + a * X.2 * X.1 * (lam.1 - lam.2)
  obtain ⟨h1_mem, h1_str, -⟩ := ODE.unique_min_quadratic_coeff_Icc_zero_one (B := B1) hw2
  obtain ⟨h2_mem, h2_str, -⟩ := ODE.unique_min_quadratic_coeff_Icc_zero_one (B := B2) hb2
  have heq1 : min (max 0 (-B1 / (2 * w2))) 1 = h1_opt := by
    dsimp only [h1_opt, B1]; rw [amrOptimalControl1_apply]; ring_nf
  have heq2 : min (max 0 (-B2 / (2 * b2))) 1 = h2_opt := by
    dsimp only [h2_opt, B2]; rw [amrOptimalControl2_apply]; ring_nf
  rw [heq1] at h1_mem h1_str; rw [heq2] at h2_mem h2_str
  have hdecomp (h1 h2 : ℝ) :
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam =
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X 0 0 lam +
          (w2 * h1 ^ 2 + B1 * h1) + (b2 * h2 ^ 2 + B2 * h2) := by
    simp only [amrHamiltonian_apply, B1, B2]; ring
  have hstrong : ∀ h1 ∈ Icc (0 : ℝ) 1, ∀ h2 ∈ Icc (0 : ℝ) 1,
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          X h1_opt h2_opt lam + w2 * (h1 - h1_opt) ^ 2 + b2 * (h2 - h2_opt) ^ 2 ≤
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          X h1 h2 lam := by
    intro h1 hh1 h2 hh2
    rw [hdecomp h1_opt h2_opt, hdecomp h1 h2]; linarith [h1_str h1 hh1, h2_str h2 hh2]
  have hmin : IsMinOn (fun u : ℝ × ℝ ↦
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X u.1 u.2 lam)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h1_opt, h2_opt) :=
    isMinOn_iff.mpr fun ⟨h1, h2⟩ ⟨hh1, hh2⟩ ↦ by
      dsimp only
      linarith [hstrong h1 hh1 h2 hh2, mul_nonneg hw2.le (sq_nonneg (h1 - h1_opt)),
        mul_nonneg hb2.le (sq_nonneg (h2 - h2_opt))]
  refine ⟨⟨h1_mem, h2_mem⟩, hstrong, hmin, fun ⟨h1, h2⟩ ⟨hh1, hh2⟩ hle ↦ ?_⟩
  have hsq : w2 * (h1 - h1_opt) ^ 2 + b2 * (h2 - h2_opt) ^ 2 ≤ 0 :=
    by linarith [hstrong h1 hh1 h2 hh2]
  have hsq1 : (h1 - h1_opt) ^ 2 = 0 := by
    nlinarith [sq_nonneg (h1 - h1_opt), sq_nonneg (h2 - h2_opt)]
  have hsq2 : (h2 - h2_opt) ^ 2 = 0 := by
    nlinarith [sq_nonneg (h1 - h1_opt), sq_nonneg (h2 - h2_opt)]
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2))

end HamiltonianAndAdjoint

/-! ## 3. Optimal Control Existence, Pontryagin Necessary Conditions, and Classical Bootstrap -/

section OptimalControlExistenceAndPontryagin

private abbrev E2 : Type := WithLp 2 (ℝ × ℝ)
private noncomputable def e2 : E2 ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
private lemma e2_apply (x : E2) : e2 x = WithLp.ofLp x := rfl
private lemma e2_symm_apply (X : ℝ × ℝ) : e2.symm X = WithLp.toLp 2 X := rfl
private def controlBox : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private noncomputable def controlBoxLp : Set E2 := e2.symm '' controlBox

private lemma mem_controlBoxLp_iff (u : E2) : u ∈ controlBoxLp ↔ e2 u ∈ controlBox :=
  ⟨fun ⟨v, hv, hvu⟩ ↦ by rwa [← hvu, e2.apply_symm_apply],
   fun hu ↦ ⟨e2 u, hu, e2.symm_apply_apply u⟩⟩

private lemma controlBoxLp_props :
    controlBoxLp.Nonempty ∧ IsClosed controlBoxLp ∧ Convex ℝ controlBoxLp ∧
      IsBounded controlBoxLp := by
  have hne : controlBox.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hcomp_lp : IsCompact controlBoxLp :=
    (isCompact_Icc.prod isCompact_Icc).image e2.symm.continuous
  exact ⟨hne.image _, hcomp_lp.isClosed,
    ((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_image e2.symm.toLinearMap, hcomp_lp.isBounded⟩

private lemma isAdmissibleControlOn_controlBoxLp_iff {T : ℝ} (h1 h2 : ℝ → ℝ) :
    ODE.IsAdmissibleControlOn controlBoxLp 0 T (fun t ↦ e2.symm (h1 t, h2 t)) ↔
      h1 ∈ admissibleControls T ∧ h2 ∈ admissibleControls T := by
  rw [ODE.isAdmissibleControlOn_iff, mem_admissibleControls_iff, mem_admissibleControls_iff]
  constructor
  · rintro ⟨hm, hmem⟩
    have hm_prod : AEMeasurable (fun t ↦ (h1 t, h2 t)) (volume.restrict (Icc 0 T)) := by
      simpa only [Function.comp_def, e2.apply_symm_apply] using
        e2.continuous.measurable.comp_aemeasurable hm
    refine ⟨⟨measurable_fst.comp_aemeasurable hm_prod, fun t ht ↦ ?_⟩,
      ⟨measurable_snd.comp_aemeasurable hm_prod, fun t ht ↦ ?_⟩⟩ <;>
      { have h := (mem_controlBoxLp_iff _).mp (hmem t ht)
        rw [e2.apply_symm_apply] at h; first | exact h.1 | exact h.2 }
  · rintro ⟨⟨hm1, hb1⟩, ⟨hm2, hb2⟩⟩
    refine ⟨e2.symm.continuous.measurable.comp_aemeasurable (hm1.prodMk hm2), fun t ht ↦ ?_⟩
    rw [mem_controlBoxLp_iff, e2.apply_symm_apply]; exact ⟨hb1 t ht, hb2 t ht⟩

private lemma coords_admissible_of_controlBoxLp {T : ℝ} {u : ℝ → E2}
    (hu : ODE.IsAdmissibleControlOn controlBoxLp 0 T u) :
    (fun t ↦ (e2 (u t)).1) ∈ admissibleControls T ∧
      (fun t ↦ (e2 (u t)).2) ∈ admissibleControls T := by
  rw [← isAdmissibleControlOn_controlBoxLp_iff]
  simpa only [Prod.mk.eta, e2.symm_apply_apply] using hu

private noncomputable def amrDriftLp
    (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) (x : E2) : E2 :=
  e2.symm (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0 (e2 x))

private noncomputable def amrControlOpLp (qBar Lambda a : ℝ) (x : E2) : E2 →L[ℝ] E2 :=
  (qBar * Lambda * (e2 x).1) • (WithLp.fstL 2 ℝ ℝ ℝ).smulRight (e2.symm (1, -1)) +
    (a * (e2 x).2 * (e2 x).1) • (WithLp.sndL 2 ℝ ℝ ℝ).smulRight (e2.symm (1, -1))

private noncomputable def amrStateCostLp (c : ℝ) (x : E2) : ℝ := c * (e2 x).2

private noncomputable def amrControlCostLp (w1 w2 b1 b2 : ℝ) (u : E2) : ℝ :=
  (w1 + w2 * (e2 u).1) * (e2 u).1 + (b1 + b2 * (e2 u).2) * (e2 u).2

private lemma amrDriftLp_add_controlOpLp
    (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) (x u : E2) :
    amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K x +
        amrControlOpLp qBar Lambda a x u =
      e2.symm (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K
        (e2 u).1 (e2 u).2 (e2 x)) := by
  apply e2.injective
  rw [map_add, e2.apply_symm_apply,
    amrDimField_controlAffine _ _ _ _ _ _ _ _ (e2 u).1 (e2 u).2 (e2 x)]
  dsimp only [amrDriftLp, amrControlOpLp]; rw [e2.apply_symm_apply]
  ext <;> simp [e2_apply, e2_symm_apply] <;> ring

private lemma amrStateCostLp_add_controlCostLp (c w1 w2 b1 b2 : ℝ) (x u : E2) :
    amrStateCostLp c x + amrControlCostLp w1 w2 b1 b2 u =
      amrCostIntegrand c w1 w2 b1 b2 (e2 x).2 (e2 u).1 (e2 u).2 := by
  rw [amrCostIntegrand_def]; dsimp only [amrStateCostLp, amrControlCostLp]; ring

private lemma contDiff_amrDriftLp (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) :
    ContDiff ℝ ⊤ (amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K) :=
  (e2.symm : ℝ × ℝ →L[ℝ] E2).contDiff.comp
    ((contDiff_amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0).comp
      (e2 : E2 →L[ℝ] ℝ × ℝ).contDiff)

private lemma contDiff_amrControlOpLp (qBar Lambda a : ℝ) :
    ContDiff ℝ ⊤ (amrControlOpLp qBar Lambda a) := by
  have hx1 : ContDiff ℝ ⊤ (fun x : E2 ↦ (e2 x).1) :=
    contDiff_fst.comp (e2 : E2 →L[ℝ] ℝ × ℝ).contDiff
  have hx2 : ContDiff ℝ ⊤ (fun x : E2 ↦ (e2 x).2) :=
    contDiff_snd.comp (e2 : E2 →L[ℝ] ℝ × ℝ).contDiff
  exact ((contDiff_const.mul hx1).smul contDiff_const).add
    (((contDiff_const.mul hx2).mul hx1).smul contDiff_const)

private lemma contDiff_amrTotalFieldLp (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) :
    ContDiff ℝ 1 (fun z : E2 × E2 ↦
      amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K z.1 +
        amrControlOpLp qBar Lambda a z.1 z.2) := by
  let evalCLM : (E2 →L[ℝ] E2) →L[ℝ] E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ (E2 →L[ℝ] E2)
  exact (((contDiff_amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K).of_le
      (by simp)).comp contDiff_fst).add
    (evalCLM.isBoundedBilinearMap.contDiff.comp
      ((((contDiff_amrControlOpLp qBar Lambda a).of_le (by simp)).comp contDiff_fst).prodMk
        contDiff_snd))

private lemma contDiff_amrCostLp (c w1 w2 b1 b2 : ℝ) :
    ContDiff ℝ ⊤ (fun z : E2 × E2 ↦ amrStateCostLp c z.1 + amrControlCostLp w1 w2 b1 b2 z.2) := by
  have hx2 : ContDiff ℝ ⊤ (fun z : E2 × E2 ↦ (e2 z.1).2) :=
    contDiff_snd.comp ((e2 : E2 →L[ℝ] ℝ × ℝ).contDiff.comp contDiff_fst)
  have hu1 : ContDiff ℝ ⊤ (fun z : E2 × E2 ↦ (e2 z.2).1) :=
    contDiff_fst.comp ((e2 : E2 →L[ℝ] ℝ × ℝ).contDiff.comp contDiff_snd)
  have hu2 : ContDiff ℝ ⊤ (fun z : E2 × E2 ↦ (e2 z.2).2) :=
    contDiff_snd.comp ((e2 : E2 →L[ℝ] ℝ × ℝ).contDiff.comp contDiff_snd)
  exact (contDiff_const.mul hx2).add
    (((contDiff_const.add (contDiff_const.mul hu1)).mul hu1).add
      ((contDiff_const.add (contDiff_const.mul hu2)).mul hu2))

private lemma convexOn_amrControlCostLp {w1 w2 b1 b2 : ℝ} (hw2 : 0 < w2) (hb2 : 0 < b2) :
    ConvexOn ℝ controlBoxLp (amrControlCostLp w1 w2 b1 b2) := by
  have hconv0 := convexOn_amrCostIntegrand (c := 0) (w1 := w1) (b1 := b1) (R := 0) hw2 hb2
  refine ⟨controlBoxLp_props.2.2.1, fun u hu v hv p q hp hq hpq ↦ ?_⟩
  have h := hconv0.2 ((mem_controlBoxLp_iff u).mp hu) ((mem_controlBoxLp_iff v).mp hv) hp hq hpq
  have heq (w : E2) : amrCostIntegrand 0 w1 w2 b1 b2 0 (e2 w).1 (e2 w).2 =
      amrControlCostLp w1 w2 b1 b2 w := by
    rw [amrCostIntegrand_def]; dsimp only [amrControlCostLp]; ring
  rw [← heq (p • u + q • v), ← heq u, ← heq v, map_add, map_smul, map_smul]; exact h

private lemma stateSolLp_iff {t₁ : ℝ} (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X₀ : ℝ × ℝ) (X : ℝ → ℝ × ℝ) (h1 h2 : ℝ → ℝ) :
    (∀ t ∈ Icc 0 t₁, e2.symm (X t) = e2.symm X₀ + ∫ s in (0 : ℝ)..t,
        (amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K (e2.symm (X s)) +
          amrControlOpLp qBar Lambda a (e2.symm (X s)) (e2.symm (h1 s, h2 s)))) ↔
      ∀ t ∈ Icc 0 t₁, X t = X₀ + ∫ s in (0 : ℝ)..t,
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (X s) := by
  constructor <;> intro hsol t ht
  · have h1_eq := congrArg e2 (hsol t ht)
    rw [e2.apply_symm_apply, map_add, e2.apply_symm_apply, ← e2.intervalIntegral_comp_comm]
      at h1_eq
    refine h1_eq.trans (congrArg (X₀ + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
    simp only [amrDriftLp_add_controlOpLp, e2.apply_symm_apply, amrDimControlField_apply]
  · have h1_eq := congrArg e2.symm (hsol t ht)
    rw [map_add, ← e2.symm.intervalIntegral_comp_comm] at h1_eq
    refine h1_eq.trans (congrArg (e2.symm X₀ + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
    simp only [amrDriftLp_add_controlOpLp, e2.apply_symm_apply, amrDimControlField_apply]

private lemma costLp_eq_amrCostFunctional (T c w1 w2 b1 b2 : ℝ)
    (X : ℝ → ℝ × ℝ) (h1 h2 : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..T, (amrStateCostLp c (e2.symm (X t)) +
        amrControlCostLp w1 w2 b1 b2 (e2.symm (h1 t, h2 t)))) =
      amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X t).2) h1 h2 := by
  rw [amrCostFunctional_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [amrStateCostLp_add_controlCostLp, e2.apply_symm_apply, e2.apply_symm_apply]

private lemma adjoint_add_gradient_amrLp_eq
    (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) (x u p : E2) :
    let f := amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K
    let G := amrControlOpLp qBar Lambda a
    let L : E2 × E2 → ℝ := fun z ↦ amrStateCostLp c z.1 + amrControlCostLp w1 w2 b1 b2 z.2
    (fderiv ℝ (fun x' ↦ f x' + G x' u) x).adjoint p + gradient (fun x' ↦ L (x', u)) x =
      e2.symm (-amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
        (e2 x) (e2 u).1 (e2 u).2 (e2 p)) := by
  intro f G L
  let F : E2 × E2 → E2 := fun z ↦ f z.1 + G z.1 z.2
  have hdL : DifferentiableAt ℝ (fun x' ↦ L (x', u)) x :=
    ((((contDiff_amrCostLp c w1 w2 b1 b2).of_le (by simp)).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const u))) x
  have hdF : DifferentiableAt ℝ (fun x' ↦ F (x', u)) x :=
    (((contDiff_amrTotalFieldLp betaS betaR alphaBar Lambda gammaBar qBar a K).differentiable
      one_ne_zero).comp (differentiable_id.prodMk (differentiable_const u))) x
  have hH_lp : HasFDerivAt
      (fun x' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w)) (fun _ y w ↦ L (y, w))
        (0 : ℝ) x' p u)
      (InnerProductSpace.toDual ℝ E2 (gradient (fun x' ↦ L (x', u)) x) +
        (innerSL ℝ p).comp (fderiv ℝ (fun x' ↦ F (x', u)) x)) x := by
    convert hdL.hasGradientAt.hasFDerivAt.add
      ((innerSL ℝ p).hasFDerivAt.comp x hdF.hasFDerivAt) using 1
    ext x'; exact Dynamics.pontryaginHamiltonian_apply _ _ (0 : ℝ) x' p u
  have hH_coord := (hasFDerivAt_amrHamiltonian_state c w1 w2 b1 b2 betaS betaR alphaBar Lambda
    gammaBar qBar a K (e2 x) (e2 u).1 (e2 u).2 (e2 p)).comp x (e2 : E2 →L[ℝ] ℝ × ℝ).hasFDerivAt
  have hfun_eq :
      (fun x' : E2 ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w)) (fun _ y w ↦ L (y, w))
        (0 : ℝ) x' p u) =
      fun x' ↦ amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        (e2 x') (e2 u).1 (e2 u).2 (e2 p) := by
    ext x'; rw [amrHamiltonian_eq_pontryaginHamiltonian _ _ _ _ _ _ _ _ _ _ _ _ _ (0 : ℝ)]
    simp only [Dynamics.pontryaginHamiltonian_apply, F, L, f, G, amrDriftLp_add_controlOpLp,
      amrStateCostLp_add_controlCostLp, e2_apply, e2_symm_apply, WithLp.toLp_ofLp]
  rw [hfun_eq] at hH_lp
  have hD_eq := hH_lp.unique hH_coord
  refine ext_inner_right ℝ fun dx ↦ ?_
  have hdx := ContinuousLinearMap.ext_iff.mp hD_eq dx
  simp only [add_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, ContinuousLinearEquiv.coe_coe, F] at hdx
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, add_comm, hdx,
    WithLp.prod_inner_apply]
  simp only [e2_symm_apply, e2_apply, RCLike.inner_apply, conj_trivial, Prod.fst_neg,
    Prod.snd_neg]
  ring

private lemma adjointSolLp_iff
    (T c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ → ℝ × ℝ) (h1 h2 : ℝ → ℝ) (mu : ℝ → ℝ × ℝ) :
    (∀ t ∈ Icc 0 T, e2.symm (mu t) = ∫ s in t..T,
        ((fderiv ℝ (fun x ↦ amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K x +
            amrControlOpLp qBar Lambda a x (e2.symm (h1 s, h2 s))) (e2.symm (X s))).adjoint
            (e2.symm (mu s)) +
          gradient (fun x ↦ amrStateCostLp c x +
            amrControlCostLp w1 w2 b1 b2 (e2.symm (h1 s, h2 s))) (e2.symm (X s)))) ↔
      ∀ t ∈ Icc 0 T, mu t = -∫ s in t..T,
        amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X s) (h1 s) (h2 s) (mu s) := by
  constructor <;> intro hsol t ht
  · have h1_eq := congrArg e2 (hsol t ht)
    rw [e2.apply_symm_apply, ← e2.intervalIntegral_comp_comm] at h1_eq
    rw [h1_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [adjoint_add_gradient_amrLp_eq, map_neg, e2.apply_symm_apply]
  · have h1_eq := congrArg e2.symm (hsol t ht)
    rw [← intervalIntegral.integral_neg, ← e2.symm.intervalIntegral_comp_comm] at h1_eq
    refine h1_eq.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    have hb := adjoint_add_gradient_amrLp_eq c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar
      qBar a K (e2.symm (X s)) (e2.symm (h1 s, h2 s)) (e2.symm (mu s))
    simp only [e2.apply_symm_apply] at hb
    exact hb.symm

/-- Pontryagin necessary optimality conditions for any measurable optimal control pair
`(h1_star, h2_star)` of the dimensional AMR system on $[0, T]$: existence and uniqueness of an
absolutely continuous adjoint trajectory $\lambda$ satisfying terminal transversality
$\lambda(T) = (0, 0)$, the backward integral and a.e. adjoint ODE, a.e. Hamiltonian minimization,
and a.e. equality with the clamped control laws. -/
theorem pontryagin_necessary_amrOptimalControl
    {T w2 b2 : ℝ} (c w1 b1 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    {X₀ : ℝ × ℝ} {X_star : ℝ → ℝ × ℝ} {h1_star h2_star : ℝ → ℝ}
    (hT : 0 ≤ T) (hw2 : 0 < w2) (hb2 : 0 < b2)
    (hh1_star : h1_star ∈ admissibleControls T) (hh2_star : h2_star ∈ admissibleControls T)
    (hX_cont : ContinuousOn X_star (Icc 0 T))
    (hX_sol : ∀ t ∈ Icc 0 T, X_star t = X₀ + ∫ s in (0 : ℝ)..t,
      amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K
        h1_star h2_star s (X_star s))
    (hopt : ∀ (X : ℝ → ℝ × ℝ) (h1 h2 : ℝ → ℝ),
      h1 ∈ admissibleControls T → h2 ∈ admissibleControls T → ContinuousOn X (Icc 0 T) →
      (∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t,
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (X s)) →
      amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X_star t).2) h1_star h2_star ≤
        amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X t).2) h1 h2) :
    ∃ lam : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval lam 0 T ∧ lam T = (0, 0) ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T,
        amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star s) (h1_star s) (h2_star s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
        (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star t) (h1_star t) (h2_star t) (lam t)) t) ∧
      (∀ mu : ℝ → ℝ × ℝ, ContinuousOn mu (Icc 0 T) →
        (∀ t ∈ Icc 0 T, mu t = -∫ s in t..T,
          amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
            (X_star s) (h1_star s) (h2_star s) (mu s)) → EqOn mu lam (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ h1 ∈ Icc (0 : ℝ) 1, ∀ h2 ∈ Icc (0 : ℝ) 1,
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star t) (h1_star t) (h2_star t) (lam t) ≤
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star t) h1 h2 (lam t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        h1_star t = amrOptimalControl1 w1 w2 qBar Lambda (X_star t).1 (lam t).1 (lam t).2 ∧
          h2_star t = amrOptimalControl2 b1 b2 a (X_star t).1 (X_star t).2
            (lam t).1 (lam t).2) := by
  let f := amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K
  let G := amrControlOpLp qBar Lambda a
  let L : E2 × E2 → ℝ := fun z ↦ amrStateCostLp c z.1 + amrControlCostLp w1 w2 b1 b2 z.2
  let x_star : ℝ → E2 := fun t ↦ e2.symm (X_star t)
  let u_star : ℝ → E2 := fun t ↦ e2.symm (h1_star t, h2_star t)
  obtain ⟨-, -, hU_conv, hU_bdd⟩ := controlBoxLp_props
  have hu_star : ODE.IsAdmissibleControlOn controlBoxLp 0 T u_star :=
    (isAdmissibleControlOn_controlBoxLp_iff h1_star h2_star).mpr ⟨hh1_star, hh2_star⟩
  have hx_cont : ContinuousOn x_star (Icc 0 T) := e2.symm.continuous.comp_continuousOn hX_cont
  have hx_sol : ∀ t ∈ Icc 0 T, x_star t = e2.symm X₀ + ∫ s in (0 : ℝ)..t,
      (f (x_star s) + G (x_star s) (u_star s)) :=
    (stateSolLp_iff betaS betaR alphaBar Lambda gammaBar qBar a K X₀ X_star
      h1_star h2_star).mpr hX_sol
  have hL_conv : ∀ x : E2, ConvexOn ℝ controlBoxLp (fun w ↦ L (x, w)) := fun x ↦
    (convexOn_const (amrStateCostLp c x) hU_conv).add (convexOn_amrControlCostLp hw2 hb2)
  have hopt_lp : ∀ (x u : ℝ → E2), ODE.IsAdmissibleControlOn controlBoxLp 0 T u →
      ContinuousOn x (Icc 0 T) →
      (∀ t ∈ Icc 0 T, x t = e2.symm X₀ + ∫ s in (0 : ℝ)..t, (f (x s) + G (x s) (u s))) →
      (∫ t in (0 : ℝ)..T, L (x_star t, u_star t)) ≤ ∫ t in (0 : ℝ)..T, L (x t, u t) := by
    intro x u hu hx_c hx_s
    obtain ⟨hh1, hh2⟩ := coords_admissible_of_controlBoxLp hu
    have hX_s := (stateSolLp_iff betaS betaR alphaBar Lambda gammaBar qBar a K X₀
      (fun t ↦ e2 (x t)) (fun t ↦ (e2 (u t)).1) (fun t ↦ (e2 (u t)).2)).mp
      (by simpa only [Prod.mk.eta, e2.symm_apply_apply] using hx_s)
    have hle := hopt _ _ _ hh1 hh2 (e2.continuous.comp_continuousOn hx_c) hX_s
    have hc_u := costLp_eq_amrCostFunctional T c w1 w2 b1 b2
      (fun t ↦ e2 (x t)) (fun t ↦ (e2 (u t)).1) (fun t ↦ (e2 (u t)).2)
    simp only [Prod.mk.eta, e2.symm_apply_apply] at hc_u
    rwa [costLp_eq_amrCostFunctional T c w1 w2 b1 b2 X_star h1_star h2_star, hc_u]
  obtain ⟨p, hp_ac, hpT, hp_sol, hp_ae, hp_uniq, -, hae_min⟩ :=
    ODE.pontryagin_controlAffine_freeEndpoint hT hU_conv hU_bdd
      ((contDiff_amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K).of_le (by simp))
      ((contDiff_amrControlOpLp qBar Lambda a).of_le (by simp))
      ((contDiff_amrCostLp c w1 w2 b1 b2).of_le (by simp))
      hL_conv hu_star hx_cont hx_sol hopt_lp
  let lam : ℝ → ℝ × ℝ := fun t ↦ e2 (p t)
  have hlam_ac : AbsolutelyContinuousOnInterval lam 0 T :=
    (e2 : E2 →L[ℝ] ℝ × ℝ).lipschitzWith.lipschitzOnWith.comp_absolutelyContinuousOnInterval
      (fun _ _ ↦ mem_univ _) hp_ac
  have hlamT : lam T = (0, 0) := by dsimp only [lam]; rw [hpT, map_zero]; rfl
  have hlam_sol := (adjointSolLp_iff T c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
    X_star h1_star h2_star lam).mp (by simpa only [lam, e2.symm_apply_apply] using hp_sol)
  have hlam_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
      (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
        (X_star t) (h1_star t) (h2_star t) (lam t)) t := by
    filter_upwards [hp_ae] with t ht
    refine ((e2 : E2 →L[ℝ] ℝ × ℝ).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv ?_
    have hb := adjoint_add_gradient_amrLp_eq c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar
      qBar a K (x_star t) (u_star t) (p t)
    dsimp only [f, G, L, x_star, u_star] at hb ⊢
    have hneg : -(fderiv ℝ (fun x ↦ amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K x +
          amrControlOpLp qBar Lambda a x (e2.symm (h1_star t, h2_star t)))
          (e2.symm (X_star t))).adjoint (p t) -
        gradient (fun x ↦ amrStateCostLp c x +
          amrControlCostLp w1 w2 b1 b2 (e2.symm (h1_star t, h2_star t)))
          (e2.symm (X_star t)) =
        -((fderiv ℝ (fun x ↦ amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K x +
          amrControlOpLp qBar Lambda a x (e2.symm (h1_star t, h2_star t)))
          (e2.symm (X_star t))).adjoint (p t) +
        gradient (fun x ↦ amrStateCostLp c x +
          amrControlCostLp w1 w2 b1 b2 (e2.symm (h1_star t, h2_star t)))
          (e2.symm (X_star t))) := by abel
    rw [ContinuousLinearEquiv.coe_coe, hneg, hb, map_neg]
    simp only [lam, e2.apply_symm_apply, neg_neg]
  have hlam_uniq : ∀ mu : ℝ → ℝ × ℝ, ContinuousOn mu (Icc 0 T) →
      (∀ t ∈ Icc 0 T, mu t = -∫ s in t..T,
        amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star s) (h1_star s) (h2_star s) (mu s)) → EqOn mu lam (Icc 0 T) := by
    intro mu hmu_c hmu_s t ht
    have hq := hp_uniq (fun s ↦ e2.symm (mu s)) (e2.symm.continuous.comp_continuousOn hmu_c)
      ((adjointSolLp_iff T c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        X_star h1_star h2_star mu).mpr hmu_s)
    simpa only [lam, e2.apply_symm_apply] using congrArg e2 (hq ht)
  have hH_bridge (t h1 h2 : ℝ) :
      Dynamics.pontryaginHamiltonian (fun _ y w ↦ f y + G y w) (fun _ y w ↦ L (y, w))
        t (x_star t) (p t) (e2.symm (h1, h2)) =
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        (X_star t) h1 h2 (lam t) := by
    rw [amrHamiltonian_eq_pontryaginHamiltonian _ _ _ _ _ _ _ _ _ _ _ _ _ t]
    simp only [Dynamics.pontryaginHamiltonian_apply, f, G, L, x_star, lam,
      amrDriftLp_add_controlOpLp, amrStateCostLp_add_controlCostLp, e2_apply, e2_symm_apply,
      WithLp.toLp_ofLp]
  have hae_Hmin : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ h1 ∈ Icc (0 : ℝ) 1, ∀ h2 ∈ Icc (0 : ℝ) 1,
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        (X_star t) (h1_star t) (h2_star t) (lam t) ≤
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        (X_star t) h1 h2 (lam t) := by
    filter_upwards [hae_min] with t ht h1 hh1 h2 hh2
    have hw : e2.symm (h1, h2) ∈ controlBoxLp := by
      rw [mem_controlBoxLp_iff, e2.apply_symm_apply]; exact ⟨hh1, hh2⟩
    have hle := ht (e2.symm (h1, h2)) hw
    rwa [hH_bridge t (h1_star t) (h2_star t), hH_bridge t h1 h2] at hle
  have hae_clamped : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      h1_star t = amrOptimalControl1 w1 w2 qBar Lambda (X_star t).1 (lam t).1 (lam t).2 ∧
        h2_star t = amrOptimalControl2 b1 b2 a (X_star t).1 (X_star t).2 (lam t).1 (lam t).2 := by
    filter_upwards [hae_Hmin, ae_restrict_mem measurableSet_Icc] with t ht_min ht_mem
    obtain ⟨hopt_mem, -, -, huniq_min⟩ := isUniqueMinOn_amrHamiltonian_controls
      c w1 b1 betaS betaR alphaBar Lambda gammaBar qBar a K hw2 hb2 (X_star t) (lam t)
    exact Prod.mk.inj (huniq_min (h1_star t, h2_star t) ⟨hh1_star.2 t ht_mem, hh2_star.2 t ht_mem⟩
      (ht_min _ hopt_mem.1 _ hopt_mem.2))
  exact ⟨lam, hlam_ac, hlamT, hlam_sol, hlam_ae, hlam_uniq, hae_Hmin, hae_clamped⟩

/-- Full optimal control existence and classical $C^1$ Pontryagin characterization for the
dimensional AMR system on $[0, T]$ ($T > 0$): for $K > 0$, $w_2, b_2 > 0$, nonnegative clearance
and mutation rates, and $X_0 \in \Delta_K$, there exist continuous admissible controls
$h_1^*, h_2^* \in \mathcal{U}$, a classical state trajectory $X^*$ in $\Delta_K$, and a classical
adjoint trajectory $\lambda$ with $\lambda(T) = (0, 0)$ globally minimizing `amrCostFunctional`
over all measurable admissible controls and satisfying the state ODE, adjoint ODE, and clamped
optimality laws at every $t \in [0, T]$. -/
theorem exists_optimal_amrControl {T alphaBar Lambda gammaBar qBar K w2 b2 : ℝ}
    (c w1 b1 betaS betaR a : ℝ) {X₀ : ℝ × ℝ}
    (hT : 0 < T) (halpha : 0 ≤ alphaBar) (hLambda : 0 ≤ Lambda) (hgamma : 0 ≤ gammaBar)
    (hq : 0 ≤ qBar) (hK : 0 < K) (hw2 : 0 < w2) (hb2 : 0 < b2) (hX₀ : X₀ ∈ dimSimplex K) :
    ∃ (h1_star h2_star : ℝ → ℝ) (X_star lam : ℝ → ℝ × ℝ),
      ContinuousOn h1_star (Icc 0 T) ∧ ContinuousOn h2_star (Icc 0 T) ∧
      h1_star ∈ admissibleControls T ∧ h2_star ∈ admissibleControls T ∧
      (∀ (X : ℝ → ℝ × ℝ) (h1 h2 : ℝ → ℝ),
        h1 ∈ admissibleControls T → h2 ∈ admissibleControls T → ContinuousOn X (Icc 0 T) →
        (∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t,
          amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (X s)) →
        amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X_star t).2) h1_star h2_star ≤
          amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X t).2) h1 h2) ∧
      X_star 0 = X₀ ∧ (∀ t ∈ Icc 0 T, X_star t ∈ dimSimplex K) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt X_star
        (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K
          (h1_star t) (h2_star t) (X_star t)) (Icc 0 T) t) ∧
      lam T = (0, 0) ∧
      (∀ t ∈ Icc 0 T, lam t = -∫ s in t..T,
        amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star s) (h1_star s) (h2_star s) (lam s)) ∧
      (∀ mu : ℝ → ℝ × ℝ, ContinuousOn mu (Icc 0 T) →
        (∀ t ∈ Icc 0 T, mu t = -∫ s in t..T,
          amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
            (X_star s) (h1_star s) (h2_star s) (mu s)) → EqOn mu lam (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt lam
        (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star t) (h1_star t) (h2_star t) (lam t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T,
        h1_star t = amrOptimalControl1 w1 w2 qBar Lambda (X_star t).1 (lam t).1 (lam t).2 ∧
          h2_star t = amrOptimalControl2 b1 b2 a (X_star t).1 (X_star t).2 (lam t).1 (lam t).2 ∧
          IsMinOn (fun u : ℝ × ℝ ↦
            amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
              (X_star t) u.1 u.2 (lam t))
            (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h1_star t, h2_star t) ∧
          ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
            amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
              (X_star t) u.1 u.2 (lam t) ≤
            amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
              (X_star t) (h1_star t) (h2_star t) (lam t) →
            u = (h1_star t, h2_star t)) := by
  let f := amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K
  let G := amrControlOpLp qBar Lambda a
  let K_lp : Set E2 := e2.symm '' dimSimplex K
  obtain ⟨hU_ne, hU_closed, hU_conv, hU_bdd⟩ := controlBoxLp_props
  have hf_lip : LocallyLipschitz f := fun x ↦
    (((contDiff_amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K).contDiffAt
      (x := x)).of_le (by simp)).exists_lipschitzOnWith
  have hG_lip : LocallyLipschitz G := fun x ↦
    (((contDiff_amrControlOpLp qBar Lambda a).contDiffAt (x := x)).of_le
      (by simp)).exists_lipschitzOnWith
  have hK_inv : ∀ u : ℝ → E2, ODE.IsAdmissibleControlOn controlBoxLp 0 T u →
      ∀ t₁ ∈ Icc 0 T, ∀ y : ℝ → E2, ContinuousOn y (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, y t = e2.symm X₀ + ∫ s in (0 : ℝ)..t, (f (y s) + G (y s) (u s))) →
      ∀ t ∈ Icc 0 t₁, y t ∈ K_lp := by
    intro u hu t₁ ht₁ y hy_cont hy_sol t ht
    obtain ⟨hh1, hh2⟩ := coords_admissible_of_controlBoxLp
      (hu.mono_Icc (Icc_subset_Icc_right ht₁.2))
    have hY_sol := (stateSolLp_iff betaS betaR alphaBar Lambda gammaBar qBar a K X₀
      (fun s ↦ e2 (y s)) (fun r ↦ (e2 (u r)).1) (fun r ↦ (e2 (u r)).2)).mp
      (by simpa only [Prod.mk.eta, e2.symm_apply_apply] using hy_sol)
    have hY_mem := (mem_dimSimplex_of_caratheodory_integral ht₁.1 halpha hLambda hgamma hq hK
      hX₀ hh1 hh2 (e2.continuous.comp_continuousOn hy_cont) hY_sol).2 t ht
    exact ⟨e2 (y t), hY_mem, e2.symm_apply_apply (y t)⟩
  have hL₀_cont : ContinuousOn (amrStateCostLp c) K_lp :=
    (continuous_const.mul (continuous_snd.comp e2.continuous)).continuousOn
  have hΨ_cont : ContinuousOn (amrControlCostLp w1 w2 b1 b2) controlBoxLp :=
    ((((contDiff_amrCostLp 0 w1 w2 b1 b2).continuous.comp
      ((continuous_const (y := (0 : E2))).prodMk continuous_id)).congr fun u ↦ by
        simp [amrStateCostLp])).continuousOn
  obtain ⟨x_star, u_meas, -, hu_meas_adm, hx_star_ac, hx_star_K, hx_star_sol, hopt_lp⟩ :=
    ODE.exists_optimal_controlAffine_on_Icc hT.le
      ((isCompact_dimSimplex K).image e2.symm.continuous) ⟨X₀, hX₀, rfl⟩
      hU_ne hU_closed hU_conv hU_bdd hf_lip hG_lip hK_inv hL₀_cont hΨ_cont
      (convexOn_amrControlCostLp hw2 hb2)
  obtain ⟨hh1_meas, hh2_meas⟩ := coords_admissible_of_controlBoxLp hu_meas_adm
  let X_star : ℝ → ℝ × ℝ := fun t ↦ e2 (x_star t)
  let h1_meas : ℝ → ℝ := fun t ↦ (e2 (u_meas t)).1
  let h2_meas : ℝ → ℝ := fun t ↦ (e2 (u_meas t)).2
  have hx_star_cont : ContinuousOn x_star (Icc 0 T) := uIcc_of_le hT.le ▸ hx_star_ac.continuousOn
  have hX_star_cont : ContinuousOn X_star (Icc 0 T) :=
    e2.continuous.comp_continuousOn hx_star_cont
  have hX_star_mem : ∀ t ∈ Icc 0 T, X_star t ∈ dimSimplex K := fun t ht ↦ by
    rcases hx_star_K t ht with ⟨Z, hZ, hZx⟩
    rwa [show X_star t = Z by dsimp only [X_star]; rw [← hZx, e2.apply_symm_apply]]
  have hX_star_sol_meas := (stateSolLp_iff betaS betaR alphaBar Lambda gammaBar qBar a K X₀
    X_star h1_meas h2_meas).mp (by simpa only [X_star, h1_meas, h2_meas, Prod.mk.eta,
      e2.symm_apply_apply] using hx_star_sol)
  have hX_star0 : X_star 0 = X₀ := by
    rw [hX_star_sol_meas 0 ⟨le_rfl, hT.le⟩, intervalIntegral.integral_same, add_zero]
  have hopt_meas : ∀ (X : ℝ → ℝ × ℝ) (h1 h2 : ℝ → ℝ),
      h1 ∈ admissibleControls T → h2 ∈ admissibleControls T → ContinuousOn X (Icc 0 T) →
      (∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t,
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (X s)) →
      amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X_star t).2) h1_meas h2_meas ≤
        amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X t).2) h1 h2 := by
    intro X h1 h2 hh1 hh2 hX_c hX_s
    have hle := hopt_lp (fun t ↦ e2.symm (X t)) (fun t ↦ e2.symm (h1 t, h2 t))
      ((isAdmissibleControlOn_controlBoxLp_iff h1 h2).mpr ⟨hh1, hh2⟩)
      (e2.symm.continuous.comp_continuousOn hX_c)
      ((stateSolLp_iff betaS betaR alphaBar Lambda gammaBar qBar a K X₀ X h1 h2).mpr hX_s)
    have hc1 := costLp_eq_amrCostFunctional T c w1 w2 b1 b2 X_star h1_meas h2_meas
    simp only [X_star, h1_meas, h2_meas, Prod.mk.eta, e2.symm_apply_apply] at hc1
    rwa [hc1, costLp_eq_amrCostFunctional T c w1 w2 b1 b2 X h1 h2] at hle
  obtain ⟨lam, hlam_ac, hlamT, hlam_sol_meas, -, hlam_uniq_meas, -, hae_clamped⟩ :=
    pontryagin_necessary_amrOptimalControl c w1 b1 betaS betaR alphaBar Lambda gammaBar qBar a K
      hT.le hw2 hb2 hh1_meas hh2_meas hX_star_cont hX_star_sol_meas hopt_meas
  have hlam_cont : ContinuousOn lam (Icc 0 T) := uIcc_of_le hT.le ▸ hlam_ac.continuousOn
  let h1_star : ℝ → ℝ := fun t ↦
    amrOptimalControl1 w1 w2 qBar Lambda (X_star t).1 (lam t).1 (lam t).2
  let h2_star : ℝ → ℝ := fun t ↦
    amrOptimalControl2 b1 b2 a (X_star t).1 (X_star t).2 (lam t).1 (lam t).2
  have hh1_cont : ContinuousOn h1_star (Icc 0 T) :=
    ((continuous_amrOptimalControl1 w1 w2 qBar Lambda).comp_continuousOn
      (hX_star_cont.prodMk hlam_cont)).congr fun _ _ ↦ rfl
  have hh2_cont : ContinuousOn h2_star (Icc 0 T) :=
    ((continuous_amrOptimalControl2 b1 b2 a).comp_continuousOn
      (hX_star_cont.prodMk hlam_cont)).congr fun _ _ ↦ rfl
  have hpointwise_opt (t : ℝ) := isUniqueMinOn_amrHamiltonian_controls
    c w1 b1 betaS betaR alphaBar Lambda gammaBar qBar a K hw2 hb2 (X_star t) (lam t)
  have hh1_adm := mem_admissibleControls_of_continuousOn hh1_cont fun t _ ↦ (hpointwise_opt t).1.1
  have hh2_adm := mem_admissibleControls_of_continuousOn hh2_cont fun t _ ↦ (hpointwise_opt t).1.2
  have hcost_eq_meas : amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X_star t).2) h1_star h2_star =
      amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X_star t).2) h1_meas h2_meas := by
    rw [amrCostFunctional_def, amrCostFunctional_def, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_clamped] with s hs hsoc
    obtain ⟨hs1, hs2⟩ := hs (Ioc_subset_Icc_self hsoc)
    dsimp only [h1_star, h2_star, h1_meas, h2_meas]; rw [hs1, hs2]
  have hadj_congr_ae (mu : ℝ → ℝ × ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in t..T, amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star s) (h1_star s) (h2_star s) (mu s)) =
        ∫ s in t..T, amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star s) (h1_meas s) (h2_meas s) (mu s) := by
    rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_clamped] with s hs hsoc
    obtain ⟨hs1, hs2⟩ := hs ⟨ht.1.trans hsoc.1.le, hsoc.2⟩
    dsimp only [h1_star, h2_star, h1_meas, h2_meas]; rw [hs1, hs2]
  have hlam_sol_cont : ∀ t ∈ Icc 0 T, lam t = -∫ s in t..T,
      amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
        (X_star s) (h1_star s) (h2_star s) (lam s) :=
    fun t ht ↦ by rw [hadj_congr_ae lam t ht]; exact hlam_sol_meas t ht
  have hlam_uniq_cont : ∀ mu : ℝ → ℝ × ℝ, ContinuousOn mu (Icc 0 T) →
      (∀ t ∈ Icc 0 T, mu t = -∫ s in t..T,
        amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X_star s) (h1_star s) (h2_star s) (mu s)) → EqOn mu lam (Icc 0 T) :=
    fun mu hmu_c hmu_s ↦ hlam_uniq_meas mu hmu_c fun t ht ↦
      by rw [← hadj_congr_ae mu t ht]; exact hmu_s t ht
  let p : ℝ → E2 := fun t ↦ e2.symm (lam t)
  let u_cont : ℝ → E2 := fun t ↦ e2.symm (h1_star t, h2_star t)
  have hu_ae : u_meas =ᵐ[volume.restrict (Icc 0 T)] u_cont := by
    filter_upwards [hae_clamped] with t ⟨ht1, ht2⟩
    apply e2.injective; rw [e2.apply_symm_apply]; exact Prod.ext ht1 ht2
  have hp_sol_lp : ∀ t ∈ Icc 0 T, p t = 0 + ∫ s in t..T,
      ((fderiv ℝ (fun x ↦ f x + G x (u_meas s)) (x_star s)).adjoint (p s) +
        gradient (fun x ↦ amrStateCostLp c x + amrControlCostLp w1 w2 b1 b2 (u_meas s))
          (x_star s)) := by
    have h := (adjointSolLp_iff T c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
      X_star h1_meas h2_meas lam).mpr hlam_sol_meas
    simpa only [zero_add, p, X_star, h1_meas, h2_meas, Prod.mk.eta, e2.symm_apply_apply] using h
  obtain ⟨-, -, hx_deriv_lp, hp_deriv_lp⟩ :=
    ODE.hasDerivWithinAt_state_and_adjoint_of_ae_continuousOn (p := p) (u_cont := u_cont)
      hT (contDiff_amrTotalFieldLp betaS betaR alphaBar Lambda gammaBar qBar a K)
      ((contDiff_amrCostLp c w1 w2 b1 b2).of_le (by simp)) hx_star_cont
      (e2.symm.continuous.comp_continuousOn hlam_cont)
      (e2.symm.continuous.comp_continuousOn (hh1_cont.prodMk hh2_cont))
      hu_ae hx_star_sol hp_sol_lp
  have hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X_star
      (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K
        (h1_star t) (h2_star t) (X_star t)) (Icc 0 T) t := fun t ht ↦ by
    refine ((e2 : E2 →L[ℝ] ℝ × ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx_deriv_lp t ht)
      ).congr_deriv ?_
    dsimp only [ContinuousLinearEquiv.coe_coe, f, G, u_cont, X_star]
    rw [amrDriftLp_add_controlOpLp, e2.apply_symm_apply, e2.apply_symm_apply]
  have hlam_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt lam
      (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
        (X_star t) (h1_star t) (h2_star t) (lam t)) (Icc 0 T) t := fun t ht ↦ by
    have hc := (e2 : E2 →L[ℝ] ℝ × ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hp_deriv_lp t ht)
    rw [show ((e2 : E2 →L[ℝ] ℝ × ℝ) ∘ p) = lam from funext fun s ↦ e2.apply_symm_apply (lam s)]
      at hc
    refine hc.congr_deriv ?_
    have hb := adjoint_add_gradient_amrLp_eq c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar
      qBar a K (x_star t) (u_cont t) (p t)
    dsimp only [f, G, u_cont, p, X_star] at hb ⊢
    rw [e2.apply_symm_apply, e2.apply_symm_apply] at hb
    have hneg : -(fderiv ℝ (fun x ↦ amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K x +
          amrControlOpLp qBar Lambda a x (e2.symm (h1_star t, h2_star t))) (x_star t)).adjoint
          (e2.symm (lam t)) -
        gradient (fun x ↦ amrStateCostLp c x +
          amrControlCostLp w1 w2 b1 b2 (e2.symm (h1_star t, h2_star t))) (x_star t) =
        -((fderiv ℝ (fun x ↦ amrDriftLp betaS betaR alphaBar Lambda gammaBar qBar a K x +
          amrControlOpLp qBar Lambda a x (e2.symm (h1_star t, h2_star t))) (x_star t)).adjoint
          (e2.symm (lam t)) +
        gradient (fun x ↦ amrStateCostLp c x +
          amrControlCostLp w1 w2 b1 b2 (e2.symm (h1_star t, h2_star t))) (x_star t)) := by abel
    rw [ContinuousLinearEquiv.coe_coe, hneg, hb, map_neg, e2.apply_symm_apply, neg_neg]
  refine ⟨h1_star, h2_star, X_star, lam, hh1_cont, hh2_cont, hh1_adm, hh2_adm,
    fun X h1 h2 hh1 hh2 hX_c hX_s ↦ hcost_eq_meas ▸ hopt_meas X h1 h2 hh1 hh2 hX_c hX_s,
    hX_star0, hX_star_mem, hX_deriv, hlamT, hlam_sol_cont, hlam_uniq_cont, hlam_deriv,
    fun t _ ↦ ⟨rfl, rfl, (hpointwise_opt t).2.2.1, (hpointwise_opt t).2.2.2⟩⟩

/-- Specialization of `exists_optimal_amrControl` starting at the non-trivial resistant-only
equilibrium $P_1 = K \cdot \mathbf{P}_1$ when $R_r > 1$. -/
theorem exists_optimal_amrControl_from_eqP1
    {T betaR alphaBar Lambda gammaBar qBar a K w2 b2 : ℝ} (c w1 b1 betaS h1₀ h2₀ : ℝ)
    (hT : 0 < T) (hbetaR : 0 < betaR) (halpha : 0 ≤ alphaBar) (hLambda : 0 ≤ Lambda)
    (hgamma : 0 < gammaBar) (hq : 0 ≤ qBar) (ha : 0 < a) (hK : 0 < K)
    (hw2 : 0 < w2) (hb2 : 0 < b2)
    (hRr : 1 < thresholdRr (dimlessBetaR betaR a K) (dimlessGamma gammaBar a K)) :
    let P₁ := fromDimlessState K (eqP1 (dimlessBetaR betaR a K) (dimlessGamma gammaBar a K))
    P₁ ∈ dimSimplex K ∧ P₁ ≠ (0, 0) ∧
      amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1₀ h2₀ P₁ = (0, 0) ∧
      ∃ (u1_star u2_star : ℝ → ℝ) (Y_star mu : ℝ → ℝ × ℝ),
        ContinuousOn u1_star (Icc 0 T) ∧ ContinuousOn u2_star (Icc 0 T) ∧
        u1_star ∈ admissibleControls T ∧ u2_star ∈ admissibleControls T ∧
        (∀ (Y : ℝ → ℝ × ℝ) (u1 u2 : ℝ → ℝ),
          u1 ∈ admissibleControls T → u2 ∈ admissibleControls T → ContinuousOn Y (Icc 0 T) →
          (∀ t ∈ Icc 0 T, Y t = P₁ + ∫ s in (0 : ℝ)..t,
            amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K u1 u2 s (Y s)) →
          amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (Y_star t).2) u1_star u2_star ≤
            amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (Y t).2) u1 u2) ∧
        Y_star 0 = P₁ ∧ (∀ t ∈ Icc 0 T, Y_star t ∈ dimSimplex K) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt Y_star
          (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K
            (u1_star t) (u2_star t) (Y_star t)) (Icc 0 T) t) ∧
        mu T = (0, 0) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt mu
          (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
            (Y_star t) (u1_star t) (u2_star t) (mu t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          u1_star t = amrOptimalControl1 w1 w2 qBar Lambda (Y_star t).1 (mu t).1 (mu t).2 ∧
            u2_star t = amrOptimalControl2 b1 b2 a (Y_star t).1 (Y_star t).2
              (mu t).1 (mu t).2) := by
  intro P₁
  have hbr := dimlessBetaR_pos hbetaR ha hK
  have hg := dimlessGamma_pos hgamma ha hK
  obtain ⟨hp_om, hp_pos⟩ := (eqP1_mem_omegaRegion_and_snd_pos_iff hbr hg).mpr hRr
  have hP₁ : P₁ ∈ dimSimplex K := (fromDimlessState_mem_dimSimplex_iff hK _).mpr hp_om
  have hP₁_ne : P₁ ≠ (0, 0) := fun heq ↦ by
    have h2 := congrArg Prod.snd heq; rw [fromDimlessState_snd] at h2
    nlinarith [mul_pos hK hp_pos]
  have hP₁_eq :
      amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1₀ h2₀ P₁ = (0, 0) := by
    rw [amrDimField_eq_zero_iff_amrDimlessField_eq_zero ha hK,
      toDimlessState_fromDimlessState hK.ne']
    exact amrDimlessField_eqP1 _ _ _ h1₀ h2₀ hbr.ne' hg.ne'
  obtain ⟨h1_s, h2_s, X_s, lam, hc1, hc2, ha1, ha2, hopt, hX0, hXm, hXd, hlT, -, -, hld, hcl⟩ :=
    exists_optimal_amrControl c w1 b1 betaS betaR a hT halpha hLambda hgamma.le hq hK hw2 hb2 hP₁
  exact ⟨hP₁, hP₁_ne, hP₁_eq, h1_s, h2_s, X_s, lam, hc1, hc2, ha1, ha2, hopt, hX0, hXm, hXd,
    hlT, hld, fun t ht ↦ ⟨(hcl t ht).1, (hcl t ht).2.1⟩⟩

/-- Specialization of `exists_optimal_amrControl` starting at the interior coexistence equilibrium
$P^* = K \cdot \mathbf{P}^*$ in the coexistence parameter regime. -/
theorem exists_optimal_amrControl_from_eqPStar
    {T betaS betaR alphaBar Lambda gammaBar qBar a K w2 b2 h1₀ h2₀ : ℝ} (c w1 b1 : ℝ)
    (hT : 0 < T) (hbetaS : 0 < betaS) (hbeta : betaR ≤ betaS)
    (halpha : 0 < alphaBar) (hLambda : 0 < Lambda) (hgamma : 0 < gammaBar) (hq : 0 < qBar)
    (ha : 0 < a) (hK : 0 < K) (hw2 : 0 < w2) (hb2 : 0 < b2)
    (hh1₁ : h1₀ < 1) (hh2₁ : h2₀ < 1)
    (hRs : 1 < thresholdRs (dimlessBetaS betaS a K) (dimlessAlpha alphaBar Lambda a K)
      (dimlessGamma gammaBar a K) (dimlessQ qBar Lambda a K) h1₀)
    (hcond : thresholdRr (dimlessBetaR betaR a K) (dimlessGamma gammaBar a K) *
        (thresholdHs (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
          (dimlessQ qBar Lambda a K) h1₀ h2₀ + 1) <
      thresholdHs (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
        (dimlessQ qBar Lambda a K) h1₀ h2₀ +
        thresholdRs (dimlessBetaS betaS a K) (dimlessAlpha alphaBar Lambda a K)
          (dimlessGamma gammaBar a K) (dimlessQ qBar Lambda a K) h1₀) :
    let P_star := fromDimlessState K (eqPStar (dimlessBetaS betaS a K) (dimlessBetaR betaR a K)
      (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
      (dimlessQ qBar Lambda a K) h1₀ h2₀)
    P_star ∈ dimSimplex K ∧ 0 < P_star.1 ∧ 0 < P_star.2 ∧ P_star.1 + P_star.2 < K ∧
      amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1₀ h2₀ P_star = (0, 0) ∧
      ∃ (h1_opt h2_opt : ℝ → ℝ) (X_opt lam_opt : ℝ → ℝ × ℝ),
        ContinuousOn h1_opt (Icc 0 T) ∧ ContinuousOn h2_opt (Icc 0 T) ∧
        h1_opt ∈ admissibleControls T ∧ h2_opt ∈ admissibleControls T ∧
        (∀ (Z : ℝ → ℝ × ℝ) (v1 v2 : ℝ → ℝ),
          v1 ∈ admissibleControls T → v2 ∈ admissibleControls T → ContinuousOn Z (Icc 0 T) →
          (∀ t ∈ Icc 0 T, Z t = P_star + ∫ s in (0 : ℝ)..t,
            amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K v1 v2 s (Z s)) →
          amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (X_opt t).2) h1_opt h2_opt ≤
            amrCostFunctional T c w1 w2 b1 b2 (fun t ↦ (Z t).2) v1 v2) ∧
        X_opt 0 = P_star ∧ (∀ t ∈ Icc 0 T, X_opt t ∈ dimSimplex K) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt X_opt
          (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K
            (h1_opt t) (h2_opt t) (X_opt t)) (Icc 0 T) t) ∧
        lam_opt T = (0, 0) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt lam_opt
          (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
            (X_opt t) (h1_opt t) (h2_opt t) (lam_opt t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          h1_opt t = amrOptimalControl1 w1 w2 qBar Lambda (X_opt t).1
              (lam_opt t).1 (lam_opt t).2 ∧
            h2_opt t = amrOptimalControl2 b1 b2 a (X_opt t).1 (X_opt t).2
              (lam_opt t).1 (lam_opt t).2) := by
  intro P_star
  obtain ⟨hp_eq, hp_om, hp1_pos, hp2_pos, hsum_lt⟩ := eqPStar_isEquilibrium_case1
    (dimlessBetaS_pos hbetaS ha hK)
    (dimlessBetaR_le_dimlessBetaS hbeta ha hK)
    (dimlessAlpha_pos halpha hLambda ha hK) (dimlessGamma_pos hgamma ha hK)
    (dimlessQ_pos hq hLambda ha hK) hh1₁ hh2₁ hRs hcond
  have hP : P_star ∈ dimSimplex K := (fromDimlessState_mem_dimSimplex_iff hK _).mpr hp_om
  have hP1 : 0 < P_star.1 := by rw [fromDimlessState_fst]; exact mul_pos hK hp1_pos
  have hP2 : 0 < P_star.2 := by rw [fromDimlessState_snd]; exact mul_pos hK hp2_pos
  have hPsum : P_star.1 + P_star.2 < K := by
    rw [fromDimlessState_fst, fromDimlessState_snd, ← mul_add]; nlinarith
  have hPeq :
      amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1₀ h2₀ P_star = (0, 0) := by
    rw [amrDimField_eq_zero_iff_amrDimlessField_eq_zero ha hK,
      toDimlessState_fromDimlessState hK.ne']
    exact hp_eq
  obtain ⟨h1_s, h2_s, X_s, lam, hc1, hc2, ha1, ha2, hopt, hX0, hXm, hXd, hlT, -, -, hld, hcl⟩ :=
    exists_optimal_amrControl c w1 b1 betaS betaR a hT halpha.le hLambda.le hgamma.le hq.le hK
      hw2 hb2 hP
  exact ⟨hP, hP1, hP2, hPsum, hPeq, h1_s, h2_s, X_s, lam, hc1, hc2, ha1, ha2, hopt,
    hX0, hXm, hXd, hlT, hld, fun t ht ↦ ⟨(hcl t ht).1, (hcl t ht).2.1⟩⟩

end OptimalControlExistenceAndPontryagin

/-! ## 4. Source Discrepancy Counterexamples and *E. coli* Optimal Control Witness -/

section ErrataAndWitness

/-- Counterexample to the literal all-time condition $\lambda_i(t) = 0$ on $[0, T]$: for any
$T > 0$ and resistant-burden weight $c > 0$, no function $\lambda : \mathbb{R} \to \mathbb{R}
\times \mathbb{R}$ can vanish identically on $[0, T]$ while satisfying the adjoint ODE either in
the classical within-interval sense on $[0, T]$ or almost everywhere on $[0, T]$. -/
theorem theorem4_all_t_transversality_counterexample {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ → ℝ × ℝ) (h1 h2 : ℝ → ℝ) (lam : ℝ → ℝ × ℝ) :
    ¬ ((∀ t ∈ Icc 0 T, lam t = (0, 0)) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt lam
          (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
            (X t) (h1 t) (h2 t) (lam t)) (Icc 0 T) t) ∧
      ¬ ((∀ t ∈ Icc 0 T, lam t = (0, 0)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
          (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
            (X t) (h1 t) (h2 t) (lam t)) t) := by
  have hrefute_at {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hzero : ∀ t ∈ Icc 0 T, lam t = (0, 0))
      (hd : HasDerivAt lam (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
        (X t₀) (h1 t₀) (h2 t₀) (lam t₀)) t₀) : False := by
    have hev : lam =ᶠ[𝓝 t₀] fun _ ↦ ((0 : ℝ), (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with s hs using hzero s ⟨hs.1.le, hs.2.le⟩
    have h2 := congrArg Prod.snd
      (hd.unique ((hasDerivAt_const t₀ (0, 0)).congr_of_eventuallyEq hev))
    rw [hzero t₀ ⟨ht₀.1.le, ht₀.2.le⟩, amrAdjointField_snd] at h2
    norm_num at h2; linarith
  refine ⟨fun ⟨hzero, hd_within⟩ ↦ ?_, fun ⟨hzero, hae⟩ ↦ ?_⟩
  · have ht₀ : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    exact hrefute_at ht₀ hzero
      ((hd_within (T / 2) ⟨ht₀.1.le, ht₀.2.le⟩).hasDerivAt (Icc_mem_nhds ht₀.1 ht₀.2))
  · have hnull := mem_ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hae)
    by_cases hex : ∃ t₀ ∈ Ioo 0 T, HasDerivAt lam
        (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
          (X t₀) (h1 t₀) (h2 t₀) (lam t₀)) t₀
    · rcases hex with ⟨t₀, ht₀, hd⟩; exact hrefute_at ht₀ hzero hd
    · push Not at hex
      have hsub : Ioo 0 T ⊆ {t | ¬ (t ∈ Icc 0 T → HasDerivAt lam
          (amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K
            (X t) (h1 t) (h2 t) (lam t)) t)} :=
        fun t ht himp ↦ hex t ht (himp ⟨ht.1.le, ht.2.le⟩)
      have hvol0 : volume (Ioo 0 T) = 0 := measure_mono_null hsub hnull
      rw [Real.volume_Ioo, sub_zero] at hvol0
      exact (ENNReal.ofReal_pos.mpr hT).ne' hvol0

/-- Counterexample to writing $\max$ instead of $\min$ for the Hamiltonian optimality condition
under the normal cost multiplier $+1$: for any $w_2 > 0$ and $b_2 > 0$, the clamped control pair
`(amrOptimalControl1 ..., amrOptimalControl2 ...)` strictly minimizes `amrHamiltonian` on
$[0, 1] \times [0, 1]$ and is never a maximizer on $[0, 1] \times [0, 1]$. -/
theorem appendixA3_max_vs_min_hamiltonian_counterexample
    (c w1 b1 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ) {w2 b2 : ℝ}
    (hw2 : 0 < w2) (hb2 : 0 < b2) (X lam : ℝ × ℝ) :
    let h1_opt := amrOptimalControl1 w1 w2 qBar Lambda X.1 lam.1 lam.2
    let h2_opt := amrOptimalControl2 b1 b2 a X.1 X.2 lam.1 lam.2
    (h1_opt, h2_opt) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      IsMinOn (fun u : ℝ × ℝ ↦
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X u.1 u.2 lam)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h1_opt, h2_opt) ∧
      (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u ≠ (h1_opt, h2_opt) →
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          X h1_opt h2_opt lam <
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          X u.1 u.2 lam) ∧
      ¬ IsMaxOn (fun u : ℝ × ℝ ↦
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X u.1 u.2 lam)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h1_opt, h2_opt) := by
  intro h1_opt h2_opt
  obtain ⟨hmem, -, hmin, huniq⟩ := isUniqueMinOn_amrHamiltonian_controls
    c w1 b1 betaS betaR alphaBar Lambda gammaBar qBar a K hw2 hb2 X lam
  refine ⟨hmem, hmin, fun u hu hne ↦ lt_of_le_of_ne (isMinOn_iff.mp hmin u hu) fun heq ↦
    hne (huniq u hu heq.symm.le), fun hmax ↦ ?_⟩
  have hconst (u1 : ℝ) (hu1 : u1 ∈ Icc (0 : ℝ) 1) :
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X u1 0 lam =
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        X h1_opt h2_opt lam :=
    le_antisymm (isMaxOn_iff.mp hmax (u1, 0) ⟨hu1, le_rfl, zero_le_one⟩)
      (isMinOn_iff.mp hmin (u1, 0) ⟨hu1, le_rfl, zero_le_one⟩)
  have hcurv :
      amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X 0 0 lam +
        amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K X 1 0 lam -
        2 * amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
          X (1 / 2) 0 lam = w2 / 2 := by
    simp only [amrHamiltonian_apply]; ring
  linarith [hconst 0 ⟨le_rfl, zero_le_one⟩, hconst 1 ⟨zero_le_one, le_rfl⟩,
    hconst (1 / 2) ⟨by norm_num, by norm_num⟩]

/-- Concrete non-vacuity witness for the Southern Europe amoxicillin RISH *E. coli* optimal
control problem ($\beta_S = 8$, $\beta_R = 64/100$, $\bar{\alpha} = 36/100$, $\bar{q} = 64/100$,
$\Lambda = 8$, $\bar{\gamma} = 24/10$, $a = 1$, $K = 100000$, baseline $h_{1,0} = h_{2,0} = 1/2$,
horizon $T = 24$, weights $c = w_1 = w_2 = b_1 = b_2 = 1$), producing continuous optimal controls
and classical state and adjoint trajectories starting at the interior coexistence equilibrium
$X_{\mathrm{amox}} = K \cdot \mathbf{P}^*$ with terminal transversality $\lambda(24) = (0, 0)$. -/
theorem witness_southEurope_amoxicillin_optimalControl :
    let X_amox := fromDimlessState 100000
      (eqPStar (dimlessBetaS 8 1 100000) (dimlessBetaR (64 / 100) 1 100000)
        (dimlessAlpha (36 / 100) 8 1 100000) (dimlessGamma (24 / 10) 1 100000)
        (dimlessQ (64 / 100) 8 1 100000) (1 / 2) (1 / 2))
    X_amox ∈ dimSimplex 100000 ∧ 0 < X_amox.1 ∧ 0 < X_amox.2 ∧ X_amox.1 + X_amox.2 < 100000 ∧
      amrDimField 8 (64 / 100) (36 / 100) 8 (24 / 10) (64 / 100) 1 100000 (1 / 2) (1 / 2) X_amox =
        (0, 0) ∧
      ∃ (h1_amox h2_amox : ℝ → ℝ) (X_traj lam_traj : ℝ → ℝ × ℝ),
        ContinuousOn h1_amox (Icc 0 24) ∧ ContinuousOn h2_amox (Icc 0 24) ∧
        h1_amox ∈ admissibleControls 24 ∧ h2_amox ∈ admissibleControls 24 ∧
        (∀ (W : ℝ → ℝ × ℝ) (w1_c w2_c : ℝ → ℝ),
          w1_c ∈ admissibleControls 24 → w2_c ∈ admissibleControls 24 →
          ContinuousOn W (Icc 0 24) →
          (∀ t ∈ Icc 0 24, W t = X_amox + ∫ s in (0 : ℝ)..t,
            amrDimControlField 8 (64 / 100) (36 / 100) 8 (24 / 10) (64 / 100) 1 100000
              w1_c w2_c s (W s)) →
          amrCostFunctional 24 1 1 1 1 1 (fun t ↦ (X_traj t).2) h1_amox h2_amox ≤
            amrCostFunctional 24 1 1 1 1 1 (fun t ↦ (W t).2) w1_c w2_c) ∧
        X_traj 0 = X_amox ∧ (∀ t ∈ Icc 0 24, X_traj t ∈ dimSimplex 100000) ∧
        (∀ t ∈ Icc 0 24, HasDerivWithinAt X_traj
          (amrDimField 8 (64 / 100) (36 / 100) 8 (24 / 10) (64 / 100) 1 100000
            (h1_amox t) (h2_amox t) (X_traj t)) (Icc 0 24) t) ∧
        lam_traj 24 = (0, 0) ∧
        (∀ t ∈ Icc 0 24, HasDerivWithinAt lam_traj
          (amrAdjointField 1 8 (64 / 100) (36 / 100) 8 (24 / 10) (64 / 100) 1 100000
            (X_traj t) (h1_amox t) (h2_amox t) (lam_traj t)) (Icc 0 24) t) ∧
        (∀ t ∈ Icc 0 24,
          h1_amox t = amrOptimalControl1 1 1 (64 / 100) 8 (X_traj t).1
              (lam_traj t).1 (lam_traj t).2 ∧
            h2_amox t = amrOptimalControl2 1 1 1 (X_traj t).1 (X_traj t).2
              (lam_traj t).1 (lam_traj t).2) := by
  intro X_amox
  have hRs : 1 < thresholdRs (dimlessBetaS 8 1 100000) (dimlessAlpha (36 / 100) 8 1 100000)
      (dimlessGamma (24 / 10) 1 100000) (dimlessQ (64 / 100) 8 1 100000) (1 / 2) := by
    simp only [dimlessBetaS_def, dimlessAlpha_def, dimlessGamma_def, dimlessQ_def,
      thresholdRs_def]
    norm_num
  have hcond : thresholdRr (dimlessBetaR (64 / 100) 1 100000) (dimlessGamma (24 / 10) 1 100000) *
        (thresholdHs (dimlessAlpha (36 / 100) 8 1 100000) (dimlessGamma (24 / 10) 1 100000)
          (dimlessQ (64 / 100) 8 1 100000) (1 / 2) (1 / 2) + 1) <
      thresholdHs (dimlessAlpha (36 / 100) 8 1 100000) (dimlessGamma (24 / 10) 1 100000)
        (dimlessQ (64 / 100) 8 1 100000) (1 / 2) (1 / 2) +
        thresholdRs (dimlessBetaS 8 1 100000) (dimlessAlpha (36 / 100) 8 1 100000)
          (dimlessGamma (24 / 10) 1 100000) (dimlessQ (64 / 100) 8 1 100000) (1 / 2) := by
    simp only [dimlessBetaS_def, dimlessBetaR_def, dimlessAlpha_def, dimlessGamma_def,
      dimlessQ_def, thresholdRr_def, thresholdRs_def, thresholdHs_def]
    norm_num
  exact exists_optimal_amrControl_from_eqPStar 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hRs hcond

end ErrataAndWitness

end Papers.arxiv_2302_02280

end
