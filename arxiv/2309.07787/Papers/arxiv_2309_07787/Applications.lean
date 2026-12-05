module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Papers.arxiv_2309_07787.GeneralSchedule
public import Papers.arxiv_2309_07787.WorkSchedule
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tunable Oracle Guideline Applications, Robust Convex-Hull Models, and Refinements

Formalization of error-free convergence and error accumulation, the four guideline applications
(saddle-point gradient method, iAFB with Fenchel weak duality, inexact prox-linear, and robust
optimization over a convex hull), the open-lower-box poly-logarithmic refinement, the
$\lambda = 27.5757$ upper-bound violation, and the constant-distortion work-to-accuracy converse
under standard Lean axioms.

## Main declarations
* `genericInexactBound`, `error_free_tendsto_zero`, `error_accumulation_tendsto_atTop`,
  `error_accumulation_quadratic_tendsto_atTop`.
* `saddleInnerObj`, `saddleObjective`, `saddleApproxValue`, `saddleApproxValue_le_saddleObjective`,
  `gmInexactBound`, `gmImpactWeights`, `isMonotoneLinearBound_gmInexactBound`,
  `isTunableOracleCost_gm`, `antitone_optimalAccuracySchedule_gm`.
* `proxPrimalObj`, `proxDualObj`, `proxPrimalDualGap`, `proxPrimalDualGap_eq`,
  `proxPrimalDualGap_nonneg`, `proxDualObj_le_proxPrimalObj`, `iAFBBound`, `iAFBImpactWeights`,
  `isMonotoneLinearBound_iAFBBound`, `isTunableOracleCost_iAFB`.
* `proxLinearModel`, `proxLinearModel_self`, `iPLBound`, `iPLImpactWeights`,
  `isMonotoneLinearBound_iPLBound`, `isTunableOracleCost_iPL`.
* `convexHull_range_eq_range_stdSimplex`, `robustInnerQuad`,
  `sSup_robustInnerQuad_convexHull_eq_stdSimplex`, `sSup_robustLinear_range_eq_convexHull`,
  `robustOuterObj_quadratic_minorant`, `fgmInexactBound`, `fgmImpactWeights`,
  `isMonotoneLinearBound_fgmInexactBound`, `isTunableOracleCost_fgm_stronglyConvex`,
  `isTunableOracleCost_fgm_convex`, `fgmNextCert`, `fgmNextCert_spec`.
* `openLowerAccuracyFeasibleSet`, `exists_cutoff_toy_zero_lower`,
  `toy_lam_27_5757_exceeds_upper_bound`, `exists_accuracyParams_of_workParams`.

## Source correspondence
* Sections 1–4 (`TOM.tex`, lines 81–101, 191–193, 223–287, 424–436, 546, 598, 650–671, 716,
  `arXiv:2309.07787v1`): `\label{introductory_example}`,
  `\eqref{eq:synthetic_true}`, `\eqref{eq:lower_bound_opt}`, `\eqref{eq:recursion_impact}`.

## Formalization Notes
* Section 3.2.1 (`\label{toy}`, `TOM.tex` lines 428–434, `arXiv:2309.07787v1`): at $k = 10$ and
  $\lambda = 27.5757$, the Lambert $W_0$ formula strictly exceeds $M \bar{\delta} = 2 \cdot 10^{-4}$
  (`toy_lam_27_5757_exceeds_upper_bound`).
-/

public section

namespace Papers.arxiv_2309_07787

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Error-Free Convergence and Error Accumulation -/

section ErrorBehavior
/-- Generic convergence bound $C_1(N)/D(N) + C_2 (\sum_{k=0}^{N-1} a_{N,k} \delta_k)/D(N)$. -/
noncomputable def genericInexactBound (C₁ D : ℕ → ℝ) (C₂ : ℝ) (a : (N : ℕ) → Fin N → ℝ)
    (δ : ℕ → ℝ) (N : ℕ) : ℝ :=
  C₁ N / D N + C₂ * (∑ k : Fin N, a N k * δ k) / D N
theorem genericInexactBound_def (C₁ D : ℕ → ℝ) (C₂ : ℝ) (a : (N : ℕ) → Fin N → ℝ) (δ : ℕ → ℝ) :
    genericInexactBound C₁ D C₂ a δ =
      fun N ↦ C₁ N / D N + C₂ * (∑ k : Fin N, a N k * δ k) / D N := by rfl
@[simp, grind =] theorem genericInexactBound_apply (C₁ D : ℕ → ℝ) (C₂ : ℝ)
    (a : (N : ℕ) → Fin N → ℝ) (δ : ℕ → ℝ) (N : ℕ) : genericInexactBound C₁ D C₂ a δ N =
      C₁ N / D N + C₂ * (∑ k : Fin N, a N k * δ k) / D N := by rfl
/-- Under error-free oracles ($\delta = 0$), `genericInexactBound` tends to $0$ when
$C_1(N) / D(N) \to 0$. -/
theorem error_free_tendsto_zero {C₁ D : ℕ → ℝ} {C₂ : ℝ} {a : (N : ℕ) → Fin N → ℝ}
    (hfree : Tendsto (fun N ↦ C₁ N / D N) atTop (𝓝 0)) :
    Tendsto (genericInexactBound C₁ D C₂ a 0) atTop (𝓝 0) := by
  simpa [genericInexactBound_def] using hfree
/-- Error accumulation: when $\delta_k \ge \bar{\delta} > 0$, $C_2 > 0$, $C_1(N)/D(N) \ge 0$,
$D(N) > 0$, $a_{N,k} \ge 0$, and $(\sum_k a_{N,k})/D(N) \to \infty$, `genericInexactBound`
diverges to $+\infty$. -/
theorem error_accumulation_tendsto_atTop {C₁ D : ℕ → ℝ} {C₂ δBar : ℝ}
    {a : (N : ℕ) → Fin N → ℝ} {δ : ℕ → ℝ} (hC₂ : 0 < C₂) (hδBar : 0 < δBar)
    (hC₁ : ∀ N, 0 ≤ C₁ N / D N) (hD : ∀ N, 0 < D N) (ha : ∀ N k, 0 ≤ a N k)
    (hδ : ∀ k, δBar ≤ δ k)
    (hdiv : Tendsto (fun N ↦ (∑ k : Fin N, a N k) / D N) atTop atTop) :
    Tendsto (genericInexactBound C₁ D C₂ a δ) atTop atTop := by
  refine tendsto_atTop_mono (fun N ↦ ?_) (hdiv.const_mul_atTop (mul_pos hC₂ hδBar))
  rw [genericInexactBound_apply]
  have hsum : (∑ k : Fin N, a N k) * δBar ≤ ∑ k : Fin N, a N k * δ k := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hδ k) (ha N k)
  have hterm : C₂ * δBar * ((∑ k : Fin N, a N k) / D N) ≤
      C₂ * (∑ k : Fin N, a N k * δ k) / D N := by
    rw [show C₂ * δBar * ((∑ k : Fin N, a N k) / D N) =
        C₂ * ((∑ k : Fin N, a N k) * δBar) / D N by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC₂.le) (hD N).le
  linarith [hC₁ N]
private lemma cube_le_three_mul_sum_sq (N : ℕ) :
    (N : ℝ) ^ 3 ≤ 3 * ∑ k : Fin N, ((k : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith [sq_nonneg (n : ℝ)]
/-- Concrete error-accumulation instance with $a_{N,k} = (k+1)^2$ and $D(N) = N^2$. -/
theorem error_accumulation_quadratic_tendsto_atTop {C C₂ δBar : ℝ} {δ : ℕ → ℝ}
    (hC : 0 ≤ C) (hC₂ : 0 < C₂) (hδBar : 0 < δBar) (hδ : ∀ k, δBar ≤ δ k) :
    Tendsto (genericInexactBound (fun _ ↦ C) (fun N ↦ (N : ℝ) ^ 2) C₂
      (fun _ k ↦ ((k : ℝ) + 1) ^ 2) δ) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop
    (show 0 < C₂ * δBar / 3 by positivity))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (∑ k : Fin N, ((k : ℝ) + 1) ^ 2) * δBar ≤
      ∑ k : Fin N, ((k : ℝ) + 1) ^ 2 * δ k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hδ k) (sq_nonneg _)
  have hmul : (N : ℝ) ^ 3 * (C₂ * δBar) ≤ 3 * (C₂ * ∑ k : Fin N, ((k : ℝ) + 1) ^ 2 * δ k) := by
    have h1 := mul_le_mul_of_nonneg_right (cube_le_three_mul_sum_sq N) (mul_pos hC₂ hδBar).le
    have h2 := mul_le_mul_of_nonneg_left hsum hC₂.le
    linarith
  rw [genericInexactBound_apply]
  linarith [div_nonneg hC (sq_nonneg (N : ℝ)),
    (le_div_iff₀ (sq_pos_of_pos hNpos)).mpr (show (C₂ * δBar / 3) * (N : ℝ) * (N : ℝ) ^ 2 ≤
      C₂ * ∑ k : Fin N, ((k : ℝ) + 1) ^ 2 * δ k by linarith)]
end ErrorBehavior

/-! ### 2. Guideline Example 1: Saddle-Point Problems and Gradient Method -/

section SaddlePointExample
section SaddleObj
variable {d n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
  (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
/-- Inner saddle-point objective $u \mapsto G(u) + \langle A u, x \rangle$. -/
noncomputable def saddleInnerObj (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin n)) : ℝ := G u + ⟪A u, x⟫_ℝ
theorem saddleInnerObj_def (x : EuclideanSpace ℝ (Fin d)) :
    saddleInnerObj G A x = fun u ↦ G u + ⟪A u, x⟫_ℝ := by rfl
@[simp, grind =] theorem saddleInnerObj_apply (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin n)) : saddleInnerObj G A x u = G u + ⟪A u, x⟫_ℝ := by rfl
/-- Outer saddle-point objective $F(x) = \sup_{u} (G(u) + \langle A u, x \rangle)$. -/
noncomputable def saddleObjective (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range (saddleInnerObj G A x))
theorem saddleObjective_def :
    saddleObjective G A = fun x ↦ sSup (Set.range (saddleInnerObj G A x)) := by rfl
@[simp, grind =] theorem saddleObjective_apply (x : EuclideanSpace ℝ (Fin d)) :
    saddleObjective G A x = sSup (Set.range (saddleInnerObj G A x)) := by rfl
/-- Inexact saddle-point value $\tilde{F}(x) = G(u_x) + \langle A u_x, x \rangle - \delta$. -/
noncomputable def saddleApproxValue (x : EuclideanSpace ℝ (Fin d))
    (ux : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ := G ux + ⟪A ux, x⟫_ℝ - δ
theorem saddleApproxValue_def (x : EuclideanSpace ℝ (Fin d)) (ux : EuclideanSpace ℝ (Fin n)) :
    saddleApproxValue G A x ux = fun δ ↦ G ux + ⟪A ux, x⟫_ℝ - δ := by rfl
@[simp, grind =] theorem saddleApproxValue_apply (x : EuclideanSpace ℝ (Fin d))
    (ux : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    saddleApproxValue G A x ux δ = G ux + ⟪A ux, x⟫_ℝ - δ := by rfl
/-- The inexact saddle-point value $\tilde{F}(x)$ minorizes $F(x)$ when the inner supremum is
bounded above and $\delta \ge 0$. -/
theorem saddleApproxValue_le_saddleObjective (x : EuclideanSpace ℝ (Fin d))
    (ux : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hbdd : BddAbove (Set.range (saddleInnerObj G A x))) (hδ : 0 ≤ δ) :
    saddleApproxValue G A x ux δ ≤ saddleObjective G A x := by
  have hle : saddleInnerObj G A x ux ≤ saddleObjective G A x :=
    le_csSup hbdd (Set.mem_range_self ux)
  rw [saddleApproxValue_apply, ← saddleInnerObj_apply]; linarith
end SaddleObj

/-- Inexact gradient-method convergence bound for the saddle-point example. -/
noncomputable def gmInexactBound {N : ℕ} (κ M : ℝ) (δ : Fin N → ℝ) : ℝ :=
  (M + 3 * ∑ k : Fin N, (1 - κ) ^ (N - 1 - (k : ℕ)) * δ k) /
    ∑ k : Fin N, (1 - κ) ^ (N - 1 - (k : ℕ))
theorem gmInexactBound_def {N : ℕ} (κ M : ℝ) : gmInexactBound (N := N) κ M = fun δ ↦
    (M + 3 * ∑ k : Fin N, (1 - κ) ^ (N - 1 - (k : ℕ)) * δ k) /
      ∑ k : Fin N, (1 - κ) ^ (N - 1 - (k : ℕ)) := by rfl
@[simp, grind =] theorem gmInexactBound_apply {N : ℕ} (κ M : ℝ) (δ : Fin N → ℝ) :
    gmInexactBound κ M δ = (M + 3 * ∑ k : Fin N, (1 - κ) ^ (N - 1 - (k : ℕ)) * δ k) /
      ∑ k : Fin N, (1 - κ) ^ (N - 1 - (k : ℕ)) := by rfl
/-- Normalized inexactness impact weights $a_k$ for the saddle-point gradient method. -/
noncomputable def gmImpactWeights {N : ℕ} (κ : ℝ) (k : Fin N) : ℝ :=
  3 * (1 - κ) ^ (N - 1 - (k : ℕ)) / ∑ j : Fin N, (1 - κ) ^ (N - 1 - (j : ℕ))
theorem gmImpactWeights_def {N : ℕ} (κ : ℝ) : gmImpactWeights (N := N) κ = fun k : Fin N ↦
    3 * (1 - κ) ^ (N - 1 - (k : ℕ)) / ∑ j : Fin N, (1 - κ) ^ (N - 1 - (j : ℕ)) := by rfl
@[simp, grind =] theorem gmImpactWeights_apply {N : ℕ} (κ : ℝ) (k : Fin N) :
    gmImpactWeights κ k =
      3 * (1 - κ) ^ (N - 1 - (k : ℕ)) / ∑ j : Fin N, (1 - κ) ^ (N - 1 - (j : ℕ)) := by rfl
private lemma gmWeightDenom_pos {N : ℕ} {κ : ℝ} (hκ : κ < 1) (hN : 0 < N) :
    0 < ∑ j : Fin N, (1 - κ) ^ (N - 1 - (j : ℕ)) :=
  Finset.sum_pos (fun _ _ ↦ pow_pos (sub_pos.mpr hκ) _)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
/-- The saddle-point gradient-method convergence bound satisfies `IsMonotoneLinearBound`. -/
theorem isMonotoneLinearBound_gmInexactBound {N : ℕ} {κ M : ℝ} (hκ : κ < 1) (hM : 0 ≤ M)
    (hN : 0 < N) : IsMonotoneLinearBound (gmInexactBound (N := N) κ M) (gmImpactWeights κ)
      (fun s ↦ M / (∑ j : Fin N, (1 - κ) ^ (N - 1 - (j : ℕ))) + s) := by
  have hS := gmWeightDenom_pos hκ hN
  have ha : CoordLt 0 (gmImpactWeights (N := N) κ) := by
    rw [coordLt_iff]; intro k; rw [Pi.zero_apply, gmImpactWeights_apply]
    exact div_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hκ) _)) hS
  have heq : gmInexactBound (N := N) κ M = fun δ ↦
      M / (∑ j : Fin N, (1 - κ) ^ (N - 1 - (j : ℕ))) +
        1 * linearInexactImpact (gmImpactWeights κ) δ := by
    ext δ; rw [gmInexactBound_apply, one_mul, linearInexactImpact_apply, add_div, Finset.mul_sum,
      Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [gmImpactWeights_apply]; ring
  rw [heq]; simpa only [one_mul] using
    isMonotoneLinearBound_affine ha (div_nonneg hM hS.le) zero_lt_one
/-- The logarithmic oracle cost $h_0$ with distortion $\kappa(G)^{-1/2}$ satisfies
`IsTunableOracleCost` for the saddle-point example. -/
theorem isTunableOracleCost_gm {N : ℕ} {κG δBar m M : ℝ} (hκG : 0 < κG) (hδBar : 0 < δBar)
    (hm : 0 < m) (hM_le : M * δBar ≤ 1) :
    IsTunableOracleCost (fun _ : Fin N ↦ (Real.sqrt κG)⁻¹) (powerOracleCost 0)
      (Set.Icc (m * δBar) (M * δBar)) :=
  isTunableOracleCost_powerOracleCost_zero
    (by rw [coordLt_iff]; intro _; exact inv_pos.mpr (Real.sqrt_pos.mpr hκG))
    (mul_pos hm hδBar) hM_le
/-- Optimal accuracy schedules for the saddle-point gradient method are antitone: required
oracle accuracy tightens over iterations. -/
theorem antitone_optimalAccuracySchedule_gm {N : ℕ} {κ κG δBar m M : ℝ} {δStar : Fin N → ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκG : 0 < κG) (hδBar : 0 < δBar) (hm : 0 < m)
    (hM_le : M * δBar ≤ 1)
    (hopt : IsOptimalAccuracySchedule (gmImpactWeights κ) (fun _ ↦ (Real.sqrt κG)⁻¹)
      (powerOracleCost 0) δBar m M δStar)
    (hfeas : δStar ∈ accuracyFeasibleSet (fun _ ↦ (Real.sqrt κG)⁻¹) (powerOracleCost 0)
      δBar m M) : Antitone δStar := by
  intro k₁ k₂ hle
  have hS := gmWeightDenom_pos hκ1 (lt_of_le_of_lt (Nat.zero_le _) k₁.isLt)
  have ha : CoordLt 0 (gmImpactWeights (N := N) κ) := by
    rw [coordLt_iff]; intro k; rw [Pi.zero_apply, gmImpactWeights_apply]
    exact div_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hκ1) _)) hS
  have ha_le : gmImpactWeights κ k₁ ≤ gmImpactWeights κ k₂ := by
    rw [gmImpactWeights_apply, gmImpactWeights_apply]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr hκ1.le) (by linarith) (by omega)) (by norm_num)) hS.le
  exact le_of_isOptimalAccuracySchedule_of_ratio_ge ha (isTunableOracleCost_gm hκG hδBar hm hM_le)
    hopt hfeas (div_le_div_of_nonneg_left (inv_nonneg.mpr (Real.sqrt_nonneg κG)) (ha.pos k₁) ha_le)
end SaddlePointExample

/-! ### 3. Guideline Example 2: iAFB Primal-Dual Proximal Gap and Convergence Model -/

section IAFBExample
/-- Proximal primal objective $\Phi_p(x; \lambda, z, \phi) =
\frac{1}{2}\|x - z\|^2 + \lambda \phi(x)$. -/
noncomputable def proxPrimalObj {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ) (lam : ℝ)
    (z x : E) : ℝ := (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + lam * φ x
theorem proxPrimalObj_def {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ) (lam : ℝ) (z : E) :
    proxPrimalObj φ lam z = fun x ↦ (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + lam * φ x := by rfl
@[simp, grind =] theorem proxPrimalObj_apply {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ)
    (lam : ℝ) (z x : E) :
    proxPrimalObj φ lam z x = (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + lam * φ x := by rfl

section IAFBDual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Proximal dual objective $\Phi_d(v; \lambda, z, \phi) =
\frac{1}{2}(\|z\|^2 - \|z - \lambda v\|^2) - \lambda \phi^*(v)$ via `TauCeti.fenchelConjugate`. -/
noncomputable def proxDualObj (φ : E → ℝ) (lam : ℝ) (z v : E) : ℝ :=
  (1 / 2 : ℝ) * (‖z‖ ^ 2 - ‖z - lam • v‖ ^ 2) -
    lam * (TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) v).toReal
theorem proxDualObj_def (φ : E → ℝ) (lam : ℝ) (z : E) : proxDualObj φ lam z = fun v ↦
    (1 / 2 : ℝ) * (‖z‖ ^ 2 - ‖z - lam • v‖ ^ 2) -
      lam * (TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) v).toReal := by rfl
@[simp, grind =] theorem proxDualObj_apply (φ : E → ℝ) (lam : ℝ) (z v : E) :
    proxDualObj φ lam z v = (1 / 2 : ℝ) * (‖z‖ ^ 2 - ‖z - lam • v‖ ^ 2) -
      lam * (TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) v).toReal := by rfl
/-- Proximal primal-dual gap $\mathrm{PD}_{\lambda \phi}(x, v; z) = \Phi_p(x) - \Phi_d(v)$. -/
noncomputable def proxPrimalDualGap (φ : E → ℝ) (lam : ℝ) (z x v : E) : ℝ :=
  proxPrimalObj φ lam z x - proxDualObj φ lam z v
theorem proxPrimalDualGap_def (φ : E → ℝ) (lam : ℝ) (z x : E) :
    proxPrimalDualGap φ lam z x =
      fun v ↦ proxPrimalObj φ lam z x - proxDualObj φ lam z v := by rfl
@[simp, grind =] theorem proxPrimalDualGap_apply (φ : E → ℝ) (lam : ℝ) (z x v : E) :
    proxPrimalDualGap φ lam z x v = proxPrimalObj φ lam z x - proxDualObj φ lam z v := by rfl
/-- Exact quadratic-plus-Fenchel decomposition of the proximal primal-dual gap. -/
theorem proxPrimalDualGap_eq (φ : E → ℝ) (lam : ℝ) (z x v : E) :
    proxPrimalDualGap φ lam z x v = (1 / 2 : ℝ) * ‖(x - z) + lam • v‖ ^ 2 +
      lam * (φ x + (TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) v).toReal -
        ⟪x, v⟫_ℝ) := by
  have h1 := norm_add_sq_real (x - z) (lam • v); have h2 := norm_sub_sq_real z (lam • v)
  have h3 : ⟪x - z, lam • v⟫_ℝ = lam * ⟪x, v⟫_ℝ - ⟪z, lam • v⟫_ℝ := by
    rw [inner_sub_left, inner_smul_right]
  rw [proxPrimalDualGap_apply, proxPrimalObj_apply, proxDualObj_apply]; linarith
/-- Nonnegativity of the proximal primal-dual gap via Fenchel-Young weak duality. -/
theorem proxPrimalDualGap_nonneg {φ : E → ℝ} {lam : ℝ} {z x v : E} (hlam : 0 ≤ lam)
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) v ≠ ⊤) :
    0 ≤ proxPrimalDualGap φ lam z x v := by
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate
    (B := innerₗ E) (f := fun y ↦ (φ y : EReal)) (x := x) (y := v) (EReal.coe_ne_top _) hfin
  simp only [innerₗ_apply_apply, EReal.toReal_coe] at hfy; rw [proxPrimalDualGap_eq]
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg hlam (sub_nonneg.mpr hfy))
/-- Weak duality for the proximal subproblem: $\Phi_d(v) \le \Phi_p(x)$. -/
theorem proxDualObj_le_proxPrimalObj {φ : E → ℝ} {lam : ℝ} {z x v : E} (hlam : 0 ≤ lam)
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) v ≠ ⊤) :
    proxDualObj φ lam z v ≤ proxPrimalObj φ lam z x :=
  sub_nonneg.mp (proxPrimalDualGap_nonneg hlam hfin)
end IAFBDual

/-- Convergence bound for the inexact Accelerated Forward-Backward (iAFB) algorithm. -/
noncomputable def iAFBBound {N : ℕ} (A : ℕ → ℝ) (lam : Fin N → ℝ) (μ R : ℝ) (δ : Fin N → ℝ) : ℝ :=
  (4 * R ^ 2 + ∑ k : Fin N, A ((k : ℕ) + 1) * (1 + μ * lam k) ^ 2 * (lam k)⁻¹ * δ k) / A N
theorem iAFBBound_def {N : ℕ} (A : ℕ → ℝ) (lam : Fin N → ℝ) (μ R : ℝ) : iAFBBound A lam μ R =
    fun δ ↦ (4 * R ^ 2 + ∑ k : Fin N, A ((k : ℕ) + 1) * (1 + μ * lam k) ^ 2 * (lam k)⁻¹ * δ k) /
      A N := by rfl
@[simp, grind =] theorem iAFBBound_apply {N : ℕ} (A : ℕ → ℝ) (lam : Fin N → ℝ) (μ R : ℝ)
    (δ : Fin N → ℝ) : iAFBBound A lam μ R δ =
      (4 * R ^ 2 + ∑ k : Fin N, A ((k : ℕ) + 1) * (1 + μ * lam k) ^ 2 * (lam k)⁻¹ * δ k) /
        A N := by rfl
/-- Normalized inexactness impact weights $a_k$ for iAFB. -/
noncomputable def iAFBImpactWeights {N : ℕ} (A : ℕ → ℝ) (lam : Fin N → ℝ) (μ : ℝ)
    (k : Fin N) : ℝ := A ((k : ℕ) + 1) * (1 + μ * lam k) ^ 2 * (lam k)⁻¹ / A N
theorem iAFBImpactWeights_def {N : ℕ} (A : ℕ → ℝ) (lam : Fin N → ℝ) (μ : ℝ) :
    iAFBImpactWeights A lam μ =
      fun k : Fin N ↦ A ((k : ℕ) + 1) * (1 + μ * lam k) ^ 2 * (lam k)⁻¹ / A N := by rfl
@[simp, grind =] theorem iAFBImpactWeights_apply {N : ℕ} (A : ℕ → ℝ) (lam : Fin N → ℝ) (μ : ℝ)
    (k : Fin N) : iAFBImpactWeights A lam μ k =
      A ((k : ℕ) + 1) * (1 + μ * lam k) ^ 2 * (lam k)⁻¹ / A N := by rfl
/-- The iAFB convergence bound satisfies `IsMonotoneLinearBound`. -/
theorem isMonotoneLinearBound_iAFBBound {N : ℕ} {A : ℕ → ℝ} {lam : Fin N → ℝ} {μ R : ℝ}
    (hAN : 0 < A N) (hA : ∀ k : Fin N, 0 < A ((k : ℕ) + 1)) (hlam : ∀ k, 0 < lam k)
    (hμ : 0 ≤ μ) : IsMonotoneLinearBound (iAFBBound A lam μ R) (iAFBImpactWeights A lam μ)
      (fun s ↦ 4 * R ^ 2 / A N + s) := by
  have ha : CoordLt 0 (iAFBImpactWeights A lam μ) := by
    rw [coordLt_iff]; intro k; rw [Pi.zero_apply, iAFBImpactWeights_apply]
    exact div_pos (mul_pos (mul_pos (hA k) (sq_pos_of_pos (by nlinarith [hlam k])))
      (inv_pos.mpr (hlam k))) hAN
  have heq : iAFBBound A lam μ R = fun δ ↦
      4 * R ^ 2 / A N + 1 * linearInexactImpact (iAFBImpactWeights A lam μ) δ := by
    ext δ; rw [iAFBBound_apply, one_mul, linearInexactImpact_apply, add_div, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [iAFBImpactWeights_apply]; ring
  rw [heq]; simpa only [one_mul] using
    isMonotoneLinearBound_affine ha (div_nonneg (by positivity) hAN.le) zero_lt_one
/-- The inverse-accuracy oracle cost $h_1(\delta) = \delta^{-1}$ with $b_k = 1$ satisfies
`IsTunableOracleCost` for iAFB. -/
theorem isTunableOracleCost_iAFB {N : ℕ} {δBar m M : ℝ} (hδBar : 0 < δBar) (hm : 0 < m) :
    IsTunableOracleCost (fun _ : Fin N ↦ (1 : ℝ)) (powerOracleCost 1)
      (Set.Icc (m * δBar) (M * δBar)) :=
  isTunableOracleCost_powerOracleCost_pos (by rw [coordLt_iff]; intro _; norm_num)
    zero_lt_one (mul_pos hm hδBar)
end IAFBExample

/-! ### 4. Guideline Example 3: Inexact Prox-Linear Method -/

section IPLExample
section ProxModel
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Prox-linear subproblem model
$F_t(x; z) = \Psi(x) + \ell(c(z) + c'(x - z)) + (2 t)^{-1} \|x - z\|^2$. -/
noncomputable def proxLinearModel (Ψ : E → ℝ) (ℓ : F → ℝ) (c : E → F) (c' : E →L[ℝ] F)
    (t : ℝ) (z x : E) : ℝ := Ψ x + ℓ (c z + c' (x - z)) + (2 * t)⁻¹ * ‖x - z‖ ^ 2
theorem proxLinearModel_def (Ψ : E → ℝ) (ℓ : F → ℝ) (c : E → F) (c' : E →L[ℝ] F) (t : ℝ) (z : E) :
    proxLinearModel Ψ ℓ c c' t z =
      fun x ↦ Ψ x + ℓ (c z + c' (x - z)) + (2 * t)⁻¹ * ‖x - z‖ ^ 2 := by rfl
@[simp, grind =] theorem proxLinearModel_apply (Ψ : E → ℝ) (ℓ : F → ℝ) (c : E → F)
    (c' : E →L[ℝ] F) (t : ℝ) (z x : E) : proxLinearModel Ψ ℓ c c' t z x =
      Ψ x + ℓ (c z + c' (x - z)) + (2 * t)⁻¹ * ‖x - z‖ ^ 2 := by rfl
/-- At the base point $z$, the prox-linear model agrees with $\Psi(z) + \ell(c(z))$. -/
theorem proxLinearModel_self (Ψ : E → ℝ) (ℓ : F → ℝ) (c : E → F) (c' : E →L[ℝ] F)
    (t : ℝ) (z : E) : proxLinearModel Ψ ℓ c c' t z z = Ψ z + ℓ (c z) := by
  simp [proxLinearModel_apply]
end ProxModel

/-- Convergence bound for the inexact Prox-Linear (iPL) algorithm. -/
noncomputable def iPLBound {N : ℕ} (t : Fin N → ℝ) (Lell : ℝ) (fval : ℕ → ℝ)
    (δ : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1) + 4 * Lell * δ k)) / (N : ℝ)
theorem iPLBound_def {N : ℕ} (t : Fin N → ℝ) (Lell : ℝ) (fval : ℕ → ℝ) : iPLBound t Lell fval =
    fun δ ↦ (∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1) + 4 * Lell * δ k)) /
      (N : ℝ) := by rfl
@[simp, grind =] theorem iPLBound_apply {N : ℕ} (t : Fin N → ℝ) (Lell : ℝ) (fval : ℕ → ℝ)
    (δ : Fin N → ℝ) : iPLBound t Lell fval δ =
      (∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1) + 4 * Lell * δ k)) / (N : ℝ) := by
  rfl
/-- Normalized inexactness impact weights $a_k = 16 L_\ell t_k^{-1} / N$ for iPL. -/
noncomputable def iPLImpactWeights {N : ℕ} (t : Fin N → ℝ) (Lell : ℝ) (k : Fin N) : ℝ :=
  16 * Lell * (t k)⁻¹ / (N : ℝ)
theorem iPLImpactWeights_def {N : ℕ} (t : Fin N → ℝ) (Lell : ℝ) :
    iPLImpactWeights t Lell = fun k : Fin N ↦ 16 * Lell * (t k)⁻¹ / (N : ℝ) := by rfl
@[simp, grind =] theorem iPLImpactWeights_apply {N : ℕ} (t : Fin N → ℝ) (Lell : ℝ) (k : Fin N) :
    iPLImpactWeights t Lell k = 16 * Lell * (t k)⁻¹ / (N : ℝ) := by rfl
/-- The iPL convergence bound satisfies `IsMonotoneLinearBound`. -/
theorem isMonotoneLinearBound_iPLBound {N : ℕ} {t : Fin N → ℝ} {Lell : ℝ} {fval : ℕ → ℝ}
    (hN : 0 < N) (hL : 0 < Lell) (ht : ∀ k, 0 < t k)
    (hfval : 0 ≤ ∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1))) :
    IsMonotoneLinearBound (iPLBound t Lell fval) (iPLImpactWeights t Lell)
      (fun s ↦ (∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1))) / (N : ℝ) + s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha : CoordLt 0 (iPLImpactWeights t Lell) := by
    rw [coordLt_iff]; intro k; rw [Pi.zero_apply, iPLImpactWeights_apply]
    exact div_pos (mul_pos (mul_pos (by norm_num) hL) (inv_pos.mpr (ht k))) hNpos
  have heq : iPLBound t Lell fval = fun δ ↦
      (∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1))) / (N : ℝ) +
        1 * linearInexactImpact (iPLImpactWeights t Lell) δ := by
    ext δ; rw [iPLBound_apply, one_mul, linearInexactImpact_apply]
    have hsplit : (∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1) + 4 * Lell * δ k)) =
        (∑ k : Fin N, 4 * (t k)⁻¹ * (fval k - fval ((k : ℕ) + 1))) +
          ∑ k : Fin N, 16 * Lell * (t k)⁻¹ * δ k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, add_div]; congr 1; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [iPLImpactWeights_apply]; ring
  rw [heq]; simpa only [one_mul] using
    isMonotoneLinearBound_affine ha (div_nonneg hfval hNpos.le) zero_lt_one
/-- The power oracle cost $h_{2/3}(\delta) = \delta^{-2/3}$ with distortion $b_k = t_k^{2/3}$
satisfies `IsTunableOracleCost` for iPL. -/
theorem isTunableOracleCost_iPL {N : ℕ} {t : Fin N → ℝ} {δBar m M : ℝ}
    (ht : ∀ k, 0 < t k) (hδBar : 0 < δBar) (hm : 0 < m) :
    IsTunableOracleCost (fun k ↦ (t k) ^ (2 / 3 : ℝ)) (powerOracleCost (2 / 3))
      (Set.Icc (m * δBar) (M * δBar)) := by
  have hb : CoordLt 0 (fun k : Fin N ↦ (t k) ^ (2 / 3 : ℝ)) := by
    rw [coordLt_iff]; intro k; exact Real.rpow_pos_of_pos (ht k) _
  exact isTunableOracleCost_powerOracleCost_pos hb (by norm_num) (mul_pos hm hδBar)
end IPLExample

/-! ### 5. Guideline Example 4 & Section 4: Robust Optimization over Convex Hull -/

section RobustConvexHull
/-- The convex hull of a finite scenario family $\theta : \mathrm{Fin}\,n \to E$ equals the
range of convex combinations over `Convexity.StdSimplex ℝ (Fin n)`. -/
theorem convexHull_range_eq_range_stdSimplex {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : Fin n → E) : convexHull ℝ (Set.range θ) =
      Set.range (fun w : Convexity.StdSimplex ℝ (Fin n) ↦ ∑ i, w.weights i • θ i) := by
  ext y; rw [convexHull_range_eq_exists_affineCombination]; constructor
  · rintro ⟨s, w, hw₀, hws, rfl⟩
    let f : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ s then w i else 0
    have hf₀ : 0 ≤ f := fun i ↦ by
      change 0 ≤ (if i ∈ s then w i else 0); split_ifs with hi
      · exact hw₀ i hi
      · exact le_rfl
    have hft : f.sum (fun _ r ↦ r) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa [f, Finset.sum_ite_mem] using hws
    refine ⟨⟨f, hf₀, hft⟩, ?_⟩
    rw [affineCombination_eq_centerMass hws, Finset.centerMass_eq_of_sum_1 _ _ hws]
    simp [f, ite_smul, Finset.sum_ite_mem]
  · rintro ⟨w, rfl⟩
    refine ⟨Finset.univ, fun i ↦ w.weights i, fun i _ ↦ w.weights_nonneg i,
      w.total_of_fintype, ?_⟩
    rw [affineCombination_eq_centerMass w.total_of_fintype,
      Finset.centerMass_eq_of_sum_1 _ _ w.total_of_fintype]

section RobustObj
variable {d n : ℕ} (θ : Fin n → EuclideanSpace ℝ (Fin d)) (θBar : EuclideanSpace ℝ (Fin d))
/-- Inner regularized quadratic objective $q(w; x) = \langle \sum_i w_i \theta_i, x \rangle -
\frac{\sigma}{2}\|\sum_i w_i \theta_i - \bar{\theta}\|^2$. -/
noncomputable def robustInnerQuad (σ : ℝ) (w : Convexity.StdSimplex ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪∑ i, w.weights i • θ i, x⟫_ℝ - (σ / 2) * ‖(∑ i, w.weights i • θ i) - θBar‖ ^ 2
theorem robustInnerQuad_def (σ : ℝ) (w : Convexity.StdSimplex ℝ (Fin n)) :
    robustInnerQuad θ θBar σ w = fun x ↦
      ⟪∑ i, w.weights i • θ i, x⟫_ℝ - (σ / 2) * ‖(∑ i, w.weights i • θ i) - θBar‖ ^ 2 := by rfl
@[simp, grind =] theorem robustInnerQuad_apply (σ : ℝ) (w : Convexity.StdSimplex ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : robustInnerQuad θ θBar σ w x =
      ⟪∑ i, w.weights i • θ i, x⟫_ℝ - (σ / 2) * ‖(∑ i, w.weights i • θ i) - θBar‖ ^ 2 := by rfl
/-- Reformulation of the regularized inner maximization over $\mathrm{conv}(\Theta)$ as a
maximization over `Convexity.StdSimplex ℝ (Fin n)`. -/
theorem sSup_robustInnerQuad_convexHull_eq_stdSimplex (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    sSup ((fun v ↦ ⟪v, x⟫_ℝ - (σ / 2) * ‖v - θBar‖ ^ 2) '' convexHull ℝ (Set.range θ)) =
      sSup (Set.range (fun w : Convexity.StdSimplex ℝ (Fin n) ↦
        robustInnerQuad θ θBar σ w x)) := by
  rw [convexHull_range_eq_range_stdSimplex, ← Set.range_comp]; rfl
/-- Exact quadratic minorant lower bound for the regularized robust outer objective at any
simplex candidate $\hat{w} \in \Delta_n$ and anchor point $\hat{x}$. -/
theorem robustOuterObj_quadratic_minorant (xHat x : EuclideanSpace ℝ (Fin d)) (σ μ : ℝ)
    (wHat : Convexity.StdSimplex ℝ (Fin n)) :
    μ / 2 * ‖xHat‖ ^ 2 + robustInnerQuad θ θBar σ wHat xHat +
        ⟪μ • xHat + ∑ i, wHat.weights i • θ i, x - xHat⟫_ℝ + μ / 2 * ‖x - xHat‖ ^ 2 ≤
      μ / 2 * ‖x‖ ^ 2 + sSup (Set.range (fun w : Convexity.StdSimplex ℝ (Fin n) ↦
        robustInnerQuad θ θBar σ w x)) := by
  have hcont : Continuous (fun w : Convexity.StdSimplex ℝ (Fin n) ↦
      robustInnerQuad θ θBar σ w x) := by
    have hlin : Continuous (fun w : Convexity.StdSimplex ℝ (Fin n) ↦ ∑ i, w.weights i • θ i) :=
      continuous_finsetSum _ fun i _ ↦
        (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i).smul continuous_const
    exact (hlin.inner continuous_const).sub
      (continuous_const.mul ((hlin.sub continuous_const).norm.pow 2))
  have hsup : robustInnerQuad θ θBar σ wHat x ≤ sSup (Set.range
      (fun w : Convexity.StdSimplex ℝ (Fin n) ↦ robustInnerQuad θ θBar σ w x)) :=
    le_csSup (isCompact_range hcont).bddAbove (Set.mem_range_self wHat)
  have hnorm : ‖x‖ ^ 2 = ‖xHat‖ ^ 2 + 2 * ⟪xHat, x - xHat⟫_ℝ + ‖x - xHat‖ ^ 2 := by
    simpa [add_sub_cancel] using norm_add_sq_real xHat (x - xHat)
  have hquad : μ / 2 * ‖x‖ ^ 2 =
      μ / 2 * ‖xHat‖ ^ 2 + μ * ⟪xHat, x - xHat⟫_ℝ + μ / 2 * ‖x - xHat‖ ^ 2 := by
    rw [hnorm]; ring
  have hlin_id : ⟪∑ i, wHat.weights i • θ i, xHat⟫_ℝ + ⟪∑ i, wHat.weights i • θ i, x - xHat⟫_ℝ =
      ⟪∑ i, wHat.weights i • θ i, x⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
  have hinner_split : ⟪μ • xHat + ∑ i, wHat.weights i • θ i, x - xHat⟫_ℝ =
      μ * ⟪xHat, x - xHat⟫_ℝ + ⟪∑ i, wHat.weights i • θ i, x - xHat⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]
  rw [robustInnerQuad_apply] at hsup ⊢; linarith
end RobustObj

/-- Unregularized worst-case equivalence: for $n > 0$, maximizing
$\langle \theta, x \rangle + \frac{\mu}{2}\|x\|^2$ over $\Theta$ equals maximizing it over
$\mathrm{conv}(\Theta)$. -/
theorem sSup_robustLinear_range_eq_convexHull {d n : ℕ} (hn : 0 < n)
    (θ : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    sSup ((fun v ↦ ⟪v, x⟫_ℝ + μ / 2 * ‖x‖ ^ 2) '' Set.range θ) =
      sSup ((fun v ↦ ⟪v, x⟫_ℝ + μ / 2 * ‖x‖ ^ 2) '' convexHull ℝ (Set.range θ)) := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, x⟫_ℝ + μ / 2 * ‖x‖ ^ 2
  have hne₁ : (f '' Set.range θ).Nonempty := ⟨f (θ ⟨0, hn⟩), θ ⟨0, hn⟩, Set.mem_range_self _, rfl⟩
  have hbdd₁ : BddAbove (f '' Set.range θ) := ((Set.finite_range θ).image f).bddAbove
  have hle_hull : ∀ y ∈ f '' convexHull ℝ (Set.range θ), y ≤ sSup (f '' Set.range θ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [convexHull_range_eq_range_stdSimplex] at hv; rcases hv with ⟨w, rfl⟩
    have hws := w.total_of_fintype
    have hdecomp : f (∑ i, w.weights i • θ i) = ∑ i, w.weights i * f (θ i) :=
      calc f (∑ i, w.weights i • θ i)
          = (∑ i, ⟪w.weights i • θ i, x⟫_ℝ) + (∑ i, w.weights i) * (μ / 2 * ‖x‖ ^ 2) := by
            dsimp [f]; rw [sum_inner, hws, one_mul]
        _ = ∑ i, (w.weights i * ⟪θ i, x⟫_ℝ + w.weights i * (μ / 2 * ‖x‖ ^ 2)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
        _ = ∑ i, w.weights i * f (θ i) := Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; ring
    rw [hdecomp]
    calc ∑ i, w.weights i * f (θ i)
        ≤ ∑ i, w.weights i * sSup (f '' Set.range θ) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (le_csSup hbdd₁ ⟨θ i, Set.mem_range_self i, rfl⟩)
            (w.weights_nonneg i)
      _ = sSup (f '' Set.range θ) := by rw [← Finset.sum_mul, hws, one_mul]
  exact le_antisymm (csSup_le_csSup ⟨sSup (f '' Set.range θ), hle_hull⟩ hne₁
    (Set.image_mono (subset_convexHull ℝ _)))
    (csSup_le (hne₁.mono (Set.image_mono (subset_convexHull ℝ _))) hle_hull)

/-- Convergence bound for the inexact Fast Gradient Method (FGM). -/
noncomputable def fgmInexactBound {N : ℕ} (A : ℕ → ℝ) (R : ℝ) (δ : Fin N → ℝ) : ℝ :=
  (R ^ 2 + 2 * ∑ k : Fin N, A ((k : ℕ) + 1) * δ k) / A N
theorem fgmInexactBound_def {N : ℕ} (A : ℕ → ℝ) (R : ℝ) : fgmInexactBound (N := N) A R =
    fun δ ↦ (R ^ 2 + 2 * ∑ k : Fin N, A ((k : ℕ) + 1) * δ k) / A N := by rfl
@[simp, grind =] theorem fgmInexactBound_apply {N : ℕ} (A : ℕ → ℝ) (R : ℝ) (δ : Fin N → ℝ) :
    fgmInexactBound A R δ = (R ^ 2 + 2 * ∑ k : Fin N, A ((k : ℕ) + 1) * δ k) / A N := by rfl
/-- Normalized inexactness impact weights $a_k = 2 A_{k+1} / A_N$ for FGM. -/
noncomputable def fgmImpactWeights {N : ℕ} (A : ℕ → ℝ) (k : Fin N) : ℝ :=
  2 * A ((k : ℕ) + 1) / A N
theorem fgmImpactWeights_def {N : ℕ} (A : ℕ → ℝ) :
    fgmImpactWeights (N := N) A = fun k : Fin N ↦ 2 * A ((k : ℕ) + 1) / A N := by rfl
@[simp, grind =] theorem fgmImpactWeights_apply {N : ℕ} (A : ℕ → ℝ) (k : Fin N) :
    fgmImpactWeights A k = 2 * A ((k : ℕ) + 1) / A N := by rfl
/-- The FGM convergence bound satisfies `IsMonotoneLinearBound`. -/
theorem isMonotoneLinearBound_fgmInexactBound {N : ℕ} {A : ℕ → ℝ} {R : ℝ}
    (hAN : 0 < A N) (hA : ∀ k : Fin N, 0 < A ((k : ℕ) + 1)) :
    IsMonotoneLinearBound (fgmInexactBound (N := N) A R) (fgmImpactWeights (N := N) A)
      (fun s ↦ R ^ 2 / A N + s) := by
  have ha : CoordLt 0 (fgmImpactWeights (N := N) A) := by
    rw [coordLt_iff]; intro k; rw [Pi.zero_apply, fgmImpactWeights_apply]
    exact div_pos (mul_pos (by norm_num) (hA k)) hAN
  have heq : fgmInexactBound (N := N) A R = fun δ ↦
      R ^ 2 / A N + 1 * linearInexactImpact (fgmImpactWeights (N := N) A) δ := by
    ext δ; rw [fgmInexactBound_apply, one_mul, linearInexactImpact_apply, add_div, Finset.mul_sum,
      Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [fgmImpactWeights_apply]; ring
  rw [heq]; simpa only [one_mul] using
    isMonotoneLinearBound_affine ha (div_nonneg (sq_nonneg R) hAN.le) zero_lt_one
/-- Strongly-convex inner problem oracle cost ($r = 0$, $b_k = \hat{\kappa}^{-1/2}$) satisfies
`IsTunableOracleCost` for FGM. -/
theorem isTunableOracleCost_fgm_stronglyConvex {N : ℕ} {κHat δBar m M : ℝ} (hκ : 0 < κHat)
    (hδBar : 0 < δBar) (hm : 0 < m) (hM_le : M * δBar ≤ 1) :
    IsTunableOracleCost (fun _ : Fin N ↦ (Real.sqrt κHat)⁻¹) (powerOracleCost 0)
      (Set.Icc (m * δBar) (M * δBar)) :=
  isTunableOracleCost_powerOracleCost_zero
    (by rw [coordLt_iff]; intro _; exact inv_pos.mpr (Real.sqrt_pos.mpr hκ))
    (mul_pos hm hδBar) hM_le
/-- Smooth convex inner problem oracle cost ($r = 1/2$, $b_k = \sqrt{\lambda_{\max}}$) satisfies
`IsTunableOracleCost` for FGM. -/
theorem isTunableOracleCost_fgm_convex {N : ℕ} {lamMax δBar m M : ℝ} (hlam : 0 < lamMax)
    (hδBar : 0 < δBar) (hm : 0 < m) :
    IsTunableOracleCost (fun _ : Fin N ↦ Real.sqrt lamMax) (powerOracleCost (1 / 2))
      (Set.Icc (m * δBar) (M * δBar)) :=
  isTunableOracleCost_powerOracleCost_pos
    (by rw [coordLt_iff]; intro _; exact Real.sqrt_pos.mpr hlam) (by norm_num) (mul_pos hm hδBar)
/-- Positive quadratic root $A_{k+1}$ solving $A_{k+1}(1 + \mu A_k) = L (A_{k+1} - A_k)^2$. -/
noncomputable def fgmNextCert (μ L Ak : ℝ) : ℝ :=
  Ak + ((1 + μ * Ak) + Real.sqrt ((1 + μ * Ak) ^ 2 + 4 * L * (1 + μ * Ak) * Ak)) / (2 * L)
theorem fgmNextCert_def (μ L : ℝ) : fgmNextCert μ L = fun Ak ↦
    Ak + ((1 + μ * Ak) + Real.sqrt ((1 + μ * Ak) ^ 2 + 4 * L * (1 + μ * Ak) * Ak)) /
      (2 * L) := by rfl
@[simp, grind =] theorem fgmNextCert_apply (μ L Ak : ℝ) : fgmNextCert μ L Ak =
    Ak + ((1 + μ * Ak) + Real.sqrt ((1 + μ * Ak) ^ 2 + 4 * L * (1 + μ * Ak) * Ak)) /
      (2 * L) := by rfl
/-- For $\mu \ge 0$, $L > 0$, and $A_k \ge 0$, `fgmNextCert μ L Ak` strictly exceeds $A_k$ and
solves $A_{k+1} (1 + \mu A_k) = L (A_{k+1} - A_k)^2$. -/
theorem fgmNextCert_spec {μ L Ak : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) (hAk : 0 ≤ Ak) :
    Ak < fgmNextCert μ L Ak ∧
      fgmNextCert μ L Ak * (1 + μ * Ak) = L * (fgmNextCert μ L Ak - Ak) ^ 2 := by
  set b := 1 + μ * Ak; have hb : 0 < b := by dsimp [b]; nlinarith
  have hdisc : 0 ≤ b ^ 2 + 4 * L * b * Ak := by positivity
  set s := Real.sqrt (b ^ 2 + 4 * L * b * Ak)
  have hs_sq : s ^ 2 = b ^ 2 + 4 * L * b * Ak := Real.sq_sqrt hdisc
  have hstep : 0 < (b + s) / (2 * L) :=
    div_pos (by linarith [Real.sqrt_nonneg (b ^ 2 + 4 * L * b * Ak)]) (by positivity)
  have hnext : fgmNextCert μ L Ak = Ak + (b + s) / (2 * L) := by rw [fgmNextCert_apply]
  refine ⟨by rw [hnext]; linarith, ?_⟩
  rw [hnext, add_sub_cancel_left]; have hL_ne : L ≠ 0 := hL.ne'
  calc (Ak + (b + s) / (2 * L)) * b
      = (4 * L * b * Ak + 2 * b ^ 2 + 2 * b * s) / (4 * L) := by field_simp [hL_ne]; ring
    _ = (b ^ 2 + 2 * b * s + s ^ 2) / (4 * L) := by rw [hs_sq]; ring
    _ = L * ((b + s) / (2 * L)) ^ 2 := by field_simp [hL_ne]; ring
end RobustConvexHull

/-! ### 6. Open-Lower-Box Poly-Logarithmic Refinement, Multiplier Check, and Work Converse -/

section Refinements
/-- Open-lower-box feasible set ($m = 0$): $\delta \in (0, M \bar{\delta}]^N$ matching the
reference oracle budget. -/
def openLowerAccuracyFeasibleSet {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar M : ℝ) :
    Set (Fin N → ℝ) :=
  {δ | (∀ k, δ k ∈ Set.Ioc 0 (M * δBar)) ∧ oracleBudget b h δ = oracleBudget b h (fun _ ↦ δBar)}
theorem openLowerAccuracyFeasibleSet_def {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar M : ℝ) :
    openLowerAccuracyFeasibleSet b h δBar M = {δ | (∀ k, δ k ∈ Set.Ioc 0 (M * δBar)) ∧
      oracleBudget b h δ = oracleBudget b h (fun _ ↦ δBar)} := by rfl
@[simp, grind =] theorem mem_openLowerAccuracyFeasibleSet_iff {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar M : ℝ} {δ : Fin N → ℝ} : δ ∈ openLowerAccuracyFeasibleSet b h δBar M ↔
      (∀ k, δ k ∈ Set.Ioc 0 (M * δBar)) ∧
        oracleBudget b h δ = oracleBudget b h (fun _ ↦ δBar) := by rfl
private lemma toy_openLower_strict_pos {δ : Fin 80 → ℝ}
    (hδ : δ ∈ openLowerAccuracyFeasibleSet toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4) 2)
    (k : Fin 80) : (10 : ℝ)⁻¹ ^ 56 * (10 : ℝ)⁻¹ ^ 4 < δ k := by
  rcases mem_openLowerAccuracyFeasibleSet_iff.mp hδ with ⟨hbox, hbud⟩
  have hδk_pos : 0 < δ k := (hbox k).1; have hδk_le : δ k ≤ 2 * (10 : ℝ)⁻¹ ^ 4 := (hbox k).2
  have hbk_ge : (2 / 420 : ℝ) ≤ toyDistortion k := by
    rw [toyDistortion_apply]; split_ifs <;> norm_num
  have hterm_le : toyDistortion k * polyLogOracleCost (δ k) ≤
      oracleBudget toyDistortion polyLogOracleCost (fun _ ↦ (10 : ℝ)⁻¹ ^ 4) := by
    rw [← hbud, oracleBudget_apply]
    exact Finset.single_le_sum (f := fun j ↦ toyDistortion j * polyLogOracleCost (δ j))
      (fun j _ ↦ mul_nonneg (coordLt_zero_toyDistortion.le j)
        (by rw [polyLogOracleCost_apply]; exact sq_nonneg _)) (Finset.mem_univ k)
  rw [oracleBudget_const, sum_toyDistortion_eq_one, one_mul, polyLogOracleCost_apply,
    polyLogOracleCost_apply] at hterm_le
  have hlog_ref : 0 < Real.log (((10 : ℝ)⁻¹ ^ 4)⁻¹) := Real.log_pos (by norm_num)
  have hsq_lt : (Real.log (δ k)⁻¹) ^ 2 < (15 * Real.log (((10 : ℝ)⁻¹ ^ 4)⁻¹)) ^ 2 := by
    nlinarith [le_trans (mul_le_mul_of_nonneg_right hbk_ge (sq_nonneg _)) hterm_le,
      sq_pos_of_pos hlog_ref]
  have hlog_k_pos : 0 < Real.log (δ k)⁻¹ := Real.log_pos ((one_lt_inv₀ hδk_pos).mpr (by linarith))
  have hinv_lt : (δ k)⁻¹ < (((10 : ℝ)⁻¹ ^ 4)⁻¹) ^ 15 :=
    (Real.log_lt_log_iff (inv_pos.mpr hδk_pos) (by positivity)).mp
      (by rw [Real.log_pow]; nlinarith)
  rw [show (10 : ℝ)⁻¹ ^ 56 * (10 : ℝ)⁻¹ ^ 4 = ((((10 : ℝ)⁻¹ ^ 4)⁻¹) ^ 15)⁻¹ by norm_num]
  exact inv_lt_of_inv_lt₀ hδk_pos hinv_lt
/-- On $(0, 2 \cdot 10^{-4}]^{80}$, the 80-iteration poly-logarithmic problem has a unique optimal
feasible schedule, realized by `piecewiseAccuracySchedule` with $N_\ominus = 0$
(`lowerCutoffSet = ∅`). -/
theorem exists_cutoff_toy_zero_lower :
    ∃ (Nplus : ℕ) (lamStar : ℝ), Nplus < 80 ∧
      lowerCutoffSet (descendingRank (fun k ↦ toyDistortion k / toyImpact k)) 0 = ∅ ∧
      let δStar := piecewiseAccuracySchedule toyImpact toyDistortion polyLogOracleCost
        ((10 : ℝ)⁻¹ ^ 4) ((10 : ℝ)⁻¹ ^ 56) 2
        (descendingRank (fun k ↦ toyDistortion k / toyImpact k)) Nplus 0 lamStar
      δStar ∈ openLowerAccuracyFeasibleSet toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4) 2 ∧
      IsMinOn (linearInexactImpact toyImpact)
        (openLowerAccuracyFeasibleSet toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4) 2) δStar ∧
      ∀ δ ∈ openLowerAccuracyFeasibleSet toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4) 2,
        IsMinOn (linearInexactImpact toyImpact)
          (openLowerAccuracyFeasibleSet toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4) 2) δ →
        δ = δStar := by
  let ρ := descendingRank (fun k ↦ toyDistortion k / toyImpact k)
  let m₀ : ℝ := (10 : ℝ)⁻¹ ^ 56; let δBar : ℝ := (10 : ℝ)⁻¹ ^ 4
  have hset_eq : openLowerAccuracyFeasibleSet toyDistortion polyLogOracleCost δBar 2 =
      accuracyFeasibleSet toyDistortion polyLogOracleCost δBar m₀ 2 := by
    ext δ; simp only [mem_openLowerAccuracyFeasibleSet_iff, mem_accuracyFeasibleSet_iff,
      Set.mem_Ioc, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨fun k ↦ ⟨(toy_openLower_strict_pos h k).le, (h.1 k).2⟩, h.2⟩,
      fun h ↦ ⟨fun k ↦ ⟨lt_of_lt_of_le (by positivity) (h.1 k).1, (h.1 k).2⟩, h.2⟩⟩
  have hB := isTunableOracleCost_polyLogOracleCost (b := toyDistortion)
    (l := m₀ * δBar) (u := 2 * δBar) coordLt_zero_toyDistortion (by positivity) (by norm_num)
  obtain ⟨Np, Nm, lamStar, hNp, hNm_lt, hsum, _, _, hfeas, hopt⟩ :=
    exists_piecewise_optimalAccuracySchedule (by norm_num) (by positivity) (by norm_num)
      (by norm_num) coordLt_zero_toyImpact hB (isDescendingRank_descendingRank _)
  have hNm_zero : Nm = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Finset.card_pos.mp
      (by rw [card_lowerCutoffSet ρ hNm_lt.le]; exact Nat.pos_of_ne_zero hne)
    have hval := piecewiseAccuracySchedule_of_mem_lowerCutoffSet toyImpact toyDistortion
      polyLogOracleCost δBar m₀ 2 ρ hsum lamStar hk
    have hstrict := toy_openLower_strict_pos (hset_eq.symm ▸ hfeas) k
    dsimp only [ρ, m₀, δBar] at hval; linarith
  subst hNm_zero
  obtain ⟨_, _, huniq⟩ := existsUnique_isOptimalAccuracySchedule (by norm_num) (by positivity)
    (by norm_num) (by norm_num) coordLt_zero_toyImpact hB
  refine ⟨Np, lamStar, hNp, lowerCutoffSet_zero ρ, by rw [hset_eq]; exact hfeas,
    by rw [hset_eq]; exact isOptimalAccuracySchedule_iff.mp hopt, fun δ hδ hδopt ↦ ?_⟩
  rw [hset_eq] at hδ hδopt
  exact (huniq δ ⟨hδ, isOptimalAccuracySchedule_iff.mpr hδopt⟩).trans (huniq _ ⟨hfeas, hopt⟩).symm
/-- At $k = 10$ and $\lambda = 27.5757$, the Lambert $W_0$ formula in the 80-iteration
poly-logarithmic example strictly exceeds $M \bar{\delta} = 2 \cdot 10^{-4}$. -/
theorem toy_lam_27_5757_exceeds_upper_bound :
    2 * (10 : ℝ)⁻¹ ^ 4 <
      (2 * toyDistortion (10 : Fin 80) / (((10 : ℝ) + 1) * 27.5757)) *
        Real.lambertW (((10 : ℝ) + 1) * 27.5757 / (2 * toyDistortion (10 : Fin 80))) := by
  rw [show toyDistortion (10 : Fin 80) = 3 / 420 by rw [toyDistortion_apply]; simp]
  set x : ℝ := ((10 : ℝ) + 1) * 27.5757 / (2 * (3 / 420 : ℝ))
  set w₀ : ℝ := 2 * (10 : ℝ)⁻¹ ^ 4 * x
  have hx_gt : (1215 : ℝ) < x := by dsimp [x]; norm_num
  have hw₀_pos : 0 < w₀ := by dsimp [w₀, x]; norm_num
  have hw₀_lt : w₀ < 5 := by dsimp [w₀, x]; norm_num
  have hexp5 : Real.exp 5 < 243 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ (b := (3 : ℝ)) (lt_trans Real.exp_one_lt_d9 (by norm_num))
      (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
  have hprod_lt : w₀ * Real.exp w₀ < x := by
    have := Real.exp_lt_exp.mpr hw₀_lt; nlinarith [Real.exp_pos w₀]
  have hw_lt : w₀ < Real.lambertW x := by
    rw [← Real.lambertW_mul_exp_self (w := w₀) (by linarith)]
    refine Real.lambertW_strictMonoOn ?_ ?_ hprod_lt
    · rw [Set.mem_Ici]
      linarith [mul_nonneg hw₀_pos.le (Real.exp_pos w₀).le, Real.exp_pos (-1 : ℝ)]
    · rw [Set.mem_Ici]; linarith [Real.exp_pos (-1 : ℝ)]
  have hx_pos : 0 < x := by linarith
  rw [show 2 * (3 / 420 : ℝ) / (((10 : ℝ) + 1) * 27.5757) = x⁻¹ by dsimp [x]; rw [inv_div]]
  calc 2 * (10 : ℝ)⁻¹ ^ 4 = x⁻¹ * w₀ := by dsimp [w₀]; field_simp [hx_pos.ne']
    _ < x⁻¹ * Real.lambertW x := mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr hx_pos)
/-- Constant-distortion converse between work-controlled and accuracy-controlled master problems. -/
theorem exists_accuracyParams_of_workParams {N : ℕ} {β r ωBar ωMin ωMax : ℝ}
    (hN : 0 < N) (hβ : 0 < β) (hr : 0 < r) (hωBar : 0 < ωBar)
    (hωMin : 0 < ωMin) (hωLe : ωMin ≤ ωMax) :
    ∃ δBar m M : ℝ, 0 < δBar ∧ 0 < m ∧ m ≤ M ∧
      ∀ (a : Fin N → ℝ) (δStar : Fin N → ℝ), 0 ≤ δStar →
        (((fun k ↦ β * δStar k ^ (-r)) ∈ workFeasibleSet ωBar ωMin ωMax ∧
          IsOptimalWorkSchedule a (fun _ ↦ β) r ωBar ωMin ωMax (fun k ↦ β * δStar k ^ (-r))) ↔
          (δStar ∈ accuracyFeasibleSet (fun _ ↦ β) (powerOracleCost r) δBar m M ∧
            IsOptimalAccuracySchedule a (fun _ ↦ β) (powerOracleCost r) δBar m M δStar)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set δBar : ℝ := (ωBar / ((N : ℝ) * β)) ^ (-1 / r)
  set m : ℝ := (ωMax / β) ^ (-1 / r) / δBar; set M : ℝ := (ωMin / β) ^ (-1 / r) / δBar
  have hδBar : 0 < δBar := Real.rpow_pos_of_pos (div_pos hωBar (mul_pos hNpos hβ)) _
  have hm : 0 < m :=
    div_pos (Real.rpow_pos_of_pos (div_pos (lt_of_lt_of_le hωMin hωLe) hβ) _) hδBar
  have hmM : m ≤ M := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (div_pos hωMin hβ) (div_le_div_of_nonneg_right hωLe hβ.le)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le)) hδBar.le
  have hinv : ∀ {c y : ℝ}, 0 < c → 0 < y → c * ((y / c) ^ (-1 / r)) ^ (-r) = y := fun hc hy ↦ by
    rw [← Real.rpow_mul (div_pos hy hc).le, show (-1 / r) * (-r) = 1 by field_simp [hr.ne'],
      Real.rpow_one, mul_div_cancel₀ _ hc.ne']
  have hωBar_eq : (N : ℝ) * β * δBar ^ (-r) = ωBar := hinv (mul_pos hNpos hβ) hωBar
  have hωMin_eq : β * (M * δBar) ^ (-r) = ωMin := by
    dsimp [M]; rw [div_mul_cancel₀ _ hδBar.ne']; exact hinv hβ hωMin
  have hωMax_eq : β * (m * δBar) ^ (-r) = ωMax := by
    dsimp [m]; rw [div_mul_cancel₀ _ hδBar.ne']; exact hinv hβ (lt_of_lt_of_le hωMin hωLe)
  refine ⟨δBar, m, M, hδBar, hm, hmM, fun a δStar hδStar ↦ ?_⟩
  rw [← hωBar_eq, ← hωMin_eq, ← hωMax_eq]
  exact isOptimalWorkSchedule_const_distortion_iff a hβ hr hδBar hm hmM hδStar
end Refinements

end Papers.arxiv_2309_07787
