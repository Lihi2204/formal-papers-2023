module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2311_13838.CompositeMax

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Rates for Smooth and Strongly Convex Composite Max Problems

Convergence rates of the basic composite subgradient method with optimal target-level step-size
control (Section 3, lines 608–681, and Section 4 `\label{sc-RelSmooth}`, lines 683–763) of Yurii
Nesterov, *Primal subgradient methods with predefined stepsizes* (`arXiv:2311.13838v1`), formalized
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_13838.IsCompSublevelTraj`: primal linearized-sublevel Bregman projection
  trajectory, bridged from the univariate dual step-size rule via
  `isCompSublevelTraj_of_dualRule`, with one-step Bregman decrease, telescoping sum, and step-norm
  rate `exists_step_norm_le`.
- `Papers.arxiv_2311_13838.IsHolderSmoothComp`: componentwise Hölder-smooth upper model on
  `dom_ψ`, bridged from `HolderOnWith` of component Fréchet derivatives via
  `isHolderSmoothComp_of_holderOnWith`, yielding best-iterate rate
  `exists_compositeObj_le_of_holder`, universal complexity bound
  `exists_compositeObj_le_add_eps_of_holder`, and unscaled-`r_0` counterexample
  `exists_th_RateF_unscaled_r0_counterexample`.
- `Papers.arxiv_2311_13838.exOptStep_isMinOn`, `Papers.arxiv_2311_13838.exOptStep_polyak_step`,
  `Papers.arxiv_2311_13838.exOptStep_polyak_lower_bound`,
  `Papers.arxiv_2311_13838.exOptStep_sublevelProj_geom`: planar comparison between classical
  unconstrained-target projected Polyak steps (`Ω(1 / √(k + 1))`) and linearized-sublevel
  projection (`(1 / 2)^k` linear convergence).
- `Papers.arxiv_2311_13838.IsRelSmoothComp`, `Papers.arxiv_2311_13838.IsRelStrongConvexComp`,
  `Papers.arxiv_2311_13838.ergodic_compositeObj_sub_le_of_relSmooth`,
  `Papers.arxiv_2311_13838.norm_sq_le_pow_of_relSmooth_relStrongConvex`: `B`-Euclidean smooth
  ergodic `O(1 / T)` rate and strongly convex linear convergence rate, with anisotropic 2D witness
  `exists_relSmooth_relStrongConvex_diagonal_witness`.

## Source correspondence

- `main.tex`, Section 3 (lines 608–681):
  - `\label{eq-DecStep}` `(3.11)`, `\label{eq-NewF}` `(3.12)`, `\label{eq-RateR}` `(3.13)`:
    `IsCompSublevelTraj`, `isCompSublevelTraj_of_dualRule`,
    `nesterovBregman_succ_le_of_isCompSublevelTraj`, `IsCompSublevelTraj.model_add_le`,
    `sum_nesterovBregman_step_le`, `exists_step_norm_le`.
  - `\label{th-RateF}` (Theorem 1), `\label{eq-Hol}` `(3.14)`, `\label{eq-RateF}` `(3.15)`,
    `\label{eq-UniBound}` `(3.16)`: `IsHolderSmoothComp`, `isHolderSmoothComp_of_norm_sub_le`,
    `isHolderSmoothComp_of_holderOnWith`, `exists_compositeObj_le_of_holder`,
    `exists_compositeObj_le_add_eps_of_holder`, `exists_th_RateF_unscaled_r0_counterexample`.
  - `\label{ex-OptStep}` (Example 2, lines 663–681): `exOptStepSet`, `exOptStepObj`,
    `exOptStep_isMinOn`, `exOptStep_polyak_step`, `exOptStep_polyak_lower_bound`,
    `exOptStep_sublevelProj_step`, `exOptStep_sublevelProj_geom`.
- `main.tex`, Section 4 (`\label{sc-RelSmooth}`, lines 683–763):
  - `\label{def-RSmooth}` `(4.1)`, `\label{eq-FCUp}` `(4.2)`, `\label{eq-NFBound}` `(4.3)`:
    `IsRelSmoothComp`, `compositeObj_le_maxLinearModel_add_of_relSmooth`,
    `compositeObj_succ_le_of_relSmooth`.
  - `\label{th-Smooth}` (Theorem 2), `\label{eq-CRate1}` `(4.4)`, `\label{def-SConv}` `(4.5)`,
    `\label{eq-SCRate1}` `(4.6)`, `\label{eq-DecSF}` `(4.7)`, `\label{eq-FCDown}` `(4.8)`:
    `ergodic_compositeObj_sub_le_of_relSmooth`, `IsRelStrongConvexComp`,
    `maxLinearModel_add_le_compositeObj_of_relStrongConvex`,
    `first_order_opt_of_isMinOn_relSmooth`, `quadratic_growth_of_isMinOn_relSmooth_relStrongConvex`,
    `norm_sq_le_pow_of_relSmooth_relStrongConvex`,
    `exists_relSmooth_relStrongConvex_diagonal_witness`.

## Formalization Notes

- **Missing square root / `2 * r_0` scaling in `(3.13)`, `(3.15)`, and `(3.16)`
  (`arXiv:2311.13838v1`, lines 620–660)**: Line 627 defines `r_0 = β_d(x_0, x_*)` (already a
  squared-norm scale), so `(3.13)` requires `√(2 * r_0) / √(k + 1)` rather than `r_0 / √(k + 1)`,
  Theorem 1 `(3.15)` requires `(2 * r_0) ^ ((1 + ν) / 2)` rather than `r_0 ^ (1 + ν)`, and `(3.16)`
  requires `2 * r_0` rather than `r_0 ^ 2`. On `E = ℝ` with `d(x) = f_0(x) = x^2 / 2`, `ψ = 0`,
  `x_* = 0`, and `x_0 = 1 / 2` (`r_0 = 1 / 8`, `x_1 = 1 / 4`), both printed `(3.13)` at `k = 0`
  (`1 / 4 > 1 / 8`) and printed `(3.15)` at `k = 1` (`1 / 32 > 1 / 128`) fail strictly
  (`exists_th_RateF_unscaled_r0_counterexample`).
- **Unconstrained vs. constrained optimal value in Example 2 (`arXiv:2311.13838v1`, lines
  663–680)**: For `f(x) = (1 / 2) * (x_1)^2 + (1 / 2) * (x_2 - 1)^2` on `Q = {x | x_2 ≤ 0}`, line
  665 prints `f_* = 0` (the unconstrained minimum at `(0, 1) ∉ Q`), whereas the true constrained
  minimum on `Q` is `F_* = 1 / 2` at `x_* = (0, 0)`, which is the target value actually substituted
  into both the projected Polyak formula on line 668 (`f(c, 0) - 1 / 2 = c^2 / 2`, yielding
  `c - c^3 / (2 * (1 + c^2))` and `Θ((k + 1)^{-1/2})` convergence) and the linearized-sublevel
  projection on lines 676–679 (yielding `(1 / 2) * c` and `(1 / 2)^k` linear convergence).
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped InnerProductSpace NNReal Topology

/-! ### Composite linearized-sublevel trajectory and step-norm rate -/

section SublevelTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Trajectory of the composite subgradient method with optimal target-level control: starting at
`x 0 ∈ dom_ψ`, each step admits a Bregman minimizer on the linearized sublevel set at `x k` and
updates `x (k + 1) = sublevelBregmanProj f df ψ d dom_ψ (x k) F_star`. -/
def IsCompSublevelTraj (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (F_star : ℝ) (x : ℕ → E) : Prop :=
  x 0 ∈ dom_ψ ∧
    ∀ k : ℕ,
      (∃ z ∈ compLinearSublevel f df ψ dom_ψ (x k) F_star,
        IsMinOn (nesterovBregman d (x k)) (compLinearSublevel f df ψ dom_ψ (x k) F_star) z) ∧
      x (k + 1) = sublevelBregmanProj f df ψ d dom_ψ (x k) F_star

/-- Definitional unfolding of `IsCompSublevelTraj`. -/
theorem isCompSublevelTraj_def (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (F_star : ℝ) (x : ℕ → E) :
    IsCompSublevelTraj f df ψ d dom_ψ F_star x =
      (x 0 ∈ dom_ψ ∧
        ∀ k : ℕ,
          (∃ z ∈ compLinearSublevel f df ψ dom_ψ (x k) F_star,
            IsMinOn (nesterovBregman d (x k)) (compLinearSublevel f df ψ dom_ψ (x k) F_star) z) ∧
          x (k + 1) = sublevelBregmanProj f df ψ d dom_ψ (x k) F_star) := by rfl

@[simp, grind =]
theorem isCompSublevelTraj_iff {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {F_star : ℝ} {x : ℕ → E} :
    IsCompSublevelTraj f df ψ d dom_ψ F_star x ↔
      x 0 ∈ dom_ψ ∧
        ∀ k : ℕ,
          (∃ z ∈ compLinearSublevel f df ψ dom_ψ (x k) F_star,
            IsMinOn (nesterovBregman d (x k)) (compLinearSublevel f df ψ dom_ψ (x k) F_star) z) ∧
          x (k + 1) = sublevelBregmanProj f df ψ d dom_ψ (x k) F_star := by rfl

/-- Every iterate `x k` of `IsCompSublevelTraj` belongs to `dom_ψ`. -/
theorem IsCompSublevelTraj.mem {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {F_star : ℝ} {x : ℕ → E}
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x) (k : ℕ) :
    x k ∈ dom_ψ := by
  induction k with
  | zero => exact htraj.1
  | succ n _ =>
      obtain ⟨hex, hsucc⟩ := htraj.2 n
      exact hsucc ▸ (sublevelBregmanProj_mem_of_exists hex).1

/-- Linearized sublevel feasibility `maxLinearModel f df (x k) (x (k + 1)) + ψ (x (k + 1)) ≤ F_star`
at every step of `IsCompSublevelTraj`. -/
theorem IsCompSublevelTraj.model_add_le {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {F_star : ℝ} {x : ℕ → E}
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x) (k : ℕ) :
    maxLinearModel f df (x k) (x (k + 1)) + ψ (x (k + 1)) ≤ F_star := by
  obtain ⟨hex, hsucc⟩ := htraj.2 k
  exact hsucc ▸ (sublevelBregmanProj_mem_of_exists hex).2

/-- Bridge from the univariate dual step-size rule to `IsCompSublevelTraj`: if each dual parameter
`lam k ≥ 0` minimizes `lam ↦ compStepVal ... lam - lam * (F(x k) - F_star)` on `Set.Ici 0` and
`x (k + 1) = compStepPoint ... (x k) (lam k)`, then `x` satisfies `IsCompSublevelTraj`. -/
theorem isCompSublevelTraj_of_dualRule {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {F_star : ℝ} {x : ℕ → E} {lam : ℕ → ℝ}
    (hx0 : x 0 ∈ dom_ψ) (hψ_conv : ConvexOn ℝ dom_ψ ψ) (hψ_cont : ContinuousOn ψ dom_ψ)
    (hd : StrongConvexOn dom_ψ 1 d) (hdiff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ d z)
    (hex_prox : ∀ k : ℕ, ∀ mu : ℝ, 0 ≤ mu →
      ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d (x k) mu) dom_ψ z)
    (hlam_nn : ∀ k : ℕ, 0 ≤ lam k)
    (hmin_lam : ∀ k : ℕ, IsMinOn (fun mu ↦ compStepVal f df ψ d dom_ψ (x k) mu -
      mu * (compositeObj f ψ (x k) - F_star)) (Set.Ici (0 : ℝ)) (lam k))
    (hstep : ∀ k : ℕ, x (k + 1) = compStepPoint f df ψ d dom_ψ (x k) (lam k)) :
    IsCompSublevelTraj f df ψ d dom_ψ F_star x := by
  have hx_mem : ∀ k : ℕ, x k ∈ dom_ψ := by
    intro k
    induction k with
    | zero => exact hx0
    | succ n _ =>
        rw [hstep n]
        exact compStepPoint_mem_of_exists (hex_prox n (lam n) (hlam_nn n))
  refine ⟨hx0, fun k ↦ ?_⟩
  have hT_mem : compStepPoint f df ψ d dom_ψ (x k) (lam k) ∈ dom_ψ :=
    compStepPoint_mem_of_exists (hex_prox k (lam k) (hlam_nn k))
  have heq := compStepPoint_eq_sublevelBregmanProj_of_isMinOn (hlam_nn k) hψ_conv
    (hψ_cont _ hT_mem) hd (hx_mem k) (hdiff _ (hx_mem k)) (hex_prox k) (hmin_lam k)
  have hsucc : x (k + 1) = sublevelBregmanProj f df ψ d dom_ψ (x k) F_star :=
    (hstep k).trans heq
  refine ⟨?_, hsucc⟩
  -- Since `sublevelBregmanProj = bregmanProx S d 0 1 (x k)`, verify `T` minimizes `nesterovBregman`
  -- on `compLinearSublevel` directly from optimality of `compStepPoint` and dual optimality!
  let T := compStepPoint f df ψ d dom_ψ (x k) (lam k)
  let Φ : ℝ → ℝ := fun mu ↦
    compStepVal f df ψ d dom_ψ (x k) mu - mu * (compositeObj f ψ (x k) - F_star)
  let D_val : ℝ := F_star - maxLinearModel f df (x k) T - ψ T
  have hΦ_deriv : HasDerivWithinAt Φ D_val (Set.Ici 0) (lam k) := by
    have hd1 := hasDerivWithinAt_compStepVal_Ici_of_exists (hlam_nn k) hψ_conv
      (hψ_cont _ hT_mem) hd (hx_mem k) (hdiff _ (hx_mem k)) (hex_prox k)
    have hd2 : HasDerivWithinAt (fun mu : ℝ ↦ mu * (compositeObj f ψ (x k) - F_star))
        (compositeObj f ψ (x k) - F_star) (Set.Ici 0) (lam k) := by
      simpa using (hasDerivWithinAt_id (lam k) (Set.Ici (0 : ℝ))).mul_const
        (compositeObj f ψ (x k) - F_star)
    exact (hd1.sub hd2).congr_deriv (by dsimp only [D_val, T]; ring)
  have hD_nn : 0 ≤ D_val := by
    have hslope : Tendsto (slope Φ (lam k)) (𝓝[>] (lam k)) (𝓝 D_val) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hΦ_deriv.mono fun mu (hmu : lam k < mu) ↦ (hlam_nn k).trans hmu.le)
    refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun mu (hmu : lam k < mu) ↦ ?_)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmin_lam k ((hlam_nn k).trans hmu.le))) (sub_pos.mpr hmu).le
  have hT_sub : T ∈ compLinearSublevel f df ψ dom_ψ (x k) F_star :=
    mem_compLinearSublevel_iff.mpr ⟨hT_mem, by dsimp only [D_val] at hD_nn; linarith⟩
  have hcomp_zero : lam k * D_val = 0 := by
    rcases eq_or_lt_of_le (hlam_nn k) with h0 | hpos
    · rw [← h0, zero_mul]
    · have htwo : HasDerivAt Φ D_val (lam k) := hΦ_deriv.hasDerivAt (Ici_mem_nhds hpos)
      have hloc : IsLocalMin Φ (lam k) := (hmin_lam k).isLocalMin (Ici_mem_nhds hpos)
      rw [htwo.deriv.symm.trans hloc.deriv_eq_zero, mul_zero]
  refine ⟨T, hT_sub, fun z hz ↦ ?_⟩
  rw [mem_compLinearSublevel_iff] at hz
  change nesterovBregman d (x k) T ≤ nesterovBregman d (x k) z
  have hopt := isMinOn_compStepPoint_of_exists (hex_prox k (lam k) (hlam_nn k)) hz.1
  change compProxObj f df ψ d (x k) (lam k) T ≤ compProxObj f df ψ d (x k) (lam k) z at hopt
  rw [compProxObj_apply, compProxObj_apply] at hopt
  have hmul_np : lam k * (maxLinearModel f df (x k) z + ψ z - F_star) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hlam_nn k) (by linarith [hz.2])
  have hrewT : lam k * (maxLinearModel f df (x k) T + ψ T - compositeObj f ψ (x k)) =
      lam k * (F_star - compositeObj f ψ (x k)) - lam k * D_val := by dsimp only [D_val]; ring
  have hrewz : lam k * (maxLinearModel f df (x k) z + ψ z - compositeObj f ψ (x k)) =
      lam k * (F_star - compositeObj f ψ (x k)) +
        lam k * (maxLinearModel f df (x k) z + ψ z - F_star) := by ring
  linarith

/-- One-step Bregman Fejér decrease along `IsCompSublevelTraj`: for any `x_star ∈ dom_ψ` with
`compositeObj f ψ x_star ≤ F_star`,
`β_d(x (k + 1), x_star) ≤ β_d(x k, x_star) - β_d(x k, x (k + 1))`. -/
theorem nesterovBregman_succ_le_of_isCompSublevelTraj {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {F_star : ℝ}
    {x : ℕ → E} {x_star : E} (hψ : ConvexOn ℝ dom_ψ ψ) (hd : ConvexOn ℝ dom_ψ d)
    (hdiff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ d z)
    (hsub : ∀ i : Fin m, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u)
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x)
    (hx_star : x_star ∈ dom_ψ) (hopt : compositeObj f ψ x_star ≤ F_star) (k : ℕ) :
    nesterovBregman d (x (k + 1)) x_star ≤
      nesterovBregman d (x k) x_star - nesterovBregman d (x k) (x (k + 1)) := by
  obtain ⟨hex, hsucc⟩ := htraj.2 k
  have hx_star_sub : x_star ∈ compLinearSublevel f df ψ dom_ψ (x k) F_star := by
    rw [mem_compLinearSublevel_iff]
    have hle := maxLinearModel_le_maxCompObj (fun i ↦ hsub i (x k) (htraj.mem k)) hx_star
    rw [compositeObj_apply] at hopt
    exact ⟨hx_star, by linarith⟩
  rw [hsucc]
  exact nesterovBregman_sublevelBregmanProj_le_of_exists hψ hd hex
    (hsucc ▸ hdiff _ (htraj.mem (k + 1))) hx_star_sub

/-- Telescoping Bregman step-sum bound along `IsCompSublevelTraj`:
`∑ i ∈ Finset.Iic k, β_d(x i, x (i + 1)) ≤ β_d(x 0, x_star)`. -/
theorem sum_nesterovBregman_step_le {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {F_star : ℝ} {x : ℕ → E} {x_star : E}
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : ConvexOn ℝ dom_ψ d)
    (hdiff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ d z)
    (hsub : ∀ i : Fin m, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u)
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x)
    (hx_star : x_star ∈ dom_ψ) (hopt : compositeObj f ψ x_star ≤ F_star) (k : ℕ) :
    ∑ i ∈ Finset.Iic k, nesterovBregman d (x i) (x (i + 1)) ≤ nesterovBregman d (x 0) x_star := by
  have htel : nesterovBregman d (x (k + 1)) x_star +
      ∑ i ∈ Finset.Iic k, nesterovBregman d (x i) (x (i + 1)) ≤
      nesterovBregman d (x 0) x_star := by
    induction k with
    | zero =>
        have hIic0 : (Finset.Iic 0 : Finset ℕ) = {0} := rfl
        rw [hIic0, Finset.sum_singleton]
        linarith [nesterovBregman_succ_le_of_isCompSublevelTraj hψ hd hdiff hsub htraj hx_star
          hopt 0]
    | succ n ih =>
        have hIic : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
          ext i; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [hIic, Finset.sum_insert (by simp)]
        linarith [nesterovBregman_succ_le_of_isCompSublevelTraj hψ hd hdiff hsub htraj hx_star
          hopt (n + 1)]
  linarith [nesterovBregman_nonneg hd (htraj.mem (k + 1)) hx_star (hdiff _ (htraj.mem (k + 1)))]

/-- Global best-step primal displacement rate under `1`-strong convexity of `d`: for every `k : ℕ`,
there exists `i ≤ k` with `‖x i - x (i + 1)‖ ≤ √(2 * β_d(x 0, x_star)) / √(k + 1)`. -/
theorem exists_step_norm_le {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {F_star : ℝ} {x : ℕ → E} {x_star : E}
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hdiff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ d z)
    (hsub : ∀ i : Fin m, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u)
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x)
    (hx_star : x_star ∈ dom_ψ) (hopt : compositeObj f ψ x_star ≤ F_star) (k : ℕ) :
    ∃ i ≤ k, ‖x i - x (i + 1)‖ ≤
      Real.sqrt (2 * nesterovBregman d (x 0) x_star) / Real.sqrt ((k : ℝ) + 1) := by
  have hd_conv : ConvexOn ℝ dom_ψ d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hr0_nn : 0 ≤ nesterovBregman d (x 0) x_star :=
    nesterovBregman_nonneg hd_conv (htraj.mem 0) hx_star (hdiff _ (htraj.mem 0))
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let R : ℝ := Real.sqrt (2 * nesterovBregman d (x 0) x_star) / Real.sqrt ((k : ℝ) + 1)
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hR_sq : R ^ 2 = 2 * (nesterovBregman d (x 0) x_star / ((k : ℝ) + 1)) := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le, mul_div_assoc]
  by_contra! hgt
  have hstep_gt : ∀ i ∈ Finset.Iic k,
      nesterovBregman d (x 0) x_star / ((k : ℝ) + 1) < nesterovBregman d (x i) (x (i + 1)) := by
    intro i hi
    have hi_le : i ≤ k := Finset.mem_Iic.mp hi
    have hsq_lt : R ^ 2 < ‖x i - x (i + 1)‖ ^ 2 :=
      pow_lt_pow_left₀ (hgt i hi_le) hR_nn two_ne_zero
    have hbreg := nesterovBregman_ge_half_norm_sq hd (htraj.mem i) (htraj.mem (i + 1))
      (hdiff _ (htraj.mem i))
    rw [hR_sq] at hsq_lt
    linarith
  have hsum_gt : ∑ _i ∈ Finset.Iic k, (nesterovBregman d (x 0) x_star / ((k : ℝ) + 1)) <
      ∑ i ∈ Finset.Iic k, nesterovBregman d (x i) (x (i + 1)) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩ hstep_gt
  have hcard : ∑ _i ∈ Finset.Iic k, (nesterovBregman d (x 0) x_star / ((k : ℝ) + 1)) =
      nesterovBregman d (x 0) x_star := by
    rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ hk_pos.ne']
  rw [hcard] at hsum_gt
  linarith [sum_nesterovBregman_step_le hψ hd_conv hdiff hsub htraj hx_star hopt k]

end SublevelTrajectory

/-! ### Hölder-smooth components, universal convergence rate, and unscaled-`r_0` erratum -/

section HolderSmoothDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Componentwise Hölder-smooth upper model on `dom_ψ`: for every `i : Fin m` and `x, y ∈ dom_ψ`,
`f i y ≤ f i x + df i x (y - x) + (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν)`. -/
def IsHolderSmoothComp (dom_ψ : Set E) (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ν L_ν : ℝ) : Prop :=
  ∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
    f i y ≤ f i x + df i x (y - x) + (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν)

/-- Definitional unfolding of `IsHolderSmoothComp`. -/
theorem isHolderSmoothComp_def (dom_ψ : Set E) (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) (ν L_ν : ℝ) :
    IsHolderSmoothComp dom_ψ f df ν L_ν =
      (∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
        f i y ≤ f i x + df i x (y - x) + (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν)) := by rfl

@[simp, grind =]
theorem isHolderSmoothComp_iff {dom_ψ : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ν L_ν : ℝ} :
    IsHolderSmoothComp dom_ψ f df ν L_ν ↔
      ∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
        f i y ≤ f i x + df i x (y - x) + (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν) := by rfl

/-- Fundamental-theorem-of-calculus derivation of `IsHolderSmoothComp` on convex `dom_ψ` from
component Fréchet differentiability within `dom_ψ` and `ν`-Hölder continuity of `df i` (`0 ≤ ν`). -/
theorem isHolderSmoothComp_of_norm_sub_le {dom_ψ : Set E} (hconv : Convex ℝ dom_ψ)
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {ν L_ν : ℝ}
    (hν : 0 ≤ ν)
    (hfderiv : ∀ i : Fin m, ∀ x ∈ dom_ψ, HasFDerivWithinAt (f i) (df i x) dom_ψ x)
    (hhol : ∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ, ‖df i y - df i x‖ ≤ L_ν * ‖y - x‖ ^ ν) :
    IsHolderSmoothComp dom_ψ f df ν L_ν := by
  rw [isHolderSmoothComp_iff]
  intro i x hx y hy
  have h1ν_pos : 0 < 1 + ν := by linarith
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_mem : MapsTo γ (Set.Icc 0 1) dom_ψ := by
    intro t ht
    have heq : γ t = (1 - t) • x + t • y := by dsimp only [γ]; module
    rw [heq]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let c : ℝ := (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν)
  let φ : ℝ → ℝ := fun t ↦ f i (γ t) - f i x - t * df i x (y - x) - c * t ^ (1 + ν)
  let φ' : ℝ → ℝ := fun t ↦ df i (γ t) (y - x) - df i x (y - x) - c * ((1 + ν) * t ^ ν)
  have hline : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hg_deriv_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ f i (γ s)) (df i (γ t) (y - x)) (Set.Icc 0 1) t := by
    intro t ht
    exact (hfderiv i (γ t) (hγ_mem ht)).comp_hasDerivWithinAt t
      (hline t).hasDerivWithinAt hγ_mem
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    have hg_cont : ContinuousOn (fun s ↦ f i (γ s)) (Set.Icc 0 1) :=
      fun t ht ↦ (hg_deriv_Icc t ht).continuousWithinAt
    refine ((hg_cont.sub continuousOn_const).sub
      (continuousOn_id.mul continuousOn_const)).sub
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr h1ν_pos.le))
  have hφ_antitone : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Icc 0 1) hφ_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht ⊢
      have hd_g : HasDerivWithinAt (fun s ↦ f i (γ s)) (df i (γ t) (y - x)) (Set.Ioo 0 1) t :=
        (hg_deriv_Icc t ⟨ht.1.le, ht.2.le⟩).mono Ioo_subset_Icc_self
      have hd_lin : HasDerivWithinAt (fun s : ℝ ↦ s * df i x (y - x)) (df i x (y - x))
          (Set.Ioo 0 1) t := by
        simpa using ((hasDerivAt_id t).mul_const (df i x (y - x))).hasDerivWithinAt
      have hd_pow : HasDerivWithinAt (fun s : ℝ ↦ c * s ^ (1 + ν))
          (c * ((1 + ν) * t ^ ν)) (Set.Ioo 0 1) t := by
        have hp := (Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl ht.1.ne')).const_mul c
        rw [show 1 + ν - 1 = ν by ring] at hp
        exact hp.hasDerivWithinAt
      exact ((hd_g.sub_const (f i x)).sub hd_lin).sub hd_pow
    · intro t ht
      rw [interior_Icc] at ht
      dsimp only [φ']
      have hdiff_le : df i (γ t) (y - x) - df i x (y - x) ≤ L_ν * ‖y - x‖ ^ (1 + ν) * t ^ ν := by
        calc
          df i (γ t) (y - x) - df i x (y - x) = (df i (γ t) - df i x) (y - x) := by
            rw [sub_apply]
          _ ≤ ‖df i (γ t) - df i x‖ * ‖y - x‖ :=
            (le_abs_self _).trans (Real.norm_eq_abs _ ▸ (df i (γ t) - df i x).le_opNorm (y - x))
          _ ≤ (L_ν * ‖γ t - x‖ ^ ν) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (hhol i x hx (γ t) (hγ_mem ⟨ht.1.le, ht.2.le⟩))
              (norm_nonneg _)
          _ = L_ν * ‖y - x‖ ^ (1 + ν) * t ^ ν := by
            have hγx : ‖γ t - x‖ = t * ‖y - x‖ := by
              dsimp only [γ]
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
            rw [hγx, Real.mul_rpow ht.1.le (norm_nonneg _),
              show ‖y - x‖ ^ (1 + ν) = ‖y - x‖ ^ ν * ‖y - x‖ by
                rw [add_comm (1 : ℝ) ν, Real.rpow_add_one' (norm_nonneg _) (by linarith)]]
            ring
      have hc_simp : c * ((1 + ν) * t ^ ν) = L_ν * ‖y - x‖ ^ (1 + ν) * t ^ ν := by
        dsimp only [c]
        have h1ν_ne : 1 + ν ≠ 0 := h1ν_pos.ne'
        field_simp
      linarith
  have h10 : φ 1 ≤ φ 0 :=
    hφ_antitone ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, γ]
    rw [zero_smul, add_zero, sub_self, zero_mul, sub_zero, Real.zero_rpow h1ν_pos.ne', mul_zero,
      sub_zero]
  have hφ1 : φ 1 = f i y - f i x - df i x (y - x) - c := by
    dsimp only [φ, γ]
    rw [one_smul, add_sub_cancel, one_mul, Real.one_rpow, mul_one]
  rw [hφ0, hφ1] at h10
  dsimp only [c] at h10
  linarith

/-- Bridge from Mathlib's `HolderOnWith` on `df i` over a convex domain `dom_ψ` to
`IsHolderSmoothComp`. -/
theorem isHolderSmoothComp_of_holderOnWith {dom_ψ : Set E} (hconv : Convex ℝ dom_ψ)
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {ν : ℝ≥0} {L_ν : ℝ≥0}
    (hfderiv : ∀ i : Fin m, ∀ x ∈ dom_ψ, HasFDerivWithinAt (f i) (df i x) dom_ψ x)
    (hhol : ∀ i : Fin m, HolderOnWith L_ν ν (df i) dom_ψ) :
    IsHolderSmoothComp dom_ψ f df (ν : ℝ) (L_ν : ℝ) := by
  refine isHolderSmoothComp_of_norm_sub_le hconv ν.coe_nonneg hfderiv
    fun i x hx y hy ↦ ?_
  simpa [dist_eq_norm] using (hhol i).dist_le hy hx

end HolderSmoothDefs

section HolderSmoothRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Composite upper model bound under `IsHolderSmoothComp`: for all `x, y ∈ dom_ψ`,
`compositeObj f ψ y ≤ maxLinearModel f df x y + ψ y + (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν)`. -/
theorem compositeObj_le_maxLinearModel_add_of_holder {dom_ψ : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} (ψ : E → ℝ) {ν L_ν : ℝ}
    (hhol : IsHolderSmoothComp dom_ψ f df ν L_ν) {x y : E} (hx : x ∈ dom_ψ) (hy : y ∈ dom_ψ) :
    compositeObj f ψ y ≤
      maxLinearModel f df x y + ψ y + (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν) := by
  rw [compositeObj_apply]
  have hmax : maxCompObj f y ≤ maxLinearModel f df x y + (L_ν / (1 + ν)) * ‖y - x‖ ^ (1 + ν) := by
    rw [maxCompObj_le_iff]
    intro i
    linarith [isHolderSmoothComp_iff.mp hhol i x hx y hy, le_maxLinearModel f df x y i]
  linarith

/-- **Best-iterate convergence rate for Hölder-smooth composite max problems**: for
`ν ∈ Set.Icc (0 : ℝ) 1`, `0 ≤ L_ν`, and `1 ≤ k`, there exists `i ≤ k` such that
`compositeObj f ψ (x i) ≤ F_star + (L_ν / (1 + ν)) * (2 * β_d(x 0, x_star)) ^ ((1 + ν) / 2) *
  (1 / (k : ℝ)) ^ ((1 + ν) / 2)`. -/
theorem exists_compositeObj_le_of_holder {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {F_star ν L_ν : ℝ} {x : ℕ → E} {x_star : E}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L_ν)
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hdiff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ d z)
    (hsub : ∀ i : Fin m, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u)
    (hhol : IsHolderSmoothComp dom_ψ f df ν L_ν)
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x)
    (hx_star : x_star ∈ dom_ψ) (hopt : compositeObj f ψ x_star ≤ F_star)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ i ≤ k, compositeObj f ψ (x i) ≤
      F_star + (L_ν / (1 + ν)) *
        (2 * nesterovBregman d (x 0) x_star) ^ ((1 + ν) / 2) *
        (1 / (k : ℝ)) ^ ((1 + ν) / 2) := by
  have hd_conv : ConvexOn ℝ dom_ψ d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hr0_nn : 0 ≤ nesterovBregman d (x 0) x_star :=
    nesterovBregman_nonneg hd_conv (htraj.mem 0) hx_star (hdiff _ (htraj.mem 0))
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  obtain ⟨j, hj_le, hnorm⟩ :=
    exists_step_norm_le hψ hd hdiff hsub htraj hx_star hopt (k - 1)
  refine ⟨j + 1, by omega, ?_⟩
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : k - 1 + 1 = k := by omega
    exact_mod_cast this
  rw [hk_cast] at hnorm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hF_step := compositeObj_le_maxLinearModel_add_of_holder ψ hhol (htraj.mem j)
    (htraj.mem (j + 1))
  have hmod := htraj.model_add_le j
  rw [norm_sub_rev (x (j + 1)) (x j)] at hF_step
  have hpow_le : ‖x j - x (j + 1)‖ ^ (1 + ν) ≤
      (Real.sqrt (2 * nesterovBregman d (x 0) x_star) / Real.sqrt (k : ℝ)) ^ (1 + ν) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm h1ν_pos.le
  have hrhs_eq : (Real.sqrt (2 * nesterovBregman d (x 0) x_star) / Real.sqrt (k : ℝ)) ^ (1 + ν) =
      (2 * nesterovBregman d (x 0) x_star) ^ ((1 + ν) / 2) * (1 / (k : ℝ)) ^ ((1 + ν) / 2) := by
    have hdiv : Real.sqrt (2 * nesterovBregman d (x 0) x_star) / Real.sqrt (k : ℝ) =
        Real.sqrt (2 * nesterovBregman d (x 0) x_star) * Real.sqrt (1 / (k : ℝ)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    rw [hdiv, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hrhs_eq] at hpow_le
  have hmul_le := mul_le_mul_of_nonneg_left hpow_le (div_nonneg hL h1ν_pos.le)
  linarith

/-- **Universal iteration complexity bound**: for `0 < ε`, `ν ∈ Set.Icc (0 : ℝ) 1`, `0 ≤ L_ν`, and
any `k ≥ 1` with `(L_ν / ((1 + ν) * ε)) ^ (2 / (1 + ν)) * (2 * β_d(x 0, x_star)) ≤ (k : ℝ)`, there
exists `i ≤ k` with `compositeObj f ψ (x i) ≤ F_star + ε`. -/
theorem exists_compositeObj_le_add_eps_of_holder {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {F_star ν L_ν ε : ℝ}
    {x : ℕ → E} {x_star : E} (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L_ν) (hε : 0 < ε)
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hdiff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ d z)
    (hsub : ∀ i : Fin m, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u)
    (hhol : IsHolderSmoothComp dom_ψ f df ν L_ν)
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x)
    (hx_star : x_star ∈ dom_ψ) (hopt : compositeObj f ψ x_star ≤ F_star)
    {k : ℕ} (hk : 1 ≤ k)
    (hk_bound : (L_ν / ((1 + ν) * ε)) ^ (2 / (1 + ν)) *
      (2 * nesterovBregman d (x 0) x_star) ≤ (k : ℝ)) :
    ∃ i ≤ k, compositeObj f ψ (x i) ≤ F_star + ε := by
  obtain ⟨i, hi, hrate⟩ := exists_compositeObj_le_of_holder hν hL hψ hd hdiff hsub hhol htraj
    hx_star hopt hk
  refine ⟨i, hi, hrate.trans ?_⟩
  have hd_conv : ConvexOn ℝ dom_ψ d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hr0_nn : 0 ≤ nesterovBregman d (x 0) x_star :=
    nesterovBregman_nonneg hd_conv (htraj.mem 0) hx_star (hdiff _ (htraj.mem 0))
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [hε.le]
  · have hdiv_le : (2 * nesterovBregman d (x 0) x_star) * (1 / (k : ℝ)) ≤
        (((1 + ν) * ε) / L_ν) ^ (2 / (1 + ν)) := by
      have ha_pos : 0 < L_ν / ((1 + ν) * ε) := by positivity
      have hapow_pos : 0 < (L_ν / ((1 + ν) * ε)) ^ (2 / (1 + ν)) :=
        Real.rpow_pos_of_pos ha_pos _
      have h1 : 2 * nesterovBregman d (x 0) x_star ≤
          (k : ℝ) / (L_ν / ((1 + ν) * ε)) ^ (2 / (1 + ν)) :=
        (le_div_iff₀ hapow_pos).mpr (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      have hrw : (k : ℝ) / (L_ν / ((1 + ν) * ε)) ^ (2 / (1 + ν)) * (1 / (k : ℝ)) =
          (((1 + ν) * ε) / L_ν) ^ (2 / (1 + ν)) := by
        rw [div_mul_eq_mul_div, mul_one_div, div_self hk_pos.ne', one_div,
          ← Real.inv_rpow ha_pos.le, inv_div]
      rwa [hrw] at h2
    have hp_nn : 0 ≤ (1 + ν) / 2 := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hdiv_le hp_nn
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity),
      show (2 / (1 + ν)) * ((1 + ν) / 2) = 1 by field_simp, Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (div_nonneg hL_pos.le h1ν_pos.le)
    have hcancel : (L_ν / (1 + ν)) * (((1 + ν) * ε) / L_ν) = ε := by
      have : L_ν ≠ 0 := hL_pos.ne'
      have : 1 + ν ≠ 0 := h1ν_pos.ne'
      field_simp
    linarith

/-- Counterexample for unscaled initial Bregman distance `r_0`: on `E = ℝ`,
`dom_ψ = Set.Icc (-1) 1`, `ψ = 0`, `d(x) = f_0(x) = (1 / 2) * x ^ 2`, `ν = 1`, `L_ν = 1`,
`x_star = 0`, `F_star = 0`, and `x 0 = 1 / 2` (`r_0 = β_d(x 0, x_star) = 1 / 8`), the unique
composite trajectory satisfies `x 1 = 1 / 4`, violating both the unscaled step-norm bound
`‖x 0 - x 1‖ ≤ r_0 / √1` (`1 / 4 > 1 / 8`) and the unscaled objective rate
`min(F(x 0), F(x 1)) ≤ F_star + (L_ν * r_0 ^ (1 + ν) / (1 + ν)) * (1 / 1) ^ 1`
(`1 / 32 > 1 / 128`). -/
theorem exists_th_RateF_unscaled_r0_counterexample :
    let dom_ψ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun _ ↦ 0
    let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let f : Fin 1 → ℝ → ℝ := fun _ z ↦ (1 / 2 : ℝ) * z ^ 2
    let df : Fin 1 → ℝ → StrongDual ℝ ℝ := fun _ z ↦ z • ContinuousLinearMap.id ℝ ℝ
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    ConvexOn ℝ dom_ψ ψ ∧ StrongConvexOn dom_ψ 1 d ∧
      (∀ z ∈ dom_ψ, DifferentiableAt ℝ d z) ∧
      (∀ i : Fin 1, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u) ∧
      IsHolderSmoothComp dom_ψ f df 1 1 ∧
      IsCompSublevelTraj f df ψ d dom_ψ 0 x ∧
      (0 : ℝ) ∈ dom_ψ ∧ compositeObj f ψ 0 ≤ 0 ∧
      nesterovBregman d (x 0) 0 = 1 / 8 ∧ x 1 = 1 / 4 ∧
      nesterovBregman d (x 0) 0 / Real.sqrt ((0 : ℝ) + 1) < ‖x 0 - x 1‖ ∧
      0 + (1 * nesterovBregman d (x 0) 0 ^ (1 + (1 : ℝ)) / (1 + 1)) *
        (1 / (1 : ℝ)) ^ ((1 + (1 : ℝ)) / 2) <
        min (compositeObj f ψ (x 0)) (compositeObj f ψ (x 1)) := by
  intro dom_ψ ψ d f df x
  have hconv_dom : Convex ℝ dom_ψ := convex_Icc (-1) 1
  have hψ_conv : ConvexOn ℝ dom_ψ ψ := convexOn_const 0 hconv_dom
  have hd_eq : d = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; simp [d, Real.norm_eq_abs, sq_abs]
  have hd_sc : StrongConvexOn dom_ψ 1 d := hd_eq ▸ strongConvexOn_half_norm_sq hconv_dom
  have hd_fderiv : ∀ z : ℝ, HasFDerivAt d (z • ContinuousLinearMap.id ℝ ℝ) z := by
    intro z
    have hd1 : HasDerivAt d z z := by
      simpa [d] using ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ))
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ z = z • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [mul_comm]
    exact hclm ▸ hd1.hasFDerivAt
  have hd_diff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ d z := fun z _ ↦ (hd_fderiv z).differentiableAt
  have hbreg_eval : ∀ u v : ℝ, nesterovBregman d u v = (1 / 2 : ℝ) * (u - v) ^ 2 := by
    intro u v
    rw [nesterovBregman_eq_of_hasFDerivAt (hd_fderiv u) v]
    simp only [d, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hlin_eval : ∀ u v : ℝ, maxLinearModel f df u v = u * v - (1 / 2 : ℝ) * u ^ 2 := by
    intro u v
    rw [maxLinearModel_apply]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [huniv, Finset.sup'_singleton, f, df, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hF_eval : ∀ u : ℝ, compositeObj f ψ u = (1 / 2 : ℝ) * u ^ 2 := by
    intro u
    rw [compositeObj_apply, maxCompObj_apply]
    simp [f, ψ]
  have hsub : ∀ i : Fin 1, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u := by
    intro i u _; rw [isSubgradOn_iff]; intro v _; fin_cases i
    simp only [f, df, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith [sq_nonneg (v - u)]
  have hhol : IsHolderSmoothComp dom_ψ f df 1 1 := by
    rw [isHolderSmoothComp_iff]; intro i u _ v _; fin_cases i
    simp only [f, df, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
    linarith
  have hx_mem : ∀ k : ℕ, x k ∈ dom_ψ := by
    intro k; dsimp only [x, dom_ψ]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hle1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by linarith, hle1⟩
  have htraj : IsCompSublevelTraj f df ψ d dom_ψ 0 x := by
    refine ⟨hx_mem 0, fun k ↦ ?_⟩
    have hx_pos : 0 < x k := by dsimp only [x]; positivity
    have hsucc_eq : x (k + 1) = (1 / 2 : ℝ) * x k := by dsimp only [x]; ring
    have hmem_sub : x (k + 1) ∈ compLinearSublevel f df ψ dom_ψ (x k) 0 := by
      rw [mem_compLinearSublevel_iff, hlin_eval]
      refine ⟨hx_mem (k + 1), ?_⟩
      rw [hsucc_eq]
      simp only [ψ]; linarith [sq_nonneg (x k)]
    have hmin_sub : IsMinOn (nesterovBregman d (x k))
        (compLinearSublevel f df ψ dom_ψ (x k) 0) (x (k + 1)) := by
      intro z hz
      rw [mem_compLinearSublevel_iff, hlin_eval] at hz
      simp only [ψ, add_zero] at hz
      have hz_le : z ≤ (1 / 2 : ℝ) * x k := by
        have hm : x k * z ≤ x k * ((1 / 2 : ℝ) * x k) := by linarith [hz.2]
        exact le_of_mul_le_mul_left hm hx_pos
      change nesterovBregman d (x k) (x (k + 1)) ≤ nesterovBregman d (x k) z
      rw [hbreg_eval, hbreg_eval, hsucc_eq]
      have hdiff_ge : (1 / 2 : ℝ) * x k ≤ x k - z := by linarith
      have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * x k := by positivity
      have hsq : ((1 / 2 : ℝ) * x k) ^ 2 ≤ (x k - z) ^ 2 :=
        pow_le_pow_left₀ hdiff_nn hdiff_ge 2
      rw [show x k - (1 / 2 : ℝ) * x k = (1 / 2 : ℝ) * x k by ring]
      linarith
    exact ⟨⟨x (k + 1), hmem_sub, hmin_sub⟩,
      (sublevelBregmanProj_eq_of_isMinOn hψ_conv hd_sc hmem_sub hmin_sub).symm⟩
  have hr0 : nesterovBregman d (x 0) 0 = 1 / 8 := by
    rw [hbreg_eval]; dsimp only [x]; norm_num
  have hx1 : x 1 = 1 / 4 := by dsimp only [x]; norm_num
  refine ⟨hψ_conv, hd_sc, hd_diff, hsub, hhol, htraj, by norm_num [dom_ψ],
    by rw [hF_eval]; norm_num, hr0, hx1, ?_, ?_⟩
  · rw [hr0, hx1]; dsimp only [x]; rw [Real.norm_eq_abs]; norm_num
  · rw [hr0, hF_eval (x 0), hF_eval (x 1), hx1]
    dsimp only [x]
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num

end HolderSmoothRate

/-! ### Planar comparison of projected Polyak and sublevel Bregman steps -/

section ExampleOptStep

/-- Lower half-plane feasible set `Q = {x ∈ ℝ² | x_2 ≤ 0}` in the planar step comparison. -/
def exOptStepSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 1 ≤ 0}

/-- Definitional unfolding of `exOptStepSet`. -/
theorem exOptStepSet_def :
    exOptStepSet = {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_exOptStepSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exOptStepSet ↔ x.ofLp 1 ≤ 0 := by rfl

/-- Planar quadratic objective `f(x) = (1 / 2) * x_1 ^ 2 + (1 / 2) * (x_2 - 1) ^ 2`. -/
noncomputable def exOptStepObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 2 : ℝ) * (x.ofLp 1 - 1) ^ 2

/-- Unapplied definitional unfolding of `exOptStepObj`. -/
theorem exOptStepObj_def :
    exOptStepObj = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 2 : ℝ) * (x.ofLp 1 - 1) ^ 2 := by rfl

@[simp, grind =]
theorem exOptStepObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exOptStepObj x = (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 2 : ℝ) * (x.ofLp 1 - 1) ^ 2 := by rfl

/-- Gradient vector `∇f(x) = (x_1, x_2 - 1)` of `exOptStepObj`. -/
noncomputable def exOptStepGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 - 1]

/-- Unapplied definitional unfolding of `exOptStepGrad`. -/
theorem exOptStepGrad_def :
    exOptStepGrad = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 - 1] := by rfl

@[simp, grind =]
theorem exOptStepGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exOptStepGrad x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 - 1] := by rfl

/-- Euclidean orthogonal projection `π_Q(z) = (z_1, min z_2 0)` onto `exOptStepSet`. -/
noncomputable def exOptStepProj (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.ofLp 0, min (z.ofLp 1) 0]

/-- Unapplied definitional unfolding of `exOptStepProj`. -/
theorem exOptStepProj_def :
    exOptStepProj = fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![z.ofLp 0, min (z.ofLp 1) 0] := by rfl

@[simp, grind =]
theorem exOptStepProj_apply (z : EuclideanSpace ℝ (Fin 2)) :
    exOptStepProj z = WithLp.toLp 2 ![z.ofLp 0, min (z.ofLp 1) 0] := by rfl

private lemma euclideanSpace_two_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- `exOptStepProj z` is the nearest-point Euclidean projection of `z` onto `exOptStepSet`. -/
theorem exOptStepProj_isMinOn (z : EuclideanSpace ℝ (Fin 2)) :
    exOptStepProj z ∈ exOptStepSet ∧
      ∀ y ∈ exOptStepSet, ‖z - exOptStepProj z‖ ≤ ‖z - y‖ := by
  refine ⟨by simp [exOptStepProj_apply], fun y hy ↦ ?_⟩
  rw [mem_exOptStepSet_iff] at hy
  have hsq : ‖z - exOptStepProj z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
    rw [euclideanSpace_two_norm_sq, euclideanSpace_two_norm_sq]
    simp only [exOptStepProj_apply, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, zero_pow two_ne_zero, zero_add]
    rcases le_total (z.ofLp 1) 0 with hz1 | hz1
    · rw [min_eq_left hz1, sub_self, zero_pow two_ne_zero]; positivity
    · rw [min_eq_right hz1, sub_zero]
      have h1 : z.ofLp 1 ≤ z.ofLp 1 - y.ofLp 1 := by linarith
      exact (pow_le_pow_left₀ hz1 h1 2).trans (by linarith [sq_nonneg (z.ofLp 0 - y.ofLp 0)])
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Unique constrained minimizer of `exOptStepObj` on `exOptStepSet` at `0` with optimal value
`1 / 2`, whereas the unconstrained minimizer `(0, 1)` with value `0` lies outside `exOptStepSet`. -/
theorem exOptStep_isMinOn :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ exOptStepSet ∧
      exOptStepObj 0 = 1 / 2 ∧
      IsMinOn exOptStepObj exOptStepSet 0 ∧
      (∀ x ∈ exOptStepSet, exOptStepObj x ≤ 1 / 2 → x = 0) ∧
      exOptStepObj (WithLp.toLp 2 ![0, 1]) = 0 ∧
      WithLp.toLp 2 ![0, 1] ∉ exOptStepSet := by
  have hval0 : exOptStepObj 0 = 1 / 2 := by simp [exOptStepObj_apply]
  refine ⟨by simp, hval0, fun x hx ↦ ?_, fun x hx hle ↦ ?_, by simp [exOptStepObj_apply],
    by simp⟩
  · change exOptStepObj 0 ≤ exOptStepObj x
    rw [hval0, exOptStepObj_apply]
    rw [mem_exOptStepSet_iff] at hx
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  · rw [mem_exOptStepSet_iff] at hx
    rw [exOptStepObj_apply] at hle
    have hx0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    ext i; fin_cases i <;> simp [hx0, hx1]

/-- Projected Polyak step formula from `(c, 0)` using constrained optimal value `F_star = 1 / 2`:
`π_Q(x_k - ((f(x_k) - 1 / 2) / ‖∇f(x_k)‖ ^ 2) • ∇f(x_k)) = (c - c^3 / (2 * (1 + c^2)), 0)`. -/
theorem exOptStep_polyak_step (c : ℝ) :
    let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
    exOptStepProj (x_k - ((exOptStepObj x_k - 1 / 2) / ‖exOptStepGrad x_k‖ ^ 2) •
      exOptStepGrad x_k) =
      WithLp.toLp 2 ![c - c ^ 3 / (2 * (1 + c ^ 2)), 0] := by
  intro x_k
  have hgrad_sq : ‖exOptStepGrad x_k‖ ^ 2 = 1 + c ^ 2 := by
    rw [euclideanSpace_two_norm_sq]
    simp only [exOptStepGrad_apply, WithLp.ofLp_toLp, x_k, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hf_sub : exOptStepObj x_k - 1 / 2 = (1 / 2 : ℝ) * c ^ 2 := by
    simp only [exOptStepObj_apply, x_k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [exOptStepProj_apply, hgrad_sq, hf_sub]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, x_k, exOptStepGrad_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    have hpos : 0 < 1 + c ^ 2 := by positivity
    field_simp
  · simp only [Fin.mk_one, x_k, exOptStepGrad_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnn : 0 ≤ 0 - (1 / 2 * c ^ 2 / (1 + c ^ 2)) * (0 - 1) := by
      have : 0 - (1 / 2 * c ^ 2 / (1 + c ^ 2)) * (0 - 1) =
          (1 / 2 : ℝ) * c ^ 2 / (1 + c ^ 2) := by ring
      rw [this]; positivity
    exact min_eq_right hnn

/-- Exact `Θ(1 / √(k + 1))` sublinear rate of the projected Polyak coordinate recursion
`c (k + 1) = c k - (c k) ^ 3 / (2 * (1 + (c k) ^ 2))` starting at `c 0 > 0`: for every `k : ℕ`,
`0 < c k`, `1 / √(k + 1 / (c 0) ^ 2) ≤ c k`, and
`c k ≤ √((1 + (c 0) ^ 2) / (k + 1 + (c 0) ^ (-2 : ℤ)))`. -/
theorem exOptStep_polyak_lower_bound {c : ℕ → ℝ} (hc0 : 0 < c 0)
    (hrec : ∀ k : ℕ, c (k + 1) = c k - (c k) ^ 3 / (2 * (1 + (c k) ^ 2))) (k : ℕ) :
    0 < c k ∧
      c 0 / Real.sqrt (1 + (c 0) ^ 2 * (k : ℝ)) ≤ c k ∧
      c k ≤ Real.sqrt ((1 + (c 0) ^ 2) / ((k : ℝ) + (1 + (c 0) ^ 2) / (c 0) ^ 2)) := by
  have hpos_antitone : ∀ n : ℕ, 0 < c n ∧ c n ≤ c 0 := by
    intro n
    induction n with
    | zero => exact ⟨hc0, le_rfl⟩
    | succ m ih =>
        have hfac : c (m + 1) = c m * ((2 + (c m) ^ 2) / (2 * (1 + (c m) ^ 2))) := by
          rw [hrec m]
          have : 0 < 2 * (1 + (c m) ^ 2) := by positivity
          field_simp; ring
        have hpos_m : 0 < c (m + 1) := by rw [hfac]; have := ih.1; positivity
        have hle_m : c (m + 1) ≤ c m := by
          rw [hrec m]
          have : 0 ≤ (c m) ^ 3 / (2 * (1 + (c m) ^ 2)) := by have := ih.1; positivity
          linarith
        exact ⟨hpos_m, hle_m.trans ih.2⟩
  have hinv_bounds : 1 / (c 0) ^ 2 + (k : ℝ) / (1 + (c 0) ^ 2) ≤ 1 / (c k) ^ 2 ∧
      1 / (c k) ^ 2 ≤ 1 / (c 0) ^ 2 + (k : ℝ) := by
    induction k with
    | zero => simp
    | succ m ih =>
        have hcm_pos : 0 < c m := (hpos_antitone m).1
        have hcm_le : c m ≤ c 0 := (hpos_antitone m).2
        have hcm_sq_le : (c m) ^ 2 ≤ (c 0) ^ 2 := pow_le_pow_left₀ hcm_pos.le hcm_le 2
        have hfac : c (m + 1) = c m * ((2 + (c m) ^ 2) / (2 * (1 + (c m) ^ 2))) := by
          rw [hrec m]
          have : 0 < 2 * (1 + (c m) ^ 2) := by positivity
          field_simp; ring
        have hstep_diff : 1 / (c (m + 1)) ^ 2 - 1 / (c m) ^ 2 =
            (4 + 3 * (c m) ^ 2) / (2 + (c m) ^ 2) ^ 2 := by
          rw [hfac]
          have h1 : c m ≠ 0 := hcm_pos.ne'
          have h2 : 2 + (c m) ^ 2 ≠ 0 := by positivity
          have h3 : 2 * (1 + (c m) ^ 2) ≠ 0 := by positivity
          field_simp; ring
        have hupp : (4 + 3 * (c m) ^ 2) / (2 + (c m) ^ 2) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (c m), sq_nonneg ((c m) ^ 2)]
        have hlow : 1 / (1 + (c 0) ^ 2) ≤ (4 + 3 * (c m) ^ 2) / (2 + (c m) ^ 2) ^ 2 := by
          have h1 : 1 / (1 + (c 0) ^ 2) ≤ 1 / (1 + (c m) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          refine h1.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (c m), sq_nonneg ((c m) ^ 2)]
        push_cast
        constructor
        · have : (m : ℝ) + 1 ≤ _ := le_rfl
          rw [add_div]; linarith [ih.1]
        · linarith [ih.2]
  have hck_pos : 0 < c k := (hpos_antitone k).1
  refine ⟨hck_pos, ?_, ?_⟩
  · have hsq : (c 0 / Real.sqrt (1 + (c 0) ^ 2 * (k : ℝ))) ^ 2 ≤ (c k) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have h1 := hinv_bounds.2
      have hden_pos : 0 < 1 / (c 0) ^ 2 + (k : ℝ) := by positivity
      have hrw : 1 / (c 0) ^ 2 + (k : ℝ) = (1 + (c 0) ^ 2 * (k : ℝ)) / (c 0) ^ 2 := by
        have : (c 0) ^ 2 ≠ 0 := by positivity
        field_simp
      rw [hrw] at h1 hden_pos
      have h2 := one_div_le_one_div_of_le (by positivity : 0 < 1 / (c k) ^ 2) h1
      simpa [one_div_one_div] using h2
    exact (abs_le_of_sq_le_sq' hsq hck_pos.le).2
  · have hsq : (c k) ^ 2 ≤ (1 + (c 0) ^ 2) / ((k : ℝ) + (1 + (c 0) ^ 2) / (c 0) ^ 2) := by
      have h1 := hinv_bounds.1
      have hrw : 1 / (c 0) ^ 2 + (k : ℝ) / (1 + (c 0) ^ 2) =
          ((k : ℝ) + (1 + (c 0) ^ 2) / (c 0) ^ 2) / (1 + (c 0) ^ 2) := by
        have : (c 0) ^ 2 ≠ 0 := by positivity
        have : 1 + (c 0) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [hrw] at h1
      have h2 := one_div_le_one_div_of_le (by positivity) h1
      simpa [one_div_one_div] using h2
    exact Real.le_sqrt_of_sq_le hsq

/-- Linearized-sublevel Bregman projection step from `(c, 0)` (`0 ≤ c`) on `exOptStepSet` with
constrained optimal value `F_star = 1 / 2` equals `((1 / 2) * c, 0)`. -/
theorem exOptStep_sublevelProj_step {c : ℝ} (hc : 0 ≤ c) :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ exOptStepObj
    let df : Fin 1 → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun _ x ↦ innerSL ℝ (exOptStepGrad x)
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
    sublevelBregmanProj f df ψ d exOptStepSet x_k (1 / 2) =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * c, 0] := by
  intro f df ψ d x_k
  have hQ_conv : Convex ℝ exOptStepSet := by
    intro u hu v hv a b ha hb _
    rw [mem_exOptStepSet_iff] at hu hv ⊢
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hψ_conv : ConvexOn ℝ exOptStepSet ψ := convexOn_const 0 hQ_conv
  have hd_sc : StrongConvexOn exOptStepSet 1 d := strongConvexOn_half_norm_sq hQ_conv
  let z_step : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ) * c, 0]
  have hlin_eval : ∀ y : EuclideanSpace ℝ (Fin 2),
      maxLinearModel f df x_k y =
        1 / 2 - (1 / 2 : ℝ) * c ^ 2 + c * y.ofLp 0 - y.ofLp 1 := by
    intro y
    rw [maxLinearModel_apply]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [huniv, Finset.sup'_singleton, f, df, exOptStepObj_apply, exOptStepGrad_apply,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, x_k, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hz_mem : z_step ∈ compLinearSublevel f df ψ exOptStepSet x_k (1 / 2) := by
    rw [mem_compLinearSublevel_iff, hlin_eval]
    refine ⟨by simp [z_step], ?_⟩
    simp only [z_step, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  refine sublevelBregmanProj_eq_of_isMinOn hψ_conv hd_sc hz_mem fun y hy ↦ ?_
  rw [mem_compLinearSublevel_iff, hlin_eval] at hy
  obtain ⟨hyQ, hyle⟩ := hy
  rw [mem_exOptStepSet_iff] at hyQ
  simp only [ψ, add_zero] at hyle
  change nesterovBregman d x_k z_step ≤ nesterovBregman d x_k y
  rw [nesterovBregman_half_norm_sq, nesterovBregman_half_norm_sq,
    euclideanSpace_two_norm_sq, euclideanSpace_two_norm_sq]
  simp only [x_k, z_step, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
  · have hy0 : y.ofLp 0 ≤ (1 / 2 : ℝ) * c := by
      have hm : c * y.ofLp 0 ≤ c * ((1 / 2 : ℝ) * c) := by linarith
      exact le_of_mul_le_mul_left hm hc_pos
    have hdiff_ge : (1 / 2 : ℝ) * c ≤ c - y.ofLp 0 := by linarith
    have hsq : ((1 / 2 : ℝ) * c) ^ 2 ≤ (c - y.ofLp 0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff_ge 2
    rw [show c - (1 / 2 : ℝ) * c = (1 / 2 : ℝ) * c by ring]
    nlinarith [sq_nonneg (y.ofLp 1)]

/-- Linear convergence `x k = ((1 / 2) ^ k * c_0, 0)` of the sublevel Bregman projection trajectory
on `exOptStepSet` with `F_star = 1 / 2` and `0 ≤ c_0`. -/
theorem exOptStep_sublevelProj_geom {c_0 : ℝ} (hc_0 : 0 ≤ c_0) :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ exOptStepObj
    let df : Fin 1 → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun _ x ↦ innerSL ℝ (exOptStepGrad x)
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k * c_0, 0]
    IsCompSublevelTraj f df ψ d exOptStepSet (1 / 2) x ∧
      ∀ k : ℕ, ‖x k‖ = (1 / 2 : ℝ) ^ k * c_0 := by
  intro f df ψ d x
  have hQ_conv : Convex ℝ exOptStepSet := by
    intro u hu v hv a b ha hb _
    rw [mem_exOptStepSet_iff] at hu hv ⊢
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hψ_conv : ConvexOn ℝ exOptStepSet ψ := convexOn_const 0 hQ_conv
  have hd_sc : StrongConvexOn exOptStepSet 1 d := strongConvexOn_half_norm_sq hQ_conv
  refine ⟨⟨by simp [x], fun k ↦ ?_⟩, fun k ↦ ?_⟩
  · have hck_nn : 0 ≤ (1 / 2 : ℝ) ^ k * c_0 := by positivity
    have hstep := exOptStep_sublevelProj_step hck_nn
    have hsucc : x (k + 1) = sublevelBregmanProj f df ψ d exOptStepSet (x k) (1 / 2) := by
      dsimp only [f, df, ψ, d, x] at hstep ⊢
      rw [hstep]
      ext i; fin_cases i <;> simp [pow_succ, mul_assoc, mul_left_comm]
    refine ⟨?_, hsucc⟩
    -- Since `x (k + 1) = sublevelBregmanProj ...`, witness `x (k + 1)` directly via uniqueness:
    -- even simpler, `x (k + 1)` is in the sublevel set and minimizes `nesterovBregman`!
    let c := (1 / 2 : ℝ) ^ k * c_0
    have hlin_eval : ∀ y : EuclideanSpace ℝ (Fin 2),
        maxLinearModel f df (x k) y =
          1 / 2 - (1 / 2 : ℝ) * c ^ 2 + c * y.ofLp 0 - y.ofLp 1 := by
      intro y
      rw [maxLinearModel_apply]
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
      simp only [huniv, Finset.sup'_singleton, f, df, exOptStepObj_apply, exOptStepGrad_apply,
        innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, x, c, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hz_mem : x (k + 1) ∈ compLinearSublevel f df ψ exOptStepSet (x k) (1 / 2) := by
      rw [mem_compLinearSublevel_iff, hlin_eval]
      refine ⟨by simp [x], ?_⟩
      simp only [x, c, ψ, pow_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    refine ⟨x (k + 1), hz_mem, fun y hy ↦ ?_⟩
    rw [mem_compLinearSublevel_iff, hlin_eval] at hy
    obtain ⟨hyQ, hyle⟩ := hy
    rw [mem_exOptStepSet_iff] at hyQ
    simp only [ψ, add_zero] at hyle
    change nesterovBregman d (x k) (x (k + 1)) ≤ nesterovBregman d (x k) y
    rw [nesterovBregman_half_norm_sq, nesterovBregman_half_norm_sq,
      euclideanSpace_two_norm_sq, euclideanSpace_two_norm_sq]
    simp only [x, pow_succ, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases eq_or_lt_of_le hck_nn with h0 | hc_pos
    · rw [← h0]; nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
    · have hy0 : y.ofLp 0 ≤ (1 / 2 : ℝ) * c := by
        have hm : c * y.ofLp 0 ≤ c * ((1 / 2 : ℝ) * c) := by linarith
        exact le_of_mul_le_mul_left hm hc_pos
      have hdiff_ge : (1 / 2 : ℝ) * c ≤ c - y.ofLp 0 := by linarith
      have hsq : ((1 / 2 : ℝ) * c) ^ 2 ≤ (c - y.ofLp 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff_ge 2
      have hsub_c : (1 / 2 : ℝ) ^ k * c_0 - (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * c_0 =
          (1 / 2 : ℝ) * c := by
        dsimp only [c]; ring
      rw [hsub_c]
      nlinarith [sq_nonneg (y.ofLp 1)]
  · have hsq : ‖x k‖ ^ 2 = ((1 / 2 : ℝ) ^ k * c_0) ^ 2 := by
      rw [euclideanSpace_two_norm_sq]; simp [x]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]

end ExampleOptStep

/-! ### `B`-Euclidean smooth and strongly convex composite convergence rates -/

section RelSmoothDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Componentwise `B`-Euclidean relative smoothness with parameter `L_f` on `dom_ψ`:
`f i y ≤ f i x + df i x (y - x) + (1 / 2) * L_f * B.norm (x - y) ^ 2` for all `x, y ∈ dom_ψ`. -/
def IsRelSmoothComp (B : SelfAdjointPosDefOp E) (dom_ψ : Set E) (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) (L_f : ℝ) : Prop :=
  ∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
    f i y ≤ f i x + df i x (y - x) + (1 / 2 : ℝ) * L_f * B.norm (x - y) ^ 2

/-- Definitional unfolding of `IsRelSmoothComp`. -/
theorem isRelSmoothComp_def (B : SelfAdjointPosDefOp E) (dom_ψ : Set E) (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) (L_f : ℝ) :
    IsRelSmoothComp B dom_ψ f df L_f =
      (∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
        f i y ≤ f i x + df i x (y - x) + (1 / 2 : ℝ) * L_f * B.norm (x - y) ^ 2) := by rfl

@[simp, grind =]
theorem isRelSmoothComp_iff {B : SelfAdjointPosDefOp E} {dom_ψ : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {L_f : ℝ} :
    IsRelSmoothComp B dom_ψ f df L_f ↔
      ∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
        f i y ≤ f i x + df i x (y - x) + (1 / 2 : ℝ) * L_f * B.norm (x - y) ^ 2 := by rfl

/-- Componentwise `B`-Euclidean strong convexity with parameter `μ_f` on `dom_ψ`:
`f i x + df i x (y - x) + (1 / 2) * μ_f * B.norm (x - y) ^ 2 ≤ f i y` for all `x, y ∈ dom_ψ`. -/
def IsRelStrongConvexComp (B : SelfAdjointPosDefOp E) (dom_ψ : Set E) (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) (μ_f : ℝ) : Prop :=
  ∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
    f i x + df i x (y - x) + (1 / 2 : ℝ) * μ_f * B.norm (x - y) ^ 2 ≤ f i y

/-- Definitional unfolding of `IsRelStrongConvexComp`. -/
theorem isRelStrongConvexComp_def (B : SelfAdjointPosDefOp E) (dom_ψ : Set E) (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) (μ_f : ℝ) :
    IsRelStrongConvexComp B dom_ψ f df μ_f =
      (∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
        f i x + df i x (y - x) + (1 / 2 : ℝ) * μ_f * B.norm (x - y) ^ 2 ≤ f i y) := by rfl

@[simp, grind =]
theorem isRelStrongConvexComp_iff {B : SelfAdjointPosDefOp E} {dom_ψ : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {μ_f : ℝ} :
    IsRelStrongConvexComp B dom_ψ f df μ_f ↔
      ∀ i : Fin m, ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ,
        f i x + df i x (y - x) + (1 / 2 : ℝ) * μ_f * B.norm (x - y) ^ 2 ≤ f i y := by rfl

/-- Every `B`-strongly convex component family with `0 ≤ μ_f` supplies valid convex subgradients on
`dom_ψ`. -/
theorem IsRelStrongConvexComp.isSubgradOn {B : SelfAdjointPosDefOp E} {dom_ψ : Set E}
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {μ_f : ℝ}
    (hsc : IsRelStrongConvexComp B dom_ψ f df μ_f) (hμ : 0 ≤ μ_f) (i : Fin m)
    {u : E} (hu : u ∈ dom_ψ) :
    IsSubgradOn dom_ψ (f i) (df i u) u := by
  rw [isSubgradOn_iff]
  intro y hy
  have h := isRelStrongConvexComp_iff.mp hsc i u hu y hy
  have hnn : 0 ≤ (1 / 2 : ℝ) * μ_f * B.norm (u - y) ^ 2 := by positivity
  linarith

end RelSmoothDefs

section RelSmoothRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Composite quadratic upper bound under `IsRelSmoothComp`:
`compositeObj f ψ y ≤ maxLinearModel f df x y + ψ y + (1 / 2) * L_f * B.norm (x - y) ^ 2`. -/
theorem compositeObj_le_maxLinearModel_add_of_relSmooth {B : SelfAdjointPosDefOp E}
    {dom_ψ : Set E} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} (ψ : E → ℝ) {L_f : ℝ}
    (hsm : IsRelSmoothComp B dom_ψ f df L_f) {x y : E} (hx : x ∈ dom_ψ) (hy : y ∈ dom_ψ) :
    compositeObj f ψ y ≤
      maxLinearModel f df x y + ψ y + (1 / 2 : ℝ) * L_f * B.norm (x - y) ^ 2 := by
  rw [compositeObj_apply]
  have hmax : maxCompObj f y ≤
      maxLinearModel f df x y + (1 / 2 : ℝ) * L_f * B.norm (x - y) ^ 2 := by
    rw [maxCompObj_le_iff]
    intro i
    linarith [isRelSmoothComp_iff.mp hsm i x hx y hy, le_maxLinearModel f df x y i]
  linarith

/-- One-step objective progress bound along `IsCompSublevelTraj` under `IsRelSmoothComp`:
`compositeObj f ψ (x (k + 1)) ≤ F_star + (1 / 2) * L_f * B.norm (x k - x (k + 1)) ^ 2`. -/
theorem compositeObj_succ_le_of_relSmooth {B : SelfAdjointPosDefOp E} {dom_ψ : Set E}
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {F_star L_f : ℝ}
    {x : ℕ → E} (hsm : IsRelSmoothComp B dom_ψ f df L_f)
    (htraj : IsCompSublevelTraj f df ψ d dom_ψ F_star x) (k : ℕ) :
    compositeObj f ψ (x (k + 1)) ≤ F_star + (1 / 2 : ℝ) * L_f * B.norm (x k - x (k + 1)) ^ 2 := by
  have hup := compositeObj_le_maxLinearModel_add_of_relSmooth ψ hsm (htraj.mem k)
    (htraj.mem (k + 1))
  linarith [htraj.model_add_le k]

/-- **Ergodic `O(1 / T)` convergence rate for `B`-smooth composite max problems**: for `0 ≤ L_f`,
`d = B.quadProx`, and `1 ≤ T`,
`(1 / (T : ℝ)) * ∑ k ∈ Finset.Icc 1 T, (compositeObj f ψ (x k) - F_star) ≤
  (1 / (2 * (T : ℝ))) * L_f * B.norm (x 0 - x_star) ^ 2`. -/
theorem ergodic_compositeObj_sub_le_of_relSmooth (B : SelfAdjointPosDefOp E) {dom_ψ : Set E}
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {ψ : E → ℝ} {F_star L_f : ℝ}
    {x : ℕ → E} {x_star : E} (hL : 0 ≤ L_f) (hψ : ConvexOn ℝ dom_ψ ψ)
    (hsub : ∀ i : Fin m, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u)
    (hsm : IsRelSmoothComp B dom_ψ f df L_f)
    (htraj : IsCompSublevelTraj f df ψ B.quadProx dom_ψ F_star x)
    (hx_star : x_star ∈ dom_ψ) (hopt : compositeObj f ψ x_star ≤ F_star)
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ k ∈ Finset.Icc 1 T, (compositeObj f ψ (x k) - F_star) ≤
      (1 / (2 * (T : ℝ))) * L_f * B.norm (x 0 - x_star) ^ 2 := by
  have hd_conv : ConvexOn ℝ dom_ψ B.quadProx := B.convexOn_quadProx hψ.1
  have hd_diff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ B.quadProx z :=
    fun z _ ↦ B.differentiable_quadProx z
  have hsum_step := sum_nesterovBregman_step_le hψ hd_conv hd_diff hsub htraj hx_star hopt (T - 1)
  simp only [B.nesterovBregman_quadProx] at hsum_step
  have hshift : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, (compositeObj f ψ (x k) - F_star) =
        ∑ j ∈ Finset.Iic (m - 1), (compositeObj f ψ (x (j + 1)) - F_star) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        have h1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
        have h0 : (Finset.Iic 0 : Finset ℕ) = {0} := rfl
        rw [h1, h0, Finset.sum_singleton, Finset.sum_singleton]
    | succ n _ ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIic : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
          ext i; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp), ih, hIic,
          Finset.sum_insert (by simp; omega)]
  have hsum_le : ∑ k ∈ Finset.Icc 1 T, (compositeObj f ψ (x k) - F_star) ≤
      L_f * ((1 / 2 : ℝ) * B.norm (x 0 - x_star) ^ 2) := by
    rw [hshift T hT]
    calc
      ∑ j ∈ Finset.Iic (T - 1), (compositeObj f ψ (x (j + 1)) - F_star)
          ≤ ∑ j ∈ Finset.Iic (T - 1), (L_f * ((1 / 2 : ℝ) * B.norm (x j - x (j + 1)) ^ 2)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        linarith [compositeObj_succ_le_of_relSmooth hsm htraj j]
      _ = L_f * ∑ j ∈ Finset.Iic (T - 1), ((1 / 2 : ℝ) * B.norm (x j - x (j + 1)) ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ L_f * ((1 / 2 : ℝ) * B.norm (x 0 - x_star) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_step hL
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  refine hmul.trans_eq ?_
  field_simp

/-- Composite quadratic lower bound under `IsRelStrongConvexComp`:
`maxLinearModel f df x y + ψ y + (1 / 2) * μ_f * B.norm (x - y) ^ 2 ≤ compositeObj f ψ y`. -/
theorem maxLinearModel_add_le_compositeObj_of_relStrongConvex {B : SelfAdjointPosDefOp E}
    {dom_ψ : Set E} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} (ψ : E → ℝ) {μ_f : ℝ}
    (hsc : IsRelStrongConvexComp B dom_ψ f df μ_f) {x y : E} (hx : x ∈ dom_ψ) (hy : y ∈ dom_ψ) :
    maxLinearModel f df x y + ψ y + (1 / 2 : ℝ) * μ_f * B.norm (x - y) ^ 2 ≤
      compositeObj f ψ y := by
  rw [compositeObj_apply]
  have hmax : maxLinearModel f df x y ≤
      maxCompObj f y - (1 / 2 : ℝ) * μ_f * B.norm (x - y) ^ 2 := by
    rw [maxLinearModel_le_iff]
    intro i
    linarith [isRelStrongConvexComp_iff.mp hsc i x hx y hy, le_maxCompObj f y i]
  linarith

/-- First-order composite optimality condition at any minimizer `x_star ∈ dom_ψ` under
`IsRelSmoothComp` and convex `ψ`: for every `y ∈ dom_ψ`,
`compositeObj f ψ x_star ≤ maxLinearModel f df x_star y + ψ y`. -/
theorem first_order_opt_of_isMinOn_relSmooth {B : SelfAdjointPosDefOp E} {dom_ψ : Set E}
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {ψ : E → ℝ} {L_f : ℝ} {x_star : E}
    (hψ : ConvexOn ℝ dom_ψ ψ) (hsm : IsRelSmoothComp B dom_ψ f df L_f)
    (hx_star : x_star ∈ dom_ψ) (hmin : IsMinOn (compositeObj f ψ) dom_ψ x_star)
    {y : E} (hy : y ∈ dom_ψ) :
    compositeObj f ψ x_star ≤ maxLinearModel f df x_star y + ψ y := by
  let h : E → ℝ := fun z ↦ maxLinearModel f df x_star z + ψ z
  have hh_conv : ConvexOn ℝ dom_ψ h := (convexOn_maxLinearModel f df x_star hψ.1).add hψ
  have hh_star : h x_star = compositeObj f ψ x_star := by
    simp [h, maxLinearModel_self, compositeObj_apply]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let K : ℝ := (1 / 2 : ℝ) * |L_f| * B.norm (x_star - y) ^ 2 + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let t : ℝ := min (1 / 2) (ε / (2 * K))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  let z : E := (1 - t) • x_star + t • y
  have hz_mem : z ∈ dom_ψ := hψ.1 hx_star hy ht1 ht_pos.le (by ring)
  have hopt_z : compositeObj f ψ x_star ≤ compositeObj f ψ z := hmin hz_mem
  have hup := compositeObj_le_maxLinearModel_add_of_relSmooth ψ hsm hx_star hz_mem
  have hcvx := hh_conv.2 hx_star hy ht1 ht_pos.le (by ring)
  simp only [smul_eq_mul] at hcvx
  have hsub_z : x_star - z = t • (x_star - y) := by dsimp only [z]; module
  have hnorm_z : B.norm (x_star - z) ^ 2 = t ^ 2 * B.norm (x_star - y) ^ 2 := by
    rw [hsub_z, B.norm_smul, mul_pow, sq_abs]
  have hquad_le : (1 / 2 : ℝ) * L_f * B.norm (x_star - z) ^ 2 ≤ t * (t * K) := by
    rw [hnorm_z]
    have h1 : L_f ≤ |L_f| := le_abs_self L_f
    have h2 : 0 ≤ (1 / 2 : ℝ) * t ^ 2 * B.norm (x_star - y) ^ 2 := by positivity
    dsimp only [K]
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have htK_le : t * K ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * K))) hK_pos.le
    have hK0 : K ≠ 0 := hK_pos.ne'
    have hrw : ε / (2 * K) * K = ε / 2 := by field_simp
    rwa [hrw] at this
  have hmul_ineq : t * compositeObj f ψ x_star ≤ t * (h y + ε / 2) := by
    change h z ≤ (1 - t) * h x_star + t * h y at hcvx
    rw [hh_star] at hcvx
    change compositeObj f ψ z ≤ h z + (1 / 2 : ℝ) * L_f * B.norm (x_star - z) ^ 2 at hup
    nlinarith
  have hle := le_of_mul_le_mul_left hmul_ineq ht_pos
  dsimp only [h] at hle
  linarith

/-- Quadratic growth of `compositeObj f ψ` around `x_star` under `IsRelSmoothComp` and
`IsRelStrongConvexComp`:
`compositeObj f ψ x_star + (1 / 2) * μ_f * B.norm (y - x_star) ^ 2 ≤ compositeObj f ψ y`. -/
theorem quadratic_growth_of_isMinOn_relSmooth_relStrongConvex {B : SelfAdjointPosDefOp E}
    {dom_ψ : Set E} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {ψ : E → ℝ}
    {L_f μ_f : ℝ} {x_star : E} (hψ : ConvexOn ℝ dom_ψ ψ)
    (hsm : IsRelSmoothComp B dom_ψ f df L_f) (hsc : IsRelStrongConvexComp B dom_ψ f df μ_f)
    (hx_star : x_star ∈ dom_ψ) (hmin : IsMinOn (compositeObj f ψ) dom_ψ x_star)
    {y : E} (hy : y ∈ dom_ψ) :
    compositeObj f ψ x_star + (1 / 2 : ℝ) * μ_f * B.norm (y - x_star) ^ 2 ≤
      compositeObj f ψ y := by
  have hfo := first_order_opt_of_isMinOn_relSmooth hψ hsm hx_star hmin hy
  have hdown := maxLinearModel_add_le_compositeObj_of_relStrongConvex ψ hsc hx_star hy
  rw [B.norm_sub_rev x_star y] at hdown
  linarith

/-- **Linear convergence rate for `B`-smooth `B`-strongly convex composite max problems**: for
`0 < μ_f`, `0 ≤ L_f`, `d = B.quadProx`, and optimal `x_star ∈ dom_ψ` with
`F_star = compositeObj f ψ x_star`, every iterate `k : ℕ` satisfies
`B.norm (x k - x_star) ^ 2 ≤ (L_f / (μ_f + L_f)) ^ k * B.norm (x 0 - x_star) ^ 2`. -/
theorem norm_sq_le_pow_of_relSmooth_relStrongConvex (B : SelfAdjointPosDefOp E) {dom_ψ : Set E}
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {ψ : E → ℝ} {F_star L_f μ_f : ℝ}
    {x : ℕ → E} {x_star : E} (hμ : 0 < μ_f) (hL : 0 ≤ L_f) (hψ : ConvexOn ℝ dom_ψ ψ)
    (hsm : IsRelSmoothComp B dom_ψ f df L_f) (hsc : IsRelStrongConvexComp B dom_ψ f df μ_f)
    (htraj : IsCompSublevelTraj f df ψ B.quadProx dom_ψ F_star x)
    (hx_star : x_star ∈ dom_ψ) (hmin : IsMinOn (compositeObj f ψ) dom_ψ x_star)
    (hF_star : F_star = compositeObj f ψ x_star) (k : ℕ) :
    B.norm (x k - x_star) ^ 2 ≤ (L_f / (μ_f + L_f)) ^ k * B.norm (x 0 - x_star) ^ 2 := by
  have hd_conv : ConvexOn ℝ dom_ψ B.quadProx := B.convexOn_quadProx hψ.1
  have hd_diff : ∀ z ∈ dom_ψ, DifferentiableAt ℝ B.quadProx z :=
    fun z _ ↦ B.differentiable_quadProx z
  have hsub : ∀ i : Fin m, ∀ u ∈ dom_ψ, IsSubgradOn dom_ψ (f i) (df i u) u :=
    fun i _ hu ↦ hsc.isSubgradOn hμ.le i hu
  have hstep : ∀ n : ℕ,
      B.norm (x (n + 1) - x_star) ^ 2 ≤ (L_f / (μ_f + L_f)) * B.norm (x n - x_star) ^ 2 := by
    intro n
    have hdec := nesterovBregman_succ_le_of_isCompSublevelTraj hψ hd_conv hd_diff hsub htraj
      hx_star hF_star.symm.le n
    simp only [B.nesterovBregman_quadProx] at hdec
    have hup := compositeObj_succ_le_of_relSmooth hsm htraj n
    have hqg := quadratic_growth_of_isMinOn_relSmooth_relStrongConvex hψ hsm hsc hx_star hmin
      (htraj.mem (n + 1))
    rw [← hF_star] at hqg
    have hμ_step : μ_f * B.norm (x (n + 1) - x_star) ^ 2 ≤ L_f * B.norm (x n - x (n + 1)) ^ 2 := by
      linarith
    have hL_dec : L_f * B.norm (x (n + 1) - x_star) ^ 2 ≤
        L_f * B.norm (x n - x_star) ^ 2 - L_f * B.norm (x n - x (n + 1)) ^ 2 := by
      nlinarith
    have hsum_pos : 0 < μ_f + L_f := by linarith
    have hcomb : (μ_f + L_f) * B.norm (x (n + 1) - x_star) ^ 2 ≤
        L_f * B.norm (x n - x_star) ^ 2 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hsum_pos, mul_comm]
    exact hcomb
  induction k with
  | zero => simp
  | succ n ih =>
      calc
        B.norm (x (n + 1) - x_star) ^ 2
            ≤ (L_f / (μ_f + L_f)) * B.norm (x n - x_star) ^ 2 := hstep n
        _ ≤ (L_f / (μ_f + L_f)) * ((L_f / (μ_f + L_f)) ^ n * B.norm (x 0 - x_star) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg hL (by linarith))
        _ = (L_f / (μ_f + L_f)) ^ (n + 1) * B.norm (x 0 - x_star) ^ 2 := by
          rw [pow_succ']; ring

/-- Concrete anisotropic 2D witness on `EuclideanSpace ℝ (Fin 2)` with
`SelfAdjointPosDefOp.diagonal` weights `![1, 4]`, two distinct smooth strongly convex components
(`m = 2`), `μ_f = 1`, `L_f = 2`, and geometric contraction factor `2 / 3`. -/
theorem exists_relSmooth_relStrongConvex_diagonal_witness :
    ∃ (hw : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i),
      let B := SelfAdjointPosDefOp.diagonal ![1, 4] hw
      let dom_ψ : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
      let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
      let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦
        if i = 0 then (1 / 2 : ℝ) * B.norm z ^ 2 else B.norm z ^ 2
      let df : Fin 2 → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
        fun i z ↦ if i = 0 then B.equiv z else (2 : ℝ) • B.equiv z
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = WithLp.toLp 2 ![1, 1] ∧
        IsRelSmoothComp B dom_ψ f df 2 ∧
        IsRelStrongConvexComp B dom_ψ f df 1 ∧
        IsCompSublevelTraj f df ψ B.quadProx dom_ψ 0 x ∧
        ∀ k : ℕ, B.norm (x k - 0) ^ 2 ≤ (2 / 3 : ℝ) ^ k * B.norm (x 0 - 0) ^ 2 := by
  have hw : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hw, ?_⟩
  let B := SelfAdjointPosDefOp.diagonal ![1, 4] hw
  let dom_ψ : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦
    if i = 0 then (1 / 2 : ℝ) * B.norm z ^ 2 else B.norm z ^ 2
  let df : Fin 2 → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i z ↦ if i = 0 then B.equiv z else (2 : ℝ) • B.equiv z
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k) • WithLp.toLp 2 ![1, 1]
  have hsup2 : ∀ g : Fin 2 → ℝ, Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (g 1) := by
    intro g
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (max_le (Finset.le_sup' g (Finset.mem_univ 0)) (Finset.le_sup' g (Finset.mem_univ 1)))
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hident : ∀ u v : EuclideanSpace ℝ (Fin 2),
      B.norm v ^ 2 - B.norm u ^ 2 - 2 * B.equiv u (v - u) = B.norm (u - v) ^ 2 := by
    intro u v
    rw [B.norm_sub_sq, B.norm_sq, B.norm_sq, map_sub]
    ring
  have hsm : IsRelSmoothComp B dom_ψ f df 2 := by
    rw [isRelSmoothComp_iff]
    intro i u _ v _
    fin_cases i
    · dsimp only [f, df]
      simp only [Fin.zero_eta, ↓reduceIte]
      have h := hident u v; linarith [sq_nonneg (B.norm (u - v))]
    · dsimp only [f, df]
      simp only [Fin.mk_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, smul_apply, smul_eq_mul]
      have h := hident u v; linarith
  have hsc : IsRelStrongConvexComp B dom_ψ f df 1 := by
    rw [isRelStrongConvexComp_iff]
    intro i u _ v _
    fin_cases i
    · dsimp only [f, df]
      simp only [Fin.zero_eta, ↓reduceIte]
      have h := hident u v; linarith
    · dsimp only [f, df]
      simp only [Fin.mk_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, smul_apply, smul_eq_mul]
      have h := hident u v; linarith [sq_nonneg (B.norm (u - v))]
  have hψ_conv : ConvexOn ℝ dom_ψ ψ := convexOn_const 0 convex_univ
  have hexp_half : ∀ u z : EuclideanSpace ℝ (Fin 2),
      B.norm (u - z) ^ 2 =
        B.norm ((1 / 2 : ℝ) • u - z) ^ 2 + (1 / 4 : ℝ) * B.norm u ^ 2 -
          ((1 / 2 : ℝ) * B.norm u ^ 2 + B.equiv u (z - u)) := by
    intro u z
    have hsplit : (1 / 2 : ℝ) • u - z = (u - z) - (1 / 2 : ℝ) • u := by module
    rw [hsplit, B.norm_sub_sq (u - z) ((1 / 2 : ℝ) • u), B.norm_smul, mul_pow, sq_abs]
    have hcross : B.equiv (u - z) ((1 / 2 : ℝ) • u) =
        (1 / 2 : ℝ) * (B.norm u ^ 2 - B.equiv u z) := by
      rw [B.symm_apply, map_smul, smul_apply, smul_eq_mul, map_sub, B.norm_sq]
    rw [hcross, map_sub, B.norm_sq u]
    ring
  have htraj : IsCompSublevelTraj f df ψ B.quadProx dom_ψ 0 x := by
    refine ⟨mem_univ _, fun k ↦ ?_⟩
    have hsucc_eq : x (k + 1) = (1 / 2 : ℝ) • x k := by
      dsimp only [x]; rw [pow_succ', mul_smul]
    have hlin_eval : ∀ z : EuclideanSpace ℝ (Fin 2),
        maxLinearModel f df (x k) z =
          max ((1 / 2 : ℝ) * B.norm (x k) ^ 2 + B.equiv (x k) (z - x k))
            (B.norm (x k) ^ 2 + 2 * B.equiv (x k) (z - x k)) := by
      intro z
      rw [maxLinearModel_apply, hsup2]
      dsimp only [f, df]
      simp [smul_apply, smul_eq_mul]
    have hmem_sub : x (k + 1) ∈ compLinearSublevel f df ψ dom_ψ (x k) 0 := by
      rw [mem_compLinearSublevel_iff, hlin_eval, hsucc_eq]
      refine ⟨mem_univ _, ?_⟩
      have h2 : (1 / 2 : ℝ) • x k - x k = -((1 / 2 : ℝ) • x k) := by module
      rw [h2, map_neg, map_smul, smul_eq_mul, ← B.norm_sq]
      simp only [ψ, add_zero]
      exact max_le (by linarith) (by linarith)
    have hmin_sub : IsMinOn (nesterovBregman B.quadProx (x k))
        (compLinearSublevel f df ψ dom_ψ (x k) 0) (x (k + 1)) := by
      intro z hz
      rw [mem_compLinearSublevel_iff, hlin_eval] at hz
      simp only [ψ, add_zero] at hz
      have hz2 : B.norm (x k) ^ 2 + 2 * B.equiv (x k) (z - x k) ≤ 0 :=
        (le_max_right _ _).trans hz.2
      change nesterovBregman B.quadProx (x k) (x (k + 1)) ≤ nesterovBregman B.quadProx (x k) z
      rw [B.nesterovBregman_quadProx, B.nesterovBregman_quadProx, hsucc_eq]
      have hdiff1 : x k - (1 / 2 : ℝ) • x k = (1 / 2 : ℝ) • x k := by module
      rw [hdiff1, B.norm_smul, mul_pow, sq_abs, hexp_half (x k) z]
      nlinarith [sq_nonneg (B.norm ((1 / 2 : ℝ) • x k - z))]
    refine ⟨⟨x (k + 1), hmem_sub, hmin_sub⟩, ?_⟩
    have hP_mem := sublevelBregmanProj_mem_of_exists ⟨x (k + 1), hmem_sub, hmin_sub⟩
    have hP_min := isMinOn_sublevelBregmanProj_of_exists ⟨x (k + 1), hmem_sub, hmin_sub⟩
    let P := sublevelBregmanProj f df ψ B.quadProx dom_ψ (x k) 0
    have hle_P : nesterovBregman B.quadProx (x k) P ≤
        nesterovBregman B.quadProx (x k) (x (k + 1)) := hP_min hmem_sub
    rw [B.nesterovBregman_quadProx, B.nesterovBregman_quadProx, hsucc_eq] at hle_P
    have hdiff1 : x k - (1 / 2 : ℝ) • x k = (1 / 2 : ℝ) • x k := by module
    rw [hdiff1, B.norm_smul, mul_pow, sq_abs] at hle_P
    have hP_lin : maxLinearModel f df (x k) P + ψ P ≤ 0 := hP_mem.2
    rw [hlin_eval] at hP_lin
    simp only [ψ, add_zero] at hP_lin
    have hP2 : B.norm (x k) ^ 2 + 2 * B.equiv (x k) (P - x k) ≤ 0 :=
      (le_max_right _ _).trans hP_lin
    have hexpP := hexp_half (x k) P
    change (1 / 2 : ℝ) * B.norm (x k - P) ^ 2 ≤
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 * B.norm (x k) ^ 2) at hle_P
    have hzero_sq : B.norm ((1 / 2 : ℝ) • x k - P) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    have heqP : (1 / 2 : ℝ) • x k = P :=
      sub_eq_zero.mp (B.norm_eq_zero_iff.mp (sq_eq_zero_iff.mp hzero_sq))
    exact hsucc_eq.trans heqP
  have hF0 : compositeObj f ψ 0 = 0 := by
    rw [compositeObj_apply, maxCompObj_apply, hsup2]
    dsimp only [f, ψ]
    simp
  have hmin0 : IsMinOn (compositeObj f ψ) dom_ψ 0 := by
    intro z _
    change compositeObj f ψ 0 ≤ compositeObj f ψ z
    rw [hF0, compositeObj_apply]
    have h0_le : 0 ≤ f 0 z := mul_nonneg (by norm_num) (sq_nonneg (B.norm z))
    have hψ_z : ψ z = 0 := rfl
    linarith [le_maxCompObj f z 0]
  refine ⟨x, by simp [x], hsm, hsc, htraj, fun k ↦ ?_⟩
  have hrate := norm_sq_le_pow_of_relSmooth_relStrongConvex B zero_lt_one zero_le_two hψ_conv
    hsm hsc htraj (mem_univ 0) hmin0 hF0.symm k
  rw [show (2 : ℝ) / (1 + 2) = 2 / 3 by norm_num] at hrate
  exact hrate

end RelSmoothRate

end Papers.arxiv_2311_13838
